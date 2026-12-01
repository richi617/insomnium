import type { Editor, LineWidget, LintOptions, ShowHintOptions, TextMarker } from 'codemirror';
import type { GraphQLInfoOptions } from 'codemirror-graphql/info';
import type { ModifiedGraphQLJumpOptions } from 'codemirror-graphql/jump';
import type { OpenDialogOptions } from 'electron';
import { readFileSync } from 'fs';
import { type DefinitionNode, type DocumentNode, type FragmentDefinitionNode, type GraphQLNonNull, type GraphQLSchema, Kind, type NonNullTypeNode, type OperationDefinitionNode, parse, typeFromAST } from 'graphql';
import { buildClientSchema, getIntrospectionQuery } from 'graphql/utilities';
import type { Maybe } from 'graphql-language-service';
import React, { type FC, useCallback, useEffect, useMemo, useRef, useState } from 'react';
import ReactDOM from 'react-dom';
import { useRouteLoaderData } from 'react-router-dom';
import { useLocalStorage } from 'react-use';

import { CONTENT_TYPE_JSON } from '../../../../common/constants';
import { database as db } from '../../../../common/database';
import { markdownToHTML } from '../../../../common/markdown-to-html';
import { RENDER_PURPOSE_SEND } from '../../../../common/render';
import type { ResponsePatch } from '../../../../main/network/libcurl-promise';
import * as models from '../../../../models';
import type { Request } from '../../../../models/request';
import { fetchRequestData, responseTransform, sendCurlAndWriteTimeline, tryToInterpolateRequest, tryToTransformRequestWithPlugins } from '../../../../network/network';
import { guard } from '../../../../utils/guard';
import { jsonPrettify } from '../../../../utils/prettify/json';
import type { RootLoaderData } from '../../../routes/root';
import { Dropdown, DropdownButton, DropdownItem, DropdownSection, ItemContent } from '../../base/dropdown';
import { CodeEditor, type CodeEditorHandle } from '../../codemirror/code-editor';
import { GraphQLExplorer } from '../../graph-ql-explorer/graph-ql-explorer';
import type { ActiveReference } from '../../graph-ql-explorer/graph-ql-types';
import { HelpTooltip } from '../../help-tooltip';
import { Toolbar } from '../../key-value-editor/key-value-editor';
import { useDocBodyKeyboardShortcuts } from '../../keydown-binder';
import { TimeFromNow } from '../../time-from-now';

function getGraphQLContent(body: GraphQLBody, query?: string, operationName?: string, variables?: string): string {
  // the body object is one dimensional, so we don't need to worry about shallow copying.
  const { query: originalQuery, ...optionalProps } = body;
  const content: GraphQLBody = { query: originalQuery };

  if (optionalProps.operationName) {
    content.operationName = optionalProps.operationName;
  }

  if (optionalProps.variables) {
    content.variables = optionalProps.variables;
  }

  if (query) {
    content.query = query;
  }

  if (operationName) {
    content.operationName = operationName;
  }

  if (variables) {
    content.variables = variables;
  }

  return JSON.stringify(content);
}

const isOperationDefinition = (def: DefinitionNode): def is OperationDefinitionNode => def.kind === Kind.OPERATION_DEFINITION;

const isExecutableDefinition = (
  def: DefinitionNode,
): def is OperationDefinitionNode | FragmentDefinitionNode =>
  def.kind === Kind.OPERATION_DEFINITION || def.kind === Kind.FRAGMENT_DEFINITION;

interface DefinitionMeta {
  key: string;
  startLine: number;
  endLine: number;
  openBraceLine: number;
}

const getExecutableDefinitionsMeta = (documentAST: DocumentNode | null): DefinitionMeta[] => {
  if (!documentAST) {
    return [];
  }
  const unnamedCounts: Record<string, number> = {};
  const result: DefinitionMeta[] = [];
  for (const def of documentAST.definitions) {
    if (!isExecutableDefinition(def) || !def.loc) {
      continue;
    }
    const name = def.name?.value;
    let key: string;
    if (name) {
      key = `${def.kind}:${name}`;
    } else {
      unnamedCounts[def.kind] = (unnamedCounts[def.kind] || 0) + 1;
      key = `${def.kind}:__unnamed_${unnamedCounts[def.kind]}`;
    }
    const startLine = def.loc.startToken.line - 1;
    const endLine = def.loc.endToken.line - 1;
    const openBraceLine = def.selectionSet.loc ? def.selectionSet.loc.startToken.line - 1 : startLine;
    result.push({ key, startLine, endLine, openBraceLine });
  }
  return result;
};

const normalizeFoldOpener = (lineText: string): string => {
  const match = lineText.match(/^(.*?)([{[](?:\s*))$/) || lineText.match(/^(.*?)([{[].*)$/);
  const prefix = match ? match[1] : lineText;
  return prefix.replace(/\s+/g, ' ').trim();
};

type SavedFold =
  | { type: 'top-level'; defKey: string }
  | { type: 'nested'; defKey: string; openerKey: string; occIndex: number }
  | { type: 'line'; line: number };

const captureGraphQLFolds = (cm: Editor, documentAST: DocumentNode | null): SavedFold[] => {
  const defs = getExecutableDefinitionsMeta(documentAST);
  const foldLines = new Set<number>();
  for (const mark of cm.getAllMarks()) {
    if (!(mark as { __isFold?: boolean }).__isFold) {
      continue;
    }
    const range = mark.find();
    if (range && 'from' in range) {
      foldLines.add(range.from.line);
    }
  }

  const saved: SavedFold[] = [];
  for (const line of [...foldLines].sort((a, b) => a - b)) {
    const enclosing = defs.find(d => line >= d.startLine && line <= d.endLine);
    if (!enclosing) {
      saved.push({ type: 'line', line });
      continue;
    }
    if (line === enclosing.startLine || line === enclosing.openBraceLine) {
      saved.push({ type: 'top-level', defKey: enclosing.key });
      continue;
    }
    const openerKey = normalizeFoldOpener(cm.getLine(line) || '');
    let occIndex = 0;
    for (let l = enclosing.startLine; l < line; l++) {
      if (normalizeFoldOpener(cm.getLine(l) || '') === openerKey) {
        occIndex++;
      }
    }
    saved.push({ type: 'nested', defKey: enclosing.key, openerKey, occIndex });
  }
  return saved;
};

const restoreGraphQLFolds = (cm: Editor, documentAST: DocumentNode | null, savedFolds: SavedFold[]) => {
  if (!savedFolds.length) {
    return;
  }
  const defs = getExecutableDefinitionsMeta(documentAST);
  const defByKey = new Map(defs.map(d => [d.key, d]));
  const foldAt = (line: number) => {
    if (line >= 0 && line < cm.lineCount()) {
      // @ts-expect-error -- foldCode is added by CodeMirror foldcode addon
      cm.foldCode({ line, ch: 0 }, null, 'fold');
    }
  };

  // Restore nested folds first so inner folds remain intact inside collapsed outer definitions
  for (const fold of savedFolds) {
    if (fold.type === 'nested') {
      const def = defByKey.get(fold.defKey);
      if (!def) {
        continue;
      }
      let seen = 0;
      for (let l = def.startLine; l <= def.endLine; l++) {
        if (normalizeFoldOpener(cm.getLine(l) || '') === fold.openerKey) {
          if (seen === fold.occIndex) {
            foldAt(l);
            break;
          }
          seen++;
        }
      }
    } else if (fold.type === 'line') {
      foldAt(fold.line);
    }
  }

  for (const fold of savedFolds) {
    if (fold.type === 'top-level') {
      const def = defByKey.get(fold.defKey);
      if (def) {
        foldAt(def.openBraceLine);
      }
    }
  }
};

const findOperationAtOffset = (
  documentAST: DocumentNode | null,
  offset: number,
): OperationDefinitionNode | undefined => {
  if (!documentAST) {
    return undefined;
  }
  return documentAST.definitions
    .filter(isOperationDefinition)
    .find(def => def.loc && offset >= def.loc.start && offset <= def.loc.end);
};

// Schemas survive switching between requests/tabs on the same workspace/environment/url,
// so Ctrl+Click (jump), hover info, hints and lint work immediately without a manual "Refresh Schema".
const schemaCache = new Map<string, { schema: GraphQLSchema; fetchedAt: number }>();
const schemaCacheKey = (workspaceId: string, environmentId: string, url: string) =>
  `${workspaceId}::${environmentId}::${url.trim()}`;

const fetchGraphQLSchemaForRequest = async ({
  requestId,
  url,
}: {
  requestId: string;
  environmentId: string;
  url: string;
}) => {
  if (!url) {
    return;
  }

  const req = await models.request.getById(requestId);

  if (!req) {
    return;
  }

  try {

    const bodyJson = JSON.stringify({
      query: getIntrospectionQuery(),
      operationName: 'IntrospectionQuery',
    });
    const introspectionRequest = await db.upsert(
      Object.assign({}, req, {
        _id: req._id + '.graphql',
        settingMaxTimelineDataSize: 5000,
        parentId: req._id,
        isPrivate: true,
        // So it doesn't get synced or exported
        body: {
          mimeType: CONTENT_TYPE_JSON,
          text: bodyJson,
        },
      }),
    );
    const { request,
      environment,
      settings,
      clientCertificates,
      caCert,
      activeEnvironmentId } = await fetchRequestData(introspectionRequest._id);

    const renderResult = await tryToInterpolateRequest(request, environment._id, RENDER_PURPOSE_SEND);
    const renderedRequest = await tryToTransformRequestWithPlugins(renderResult);
    const res = await sendCurlAndWriteTimeline(
      renderedRequest,
      clientCertificates,
      caCert,
      settings,
    );
    const response = await responseTransform(res, activeEnvironmentId, renderedRequest, renderResult.context);
    const statusCode = response.statusCode || 0;
    if (!response) {
      return {
        schemaFetchError: {
          message: 'No response body received when fetching schema',
        },
      };
    }
    if (statusCode < 200 || statusCode >= 300) {
      const renderedURL = response.url || request.url;
      return {
        schemaFetchError: {
          message: `Got status ${statusCode} fetching schema from "${renderedURL}"`,
        },
      };
    }
    const bodyBuffer = models.response.getBodyBuffer(response);
    if (bodyBuffer) {
      const { data, errors } = JSON.parse(bodyBuffer.toString());
      if (errors?.length) {
        return { schemaFetchError: errors[0] };
      }
      return { schema: buildClientSchema(data) };
    }
    return {
      schemaFetchError: {
        message: 'Something went wrong, no data was received from introspection query',
      },
    };
  } catch (err) {
    console.error('[graphql] Failed to fetch schema', err);
    return { schemaFetchError: { message: err.message } };
  }
};

interface GraphQLBody {
  query: string;
  variables?: string;
  operationName?: string;
}

interface Props {
  onChange: (value: string) => void;
  onSend?: () => void;
  request: Request;
  environmentId: string;
  className?: string;
  uniquenessKey?: string;
  workspaceId: string;
}

interface State {
  body: GraphQLBody;
  operations: string[];
  hideSchemaFetchErrors: boolean;
  variablesSyntaxError: string;
  explorerVisible: boolean;
  activeReference: null | ActiveReference;
  documentAST: null | DocumentNode;
  disabledOperationMarkers: (TextMarker | undefined)[];
}

export const GraphQLEditor: FC<Props> = ({
  request,
  environmentId,
  onChange,
  onSend,
  className,
  uniquenessKey,
  workspaceId,
}) => {
  let requestBody: GraphQLBody;
  try {
    requestBody = JSON.parse(request.body.text || '');
  } catch (err) {
    requestBody = { query: '' };
  }
  if (typeof requestBody.variables === 'string') {
    try {
      requestBody.variables = JSON.parse(requestBody.variables);
    } catch (err) {
      requestBody.variables = '';
    }
  }
  let documentAST;
  try {
    documentAST = parse(requestBody.query || '');
  } catch (error) {
    documentAST = null;
  }
  const operations = documentAST?.definitions.filter(isOperationDefinition)?.map(def => def.name?.value || '') || [];
  const operationName = requestBody.operationName || operations[0] || '';
  const [state, setState] = useState<State>({
    body: {
      query: requestBody.query || '',
      variables: requestBody.variables,
      operationName,
    },
    operations,
    hideSchemaFetchErrors: false,
    variablesSyntaxError: '',
    activeReference: null,
    explorerVisible: false,
    documentAST,
    disabledOperationMarkers: [],
  });

  const [automaticFetch, setAutoFetch] = useLocalStorage<boolean>(
    'graphql.automaticFetch',
    true
  );
  const cacheKey = schemaCacheKey(workspaceId, environmentId, request.url);
  const cachedSchema = schemaCache.get(cacheKey);
  const [schema, setSchemaState] = useState<GraphQLSchema | null>(cachedSchema?.schema ?? null);
  const setSchema = useCallback((newSchema: GraphQLSchema | null) => {
    setSchemaState(newSchema);
    if (newSchema) {
      schemaCache.set(cacheKey, { schema: newSchema, fetchedAt: Date.now() });
    }
  }, [cacheKey]);
  const [schemaFetchError, setSchemaFetchError] = useState<{
    message: string;
    response?: ResponsePatch | null;
  } | undefined>();
  const [schemaIsFetching, setSchemaIsFetching] = useState<boolean | null>(null);
  const [schemaLastFetchTime, setSchemaLastFetchTime] = useState<number>(cachedSchema?.fetchedAt ?? 0);
  const editorRef = useRef<CodeEditorHandle>(null);

  useEffect(() => {
    // A cached schema for this request/environment/url: show it right away
    const cached = schemaCache.get(cacheKey);
    if (cached) {
      setSchemaState(cached.schema);
      setSchemaLastFetchTime(cached.fetchedAt);
      setSchemaFetchError(undefined);
    } else {
      setSchemaState(null);
      setSchemaLastFetchTime(0);
    }
    if (!automaticFetch || cached || !request.url.trim()) {
      return;
    }
    let isMounted = true;
    const fetchSchema = async () => {
      setSchemaIsFetching(true);
      const newState = await fetchGraphQLSchemaForRequest({
        requestId: request._id,
        environmentId,
        url: request.url,
      });
      if (isMounted) {
        setSchemaFetchError(newState?.schemaFetchError);
      }
      if (isMounted && newState?.schema) {
        setSchema(newState.schema);
        setSchemaLastFetchTime(Date.now());
      }
      if (isMounted) {
        setSchemaIsFetching(false);
      }
    };
    fetchSchema();
    return () => {
      isMounted = false;
    };
  }, [automaticFetch, cacheKey, environmentId, request._id, request.url, setSchema, workspaceId]);
  const {
    settings,
  } = useRouteLoaderData('root') as RootLoaderData;
  const { editorIndentWithTabs, editorIndentSize } = settings;
  const beautifyRequestBody = async () => {
    const cm = editorRef.current?.getCodeMirror();
    const currentQuery = cm?.getValue() ?? state.body.query;
    const prettyQuery = (await import('prettier')).format(currentQuery, {
      parser: 'graphql',
      useTabs: editorIndentWithTabs,
      tabWidth: editorIndentSize,
    });

    if (!cm) {
      changeQuery(prettyQuery);
      editorRef.current?.setValue(prettyQuery);
      return;
    }

    let oldAST = state.documentAST;
    try {
      oldAST = parse(currentQuery);
    } catch {
      // Keep last known AST if current query had a syntax error
    }

    let prettyAST: DocumentNode | null = null;
    try {
      prettyAST = parse(prettyQuery);
    } catch {
      prettyAST = null;
    }

    const oldCursor = cm.getCursor();
    const oldScroll = cm.getScrollInfo();
    const oldCursorTop = cm.charCoords(oldCursor, 'local').top;
    const oldViewportOffset = oldCursorTop - oldScroll.top;
    const oldDefs = getExecutableDefinitionsMeta(oldAST);
    const oldEnclosingDef = oldDefs.find(d => oldCursor.line >= d.startLine && oldCursor.line <= d.endLine);
    const relLineInDef = oldEnclosingDef ? oldCursor.line - oldEnclosingDef.startLine : 0;
    const savedFolds = captureGraphQLFolds(cm, oldAST);

    cm.operation(() => {
      cm.setValue(prettyQuery);
      restoreGraphQLFolds(cm, prettyAST, savedFolds);

      let targetLine = Math.min(oldCursor.line, Math.max(0, cm.lineCount() - 1));
      if (oldEnclosingDef && prettyAST) {
        const newDef = getExecutableDefinitionsMeta(prettyAST).find(d => d.key === oldEnclosingDef.key);
        if (newDef) {
          targetLine = Math.min(newDef.startLine + relLineInDef, newDef.endLine);
        }
      }
      const lineLength = (cm.getLine(targetLine) || '').length;
      const targetPos = { line: targetLine, ch: Math.min(oldCursor.ch, lineLength) };
      cm.setCursor(targetPos, undefined, { scroll: false });

      const newCursorTop = cm.charCoords(targetPos, 'local').top;
      cm.scrollTo(oldScroll.left, Math.max(0, newCursorTop - oldViewportOffset));
    });

    cm.focus();
    changeQuery(prettyQuery);
  };

  useDocBodyKeyboardShortcuts({
    beautifyRequestBody,
  });
  const changeOperationName = (operationName: string) => {
    const content = getGraphQLContent(state.body, undefined, operationName);
    onChange(content);
    setState(prevState => ({ ...prevState, body: { ...prevState.body, operationName } }));

    const cm = editorRef.current?.getCodeMirror();
    const targetOp = state.documentAST?.definitions
      .filter(isOperationDefinition)
      .find(def => def.name?.value === operationName);
    if (cm && targetOp?.loc) {
      const line = targetOp.loc.startToken.line - 1;
      cm.focus();
      cm.setCursor({ line, ch: 0 });
      cm.scrollIntoView({ line, ch: 0 }, 80);
    }
  };

  const latestStateRef = useRef(state);
  latestStateRef.current = state;
  const onChangeRef = useRef(onChange);
  onChangeRef.current = onChange;
  const onSendRef = useRef(onSend);
  onSendRef.current = onSend;
  const operationWidgetsRef = useRef<LineWidget[]>([]);
  const operationWidgetsSignatureRef = useRef<string>('');

  const executeOperation = (targetOperationName: string) => {
    const currentState = latestStateRef.current;
    const liveQuery = editorRef.current?.getValue() ?? currentState.body.query;
    const baseBody: GraphQLBody = targetOperationName
      ? currentState.body
      : { ...currentState.body, operationName: undefined };
    const content = getGraphQLContent(baseBody, liveQuery, targetOperationName || undefined);
    onChangeRef.current(content);
    setState(prevState => ({
      ...prevState,
      body: {
        ...prevState.body,
        query: liveQuery,
        operationName: targetOperationName || undefined,
      },
    }));
    onSendRef.current?.();
  };
  const executeOperationRef = useRef(executeOperation);
  executeOperationRef.current = executeOperation;

  // Clear inline widgets only on unmount
  useEffect(() => {
    return () => {
      operationWidgetsRef.current.forEach(widget => widget.clear());
      operationWidgetsRef.current = [];
      operationWidgetsSignatureRef.current = '';
    };
  }, []);

  // Render inline "Run" buttons above each GraphQL operation in the editor
  // Only rebuild when operation positions/names/active state actually change to avoid scroll jitter while typing
  useEffect(() => {
    const cm = editorRef.current?.getCodeMirror();
    if (!cm) {
      return;
    }

    if (!state.documentAST) {
      // Keep existing widgets while the user is mid-typing a temporary syntax error;
      // only clear them if the editor was emptied.
      if (!state.body.query.trim() && operationWidgetsRef.current.length > 0) {
        cm.operation(() => {
          operationWidgetsRef.current.forEach(widget => widget.clear());
          operationWidgetsRef.current = [];
          operationWidgetsSignatureRef.current = '';
        });
      }
      return;
    }

    const opDefs = state.documentAST.definitions.filter(isOperationDefinition);
    const descriptors = opDefs
      .filter(def => Boolean(def.loc))
      .map(def => {
        const line = def.loc!.startToken.line - 1;
        const opName = def.name?.value || '';
        const opType = def.operation;
        const isActive = opName ? opName === state.body.operationName : opDefs.length === 1;
        return { line, opName, opType, isActive };
      });

    const nextSignature = descriptors
      .map(d => `${d.line}:${d.opType}:${d.opName}:${d.isActive ? 1 : 0}`)
      .join('|');

    if (nextSignature === operationWidgetsSignatureRef.current) {
      return;
    }

    const prevScroll = cm.getScrollInfo();
    cm.operation(() => {
      operationWidgetsRef.current.forEach(widget => widget.clear());
      operationWidgetsRef.current = [];

      for (const { line, opName, opType, isActive } of descriptors) {
        const wrapper = document.createElement('div');
        wrapper.className = 'graphql-editor__inline-run-row';

        const btn = document.createElement('button');
        btn.type = 'button';
        btn.className = `graphql-editor__inline-run-btn graphql-editor__inline-run-btn--${opType}${isActive ? ' graphql-editor__inline-run-btn--active' : ''}`;
        btn.title = opName
          ? `Run ${opType} ${opName} (Ctrl+Enter)`
          : `Run ${opType} (Ctrl+Enter)`;

        const icon = document.createElement('i');
        icon.className = 'fa fa-play';
        btn.appendChild(icon);

        const label = document.createElement('span');
        label.textContent = opName ? ` Run ${opName}` : ` Run ${opType}`;
        btn.appendChild(label);

        btn.addEventListener('mousedown', event => {
          event.preventDefault();
          event.stopPropagation();
        });
        btn.addEventListener('click', event => {
          event.preventDefault();
          event.stopPropagation();
          executeOperationRef.current(opName);
        });

        wrapper.appendChild(btn);
        const lineWidget = cm.addLineWidget(line, wrapper, {
          above: true,
          coverGutter: false,
          noHScroll: true,
        });
        operationWidgetsRef.current.push(lineWidget);
      }

      operationWidgetsSignatureRef.current = nextSignature;
      cm.scrollTo(prevScroll.left, prevScroll.top);
    });
  }, [state.documentAST, state.body.operationName, state.body.query]);

  // Keep active operation synced with cursor position and execute operation at cursor on Ctrl+Enter / Cmd+Enter
  useEffect(() => {
    const cm = editorRef.current?.getCodeMirror();
    if (!cm) {
      return;
    }

    const handleCursorActivity = (doc: Editor) => {
      const currentState = latestStateRef.current;
      const offset = doc.indexFromPos(doc.getCursor());
      const opAtCursor = findOperationAtOffset(currentState.documentAST, offset);
      const opName = opAtCursor?.name?.value;
      if (opName && opName !== currentState.body.operationName) {
        const content = getGraphQLContent(currentState.body, undefined, opName);
        onChangeRef.current(content);
        setState(prevState => ({
          ...prevState,
          body: { ...prevState.body, operationName: opName },
        }));
      }
    };

    const handleKeyDown = (doc: Editor, event: KeyboardEvent) => {
      const isRunShortcut = (event.ctrlKey || event.metaKey) && event.key === 'Enter' && !event.shiftKey && !event.altKey;
      if (!isRunShortcut) {
        return;
      }

      // Prevent CodeMirror from inserting a newline and prevent RequestUrlBar from double-sending
      // @ts-expect-error -- CodeMirror internal flag
      event.codemirrorIgnore = true;
      event.preventDefault();
      event.stopPropagation();

      const liveQuery = doc.getValue();
      const offset = doc.indexFromPos(doc.getCursor());
      let liveAST = latestStateRef.current.documentAST;
      try {
        liveAST = parse(liveQuery);
      } catch {
        // Fallback to last parsed AST if query has a syntax error
      }

      const opDefs = liveAST?.definitions.filter(isOperationDefinition) || [];
      const opAtCursor = findOperationAtOffset(liveAST, offset);
      let targetOpName = latestStateRef.current.body.operationName || '';
      if (opAtCursor) {
        targetOpName = opAtCursor.name?.value || '';
      } else if (opDefs.length === 1) {
        targetOpName = opDefs[0].name?.value || '';
      }

      executeOperationRef.current(targetOpName);
    };

    cm.on('cursorActivity', handleCursorActivity);
    cm.on('keydown', handleKeyDown);
    return () => {
      cm.off('cursorActivity', handleCursorActivity);
      cm.off('keydown', handleKeyDown);
    };
  }, []);
  const changeVariables = (variablesInput: string) => {
    try {
      const variables = JSON.parse(variablesInput || '{}');

      const content = getGraphQLContent(state.body, undefined, operationName, variables);
      onChange(content);
      setState(state => ({
        ...state,
        body: { ...state.body, variables },
        variablesSyntaxError: '',
      }));
    } catch (err) {
      setState(state => ({ ...state, variablesSyntaxError: err.message }));
    }
  };
  const changeQuery = (query: string) => {
    try {
      const documentAST = parse(query);
      const operations = documentAST.definitions.filter(isOperationDefinition)?.map(def => def.name?.value || '');
      // default to first operation when none selected
      let operationName = state.body.operationName || operations[0] || '';
      if (operations.length && state.body.operationName) {
        const operationsChanged = state.operations.join() !== operations.join();
        const operationNameWasChanged = !operations.includes(state.body.operationName);
        if (operationsChanged && operationNameWasChanged) {
          // preserve selection during name change or fallback to first operation
          const oldPosition = state.operations.indexOf(state.body.operationName);
          operationName = operations[oldPosition] || operations[0] || '';
        }
      }

      if (!operationName) {
        delete state.body.operationName;
      }

      const content = getGraphQLContent(state.body, query, operationName);
      onChange(content);

      setState(state => ({
        ...state,
        documentAST,
        body: { ...state.body, query, operationName },
        operations,
      }));
    } catch (error) {
      console.warn('failed to parse', error);
      setState(state => ({
        ...state,
        documentAST: null,
        body: { ...state.body, query, operationName: query ? state.body.operationName : 'Operations' },
        operations: query ? state.operations : [],
      }));
    }
  };

  const renderSchemaFetchMessage = () => {
    if (!request.url) {
      return '';
    }
    if (schemaIsFetching) {
      return 'fetching schema...';
    }
    if (schemaLastFetchTime > 0) {
      return (
        <span>
          schema fetched <TimeFromNow timestamp={schemaLastFetchTime} />
        </span>
      );
    }
    return <span>schema not yet fetched</span>;
  };

  const loadAndSetLocalSchema = async () => {
    const options: OpenDialogOptions = {
      title: 'Import GraphQL introspection schema',
      buttonLabel: 'Import',
      properties: ['openFile'],
      filters: [
        // @ts-expect-error https://github.com/electron/electron/pull/29322
        {
          extensions: ['', 'json'],
        },
      ],
    };
    const { canceled, filePaths } = await window.dialog.showOpenDialog(options);
    if (canceled) {
      return;
    }
    try {
      const filePath = filePaths[0]; // showOpenDialog is single select
      const file = readFileSync(filePath);
      const content = JSON.parse(file.toString());
      if (!content.data) {
        throw new Error('JSON file should have a data field with the introspection results');
      }
      setSchema(buildClientSchema(content.data));
      setSchemaLastFetchTime(Date.now());
      setSchemaFetchError(undefined);
      setSchemaIsFetching(false);
    } catch (err) {
      console.log('[graphql] ERROR: Failed to fetch schema', err);
      setSchemaFetchError({
        message: `Failed to fetch schema: ${err.message}`,
        response: null,
      });
      setSchemaIsFetching(false);
    }
  };

  const {
    hideSchemaFetchErrors,
    variablesSyntaxError,
    activeReference,
    explorerVisible,
  } = state;

  const variableTypes: Record<string, GraphQLNonNull<any>> = {};
  if (schema) {
    const operationDefinitions = state.documentAST?.definitions.filter(isOperationDefinition);
    operationDefinitions?.forEach(({ variableDefinitions }) => {
      variableDefinitions?.forEach(({ variable, type }) => {
        const inputType = typeFromAST(schema, type as NonNullTypeNode);
        if (inputType) {
          variableTypes[variable.name.value] = inputType;
        }
      }
      );
    });
  }

  // Create portal for GraphQL Explorer
  let graphQLExplorerPortal: React.ReactPortal | null = null;
  const explorerContainer = document.querySelector('#graphql-explorer-container');
  guard(explorerContainer, 'Failed to find #graphql-explorer-container');
  if (explorerContainer) {
    graphQLExplorerPortal = ReactDOM.createPortal(
      <GraphQLExplorer
        schema={schema}
        key={schemaLastFetchTime}
        visible={explorerVisible}
        reference={activeReference}
        handleClose={() => setState(state => ({ ...state, explorerVisible: false }))}
      />,
      explorerContainer
    );
  }

  const handleClickReference = useCallback((reference: Maybe<ActiveReference>, event: MouseEvent) => {
    event.preventDefault();
    if (reference) {
      setState(prevState => ({
        ...prevState,
        explorerVisible: true,
        activeReference: reference,
      }));
    }
  }, []);

  const graphqlOptions = useMemo<{
    hintOptions: ShowHintOptions;
    infoOptions: GraphQLInfoOptions;
    jumpOptions: ModifiedGraphQLJumpOptions;
    lintOptions: LintOptions;
  } | undefined>(() => {
    if (!schema) {
      return undefined;
    }
    return {
      hintOptions: {
        schema,
        completeSingle: false,
      },
      infoOptions: {
        schema,
        renderDescription: text => `<div class="markdown-preview__content">${markdownToHTML(text)}</div>`,
        onClick: handleClickReference,
      },
      jumpOptions: {
        schema,
        onClick: handleClickReference,
      },
      lintOptions: {
        schema,
      },
    };
  }, [handleClickReference, schema]);

  // Handle Ctrl+Click / Cmd+Click directly on GraphQL tokens so it always opens
  // documentation instead of triggering CodeMirror's multi-cursor selection.
  useEffect(() => {
    const cm = editorRef.current?.getCodeMirror();
    if (!cm || !graphqlOptions?.jumpOptions) {
      return;
    }

    const handleMouseDown = (doc: Editor, event: MouseEvent) => {
      if (!(event.ctrlKey || event.metaKey) || event.button !== 0) {
        return;
      }
      const pos = doc.coordsChar({ left: event.clientX, top: event.clientY });
      const token = doc.getTokenAt(pos, true);
      const docWithHelpers = doc as Editor & {
        getHelper?: (
          p: { line: number; ch: number },
          type: string,
        ) => ((t: unknown, opts: ModifiedGraphQLJumpOptions, editor: Editor) => Maybe<ActiveReference>) | undefined;
        state?: { jump?: { destination?: Maybe<ActiveReference> } };
      };
      const getDestination = docWithHelpers.getHelper?.(pos, 'jump');
      const destination = getDestination?.(token, graphqlOptions.jumpOptions, doc);
      if (destination) {
        // @ts-expect-error -- CodeMirror internal flag to prevent multi-cursor addSelection
        event.codemirrorIgnore = true;
        event.preventDefault();
        event.stopPropagation();
        if (docWithHelpers.state?.jump) {
          docWithHelpers.state.jump.destination = null;
        }
        handleClickReference(destination, event);
      }
    };

    cm.on('mousedown', handleMouseDown);
    return () => {
      cm.off('mousedown', handleMouseDown);
    };
  }, [graphqlOptions, handleClickReference]);
  const canShowSchema = schema && !schemaIsFetching && !schemaFetchError && schemaLastFetchTime > 0;
  return (
    <div className="graphql-editor">
      <Toolbar>
        <Dropdown
          aria-label='Operations Dropdown'
          isDisabled={!state.operations.length}
          triggerButton={
            <DropdownButton className="btn btn--compact">
              {state.body.operationName || 'Operations'}
            </DropdownButton>
          }
        >
          {state.operations.map(operationName => (
            <DropdownItem
              key={operationName}
              aria-label={`Operation ${operationName}`}
            >
              <ItemContent
                label={operationName}
                onClick={() => changeOperationName(operationName)}
              />
            </DropdownItem>
          ))}
        </Dropdown>
        <Dropdown
          aria-label='Schema Dropdown'
          triggerButton={
            <DropdownButton
              className="btn btn--compact"
              disableHoverBehavior={false}
              removeBorderRadius
            >
              <span>schema <i className="fa fa-wrench" /></span>
            </DropdownButton>
          }
        >
          <DropdownItem aria-label='Show Documentation'>
            <ItemContent
              isDisabled={!canShowSchema}
              icon="file-code-o"
              label="Show Documentation"
              onClick={() => {
                setState(state => ({ ...state, explorerVisible: true }));
              }}
            />
          </DropdownItem>
          <DropdownSection
            aria-label='Remote GraphQL Schema Section'
            title="Remote GraphQL Schema"
          >
            <DropdownItem aria-label='Refresh Schema'>
              <ItemContent
                stayOpenAfterClick
                icon={`refresh ${schemaIsFetching ? 'fa-spin' : ''}`}
                label="Refresh Schema"
                onClick={async () => {
                  // First, "forget" preference to hide errors so they always show
                  // again after a refresh
                  setState(state => ({ ...state, hideSchemaFetchErrors: false }));
                  setSchemaIsFetching(true);
                  const newState = await fetchGraphQLSchemaForRequest({
                    requestId: request._id,
                    environmentId,
                    url: request.url,
                  });
                  setSchemaFetchError(newState?.schemaFetchError);
                  if (newState?.schema) {
                    setSchema(newState.schema);
                    setSchemaLastFetchTime(Date.now());
                  }
                  setSchemaIsFetching(false);
                }}
              />
            </DropdownItem>
            <DropdownItem aria-label='Automatic Fetch'>
              <ItemContent
                stayOpenAfterClick
                icon={`toggle-${automaticFetch ? 'on' : 'off'}`}
                label={
                  <>
                    <span style={{ marginRight: '10px' }}>Automatic Fetch</span>
                    <HelpTooltip>Automatically fetch schema when request URL is modified, once the request has been sent</HelpTooltip>
                  </>
                }
                onClick={() => {
                  setAutoFetch(!automaticFetch);
                }}
              />
            </DropdownItem>
          </DropdownSection>

          <DropdownSection
            aria-label="Local GraphQL Schema Section"
            title="Local GraphQL Schema"
          >
            <DropdownItem aria-label='Load schema from JSON'>
              <ItemContent
                icon="file-code-o"
                label={
                  <>
                    <span style={{ marginRight: '10px' }}>Load schema from JSON</span>
                    <HelpTooltip>
                      Run <i>apollo-codegen introspect-schema schema.graphql --output schema.json</i> to
                      convert GraphQL DSL to JSON.
                    </HelpTooltip>
                  </>
                }
                onClick={() => {
                  setState(state => ({ ...state, hideSchemaFetchErrors: false }));
                  loadAndSetLocalSchema();
                }}
              />
            </DropdownItem>
          </DropdownSection>
        </Dropdown>
      </Toolbar>

      <div className="graphql-editor__query">
        <CodeEditor
          id="graphql-editor"
          ariaLabel="GraphQL query"
          ref={editorRef}
          dynamicHeight
          showPrettifyButton
          uniquenessKey={uniquenessKey ? uniquenessKey + '::query' : undefined}
          defaultValue={requestBody.query || ''}
          className={className}
          onChange={changeQuery}
          mode="graphql"
          placeholder=""
          hintOptions={graphqlOptions?.hintOptions}
          infoOptions={graphqlOptions?.infoOptions}
          jumpOptions={graphqlOptions?.jumpOptions}
          lintOptions={graphqlOptions?.lintOptions}
        />
      </div>
      {state.documentAST?.definitions.filter(isOperationDefinition)
        .find(def => (def.name?.value || '') === (state.body.operationName || def.name?.value || ''))?.operation === 'subscription' && (
        <div className="notice info text-left pad-sm txt-sm">
          A subscription runs over a WebSocket: make a WebSocket request to the server&apos;s ws:// or wss:// address, and put this in its GraphQL tab.
        </div>
      )}
      <div className="graphql-editor__schema-error">
        {!hideSchemaFetchErrors && schemaFetchError && (
          <div className="notice error margin no-margin-top margin-bottom-sm">
            <div className="pull-right">
              <button
                className="icon"
                aria-label="Dismiss"
                onClick={() => setState(state => ({ ...state, hideSchemaFetchErrors: true }))}
              >
                <i className="fa fa-times" />
              </button>
            </div>
            {schemaFetchError.message}
            <br />
          </div>
        )}
      </div>
      <div className="graphql-editor__meta">
        {renderSchemaFetchMessage()}
      </div>
      <h2 className="no-margin pad-left-sm pad-top-sm pad-bottom-sm">
        Query Variables
        <HelpTooltip className="space-left">
          Variables to use in GraphQL query <br />
          (JSON format)
        </HelpTooltip>
        {variablesSyntaxError && (
          <span className="text-danger italic pull-right">{variablesSyntaxError}</span>
        )}
      </h2>
      <div className="graphql-editor__variables">
        <CodeEditor
          id="graphql-editor-variables"
          ariaLabel="GraphQL variables"
          dynamicHeight
          enableNunjucks
          uniquenessKey={uniquenessKey ? uniquenessKey + '::variables' : undefined}
          showPrettifyButton={false}
          defaultValue={jsonPrettify(JSON.stringify(requestBody.variables))}
          className={className}
          getAutocompleteConstants={() => Object.keys(variableTypes)}
          lintOptions={{
            variableToType: variableTypes,
          }}
          noLint={!variableTypes}
          onChange={changeVariables}
          mode="graphql-variables"
          placeholder=""
        />
      </div>
      <div className="pane__footer">
        <button className="pull-right btn btn--compact" onClick={beautifyRequestBody}>
          Prettify GraphQL
        </button>
      </div>

      {graphQLExplorerPortal}
    </div>
  );
};
