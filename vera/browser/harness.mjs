#!/usr/bin/env node
// harness.mjs — Node.js test harness for running compiled Vera WASM
// with the JavaScript runtime.  Used by tests/test_browser.py for
// parity testing against Python/wasmtime.
//
// Usage:
//   node vera/browser/harness.mjs module.wasm
//   node vera/browser/harness.mjs module.wasm --fn myFunc
//   node vera/browser/harness.mjs module.wasm --fn myFunc --fn-args-file args.json
//   node vera/browser/harness.mjs module.wasm --stdin "line1\nline2"
//   node vera/browser/harness.mjs module.wasm --stdin-file input.bin
//   node vera/browser/harness.mjs module.wasm --prompt-file answers.json
//   node vera/browser/harness.mjs module.wasm --args "a,b,c"
//   node vera/browser/harness.mjs module.wasm --env "KEY=val,FOO=bar"
//
// Output: JSON on stdout:
//   { "stdout": "...", "stderr": "...", "state": { "Int": 0 },
//     "exitCode": null, "error": null, "trapKind": null, "fix": null,
//     "value": null, "exports": [...] }

import { readFileSync } from 'fs';
import { initFromBytes, call, getStdout, getStderr, getState, getExitCode, getExports } from './runtime.mjs';

function parseArgs() {
  const argv = process.argv.slice(2);
  const result = {
    wasmPath: null, fn: null, fnArgs: [], stdin: null, prompts: null, args: null, env: null,
  };

  let i = 0;
  if (i < argv.length && !argv[i].startsWith('--')) {
    result.wasmPath = argv[i];
    i++;
  }

  while (i < argv.length) {
    if (argv[i] === '--fn' && i + 1 < argv.length) {
      result.fn = argv[i + 1];
      i += 2;
    } else if (argv[i] === '--stdin' && i + 1 < argv.length) {
      result.stdin = argv[i + 1].split('\\n');
      i += 2;
    } else if (argv[i] === '--stdin-file' && i + 1 < argv.length) {
      // The file's bytes as they are, the program's standard input: a NUL
      // and a byte that is not UTF-8 included, and input too large for a
      // command line (Windows refuses one over 32,767 characters).
      result.stdin = new Uint8Array(readFileSync(argv[i + 1]));
      i += 2;
    } else if (argv[i] === '--prompt-file' && i + 1 < argv.length) {
      // A JSON array of what a browser's `prompt()` answers, in order: a
      // string is a line typed, `null` a cancelled prompt.
      result.prompts = JSON.parse(readFileSync(argv[i + 1], 'utf8'));
      i += 2;
    } else if (argv[i] === '--args' && i + 1 < argv.length) {
      result.args = argv[i + 1].split(',');
      i += 2;
    } else if (argv[i] === '--env' && i + 1 < argv.length) {
      result.env = {};
      for (const pair of argv[i + 1].split(',')) {
        const eq = pair.indexOf('=');
        if (eq > 0) result.env[pair.slice(0, eq)] = pair.slice(eq + 1);
      }
      i += 2;
    } else if (argv[i] === '--fn-args-file' && i + 1 < argv.length) {
      // The function's arguments as values, a JSON array: a number is an f64
      // or an i32, and `{"i64": "-5"}` an i64 in the digits BigInt writes (a
      // JSON number holds no i64).  Whoever writes the file has read the text
      // (`vera.codegen.api.host_arguments`).
      result.fnArgs = JSON.parse(readFileSync(argv[i + 1], 'utf8')).map(argumentValue);
      i += 2;
    } else if (argv[i] === '--') {
      throw new Error(
        'the harness reads no argument text: give the arguments as values with --fn-args-file');
    } else {
      i++;
    }
  }
  return result;
}

function argumentValue(given) {
  if (typeof given === 'number') return given;
  if (typeof given === 'string') {
    // `call()` cannot tell a `String` parameter from any other (#2136).
    throw new Error(
      `--fn-args-file: ${JSON.stringify(given)} is a string, and the harness cannot pass one: `
      + 'the module does not say which parameter is a String. '
      + 'Call the function from a main that holds the text, and run main.');
  }
  const value = BigInt(given.i64);
  if (String(value) !== given.i64) {
    throw new Error(`--fn-args-file: ${JSON.stringify(given)} is no i64 as BigInt writes one`);
  }
  return value;
}

async function main() {
  const config = parseArgs();
  if (!config.wasmPath) {
    process.stderr.write('Usage: node harness.mjs <module.wasm> [options]\n');
    process.exit(1);
  }

  const bytes = readFileSync(config.wasmPath);
  const options = {};
  if (config.stdin) options.stdin = config.stdin;
  if (config.args) options.args = config.args;
  if (config.env) options.env = config.env;
  if (config.prompts) {
    // Node has no `prompt()`: stand in for a browser's with the answers
    // given, and fail the run if the program asks for one more.
    const answers = [...config.prompts];
    globalThis.prompt = () => {
      if (answers.length === 0) throw new Error('prompt() called with no answer left');
      return answers.shift();
    };
  }

  await initFromBytes(bytes, options);

  const fnName = config.fn || 'main';
  let error = null;
  let trapKind = null;
  let fix = null;
  let value = undefined;

  try {
    value = call(fnName, ...config.fnArgs);
  } catch (e) {
    error = e.message || String(e);
    // #1479: a named trap carries its kind and Fix paragraph.
    if (e && typeof e.kind === 'string') {
      trapKind = e.kind;
      fix = e.fix;
    }
  }

  // Serialize BigInt values for JSON
  const serializedValue = typeof value === 'bigint' ? Number(value) : value ?? null;

  const output = {
    stdout: getStdout(),
    stderr: getStderr(),
    state: getState(),
    exitCode: getExitCode(),
    error,
    trapKind,
    fix,
    value: serializedValue,
    exports: getExports(),
  };

  process.stdout.write(JSON.stringify(output));
}

main().catch(e => {
  process.stderr.write(`Harness error: ${e.message}\n`);
  process.exit(2);
});
