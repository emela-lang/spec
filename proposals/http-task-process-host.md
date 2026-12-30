---
title: A task of an HTTP service can use ProcessHost
authors: [Alliana]
status: accepted
issue:
touches: [lib.http-service, api.std.http]
requires: []
related: [http-service, host-kinds, host-side-effects]
pr: 178
decided: 2026-12-30
implementation: emela-lang/emela#1745
---

# A task of an HTTP service can use ProcessHost

## Summary

The tasks that the fn of an HTTP service starts with Spawn can have the host kind ProcessHost in their R, as the fn itself can. In the type of `Http.serve`, `Spawn[F, { Async }]` becomes `Spawn[F, { Async, ProcessHost }]`.

## Motivation

`[lib.http-service]` says that a task started with Spawn "can open the System handlers it uses". `SystemEnv`, `SystemFileSystem`, `SystemStdout` and the other handlers of a process require ProcessHost (`[lib.layers]`), and the R of the tasks in the type of `serve` does not have it. The R of a task is contained in the R of its Spawn (`[task.background]`), so such a task is rejected:

```emel
import Std.Env.{Env, SystemEnv}
import Std.Http
import Std.Http.Request.{Request}
import Std.Http.Response.{Response}
import Std.Task.{Spawn}

@entry(Http.serve)
pub fn app(req: Request) -> Response uses { Spawn[{}, { Async, ProcessHost }] } {
  bg <- Spawn
  bg.start(|| {
    with SystemEnv {
      env <- Env
      _ = dbg(env.get("HOME") == None)
      ()
    }
  })
  Response.new(200, "ok")
}
```

With 0.30.0-dev this is E5105 (`` `app` does not fit `Http.serve` ``). The fn itself can open the same handler, because `serve` gives it ProcessHost. The tasks run in the same launch, on the same host.

`host-kinds` added ProcessHost to the fn and did not change the R of the tasks.

## Proposal

```emel
pub fn serve[E, F](
  app: fn(Request) -> Response fails E uses {
    Spawn[F, { Async, ProcessHost }],
    Async,
    ProcessHost,
  },
  incoming: Incoming,
) -> Outgoing
  uses { Async, ProcessHost }
```

An app whose tasks need only Async still writes `Spawn[{}, { Async }]`: a requirement `Spawn[E1, R1]` is satisfied by `Spawn[E2, R2]` with E1 ⊆ E2 and R1 ⊆ R2 (`[task.background]`).

## Diagnostics

None added or changed.

## Compatibility

Every app that is accepted now is accepted, with the same meaning. A program that calls `Http.serve` from an export written by hand passes an app under the same rule. A program that wraps `serve` in a function of its own and writes the type of `app` can keep the type it has.

## Implementation

- `emela-core`: the types of `serve` and of the private fn `launch` in `lib/std/http.emel`.

A prototype of the bundled library with this change, read through `EMELA_LIB_DIR`: the program of the Motivation checks and builds for js and wasm. On js, a request to it is answered with 200, and its task reads the environment variable. The wasm build was not run. The same app with `Spawn[{}, { Async }]`, whose task opens no handler of a process, still checks.

## Alternatives

- **Keep the type, and limit the sentence** to the handlers that do not require ProcessHost. A task that writes a file or reads an environment variable after the response would have to receive what it needs from the fn, although nothing about the host prevents it.

## Prior art

None. The proposal corrects the type of one function.

## Open questions

## Decision

Adopted by Allianaab2m without the approval of the language's author or of two members of the Core team.
