# 16.10 Runtime profiles `[target.runtime]`

The `asm` (`[target.asm]`) and `wasm` (`[target.wasm]`) targets allow selecting a runtime profile to trade runtime footprint and allowed host capabilities against supported language features. The default profile is `standard`, which preserves every rule of `[target.asm]` and `[target.wasm]`.

## 16.10.1 Profiles and layers `[target.runtime.layers]`

A runtime configuration is composed of four orthogonal layers:

1. **Platform substrate** (`minimal`, `standard_host`, `service_host`): selects the minimal or host entry substrate for the target.
2. **Core runtime engine**: pairs an allocator policy and a scheduler policy.
   - `allocator`: `"none"` (no dynamic heap allocation), `"fixed_pool_rc"` (reference-counted bounded pool of `pool_bytes` bytes; minimum `65536`, default `262144`), or `"perceus_rc"` (unbounded reference counting).
   - `scheduler`: `"none"` (strictly synchronous execution), `"direct_suspend"` (single-strand `suspend fn` continuations without multi-fiber concurrency), or `"async_reactor"` (cooperative multi-fiber concurrency and host completion scheduling).
3. **Host capability layer**: controls which host capabilities are permitted (`process_args`, `process_stdio`, `env`, `filesystem`, `clock`, `random`, `network_tcp`, `http_service`).
4. **Demand layer**: strips unused runtime routines and, under `embedded`, prunes unreachable functions.

Three named presets are defined:

| Profile | Substrate | Default `allocator` | Default `scheduler` | Host capabilities | Dead-function pruning |
|---|---|---|---|---|---|
| `embedded` | `minimal` | `fixed_pool_rc` (`262144` bytes) | `none` | none | enabled |
| `standard` (default) | `standard_host` | `perceus_rc` | `async_reactor` | all supported by the target | disabled |
| `server` | `service_host` | `perceus_rc` | `async_reactor` | all supported by the target | disabled |

`[build.runtime_options]` overrides the core runtime engine (`allocator`, `pool_bytes`, `scheduler`) on top of the selected preset without changing the preset's substrate, capability layer, or dead-function pruning behavior. `pool_bytes` is an integer in the range of `u32` that is at least `65536`, and it is valid only together with `allocator = "fixed_pool_rc"`.

## 16.10.2 Compile-time enforcement `[target.runtime.checks]`

Only constructs reachable from the entry point are checked; unreachable functions do not cause runtime policy errors.

- `allocator = "none"`: It is a compile error if reachable code performs dynamic heap allocation, including constructors with fields, non-empty tuples or lists, arrays, `Bytes` allocations, allocating runtime operations or builtins, handlers, non-empty evidence tables, fibers, or capturing closures (and on `asm`, zero-capture closures; value-held scalar records and tuples on `wasm` that do not allocate on the heap are allowed). Under `allocator = "none"`, `asm` emits no OS heap allocation calls, and `wasm` sets linear memory `maximum` equal to `minimum` with no `memory.grow`.
- `allocator = "fixed_pool_rc"`: Reference-counted allocations are served from and recycled within a bounded pool of `pool_bytes` bytes (at least `65536`, default `262144`). If the program exhausts the pool, it takes the implementation-defined result of `[dyn.memory]` and `[target.unspecified]`.
- `scheduler = "none"`: It is a compile error if reachable code may suspend or uses multi-fiber concurrency (`[task]`, `Exit.attempt`).
- `scheduler = "direct_suspend"`: Single-strand `suspend fn` handlers are allowed. It is a compile error if reachable code uses multi-fiber concurrency (`[task]`, `Exit.attempt`).
- Host capability layer (`embedded`): It is a compile error if reachable code uses any host capability (`process_args`, `process_stdio`, `env`, `filesystem`, `clock`, `random`, `network_tcp`, `http_service`), including `@entry(Http.serve)`. Pure in-process `TestClock` (`Std.Clock.when_stalled`) does not require the `clock` host capability and is allowed.

## 16.10.3 Manifest and CLI selection `[target.runtime.select]`

- `emela build`, `emela run`, `emela test`, and `emela compiler emit` accept `--runtime <embedded|standard|server>`. When omitted, the profile is `[build].runtime` in `Pome.toml`, or `standard` if omitted.
- `[build].runtime` and `[build.runtime_options]` in `Pome.toml` take effect only when building that Pome and are ignored when the Pome is depended on (`[module.pome]`, `[pome.manifest]`). `emela check`, `emela build`, `emela run`, `emela test`, and `emela compiler` validate their syntax and values (E2309).
- Selectable runtime profiles are supported on targets `asm` and `wasm`. Specifying `--runtime` other than `standard`, `[build].runtime` other than `standard`, or a non-empty `[build.runtime_options]` when building for `js` or `native` is a compile error (E2309). `[build].runtime` is checked as written in `Pome.toml`, even when `--runtime` selects another profile.
- `[build].runtime = "embedded"` and `--runtime embedded` are unrelated to the retired `[embedded]` table of `Pome.toml` and the retired `c-embedded`, `--board`, `--embedded-config`, and `flash` CLI options (`[module.pome]`, `[cmd.build]`).
