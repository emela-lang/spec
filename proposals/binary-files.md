---
title: Whole files as Bytes in Std.FileSystem
authors: [Nyanziba]
status: draft
issue:
touches: [lib.layers, api.std.file-system, target.wasm.external]
requires: []
related: [bytes, native-bytes-boundary, stdout-stderr, std-process]
---

# Whole files as Bytes in Std.FileSystem

## Summary

`FileSystem` gains `read_bytes`, `write_bytes` and `append_bytes`. Text and bytes are two views of the same files, including in tests. `TestFiles` becomes opaque so a test can store arbitrary bytes and check how a program handles invalid UTF-8.

## Motivation

A file contains the three bytes `41 00 ff`. A copy must contain those three bytes. The following expression fails at the read because `ff` cannot occur in UTF-8.

```emel
fs.write_text(destination, fs.read_text(source))
```

Encoding the result of `read_text` cannot recover bytes that it never returns. Encoding the file as hexadecimal before reading it would change the format on disk. A program that reads an image, a compressed file or a point cloud needs to work on the original file.

`Std.Bytes` already represents the data and `Std.FileSystem` already handles paths and errors. The missing step is getting those bytes across the file boundary. A host function supplied by a Pome cannot fill the gap on WASM (`[target.wasm.external]`).

## Proposal

```emel
import Std.FileSystem.{FileSystem}

fn copy(source: String, destination: String) {
  fs <- FileSystem
  fs.write_bytes(destination, fs.read_bytes(source))
}
```

The three new operations of `FileSystem` are suspending. Each can fail with `FileNotFound`, `FileAccessDenied`, `IsADirectory` or `FileSystemFailure`. Their full declarations are in `[lib.layers]`.

- `read_bytes(path)` returns all the bytes in order. It does not decode text. More than 2,147,483,647 bytes cannot fit the `Int` size of a single `Bytes`. The read fails with `FileSystemFailure` in that case, even if the size becomes known only while reading.
- `write_bytes(path, data)` creates or truncates the file and writes `data`.
- `append_bytes(path, data)` creates the file if absent and writes `data` at its end.

A zero byte, a byte order mark and a line ending all survive a copy unchanged. The text operations keep their rules, including the restriction on U+0000 in `read_text` on native. There is no new guarantee of atomic replacement, nor an operation here for opening a file or reading a range.

### Testing both views together

```emel
import Std.Bytes
import Std.FileSystem
import Std.FileSystem.{FileSystem, TestFileSystem}
import Std.State

@test
fn one_file() {
  start = FileSystem.test_files([("a", "A")])
  (data, end) = State.run(
    start,
    || with TestFileSystem {
      fs <- FileSystem
      fs.append_bytes("a", Bytes.hex("00ff"))
      fs.read_bytes("a")
    },
  )
  assert data == Bytes.hex("4100ff")
  assert end.text("a") == None
}
```

A subsequent `read_text("a")` fails with `InvalidText`. The pure query `text` gives `None` for invalid text or a missing file. `bytes` distinguishes them. `paths` lists the files in path order. The functions `test_files`, `add_bytes` and `add_directory` build the initial state. Their signatures and the rules for conflicts are in `[api.std.file-system]`.

Two states with the same files, contents and directories are equal. Showing a state gives an expression that builds it, for example `FileSystem.test_files([]).add_bytes("b.bin", Bytes.hex("00ff")).add_directory("d")`.

### Typing rules

No new rules. A function that only reads bytes never has to handle `InvalidText`. The new operations use the existing effect and its handlers.

## Diagnostics

- No new diagnostics. A handler missing the operations is E4001 (`[diag.list]`).

## Compatibility

This is a breaking change for a minor release, proposed for 0.30.0 on JS, WASM and native. It is not an additive patch. An experimental switch on a caller would not make an existing handler implement three more operations.

- A user-defined handler of `FileSystem` must implement the three operations. The proposed change to handler bodies in [emela#1208](https://github.com/emela-lang/emela/pull/1208) would also require users to edit their handlers. If both changes are adopted, releasing them together would allow one migration.
- A program that constructs, matches or reads the fields of the old record must change. Replace `TestFiles(files: pairs, directories: [])` with `FileSystem.test_files(pairs)`. Add an empty directory with `.add_directory("d")`. To check a file use `after.text(path)` or `after.bytes(path)`. To check the entire state compare it with a state built by the same functions.
- A survey of Emela sources on the default branches of 33 public repositories found no user-defined handler of `FileSystem`. Two test files in [btemel](https://github.com/Nyanziba/btemel) constructed `TestFiles`. This does not cover private code or other branches. The bundled tests and the notes example also need the migration.
- In the WASM prototype, `read_text` also fails with `FileSystemFailure` when it detects a size above 2,147,483,647 bytes before allocating the buffer. The previous WASM implementation could not fit both the input and its UTF-8 copy in memory at that size.

## Implementation

- In `emela-core`, implement the test state with a map from paths to bytes and a set of directories. A stand-alone prototype covering this state and additional operations on opened files passed 45 tests on each of JS, WASM and native. These exercised the test handler. They do not establish that a host can read a large file.
- In the JS and C hosts of `Std.FileSystem`, pass bytes with their length. Check the size before allocating when known, and also check how much was actually read.
- In `emela-codegen-wasm`, reuse the WASI file streams, skipping UTF-8 validation for byte reads. Test the real and test handlers with the same inputs on all three targets.

## Alternatives

- **A separate effect for binary files.** This preserves user handlers. It also lets `with Process(), TestFileSystem` replace only the text operations, so a call that reads bytes could still reach the real disk. The choice of a handler for one path should cover both views. A separate `Files` effect remains an alternative if preserving handlers takes precedence.
- **Keep the record and add a second list of files.** A path could then name different contents in the two lists. Adding a field also breaks constructors and exhaustive patterns. An opaque state leaves its representation free to change.
- **Accept an enum of file and directory entries.** It makes initial states concise but adding an entry kind can break exhaustive matches. Functions allow new ways to build the same state.
- **Leave the effect unchanged.** [stdout-stderr](stdout-stderr.md) avoided adding operations to `Console` and [std-process](std-process.md) avoided adding `args` to `Env`. Both considered existing handlers and the ability to replace operations independently. [The discussion of file locks](https://github.com/emela-lang/emela/issues/616#issuecomment-6922229445) makes the same compatibility point. Here, replacing text and byte access independently is precisely what can split a single file in two.

## Prior art

- Separate whole-file reads returning bytes or validated text are provided by Rust's [fs::read](https://doc.rust-lang.org/std/fs/fn.read.html) and [fs::read_to_string](https://doc.rust-lang.org/std/fs/fn.read_to_string.html).
- A test file system with bytes as the contents of each file is provided by Go's [testing/fstest.MapFS](https://pkg.go.dev/testing/fstest#MapFile).

## Open questions

- Is the break for user-defined handlers acceptable in 0.30.0, or should the operations be on a separate effect?
- Should a 0.29.x patch first expose the text-only construction and lookup functions and deprecate direct use of the record?
