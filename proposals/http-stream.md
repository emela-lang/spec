---
title: Streaming binary request and response bodies in Std.Http
authors: [Nyanziba]
status: draft
touches: [ext.decl, lib.layers, target.wasm.external, api.std.http, api.std.http-stream (new), api.std.http.request, api.std.http.response, api.std.platform]
requires: [generator, bytes, handler-member, multi-effect-handler]
related: [http-service]
---

# Streaming binary request and response bodies in Std.Http

## Summary

`Http.send_stream` takes a sequence of Bytes as an upload. It supplies the status, headers and a scoped reader to a callback. `Http.chunks` yields the bytes remaining in the response. `Http.get_stream` handles the common case of a GET with no upload.

## Motivation

An object in storage can start with a byte order mark, contain invalid UTF-8, or exceed the memory available to the client. The text client reads the entire response, strips the mark and fails on invalid UTF-8. Encoding data as text requires agreement from the server and still materializes the body. A transport written at the call site must handle backpressure, cancellation and failed reads even for a simple copy.

A copy can start the destination request as soon as part of the source arrives. It should also be possible to inspect the response status and stop without downloading a large error body.

## Proposal

```emel
import Std.Http.{ConnectionFailed, HttpStream, InvalidUrl}
import Std.Http.Request.{Request, Put}

fn copy(source: String, destination: String) -> Int
  fails InvalidUrl | ConnectionFailed
  uses { HttpStream } {
  Http.get_stream(source, |head| {
    if head.status != 200 {
      head.status
    } else {
      Http.send_stream(Request.new(Put, destination), Http.chunks, |reply| reply.status)
    }
  })
}
```

### Syntax

No new syntax. The declarations and signatures are in `[api.std.http-stream]`. The response callback uses a named effect, and the transport uses a handler member to scope each exchange.

### Meaning

Pass the method, URL and headers in a request with an empty text body. The driver waits for each nonempty write before pulling again. An early reply can end the upload. The callback receives a response with an empty text body. Each read advances one shared cursor. The client imposes no read ahead at the sequence level. Callers can compose the response with other sequence functions. The separate `std-stream` proposal adds bounded read ahead and regrouping of bytes. Leaving the exchange releases the transport even if either side ended early.

The system handler on JS accepts HTTP and HTTPS. A canceled upload reader can precede the arrival of response headers. The handler waits for the request outcome so that it can report an early status such as 413. It returns a redirect to the caller because the sequence may be consumed only once. The test handler records the uploaded parts and returns the response selected by a function of the request, its parts and the request number. A test can inspect a partial upload even when the source failed.

### Typing rules

`HttpStream` is separate from the text effect `Http`. The existing system handler supplies both. The upload and the callback keep their errors and effect requirements. Only the callback receives the inner `ResponseBody` effect. This lets an upload read the response of an enclosing exchange. A capability for a response cannot escape its scope (`[effect.escape]`).

## Diagnostics

No new diagnostics. An unprovided reader in `main` gives E4301. A closure that carries a reader capability out of its scope gives E4405. Reaching a system transport without a binding for the target gives E5001. The rule in `[ext.decl]` applies even when an inner handler replaces the system handler. A portable test provides the test handler directly. A transport problem uses ConnectionFailed, including a broken response after the headers have arrived.

## Compatibility

The operations of `Http`, the text fields of Request and Response, and the HTTP service entry keep their types and behavior. Existing custom text handlers do not need a new member. The two test handlers replace the effects independently. A test that uses both must provide both replacements to avoid using a system client from an enclosing layer.

## Implementation

The prototype uses the existing generator and handler mechanisms. The JS host connects a writer to the request body with a stream that waits for demand. It reads the response one part at a time. A controller aborts pending host work on interruption, and release cancels unread data. A separate test handler requires only State and works on every target.

Tests gate the second upload part on the server receiving the first, and the second download part on the callback consuming the first. They also exercise invalid UTF-8, early exit, interrupted waits, failures after headers and nested exchanges. A local copy of 67,108,901 bytes through a two-part buffer of 65,536-byte parts preserved every byte on both JS hosts. The source paused after 413,188 bytes until the destination saw the first part.

## Alternatives

- A single Bytes value for each body admits binary data but requires the entire body to fit in memory.
- Replacing the text fields with a sum type changes existing programs and handlers.
- Returning a function that owns a live socket makes the caller responsible for closing an unread body on every exit.
- Automatically replaying an upload after a redirect can duplicate effects or send different bytes on the second traversal.

## Prior art

[AsyncRequestBody in the AWS SDK for Java](https://docs.aws.amazon.com/java/api/latest/software/amazon/awssdk/core/async/AsyncRequestBody.html) describes demand and replayability for streamed uploads. The [Undici request body documentation](https://github.com/nodejs/undici/blob/main/README.md#requestduplex) and [Bun streaming requests](https://bun.com/docs/runtime/networking/fetch#streaming-request-bodies) describe host support.

## Open questions
