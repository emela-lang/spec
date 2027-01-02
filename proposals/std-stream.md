---
title: Bounded read ahead and chunked sequences in Std.Stream
authors: [Nyanziba]
status: draft
touches: [lib.layers, api.std.stream (new), api.std.stream.overflow (new)]
requires: [generator, concurrency-primitives, bytes]
related: [semaphore-queue]
---

# Bounded read ahead and chunked sequences in Std.Stream

## Summary

`Std.Stream` buffers a sequence with a limit on outstanding reads and keeps source order, errors and cleanup. An optional strategy can inspect an incoming element when the queue is full, choose which element to keep, wait for space or stop with a typed error. The module also walks pages with a continuation token and groups elements or bytes without collecting the entire sequence.

## Motivation

A consumer processing one page of a listing can overlap its work with fetching the next one. A plain `for` requests the next element only after its body finishes. In `for item <- source { queue.offer(item) }` the producer can fetch an extra element before blocking on a full queue. For a page of a remote listing this can mean an extra network request.

A producer that fails as a task interrupts the consumer even while values are waiting in the queue. Coordinating the bound, the order of failures and the lifetime of the task at each call site is error-prone.

The right action on overflow can depend on the element. An application may skip a progress update, yet need to report that a final notification could not be queued. It should be able to test that decision on its own and use it with several sources. A listing or a binary transfer, on the other hand, needs every element.

## Proposal

```emel
import Std.Seq
import Std.Stream

fn batches(xs: List[Int]) -> List[List[Int]] {
  xs |> Seq.from_list |> Stream.buffer(capacity: 2) |> Stream.chunks(size: 3) |> Seq.to_list
}
```

### Syntax

The modules are imported with `import Std.Stream` and `import Std.Stream.Overflow`. They use existing function and generator syntax. A caller can pass a function directly or use `Overflow.choose` to combine strategies.

```emel
import Std.Seq
import Std.Stream
import Std.Stream.Overflow.{BufferOverflow, Full}

type Event(required: Bool, value: Int)

fn required(full: Full[Event]) -> Bool {
  full.incoming.required
}

fn consume(events: List[Event]) -> List[Int] fails BufferOverflow {
  policy = Overflow.choose(required, Overflow.reject, Overflow.drop_newest)
  events
    |> Seq.from_list
    |> Stream.buffer_with(capacity: 2, overflow: policy)
    |> Seq.map(|event| event.value)
    |> Seq.to_list
}
```

### Meaning

The rules and signatures are in `[api.std.stream]` and `[api.std.stream.overflow]`. The default `buffer` reserves space before asking for an element. A consumer can use zero capacity for demand-only traversal, or choose a positive capacity to overlap waits. The limit applies to elements requested by one buffer. The consumer can count pages instead of items by having its source yield a whole page as one element.

The separate `buffer_with` lets a strategy see the incoming element. A positive capacity limits the queue, and the producer can hold one more element. The strategy runs only when that element cannot fit. Merely filling the last place leaves the source free to finish normally. Zero capacity bypasses both the queue and the strategy.

`Overflow.wait` holds the incoming element until space opens. `drop_oldest` makes room for it and `drop_newest` discards it. `reject` fails with `BufferOverflow` carrying the capacity. A caller can also raise an application error. The producer waits for the strategy to finish before reading again. If the consumer makes room in the meantime, `DropOldest` can keep both the queued elements and the incoming one. Failure stops the producer and closes the source. The consumer receives the retained elements in order before the failure.

A token, including one on an empty page, determines whether pagination continues. A partial group is yielded only on normal completion. Applying `rechunk` before `buffer` bounds the bytes in buffered values by the product of the two arguments. A source can still retain the input it is splitting.

### Typing rules

The functions of `Std.Stream` return the sequence type of `[api.std.seq]`. The returned function has the errors and requirements of its source or page fetcher. In `buffer_with` they also include those of the strategy, a function of type `fn(Full[A]) -> Decision fails E uses { R }`. The result of `choose` has the same shape and includes the errors and requirements of the predicate and both branches. Only the selected branch runs. A strategy can, for example, count discarded elements using `State`. Internal queues and tasks introduce no requirement for a host or for `Async`.

## Diagnostics

No diagnostic changes. A negative capacity or a nonpositive chunk size breaks a precondition and is a defect (`[lib.api-rules]`).

## Compatibility

Adding the two modules under `Std` reserves no file names. Programs that do not import it keep their meaning. No existing sequence function changes.

## Implementation

The prototype adds two sources to the bundled modules of `emela-core`. In `buffer` the producer reserves a place before `next`. In `buffer_with` it tries to enqueue the value and calls the strategy only if that fails. A bounded queue of tokens gives a ready consumer a turn even when a synchronous source keeps dropping elements. Both producers close the value queue on completion and return an `Exit` to the consumer. The consumer joins it after draining the queue. A scoped group closes the producer on early exit. The sequence operations need no new intrinsics or target-specific code.

A test with a slow consumer waits for the producer to use both places in a buffer of capacity two. The first item is in the consumer and exactly three upstream requests have started. An early break runs the source release before the consumer continues. Tests of the strategies hold the consumer at the first handoff and check the retained elements, the bound on pending reads, the order of typed failures and cleanup after early exit from an unbounded source. Other tests cover failed sources with queued values, cancellation, pagination across empty pages and byte grouping across arbitrary input boundaries.

## Alternatives

- Collecting the input first excludes unbounded sources and delays the first output.
- Dropping values by default could silently omit objects in a listing or bytes in a transfer. Only an explicit strategy can drop values.
- A fixed set of modes on the buffer cannot inspect the incoming element or propagate an application error. Ordinary functions compose without extending the buffer for each use case.
- A byte limit on arbitrary elements needs a measure of each element, available only after requesting it. `rechunk` gives an explicit bound on the size of each emitted byte sequence.
- Stopping at an empty page loses later results when a service filters a page before returning it.

## Prior art

[Kotlin Flow buffering](https://kotlinlang.org/api/kotlinx.coroutines/kotlinx-coroutines-core/kotlinx.coroutines.flow/buffer.html) separates the producer from the collector. [AWS SDK for Rust pagination](https://docs.aws.amazon.com/sdk-for-rust/latest/dg/paginating.html) exposes successive results through a stream. A [DynamoDB query](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/Query.Pagination.html) can return an empty page with a continuation key.

## Open questions
