---
title: Hosts with an event loop of their own on the native target
authors: [bea4dev]
status: implemented
issue:
touches: [ext.c-host, target.native.event-loop]
requires: []
related: [native-target, exhaustion]
pr: 98
decided: 2026-12-30
implementation: emela-lang/emela#1631
---

# Hosts with an event loop of their own on the native target

## Summary

`emela.h` gets two functions. With them, a C host that has an event loop of its own, that of a window for example, can run it on the runtime's thread, while timers, file descriptors and fibers of the program go on.

```c
bool em_run_ready(void);

typedef struct em_wait {
  int fd;
  bool writes;
} em_wait;
size_t em_waits(em_wait *to, size_t cap, int64_t *ms);
```

No Emela source changes.

## Motivation

- A window system usually has a loop that does not return until the application ends. The runtime has one too (`[target.native.event-loop]`), and today only one of them can be on the runtime's thread.
- What a host can do today is to run its loop on another thread, and complete tasks from there. Each event then crosses threads twice. In a UI library for Emela (`antiwebui-emelx`), a round trip took 0.1 to 0.2 ms, and the time from pressing a button until the next frame was ready to draw went from 0.23 ms to 0.07 ms when both loops ran on one thread (Linux x86_64).
- On macOS, the loop of the window system has to run on the first thread of the process. That is the runtime's thread, so another thread is not a way out there.
- The other direction, to register the host's descriptors with the runtime (`em_on_readable`), works only for a host whose loop can be taken apart into descriptors and timers. The loops of macOS cannot.

## Proposal

### Meaning

A host enters its loop inside a callback that it registered with `em_after`, `em_on_readable` or `em_on_writable`, and leaves the loop to return from the callback. Until then the loop of the runtime does not run, and the host does its work with the two functions:

- `em_run_ready` does what iterations of the runtime's loop do, without waiting: it runs the fibers that let the host have a turn, and calls the callbacks of the timers that are due and of the file descriptors that are ready, and delivers the completions from other threads. The work of one call is finite: when fibers let the host have a turn again and again, it returns with more to do. It returns whether the launch goes on. When it returns false, the host leaves its loop.
- `em_waits` tells what the runtime's loop would wait for: file descriptors, and the time until the earliest timer, or no time at all when `em_run_ready` left some work. The host waits for these together with its own events, and then calls `em_run_ready`.

A host completes tasks in its loop as in any callback: a fiber that waits for the task goes on in the call of the completion function.

```c
static void its_loop(em_task *task, void *ctx) {
  while (em_run_ready() && !window_closed()) {
    em_wait waits[8];
    int64_t ms;
    size_t n = em_waits(waits, 8, &ms);
    window_wait(waits, n < 8 ? n : 8, ms); /* an event, one of the descriptors, or the time */
    window_handle_events();                /* completes tasks */
  }
  em_complete_unit(task);
}

// @external(c, "./window.c", "host_loop")
// suspend fn host_loop() -> ()
void host_loop(em_task *task) { em_after(0, task, its_loop, NULL); }
```

The rules:

- Both are called only on the runtime's thread, as the other functions that are not completion functions (`[ext.c-host]`).
- `em_run_ready` reads the clock first. The deadlines of the calls of `em_after` that follow count from there, as from the start of an iteration.
- `em_waits` writes at most `cap` elements to `to`, and returns how many there are. `writes` is true for a descriptor that is waited for until it can be written to, and false until it can be read. The first is a descriptor of the runtime that becomes readable when another thread completes a task. The host does not read from it.
- How much `em_run_ready` does before it returns with more to do is implementation-defined. It is at least one iteration, so a host that calls it again and again gets all of the work done.
- `*ms` is 0 while there is work left, that is, while a fiber waits for a non-blocking iteration. The host then calls `em_run_ready` again without waiting. Otherwise `*ms` is the time until the earliest timer in milliseconds, 0 when it has passed, and -1 when there is none.
- What `em_waits` tells is valid until the next call of a function of `emela.h`, or until Emela code runs.
- While the host is in its loop, the launch is not considered stalled: the callback has not returned, and the host can still complete tasks. So global exhaustion is not found, and fibers that sleep on TestClock are not woken by a stalled launch, until the host leaves its loop.
- Outside of a launch, and once the launch has ended, `em_run_ready` returns false and does nothing.
- During a launch, `em_run_ready` is called only by a callback of `em_after`, `em_on_readable` or `em_on_writable`, and not by an external function that Emela code called, nor by a callback of `em_on_cancel`. There, a fiber is in the middle of a step, and other fibers cannot run. The runtime prints `emela: em_run_ready was called while Emela code is running` to standard error and aborts, as for a call from another thread.

### A loop inside a loop

`em_run_ready` calls callbacks, and such a callback MAY enter a loop of its own and call `em_run_ready` there: a dialog that is open while its window is, for example. The number of loops inside each other is not limited.

- In the inner loop the whole program goes on, not only what the dialog is for. The inner `em_run_ready` does all that the outer one would do, in the same order, and `em_waits` tells the same. This includes the work that the outer call had found and not done yet, so no fiber, timer, file descriptor or completion waits for the inner loop to end.
- Nothing is done twice: a registration is removed before its callback is called.
- The outer loop does not go on before the callback with the inner one returns. Then the outer call of `em_run_ready` goes on where it was, with the value of the clock that was read last, and returns. The events of the host itself are up to the host: a dialog handles those of its window, or lets them wait.
- When the launch ends in an inner loop, `em_run_ready` returns false there, and then in each loop around it, so each host leaves its own.

An external function that opens a dialog is a `suspend fn` for this reason. It registers a callback with `em_after(0, ...)`, as `host_loop` above, and completes its task when the dialog is closed. The fiber that called it waits, and the others go on.

### The order of what runs

The host does not get to decide what runs. `em_run_ready` keeps the order that the runtime's loop has, and has no argument to choose with. What the host decides is when the runtime has a turn, as it does today by how long a callback takes. This keeps the model of spec#46, in which the runtime decides what runs and the host only does I/O: to the program, the loop of the window is one I/O operation that takes as long as the window is open.

### Syntax

None.

### Typing rules

None.

## Diagnostics

None.

## Compatibility

Adds two functions and a type to `emela.h`. A host that does not call them sees no difference.

## Implementation

- `crates/emela-codegen-c/src/emela.h` and `emela_runtime.c`, about 100 lines: `em_run_ready` calls the iteration that the runtime already has, with a timeout of 0. The work that waits for a non-blocking iteration stays in the queue of the runtime while callbacks are called, so that a loop entered in one of them finds it.
- `em_run_ready` returns after the iteration in which 4 ms have passed, a part of a frame.
- It is implemented and used in `calyx-reloaded` of bea4dev/emela, with tests in `crates/emela-driver/tests/targets/c.rs`: a host whose loop is `poll` (`a_host_can_have_a_loop_of_its_own`), and a loop inside a loop while two fibers always have something to do (`loops_of_the_host_nest_and_leave_no_fiber_behind`).

## Alternatives

- **The loop of the host on another thread.** It works today on Linux, with the cost above, and not on macOS.
- **A function that runs one iteration and waits (`em_run_once(ms)`).** The host's own events do not end the wait, so it would have to choose between delay and polling.
- **The descriptors of the host in the runtime's loop.** Not possible for loops that have no descriptors.
- **Replace the loop of the runtime by functions that the host gives.** It covers the same hosts, with a larger interface: the runtime would call the host to register each timer and descriptor.

- **Go on until no fiber waits for a turn.** A fiber that computes for long and lets others have turns all the time would keep the host from its events, and a window from being drawn.
- **No loop inside a loop.** It would be simpler to report the inner call as a mistake of the host. But window systems open dialogs this way, and the host does not always know that a loop is around it: the code that opens a dialog and the code that has the window can be two libraries.
- **A function with which the host says that it will complete nothing more,** so that exhaustion can be found in its loop. It can be added later when it is needed.
- **Room for a handle of Windows in `em_wait`.** The native target does not support Windows (18.1 #39), and `emela.h` can change between versions (`[ext.c-host]`). It is decided with `em_on_readable` when Windows is.

## Prior art

libuv has `uv_backend_fd` and `uv_backend_timeout` to embed its loop in another one, and GLib has `g_main_context_query` and `g_main_context_dispatch`.

## Open questions

## Decision

Approved by Allianaab2m.
