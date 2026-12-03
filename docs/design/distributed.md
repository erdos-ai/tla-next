# Distributed model checking: a design

The native engine distributes level-synchronous breadth-first search across worker processes. The
coordinator holds the trace and frontier. It can keep the fingerprint set locally or partition
it across native `DistributedFPSet` processes. Both configurations support native safety
checkpoints. The standalone protocol prototype is described in section 9.

The TLC reference is `tlaplus/tlaplus` at `TLC_COMMIT`, under `tlc2/tool/distributed/`.
The pinned revision (`d8fb231`) no longer exports its default `MultiFPSet` over RMI. The
stock server starts and computes initial states, but worker registration fails with
`NotSerializableException`. To record completed checks with the same server and worker, the
oracle used `-fpbits 0` and `-Dtlc2.tool.fp.FPSet.impl=ExportedMemFPSet`, a subclass of TLC's
`MemFPSet` that calls `UnicastRemoteObject.exportObject(this, 0)` in its constructor. The
subclass inherits all fingerprint and counting methods. For sharded runs the oracle exports
the stock `MultiFPSet` immediately before `DistributedFPSet` registers it. The nested disk
sets, worker cache, search and reporting code are those of the pinned revision.

## 1. What TLC does

Three kinds of process, joined by Java RMI (remote method calls, with the arguments sent in Java's
object serialization):

- **The server** (`TLCServer`, launched as `java tlc2.tool.distributed.TLCServer <options> Spec`)
  owns the queue of unexplored states and the trace file, computes the initial states itself
  (`doInit`), and opens an RMI registry on port 10997 (`-Dtlc2.tool.distributed.TLCServer.port`).
- **Workers** (`TLCWorker <server host>`) hold no state between calls. A worker fetches the spec
  and configuration from the server (`getSpecFileName`, `getFile`) and then answers one call,
  `getNextStates(TLCState[])`: it computes the successors of each state, drops those in its own
  cache of recent fingerprints, sorts the rest by fingerprint, asks the fingerprint set which are
  unseen (`containsBlock`), checks the invariants of those (`checkState`), and returns the unseen
  states inside the constraints with their fingerprints.
- **Fingerprint servers** (`DistributedFPSet <server host>`), optional. Without them the server
  holds the set itself (`NonDistributedFPSetManager`). With them, the server waits for
  `-Dtlc2.tool.distributed.TLCServer.expectedFPSetCount` of them to register before it starts.

A *fingerprint* is the 64-bit hash TLC keeps of each state instead of the state. The *fingerprint
set* is the set of those hashes: a state is new when its fingerprint isn't in it.

**How the work is split.** One server thread per worker (`TLCServerThread`) takes a block of
states off the queue, the queue's size divided by the number of workers
(`BlockSelector.getBlockSize`), sends it, and on the reply puts the returned fingerprints into the
set itself (`putBlock`). The states whose put found them new are written to the trace and
enqueued. The put is the server's and not the worker's so that a worker that dies half way through
a block leaves the set as it was (the comment at `TLCServerThread.run`).

**How the set is split.** `FPSetManager.getFPSetIndex` is `(fp & mask) % numOfServers()`, where
`mask` keeps the fingerprint's low bits, enough for the expected count rounded up to a power of
two (`DynamicFPSetManager`). The low bits of the fingerprint choose the server.

**Failures.**

- A worker that stops answering: its block goes back on the queue
  (`handleRemoteWorkerLost`, `stateQueue.sEnqueue(states)`) and the server prints `TLC worker
  connection lost`. Nothing is lost, since the worker put nothing into the set.
- A reply too large to send: the block is halved and sent again
  (`TLC_DISTRIBUTED_EXCEED_BLOCKSIZE`).
- A fingerprint server that stops answering: `FPSetManager.reassign` points its slot at the next
  live server. That server never held the lost fingerprints, so the states behind them are found
  new a second time. The search still ends, but it repeats work and counts those states twice in
  its distinct states. When no server is left the check fails.
- The server itself: `-checkpoint` and `-recover` as in the one-machine checker; the server's
  checkpoint asks each fingerprint server to write its own (`fpSetManager.checkpoint`).

**What it leaves out.** TLC silently passes a model whose only violation is a temporal property.
An uninitialized `TLCGet(1)` during initialization produces `TLC_FEATURE_UNSUPPORTED` ("TLCSet &
TLCGet operators not supported by distributed TLC."). Other calls can fail through Java's
overrides or during worker expansion. TLC ignores `-coverage` with a warning.

**What it prints.** Besides the one-machine checker's lines: `TLC server at <host> is ready`,
`Registration for worker at <uri> completed`, `<n> out of <m> FPSet server(s) registered`,
`TLC worker connection lost <uri>`, and per worker at the end `Worker: <uri> Sent: <n> Rcvd: <n>
CacheRatio: <r>`. The order states are found in depends on which worker answers first, so the
number of states generated, the trace reported for a violation, and which of two violations is
reported can differ from run to run.

For a successful run with a coordinator-local fingerprint set, TLC reports the distinct count
plus the total number of successors generated, minus one per completed worker request.
`NonDistributedFPSetManager.getStatesSeen()` returns the set size. Each
`NextStateResult.getStatesComputedDelta()` subtracts the number of fingerprint sets (one) from
the raw successor count. On the corpus `Counter` fixture with `-deadlock`, one worker expanded
four successive singleton blocks and generated three successors. TLC printed
`3 states generated, 4 distinct states found, 0 states left on queue.` The depth was four.

With fingerprint servers, `FPSetManager.getStatesSeen()` starts at one and adds the number of
fingerprints submitted to `containsBlock` after each worker's cache and within-block duplicate
filter. For each successful request, TLC adds the raw successor count and subtracts the number
of fingerprint servers. On the same Counter fixture with two shards this gives
`-1 states generated, 4 distinct states found, 0 states left on queue.` The worker's `Rcvd`
counts only states returned for TLC's first logical shard. The actual collision estimate uses
the smallest distance within TLC's logical shards and their nested sets.

## 2. What compatible means here

Prove It's rule is the reference's output byte for byte, or a decline. Distributed TLC's output
is not a function of its input, so the rule needs a reading for this mode. The following rules apply.

1. **Same command lines.** `prove-it [<JVM option>]... tlc2.tool.distributed.TLCServer <option>...
   Spec`, `... tlc2.tool.distributed.TLCWorker <host>` and `...
   tlc2.tool.distributed.fp.DistributedFPSet <host>` launch the three roles, with TLCApp's options
   and the `-Dtlc2.tool.distributed.*` properties (`TLCServer.port`, `.expectedFPSetCount`,
   `.report`, `.vetoCleanup`; `TLCWorker.threadCount`). A script that starts distributed TLC starts
   distributed Prove It by changing `java -cp tla2tools.jar` to `prove-it`.
2. **Same output where TLC's is determined.** The verdict, the distinct states, the depth, the
   lines above in TLC's words, and exit codes. For what TLC leaves to timing, Prove It prints one
   of the outputs TLC could have printed: specifically the one where the workers happen to answer
   in order, which is the one-worker search's order (section 3). Parity then compares what is
   determined exactly, and checks the rest for membership: the reported trace is a real
   counterexample of the same invariant, and the generated count is one TLC's formula gives for
   some schedule. With a coordinator-local set and singleton blocks, the generated count equals the
   number of generated successors.
3. **Not the same wire.** A Prove It worker cannot serve a Java `TLCServer`, nor the reverse.
   RMI's wire format is Java object serialization of `TLCState`, of TLC's `Value` classes, and of
   the `IFPSetManager` object itself, which the server ships to the workers as code-carrying
   state. Speaking it means reimplementing JRMP and the serialized form of TLC's internals, which
   change between TLC commits, in a codebase that takes no dependencies. Mixed clusters are
   declined: a Prove It role that is contacted by a JVM peer answers nothing RMI understands, and
   the JVM side fails with its own connection error.

When a specification requires a liveness check, the native server uses single-node TLC as its
reference for verdicts, counterexamples and final search statistics. This extends the Java
server, which skips that check. Properties TLC checks as invariants, such as `[]P` for a state
predicate `P`, follow the distributed safety rules when no liveness check is required.
A temporal run that accesses TLC's registers runs on the coordinator, including the online
tableau for atoms that use those registers. Safety-only runs decline unsupported register operations.

Safety searches accept native checkpoint directories. A temporal search declines checkpointing
because the checkpoint format does not capture the behavior graph. Java's serialized checkpoints
and RMI peers require the upstream tools. Section 6 describes how recovery preserves admitted states.

Native clients recognize Java RMI authority errors and bracketed IPv6 addresses. A path
selecting a different registry binding declines. Zero-thread worker readiness uses Java's date
abbreviations for UTC, fixed `Etc/GMT` offsets and supported region names. Unknown abbreviations
decline.

The server's `.port` and `.report` properties are TLC's: a port past 65535 fails as the registry
opens, a report of 0 prints no progress, and a negative one fails as the server first waits. A
worker's `.threadCount` of 0 finds the server, says it's ready and exits; a negative one throws.
TLC's worker never reads the server's `-maxSetSize`, so it builds sets to the default bound. A
native worker stops at the failing state and the coordinator re-expands it under the raised bound,
which declines a set past the default bound as the one-machine checker does.

## 3. Partitioning the work

The engine's search is already level-synchronous: the states at depth `d` are all
expanded before any at `d + 1`. Threads claim *runs* (contiguous slices) of the level, expand them
against a frozen store, and keep their *candidates*, the successors not found before the level, in
the order found. At the *barrier*, the end of the level, the coordinator walks the runs in the
order of their first states and admits each candidate whose fingerprint is still new. That gives
the numbering, parents and counts of TLC with one worker, at any thread count.

Distribution keeps that shape and moves the threads to other machines:

- **The coordinator** (the `TLCServer` role) holds the level, the states' arrays, the trace
  (parents), and the merge. It is the only process that decides what is new.
- **A worker** (the `TLCWorker` role) holds the compiled spec and nothing of the search. Its one
  request is `Expand(level, run, states)` and its reply is, for each state of the run in order,
  the number of successors generated and its candidates in generation order: the state's values,
  its key under a VIEW or symmetry, its fingerprint, and what its invariants' check found. This
  is `expand_claimed`'s `Expanded`, sent instead of returned.
- For liveness, a worker also returns the edges of each completed parent in generation order,
  including edges to previously seen states. The coordinator resolves their targets as it merges
  the run. Action labels, action predicate bits, and the actual successors under VIEW or symmetry
  let the single-node liveness checker evaluate the same graph.
- **Runs** are cut as `Level::claim` cuts them: long while much of the level is left, short at
  its end, so that workers finish together. The coordinator hands a run to whichever worker asks
  next, which balances machines of different speeds without measuring them.

Because the merge is by (run, position in run) and never by arrival time, the result is the
one-worker search's whatever the machines, their number, or their failures. That is the property
section 2 leans on, and it is one TLC's distributed mode does not have.

**What a worker may assume is seen.** A thread today reads `before`, the states found before the
level, to drop duplicates early. A remote worker has no `before`. It can drop duplicates within a
run. It starts the next run with an empty candidate set, including when accepting a run reclaimed
from a disconnected worker. The ordered merge drops duplicates of earlier runs and levels.
Section 4's proposed `ContainsBlock` would let a worker filter against the shards first.

**Invariant checks.** The worker checks candidates in its run. A failure truncates its reply at
the last fully expanded parent. During the ordered merge the coordinator reaches the first such
parent and replays its expansion against the authoritative fingerprint set. This produces the
same trace even when another worker returned a later failure first. A failed coordinator-only
expansion declines if it cannot establish TLC's whole-block query count, for example under a
VIEW with no worker reply.

**Values on the wire.** Workers and coordinator each intern values in a store of their own, so
ids mean nothing across processes. States travel in `tla_values::transfer`'s encoding, the one
checkpoints and the state log use, which already round-trips to the same ids in interning order.
A value without a transfer tag (a function TLC keeps lazy, `Nat`, `Int`, `STRING` as values
of a variable) causes a safety-only run to decline. A temporal run resumes on the coordinator
at the first run whose inputs or results cannot be encoded.
Fingerprints are computed on the worker and trusted by the coordinator; all processes must hold
the same irreducible polynomial (`-fp`), which the coordinator sends at registration as TLC's
`getIrredPolyForFP` does.

**What runs on the coordinator alone.** The server evaluates initial states and expansions that
need its evaluator, including printing and ranking. A sharded search dispatches eligible levels
of any size to registered workers. Coordinator-only expansions use the same shard admission rule.
A coordinator-only sharded safety expansion declines when it emits a value TLC writes to the
worker's standard output.

## 4. Partitioning the fingerprint set

With an expected count of zero the coordinator holds the set. With `N > 0`, it waits for all
`N` fingerprint servers and assigns contiguous ranges of the unsigned 64-bit fingerprint space.
The high word of `fp * N` selects the range. For `N = 2^k` this is the top `k` bits.
For output, the coordinator calculates TLC's logical shard index from the low bits as in section 1.

For a scalar expansion the coordinator probes existing fingerprints and commits its new states
after the parent finishes. Only the coordinator inserts fingerprints. It partitions each
ordered batch by range and sends a `PutBlock` to each participating shard. The shard returns one
bit per fingerprint, set on its first insertion. The coordinator restores the bits to merge
order and appends the newly admitted states and their parents to the trace. The trace retains
their fingerprints for recovery. Features that need state indices, including the liveness
graph, keep the index on the coordinator.

## 5. How the processes talk

TCP, one connection per worker or shard to the coordinator, opened by the worker or shard to the
port TLC's registry would have used (10997), so the same firewall rules serve. No shard-to-worker
connection is needed until `ContainsBlock` is built. The standard library's `TcpStream` is enough;
there is no dependency to add.

Each frame starts with a 4-byte little-endian length and a 1-byte kind. The payload uses
little-endian integers and the value transfer encoding.

| Kind | From | Payload |
|---|---|---|
| `Hello` | peer | protocol version, role, Prove It version and, for a shard, host name |
| `Welcome` | coordinator | linked model, fingerprint polynomial and evaluator settings for a worker, empty for a shard |
| `Ready` / `Declined` | peer | registration after compiling the model, or a refusal |
| `Expand` | coordinator | level, run and states |
| `Expanded` | worker | completed parents, successor counts, candidates, cache statistics and recorded behavior graph edges |
| `Contains` / `Bits` | coordinator / shard | read-only membership test for scalar expansion |
| `PutBlock` / `Bits` | coordinator / shard | range and fingerprints, then packed admission bits |
| `Load` / `Bits` | coordinator / shard | replacement contents for a range, then acknowledgement |
| `Checkpoint` / `Committed` | coordinator / shard | range and checkpoint name, then acknowledgement |
| `Recover` / `Restored` or `Missing` | coordinator / shard | range and checkpoint name, then stored fingerprints or a cache miss |
| `Rollback` / `Committed` | coordinator / shard | restore shard files changed by the run, then acknowledge |
| `Exit` | coordinator | end the peer session |

`Hello` carries the Prove It version because a worker must compile the spec to the same program as
the coordinator: a version mismatch is refused at `Welcome` rather than discovered as a wrong
fingerprint. The coordinator parses and links the spec once. Each worker compiles its own program
from `Welcome` and can run from a directory without any spec files.

A frame larger than a peer will take is the case TLC's block halving handles. Here the
sender splits large model, expansion and fingerprint payloads over 1 MiB frames with a
continuation flag. The receiver reassembles the whole message before acting on it.

There is no authentication or encryption, as in TLC's RMI. The roles bind where TLC's do and the
documentation says what TLC's says: run it on a network you trust.

## 6. Recovering from failures

A peer is lost when its connection closes or reports an error. A slow peer can still finish
its request. Periodic progress and checkpoint reports run independently of peer loss detection.

- **A worker is lost.** Its outstanding runs go back to the level's unclaimed runs and another
  worker takes them. Expansion is a function of the run's states, so the second answer is the
  first's, and the merge is unchanged. The coordinator prints TLC's `TLC worker connection lost`
  line. With no workers left the coordinator expands the rest itself, where TLC waits for one to
  register.
- **A worker joins mid-run.** It gets `Welcome` and starts claiming runs at once. Nothing else
  changes.
- **A shard is lost.** Here the design departs from TLC on purpose. TLC's `reassign` lets the
  successor answer for the lost shard with none of its fingerprints, and the distinct count goes
  wrong. Prove It's coordinator holds every admitted state's fingerprint already, in the states'
  arrays (`States::fingerprints`) that back the trace. The next surviving server takes the lost
  ranges. For each, the coordinator sends `Load` with the already admitted fingerprints before
  replaying any outstanding put. A put whose acknowledgement was lost has the same effect as
  one that never arrived. Losing every shard stops the run.
- **The coordinator is lost.** With an explicit `-checkpoint` interval, the coordinator stages a
  native checkpoint at a level boundary or while waiting for its first worker. It drains worker
  requests, has each shard persist its ranges and replaces the previous coordinator checkpoint
  after all acknowledgements arrive. Shard snapshots live under `FPSet` in the shard process's
  temporary directory. On `-recover`, the coordinator restores the queue, state numbers,
  fingerprints and parents from the committed checkpoint. It checks each returned shard range
  against those fingerprints and reloads missing or stale ranges. This also works after moving a
  checkpoint or changing the configured shard count. Upstream recovers before registering its
  shards and can lose previously seen fingerprints. Native recovery preserves the BFS state log
  and counterexample prefix. Distributed work counters start again with the new server.
- **A violation or an evaluation error on a worker** is a reply, not a failure, as TLC's
  `WorkerException` is.

## 7. Verification

The CLI process tests run the three roles over loopback. They hold a shard's insertion reply,
kill that shard and compare the completed state log byte for byte with single-process BFS
(`-workers 1 -noTE` with the same `-fp`). They also interrupt a checkpointed server, remove
one shard's checkpoint and compare the recovered invariant trace with the uninterrupted trace.
A separate test recovers a checkpoint taken before a worker joins.

## 8. Open questions

- **Whether the barrier costs too much across machines.** A level's merge is serial on the
  coordinator (10 to 25% of a level on Commit at four threads). With remote
  workers the expansion side scales and the merge does not. Shards can process independent ranges concurrently.
  The coordinator still imports the values. Worker-to-shard `ContainsBlock` remains a possible
  optimization if Depot measurements show that repeated candidates dominate network traffic.
- **Coordinator memory.** It holds every state's values for the trace, where TLC holds a queue on
  disk and 16 bytes a state in the trace file. Distribution makes larger models reachable, so the
  states' arrays moving to disk becomes the next bound; it is the same work one-machine runs need
  for large models and is not specific to this design.
- **Symmetry and VIEW** under distribution follow the threaded rules (each occurrence carries its
  own state). The worker's cache keys on the same key the coordinator merges on: the fingerprint
  of the VIEW of the symmetry's canonical state, as `TLCStateMut.fingerPrint` gives TLC's
  `SimpleCache`.

## 9. The prototype

`tools/distributed` runs the protocol of sections 3 to 6 as separate processes on one machine,
over loopback TCP, on a stand-in transition system (a ring of counters, each state a `u64`)
rather than a TLA+ spec. It shows the parts of the design that don't depend on the evaluator:

- a coordinator, workers and fingerprint shards as processes of one binary, framed as in
  section 5;
- level-synchronous expansion with runs merged in run order, and shards chosen by the
  fingerprint's leading bits and fed in merge order;
- the result (the order states are numbered in, each one's parent, the counts) identical to a
  one-process breadth-first search, at any number of workers and shards;
- a worker killed mid-level, whose runs another worker repeats, and a shard killed mid-run, whose
  range is rebuilt on a survivor by `Load`, each leaving the result identical.

Its tests (`cargo test -p distributed`) check each of those. It does not evaluate TLA+, encode
values, or checkpoint, and it is not linked into the `prove-it` binary.
