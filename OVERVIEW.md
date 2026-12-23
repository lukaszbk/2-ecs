# Plain-English Guide to the Proof

This document explains the main ideas behind our polynomial-time $\left(\frac{9}{10} - \varepsilon\right)$-approximation algorithm for **Maximum 2-Edge-Colorable Subgraph (2-ECS)** with as little formal notation as possible. For the full mathematical proof, see [PROOF.md](PROOF.md); for the machine-checked Lean 4 formalization, see [`TwoECS/`](TwoECS/).

---

## 1. What Problem Are We Solving?

You are given a simple undirected network (a graph) and asked to keep **as many edges as possible** subject to two simple rules:
1. Every vertex can touch **at most 2 kept edges** (so the kept edges automatically break up into disjoint paths and loops).
2. **No odd-length loops** are allowed (no triangles, no 5-cycles, no 7-cycles, and so on).

Equivalently, you are trying to color as many edges as possible using **two colors** (say blue and orange) so that no two edges of the same color meet at a vertex. Even loops and paths can always be colored alternately with two colors; odd loops cannot.

---

## 2. The Two-Phase Algorithm

Forbidding *all* odd loops during local search is tricky because a tiny local change can accidentally close a gigantic odd loop halfway across the graph. Our algorithm sidesteps this by splitting the work into two phases, controlled by a single knob $L$ (a positive integer you can set as large as you want):

1. **Phase 1 — Local Search Without *Short* Odd Loops:**
   Instead of banning all odd loops, we only ban **short** odd loops (those with fewer than $2L$ edges). Starting from no edges, we repeatedly look for any small swap (changing at most a fixed constant number of edges) that keeps every vertex at degree $\le 2$, creates no short odd loop, and **strictly increases** the total number of kept edges. When no such swap exists, Phase 1 stops.

2. **Phase 2 — Snip the Remaining *Huge* Odd Loops:**
   Because Phase 1 banned all short odd loops, any odd loop still sitting in our solution must be **huge** — at least $2L + 1$ edges long. We simply delete **one edge** from each remaining odd loop, turning it into a valid path.

![The Two-Phase Strategy](figures/01_two_phase_overview.png)

Deleting 1 edge from a loop of length at least $2L + 1$ loses at most a $\frac{1}{2L + 1}$ fraction of our edges. By choosing $L$ large enough, Phase 2's loss becomes as small as we like!

The real heart of the proof is showing that **Phase 1 already gets arbitrarily close to $\frac{9}{10}$ of the optimum**. That proof has two stages.

---

## 3. Proof Stage 1: Why Short Paths Can't Get Stuck

Compare the solution we got from Phase 1 against a hidden **optimal solution**. Since every vertex has at most 2 edges in our solution and at most 2 edges in the optimum, look at each connected piece of our solution one by one:

- **Loops** are already perfect: every vertex in a loop already has 2 edges in our solution, so the optimum can't beat us there.
- **Long paths (10 or more vertices)** are already great: a 10-vertex path has **9 edges**, while the optimum can touch those 10 vertices with at most **10 edges** total — a ratio of **at least $\frac{9}{10}$** right away!
- **Short paths (1 to 9 vertices)** are the only places where our ratio could dip below $\frac{9}{10}$ (for example, a 5-vertex path only has 4 edges against up to 5 optimal edges, which is $\frac{4}{5} < \frac{9}{10}$).

Here is the key structural discovery: **a short path of 1 to 9 vertices can never get stuck with a bad ratio.** Either there is an immediate tiny move that adds an edge, or one of our **four local surgery moves** lets us keep the same number of edges while **copying 1 or 2 edges from the optimum** (all within 4 hops):

![The Four Local Surgery Moves](figures/02_local_moves.png)

- **Move 1 (Prefix Flip):** If an optimal edge jumps from the start of a path to a middle vertex, and the edge right before that vertex isn't optimal, swap them. The front of the path flips around, staying a single path with no loops created.
- **Move 2 (Even-Cycle Pinch):** If an optimal edge jumps an *odd* number of steps from the start of a path, swapping it with the edge right after pinches off a valid **even loop** and leaves a shorter path behind.
- **Move 3 (Zip an Even Path into an Even Loop — strictly gains $+1$ edge!):** On a 6-vertex or 8-vertex path where both endpoints have full optimal degree, two optimal shortcuts from opposite ends combine with deleting one middle edge to zip the entire path into a single **even loop** — strictly increasing our edge count by 1.
- **Move 4 (Double-Swap Rewiring — copies $+2$ optimal edges!):** On a 7-vertex or 9-vertex path where both endpoints have full optimal degree, two optimal shortcuts from opposite ends combine with deleting two non-optimal path edges to rewire the entire path into a single valid path — all within 4 hops of the starting endpoint.

Putting these four moves together: **if our Phase 1 solution is noticeably below $\frac{9}{10}$ of the optimum, then a large fraction of the vertices must offer a valid local "neutral swap" that copies edges from the optimum.**

---

## 4. Proof Stage 2: The Virtual Simulation ("Local-Search Time Machine")

There is one catch: Phase 1 only accepts swaps that **strictly increase** the edge count, whereas our local surgery moves (Moves 1, 2, and 4) are **neutral** — they keep the same number of edges and only increase our *agreement* with the optimum.

How do we turn a bunch of neutral swaps into a *real* edge-increasing swap? By running a **virtual thought experiment** (never executed by the algorithm — only used in the proof!):

1. **Forward — Run Distant Neutral Swaps in Parallel:**
   Suppose our Phase 1 solution were far below $\frac{9}{10}$ of the optimum. By Stage 1, many vertices offer a tiny local neutral swap (confined to a radius-4 ball). Because every vertex has degree at most 4 in the combined graph of our solution and the optimum, we can pick a large batch of these swaps whose **safety buffers** (balls of radius $L + 3$) **never touch each other**.
   - Any short odd loop (length $\le 2L - 1$) that uses an edge from one of these swaps can't escape that swap's safety buffer!
   - Since each swap is safe on its own, applying **all of them at once** is guaranteed to stay valid, keep the same edge count, and strictly copy a huge chunk of optimal edges.
   - Repeat this round by round. Since you can't copy optimal edges forever (eventually you'd match the optimum, which has *more* edges!), after a fixed constant number of rounds $t$, the virtual solution **must** hit a tiny edge-increasing move $D$ (of size at most 3).

2. **Backward — Rewind the Movie:**
   Now take that edge-increasing move $D$ on the future virtual solution and rewind one round at a time. Because the safety buffers from the previous round never overlap, each edge of $D$ can poke into **at most 2 safety buffers**.
   - Keep *only* the swaps whose buffers were touched by $D$, and throw away all the other distant swaps from that round.
   - Combining $D$ with just the touched swaps gives a valid edge-increasing move on the *previous* round whose size is at most **$9 \times |D|$** (at most 2 touched buffers per edge $\times$ 4 edges per swap, plus $D$ itself).
   - Rewinding all $t$ rounds back to the very beginning produces a valid edge-increasing swap on our original Phase 1 solution of size at most $3 \cdot 9^t$ — a **fixed constant**!

![The Virtual Simulation](figures/03_virtual_simulation.png)

That's a contradiction: Phase 1 only stops when *no* bounded-size edge-increasing swap exists! Therefore, Phase 1 must already be within $\varepsilon/2$ of $\frac{9}{10}$ of the optimum, and after Phase 2 snips the huge odd loops (losing at most $\varepsilon/2$), the final 2-ECS is guaranteed to have at least $\left(\frac{9}{10} - \varepsilon\right)$ of the optimal edges.

---

## 5. Why $\frac{9}{10}$ Is the Natural Ceiling

Why stop at paths of length 9 (giving $\frac{9}{10} - \varepsilon$) instead of pushing further? Because **10-vertex paths genuinely can get stuck!**

Imagine building a giant network out of **two-pentagon dumbbells** — two 5-cycles joined by a single bridge edge — wired together into a huge graph with no short cycles between different dumbbells:

![Why 9/10 Is the Exact Ceiling](figures/04_nine_tenths_barrier.png)

- Our solution traces a single **10-vertex path** (9 edges) through each dumbbell, leaving one edge open on each pentagon because closing a pentagon would create a banned 5-cycle.
- The optimal solution uses 4 edges inside each pentagon plus the outward connections to neighboring dumbbells — **10 edges per dumbbell**, with every single vertex at degree 2.
- Every local window of fixed size $K$ only sees a tree of dumbbells and cannot tell how to reroute around the giant loops of the outer graph.

Thus $\frac{9}{10}$ is the exact mathematical ceiling for constant-size local search over short-odd-cycle-free 2-matchings — and our theorem reaches $\frac{9}{10} - \varepsilon$ for every $\varepsilon > 0$.

---

## 6. Further Reading

- **[PROOF.md](PROOF.md):** Complete formal proof, exact runtime bound $O(n^{2K(L)+2})$, Lean declaration map, and [annotated bibliography](PROOF.md#6-bibliography).
- **[README.md](README.md):** Building and verifying the Lean 4 proof locally.
- **[`TwoECS/`](TwoECS/):** Zero-`sorry` Lean 4 formalization (`v4.37.1` + Mathlib).
