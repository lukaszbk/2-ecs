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
   Instead of banning all odd loops, we only ban **short** odd loops (those with fewer than $2L$ edges). Starting from no edges, we repeatedly look for any swap of at most $K(L)$ edges — where
   $$K(L) = 3 \cdot 9^{2L \cdot 5^{2(L+3)}}$$
   — that keeps every vertex at degree $\le 2$, creates no short odd loop, and **strictly increases** the total number of kept edges. When no such swap exists, Phase 1 stops.
   - *What "small swap" really means:* Here "small" means **constant relative to the graph size $n$**. Once you fix the precision knob $L$, $K(L)$ is a fixed number that never grows with $n$, so checking all swaps of size $\le K(L)$ runs in polynomial time $O(n^{2K(L)+2})$. In absolute terms, $K(L)$ is astronomically huge (double-exponential in $L$) — a classic theoretical PTAS constant whose exact origin is unpacked in Section 4.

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
   Suppose our Phase 1 solution were noticeably below $\frac{9}{10}$ of the optimum (specifically, below $\frac{9}{10} - \frac{1}{2L}$). By Stage 1, more than a $\frac{1}{2L}$ fraction of the optimal edges' worth of vertices offer a tiny local neutral swap (each confined to radius $4$).
   - **Safety buffers of radius $L + 3$:** A banned short odd loop has length at most $2L - 1$, so starting inside radius $4$ of a swap, it can wander at most $L - 1$ hops away before having to head back. Thus every vertex of that loop stays within $4 + (L - 1) = L + 3$ hops of the swap's center.
   - **Packing disjoint buffers:** If we pick swap centers more than $2(L + 3)$ hops apart, their safety buffers never touch, so applying **all of them at once** stays valid, keeps the same edge count, and copies all their optimal edges in a single round. Because every vertex in the combined graph of our solution and the optimum has degree at most $4$, each extra hop grows a neighborhood by at most a factor of $1 + 4 = 5$; thus each chosen center blocks at most $5^{2(L+3)}$ other candidates, and we still keep more than $\frac{1}{2L \cdot 5^{2(L+3)}}$ of the optimal edge count worth of swaps per round.
   - **Bounded rounds:** Since you can't copy optimal edges forever (our solution has strictly fewer edges than the optimum, so overlap can never reach 100%), after at most $T(L) = 2L \cdot 5^{2(L+3)}$ rounds, the virtual solution **must** hit a tiny edge-increasing move $D$ (of size at most $3$).

2. **Backward — Rewind the Movie:**
   Now take that edge-increasing move $D$ on the future virtual solution and rewind one round at a time. Because the safety buffers from the previous round never overlap, each edge of $D$ (having 2 endpoints) can poke into **at most 2 safety buffers**.
   - Keep *only* the swaps whose buffers were touched by $D$, and throw away all the other distant swaps from that round.
   - Combining $D$ with just the touched swaps gives a valid edge-increasing move on the *previous* round whose size is at most **$9 \times |D|$** (at most $2|D|$ touched buffers $\times$ $4$ edges per swap, plus $|D|$ edges for $D$ itself).
   - Rewinding all $t \le T(L)$ rounds back to the very beginning multiplies the starting size ($\le 3$) by $9$ each round, producing a valid edge-increasing swap on our original Phase 1 solution of size at most $3 \cdot 9^t \le 3 \cdot 9^{T(L)} = K(L)$!

![The Virtual Simulation](figures/03_virtual_simulation.png)

That's a contradiction: Phase 1 only stops when *no* edge-increasing swap of size $\le K(L)$ exists! Therefore, Phase 1 must already be within $\frac{1}{2L}$ of $\frac{9}{10}$ of the optimum, and after Phase 2 snips the huge odd loops (losing at most $\frac{1}{2L + 1}$), the final 2-ECS is guaranteed to have at least $\left(\frac{9}{10} - \frac{1}{L}\right)$ of the optimal edges (and $\frac{9}{10} - \varepsilon$ for any $\varepsilon > 0$ by setting $L = \mathrm{den}(\varepsilon)$).

### Where Does the Giant Swap Cap $K(L) = 3 \cdot 9^{2L \cdot 5^{2(L+3)}}$ Come From?

Every single number in $K(L)$ traces directly back to one piece of the proof above:

| Piece of $K(L)$ | Value | Where it comes from in the proof |
|---|---|---|
| Base swap size | **$3$** | Largest immediate edge-increasing move (Move 3: zipping $P_6$ or $P_8$ into an even loop). |
| Per-round blowup | **$9$** | $4 \times 2 + 1$: each edge of $D$ touches $\le 2$ safety buffers, each touched neutral swap has $\le 4$ edges, plus $D$ itself. |
| Safety buffer radius | **$L + 3$** | $4 + (L - 1)$: neutral swap radius ($4$) plus half of a banned short odd loop ($\le 2L - 1$). |
| Separation distance | **$2(L + 3)$** | Twice the buffer radius so safety buffers of distinct swaps never overlap. |
| Ball volume base | **$5$** | Combined max degree is $\le 4$, so each extra hop multiplies neighborhood size by at most $1 + 4 = 5$, giving $\le 5^{2(L+3)}$ vertices per blocked region. |
| Slack multiplier | **$2L$** | Being $\frac{1}{2L}$ below $\frac{9}{10}$ guarantees $> \frac{1}{2L}$ of optimal edges' worth of good vertices, capping the simulation at $T(L) = 2L \cdot 5^{2(L+3)}$ rounds. |

Two exponentials stack on top of each other: packing radius-$L$ safety buffers makes the round count $T(L)$ exponential in $L$, and rewinding $T(L)$ rounds multiplies the swap size by $9$ per round, putting $T(L)$ into the exponent. That makes $K(L)$ purely a theoretical constant (far too large to brute-force in practice), yet strictly independent of $n$ — which is what yields a polynomial-time guarantee for every fixed $\varepsilon > 0$.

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
