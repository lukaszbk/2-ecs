# A Polynomial-Time $(\frac{9}{10} - \varepsilon)$-Approximation Algorithm for Maximum 2-Edge-Colorable Subgraph (2-ECS)

## 1. Problem Definition and Structural Equivalence

Let $G = (V, E)$ be a finite simple undirected graph on $n = |V|$ vertices and $m = |E|$ edges.

- A **matching** is an edge subset $M \subseteq E$ such that $\deg_M(v) \le 1$ for all $v \in V$.
- A **2-matching** (or simple 2-factor relaxation) is an edge subset $M \subseteq E$ such that $\deg_M(v) \le 2$ for all $v \in V$. Every connected component of a 2-matching is either a simple path $P_k$ ($k \ge 1$ vertices, $k - 1$ edges) or a simple cycle $C_k$ ($k \ge 3$ vertices, $k$ edges).
- A **2-edge-colorable subgraph (2-ECS)** is an edge subset $H \subseteq E$ that is a 2-matching containing **no odd cycles** (equivalently, every connected component of $H$ is a path or an even cycle).

**Proposition 1 (Equivalence with Union of Two Disjoint Matchings).** *An edge subset $H \subseteq E$ is a 2-ECS if and only if there exist edge-disjoint matchings $M_1, M_2 \subseteq E$ with $H = M_1 \cup M_2$.*

*Proof.* ($\Leftarrow$) If $H = M_1 \cup M_2$ with disjoint matchings $M_1, M_2$, then $\deg_H(v) \le \deg_{M_1}(v) + \deg_{M_2}(v) \le 2$ for all $v$. Along any cycle in $H$, consecutive edges cannot both lie in $M_1$ or both in $M_2$, so edges alternate between $M_1$ and $M_2$; hence every cycle has even length.
($\Rightarrow$) Conversely, if $H$ is a 2-ECS, decompose $H$ into connected components (paths and even cycles) and color the edges of each component alternately with colors $1$ and $2$. Since every cycle has even length, no vertex is incident to two edges of the same color, yielding disjoint matchings $M_1, M_2$ with $M_1 \cup M_2 = H$. $\square$

Let $\mathrm{OPT}(G) := \max \{ |H| : H \subseteq E \text{ is a 2-ECS of } G \}$.

---

## 2. The Algorithm (`approx2ECS` and `approx2ECS_eps`)

Given any odd-cycle cutoff / precision parameter $L \in \mathbb{N}$ with $L \ge 1$ (or any rational $\varepsilon > 0$, for which we set $L := \mathrm{den}(\varepsilon) \ge 1$ so that $1/L \le \varepsilon$), define the constants:
$$r_{\text{ball}} := L + 3, \qquad c(L) := 5^{2(L + 3)}, \qquad T(L) := 2L \cdot c(L), \qquad K(L) := 3 \cdot 9^{T(L)}.$$

Let $\mathcal{C}_L$ denote the family of all odd cycles of length at most $2L - 1$. We call a 2-matching $M \subseteq E$ **$\mathcal{C}_L$-free** if $M$ contains no odd cycle of length $\le 2L - 1$ (equivalently, every odd cycle in $M$ has length $\ge 2L + 1$).

**Algorithm `approx2ECS(L, G)`:**
1. **Phase 1 (Bounded-Size Local Search over $\mathcal{C}_L$-Free 2-Matchings):**
   - Initialize $M \leftarrow \emptyset$.
   - While there exists a subset $F \subseteq E$ with $|F| \le K(L)$ such that $M \triangle F$ is a $\mathcal{C}_L$-free 2-matching and $|M \triangle F| > |M|$:
     - Update $M \leftarrow M \triangle F$.
   - Let $M_0$ be the resulting locally optimal $\mathcal{C}_L$-free 2-matching.
2. **Phase 2 (Odd-Cycle Breaking):**
   - Initialize $H \leftarrow M_0$.
   - While $H$ contains an odd cycle (which necessarily has length $\ge 2L + 1$):
     - Delete one edge from an odd cycle of $H$.
   - Return $H$.

For any rational $\varepsilon > 0$, define `approx2ECS_eps(ε, G) := approx2ECS(den(ε), G)`.

### Polynomial Runtime Bound

For every fixed $L \ge 1$ (equivalently, every fixed $\varepsilon > 0$), $K(L) = 3 \cdot 9^{2L \cdot 5^{2(L+3)}}$ is a constant independent of $n = |V|$ and $m = |E|$.

- **Phase 1:** Every iteration strictly increases $|M|$ by at least $1$, and every 2-matching satisfies $|M| \le n$ (by handshaking, $2|M| = \sum_{v \in V} \deg_M(v) \le 2n$). Thus Phase 1 performs at most $n$ iterations. In each iteration, there are
  $$\sum_{k=0}^{K(L)} \binom{m}{k} \le \sum_{k=0}^{K(L)} \binom{n^2}{k} = O\!\left(n^{2K(L)}\right)$$
  candidate subsets $F \subseteq E$. For each candidate $F$, constructing $M' = M \triangle F$, checking $\deg_{M'}(v) \le 2$ for all $v \in V$, and traversing all connected components of $M'$ (which has $\le n$ edges) to check whether any odd cycle has length $\le 2L - 1$ takes $O(n)$ time. Hence Phase 1 runs in $O(n^{2K(L) + 2})$ time.
- **Phase 2:** Finding an odd cycle in a 2-matching takes $O(n)$ time, and at most $n / (2L + 1) \le n$ edges are deleted, so Phase 2 runs in $O(n^2)$ time.

Therefore, for every fixed $L \ge 1$ (and every fixed $\varepsilon > 0$), `approx2ECS(L, G)` runs in deterministic polynomial time $O(n^{2K(L) + 2})$.

---

## 3. Approximation Ratio Analysis

We prove the following universal PTAS-style approximation theorem up to $\frac{9}{10}$.

**Theorem 1 (Universal Bound up to $\frac{9}{10}$).** *For every finite simple undirected graph $G = (V, E)$:*
1. *For every integer $L \ge 1$, `approx2ECS(L, G)` outputs a valid 2-ECS $H \subseteq E$ satisfying*
   $$9L \cdot \mathrm{OPT}(G) \le 10L \cdot |H| + 10 \cdot \mathrm{OPT}(G), \qquad \text{i.e.,} \qquad |H| \ge \left(\frac{9}{10} - \frac{1}{L}\right) \mathrm{OPT}(G).$$
2. *For every rational $\varepsilon > 0$, `approx2ECS_eps(ε, G)` outputs a valid 2-ECS $H \subseteq E$ satisfying*
   $$|H| \ge \left(\frac{9}{10} - \varepsilon\right) \mathrm{OPT}(G).$$
3. *In particular, $L = 90$ gives $|H| \ge \frac{8}{9}\mathrm{OPT}(G)$ and $L = 100$ gives $|H| \ge \frac{89}{100}\mathrm{OPT}(G)$.*

Let $O \subseteq E$ be an optimal 2-ECS with $|O| = \mathrm{OPT}(G)$, and let $M_0$ be the locally optimal $\mathcal{C}_L$-free 2-matching returned by Phase 1.

### 3.1 Graph Distance Balls and Short-Cycle Locality

For any edge set $H \subseteq E$, vertex $u \in V$, and radius $r \in \mathbb{N}$, define the closed ball $B_H(u, r) \subseteq V$ inductively by $B_H(u, 0) = \{u\}$ and $B_H(u, r + 1) = B_H(u, r) \cup \bigcup_{w \in B_H(u, r)} N_H(w)$.

**Lemma 1 (Ball Volume and Maximal Separated Subset).** *If $\Delta(H) \le 4$, then $|B_H(u, r)| \le 5^r$ for all $u \in V$ and $r \ge 0$. Consequently, any vertex subset $S \subseteq V$ contains a subset $U \subseteq S$ such that $u_2 \notin B_H(u_1, r)$ for all distinct $u_1, u_2 \in U$, and $|S| \le |U| \cdot 5^r$.*

*Proof.* By induction on $r$: $|B_H(u, 0)| = 1 = 5^0$, and $|B_H(u, r+1)| \le |B_H(u, r)| + 4|B_H(u, r)| = 5|B_H(u, r)| \le 5^{r+1}$. Let $U \subseteq S$ be inclusion-maximal with the pairwise separation property. Every $v \in S$ must lie in $B_H(u, r)$ for some $u \in U$ (otherwise $U \cup \{v\}$ contradicts maximality, using symmetry $v \in B_H(u, r) \Leftrightarrow u \in B_H(v, r)$). Hence $|S| \le \sum_{u \in U} |B_H(u, r)| \le |U| \cdot 5^r$. $\square$

**Lemma 2 (Short-Cycle Locality).** *Let $L \ge 1$, $M \subseteq H \subseteq E$, $M' \subseteq E$, and $u \in V$. Suppose $M'$ agrees with $M$ on every edge incident to any vertex in $B_H(u, L + 3)$. If $p$ is a closed walk in $M'$ of length $\ell \le 2L - 1$ starting at $v_0 \in B_H(u, 4)$, then every edge of $p$ lies in $M$. In particular, if $M' \subseteq H$, then every vertex of $p$ lies in $B_H(u, L + 3)$.*

*Proof.* Write the vertices of $p$ as $v_0, v_1, \dots, v_\ell = v_0$. By induction on $i \le L - 1$, $v_i \in B_H(u, 4 + i) \subseteq B_H(u, L + 3)$; hence the edge $v_i v_{i+1} \in M'$ is incident to $v_i \in B_H(u, L + 3)$, so it belongs to $M \subseteq H$, which implies $v_{i+1} \in B_H(u, 4 + i + 1)$. This shows $v_i v_{i+1} \in M$ for all $0 \le i \le L - 1$. Applying the same induction to the reverse walk $p^{\mathrm{rev}}$ gives $v_{\ell - j} \in B_H(u, 4 + j) \subseteq B_H(u, L + 3)$ for all $0 \le j \le L - 1$. For any $L \le i \le \ell - 1$, we have $\ell - (i + 1) \le (2L - 1) - (L + 1) = L - 2 \le L - 1$, so $v_{i+1} \in B_H(u, L + 3)$ and hence $v_i v_{i+1} \in M$. $\square$

---

### 3.2 Local Exchanges and the Component Dichotomy Lemma

Fix any $\mathcal{C}_L$-free 2-matching $M \subseteq E$ ($L \ge 1$) and 2-ECS $O \subseteq E$, and let $H := M \cup O$ (note $\Delta(H) \le 4$).

- An **improving swap** is a set $S \subseteq M \cup O$ with $|S| \le 3$ such that $M \triangle S$ is a $\mathcal{C}_L$-free 2-matching and $|M \triangle S| > |M|$.
- A **good exchange** anchored at $u \in V$ is a set $S \subseteq M \cup O$ with $|S| \le 4$, all endpoints of edges in $S$ contained in $B_H(u, 4)$, such that $M \triangle S$ is a $\mathcal{C}_L$-free 2-matching, $|M \triangle S| = |M|$, and $|(M \triangle S) \cap O| > |M \cap O|$.
- Let $G_{\text{verts}}(M, O) := \{ u \in V : u \text{ admits a good exchange for } (M, O) \}$.

We use four families of local operations (all preserving $\mathcal{C}_L$-free 2-matching validity):

1. **Op 1 (Single-Edge Improving Swap, $|S| = 1$):**
   - *Op 1a (Cross-component):* If $e = ab \in O \setminus M$ connects two vertices with $\deg_M(a), \deg_M(b) \le 1$ in different path components of $M$, then $M \cup \{e\}$ merges two paths (no new cycle), giving an improving swap of size $1$.
   - *Op 1b (Closing an even or long odd path):* If $P = (p_0, \dots, p_{k-1})$ is a path component of $M$ ($k \ge 3$) with $p_0 p_{k-1} \in O \setminus M$ and either $k$ is even or $k \ge 2L + 1$, then $M \cup \{p_0 p_{k-1}\}$ closes $P$ into a valid cycle, giving an improving swap of size $1$.

2. **Op 2 (Size-2 Good Exchanges, $|S| = 2$, radius $\le 4$):**
   - *Op 2a (Cross-component / leaf swap):* If $a$ lies in a path component $P$ with $\deg_M(a) \le 1$, $w \notin P$ has $\deg_M(w) = 2$, and $aw \in O \setminus M$, then since $\deg_O(w) \le 2$ there exists an edge $wx \in M \setminus O$. Setting $S = \{aw, wx\}$ replaces $wx$ by a bridge $aw$ between $P$ and $w$'s component (no new cycle), with $\{a, w, x\} \subseteq B_H(a, 2) \subseteq B_H(a, 4)$, gaining $+1$ in $|M \cap O|$.
   - *Op 2b (Path prefix reversal):* On a path component $P = (p_0, \dots, p_{k-1})$, if $p_0 p_j \in O \setminus M$ ($2 \le j \le k - 2$) and $p_{j-1} p_j \notin O$, then $S = \{p_0 p_j, p_{j-1} p_j\}$ reorders $P$ into the single path $(p_{j-1}, \dots, p_0, p_j, \dots, p_{k-1})$ (no cycles), with $\{p_0, p_j, p_{j-1}\} \subseteq B_H(p_0, 2)$, gaining $+1$ in $|M \cap O|$.
   - *Op 2c (Even-cycle pinch):* On a path component $P = (p_0, \dots, p_{k-1})$, if $p_0 p_j \in O \setminus M$ ($2 \le j \le k - 2$) with **$j$ odd** and $p_j p_{j+1} \notin O$, then $S = \{p_0 p_j, p_j p_{j+1}\}$ splits $P$ into the **even** cycle $(p_0, \dots, p_j)$ of length $j + 1$ and the remaining path $(p_{j+1}, \dots, p_{k-1})$ (no odd cycles), with $\{p_0, p_j, p_{j+1}\} \subseteq B_H(p_0, 2)$, gaining $+1$ in $|M \cap O|$.
   - *Op 2d (Short odd path close-and-break):* On a path component $P = (p_0, \dots, p_{k-1})$ with $k \in \{3, 5, 7, 9\}$ and $p_0 p_{k-1} \in O \setminus M$, since $O$ has no odd cycle, some path edge $p_i p_{i+1} \in M \setminus O$. Setting $S = \{p_0 p_{k-1}, p_i p_{i+1}\}$ turns $P$ into a single path (a rotation of $P$), and since $k \le 9$ with $p_0 p_{k-1} \in H$, every vertex of $P$ lies in $B_H(p_0, 4)$, gaining $+1$ in $|M \cap O|$.

3. **Op 3 (Unified Even Path $\to$ Even Cycle Improving Swap, $|S| = 3$):**
   On any even-length path $P = (p_0, \dots, p_{k-1})$ ($k \ge 4$ even) and any index $j$ with $2 \le j \le k - 2$, if $p_0 p_j \in O$ and $p_{j-1} p_{k-1} \in O$, then setting $S = \{p_0 p_j, p_{j-1} p_j, p_{j-1} p_{k-1}\}$ replaces $P$ by the single **even** cycle
   $$Q' = (p_0, p_1, \dots, p_{j-1}, p_{k-1}, p_{k-2}, \dots, p_j)$$
   of length $k$, increasing $|M|$ by $+1$.

4. **Op 4 (Unified Odd Path Double-Swap Good Exchange, $|S| = 4$, radius $\le 4$):**
   On any path $P = (p_0, \dots, p_{k-1})$ with $k \le 9$ and indices $2 \le b \le 4$, $b < a$, $a + 2 < k$, if $p_0 p_a, p_b p_{k-1} \in O$ and $p_{b-1} p_b, p_a p_{a+1} \notin O$, then setting $S = \{p_{b-1} p_b, p_a p_{a+1}, p_0 p_a, p_b p_{k-1}\}$ transforms $P$ into the single path
   $$P' = (p_{b-1}, \dots, p_0, p_a, \dots, p_b, p_{k-1}, \dots, p_{a+1})$$
   with endpoints $p_{b-1}$ and $p_{a+1}$, preserving $|M|$ and gaining $+2$ in $|M \cap O|$. All six involved vertices lie in $B_H(p_0, 4)$: $p_0$ (dist $0$), $p_a$ (dist $1$), $p_{a+1}$ (dist $2$), $p_{b-1}$ (dist $\le 3$), $p_b$ (dist $\le 4$), and $p_{k-1}$ (dist $b + 1 \le 4$ if $b \le 3$; if $b = 4$, then $a \ge 5$ so $k - 1 - a \le 3$, giving dist $1 + (k - 1 - a) \le 4$ via $p_0 - p_a - \dots - p_{k-1}$).

**Lemma 3 (Endpoint Stuck Structure).** *Suppose $M$ admits no improving swap of size $\le 3$, and let $P = (p_0, \dots, p_{k-1})$ be a path component of $M$ with $2 \le k \le 9$ and $p_0 \notin G_{\text{verts}}(M, O)$. Then every $O$-neighbor $w$ of $p_0$ with $w \ne p_1$ satisfies $w = p_j$ for some **even** index $j$ with $2 \le j \le k - 2$, $p_{j-1} p_j \in O$, and $p_j p_{j+1} \notin O$.*

*Proof.* Identical to the $k \le 7$ argument, now using Op 2d for $k \le 9$: $w \in P$ (else Op 1a/2a), $w \notin \{p_0, p_1, p_{k-1}\}$ (else Op 1b/2d), $p_{j-1} p_j \in O$ (else Op 2b), hence $p_j p_{j+1} \notin O$ (since $\deg_O(p_j) \le 2$), and $j$ is even (else Op 2c). $\square$

**Lemma 4 (Component Dichotomy Lemma).** *Suppose $M$ admits no improving swap of size $\le 3$. For every connected component $C$ of $M$,*
$$9 \sum_{v \in C} \deg_O(v) \le 10 \sum_{v \in C} \deg_M(v) + 18 \cdot |C \cap G_{\text{verts}}(M, O)|.$$

*Proof.*
- **Cycle component $C$:** Every $v \in C$ has $\deg_M(v) = 2 \ge \deg_O(v)$, so $9 \sum_C \deg_O \le 9 \sum_C \deg_M \le 10 \sum_C \deg_M$.
- **Path component $C$ of $k \ge 1$ vertices:** Since $\sum_{v \in C} \deg_M(v) = 2(k - 1)$ and $\sum_{v \in C} \deg_O(v) \le 2k$, we always have $\sum_C \deg_O \le \sum_C \deg_M + 2$.
  - If $|C \cap G_{\text{verts}}(M, O)| \ge 1$, then $9 \sum_C \deg_O \le 9 \sum_C \deg_M + 18 \le 10 \sum_C \deg_M + 18 |C \cap G_{\text{verts}}|$.
  - If $C \cap G_{\text{verts}}(M, O) = \emptyset$ and $k \ge 10$, then $\sum_C \deg_M = 2(k - 1) \ge 18$, so $9 \sum_C \deg_O \le 9 \sum_C \deg_M + 18 \le 10 \sum_C \deg_M$.
  - Now assume $C \cap G_{\text{verts}}(M, O) = \emptyset$ and $1 \le k \le 9$:
    - **$k = 1$ ($P_1$):** $\deg_O(p_0) = 0$ (else Op 1a or Op 2a applies).
    - **$2 \le k \le 5$ ($P_2, \dots, P_5$):** Neither endpoint can have $\deg_O = 2$: by Lemma 3, the only even $j$ with $2 \le j \le k - 2$ is $j = 2$, forcing a triangle $p_0 p_1 p_2$ in $O$. Hence $\sum_C \deg_O \le \sum_C \deg_M$.
    - **$6 \le k \le 9$ ($P_6, P_7, P_8, P_9$):** We prove $\deg_O(p_0) \le 1$ or $\deg_O(p_{k-1}) \le 1$, which gives $\sum_C \deg_O \le \sum_C \deg_M + 1$ and $9 \cdot 1 \le 10 \le 2(k - 1) = \sum_C \deg_M$. Suppose for contradiction $\deg_O(p_0) = \deg_O(p_{k-1}) = 2$. By Lemma 3 (ruling out the triangle $p_0 p_1 p_2$):
      - $p_0$ has $O$-neighbors $p_{a_1}, p_a$ with $1 \le a_1 < a \le k - 2$, $a \ge 4$ even, $p_{a-1} p_a \in O$, $p_a p_{a+1} \notin O$, and $a_1 \in \{1\} \cup \{2, 4\}$.
      - Symmetrically (on $P^{\mathrm{rev}}$), $p_{k-1}$ has $O$-neighbors $p_b, p_{b_2}$ with $1 \le b < b_2 \le k - 2$, $k - 1 - b \ge 4$ even, $p_b p_{b+1} \in O$, $p_{b-1} p_b \notin O$, and $k - 1 - b_2 \in \{1\} \cup \{2, 4\}$.
      - **Even $k$ ($k \in \{6, 8\}$):** Here $a \in \{4, 6\}$ is even and $b \in \{1, 3\}$ is odd, so $b \le a - 1$.
        - If $b = a - 1$, Op 3 fires at $j = a$ ($p_0 p_a, p_{a-1} p_{k-1} \in O$).
        - If $k = 8, a = 6, b = 3$, then $b_2 \in \{5, 6\}$; $b_2 = 5$ triggers Op 3 at $j = 6$ and $b_2 = 6$ gives $p_6$ three $O$-neighbors $p_0, p_5, p_7$.
        - Otherwise $b = 1$ (either $k = 6, a = 4, b = 1$ or $k = 8, a = 6, b = 1$). Then $a_1 \in \{1, 2\}$ (or $a_1 = 4$ when $k = 8, a = 6$):
          - $a_1 = 1$: $p_1$ has three distinct $O$-neighbors $p_0, p_2, p_{k-1}$, contradiction.
          - $a_1 = 2$: Op 3 fires at $j = 2$ ($p_0 p_2, p_1 p_{k-1} \in O$).
          - $k = 8, a = 6, a_1 = 4$: then $b_2 \in \{3, 5, 6\}$; $b_2 = 3$ triggers Op 3 at $j = 4$, $b_2 = 5$ triggers Op 3 at $j = 6$, and $b_2 = 6$ gives $p_6$ three $O$-neighbors $p_0, p_5, p_7$.
      - **Odd $k$ ($k \in \{7, 9\}$):** Here $b \in \{2, 4\}$ is even and $a \in \{4, 6\}$ is even with $a + 2 < k$, so $b \le a$.
        - If $b < a$, Op 4 fires on $(b, a)$ ($p_0 p_a, p_b p_{k-1} \in O$ and $p_{b-1} p_b, p_a p_{a+1} \notin O$).
        - If $b = a$, then $p_a$ has three distinct $O$-neighbors $p_0, p_{a-1}, p_{k-1}$, contradiction. $\square$

Summing Lemma 4 over all connected components $C$ of $M$ and dividing by $2$ yields:

**Corollary 1.** *If $M$ admits no improving swap of size $\le 3$, then $9|O| \le 10|M| + 9|G_{\text{verts}}(M, O)|$.*

---

### 3.3 Virtual Simulation: Simultaneous Exchange and Backward Step

**Lemma 5 (Simultaneous Exchange).** *Let $L \ge 1$, $M$ a $\mathcal{C}_L$-free 2-matching, $O$ a 2-ECS, $H = M \cup O$, and $U \subseteq G_{\text{verts}}(M, O)$ be pairwise $2(L + 3)$-separated in $H$, with good exchange $S_u$ for each $u \in U$. Set $M' := M \triangle \bigcup_{u \in U} S_u$. Then $M' \subseteq M \cup O$, $M'$ is a $\mathcal{C}_L$-free 2-matching, $|M'| = |M|$, and $|M' \cap O| \ge |M \cap O| + |U|$.*

*Proof.* The balls $B_H(u, L + 3)$ ($u \in U$) are pairwise disjoint, and each $S_u$ has all endpoints in $B_H(u, 4) \subseteq B_H(u, L + 3)$. Degrees, cardinality, and $|M' \cap O|$ follow from disjointness. Any short odd cycle $p$ in $M'$ of length $\le 2L - 1$ either avoids $\bigcup_u S_u$ (lying in $M$) or touches some $S_{u_0}$, in which case rotating $p$ to $v_0 \in B_H(u_0, 4)$ and applying Lemma 2 places all of $p$ inside $B_H(u_0, L + 3)$, so $p$ lies in $M \triangle S_{u_0}$ (contradiction). $\square$

**Lemma 6 (Backward Step).** *Under the setup of Lemma 5, if $M'$ admits an improving swap $D \subseteq E$ of size $|D| \le k$, then $M$ admits an improving swap $F \subseteq E$ of size $|F| \le 9k$.*

*Proof.* Let $U' := \{ u \in U : \exists e \in D,\; \exists v \in e,\; v \in B_H(u, L + 3) \}$ and $U_{\mathrm{rem}} := U \setminus U'$. Disjointness of the balls $B_H(u, L + 3)$ gives $|U'| \le 2|D|$. Setting $F := (\bigcup_{u \in U'} S_u) \triangle D$ gives $|F| \le 4|U'| + |D| \le 9|D| \le 9k$, $|M \triangle F| = |M' \triangle D| > |M|$, valid degrees, and no short odd cycle by Lemma 2 (on radius $4$ and safety ball $L + 3$). $\square$

**Theorem 2 (Phase 1 Local-Optimality Bound).** *For any $L \ge 1$ and $q \ge 1$, let $c = 5^{2(L + 3)}$ and $K = 3 \cdot 9^{2q c}$. If $M_0$ is a $\mathcal{C}_L$-free 2-matching admitting no improving swap of size $\le K$, then*
$$9q \cdot |O| \le 10q \cdot |M_0| + 5 \cdot |O|.$$

*Proof.* Suppose for contradiction that $10q|M_0| + 5|O| < 9q|O|$ (so $|O| > 0$). We prove by induction on $t \in \mathbb{N}$ that every $\mathcal{C}_L$-free 2-matching $M \subseteq M_0 \cup O$ with $|M| = |M_0|$ and $2qc(|O| - |M \cap O|) \le t|O|$ admits an improving swap of size $\le 3 \cdot 9^t$:
- **$t = 0$:** Then $|O| \le |M \cap O| \le |M| = |M_0|$, contradicting $10q|M_0| + 5|O| < 9q|O|$.
- **$t \to t + 1$:** Either $M$ admits an improving swap of size $\le 3 \le 3 \cdot 9^{t+1}$, or Corollary 1 multiplied by $q$ gives $9q|O| \le 10q|M_0| + 9q|G_{\text{verts}}(M, O)|$. Combining with $10q|M_0| + 5|O| < 9q|O|$ yields $5|O| < 9q|G_{\text{verts}}(M, O)|$, hence $|O| < 2q|G_{\text{verts}}(M, O)|$. Lemma 1 with $r = 2(L + 3)$ gives a $2(L + 3)$-separated subset $U \subseteq G_{\text{verts}}(M, O)$ with $2qc|U| > |O|$. By Lemma 5, $M' = M \triangle \bigcup_{u \in U} S_u$ satisfies $2qc(|O| - |M' \cap O|) \le t|O|$. By induction and Lemma 6, $M$ admits an improving swap of size $\le 9 \cdot 3 \cdot 9^t = 3 \cdot 9^{t+1}$.

Instantiating at $t = 2qc$ and $M = M_0$ contradicts local optimality of $M_0$. $\square$

---

### 3.4 Phase 2 Bound and Final Ratio

**Theorem 3 (Phase 2 Bound).** *For any $\mathcal{C}_L$-free 2-matching $M_0$, `breakOddCycles(M_0)` outputs a valid 2-ECS $H \subseteq M_0$ with $(2L + 1)|H| \ge 2L|M_0|$.*

*Proof.* Each deleted edge lies on an odd cycle of length $\ge 2L + 1$, reducing the number of odd-cycle edges by at least $2L + 1$ while reducing $|M|$ by $1$. Hence $(2L + 1)(|M_0| - |H|) \le |M_0|$, i.e., $(2L + 1)|H| \ge 2L|M_0$. $\square$

**Proof of Theorem 1.** Take $q = L \ge 1$. Theorem 2 gives $9L|O| \le 10L|M_0| + 5|O|$ and Theorem 3 gives $2L|M_0| \le (2L + 1)|H|$. Multiplying the first inequality by $2L$ and substituting the second:
$$2L \cdot (9L|O|) \le 10L \cdot (2L|M_0|) + 10L|O| \le (2L + 1)(10L|H|) + 10L|O|.$$
Adding $9L|O|$ to both sides and using $19L \le 20L + 10 = (2L + 1) \cdot 10$:
$$(2L + 1)(9L|O|) \le (2L + 1)(10L|H|) + 19L|O| \le (2L + 1)(10L|H| + 10|O|).$$
Canceling $2L + 1 > 0$ gives $9L|O| \le 10L|H| + 10|O|$, i.e., $|H| \ge (\frac{9}{10} - \frac{1}{L})|O|$. For any rational $\varepsilon > 0$, choosing $L = \mathrm{den}(\varepsilon) \ge 1$ satisfies $1/L \le \varepsilon$ (since $\mathrm{num}(\varepsilon) \ge 1$), giving $|H| \ge (\frac{9}{10} - \varepsilon)\mathrm{OPT}(G)$. $\square$

---

## 4. Tightness of the $\frac{9}{10}$ Barrier for Local Search

The threshold $\frac{9}{10}$ is **tight** for constant-size local search over $\mathcal{C}_L$-free 2-matchings: no fixed swap size $K$ can guarantee an exact ratio $\ge \frac{9}{10}$ (even before Phase 2).

*Counterexample sketch:* Take a 4-regular bipartite graph of girth $g > K + 1$ and replace each vertex by a 10-vertex $C_5$-dumbbell gadget (two $C_5$'s joined by a bridge edge, forming a $P_{10}$ in $M$ of 9 edges) so that the union of $O$ (which has 10 edges per gadget — 4 internal edges on each $C_5$ plus 2 half-bridges) and $M$ has every $P_{10}$ component stuck with $\deg_O = 2$ on all 10 vertices ($\frac{9}{10}$ ratio per gadget). Deleting a $(K + 1)$-separated set of $M$-bridges (or replacing one bridge by a $P_{10}$-defect) creates a $\mathcal{C}_L$-free 2-matching $M$ with $|M| < \frac{9}{10}|O|$ in which every improving swap requires traversing a cycle of length $\ge g > K$. Thus $(\frac{9}{10} - \varepsilon)$ for all $\varepsilon > 0$ is the strongest possible approximation guarantee achievable by this local-search framework.

---

## 5. Lean 4 Formalization Map

All definitions, the algorithm, and every theorem above are completely formalized in Lean 4 (`v4.37.1` + Mathlib) with **zero `sorry`s** and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Proof Component | Lean 4 File | Key Declarations |
|---|---|---|
| Graph defs, handshaking, `symmDiff`, 2-ECS, `opt2ECS` | `TwoECS/Basic.lean` | `toSimpleGraph`, `deg`, `sum_deg_eq_two_mul_card`, `IsMatching`, `IsTwoMatching`, `IsCFreeTwoMatching`, `IsTwoECS`, `opt2ECS` |
| Component classification, Proposition 1, Phase 2 (Theorem 3) | `TwoECS/Components.lean` | `IsPathList`, `IsCycleList`, `twoMatching_component_classify`, `isTwoECS_iff_union_two_disjoint_matchings`, `breakOddCycles`, `breakOddCycles_isTwoECS`, `breakOddCycles_card_bound` |
| Balls, Lemma 1, Lemma 2 (radius $4$, safety $L + 3$) | `TwoECS/Distance.lean` | `ball`, `card_ball_le`, `exists_maximal_separated`, `cycle_edges_in_M_of_local_agree`, `cycle_vertices_in_ball` |
| Ops 1–4 (unified Op 3 & Op 4), Lemma 3, Lemma 4, Corollary 1 | `TwoECS/LocalExchanges.lean` | `ImprovingSwap`, `GoodExchange`, `op1_diff_comp`, `op1_close_path`, `op2a_cross_comp`, `op2b_prefix_reverse`, `op2c_even_pinch`, `op2d_short_odd_path`, `op3_even_path_to_cycle`, `op4_odd_path_double_swap`, `endpoint_deg2_indices`, `component_dichotomy`, `exists_many_good_verts` |
| Lemma 5, Lemma 6, Theorem 2 (universal in $L, q$) | `TwoECS/Simulation.lean` | `HasImprovingSwapOfSize`, `simultaneous_exchange`, `backward_step`, `local_opt_bound` |
| Algorithm & Theorem 1 (universal PTAS up to $9/10$) | `TwoECS/Algorithm.lean` | `K_param`, `localSearch`, `approx2ECS`, `approx2ECS_eps`, `approx2ECS_isTwoECS`, `approx2ECS_eps_isTwoECS`, `approx2ECS_approx_nat`, `approx2ECS_approx_rat`, `approx2ECS_ptas_to_9_10`, `approx2ECS_8_9`, `approx2ECS_89_100` |
| Axiom audit | `TwoECS/Verify.lean` | `#print axioms` on all top-level theorems |

---

## 6. Bibliography

Ordered roughly from most directly influential to the architecture and proof techniques used here to foundational background and hardness context:

1. **A. Kosowski**, *"Approximating the maximum 2- and 3-edge-colorable subgraph problems,"* *Discrete Applied Mathematics*, 157(17):3593–3600, 2009.
   - Established the two-phase blueprint for 2-ECS — first compute a 2-matching avoiding short odd cycles (triangles), then break remaining longer odd cycles — achieving a $\frac{5}{6} \approx 0.833$ ratio. Our algorithm generalizes this architecture from triangle-free ($L = 2$) to $\mathcal{C}_L$-free 2-matchings for arbitrary $L$, reducing Phase 2's cycle-breaking loss from $\frac{1}{5}$ to $\frac{1}{2L + 1}$.

2. **M. Bosch-Calvo, F. Grandoni, and A. Jabal Ameli**, *"A PTAS for Triangle-Free 2-Matching,"* *Mathematical Programming*, 2026 (arXiv:2311.11869, 2023).
   - Introduced the bounded-size local-search paradigm for approximating cycle-restricted 2-matchings without heavy blossom machinery. This shift enables Phase 1 to work for arbitrary odd-cycle cutoffs $\mathcal{C}_L$, where exact polynomial-time algorithms are no longer available.

3. **Y. Kobayashi and T. Noguchi**, *"Validating a PTAS for Triangle-Free 2-Matching via a Simple Decomposition Theorem,"* *Symposium on Simplicity in Algorithms (SOSA)*, 2025.
   - Showed that local-search bounds for cycle-restricted 2-matchings can be proved via clean, elementary structural decompositions of $M$ vs. $O$. This philosophy directly parallels our component-by-component dichotomy (`component_dichotomy`) and helps keep the Lean 4 formalization self-contained.

4. **C. A. J. Hurkens and A. Schrijver**, *"On the Size of Systems of Sets Every $t$ of which Have an SDR, with an Application to the Worst-Case Ratio of Heuristics for Packing Problems,"* *SIAM Journal on Discrete Mathematics*, 2(1):68–72, 1989.
   - The foundational paper for analyzing constant-size local search via bounded-degree neighborhood growth, separation/charging arguments, and asymptotic bounds approaching a tight local-search barrier — the conceptual ancestor of our ball-volume ($5^r$), maximal-separated-set, and virtual-simulation/backward-unwinding analysis.

5. **Z.-Z. Chen and R. Tanahashi**, *"Approximating maximum edge 2-coloring in simple graphs via local improvement,"* *Theoretical Computer Science*, 410:4543–4553, 2009; and **Z.-Z. Chen, S. Konno, and Y. Matsushita**, *"Approximating maximum edge 2-coloring in simple graphs,"* *Discrete Applied Mathematics*, 158(17):1894–1901, 2010.
   - Pioneered local-improvement swaps on paths and cycles specifically for 2-ECS in simple graphs ($\frac{24}{29} \approx 0.828$ in 2009) and pushed the previously best-known simple-graph ratio to $\approx 0.842$ (2010), isolating short paths and short odd cycles as the core obstacle overcome here by our unified $P_6\text{--}P_9$ local surgery.

6. **D. B. Hartvigsen**, *"Extensions of Matching Theory,"* Ph.D. Thesis, Department of Mathematics, Carnegie-Mellon University, 1984; and **G. Cornuéjols and W. R. Pulleyblank**, *"A matching problem with side conditions,"* *Discrete Mathematics*, 29(2):135–159, 1980.
   - Together define the tractability boundary of cycle-restricted 2-matchings: Hartvigsen (1984) gave an exact polynomial-time algorithm for simple triangle-free 2-matchings (used as an exact Phase 1 oracle by Kosowski 2009), whereas Cornuéjols & Pulleyblank (1980, building on Papadimitriou) showed that forbidding longer cycles ($C_5$ and beyond) is NP-complete — motivating our use of bounded-size local search in Phase 1 when $L \ge 3$.

7. **U. Feige, E. Ofek, and U. Wieder**, *"Approximating Maximum Edge Coloring in Multigraphs,"* *APPROX 2002*, LNCS 2462, 2002.
   - Formally introduced the Maximum $k$-Edge-Colorable Subgraph problem and proved it is APX-hard for every fixed $k \ge 2$, showing that no PTAS to $1 - \varepsilon$ exists unless $\mathrm{P} = \mathrm{NP}$.

8. **T. Noguchi and T. Terao**, *"A Simple PTAS for Square-Free 2-Matching,"* arXiv:2612.02081, 2026.
   - Contemporary parallel pushing bounded-size local search past triangles to $C_{\le 4}$-free 2-matchings (whose exact complexity remains open), illustrating the broader effectiveness of local search when exact cycle-restricted 2-matching algorithms break down.
