# A Polynomial-Time $\ge \frac{6}{7}$-Approximation Algorithm for Maximum 2-Edge-Colorable Subgraph (2-ECS)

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

## 2. The Algorithm (`approx2ECS`)

Fix the constants:
$$L := 35, \qquad r_{\text{ball}} := L + 2 = 37, \qquad c := 5^{2 r_{\text{ball}}} = 5^{74}, \qquad T := 350 \cdot c, \qquad K^* := 3 \cdot 9^{T}.$$

Let $\mathcal{C}_L$ denote the family of all odd cycles of length at most $2L - 1 = 69$. We call a 2-matching $M \subseteq E$ **$\mathcal{C}_L$-free** if $M$ contains no odd cycle of length $\le 2L - 1$ (equivalently, every odd cycle in $M$ has length $\ge 2L + 1 = 71$).

**Algorithm `approx2ECS(G)`:**
1. **Phase 1 (Bounded-Size Local Search over $\mathcal{C}_L$-Free 2-Matchings):**
   - Initialize $M \leftarrow \emptyset$.
   - While there exists a subset $F \subseteq E$ with $|F| \le K^*$ such that $M \triangle F$ is a $\mathcal{C}_L$-free 2-matching and $|M \triangle F| > |M|$:
     - Update $M \leftarrow M \triangle F$.
   - Let $M_0$ be the resulting locally optimal $\mathcal{C}_L$-free 2-matching.
2. **Phase 2 (Odd-Cycle Breaking):**
   - Initialize $H \leftarrow M_0$.
   - While $H$ contains an odd cycle (which necessarily has length $\ge 2L + 1 = 71$):
     - Delete one edge from an odd cycle of $H$.
   - Return $H$.

### Polynomial Runtime Bound

Since $L = 35$, $K^* = 3 \cdot 9^{350 \cdot 5^{74}}$ is an absolute constant independent of $n = |V|$.

- **Phase 1:** Every iteration strictly increases $|M|$ by at least $1$, and every 2-matching satisfies $|M| \le n$ (by handshaking, $2|M| = \sum_{v \in V} \deg_M(v) \le 2n$). Thus Phase 1 performs at most $n$ iterations. In each iteration, there are
  $$\sum_{k=0}^{K^*} \binom{|E|}{k} \le \sum_{k=0}^{K^*} \binom{n^2}{k} = O\left(n^{2K^*}\right)$$
  candidate subsets $F \subseteq E$. For each candidate $F$, constructing $M' = M \triangle F$, checking $\deg_{M'}(v) \le 2$ for all $v \in V$, and traversing all connected components of $M'$ (which has $\le n$ edges) to check whether any odd cycle has length $\le 69$ takes $O(n)$ time. Hence Phase 1 runs in $O(n^{2K^* + 2})$ time.
- **Phase 2:** Finding an odd cycle in a 2-matching takes $O(n)$ time, and at most $n / 71 \le n$ edges are deleted, so Phase 2 runs in $O(n^2)$ time.

Therefore, `approx2ECS(G)` runs in deterministic polynomial time $O(n^{2K^* + 2})$.

---

## 3. Approximation Ratio Analysis

We prove the following main theorem (achieving $\frac{2443}{2840} \approx 0.8602 > \frac{6}{7} \approx 0.8571$).

**Theorem 1.** *For every finite simple undirected graph $G = (V, E)$, `approx2ECS(G)` outputs a valid 2-ECS $H \subseteq E$ satisfying*
$$2840 \cdot |H| \ge 2443 \cdot \mathrm{OPT}(G), \qquad \text{and in particular} \qquad 7 \cdot |H| \ge 6 \cdot \mathrm{OPT}(G).$$

Let $O \subseteq E$ be an optimal 2-ECS with $|O| = \mathrm{OPT}(G)$, and let $M_0$ be the locally optimal $\mathcal{C}_L$-free 2-matching returned by Phase 1.

### 3.1 Graph Distance Balls and Short-Cycle Locality

For any edge set $H \subseteq E$, vertex $u \in V$, and radius $r \in \mathbb{N}$, define the closed ball $B_H(u, r) \subseteq V$ inductively by $B_H(u, 0) = \{u\}$ and $B_H(u, r + 1) = B_H(u, r) \cup \bigcup_{w \in B_H(u, r)} N_H(w)$.

**Lemma 1 (Ball Volume and Maximal Separated Subset).** *If $\Delta(H) \le 4$, then $|B_H(u, r)| \le 5^r$ for all $u \in V$ and $r \ge 0$. Consequently, any vertex subset $S \subseteq V$ contains a subset $U \subseteq S$ such that $u_2 \notin B_H(u_1, r)$ for all distinct $u_1, u_2 \in U$, and $|S| \le |U| \cdot 5^r$.*

*Proof.* By induction on $r$: $|B_H(u, 0)| = 1 = 5^0$, and $|B_H(u, r+1)| \le |B_H(u, r)| + 4|B_H(u, r)| = 5|B_H(u, r)| \le 5^{r+1}$. Let $U \subseteq S$ be inclusion-maximal with the pairwise separation property. Every $v \in S$ must lie in $B_H(u, r)$ for some $u \in U$ (otherwise $U \cup \{v\}$ contradicts maximality, using symmetry $v \in B_H(u, r) \Leftrightarrow u \in B_H(v, r)$). Hence $|S| \le \sum_{u \in U} |B_H(u, r)| \le |U| \cdot 5^r$. $\square$

**Lemma 2 (Short-Cycle Locality).** *Let $L \ge 1$, $M \subseteq H \subseteq E$, $M' \subseteq E$, and $u \in V$. Suppose $M'$ agrees with $M$ on every edge incident to any vertex in $B_H(u, L + 2)$. If $p$ is a closed walk in $M'$ of length $\ell \le 2L - 1$ starting at $v_0 \in B_H(u, 3)$, then every edge of $p$ lies in $M$. In particular, if $M' \subseteq H$, then every vertex of $p$ lies in $B_H(u, L + 2)$.*

*Proof.* Write the vertices of $p$ as $v_0, v_1, \dots, v_\ell = v_0$. By induction on $i \le L - 1$, $v_i \in B_H(u, 3 + i) \subseteq B_H(u, L + 2)$; hence the edge $v_i v_{i+1} \in M'$ is incident to $v_i \in B_H(u, L + 2)$, so it belongs to $M \subseteq H$, which implies $v_{i+1} \in B_H(u, 3 + i + 1)$. This shows $v_i v_{i+1} \in M$ for all $0 \le i \le L - 1$. Applying the same induction to the reverse walk $p^{\mathrm{rev}}$ gives $v_{\ell - j} \in B_H(u, 3 + j) \subseteq B_H(u, L + 2)$ for all $0 \le j \le L - 1$. For any $L \le i \le \ell - 1$, we have $\ell - (i + 1) \le (2L - 1) - (L + 1) = L - 2 \le L - 1$, so $v_{i+1} \in B_H(u, L + 2)$ and hence $v_i v_{i+1} \in M$. $\square$

---

### 3.2 Local Exchanges and the Component Dichotomy Lemma

Fix any $\mathcal{C}_L$-free 2-matching $M \subseteq E$ ($L \ge 4$) and 2-ECS $O \subseteq E$, and let $H := M \cup O$ (note $\Delta(H) \le 4$).

- An **improving swap** is a set $S \subseteq M \cup O$ with $|S| \le 3$ such that $M \triangle S$ is a $\mathcal{C}_L$-free 2-matching and $|M \triangle S| > |M|$.
- A **good exchange** anchored at $u \in V$ is a set $S \subseteq M \cup O$ with $|S| \le 4$, all endpoints of edges in $S$ contained in $B_H(u, 3)$, such that $M \triangle S$ is a $\mathcal{C}_L$-free 2-matching, $|M \triangle S| = |M|$, and $|(M \triangle S) \cap O| > |M \cap O|$.
- Let $G_{\text{verts}}(M, O) := \{ u \in V : u \text{ admits a good exchange for } (M, O) \}$.

We use four families of local operations (all preserving $\mathcal{C}_L$-free 2-matching validity):

1. **Op 1 (Single-Edge Improving Swap, $|S| = 1$):**
   - *Op 1a (Cross-component):* If $e = ab \in O \setminus M$ connects two vertices with $\deg_M(a), \deg_M(b) \le 1$ in different path components of $M$, then $M \cup \{e\}$ merges two paths (no new cycle), giving an improving swap of size $1$.
   - *Op 1b (Closing an even or long odd path):* If $P = (p_0, \dots, p_{k-1})$ is a path component of $M$ ($k \ge 3$) with $p_0 p_{k-1} \in O \setminus M$ and either $k$ is even or $k \ge 2L + 1$, then $M \cup \{p_0 p_{k-1}\}$ closes $P$ into a valid cycle, giving an improving swap of size $1$.

2. **Op 2 (Size-2 Good Exchanges, $|S| = 2$, radius $\le 3$):**
   - *Op 2a (Cross-component / leaf swap):* If $a$ lies in a path component $P$ with $\deg_M(a) \le 1$, $w \notin P$ has $\deg_M(w) = 2$, and $aw \in O \setminus M$, then since $\deg_O(w) \le 2$ there exists an edge $wx \in M \setminus O$. Setting $S = \{aw, wx\}$ replaces $wx$ by a bridge $aw$ between $P$ and $w$'s component (no new cycle), with $\{a, w, x\} \subseteq B_H(a, 2) \subseteq B_H(a, 3)$, gaining $+1$ in $|M \cap O|$.
   - *Op 2b (Path prefix reversal):* On a path component $P = (p_0, \dots, p_{k-1})$, if $p_0 p_j \in O \setminus M$ ($2 \le j \le k - 2$) and $p_{j-1} p_j \notin O$, then $S = \{p_0 p_j, p_{j-1} p_j\}$ reorders $P$ into the single path $(p_{j-1}, \dots, p_0, p_j, \dots, p_{k-1})$ (no cycles), with $\{p_0, p_j, p_{j-1}\} \subseteq B_H(p_0, 2)$, gaining $+1$ in $|M \cap O|$.
   - *Op 2c (Even-cycle pinch):* On a path component $P = (p_0, \dots, p_{k-1})$, if $p_0 p_j \in O \setminus M$ ($2 \le j \le k - 2$) with **$j$ odd** and $p_j p_{j+1} \notin O$, then $S = \{p_0 p_j, p_j p_{j+1}\}$ splits $P$ into the **even** cycle $(p_0, \dots, p_j)$ of length $j + 1$ and the remaining path $(p_{j+1}, \dots, p_{k-1})$ (no odd cycles!), with $\{p_0, p_j, p_{j+1}\} \subseteq B_H(p_0, 2)$, gaining $+1$ in $|M \cap O|$.
   - *Op 2d (Short odd path close-and-break):* On a path component $P = (p_0, \dots, p_{k-1})$ with $k \in \{3, 5, 7\}$ and $p_0 p_{k-1} \in O \setminus M$, since $O$ has no odd cycle, some path edge $p_i p_{i+1} \in M \setminus O$. Setting $S = \{p_0 p_{k-1}, p_i p_{i+1}\}$ turns $P$ into a single path (a rotation of $P$), and since $k \le 7$ with $p_0 p_{k-1} \in H$, every vertex of $P$ lies in $B_H(p_0, 3)$, gaining $+1$ in $|M \cap O|$.

3. **Op 3 ($P_6 \to C_6$ Improving Swap, $|S| = 3$):**
   On a 6-vertex path $P = (p_0, p_1, p_2, p_3, p_4, p_5)$ with $p_0 p_2 \in O$ and $p_1 p_5 \in O$, setting $S = \{p_0 p_2, p_1 p_2, p_1 p_5\}$ replaces $P$ by the even 6-cycle $(p_0, p_1, p_5, p_4, p_3, p_2)$, increasing $|M|$ by $+1$.

4. **Op 4 ($P_7$ Double-Swap Good Exchange, $|S| = 4$, radius $\le 3$):**
   On a 7-vertex path $P = (p_0, \dots, p_6)$ with $p_0 p_4, p_2 p_6 \in O$ and $p_1 p_2, p_4 p_5 \notin O$, setting $S = \{p_1 p_2, p_4 p_5, p_0 p_4, p_2 p_6\}$ transforms $P$ into the single path $(p_1, p_0, p_4, p_3, p_2, p_6, p_5)$, with all endpoints in $B_H(p_0, 3)$ (since $p_0, p_1, p_4 \in B_H(p_0, 1)$, $p_2, p_5 \in B_H(p_0, 2)$, and $p_6 \in B_H(p_0, 3)$), preserving $|M|$ and gaining $+2$ in $|M \cap O|$.

**Lemma 3 (Endpoint Stuck Structure).** *Suppose $M$ admits no improving swap of size $\le 3$, and let $P = (p_0, \dots, p_{k-1})$ be a path component of $M$ with $2 \le k \le 7$ and $p_0 \notin G_{\text{verts}}(M, O)$. Then every $O$-neighbor $w$ of $p_0$ with $w \ne p_1$ satisfies $w = p_j$ for some **even** index $j$ with $2 \le j \le k - 2$, $p_{j-1} p_j \in O$, and $p_j p_{j+1} \notin O$.*

*Proof.* Since $p_0 w \in O \setminus M$, we must have $w \in P$ (else Op 1a or Op 2a applies), $w \ne p_0$ (no self-loops), $w \ne p_1$, and $w \ne p_{k-1}$ (else Op 1b if $k$ is even, or Op 2d if $k$ is odd). Thus $w = p_j$ for some $2 \le j \le k - 2$. By Op 2b, $p_{j-1} p_j \in O$. Since $p_j$ now has two distinct $O$-neighbors $p_0$ and $p_{j-1}$ and $\deg_O(p_j) \le 2$, we get $p_j p_{j+1} \notin O$. Finally, $j$ must be even, since odd $j$ would trigger Op 2c. $\square$

**Lemma 4 (Component Dichotomy Lemma).** *Suppose $M$ admits no improving swap of size $\le 3$. For every connected component $C$ of $M$,*
$$7 \sum_{v \in C} \deg_O(v) \le 8 \sum_{v \in C} \deg_M(v) + 14 \cdot |C \cap G_{\text{verts}}(M, O)|.$$

*Proof.*
- **Cycle component $C$:** Every $v \in C$ has $\deg_M(v) = 2 \ge \deg_O(v)$, so $7 \sum_C \deg_O \le 7 \sum_C \deg_M \le 8 \sum_C \deg_M$.
- **Path component $C$ of $k \ge 1$ vertices:** Since $\sum_{v \in C} \deg_M(v) = 2(k - 1)$ and $\sum_{v \in C} \deg_O(v) \le 2k$, we always have $\sum_C \deg_O \le \sum_C \deg_M + 2$.
  - If $|C \cap G_{\text{verts}}(M, O)| \ge 1$, then $7 \sum_C \deg_O \le 7 \sum_C \deg_M + 14 \le 8 \sum_C \deg_M + 14 |C \cap G_{\text{verts}}|$.
  - If $C \cap G_{\text{verts}}(M, O) = \emptyset$ and $k \ge 8$, then $\sum_C \deg_M = 2(k - 1) \ge 14$, so $7 \sum_C \deg_O \le 7 \sum_C \deg_M + 14 \le 8 \sum_C \deg_M$.
  - Now assume $C \cap G_{\text{verts}}(M, O) = \emptyset$ and $1 \le k \le 7$:
    - **$k = 1$ ($P_1$):** If $p_0$ has any $O$-neighbor $w$, then Op 1a (if $\deg_M(w) \le 1$) or Op 2a (if $\deg_M(w) = 2$) applies. Hence $\deg_O(p_0) = 0$.
    - **$2 \le k \le 5$ ($P_2, P_3, P_4, P_5$):** Neither endpoint can have $\deg_O = 2$: by Lemma 3, the only even $j$ with $2 \le j \le k - 2$ is $j = 2$, so $\deg_O(p_0) = 2$ forces $N_O(p_0) = \{p_1, p_2\}$ and $p_1 p_2 \in O$, forming a triangle in $O$ (impossible). By path reversal, $\deg_O(p_{k-1}) \le 1$ as well. Hence $\sum_C \deg_O \le \sum_C \deg_M$.
    - **$k = 6$ ($P_6$):** We show $\deg_O(p_0) \le 1$ or $\deg_O(p_5) \le 1$, which implies $\sum_C \deg_O \le \sum_C \deg_M + 1$ and $7 \cdot 1 \le 10 = \sum_C \deg_M$. Suppose for contradiction $\deg_O(p_0) = \deg_O(p_5) = 2$. By Lemma 3 (ruling out the triangle $p_0 p_1 p_2$), either $N_O(p_0) = \{p_1, p_4\}$ (with $p_3 p_4 \in O$) or $N_O(p_0) = \{p_2, p_4\}$ (with $p_1 p_2, p_3 p_4 \in O$). Symmetrically, either $N_O(p_5) = \{p_4, p_1\}$ (with $p_1 p_2 \in O$) or $N_O(p_5) = \{p_3, p_1\}$ (with $p_3 p_4, p_1 p_2 \in O$). Three of the four combinations force $\deg_O(p_1) \ge 3$ or $\deg_O(p_4) \ge 3$, and the fourth ($N_O(p_0) = \{p_2, p_4\}$, $N_O(p_5) = \{p_3, p_1\}$) triggers Op 3 ($P_6 \to C_6$).
    - **$k = 7$ ($P_7$):** We show $\deg_O(p_0) \le 1$ or $\deg_O(p_6) \le 1$, which implies $\sum_C \deg_O \le \sum_C \deg_M + 1$ and $7 \cdot 1 \le 12 = \sum_C \deg_M$. Suppose for contradiction $\deg_O(p_0) = \deg_O(p_6) = 2$. By Lemma 3, $N_O(p_0) \in \{\{p_1, p_4\}, \{p_2, p_4\}\}$ (with $p_3 p_4 \in O$ and $p_4 p_5 \notin O$ in the first case, and $p_1 p_2, p_3 p_4 \in O$ in the second), and symmetrically $N_O(p_6) \in \{\{p_5, p_2\}, \{p_4, p_2\}\}$ (with $p_2 p_3 \in O$ and $p_1 p_2 \notin O$ in the first case, and $p_4 p_5, p_2 p_3 \in O$ in the second). Three combinations force $\deg_O(p_2) \ge 3$ or $\deg_O(p_4) \ge 3$, and the fourth ($N_O(p_0) = \{p_1, p_4\}$, $N_O(p_6) = \{p_5, p_2\}$) triggers Op 4 ($P_7$ double-swap). $\square$

Summing Lemma 4 over all connected components $C$ of $M$ and dividing by $2$ (using $\sum_v \deg_O(v) = 2|O|$ and $\sum_v \deg_M(v) = 2|M|$) yields:

**Corollary 1.** *If $M$ admits no improving swap of size $\le 3$, then $7|O| \le 8|M| + 7|G_{\text{verts}}(M, O)|$.*

---

### 3.3 Virtual Simulation: Simultaneous Exchange and Backward Step

**Lemma 5 (Simultaneous Exchange).** *Let $L \ge 1$, $M$ a $\mathcal{C}_L$-free 2-matching, $O$ a 2-ECS, $H = M \cup O$, and $U \subseteq G_{\text{verts}}(M, O)$ be pairwise $2(L + 2)$-separated in $H$, with good exchange $S_u$ for each $u \in U$. Set $M' := M \triangle \bigcup_{u \in U} S_u$. Then $M' \subseteq M \cup O$, $M'$ is a $\mathcal{C}_L$-free 2-matching, $|M'| = |M|$, and $|M' \cap O| \ge |M \cap O| + |U|$.*

*Proof.* Since $u_2 \notin B_H(u_1, 2(L + 2))$, the balls $B_H(u, L + 2)$ ($u \in U$) are pairwise disjoint. Each $S_u$ has all endpoints in $B_H(u, 3) \subseteq B_H(u, L + 2)$, so the sets $S_u$ are pairwise vertex-disjoint (hence edge-disjoint). Thus every vertex sees at most one $S_u$, preserving $\deg_{M'}(v) \le 2$, $|M'| = |M|$, and gaining $\ge 1$ in $|M' \cap O|$ per $u \in U$. For any short odd cycle $p$ in $M'$ of length $\le 2L - 1$: if $p$ uses no edge from $\bigcup_{u \in U} S_u$, then $p$ lies in $M$ (contradiction); if $p$ uses an edge of $S_{u_0}$, rotating $p$ to an endpoint $v_0 \in B_H(u_0, 3)$ and applying Lemma 2 places all vertices of $p$ in $B_H(u_0, L + 2)$, so $p$ avoids $S_u$ for all $u \ne u_0$ and hence lies in $M \triangle S_{u_0}$ (contradicting validity of $S_{u_0}$). $\square$

**Lemma 6 (Backward Step).** *Under the setup of Lemma 5, if $M'$ admits an improving swap $D \subseteq E$ of size $|D| \le k$, then $M$ admits an improving swap $F \subseteq E$ of size $|F| \le 9k$.*

*Proof.* Define $U' := \{ u \in U : \exists e \in D,\; \exists v \in e,\; v \in B_H(u, L + 2) \}$ and $U_{\mathrm{rem}} := U \setminus U'$. Since the balls $B_H(u, L + 2)$ are pairwise disjoint, each edge of $D$ hits at most $2$ balls, so $|U'| \le 2|D|$. Set $F := (\bigcup_{u \in U'} S_u) \triangle D$ and $M_{\mathrm{res}} := M \triangle F$. Then:
1. **Size:** $|F| \le \sum_{u \in U'} |S_u| + |D| \le 4|U'| + |D| \le 9|D| \le 9k$.
2. **Cardinality:** Since $M' \triangle D = M_{\mathrm{res}} \triangle (\bigcup_{u \in U_{\mathrm{rem}}} S_u)$ and $F$ touches no edge of $S_u$ for $u \in U_{\mathrm{rem}}$, each $S_u$ ($u \in U_{\mathrm{rem}}$) preserves cardinality on $M_{\mathrm{res}}$ as on $M$. Hence $|M_{\mathrm{res}}| = |M' \triangle D| > |M'| = |M|$.
3. **Degrees:** For $v \in B_H(u, L + 2)$ ($u \in U_{\mathrm{rem}}$), no edge of $F$ is incident to $v$, so $\deg_{M_{\mathrm{res}}}(v) = \deg_M(v) \le 2$; otherwise no edge of $\bigcup_{u \in U_{\mathrm{rem}}} S_u$ is incident to $v$, so $\deg_{M_{\mathrm{res}}}(v) = \deg_{M' \triangle D}(v) \le 2$.
4. **No short odd cycles:** Let $p$ be a short odd cycle in $M_{\mathrm{res}}$ of length $\le 2L - 1$. If $p$ visits no vertex of $\bigcup_{u \in U_{\mathrm{rem}}} B_H(u, 3)$, then $p$ uses no edge of $\bigcup_{u \in U_{\mathrm{rem}}} S_u$, so $p$ lies in $M' \triangle D$ (contradiction). If $p$ visits some $v_0 \in B_H(u, 3)$ ($u \in U_{\mathrm{rem}}$), then since no edge of $F$ has an endpoint in $B_H(u, L + 2)$, $M_{\mathrm{res}}$ agrees with $M$ on all edges incident to $B_H(u, L + 2)$; by Lemma 2, every edge of $p$ lies in $M$ (contradiction). $\square$

**Theorem 2 (Phase 1 Local-Optimality Bound).** *Let $L \ge 4$, $c = 5^{2(L + 2)}$, $T = 350 c$, and $K = 3 \cdot 9^T$. If $M_0$ is a $\mathcal{C}_L$-free 2-matching admitting no improving swap of size $\le K$, then $400|M_0| \ge 349|O|$.*

*Proof.* Suppose for contradiction that $400|M_0| < 349|O|$ (so $|O| > 0$). We prove by induction on $t \in \mathbb{N}$ that every $\mathcal{C}_L$-free 2-matching $M \subseteq M_0 \cup O$ with $|M| = |M_0|$ and $350 c (|O| - |M \cap O|) \le t |O|$ admits an improving swap of size $\le 3 \cdot 9^t$:
- **$t = 0$:** Then $|O| \le |M \cap O| \le |M| = |M_0|$, contradicting $400|M_0| < 349|O|$.
- **$t \to t + 1$:** Either $M$ already admits an improving swap of size $\le 3 \le 3 \cdot 9^{t+1}$, or Corollary 1 gives $7|O| - 8|M| \le 7|G_{\text{verts}}(M, O)|$. Multiplying by $50$ yields $350|G_{\text{verts}}(M, O)| \ge 350|O| - 400|M_0| > |O|$. Applying Lemma 1 with $r = 2(L + 2)$ produces a $2(L + 2)$-separated subset $U \subseteq G_{\text{verts}}(M, O)$ with $350 c |U| \ge 350 |G_{\text{verts}}(M, O)| > |O|$. By Lemma 5, $M' = M \triangle \bigcup_{u \in U} S_u$ satisfies $M' \subseteq M_0 \cup O$, $|M'| = |M_0|$, and
  $$350 c (|O| - |M' \cap O|) \le 350 c (|O| - |M \cap O|) - 350 c |U| < (t + 1)|O| - |O| = t|O|.$$
  By the induction hypothesis, $M'$ admits an improving swap of size $\le 3 \cdot 9^t$, and by Lemma 6, $M$ admits an improving swap of size $\le 9 \cdot 3 \cdot 9^t = 3 \cdot 9^{t+1}$.

Setting $t = T = 350 c$ and $M = M_0$ (where $350 c (|O| - |M_0 \cap O|) \le T |O|$ holds trivially) shows that $M_0$ admits an improving swap of size $\le 3 \cdot 9^T = K$, contradicting local optimality of $M_0$. $\square$

---

### 3.4 Phase 2 Bound and Final Ratio

**Theorem 3 (Phase 2 Bound).** *For any $\mathcal{C}_L$-free 2-matching $M_0$, `breakOddCycles(M_0)` outputs a valid 2-ECS $H \subseteq M_0$ with $(2L + 1)|H| \ge 2L|M_0|$.*

*Proof.* Let $\Phi_{\text{odd}}(M)$ be the number of edges of $M$ lying on some odd cycle of $M$. Deleting one edge $e$ from an odd cycle component $C$ of $M$ (which has length $|C| \ge 2L + 1$ since $M$ is $\mathcal{C}_L$-free) turns $C$ into a path component while preserving monotonicity of odd-cycle membership on $M \setminus \{e\}$. Thus each deletion reduces $|M|$ by $1$ and reduces $\Phi_{\text{odd}}(M)$ by at least $|C| \ge 2L + 1$. By induction, $(2L + 1)(|M_0| - |H|) \le \Phi_{\text{odd}}(M_0) \le |M_0|$, which rearranges to $(2L + 1)|H| \ge 2L|M_0|$. $\square$

**Proof of Theorem 1.** With $L = 35$, Theorem 2 gives $400|M_0| \ge 349|O|$ and Theorem 3 gives $71|H| \ge 70|M_0|$. Combining these:
$$28400 \cdot |H| = 400 \cdot 71 |H| \ge 400 \cdot 70 |M_0| \ge 70 \cdot 349 |O| = 24430 \cdot |O|.$$
Dividing by $10$ gives $2840|H| \ge 2443|O|$. Finally, since $7 \cdot 2443 = 17101 \ge 17040 = 6 \cdot 2840$, we obtain
$$7|H| \ge 6|O| = 6 \cdot \mathrm{OPT}(G), \qquad \text{i.e.,} \qquad |H| \ge \frac{6}{7} \cdot \mathrm{OPT}(G). \quad \square$$

*Remark.* Choosing larger $L$ and smaller $\varepsilon > 0$ in the same framework yields a polynomial-time $(\frac{7}{8} - \delta)$-approximation algorithm for 2-ECS for any $\delta > 0$.

---

## 4. Lean 4 Formalization Map

All definitions, the algorithm, and every theorem above are completely formalized in Lean 4 (`v4.37.1` + Mathlib) with **zero `sorry`s** and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Proof Component | Lean 4 File | Key Declarations |
|---|---|---|
| Graph defs, handshaking, `symmDiff`, 2-ECS, `opt2ECS` | `TwoECS/Basic.lean` | `toSimpleGraph`, `deg`, `sum_deg_eq_two_mul_card`, `IsMatching`, `IsTwoMatching`, `IsCFreeTwoMatching`, `IsTwoECS`, `opt2ECS` |
| Component classification, Proposition 1, Phase 2 (Theorem 3) | `TwoECS/Components.lean` | `IsPathList`, `IsCycleList`, `twoMatching_component_classify`, `isTwoECS_iff_union_two_disjoint_matchings`, `breakOddCycles`, `breakOddCycles_isTwoECS`, `breakOddCycles_card_bound` |
| Balls, Lemma 1, Lemma 2 | `TwoECS/Distance.lean` | `ball`, `card_ball_le`, `exists_maximal_separated`, `cycle_edges_in_M_of_local_agree`, `cycle_vertices_in_ball` |
| Ops 1–4, Lemma 3, Lemma 4, Corollary 1 | `TwoECS/LocalExchanges.lean` | `ImprovingSwap`, `GoodExchange`, `op1_diff_comp`, `op1_close_path`, `op2a_cross_comp`, `op2b_prefix_reverse`, `op2c_even_pinch`, `op2d_short_odd_path`, `op3_p6_to_c6`, `op4_p7_double_swap`, `component_dichotomy`, `exists_many_good_verts` |
| Lemma 5, Lemma 6, Theorem 2 | `TwoECS/Simulation.lean` | `HasImprovingSwapOfSize`, `simultaneous_exchange`, `backward_step`, `local_opt_bound` |
| Algorithm & Theorem 1 | `TwoECS/Algorithm.lean` | `L_param`, `K_star`, `localSearch`, `approx2ECS`, `approx2ECS_isTwoECS`, `approx2ECS_approx_tight`, `approx2ECS_approx_nat`, `approx2ECS_approx_rat` |
| Axiom audit | `TwoECS/Verify.lean` | `#print axioms` on all top-level theorems |
