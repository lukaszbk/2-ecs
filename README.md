# Maximum 2-Edge-Colorable Subgraph (2-ECS): $(9/10 - \varepsilon)$-Approximation in Lean 4

<!-- Uncomment and replace <USER>/<REPO> once pushed to GitHub:
[![Lean 4 CI](https://github.com/<USER>/<REPO>/actions/workflows/ci.yml/badge.svg)](https://github.com/<USER>/<REPO>/actions/workflows/ci.yml)
-->

A deterministic polynomial-time approximation algorithm scheme up to $\frac{9}{10}$ for the **Maximum 2-Edge-Colorable Subgraph (2-ECS)** problem on finite simple undirected graphs, together with a complete, machine-checked **Lean 4 (`v4.37.1`) + Mathlib** proof with **zero `sorry`s** and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

Given a finite simple undirected graph $G = (V, E)$, the **Maximum 2-Edge-Colorable Subgraph (2-ECS)** problem asks for a maximum-edge subgraph $H \subseteq G$ whose connected components are paths and even cycles — equivalently, the union of two edge-disjoint matchings.

- **Universal approximation guarantee (PTAS-style up to $\frac{9}{10}$):**
  - For every integer $L \ge 1$, `approx2ECS L G` outputs a valid 2-ECS $H \subseteq G$ satisfying
    $$|E(H)| \ge \left(\frac{9}{10} - \frac{1}{L}\right) \mathrm{OPT}(G).$$
  - For every rational $\varepsilon > 0$, `approx2ECS_eps ε G` (instantiated at $L = \mathrm{den}(\varepsilon)$) outputs a valid 2-ECS $H \subseteq G$ satisfying
    $$|E(H)| \ge \left(\frac{9}{10} - \varepsilon\right) \mathrm{OPT}(G).$$
  - Concrete corollaries include $|E(H)| \ge \frac{8}{9}\,\mathrm{OPT}(G)$ ($L = 90$) and $|E(H)| \ge \frac{89}{100}\,\mathrm{OPT}(G)$ ($L = 100$).
- **Tightness:** The $\frac{9}{10}$ threshold is tight for constant-size local search over $\mathcal{C}_L$-free 2-matchings (see Section 4 of [PROOF.md](PROOF.md)).
- **Runtime:** For every fixed $L \ge 1$ (equivalently, every fixed $\varepsilon > 0$), deterministic polynomial time $O(n^{2 K(L) + 2})$, where $K(L) = 3 \cdot 9^{2L \cdot 5^{2(L + 3)}}$ is a constant independent of $n = |V|$ and $m = |E|$.
- **Formal verification:** All graph definitions, the equivalence with unions of two disjoint matchings, the algorithm construction, and the universal approximation theorems are formalized in Lean 4 with zero `sorry`s.

## Algorithm Summary

Given odd-cycle cutoff / precision parameter $L \ge 1$, let $\mathcal{C}_L$ denote all odd cycles of length at most $2L - 1$, and set $K(L) = 3 \cdot 9^{2L \cdot 5^{2(L + 3)}}$.

1. **Phase 1 (`localSearch`):** Starting from $M = \emptyset$, repeatedly apply any symmetric-difference swap $F \subseteq E(G)$ with $|F| \le K(L)$ such that $M \triangle F$ is a $\mathcal{C}_L$-free 2-matching with $|M \triangle F| > |M|$, until locally optimal. A virtual-simulation argument using unified local exchanges through $P_9$ shows $9L \cdot \mathrm{OPT}(G) \le 10L \cdot |M_0| + 5 \cdot \mathrm{OPT}(G)$.
2. **Phase 2 (`breakOddCycles`):** While the subgraph contains an odd cycle (necessarily of length $\ge 2L + 1$), delete one edge from an odd cycle. This yields a valid 2-ECS $H$ with $(2L + 1)|H| \ge 2L|M_0|$, combining with Phase 1 to give $|H| \ge (\frac{9}{10} - \frac{1}{L})\mathrm{OPT}(G)$.

See [OVERVIEW.md](OVERVIEW.md) for a short plain-English visual walkthrough of the proof ideas, or [PROOF.md](PROOF.md) for the complete self-contained formal proof, runtime analysis, and tightness barrier.

## Main Formalized Theorems

| Theorem | File | Statement |
|---|---|---|
| `TwoECS.isTwoECS_iff_union_two_disjoint_matchings` | `TwoECS/Components.lean` | `IsTwoECS G M ↔ ∃ M₁ M₂, IsMatching G M₁ ∧ IsMatching G M₂ ∧ Disjoint M₁ M₂ ∧ M₁ ∪ M₂ = M` |
| `TwoECS.approx2ECS_isTwoECS` | `TwoECS/Algorithm.lean` | `IsTwoECS G (approx2ECS L G)` |
| `TwoECS.approx2ECS_eps_isTwoECS` | `TwoECS/Algorithm.lean` | `IsTwoECS G (approx2ECS_eps ε G)` |
| `TwoECS.approx2ECS_approx_nat` | `TwoECS/Algorithm.lean` | `1 ≤ L → 9 * L * opt2ECS G ≤ 10 * L * (approx2ECS L G).card + 10 * opt2ECS G` |
| `TwoECS.approx2ECS_approx_rat` | `TwoECS/Algorithm.lean` | `1 ≤ L → ((9 / 10 : ℚ) - 1 / (L : ℚ)) * (opt2ECS G : ℚ) ≤ ((approx2ECS L G).card : ℚ)` |
| `TwoECS.approx2ECS_ptas_to_9_10` | `TwoECS/Algorithm.lean` | `0 < ε → ((9 / 10 : ℚ) - ε) * (opt2ECS G : ℚ) ≤ ((approx2ECS_eps ε G).card : ℚ)` |
| `TwoECS.approx2ECS_8_9` | `TwoECS/Algorithm.lean` | `8 * opt2ECS G ≤ 9 * (approx2ECS 90 G).card` |
| `TwoECS.approx2ECS_89_100` | `TwoECS/Algorithm.lean` | `89 * opt2ECS G ≤ 100 * (approx2ECS 100 G).card` |

## Repository Structure

```text
.
├── OVERVIEW.md                 # Plain-English visual guide to the proof ideas and stages
├── figures/                    # Explanatory diagrams embedded in OVERVIEW.md
├── PROOF.md                    # Complete formal proof, runtime analysis, tightness barrier, map, and bibliography
├── TwoECS.lean                 # Root Lean library export
├── TwoECS/
│   ├── Basic.lean              # Edge-set graphs, degrees, handshaking, symmDiff, 2-ECS, opt2ECS
│   ├── Components.lean         # 2-matching component classification, 2-ECS equivalence, Phase 2
│   ├── Distance.lean           # Radius-r balls, volume bound (≤ 5^r), short-cycle locality (r=4, L+3)
│   ├── LocalExchanges.lean     # Ops 1–4 (unified Op 3 & Op 4), P6–P9 Component Dichotomy, global bound
│   ├── Simulation.lean         # Simultaneous exchange, backward step, universal Phase 1 local-opt bound
│   ├── Algorithm.lean          # K_param, localSearch, approx2ECS, approx2ECS_eps, and (9/10 - ε) theorems
│   └── Verify.lean             # #print axioms audit harness
├── lean-toolchain              # leanprover/lean4:v4.37.1
├── lakefile.toml               # Lake package configuration (Mathlib v4.37.1)
├── lake-manifest.json          # Pinned dependency revisions
└── .github/workflows/ci.yml    # GitHub Actions CI (build, zero-sorry check, axiom audit)
```

## Building and Verifying Locally

### Prerequisites
Install [`elan`](https://github.com/leanprover/elan) (the Lean version manager). It will automatically pick up `leanprover/lean4:v4.37.1` from `lean-toolchain`.

### Build & Verify
```bash
# 1. Fetch precompiled Mathlib .olean files (avoids compiling Mathlib from scratch)
lake exe cache get

# 2. Build all Lean modules
lake build

# 3. Audit axioms of all main theorems
lake env lean TwoECS/Verify.lean

# 4. Confirm zero sorry / admit / custom axiom declarations
grep -rnE '\bsorry\b|\badmit\b|^axiom\b' TwoECS TwoECS.lean
```

Expected output from `lake env lean TwoECS/Verify.lean`:
```text
'TwoECS.isTwoECS_iff_union_two_disjoint_matchings' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoECS.approx2ECS_isTwoECS' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoECS.approx2ECS_eps_isTwoECS' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoECS.approx2ECS_approx_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoECS.approx2ECS_approx_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoECS.approx2ECS_ptas_to_9_10' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoECS.approx2ECS_8_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoECS.approx2ECS_89_100' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Bibliography

See [PROOF.md §6](PROOF.md#6-bibliography) for the annotated bibliography ordered by direct relevance to this work (covering Kosowski 2009; Bosch-Calvo, Grandoni & Jabal Ameli 2023/2026; Kobayashi & Noguchi 2025; Hurkens & Schrijver 1989; Chen & Tanahashi 2009 / Chen, Konno & Matsushita 2010; Hartvigsen 1984 / Cornuéjols & Pulleyblank 1980; Feige, Ofek & Wieder 2002; and Noguchi & Terao 2026).
