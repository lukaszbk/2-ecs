# Maximum 2-Edge-Colorable Subgraph (2-ECS): ≥ 6/7-Approximation in Lean 4

<!-- Uncomment and replace <USER>/<REPO> once pushed to GitHub:
[![Lean 4 CI](https://github.com/<USER>/<REPO>/actions/workflows/ci.yml/badge.svg)](https://github.com/<USER>/<REPO>/actions/workflows/ci.yml)
-->

A deterministic polynomial-time approximation algorithm for the **Maximum 2-Edge-Colorable Subgraph (2-ECS)** problem on finite simple undirected graphs, together with a complete, machine-checked **Lean 4 (`v4.37.1`) + Mathlib** proof with **zero `sorry`s** and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

Given a finite simple undirected graph $G = (V, E)$, the **Maximum 2-Edge-Colorable Subgraph (2-ECS)** problem asks for a maximum-edge subgraph $H \subseteq G$ whose connected components are paths and even cycles — equivalently, the union of two edge-disjoint matchings.

- **Approximation guarantee:** The algorithm `approx2ECS` outputs a valid 2-ECS $H \subseteq G$ satisfying
  $$|E(H)| \ge \frac{2443}{2840} \cdot \mathrm{OPT}(G) \approx 0.8602 \cdot \mathrm{OPT}(G) > \frac{6}{7} \cdot \mathrm{OPT}(G).$$
  The same proof framework generalizes to a polynomial-time $(\frac{7}{8} - \delta)$-approximation for any $\delta > 0$.
- **Runtime:** Deterministic polynomial time $O(n^{2K^* + 2})$, where $K^* = 3 \cdot 9^{350 \cdot 5^{74}}$ is an absolute constant independent of $n = |V|$.
- **Formal verification:** All graph definitions, the equivalence with unions of two disjoint matchings, the algorithm construction, and the approximation theorems are formalized in Lean 4 with zero `sorry`s.

## Algorithm Summary

Let $\mathcal{C}_{35}$ denote all odd cycles of length at most $2 \cdot 35 - 1 = 69$.

1. **Phase 1 (`localSearch`):** Starting from $M = \emptyset$, repeatedly apply any symmetric-difference swap $F \subseteq E(G)$ with $|F| \le K^* = 3 \cdot 9^{350 \cdot 5^{74}}$ such that $M \triangle F$ is a $\mathcal{C}_{35}$-free 2-matching with $|M \triangle F| > |M|$, until locally optimal. A virtual-simulation argument shows $|M_0| \ge \frac{349}{400}\,\mathrm{OPT}(G)$.
2. **Phase 2 (`breakOddCycles`):** While the subgraph contains an odd cycle (necessarily of length $\ge 71$), delete one edge from an odd cycle. This yields a valid 2-ECS $H$ with $|H| \ge \frac{70}{71}|M_0|$.

See [PROOF.md](PROOF.md) for the complete self-contained informal proof and runtime analysis.

## Main Formalized Theorems

| Theorem | File | Statement |
|---|---|---|
| `TwoECS.isTwoECS_iff_union_two_disjoint_matchings` | `TwoECS/Components.lean` | `IsTwoECS G M ↔ ∃ M₁ M₂, IsMatching G M₁ ∧ IsMatching G M₂ ∧ Disjoint M₁ M₂ ∧ M₁ ∪ M₂ = M` |
| `TwoECS.approx2ECS_isTwoECS` | `TwoECS/Algorithm.lean` | `IsTwoECS G (approx2ECS G)` |
| `TwoECS.approx2ECS_approx_tight` | `TwoECS/Algorithm.lean` | `2443 * opt2ECS G ≤ 2840 * (approx2ECS G).card` |
| `TwoECS.approx2ECS_approx_nat` | `TwoECS/Algorithm.lean` | `6 * opt2ECS G ≤ 7 * (approx2ECS G).card` |
| `TwoECS.approx2ECS_approx_rat` | `TwoECS/Algorithm.lean` | `(6 / 7 : ℚ) * (opt2ECS G : ℚ) ≤ ((approx2ECS G).card : ℚ)` |

## Repository Structure

```text
.
├── PROOF.md                    # Complete informal proof, runtime analysis, and formalization map
├── TwoECS.lean                 # Root Lean library export
├── TwoECS/
│   ├── Basic.lean              # Edge-set graphs, degrees, handshaking, symmDiff, 2-ECS, opt2ECS
│   ├── Components.lean         # 2-matching component classification, 2-ECS equivalence, Phase 2
│   ├── Distance.lean           # Radius-r balls, volume bound (≤ 5^r), short-cycle locality
│   ├── LocalExchanges.lean     # Ops 1–4, Component Dichotomy Lemma, global counting bound
│   ├── Simulation.lean         # Simultaneous exchange, backward step, Phase 1 local-opt bound
│   ├── Algorithm.lean          # Constants, localSearch, approx2ECS, and main 6/7 theorems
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
'TwoECS.approx2ECS_approx_tight' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoECS.approx2ECS_approx_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoECS.approx2ECS_approx_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
```
