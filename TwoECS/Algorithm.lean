import TwoECS.Simulation

set_option linter.unusedSectionVars false

/-!
# The 6/7-Approximation Algorithm for Maximum 2-Edge-Colorable Subgraph (2-ECS)

This file defines:
1. The fixed algorithm constants `L_param = 35`, `r_ball = 37`, `c_ball = 5 ^ 74`,
   `T_steps = 350 * c_ball`, and `K_star = 3 * 9 ^ T_steps`.
2. Phase 1 (`localSearch`): bounded-size local search over `C`-free 2-matchings.
3. The full algorithm `approx2ECS`: Phase 1 followed by Phase 2 (`breakOddCycles`).
4. The main theorems:
   - `approx2ECS_isTwoECS`: `approx2ECS G` is a valid 2-ECS (equivalently, union of two
     edge-disjoint matchings).
   - `approx2ECS_approx_nat`: `6 * opt2ECS G ≤ 7 * (approx2ECS G).card`.
   - `approx2ECS_approx_rat`: `(6 / 7 : ℚ) * (opt2ECS G : ℚ) ≤ ((approx2ECS G).card : ℚ)`.
-/

namespace TwoECS

section Algorithm

open Classical

/-- Odd-cycle length cutoff: forbid odd cycles of length `≤ 2 * L_param - 1 = 69`.
Every remaining odd cycle has length `≥ 2 * L_param + 1 = 71`. -/
def L_param : ℕ := 35

/-- Swap size bound as a function of `L`: `3 * 9 ^ (350 * 5 ^ (2 * (L + 2)))`. -/
def K_of (L : ℕ) : ℕ := 3 * 9 ^ (350 * 5 ^ (2 * (L + 2)))

/-- Local search swap size bound `K_star = K_of 35 = 3 * 9 ^ (350 * 5 ^ 74)`. -/
def K_star : ℕ := K_of L_param

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Phase 1: Bounded-size local search over `C`-free 2-matchings.
Starting from `M`, repeatedly applies any improving swap `F ⊆ G.edgeFinset` of size `≤ K`
that yields a `C`-free 2-matching with strictly more edges, until no such swap exists. -/
noncomputable def localSearch (L K : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) : Finset (Sym2 V) :=
  if h : ∃ F : Finset (Sym2 V),
      F ⊆ G.edgeFinset ∧ F.card ≤ K ∧ IsCFreeTwoMatching L G (symmDiff M F) ∧ M.card < (symmDiff M F).card then
    localSearch L K G (symmDiff M h.choose)
  else
    M
termination_by G.edgeFinset.card - M.card
decreasing_by
  have hsub : symmDiff M h.choose ⊆ G.edgeFinset := h.choose_spec.2.2.1.1.1
  have hle : (symmDiff M h.choose).card ≤ G.edgeFinset.card := Finset.card_le_card hsub
  have hlt : M.card < (symmDiff M h.choose).card := h.choose_spec.2.2.2
  omega

lemma localSearch_spec (L K : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (hM : IsCFreeTwoMatching L G M) :
    IsCFreeTwoMatching L G (localSearch L K G M) ∧
    ¬ HasImprovingSwapOfSize L G (localSearch L K G M) K := by
  induction hrem : G.edgeFinset.card - M.card using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    unfold localSearch
    split_ifs with h
    · have hCF' : IsCFreeTwoMatching L G (symmDiff M h.choose) := h.choose_spec.2.2.1
      have hle : (symmDiff M h.choose).card ≤ G.edgeFinset.card := Finset.card_le_card hCF'.1.1
      have hlt : M.card < (symmDiff M h.choose).card := h.choose_spec.2.2.2
      have hdrop : G.edgeFinset.card - (symmDiff M h.choose).card < n := by omega
      exact ih _ hdrop (symmDiff M h.choose) hCF' rfl
    · exact ⟨hM, h⟩

/-- The polynomial-time `≥ 6/7`-approximation algorithm for Maximum 2-Edge-Colorable Subgraph:
1. Run `localSearch L_param K_star G ∅` to obtain a locally optimal `C`-free 2-matching `M₀`.
2. Run `breakOddCycles M₀` to delete one edge from each remaining odd cycle (each of length `≥ 71`). -/
noncomputable def approx2ECS (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Sym2 V) :=
  breakOddCycles (localSearch L_param K_star G ∅)

/-- `approx2ECS G` always returns a valid 2-edge-colorable subgraph of `G`. -/
theorem approx2ECS_isTwoECS (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTwoECS G (approx2ECS G) := by
  have hM₀ := (localSearch_spec L_param K_star G ∅ (isCFreeTwoMatching_empty L_param G)).1
  exact breakOddCycles_isTwoECS hM₀.1

/-- Helper parameterized by `L` so the kernel keeps `K_of L` symbolic. -/
private lemma approx2ECS_approx_tight_aux (L : ℕ) (hL : L = 35) (G : SimpleGraph V) [DecidableRel G.Adj] :
    2443 * opt2ECS G ≤ 2840 * (breakOddCycles (localSearch L (K_of L) G ∅)).card := by
  obtain ⟨O, hO_ecs, hO_card⟩ := exists_opt2ECS G
  let M₀ := localSearch L (K_of L) G ∅
  have hspec := localSearch_spec L (K_of L) G ∅ (isCFreeTwoMatching_empty L G)
  have hM₀_CF : IsCFreeTwoMatching L G M₀ := hspec.1
  have hM₀_loc : ¬ HasImprovingSwapOfSize L G M₀ (3 * 9 ^ (350 * 5 ^ (2 * (L + 2)))) := hspec.2
  have hphase1 : 349 * O.card ≤ 400 * M₀.card :=
    local_opt_bound (by omega : 4 ≤ L) hM₀_CF hO_ecs hM₀_loc
  have hphase2 : 2 * L * M₀.card ≤ (2 * L + 1) * (breakOddCycles M₀).card :=
    breakOddCycles_card_bound hM₀_CF
  rw [hL] at hphase2
  change 2443 * opt2ECS G ≤ 2840 * (breakOddCycles M₀).card
  rw [← hO_card]
  omega

/-- Stronger exact approximation ratio: `2840 * |approx2ECS G| ≥ 2443 * OPT(G)` (`≈ 0.8602 > 6/7`). -/
theorem approx2ECS_approx_tight (G : SimpleGraph V) [DecidableRel G.Adj] :
    2443 * opt2ECS G ≤ 2840 * (approx2ECS G).card :=
  approx2ECS_approx_tight_aux L_param rfl G

/-- **Main Approximation Theorem (Natural Numbers)**:
`7 * |approx2ECS G| ≥ 6 * OPT(G)`. -/
theorem approx2ECS_approx_nat (G : SimpleGraph V) [DecidableRel G.Adj] :
    6 * opt2ECS G ≤ 7 * (approx2ECS G).card := by
  have h := approx2ECS_approx_tight G
  omega

/-- **Main Approximation Theorem (Rational Numbers)**:
`|approx2ECS G| ≥ (6 / 7) * OPT(G)`. -/
theorem approx2ECS_approx_rat (G : SimpleGraph V) [DecidableRel G.Adj] :
    (6 / 7 : ℚ) * (opt2ECS G : ℚ) ≤ ((approx2ECS G).card : ℚ) := by
  have hnat : 6 * opt2ECS G ≤ 7 * (approx2ECS G).card := approx2ECS_approx_nat G
  have hq : (6 : ℚ) * (opt2ECS G : ℚ) ≤ (7 : ℚ) * ((approx2ECS G).card : ℚ) := by
    exact_mod_cast hnat
  linarith

end Algorithm

end TwoECS
