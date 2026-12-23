import TwoECS.Simulation

set_option linter.unusedSectionVars false

/-!
# Universal PTAS-Style Approximation Algorithm up to `9/10` for 2-ECS

For every integer `L ≥ 1` (and hence every rational `ε > 0`), this file defines a
polynomial-time approximation algorithm for Maximum 2-Edge-Colorable Subgraph (2-ECS)
achieving ratio `≥ 9/10 - 1/L` (respectively `≥ 9/10 - ε`):

1. `K_param L = 3 * 9 ^ (2 * L * 5 ^ (2 * (L + 3)))`: the constant local-search swap
   size bound for odd-cycle cutoff / precision parameter `L` (symbolic in `L`).
2. `localSearch`: Phase 1 bounded-size local search over `C`-free 2-matchings.
3. `approx2ECS L G`: Phase 1 (`localSearch L (K_param L) G ∅`) followed by Phase 2
   (`breakOddCycles`).
4. `approx2ECS_eps ε G := approx2ECS ε.den G`: instantiation for any rational `ε > 0`.
5. Main theorems:
   - `approx2ECS_isTwoECS`: `approx2ECS L G` is always a valid 2-ECS.
   - `approx2ECS_approx_nat`: `9 * L * opt2ECS G ≤ 10 * L * (approx2ECS L G).card + 10 * opt2ECS G`.
   - `approx2ECS_approx_rat`: `((9 / 10 : ℚ) - 1 / (L : ℚ)) * (opt2ECS G : ℚ) ≤ ((approx2ECS L G).card : ℚ)`.
   - `approx2ECS_ptas_to_9_10`: for all `ε : ℚ`, `0 < ε → ((9 / 10 : ℚ) - ε) * (opt2ECS G : ℚ) ≤ ((approx2ECS_eps ε G).card : ℚ)`.
   - Concrete corollaries `approx2ECS_8_9` (`L = 90`) and `approx2ECS_89_100` (`L = 100`).
-/

namespace TwoECS

section Algorithm

open Classical

/-- Local-search swap size bound as a function of the odd-cycle cutoff / precision parameter `L ≥ 1`:
`K_param L = 3 * 9 ^ (2 * L * 5 ^ (2 * (L + 3)))`. -/
def K_param (L : ℕ) : ℕ := 3 * 9 ^ (2 * L * 5 ^ (2 * (L + 3)))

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

/-- The polynomial-time `(9/10 - 1/L)`-approximation algorithm for Maximum 2-Edge-Colorable Subgraph:
1. Run `localSearch L (K_param L) G ∅` to obtain a locally optimal `C`-free 2-matching `M₀`
   forbidding odd cycles of length `≤ 2 * L - 1`.
2. Run `breakOddCycles M₀` to delete one edge from each remaining odd cycle (each of length `≥ 2 * L + 1`). -/
noncomputable def approx2ECS (L : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Sym2 V) :=
  breakOddCycles (localSearch L (K_param L) G ∅)

/-- Rational-parameterized entry point: for any `ε : ℚ` with `0 < ε`, achieves ratio `≥ 9/10 - ε`
by setting `L = ε.den`. -/
noncomputable def approx2ECS_eps (ε : ℚ) (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Sym2 V) :=
  approx2ECS ε.den G

/-- `approx2ECS L G` always returns a valid 2-edge-colorable subgraph of `G`. -/
theorem approx2ECS_isTwoECS (L : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTwoECS G (approx2ECS L G) := by
  have hM₀ := (localSearch_spec L (K_param L) G ∅ (isCFreeTwoMatching_empty L G)).1
  exact breakOddCycles_isTwoECS hM₀.1

/-- `approx2ECS_eps ε G` always returns a valid 2-edge-colorable subgraph of `G`. -/
theorem approx2ECS_eps_isTwoECS (ε : ℚ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTwoECS G (approx2ECS_eps ε G) :=
  approx2ECS_isTwoECS ε.den G

/-- **Main Approximation Theorem (Natural Numbers, Universal in `L ≥ 1`)**:
`9 * L * OPT(G) ≤ 10 * L * |approx2ECS L G| + 10 * OPT(G)`. -/
theorem approx2ECS_approx_nat {L : ℕ} (hL : 1 ≤ L) (G : SimpleGraph V) [DecidableRel G.Adj] :
    9 * L * opt2ECS G ≤ 10 * L * (approx2ECS L G).card + 10 * opt2ECS G := by
  obtain ⟨O, hO_ecs, hO_card⟩ := exists_opt2ECS G
  let M₀ := localSearch L (K_param L) G ∅
  let H := breakOddCycles M₀
  have hspec := localSearch_spec L (K_param L) G ∅ (isCFreeTwoMatching_empty L G)
  have hM₀_CF : IsCFreeTwoMatching L G M₀ := hspec.1
  have hM₀_loc : ¬ HasImprovingSwapOfSize L G M₀ (3 * 9 ^ (2 * L * 5 ^ (2 * (L + 3)))) := hspec.2
  have hphase1 : 9 * L * O.card ≤ 10 * L * M₀.card + 5 * O.card :=
    local_opt_bound hL hL hM₀_CF hO_ecs hM₀_loc
  have hphase2 : 2 * L * M₀.card ≤ (2 * L + 1) * H.card :=
    breakOddCycles_card_bound hM₀_CF
  -- Combine Phase 1 and Phase 2:
  -- `(2 * L + 1) * (9 * L * O) ≤ (2 * L + 1) * (10 * L * H + 10 * O)`
  have hmul1 : 2 * L * (9 * L * O.card) ≤ 2 * L * (10 * L * M₀.card + 5 * O.card) :=
    Nat.mul_le_mul_left (2 * L) hphase1
  have hmul2 : 10 * L * (2 * L * M₀.card) ≤ 10 * L * ((2 * L + 1) * H.card) :=
    Nat.mul_le_mul_left (10 * L) hphase2
  have hcomb : (2 * L + 1) * (9 * L * O.card) ≤
      (2 * L + 1) * (10 * L * H.card + 10 * O.card) := by
    have h1 : 2 * L * (10 * L * M₀.card + 5 * O.card) =
        10 * L * (2 * L * M₀.card) + 10 * L * O.card := by
      rw [mul_add]
      congr 1
      · exact Nat.mul_left_comm (2 * L) (10 * L) M₀.card
      · rw [← Nat.mul_assoc, Nat.mul_assoc 2 L 5, Nat.mul_comm L 5, ← Nat.mul_assoc]
    have h2 : 10 * L * ((2 * L + 1) * H.card) = (2 * L + 1) * (10 * L * H.card) :=
      Nat.mul_left_comm (10 * L) (2 * L + 1) H.card
    have h3 : (2 * L + 1) * (9 * L * O.card) = 2 * L * (9 * L * O.card) + 9 * L * O.card := by
      rw [add_mul, one_mul]
    have h4 : (2 * L + 1) * (10 * L * H.card + 10 * O.card) =
        (2 * L + 1) * (10 * L * H.card) + (2 * L + 1) * (10 * O.card) := by
      rw [mul_add]
    have h5 : 19 * L * O.card ≤ (2 * L + 1) * (10 * O.card) := by
      have : 19 * L ≤ (2 * L + 1) * 10 := by omega
      calc 19 * L * O.card ≤ ((2 * L + 1) * 10) * O.card := Nat.mul_le_mul_right O.card this
        _ = (2 * L + 1) * (10 * O.card) := Nat.mul_assoc _ _ _
    have h6 : 10 * L * O.card + 9 * L * O.card = 19 * L * O.card := by
      rw [← add_mul, ← add_mul]
    omega
  have hfinal : 9 * L * O.card ≤ 10 * L * H.card + 10 * O.card :=
    Nat.le_of_mul_le_mul_left hcomb (by omega : 0 < 2 * L + 1)
  change 9 * L * opt2ECS G ≤ 10 * L * H.card + 10 * opt2ECS G
  rwa [← hO_card]

/-- **Main Approximation Theorem (Rational Numbers, Universal in `L ≥ 1`)**:
`|approx2ECS L G| ≥ (9/10 - 1/L) * OPT(G)`. -/
theorem approx2ECS_approx_rat {L : ℕ} (hL : 1 ≤ L) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((9 / 10 : ℚ) - 1 / (L : ℚ)) * (opt2ECS G : ℚ) ≤ ((approx2ECS L G).card : ℚ) := by
  have hnat := approx2ECS_approx_nat hL G
  have hq : (9 : ℚ) * (L : ℚ) * (opt2ECS G : ℚ) ≤
      (10 : ℚ) * (L : ℚ) * ((approx2ECS L G).card : ℚ) + (10 : ℚ) * (opt2ECS G : ℚ) := by
    exact_mod_cast hnat
  have hL_pos : (0 : ℚ) < (L : ℚ) := Nat.cast_pos.mpr (by omega)
  have hL_ne : (L : ℚ) ≠ 0 := ne_of_gt hL_pos
  have h10L_pos : (0 : ℚ) < 10 * (L : ℚ) := by linarith
  have hcoeff : (10 * (L : ℚ)) * ((9 / 10 : ℚ) - 1 / (L : ℚ)) = 9 * (L : ℚ) - 10 := by
    rw [mul_sub, mul_assoc (10 : ℚ) (L : ℚ) (1 / (L : ℚ)), mul_one_div_cancel hL_ne, mul_one]
    linarith
  have hscaled : (10 * (L : ℚ)) * (((9 / 10 : ℚ) - 1 / (L : ℚ)) * (opt2ECS G : ℚ)) ≤
      (10 * (L : ℚ)) * ((approx2ECS L G).card : ℚ) := by
    rw [← mul_assoc, hcoeff, sub_mul]
    linarith
  exact le_of_mul_le_mul_left hscaled h10L_pos

/-- **Universal PTAS-Style Bound up to `9/10`**:
For EVERY rational `ε > 0`, `approx2ECS_eps ε G` is a polynomial-time 2-ECS approximation
achieving `|H| ≥ (9/10 - ε) * OPT(G)`. -/
theorem approx2ECS_ptas_to_9_10 {ε : ℚ} (hε : 0 < ε) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((9 / 10 : ℚ) - ε) * (opt2ECS G : ℚ) ≤ ((approx2ECS_eps ε G).card : ℚ) := by
  have hden_ge1 : 1 ≤ ε.den := ε.den_pos
  have hrat := approx2ECS_approx_rat hden_ge1 G
  have hnum_pos : (0 : ℤ) < ε.num := Rat.num_pos.mpr hε
  have hnum_ge1 : (1 : ℚ) ≤ (ε.num : ℚ) := by
    exact_mod_cast (by omega : (1 : ℤ) ≤ ε.num)
  have hden_qpos : (0 : ℚ) < (ε.den : ℚ) := Nat.cast_pos.mpr ε.den_pos
  have h1_le_eps : 1 / (ε.den : ℚ) ≤ ε :=
    calc 1 / (ε.den : ℚ) ≤ (ε.num : ℚ) / (ε.den : ℚ) :=
          div_le_div_of_nonneg_right hnum_ge1 (le_of_lt hden_qpos)
      _ = ε := Rat.num_div_den ε
  have hopt_nn : (0 : ℚ) ≤ (opt2ECS G : ℚ) := Nat.cast_nonneg _
  have hstep : ((9 / 10 : ℚ) - ε) * (opt2ECS G : ℚ) ≤
      ((9 / 10 : ℚ) - 1 / (ε.den : ℚ)) * (opt2ECS G : ℚ) :=
    mul_le_mul_of_nonneg_right (by linarith) hopt_nn
  exact hstep.trans hrat

/-- Concrete corollary (`L = 90`): `|approx2ECS 90 G| ≥ (8/9) * OPT(G)`. -/
theorem approx2ECS_8_9 (G : SimpleGraph V) [DecidableRel G.Adj] :
    8 * opt2ECS G ≤ 9 * (approx2ECS 90 G).card := by
  have h := approx2ECS_approx_nat (L := 90) (by omega) G
  omega

/-- Concrete corollary (`L = 100`): `|approx2ECS 100 G| ≥ (89/100) * OPT(G)`. -/
theorem approx2ECS_89_100 (G : SimpleGraph V) [DecidableRel G.Adj] :
    89 * opt2ECS G ≤ 100 * (approx2ECS 100 G).card := by
  have h := approx2ECS_approx_nat (L := 100) (by omega) G
  omega

end Algorithm

end TwoECS
