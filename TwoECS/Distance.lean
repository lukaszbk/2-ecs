import TwoECS.Basic

set_option linter.unusedSectionVars false

/-!
# Graph Distance Balls, Volume Bounds, Separated Sets, and Short-Cycle Locality

This file defines inductive radius-`r` balls `ball H u r` in a finite edge set `H`,
proves volume bounds `|ball H u r| ≤ 5 ^ r` for graphs of max degree `≤ 4`,
constructs maximal separated subsets, and proves the key short-cycle locality lemmas
used by both `simultaneous_exchange` and `backward_step`.
-/

namespace TwoECS

section Distance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed ball of radius `r` around `u` in the graph `(V, H)`. -/
def ball (H : Finset (Sym2 V)) (u : V) : ℕ → Finset V
  | 0 => {u}
  | r + 1 => ball H u r ∪ (ball H u r).biUnion (fun w => neighbors H w)

@[simp]
lemma ball_zero (H : Finset (Sym2 V)) (u : V) : ball H u 0 = {u} := rfl

lemma mem_ball_self (H : Finset (Sym2 V)) (u : V) (r : ℕ) : u ∈ ball H u r := by
  induction r with
  | zero => simp [ball]
  | succ r ih => exact Finset.mem_union_left _ ih

lemma ball_subset_succ (H : Finset (Sym2 V)) (u : V) (r : ℕ) :
    ball H u r ⊆ ball H u (r + 1) :=
  Finset.subset_union_left

lemma ball_mono (H : Finset (Sym2 V)) (u : V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    ball H u r₁ ⊆ ball H u r₂ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (ball_subset_succ H u _)

lemma mem_ball_succ_of_adj {H : Finset (Sym2 V)} (hH : NoDiag H) {u w x : V} {r : ℕ}
    (hw : w ∈ ball H u r) (hadj : s(w, x) ∈ H) : x ∈ ball H u (r + 1) := by
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨w, hw, (mem_neighbors_iff hH).mpr hadj⟩

lemma ball_ball_subset (H : Finset (Sym2 V)) {u v : V} {r₁ r₂ : ℕ}
    (hv : v ∈ ball H u r₁) : ball H v r₂ ⊆ ball H u (r₁ + r₂) := by
  induction r₂ with
  | zero =>
    intro x hx
    simp only [ball_zero, Finset.mem_singleton] at hx
    subst hx
    simpa using hv
  | succ r₂ ih =>
    intro x hx
    simp only [ball, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hx | ⟨w, hw, hwx⟩
    · exact ball_subset_succ H u (r₁ + r₂) (ih hx)
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨w, ih hw, hwx⟩

/-- Characterization of `ball H u r` via walks of length `≤ r` in `toSimpleGraph H`. -/
lemma mem_ball_iff_exists_walk {H : Finset (Sym2 V)} (hH : NoDiag H) {u v : V} {r : ℕ} :
    v ∈ ball H u r ↔ ∃ p : (toSimpleGraph H).Walk u v, p.length ≤ r := by
  constructor
  · intro hv
    induction r generalizing v with
    | zero =>
      simp only [ball_zero, Finset.mem_singleton] at hv
      subst hv
      exact ⟨SimpleGraph.Walk.nil, le_refl 0⟩
    | succ r ih =>
      simp only [ball, Finset.mem_union, Finset.mem_biUnion] at hv
      rcases hv with hv | ⟨w, hw, hwx⟩
      · obtain ⟨p, hp⟩ := ih hv
        exact ⟨p, Nat.le_succ_of_le hp⟩
      · obtain ⟨p, hp⟩ := ih hw
        have hadj : (toSimpleGraph H).Adj w v :=
          (toSimpleGraph_adj_iff hH).mpr ((mem_neighbors_iff hH).mp hwx)
        exact ⟨p.concat hadj, by rw [SimpleGraph.Walk.length_concat]; omega⟩
  · rintro ⟨p, hp⟩
    have hmem : ∀ {a b : V} (q : (toSimpleGraph H).Walk a b), b ∈ ball H a q.length := by
      intro a b q
      induction q with
      | nil => exact mem_ball_self H _ 0
      | cons hadj q' ih =>
        rename_i x y z
        have hb : y ∈ ball H x 1 :=
          mem_ball_succ_of_adj hH (mem_ball_self H x 0) ((toSimpleGraph_adj_iff hH).mp hadj)
        have hsub : ball H y q'.length ⊆ ball H x (1 + q'.length) := ball_ball_subset H hb
        have hlen : (SimpleGraph.Walk.cons hadj q').length = 1 + q'.length := by
          simp [Nat.add_comm]
        rw [hlen]
        exact hsub ih
    exact ball_mono H u hp (hmem p)

lemma mem_ball_comm {H : Finset (Sym2 V)} (hH : NoDiag H) {u v : V} {r : ℕ} :
    v ∈ ball H u r ↔ u ∈ ball H v r := by
  rw [mem_ball_iff_exists_walk hH, mem_ball_iff_exists_walk hH]
  exact ⟨fun ⟨p, hp⟩ => ⟨p.reverse, by simpa using hp⟩,
         fun ⟨p, hp⟩ => ⟨p.reverse, by simpa using hp⟩⟩

/-- Volume bound: in a graph of maximum degree `≤ 4`, `|ball H u r| ≤ 5 ^ r`. -/
theorem card_ball_le {H : Finset (Sym2 V)} (hH : NoDiag H) (hdeg : ∀ v, deg H v ≤ 4)
    (u : V) (r : ℕ) : (ball H u r).card ≤ 5 ^ r := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    have h1 : (ball H u (r + 1)).card ≤
        (ball H u r).card + ((ball H u r).biUnion (fun w => neighbors H w)).card :=
      Finset.card_union_le _ _
    have h2 : ((ball H u r).biUnion (fun w => neighbors H w)).card ≤
        ∑ w ∈ ball H u r, (neighbors H w).card :=
      Finset.card_biUnion_le
    have h3 : ∑ w ∈ ball H u r, (neighbors H w).card ≤ ∑ _w ∈ ball H u r, (4 : ℕ) := by
      apply Finset.sum_le_sum
      intro w _
      rw [← deg_eq_card_neighbors hH]
      exact hdeg w
    rw [Finset.sum_const, smul_eq_mul] at h3
    calc (ball H u (r + 1)).card
        ≤ (ball H u r).card + (ball H u r).card * 4 := by omega
      _ = 5 * (ball H u r).card := by omega
      _ ≤ 5 * 5 ^ r := Nat.mul_le_mul_left 5 ih
      _ = 5 ^ (r + 1) := by rw [pow_succ']

/-- If `u₂ ∉ ball H u₁ (r₁ + r₂)`, then `ball H u₁ r₁` and `ball H u₂ r₂` are disjoint. -/
lemma disjoint_balls_of_not_mem {H : Finset (Sym2 V)} (hH : NoDiag H)
    {u₁ u₂ : V} {r₁ r₂ : ℕ} (hsep : u₂ ∉ ball H u₁ (r₁ + r₂)) :
    Disjoint (ball H u₁ r₁) (ball H u₂ r₂) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have hu2_w : u₂ ∈ ball H w r₂ := (mem_ball_comm hH).mp hw2
  exact hsep (ball_ball_subset H hw1 hu2_w)

/-- Any vertex set `S` contains a pairwise `r`-separated subset `U ⊆ S` with
`S.card ≤ U.card * 5 ^ r` (in a graph of max degree `≤ 4`). -/
theorem exists_maximal_separated {H : Finset (Sym2 V)} (hH : NoDiag H) (hdeg : ∀ v, deg H v ≤ 4)
    (S : Finset V) (r : ℕ) :
    ∃ U ⊆ S,
      (∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → u₂ ∉ ball H u₁ r) ∧
      S.card ≤ U.card * 5 ^ r := by
  -- Find a maximal separated subset `U ⊆ S` by induction on `S.card - U.card`.
  let IsSep (U : Finset V) : Prop :=
    U ⊆ S ∧ ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → u₂ ∉ ball H u₁ r
  have hex_max : ∃ U, IsSep U ∧ ∀ v ∈ S, ∃ u ∈ U, v ∈ ball H u r := by
    have hstep : ∀ k (U : Finset V), IsSep U → S.card - U.card ≤ k →
        ∃ Umax, IsSep Umax ∧ ∀ v ∈ S, ∃ u ∈ Umax, v ∈ ball H u r := by
      intro k
      induction k with
      | zero =>
        intro U hU hk
        have hcard_eq : U.card = S.card := by
          have := Finset.card_le_card hU.1; omega
        have hUS : U = S := Finset.eq_of_subset_of_card_le hU.1 (le_of_eq hcard_eq.symm)
        refine ⟨U, hU, fun v hv => ⟨v, hUS ▸ hv, mem_ball_self H v r⟩⟩
      | succ k ih =>
        intro U hU hk
        by_cases hcov : ∀ v ∈ S, ∃ u ∈ U, v ∈ ball H u r
        · exact ⟨U, hU, hcov⟩
        · push Not at hcov
          obtain ⟨v, hvS, hvnot⟩ := hcov
          have hv_notU : v ∉ U := fun hvU => hvnot v hvU (mem_ball_self H v r)
          have hU' : IsSep (insert v U) := by
            refine ⟨Finset.insert_subset hvS hU.1, fun u₁ hu₁ u₂ hu₂ hne => ?_⟩
            rw [Finset.mem_insert] at hu₁ hu₂
            rcases hu₁ with rfl | hu₁ <;> rcases hu₂ with rfl | hu₂
            · exact False.elim (hne rfl)
            · intro hmem; exact hvnot u₂ hu₂ ((mem_ball_comm hH).mp hmem)
            · exact hvnot u₁ hu₁
            · exact hU.2 u₁ hu₁ u₂ hu₂ hne
          have hcard' : (insert v U).card = U.card + 1 := Finset.card_insert_of_notMem hv_notU
          exact ih (insert v U) hU' (by omega)
    exact hstep S.card ∅ ⟨Finset.empty_subset S, fun _ h => by simp at h⟩ (Nat.sub_le _ _)
  obtain ⟨U, ⟨hUS, hsep⟩, hcov⟩ := hex_max
  refine ⟨U, hUS, hsep, ?_⟩
  have hsub : S ⊆ U.biUnion (fun u => ball H u r) := by
    intro v hv
    obtain ⟨u, huU, hvu⟩ := hcov v hv
    exact Finset.mem_biUnion.mpr ⟨u, huU, hvu⟩
  calc S.card
      ≤ (U.biUnion (fun u => ball H u r)).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ U, (ball H u r).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ U, 5 ^ r := Finset.sum_le_sum (fun u _ => card_ball_le hH hdeg u r)
    _ = U.card * 5 ^ r := by rw [Finset.sum_const, smul_eq_mul]

/-! ### Short-Cycle Locality Lemmas -/

/-- Helper: if `M'` agrees with `M ⊆ H` on all edges incident to `ball H u (L + 3)`,
then for any walk `p` in `M'` starting at `v₀ ∈ ball H u 4`, every vertex `p.getVert i`
with `i ≤ L - 1` lies in `ball H u (4 + i)` (hence in `ball H u (L + 3)`). -/
lemma walk_getVert_in_ball_of_local_agree {H M M' : Finset (Sym2 V)}
    (hH : NoDiag H) (hM' : NoDiag M') (hMH : M ⊆ H) {L : ℕ} (hL : 1 ≤ L)
    {u v₀ v₁ : V} (hv₀ : v₀ ∈ ball H u 4)
    (hagree : ∀ e, (∃ w ∈ ball H u (L + 3), w ∈ e) → (e ∈ M' ↔ e ∈ M))
    (p : (toSimpleGraph M').Walk v₀ v₁) :
    ∀ i, i ≤ p.length → i ≤ L - 1 → p.getVert i ∈ ball H u (4 + i) := by
  intro i
  induction i with
  | zero =>
    intro _ _
    simpa [SimpleGraph.Walk.getVert_zero] using hv₀
  | succ i ih =>
    intro hi_len hi_L
    have hw : p.getVert i ∈ ball H u (4 + i) := ih (by omega) (by omega)
    have hw_big : p.getVert i ∈ ball H u (L + 3) := ball_mono H u (by omega) hw
    have hadjM' : s(p.getVert i, p.getVert (i + 1)) ∈ M' :=
      (toSimpleGraph_adj_iff hM').mp (SimpleGraph.Walk.adj_getVert_succ p (by omega))
    have hadjM : s(p.getVert i, p.getVert (i + 1)) ∈ M :=
      (hagree _ ⟨p.getVert i, hw_big, Sym2.mem_mk_left _ _⟩).mp hadjM'
    have hnext := mem_ball_succ_of_adj hH hw (hMH hadjM)
    have heq : 4 + i + 1 = 4 + (i + 1) := by omega
    rwa [heq] at hnext

lemma walk_edges_getElem {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (i : ℕ)
    (hi : i < p.length) :
    p.edges[i]'(by rw [SimpleGraph.Walk.length_edges]; exact hi) = s(p.getVert i, p.getVert (i + 1)) := by
  induction p generalizing i with
  | nil => simp at hi
  | cons hadj p' ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [SimpleGraph.Walk.edges_cons, List.getElem_cons_succ,
        SimpleGraph.Walk.getVert_cons_succ]
      exact ih j (by simpa using hi)

/-- **Key Short-Cycle Locality Lemma**:
If `M ⊆ H`, `M'` agrees with `M` on all edges incident to `ball H u (L + 3)`,
and `p` is a closed walk in `M'` of length `≤ 2 * L - 1` starting at `v₀ ∈ ball H u 4`,
then EVERY edge of `p` belongs to `M`! -/
theorem cycle_edges_in_M_of_local_agree {H M M' : Finset (Sym2 V)}
    (hH : NoDiag H) (hM' : NoDiag M') (hMH : M ⊆ H) {L : ℕ} (hL : 1 ≤ L)
    {u v₀ : V} (hv₀ : v₀ ∈ ball H u 4)
    (hagree : ∀ e, (∃ w ∈ ball H u (L + 3), w ∈ e) → (e ∈ M' ↔ e ∈ M))
    (p : (toSimpleGraph M').Walk v₀ v₀) (hlen : p.length ≤ 2 * L - 1) :
    ∀ e ∈ p.edges, e ∈ M := by
  intro e he
  have hlen_e : p.edges.length = p.length := SimpleGraph.Walk.length_edges p
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hi' : i < p.length := by omega
  rw [walk_edges_getElem p i hi']
  have hadjM' : s(p.getVert i, p.getVert (i + 1)) ∈ M' :=
    (toSimpleGraph_adj_iff hM').mp (SimpleGraph.Walk.adj_getVert_succ p hi')
  by_cases hiL : i ≤ L - 1
  · have hw := walk_getVert_in_ball_of_local_agree hH hM' hMH hL hv₀ hagree p i (by omega) hiL
    have hw_big : p.getVert i ∈ ball H u (L + 3) := ball_mono H u (by omega) hw
    exact (hagree _ ⟨p.getVert i, hw_big, Sym2.mem_mk_left _ _⟩).mp hadjM'
  · let j := p.length - (i + 1)
    have hj_len : j ≤ p.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; omega
    have hj_L : j ≤ L - 1 := by omega
    have hw := walk_getVert_in_ball_of_local_agree hH hM' hMH hL hv₀ hagree p.reverse j hj_len hj_L
    have hrev : p.reverse.getVert j = p.getVert (i + 1) := by
      have h1 := SimpleGraph.Walk.getVert_reverse p j
      rw [h1]; congr 1; omega
    rw [hrev] at hw
    have hw_big : p.getVert (i + 1) ∈ ball H u (L + 3) := ball_mono H u (by omega) hw
    exact (hagree _ ⟨p.getVert (i + 1), hw_big, Sym2.mem_mk_right _ _⟩).mp hadjM'

/-- Corollary: if `M' ⊆ H` and `p` is a closed walk in `M'` of length `≤ 2 * L - 1`
starting at `v₀ ∈ ball H u 4`, then every vertex of `p.support` lies in `ball H u (L + 3)`. -/
theorem cycle_vertices_in_ball {H M' : Finset (Sym2 V)}
    (hH : NoDiag H) (hM'H : M' ⊆ H) {L : ℕ} (hL : 1 ≤ L)
    {u v₀ : V} (hv₀ : v₀ ∈ ball H u 4)
    (p : (toSimpleGraph M').Walk v₀ v₀) (hlen : p.length ≤ 2 * L - 1) :
    ∀ x ∈ p.support, x ∈ ball H u (L + 3) := by
  have hM' : NoDiag M' := noDiag_subset hM'H hH
  have hagree : ∀ e, (∃ w ∈ ball H u (L + 3), w ∈ e) → (e ∈ M' ↔ e ∈ M') := fun _ _ => Iff.rfl
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i ≤ p.length := by
    have := SimpleGraph.Walk.length_support p; omega
  rw [← SimpleGraph.Walk.getVert_eq_support_getElem p hi']
  by_cases hiL : i ≤ L - 1
  · exact ball_mono H u (by omega)
      (walk_getVert_in_ball_of_local_agree hH hM' hM'H hL hv₀ hagree p i hi' hiL)
  · let j := p.length - i
    have hj_len : j ≤ p.reverse.length := by rw [SimpleGraph.Walk.length_reverse]; omega
    have hj_L : j ≤ L - 1 := by omega
    have hw := walk_getVert_in_ball_of_local_agree hH hM' hM'H hL hv₀ hagree p.reverse j hj_len hj_L
    have hrev : p.reverse.getVert j = p.getVert i := by
      have h1 := SimpleGraph.Walk.getVert_reverse p j
      rw [h1]; congr 1; omega
    rw [hrev] at hw
    exact ball_mono H u (by omega) hw

end Distance

end TwoECS
