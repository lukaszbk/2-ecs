import TwoECS.Basic

set_option linter.unusedSectionVars false

/-!
# Connected Components of 2-Matchings, 2-ECS Equivalence, and Phase 2 (`breakOddCycles`)

This file proves:
1. Every connected component of a 2-matching is either a simple path (`IsPathList`) or
   a simple cycle (`IsCycleList`).
2. Paths contain no cycles; every cycle in a cycle component has length equal to the
   component's length.
3. `isTwoECS_iff_union_two_disjoint_matchings`: a subgraph is a 2-ECS if and only if
   it is the union of two edge-disjoint matchings.
4. Phase 2 (`breakOddCycles`): breaking all odd cycles in a `C`-free 2-matching produces
   a 2-ECS `H ⊆ M` with `(2 * L + 1) * H.card ≥ (2 * L) * M.card`.
-/

namespace TwoECS

section Components

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A list `L` of distinct vertices forming a maximal path component of `M`. -/
structure IsPathList (M : Finset (Sym2 V)) (L : List V) : Prop where
  ne_nil : L ≠ []
  nodup : L.Nodup
  adj : ∀ i (hi : i + 1 < L.length), s(L[i], L[i + 1]) ∈ M
  deg_first : L.length = 1 ∧ deg M (L[0]'(List.length_pos_of_ne_nil ne_nil)) = 0 ∨
              2 ≤ L.length ∧ deg M (L[0]'(List.length_pos_of_ne_nil ne_nil)) = 1
  deg_last : L.length = 1 ∧ deg M (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil ne_nil) Nat.zero_lt_one)) = 0 ∨
             2 ≤ L.length ∧ deg M (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil ne_nil) Nat.zero_lt_one)) = 1

/-- A list `L` of `≥ 3` distinct vertices forming a cycle component of `M`. -/
structure IsCycleList (M : Finset (Sym2 V)) (L : List V) : Prop where
  len_ge : 3 ≤ L.length
  nodup : L.Nodup
  adj : ∀ i (hi : i < L.length),
    s(L[i], L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈ M

/-- Edges of `M` having at least one endpoint in vertex set `S`. -/
def compEdges (M : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) :=
  M.filter (fun e => ∃ v ∈ S, v ∈ e)

/-! ### Helper lemmas on `List` and degrees in a 2-matching -/

lemma deg_ge_two_of_two_neighbors {M : Finset (Sym2 V)} (hM : NoDiag M) {v a b : V}
    (ha : s(v, a) ∈ M) (hb : s(v, b) ∈ M) (hab : a ≠ b) : 2 ≤ deg M v := by
  rw [deg_eq_card_neighbors hM]
  have hsub : ({a, b} : Finset V) ⊆ neighbors M v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_neighbors_iff hM).mpr ha
    · exact (mem_neighbors_iff hM).mpr hb
  calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
    _ ≤ (neighbors M v).card := Finset.card_le_card hsub

lemma neighbors_eq_pair_of_deg_le_two {M : Finset (Sym2 V)} (hM : NoDiag M)
    (hdeg : deg M v ≤ 2) {a b : V}
    (ha : s(v, a) ∈ M) (hb : s(v, b) ∈ M) (hab : a ≠ b) :
    neighbors M v = {a, b} := by
  have hsub : ({a, b} : Finset V) ⊆ neighbors M v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_neighbors_iff hM).mpr ha
    · exact (mem_neighbors_iff hM).mpr hb
  have hcard : (neighbors M v).card ≤ ({a, b} : Finset V).card := by
    rw [← deg_eq_card_neighbors hM, Finset.card_pair hab]
    exact hdeg
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

lemma neighbors_eq_singleton_of_deg_eq_one {M : Finset (Sym2 V)} (hM : NoDiag M)
    (hdeg : deg M v = 1) {a : V} (ha : s(v, a) ∈ M) :
    neighbors M v = {a} := by
  have hsub : ({a} : Finset V) ⊆ neighbors M v := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact (mem_neighbors_iff hM).mpr ha
  have hcard : (neighbors M v).card ≤ ({a} : Finset V).card := by
    rw [← deg_eq_card_neighbors hM, Finset.card_singleton]
    omega
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

lemma neighbors_eq_empty_of_deg_eq_zero {M : Finset (Sym2 V)} (hM : NoDiag M)
    (hdeg : deg M v = 0) : neighbors M v = ∅ := by
  rw [← Finset.card_eq_zero, ← deg_eq_card_neighbors hM]
  exact hdeg

lemma list_getElem_ne_of_nodup {L : List V} (hnd : L.Nodup) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) :
    L[i] ≠ L[j] := by
  intro heq
  exact hne ((List.Nodup.getElem_inj_iff hnd).mp heq)

/-! ### Closure and neighborhood structure of `IsPathList` and `IsCycleList` -/

lemma isPathList_deg_interior {M : Finset (Sym2 V)} (hM : NoDiag M) (hdeg : ∀ v, deg M v ≤ 2)
    {L : List V} (hP : IsPathList M L) {i : ℕ} (hi0 : 0 < i) (hi1 : i + 1 < L.length) :
    deg M (L[i]'(by omega)) = 2 ∧
    neighbors M (L[i]'(by omega)) = {L[i - 1]'(by omega), L[i + 1]'hi1} := by
  have h1 : s(L[i]'(by omega), L[i - 1]'(by omega)) ∈ M := by
    have := hP.adj (i - 1) (by omega)
    have heq : i - 1 + 1 = i := by omega
    simp only [heq] at this
    rwa [Sym2.eq_swap]
  have h2 : s(L[i]'(by omega), L[i + 1]'hi1) ∈ M := hP.adj i hi1
  have hne : L[i - 1]'(by omega) ≠ L[i + 1]'hi1 :=
    list_getElem_ne_of_nodup hP.nodup (by omega) hi1 (by omega)
  have hge := deg_ge_two_of_two_neighbors hM h1 h2 hne
  have hle := hdeg (L[i]'(by omega))
  exact ⟨by omega, neighbors_eq_pair_of_deg_le_two hM hle h1 h2 hne⟩

lemma isPathList_closed {M : Finset (Sym2 V)} (hM : NoDiag M) (hdeg : ∀ v, deg M v ≤ 2)
    {L : List V} (hP : IsPathList M L) {u w : V} (hu : u ∈ L) (huw : s(u, w) ∈ M) :
    w ∈ L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hw : w ∈ neighbors M L[i] := (mem_neighbors_iff hM).mpr huw
  by_cases hlen : L.length = 1
  · have hi0 : i = 0 := by omega
    subst hi0
    rcases hP.deg_first with ⟨_, hd0⟩ | ⟨hge, _⟩
    · rw [neighbors_eq_empty_of_deg_eq_zero hM hd0] at hw
      simp at hw
    · omega
  · have hlen2 : 2 ≤ L.length := by
      have := List.length_pos_of_ne_nil hP.ne_nil; omega
    by_cases hi0 : i = 0
    · subst hi0
      rcases hP.deg_first with ⟨h1, _⟩ | ⟨_, hd1⟩
      · omega
      · have hnbr := neighbors_eq_singleton_of_deg_eq_one hM hd1 (hP.adj 0 (by omega))
        rw [hnbr, Finset.mem_singleton] at hw
        subst hw
        exact List.getElem_mem (by omega)
    · by_cases hilast : i = L.length - 1
      · subst hilast
        rcases hP.deg_last with ⟨h1, _⟩ | ⟨_, hd1⟩
        · omega
        · have hadj : s(L[L.length - 1]'(by omega), L[L.length - 2]'(by omega)) ∈ M := by
            have := hP.adj (L.length - 2) (by omega)
            have heq : L.length - 2 + 1 = L.length - 1 := by omega
            simp only [heq] at this
            rwa [Sym2.eq_swap]
          have hnbr := neighbors_eq_singleton_of_deg_eq_one hM hd1 hadj
          rw [hnbr, Finset.mem_singleton] at hw
          subst hw
          exact List.getElem_mem (by omega)
      · have hi_lt : i + 1 < L.length := by omega
        have hpair := (isPathList_deg_interior hM hdeg hP (by omega) hi_lt).2
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact List.getElem_mem (by omega)
        · exact List.getElem_mem (by omega)

lemma isPathList_adj_idx {M : Finset (Sym2 V)} (hM : NoDiag M) (hdeg : ∀ v, deg M v ≤ 2)
    {L : List V} (hP : IsPathList M L) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hadj : s(L[i], L[j]) ∈ M) : j = i + 1 ∨ i = j + 1 := by
  have hw : L[j] ∈ neighbors M L[i] := (mem_neighbors_iff hM).mpr hadj
  by_cases hlen : L.length = 1
  · have hi0 : i = 0 := by omega
    subst hi0
    rcases hP.deg_first with ⟨_, hd0⟩ | ⟨hge, _⟩
    · rw [neighbors_eq_empty_of_deg_eq_zero hM hd0] at hw; simp at hw
    · omega
  · have hlen2 : 2 ≤ L.length := by
      have := List.length_pos_of_ne_nil hP.ne_nil; omega
    by_cases hi0 : i = 0
    · subst hi0
      rcases hP.deg_first with ⟨h1, _⟩ | ⟨_, hd1⟩
      · omega
      · have hnbr := neighbors_eq_singleton_of_deg_eq_one hM hd1 (hP.adj 0 (by omega))
        rw [hnbr, Finset.mem_singleton] at hw
        have := (List.Nodup.getElem_inj_iff hP.nodup).mp hw
        omega
    · by_cases hilast : i = L.length - 1
      · subst hilast
        rcases hP.deg_last with ⟨h1, _⟩ | ⟨_, hd1⟩
        · omega
        · have hprev : s(L[L.length - 1]'(by omega), L[L.length - 2]'(by omega)) ∈ M := by
            have := hP.adj (L.length - 2) (by omega)
            have heq : L.length - 2 + 1 = L.length - 1 := by omega
            simp only [heq] at this
            rwa [Sym2.eq_swap]
          have hnbr := neighbors_eq_singleton_of_deg_eq_one hM hd1 hprev
          rw [hnbr, Finset.mem_singleton] at hw
          have := (List.Nodup.getElem_inj_iff hP.nodup).mp hw
          omega
      · have hi_lt : i + 1 < L.length := by omega
        have hpair := (isPathList_deg_interior hM hdeg hP (by omega) hi_lt).2
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with heq | heq
        · have := (List.Nodup.getElem_inj_iff hP.nodup).mp heq; omega
        · have := (List.Nodup.getElem_inj_iff hP.nodup).mp heq; omega

lemma isCycleList_deg_and_neighbors {M : Finset (Sym2 V)} (hM : NoDiag M)
    (hdeg : ∀ v, deg M v ≤ 2) {L : List V} (hC : IsCycleList M L) {i : ℕ} (hi : i < L.length) :
    deg M L[i] = 2 ∧
    neighbors M L[i] =
      {L[(i + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)),
       L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))} := by
  have hlen := hC.len_ge
  let prev := (i + L.length - 1) % L.length
  let next := (i + 1) % L.length
  have hprev_lt : prev < L.length := Nat.mod_lt _ (by omega)
  have hnext_lt : next < L.length := Nat.mod_lt _ (by omega)
  have hprev_next : (prev + 1) % L.length = i := by
    dsimp [prev]
    have h1 : (i + L.length - 1) % L.length + 1 ≡ i + L.length [MOD L.length] := by
      have := Nat.mod_add_div (i + L.length - 1) L.length
      rw [Nat.ModEq]
      have h2 : (i + L.length - 1) % L.length + 1 + L.length * ((i + L.length - 1) / L.length) =
          i + L.length := by omega
      calc ((i + L.length - 1) % L.length + 1) % L.length
          = ((i + L.length - 1) % L.length + 1 + L.length * ((i + L.length - 1) / L.length)) % L.length := by
              rw [Nat.add_mul_mod_self_left]
        _ = (i + L.length) % L.length := by rw [h2]
    rw [Nat.ModEq] at h1
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have h1 : s(L[i], L[prev]'hprev_lt) ∈ M := by
    have := hC.adj prev hprev_lt
    simp only [hprev_next] at this
    rwa [Sym2.eq_swap]
  have h2 : s(L[i], L[next]'hnext_lt) ∈ M := hC.adj i hi
  have hne_idx : prev ≠ next := by
    intro heq
    dsimp [prev, next] at heq
    by_cases hi0 : i = 0
    · subst hi0
      have hL1 : (0 + L.length - 1) % L.length = L.length - 1 := by
        simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      have hL2 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
      omega
    · by_cases hi1 : i + 1 < L.length
      · have hL1 : (i + L.length - 1) % L.length = i - 1 := by
          have : i + L.length - 1 = (i - 1) + L.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hL2 : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hi1
        omega
      · have hil : i = L.length - 1 := by omega
        subst hil
        have hL1 : (L.length - 1 + L.length - 1) % L.length = L.length - 2 := by
          have : L.length - 1 + L.length - 1 = (L.length - 2) + L.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hL2 : (L.length - 1 + 1) % L.length = 0 := by
          have : L.length - 1 + 1 = L.length := by omega
          rw [this, Nat.mod_self]
        omega
  have hne : L[prev]'hprev_lt ≠ L[next]'hnext_lt :=
    list_getElem_ne_of_nodup hC.nodup hprev_lt hnext_lt hne_idx
  have hge := deg_ge_two_of_two_neighbors hM h1 h2 hne
  have hle := hdeg L[i]
  exact ⟨by omega, neighbors_eq_pair_of_deg_le_two hM hle h1 h2 hne⟩

lemma isCycleList_closed {M : Finset (Sym2 V)} (hM : NoDiag M) (hdeg : ∀ v, deg M v ≤ 2)
    {L : List V} (hC : IsCycleList M L) {u w : V} (hu : u ∈ L) (huw : s(u, w) ∈ M) :
    w ∈ L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hw : w ∈ neighbors M L[i] := (mem_neighbors_iff hM).mpr huw
  rw [(isCycleList_deg_and_neighbors hM hdeg hC hi).2, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl <;> exact List.getElem_mem _

/-! ### Component Classification Theorem -/

/-- A valid simple path in `M` containing vertex `u`. -/
private def GoodPath (M : Finset (Sym2 V)) (u : V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ (∀ i (hi : i + 1 < L.length), s(L[i], L[i + 1]) ∈ M) ∧ u ∈ L

/-- Every vertex `u` of a 2-matching `M` belongs to either a maximal path component
(`IsPathList`) or a cycle component (`IsCycleList`). -/
theorem twoMatching_component_classify {M : Finset (Sym2 V)} (hM : NoDiag M)
    (hdeg : ∀ v, deg M v ≤ 2) (u : V) :
    ∃ L : List V, u ∈ L ∧ (IsPathList M L ∨ IsCycleList M L) := by
  -- Show there exists a GoodPath of maximum length by strong downward induction on `Fintype.card V - L.length`.
  have hex_max : ∃ L : List V, GoodPath M u L ∧ ∀ L', GoodPath M u L' → L'.length ≤ L.length := by
    have hstep : ∀ k (L : List V), GoodPath M u L → Fintype.card V - L.length ≤ k →
        ∃ Lmax : List V, GoodPath M u Lmax ∧ ∀ L', GoodPath M u L' → L'.length ≤ Lmax.length := by
      intro k
      induction k with
      | zero =>
        intro L hL hk
        refine ⟨L, hL, fun L' hL' => ?_⟩
        have hlen' : L'.length ≤ Fintype.card V := hL'.2.1.length_le_card
        omega
      | succ k ih =>
        intro L hL hk
        by_cases hbetter : ∃ L', GoodPath M u L' ∧ L.length < L'.length
        · obtain ⟨L', hL', hlt⟩ := hbetter
          exact ih L' hL' (by omega)
        · push Not at hbetter
          exact ⟨L, hL, hbetter⟩
    have hinit : GoodPath M u [u] := ⟨by simp, List.nodup_singleton u, fun i hi => by simp at hi, by simp⟩
    exact hstep (Fintype.card V) [u] hinit (Nat.sub_le _ _)
  obtain ⟨L, ⟨hne, hnd, hadj, huL⟩, hmax⟩ := hex_max
  refine ⟨L, huL, ?_⟩
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  -- Key helper: any neighbor of `L[0]` in `M` must be in `L`.
  have hfirst_in : ∀ w, s(L[0], w) ∈ M → w ∈ L := by
    intro w hw
    by_contra hnot
    let L' := w :: L
    have hG' : GoodPath M u L' := by
      refine ⟨by simp [L'], List.nodup_cons.mpr ⟨hnot, hnd⟩, ?_, List.mem_cons_of_mem w huL⟩
      intro i hi
      cases i with
      | zero =>
        simp only [L', List.getElem_cons_zero, List.getElem_cons_succ]
        rwa [Sym2.eq_swap]
      | succ j =>
        simp only [L', List.getElem_cons_succ]
        exact hadj j (by simpa [L'] using hi)
    have := hmax L' hG'
    simp [L'] at this
  -- Similarly, any neighbor of `L[L.length - 1]` in `M` must be in `L`.
  have hlast_in : ∀ w, s(L[L.length - 1]'(by omega), w) ∈ M → w ∈ L := by
    intro w hw
    by_contra hnot
    let L' := L ++ [w]
    have hG' : GoodPath M u L' := by
      refine ⟨by simp [L'], ?_, ?_, List.mem_append_left _ huL⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton w, fun x hx y hy => ?_⟩
        rw [List.mem_singleton] at hy; subst hy
        intro heq; subst heq; exact hnot hx
      · intro i hi
        simp only [L', List.length_append, List.length_singleton] at hi
        by_cases hi1 : i + 1 < L.length
        · simp only [L', List.getElem_append_left (by omega : i < L.length),
            List.getElem_append_left hi1]
          exact hadj i hi1
        · have hil : i = L.length - 1 := by omega
          subst hil
          simp only [L', List.getElem_append_left (by omega : L.length - 1 < L.length)]
          have hidx : L.length - 1 + 1 = L.length := by omega
          simp only [hidx, List.getElem_append_right (le_refl L.length), Nat.sub_self,
            List.getElem_singleton]
          exact hw
    have := hmax L' hG'
    simp [L'] at this
  -- Case split on `L.length = 1` vs `L.length ≥ 2`.
  by_cases hlen1 : L.length = 1
  · left
    have hd0 : deg M L[0] = 0 := by
      rw [deg_eq_card_neighbors hM, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_neighbors] at hw
      have hwL := hfirst_in w hw.1
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwL
      have hj0 : j = 0 := by omega
      subst hj0
      exact hw.2 rfl
    refine ⟨hne, hnd, hadj, Or.inl ⟨hlen1, hd0⟩, Or.inl ⟨hlen1, ?_⟩⟩
    have h0 : L.length - 1 = 0 := by omega
    simpa [h0] using hd0
  · have hlen2 : 2 ≤ L.length := by omega
    -- No interior vertex `L[i]` (`0 < i < L.length - 1`) can be adjacent to `L[0]` except `i = 1`,
    -- and none can be adjacent to `L[L.length - 1]` except `i = L.length - 2`.
    have hno_interior : ∀ i (hi0 : 0 < i) (hi1 : i + 1 < L.length),
        neighbors M (L[i]'(by omega)) = {L[i - 1]'(by omega), L[i + 1]'hi1} := by
      intro i hi0 hi1
      have h1 : s(L[i]'(by omega), L[i - 1]'(by omega)) ∈ M := by
        have := hadj (i - 1) (by omega)
        have heq : i - 1 + 1 = i := by omega
        simp only [heq] at this; rwa [Sym2.eq_swap]
      have h2 : s(L[i]'(by omega), L[i + 1]'hi1) ∈ M := hadj i hi1
      have hne' := list_getElem_ne_of_nodup hnd (i := i - 1) (j := i + 1) (by omega) hi1 (by omega)
      exact neighbors_eq_pair_of_deg_le_two hM (hdeg _) h1 h2 hne'
    by_cases hcyc : 3 ≤ L.length ∧ s(L[L.length - 1]'(by omega), L[0]) ∈ M
    · right
      refine ⟨hcyc.1, hnd, fun i hi => ?_⟩
      by_cases hi1 : i + 1 < L.length
      · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hi1
        simp only [hmod]
        exact hadj i hi1
      · have hil : i = L.length - 1 := by omega
        subst hil
        have hmod : (L.length - 1 + 1) % L.length = 0 := by
          have : L.length - 1 + 1 = L.length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod]
        exact hcyc.2
    · left
      have hdeg_first : deg M L[0] = 1 := by
        rw [deg_eq_card_neighbors hM]
        have hsub : neighbors M L[0] = {L[1]'(by omega)} := by
          ext w
          simp only [Finset.mem_singleton]
          constructor
          · intro hw
            rw [mem_neighbors] at hw
            have hwL := hfirst_in w hw.1
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwL
            by_cases hj0 : j = 0
            · subst hj0; exact False.elim (hw.2 rfl)
            · by_cases hj1 : j = 1
              · subst hj1; rfl
              · by_cases hjlast : j = L.length - 1
                · subst hjlast
                  have h3 : 3 ≤ L.length := by omega
                  rw [Sym2.eq_swap] at hw
                  exact False.elim (hcyc ⟨h3, hw.1⟩)
                · have hmem : L[0] ∈ neighbors M L[j] :=
                    (mem_neighbors_iff hM).mpr (by rw [Sym2.eq_swap]; exact hw.1)
                  rw [hno_interior j (by omega) (by omega), Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with heq | heq
                  · have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
                  · have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
          · rintro rfl
            exact (mem_neighbors_iff hM).mpr (hadj 0 (by omega))
        rw [hsub, Finset.card_singleton]
      have hdeg_last : deg M (L[L.length - 1]'(by omega)) = 1 := by
        rw [deg_eq_card_neighbors hM]
        have hsub : neighbors M (L[L.length - 1]'(by omega)) = {L[L.length - 2]'(by omega)} := by
          ext w
          simp only [Finset.mem_singleton]
          constructor
          · intro hw
            rw [mem_neighbors] at hw
            have hwL := hlast_in w hw.1
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwL
            by_cases hjlast : j = L.length - 1
            · subst hjlast; exact False.elim (hw.2 rfl)
            · by_cases hjprev : j = L.length - 2
              · subst hjprev; rfl
              · by_cases hj0 : j = 0
                · subst hj0
                  have h3 : 3 ≤ L.length := by omega
                  exact False.elim (hcyc ⟨h3, hw.1⟩)
                · have hmem : L[L.length - 1]'(by omega) ∈ neighbors M L[j] :=
                    (mem_neighbors_iff hM).mpr (by rw [Sym2.eq_swap]; exact hw.1)
                  rw [hno_interior j (by omega) (by omega), Finset.mem_insert, Finset.mem_singleton] at hmem
                  rcases hmem with heq | heq
                  · have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
                  · have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
          · rintro rfl
            have := hadj (L.length - 2) (by omega)
            have heq : L.length - 2 + 1 = L.length - 1 := by omega
            simp only [heq] at this
            exact (mem_neighbors_iff hM).mpr (by rwa [Sym2.eq_swap])
        rw [hsub, Finset.card_singleton]
      exact ⟨hne, hnd, hadj, Or.inr ⟨hlen2, hdeg_first⟩, Or.inr ⟨hlen2, hdeg_last⟩⟩

/-! ### Cycle Properties on Path and Cycle Components -/

lemma walk_support_subset_of_closed {M : Finset (Sym2 V)} (hM : NoDiag M)
    {P : V → Prop} (hclosed : ∀ u w, P u → s(u, w) ∈ M → P w)
    {u v : V} (p : (toSimpleGraph M).Walk u v) (hu : P u) :
    ∀ x ∈ p.support, P x := by
  induction p with
  | nil =>
    intro x hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    rwa [hx]
  | cons hadj p' ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hu
    · exact ih (hclosed _ _ hu ((toSimpleGraph_adj_iff hM).mp hadj)) x hx'

/-- In any cycle `q : Walk w w`, `q.getVert 1` and `q.getVert (q.length - 1)` are distinct
neighbors of `w` in `q.support`. -/
lemma cycle_two_distinct_neighbors {G : SimpleGraph V} {w : V}
    {q : G.Walk w w} (hq : q.IsCycle) :
    G.Adj w (q.getVert 1) ∧ G.Adj w (q.getVert (q.length - 1)) ∧
    q.getVert 1 ≠ q.getVert (q.length - 1) ∧
    q.getVert 1 ∈ q.support.tail ∧ q.getVert (q.length - 1) ∈ q.support.tail := by
  have hlen3 : 3 ≤ q.length := hq.three_le_length
  have hadj1 : G.Adj w (q.getVert 1) := by
    have hstep := SimpleGraph.Walk.adj_getVert_succ q (i := 0) (by omega)
    rwa [SimpleGraph.Walk.getVert_zero] at hstep
  have hadj2 : G.Adj w (q.getVert (q.length - 1)) := by
    have hlast : q.getVert q.length = w := SimpleGraph.Walk.getVert_length q
    have hstep := SimpleGraph.Walk.adj_getVert_succ q (i := q.length - 1) (by omega)
    have heq : q.length - 1 + 1 = q.length := by omega
    rw [heq, hlast] at hstep
    exact hstep.symm
  -- `q.support.tail` is Nodup and `q.support.tail[i] = q.getVert (i + 1)`
  have hnd : q.support.tail.Nodup := hq.support_nodup
  have hsupp_len : q.support.length = q.length + 1 := SimpleGraph.Walk.length_support q
  have htail_len : q.support.tail.length = q.length := by
    rw [List.length_tail, hsupp_len]; omega
  have hget_tail : ∀ i (hi : i < q.length), q.support.tail[i]'(by omega) = q.getVert (i + 1) := by
    intro i hi
    rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
  have h1_mem : q.getVert 1 ∈ q.support.tail := by
    have h0 := hget_tail 0 (by omega)
    rw [← h0]
    exact List.getElem_mem _
  have h2_mem : q.getVert (q.length - 1) ∈ q.support.tail := by
    have h0 := hget_tail (q.length - 2) (by omega)
    have heq : q.length - 2 + 1 = q.length - 1 := by omega
    rw [heq] at h0
    rw [← h0]
    exact List.getElem_mem _
  have hne : q.getVert 1 ≠ q.getVert (q.length - 1) := by
    intro heq
    have h0 := hget_tail 0 (by omega)
    have h1 := hget_tail (q.length - 2) (by omega)
    have hidx : q.length - 2 + 1 = q.length - 1 := by omega
    rw [hidx] at h1
    have heq' : q.support.tail[0]'(by omega) = q.support.tail[q.length - 2]'(by omega) := by
      rw [h0, h1]; exact heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq'
    omega
  exact ⟨hadj1, hadj2, hne, h1_mem, h2_mem⟩

/-- No cycle in `toSimpleGraph M` can visit any vertex of a path component `IsPathList M L`. -/
theorem pathList_no_cycle {M : Finset (Sym2 V)} (hM : NoDiag M) (hdeg : ∀ v, deg M v ≤ 2)
    {L : List V} (hP : IsPathList M L) {v : V} (hv : v ∈ L)
    (p : (toSimpleGraph M).Walk v v) (hp : p.IsCycle) : False := by
  have hsupp_in_L : ∀ x ∈ p.support, x ∈ L :=
    walk_support_subset_of_closed hM (fun u w hu huw => isPathList_closed hM hdeg hP hu huw) p hv
  -- Find the vertex in `p.support` with maximum index in `L`.
  let S : Finset ℕ := (Finset.range L.length).filter (fun i =>
    ∃ hi : i < L.length, L[i]'hi ∈ p.support)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, SimpleGraph.Walk.start_mem_support p⟩⟩
  let m := S.max' hSne
  have hmS : m ∈ S := Finset.max'_mem S hSne
  obtain ⟨hm_lt, hm_mem⟩ := (Finset.mem_filter.mp hmS).2
  have hm_max : ∀ i (hi : i < L.length), L[i]'hi ∈ p.support → i ≤ m := by
    intro i hi hmem
    exact Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hmem⟩)
  -- Rotate `p` to start at `L[m]`.
  let q := p.rotate (L[m]'hm_lt) hm_mem
  have hq : q.IsCycle := hp.rotate hm_mem
  obtain ⟨hadj1, hadj2, hne, h1_mem, h2_mem⟩ := cycle_two_distinct_neighbors hq
  have hq_supp : ∀ x ∈ q.support, x ∈ p.support := by
    intro x hx
    exact (SimpleGraph.Walk.mem_support_rotate_iff p (L[m]'hm_lt) hm_mem).mp hx
  have h1L : q.getVert 1 ∈ L := hsupp_in_L _ (hq_supp _ (List.mem_of_mem_tail h1_mem))
  have h2L : q.getVert (q.length - 1) ∈ L := hsupp_in_L _ (hq_supp _ (List.mem_of_mem_tail h2_mem))
  obtain ⟨i1, hi1, h1eq⟩ := List.getElem_of_mem h1L
  obtain ⟨i2, hi2, h2eq⟩ := List.getElem_of_mem h2L
  have hle1 : i1 ≤ m := hm_max i1 hi1 (by rw [h1eq]; exact hq_supp _ (List.mem_of_mem_tail h1_mem))
  have hle2 : i2 ≤ m := hm_max i2 hi2 (by rw [h2eq]; exact hq_supp _ (List.mem_of_mem_tail h2_mem))
  have hm_adj1 : s(L[m]'hm_lt, L[i1]'hi1) ∈ M := by
    rw [h1eq]; exact (toSimpleGraph_adj_iff hM).mp hadj1
  have hm_adj2 : s(L[m]'hm_lt, L[i2]'hi2) ∈ M := by
    rw [h2eq]; exact (toSimpleGraph_adj_iff hM).mp hadj2
  have hstep1 := isPathList_adj_idx hM hdeg hP hm_lt hi1 hm_adj1
  have hstep2 := isPathList_adj_idx hM hdeg hP hm_lt hi2 hm_adj2
  have hi_eq : i1 = i2 := by omega
  apply hne
  rw [← h1eq, ← h2eq]
  congr 1

/-- Any cycle `p` in `toSimpleGraph M` visiting a vertex of a cycle component `IsCycleList M L`
has length equal to `L.length`. -/
theorem cycleList_cycle_length {M : Finset (Sym2 V)} (hM : NoDiag M) (hdeg : ∀ v, deg M v ≤ 2)
    {L : List V} (hC : IsCycleList M L) {v : V} (hv : v ∈ L)
    (p : (toSimpleGraph M).Walk v v) (hp : p.IsCycle) : p.length = L.length := by
  have hmem_tail_of_mem : ∀ x ∈ p.support, x ∈ p.support.tail := by
    cases p with
    | nil => exact False.elim (hp.ne_nil rfl)
    | cons _ p' =>
      intro x hx
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_cons] at hx ⊢
      rcases hx with rfl | hx'
      · exact SimpleGraph.Walk.end_mem_support p'
      · exact hx'
  -- Every vertex in `p.support.tail` is in `L`.
  have hsub1 : ∀ x ∈ p.support.tail, x ∈ L := by
    intro x hx
    exact walk_support_subset_of_closed hM (fun u w hu huw => isCycleList_closed hM hdeg hC hu huw)
      p hv x (List.mem_of_mem_tail hx)
  -- `p.support.tail` is closed under `M`-adjacency!
  have hp_closed : ∀ u w, u ∈ p.support.tail → s(u, w) ∈ M → w ∈ p.support.tail := by
    intro u w hu huw
    have hu_supp : u ∈ p.support := List.mem_of_mem_tail hu
    let q := p.rotate u hu_supp
    have hq : q.IsCycle := hp.rotate hu_supp
    obtain ⟨hadj1, hadj2, hne, h1_mem, h2_mem⟩ := cycle_two_distinct_neighbors hq
    have hnbrs := neighbors_eq_pair_of_deg_le_two hM (hdeg u)
      ((toSimpleGraph_adj_iff hM).mp hadj1) ((toSimpleGraph_adj_iff hM).mp hadj2) hne
    have hw : w ∈ neighbors M u := (mem_neighbors_iff hM).mpr huw
    rw [hnbrs, Finset.mem_insert, Finset.mem_singleton] at hw
    have hmem_tail : ∀ x ∈ q.support, x ∈ p.support.tail := fun x hx =>
      hmem_tail_of_mem x ((SimpleGraph.Walk.mem_support_rotate_iff p u hu_supp).mp hx)
    rcases hw with rfl | rfl
    · exact hmem_tail _ (List.mem_of_mem_tail h1_mem)
    · exact hmem_tail _ (List.mem_of_mem_tail h2_mem)
  -- Since `v ∈ p.support.tail` and `L` is connected, every vertex of `L` is in `p.support.tail`.
  have hv_tail : v ∈ p.support.tail := hmem_tail_of_mem v (SimpleGraph.Walk.start_mem_support p)
  have hsub2 : ∀ x ∈ L, x ∈ p.support.tail := by
    obtain ⟨i0, hi0, hv_eq⟩ := List.getElem_of_mem hv
    have hreach : ∀ d, L[(i0 + d) % L.length]'(Nat.mod_lt _ (by have := hC.len_ge; omega)) ∈ p.support.tail := by
      intro d
      induction d with
      | zero =>
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hi0]
        rwa [hv_eq]
      | succ d ih =>
        have hlen := hC.len_ge
        have hstep := hC.adj ((i0 + d) % L.length) (Nat.mod_lt _ (by omega))
        have hmod : ((i0 + d) % L.length + 1) % L.length = (i0 + (d + 1)) % L.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simp only [hmod] at hstep
        exact hp_closed _ _ ih hstep
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    let d := (j + L.length - i0) % L.length
    have hmod : (i0 + d) % L.length = j := by
      have hlen := hC.len_ge
      dsimp [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : i0 + (j + L.length - i0) = j + L.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have := hreach d
    simpa only [hmod] using this
  -- Both `p.support.tail` and `L` are Nodup with the same membership, so their lengths are equal!
  have hfin : p.support.tail.toFinset = L.toFinset := by
    ext x; simp only [List.mem_toFinset]
    exact ⟨hsub1 x, hsub2 x⟩
  have hlen1 : p.support.tail.toFinset.card = p.support.tail.length :=
    List.toFinset_card_of_nodup hp.support_nodup
  have hlen2 : L.toFinset.card = L.length :=
    List.toFinset_card_of_nodup hC.nodup
  have htail : p.support.tail.length = p.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
  rw [← htail, ← hlen1, hfin, hlen2]

/-- Construct an explicit cycle walk of length `L.length` from `IsCycleList M L`. -/
lemma isCycleList_exists_cycle {M : Finset (Sym2 V)} (hM : NoDiag M)
    {L : List V} (hC : IsCycleList M L) :
    ∃ (p : (toSimpleGraph M).Walk (L[0]'(by have := hC.len_ge; omega))
                                  (L[0]'(by have := hC.len_ge; omega))),
      p.IsCycle ∧ p.length = L.length ∧
      ∀ i (hi : i < L.length),
        s(L[i], L[(i + 1) % L.length]'(Nat.mod_lt _ (by have := hC.len_ge; omega))) ∈ p.edges := by
  have hlen := hC.len_ge
  -- Build the walk from `L[k]` to `L[0]` going forward around `L`.
  have hbuild : ∀ k (hk : k < L.length),
      ∃ p : (toSimpleGraph M).Walk (L[k]'hk) (L[0]'(by omega)),
        p.length = L.length - k ∧
        p.support.tail = (L.drop (k + 1)) ++ [L[0]'(by omega)] ∧
        ∀ i (hi : k ≤ i) (hi' : i < L.length),
          s(L[i]'hi', L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈ p.edges := by
    intro k
    induction hrem : L.length - k generalizing k with
    | zero =>
      intro hk; omega
    | succ r ih =>
      intro hk
      by_cases hr : r = 0
      · subst hr
        have hk_last : k = L.length - 1 := by omega
        have hmod : (k + 1) % L.length = 0 := by
          have : k + 1 = L.length := by omega
          rw [this, Nat.mod_self]
        have hadj : (toSimpleGraph M).Adj (L[k]'hk) (L[0]'(by omega)) := by
          rw [toSimpleGraph_adj_iff hM]
          simpa [hmod] using hC.adj k hk
        refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp, ?_, ?_⟩
        · have hdrop : L.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
          simp [hdrop]
        · intro i hi hi'
          have hik : i = k := by omega
          subst hik
          simp [hmod]
      · have hk1 : k + 1 < L.length := by omega
        obtain ⟨p', hp'len, hp'supp, hp'edges⟩ := ih (k + 1) (by omega) hk1
        have hmod : (k + 1) % L.length = k + 1 := Nat.mod_eq_of_lt hk1
        have hadj : (toSimpleGraph M).Adj (L[k]'hk) (L[k + 1]'hk1) := by
          rw [toSimpleGraph_adj_iff hM]
          simpa [hmod] using hC.adj k hk
        refine ⟨SimpleGraph.Walk.cons hadj p', by simp [hp'len], ?_, ?_⟩
        · simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          have h0 : p'.support[0]'(by rw [SimpleGraph.Walk.length_support]; omega) = L[k + 1]'hk1 := by
            rw [← SimpleGraph.Walk.getVert_eq_support_getElem p' (Nat.zero_le _), SimpleGraph.Walk.getVert_zero]
          cases hs : p'.support with
          | nil => exact False.elim (SimpleGraph.Walk.support_ne_nil p' hs)
          | cons hd tl =>
            have hhd : hd = L[k + 1]'hk1 := by
              have h0' : (hd :: tl)[0] = L[k + 1]'hk1 := by simpa [hs] using h0
              exact h0'
            have htl : tl = L.drop (k + 2) ++ [L[0]'(by omega)] := by
              rw [hs, List.tail_cons] at hp'supp
              exact hp'supp
            rw [hhd, htl, ← List.cons_append]
            congr 1
            exact List.cons_getElem_drop_succ (h := hk1)
        · intro i hi hi'
          by_cases hik : i = k
          · subst hik
            simp [hmod]
          · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
            right
            exact hp'edges i (by omega) hi'
  obtain ⟨p, hplen, hpsupp, hpedges⟩ := hbuild 0 (by omega)
  have hdrop1 : L.drop 1 ++ [L[0]'(by omega)] = L.rotate 1 := by
    cases L with
    | nil => simp at hlen
    | cons a tl => simp [List.rotate_cons_succ]
  have hnd_tail : p.support.tail.Nodup := by
    rw [hpsupp, hdrop1, List.nodup_rotate]
    exact hC.nodup
  have hp_ne_nil : p ≠ SimpleGraph.Walk.nil := by
    intro hnil
    rw [hnil] at hplen
    simp at hplen
    omega
  have hp_cycle : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    rw [SimpleGraph.Walk.isPath_def]
    cases p with
    | nil => exact False.elim (hp_ne_nil rfl)
    | cons _ p' =>
      simpa [SimpleGraph.Walk.support_cons] using hnd_tail
  exact ⟨p, hp_cycle, by simpa using hplen, fun i hi => hpedges i (Nat.zero_le i) hi⟩

/-! ### Component Edge Counts & Degree Sums -/

lemma sum_deg_eq_two_mul_compEdges {M : Finset (Sym2 V)} (hM : NoDiag M)
    {S : Finset V} (hclosed : ∀ u ∈ S, ∀ w, s(u, w) ∈ M → w ∈ S) :
    ∑ v ∈ S, deg M v = 2 * (compEdges M S).card := by
  have h1 : ∀ v ∈ S, deg M v = deg (compEdges M S) v := by
    intro v hv
    unfold deg incident compEdges
    congr 1
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨heM, hve⟩
      exact ⟨⟨heM, v, hv, hve⟩, hve⟩
    · rintro ⟨⟨heM, _⟩, hve⟩
      exact ⟨heM, hve⟩
  have h2 : ∀ v ∉ S, deg (compEdges M S) v = 0 := by
    intro v hv
    have hndC : NoDiag (compEdges M S) := noDiag_subset (Finset.filter_subset _ M) hM
    rw [deg_eq_card_neighbors hndC,
        Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_neighbors] at hw
    have hmem := (Finset.mem_filter.mp hw.1)
    rcases hmem.2 with ⟨x, hxS, hxe⟩
    rw [Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · exact hv hxS
    · exact hv (hclosed x hxS v (by rw [Sym2.eq_swap]; exact hmem.1))
  rw [Finset.sum_congr rfl h1]
  have hsum : ∑ v ∈ S, deg (compEdges M S) v = ∑ v : V, deg (compEdges M S) v := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro v _ hv
    exact h2 v hv
  rw [hsum]
  exact sum_deg_eq_two_mul_card (noDiag_subset (Finset.filter_subset _ M) hM)

lemma sum_toFinset_eq_sum_fin {L : List V} (hnd : L.Nodup) (f : V → ℕ) :
    ∑ v ∈ L.toFinset, f v = ∑ i : Fin L.length, f L[i] := by
  symm
  apply Finset.sum_bij (fun (i : Fin L.length) _ => L[i])
  · intro i _; exact List.mem_toFinset.mpr (List.getElem_mem i.isLt)
  · intro i _ j _ heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

lemma isPathList_sum_deg {M : Finset (Sym2 V)} (hM : NoDiag M) (hdeg : ∀ v, deg M v ≤ 2)
    {L : List V} (hP : IsPathList M L) :
    ∑ v ∈ L.toFinset, deg M v = 2 * (L.length - 1) := by
  rw [sum_toFinset_eq_sum_fin hP.nodup]
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hP.ne_nil
  by_cases hlen1 : L.length = 1
  · have hterm : ∀ i : Fin L.length, deg M L[i] = 0 := by
      intro i
      have hi0 : i.val = 0 := by omega
      rcases hP.deg_first with ⟨_, hd0⟩ | ⟨hge, _⟩
      · simpa [hi0] using hd0
      · omega
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp [hlen1]
  · have hlen2 : 2 ≤ L.length := by omega
    have h0 : deg M (L[0]'hlen_pos) = 1 := by
      rcases hP.deg_first with ⟨h1, _⟩ | ⟨_, hd1⟩
      · omega
      · exact hd1
    have hlast : deg M (L[L.length - 1]'(by omega)) = 1 := by
      rcases hP.deg_last with ⟨h1, _⟩ | ⟨_, hd1⟩
      · omega
      · exact hd1
    have hsum : ∑ i : Fin L.length, (deg M L[i] + (if i.val = 0 ∨ i.val = L.length - 1 then 1 else 0)) =
        ∑ _i : Fin L.length, (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi0 : i.val = 0
      · simp only [hi0, true_or, ↓reduceIte]
        have : deg M L[i] = 1 := by simpa [hi0] using h0
        omega
      · by_cases hil : i.val = L.length - 1
        · simp only [hil, or_true, ↓reduceIte]
          have : deg M L[i] = 1 := by simpa [hil] using hlast
          omega
        · simp only [hi0, hil, or_self, ↓reduceIte, add_zero]
          exact (isPathList_deg_interior hM hdeg hP (by omega) (by omega)).1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hcorr : ∑ i : Fin L.length, (if i.val = 0 ∨ i.val = L.length - 1 then (1 : ℕ) else 0) = 2 := by
      rw [← Finset.card_filter]
      have hfilt : (Finset.univ.filter (fun i : Fin L.length => i.val = 0 ∨ i.val = L.length - 1)) =
          {⟨0, hlen_pos⟩, ⟨L.length - 1, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
      rw [hfilt, Finset.card_pair]
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    omega

lemma isCycleList_sum_deg {M : Finset (Sym2 V)} (hM : NoDiag M) (hdeg : ∀ v, deg M v ≤ 2)
    {L : List V} (hC : IsCycleList M L) :
    ∑ v ∈ L.toFinset, deg M v = 2 * L.length := by
  rw [sum_toFinset_eq_sum_fin hC.nodup]
  have hterm : ∀ i : Fin L.length, deg M L[i] = 2 :=
    fun i => (isCycleList_deg_and_neighbors hM hdeg hC i.isLt).1
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  simp [mul_comm]

lemma isPathList_compEdges_card {M : Finset (Sym2 V)} (hM : NoDiag M) (hdeg : ∀ v, deg M v ≤ 2)
    {L : List V} (hP : IsPathList M L) :
    (compEdges M L.toFinset).card = L.length - 1 := by
  have h1 := sum_deg_eq_two_mul_compEdges hM (S := L.toFinset) (fun u hu w huw =>
    List.mem_toFinset.mpr (isPathList_closed hM hdeg hP (List.mem_toFinset.mp hu) huw))
  have h2 := isPathList_sum_deg hM hdeg hP
  omega

lemma isCycleList_compEdges_card {M : Finset (Sym2 V)} (hM : NoDiag M) (hdeg : ∀ v, deg M v ≤ 2)
    {L : List V} (hC : IsCycleList M L) :
    (compEdges M L.toFinset).card = L.length := by
  have h1 := sum_deg_eq_two_mul_compEdges hM (S := L.toFinset) (fun u hu w huw =>
    List.mem_toFinset.mpr (isCycleList_closed hM hdeg hC (List.mem_toFinset.mp hu) huw))
  have h2 := isCycleList_sum_deg hM hdeg hC
  omega

/-- Every edge in `compEdges M L.toFinset` of a cycle component `IsCycleList M L` is one of
the cycle edges `s(L[i], L[(i + 1) % L.length])`. -/
lemma isCycleList_mem_compEdges_iff {M : Finset (Sym2 V)} (hM : NoDiag M) (hdeg : ∀ v, deg M v ≤ 2)
    {L : List V} (hC : IsCycleList M L) (e : Sym2 V) :
    e ∈ compEdges M L.toFinset ↔
      ∃ (i : ℕ) (hi : i < L.length), e = s(L[i], L[(i + 1) % L.length]'(Nat.mod_lt _ (by have := hC.len_ge; omega))) := by
  have hlen := hC.len_ge
  constructor
  · intro he
    rw [compEdges, Finset.mem_filter] at he
    rcases he with ⟨heM, v, hvL, hve⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mem_iff] at hve
      have haL : a ∈ L := by
        rcases hve with rfl | rfl
        · exact List.mem_toFinset.mp hvL
        · exact isCycleList_closed hM hdeg hC (List.mem_toFinset.mp hvL) (by rwa [Sym2.eq_swap])
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haL
      have hb : b ∈ neighbors M L[i] := (mem_neighbors_iff hM).mpr heM
      rw [(isCycleList_deg_and_neighbors hM hdeg hC hi).2, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · let prev := (i + L.length - 1) % L.length
        have hprev_lt : prev < L.length := Nat.mod_lt _ (by omega)
        have hprev_next : (prev + 1) % L.length = i := by
          dsimp [prev]
          have h1 : (i + L.length - 1) % L.length + 1 + L.length * ((i + L.length - 1) / L.length) =
              i + L.length := by
            have := Nat.mod_add_div (i + L.length - 1) L.length; omega
          calc ((i + L.length - 1) % L.length + 1) % L.length
              = ((i + L.length - 1) % L.length + 1 + L.length * ((i + L.length - 1) / L.length)) % L.length := by
                  rw [Nat.add_mul_mod_self_left]
            _ = (i + L.length) % L.length := by rw [h1]
            _ = i := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        refine ⟨prev, hprev_lt, ?_⟩
        simp only [hprev_next]
        exact Sym2.eq_swap
      · exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    rw [compEdges, Finset.mem_filter]
    exact ⟨hC.adj i hi, L[i], List.mem_toFinset.mpr (List.getElem_mem hi), Sym2.mem_mk_left _ _⟩

/-- Rotating a `CycleList` preserves `IsCycleList`. -/
lemma isCycleList_rotate {M : Finset (Sym2 V)} {L : List V} (hC : IsCycleList M L) (k : ℕ) :
    IsCycleList M (L.rotate k) := by
  have hlen : (L.rotate k).length = L.length := List.length_rotate L k
  have h3 : 3 ≤ L.length := hC.len_ge
  refine ⟨by omega, List.nodup_rotate.mpr hC.nodup, fun i hi => ?_⟩
  have hi' : i < L.length := by omega
  have hget1 : (L.rotate k)[i]'hi = L[(i + k) % L.length]'(Nat.mod_lt _ (by omega)) :=
    List.getElem_rotate L k i hi
  have hget2 : (L.rotate k)[(i + 1) % (L.rotate k).length]'(Nat.mod_lt _ (by omega)) =
      L[((i + k) % L.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.getElem_rotate L k]
    congr 1
    simp only [hlen]
    rw [Nat.add_mod ((i + 1) % L.length), Nat.mod_mod, ← Nat.add_mod]
    rw [Nat.add_mod ((i + k) % L.length), Nat.mod_mod, ← Nat.add_mod]
    congr 1
    omega
  rw [hget1, hget2]
  exact hC.adj ((i + k) % L.length) (Nat.mod_lt _ (by omega))

/-- Deleting any edge `e` of a cycle component `IsCycleList M L` turns that component into a
path component `IsPathList (M.erase e) L'` on the same vertex set! -/
lemma isCycleList_erase_edge_isPathList {M : Finset (Sym2 V)} (hM : NoDiag M)
    (hdeg : ∀ v, deg M v ≤ 2) {L : List V} (hC : IsCycleList M L)
    {e : Sym2 V} (he : e ∈ compEdges M L.toFinset) :
    ∃ L' : List V, L'.toFinset = L.toFinset ∧ IsPathList (M.erase e) L' := by
  have hlen := hC.len_ge
  obtain ⟨i, hi, rfl⟩ := (isCycleList_mem_compEdges_iff hM hdeg hC e).mp he
  let L' := L.rotate (i + 1)
  have hC' : IsCycleList M L' := isCycleList_rotate hC (i + 1)
  have hlen' : L'.length = L.length := List.length_rotate L (i + 1)
  have htoFin : L'.toFinset = L.toFinset := by
    ext x; simp [L', List.mem_rotate]
  -- In `L'`, the deleted edge is `s(L'[L'.length - 1], L'[0])`!
  have he_eq : s(L[i], L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) =
      s(L'[L'.length - 1]'(by omega), L'[0]'(by omega)) := by
    have h0 : L'[0]'(by omega) = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
      simp [L', List.getElem_rotate]
    have hlast : L'[L'.length - 1]'(by omega) = L[i]'hi := by
      rw [List.getElem_rotate]
      congr 1
      have h1 : L'.length - 1 + (i + 1) = i + L.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    rw [h0, hlast]
  refine ⟨L', htoFin, ?_⟩
  have hM' : NoDiag (M.erase s(L[i], L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) :=
    noDiag_subset (Finset.erase_subset _ M) hM
  have heM : s(L[i], L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈ M := hC.adj i hi
  refine ⟨List.ne_nil_of_length_pos (by omega), hC'.nodup, ?_, ?_, ?_⟩
  · intro j hj
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rw [he_eq]
      intro heq
      have hne_pair := Sym2.eq_iff.mp heq
      rcases hne_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := (List.Nodup.getElem_inj_iff hC'.nodup).mp h1; omega
      · have := (List.Nodup.getElem_inj_iff hC'.nodup).mp h1
        have := (List.Nodup.getElem_inj_iff hC'.nodup).mp h2; omega
    · have := hC'.adj j (by omega)
      have hmod : (j + 1) % L'.length = j + 1 := Nat.mod_eq_of_lt hj
      simpa only [hmod] using this
  · right
    refine ⟨by omega, ?_⟩
    have hd := deg_erase_of_mem heM (L'[0]'(by omega))
    have hd2 := (isCycleList_deg_and_neighbors hM hdeg hC' (i := 0) (by omega)).1
    have hmem : L'[0]'(by omega) ∈ s(L[i], L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
      rw [he_eq]; exact Sym2.mem_mk_right _ _
    simp only [hmem, ↓reduceIte] at hd
    omega
  · right
    refine ⟨by omega, ?_⟩
    have hd := deg_erase_of_mem heM (L'[L'.length - 1]'(by omega))
    have hd2 := (isCycleList_deg_and_neighbors hM hdeg hC' (i := L'.length - 1) (by omega)).1
    have hmem : L'[L'.length - 1]'(by omega) ∈ s(L[i], L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
      rw [he_eq]; exact Sym2.mem_mk_left _ _
    simp only [hmem, ↓reduceIte] at hd
    omega

/-! ### Equivalence: 2-ECS ↔ Union of Two Edge-Disjoint Matchings -/

/-- Edges of a path list `L` with even index (`i % 2 = 0`) vs odd index (`i % 2 = 1`). -/
private def pathEdgesParity (L : List V) (par : ℕ) : Finset (Sym2 V) :=
  ((Finset.range (L.length - 1)).filter (fun i => i % 2 = par)).attach.image
    (fun ⟨i, hi⟩ =>
      have hi' : i + 1 < L.length := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        omega
      s(L[i]'(by omega), L[i + 1]'hi'))

/-- Edges of a cycle list `L` with even index vs odd index. -/
private def cycleEdgesParity (L : List V) (hlen : 0 < L.length) (par : ℕ) : Finset (Sym2 V) :=
  ((Finset.range L.length).filter (fun i => i % 2 = par)).attach.image
    (fun ⟨i, hi⟩ =>
      have hi' : i < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      s(L[i]'hi', L[(i + 1) % L.length]'(Nat.mod_lt _ hlen)))

/-- A subgraph `M` is a 2-ECS if and only if it is the union of two edge-disjoint matchings. -/
theorem isTwoECS_iff_union_two_disjoint_matchings {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) :
    IsTwoECS G M ↔
      ∃ M₁ M₂ : Finset (Sym2 V),
        IsMatching G M₁ ∧ IsMatching G M₂ ∧ Disjoint M₁ M₂ ∧ M₁ ∪ M₂ = M := by
  constructor
  · -- Forward direction: strong induction on `M.card`.
    intro hM
    induction hcard : M.card using Nat.strong_induction_on generalizing M with
    | ind n ih =>
      by_cases hne : M = ∅
      · subst hne
        exact ⟨∅, ∅, ⟨Finset.empty_subset _, fun _ => by simp⟩,
          ⟨Finset.empty_subset _, fun _ => by simp⟩, Finset.disjoint_empty_left _, by simp⟩
      · obtain ⟨e₀, he₀⟩ := Finset.ne_empty_iff_nonempty.mp hne
        have hndM : NoDiag M := noDiag_of_subset_edgeFinset hM.1.1
        obtain ⟨u, hu_e₀⟩ : ∃ u, u ∈ e₀ := by
          induction e₀ using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
        obtain ⟨L, huL, hcomp⟩ := twoMatching_component_classify hndM hM.1.2 u
        -- Let `E_c = compEdges M L.toFinset`. It contains `e₀`, so `M \ E_c` has strictly smaller card.
        let Ec := compEdges M L.toFinset
        have he₀Ec : e₀ ∈ Ec := Finset.mem_filter.mpr ⟨he₀, u, List.mem_toFinset.mpr huL, hu_e₀⟩
        have hEc_sub : Ec ⊆ M := Finset.filter_subset _ M
        let Mrem := M \ Ec
        have hMrem_sub : Mrem ⊆ M := Finset.sdiff_subset
        have hMrem_lt : Mrem.card < n := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hMrem_sub, fun heq => ?_⟩
          have : e₀ ∈ Mrem := heq.symm ▸ he₀
          exact (Finset.mem_sdiff.mp this).2 he₀Ec
        obtain ⟨M₁', M₂', hM₁', hM₂', hdisj', hunion'⟩ :=
          ih Mrem.card hMrem_lt Mrem (isTwoECS_subset hMrem_sub hM) rfl
        -- No edge of `Mrem` is incident to any vertex of `L`.
        have hMrem_no_L : ∀ v ∈ L.toFinset, deg Mrem v = 0 := by
          intro v hv
          unfold deg incident
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e he
          rw [Finset.mem_filter, Finset.mem_sdiff] at he
          exact he.1.2 (Finset.mem_filter.mpr ⟨he.1.1, v, hv, he.2⟩)
        -- Helper: split `Ec` into two disjoint matchings `C₁, C₂` supported on `L.toFinset`.
        have hsplit : ∃ C₁ C₂ : Finset (Sym2 V),
            C₁ ⊆ Ec ∧ C₂ ⊆ Ec ∧ Disjoint C₁ C₂ ∧ C₁ ∪ C₂ = Ec ∧
            (∀ v, deg C₁ v ≤ 1) ∧ (∀ v, deg C₂ v ≤ 1) := by
          rcases hcomp with hP | hC
          · refine ⟨pathEdgesParity L 0, pathEdgesParity L 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro e he
              simp only [pathEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
              rcases he with ⟨i, hi, rfl⟩
              have hi' : i + 1 < L.length := by
                have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
              exact Finset.mem_filter.mpr ⟨hP.adj i hi', L[i]'(by omega),
                List.mem_toFinset.mpr (List.getElem_mem _), Sym2.mem_mk_left _ _⟩
            · intro e he
              simp only [pathEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
              rcases he with ⟨i, hi, rfl⟩
              have hi' : i + 1 < L.length := by
                have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
              exact Finset.mem_filter.mpr ⟨hP.adj i hi', L[i]'(by omega),
                List.mem_toFinset.mpr (List.getElem_mem _), Sym2.mem_mk_left _ _⟩
            · rw [Finset.disjoint_left]
              intro e he1 he2
              simp only [pathEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he1 he2
              rcases he1 with ⟨i, hi, rfl⟩
              rcases he2 with ⟨j, hj, heq⟩
              have hi0 : i % 2 = 0 := (Finset.mem_filter.mp hi).2
              have hj1 : j % 2 = 1 := (Finset.mem_filter.mp hj).2
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have := (List.Nodup.getElem_inj_iff hP.nodup).mp h1; omega
              · have := (List.Nodup.getElem_inj_iff hP.nodup).mp h1
                have := (List.Nodup.getElem_inj_iff hP.nodup).mp h2; omega
            · ext e
              simp only [Finset.mem_union]
              constructor
              · rintro (he | he)
                · simp only [pathEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
                  rcases he with ⟨i, hi, rfl⟩
                  have hi' : i + 1 < L.length := by
                    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
                  exact Finset.mem_filter.mpr ⟨hP.adj i hi', L[i]'(by omega),
                    List.mem_toFinset.mpr (List.getElem_mem _), Sym2.mem_mk_left _ _⟩
                · simp only [pathEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
                  rcases he with ⟨i, hi, rfl⟩
                  have hi' : i + 1 < L.length := by
                    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
                  exact Finset.mem_filter.mpr ⟨hP.adj i hi', L[i]'(by omega),
                    List.mem_toFinset.mpr (List.getElem_mem _), Sym2.mem_mk_left _ _⟩
              · intro he
                dsimp only [Ec, compEdges] at he
                rw [Finset.mem_filter] at he
                rcases he with ⟨heM, v, hvL, hve⟩
                induction e using Sym2.ind with
                | _ a b =>
                  rw [Sym2.mem_iff] at hve
                  have haL : a ∈ L := by
                    rcases hve with rfl | rfl
                    · exact List.mem_toFinset.mp hvL
                    · exact isPathList_closed hndM hM.1.2 hP (List.mem_toFinset.mp hvL) (by rwa [Sym2.eq_swap])
                  have hbL : b ∈ L := isPathList_closed hndM hM.1.2 hP haL heM
                  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haL
                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hbL
                  have hstep := isPathList_adj_idx hndM hM.1.2 hP hi hj heM
                  rcases hstep with rfl | rfl
                  · rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
                    · left
                      simp only [pathEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpar⟩, rfl⟩
                    · right
                      simp only [pathEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpar⟩, rfl⟩
                  · rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
                    · left
                      simp only [pathEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpar⟩, Sym2.eq_swap⟩
                    · right
                      simp only [pathEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpar⟩, Sym2.eq_swap⟩
            · intro v
              unfold deg incident
              rw [Finset.card_le_one]
              intro e₁ he₁ e₂ he₂
              rw [Finset.mem_filter] at he₁ he₂
              simp only [pathEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he₁ he₂
              rcases he₁ with ⟨⟨i, hi, rfl⟩, hv1⟩
              rcases he₂ with ⟨⟨j, hj, rfl⟩, hv2⟩
              have hi0 : i % 2 = 0 := (Finset.mem_filter.mp hi).2
              have hj0 : j % 2 = 0 := (Finset.mem_filter.mp hj).2
              rw [Sym2.mem_iff] at hv1 hv2
              have hij : i = j := by
                rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
                · have := (List.Nodup.getElem_inj_iff hP.nodup).mp (h1.symm.trans h2); omega
                · have := (List.Nodup.getElem_inj_iff hP.nodup).mp (h1.symm.trans h2); omega
                · have := (List.Nodup.getElem_inj_iff hP.nodup).mp (h1.symm.trans h2); omega
                · have := (List.Nodup.getElem_inj_iff hP.nodup).mp (h1.symm.trans h2); omega
              subst hij; rfl
            · intro v
              unfold deg incident
              rw [Finset.card_le_one]
              intro e₁ he₁ e₂ he₂
              rw [Finset.mem_filter] at he₁ he₂
              simp only [pathEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he₁ he₂
              rcases he₁ with ⟨⟨i, hi, rfl⟩, hv1⟩
              rcases he₂ with ⟨⟨j, hj, rfl⟩, hv2⟩
              have hi1 : i % 2 = 1 := (Finset.mem_filter.mp hi).2
              have hj1 : j % 2 = 1 := (Finset.mem_filter.mp hj).2
              rw [Sym2.mem_iff] at hv1 hv2
              have hij : i = j := by
                rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
                · have := (List.Nodup.getElem_inj_iff hP.nodup).mp (h1.symm.trans h2); omega
                · have := (List.Nodup.getElem_inj_iff hP.nodup).mp (h1.symm.trans h2); omega
                · have := (List.Nodup.getElem_inj_iff hP.nodup).mp (h1.symm.trans h2); omega
                · have := (List.Nodup.getElem_inj_iff hP.nodup).mp (h1.symm.trans h2); omega
              subst hij; rfl
          · -- Cycle case: `L.length` must be even since `¬ HasOddCycle M`.
            have hlen := hC.len_ge
            have hlen_pos : 0 < L.length := by omega
            have heven : L.length % 2 = 0 := by
              by_contra hodd
              have hodd' : Odd L.length := Nat.odd_iff.mpr (by omega)
              obtain ⟨p, hp, hplen, _⟩ := isCycleList_exists_cycle hndM hC
              exact hM.2 ⟨L[0]'hlen_pos, p, hp, by rwa [hplen]⟩
            refine ⟨cycleEdgesParity L hlen_pos 0, cycleEdgesParity L hlen_pos 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro e he
              simp only [cycleEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
              rcases he with ⟨i, hi, rfl⟩
              have hi' : i < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
              exact Finset.mem_filter.mpr ⟨hC.adj i hi', L[i]'hi',
                List.mem_toFinset.mpr (List.getElem_mem _), Sym2.mem_mk_left _ _⟩
            · intro e he
              simp only [cycleEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
              rcases he with ⟨i, hi, rfl⟩
              have hi' : i < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
              exact Finset.mem_filter.mpr ⟨hC.adj i hi', L[i]'hi',
                List.mem_toFinset.mpr (List.getElem_mem _), Sym2.mem_mk_left _ _⟩
            · rw [Finset.disjoint_left]
              intro e he1 he2
              simp only [cycleEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he1 he2
              rcases he1 with ⟨i, hi, rfl⟩
              rcases he2 with ⟨j, hj, heq⟩
              have hi_lt : i < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
              have hj_lt : j < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
              have hi0 : i % 2 = 0 := (Finset.mem_filter.mp hi).2
              have hj1 : j % 2 = 1 := (Finset.mem_filter.mp hj).2
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
              · have := (List.Nodup.getElem_inj_iff hC.nodup).mp h1; omega
              · have h1' := (List.Nodup.getElem_inj_iff hC.nodup).mp h1
                have h2' := (List.Nodup.getElem_inj_iff hC.nodup).mp h2
                -- `i = (j + 1) % L.length` and `(i + 1) % L.length = j`, impossible since `L.length ≥ 3`
                have : (j + 2) % L.length = j % L.length := by
                  calc (j + 2) % L.length = (j + 1 + 1) % L.length := by rfl
                    _ = ((j + 1) % L.length + 1) % L.length := by
                        rw [Nat.add_mod (j + 1), Nat.mod_eq_of_lt (by omega : 1 < L.length)]
                    _ = (i + 1) % L.length := by rw [h2']
                    _ = j := h1'.symm
                    _ = j % L.length := (Nat.mod_eq_of_lt hj_lt).symm
                by_cases hj2 : j + 2 < L.length
                · rw [Nat.mod_eq_of_lt hj2, Nat.mod_eq_of_lt hj_lt] at this; omega
                · have hsub : j + 2 - L.length < L.length := by omega
                  have hmod : (j + 2) % L.length = j + 2 - L.length := by
                    have hadd : j + 2 = (j + 2 - L.length) + L.length := by omega
                    conv_lhs => rw [hadd]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
                  rw [hmod, Nat.mod_eq_of_lt hj_lt] at this; omega
            · ext e
              simp only [Finset.mem_union]
              constructor
              · rintro (he | he)
                · simp only [cycleEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
                  rcases he with ⟨i, hi, rfl⟩
                  have hi' : i < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
                  exact Finset.mem_filter.mpr ⟨hC.adj i hi', L[i]'hi',
                    List.mem_toFinset.mpr (List.getElem_mem _), Sym2.mem_mk_left _ _⟩
                · simp only [cycleEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
                  rcases he with ⟨i, hi, rfl⟩
                  have hi' : i < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
                  exact Finset.mem_filter.mpr ⟨hC.adj i hi', L[i]'hi',
                    List.mem_toFinset.mpr (List.getElem_mem _), Sym2.mem_mk_left _ _⟩
              · intro he
                obtain ⟨i, hi, rfl⟩ := (isCycleList_mem_compEdges_iff hndM hM.1.2 hC e).mp he
                rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
                · left
                  simp only [cycleEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hpar⟩, rfl⟩
                · right
                  simp only [cycleEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hpar⟩, rfl⟩
            · intro v
              unfold deg incident
              rw [Finset.card_le_one]
              intro e₁ he₁ e₂ he₂
              rw [Finset.mem_filter] at he₁ he₂
              simp only [cycleEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he₁ he₂
              rcases he₁ with ⟨⟨i, hi, rfl⟩, hv1⟩
              rcases he₂ with ⟨⟨j, hj, rfl⟩, hv2⟩
              have hi_lt : i < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
              have hj_lt : j < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
              have hi0 : i % 2 = 0 := (Finset.mem_filter.mp hi).2
              have hj0 : j % 2 = 0 := (Finset.mem_filter.mp hj).2
              have hmod_par : ∀ x < L.length, x % 2 = 0 → ((x + 1) % L.length) % 2 = 1 := by
                intro x hx hx0
                by_cases hx1 : x + 1 < L.length
                · rw [Nat.mod_eq_of_lt hx1]; omega
                · omega
              rw [Sym2.mem_iff] at hv1 hv2
              have hij : i = j := by
                rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
                · exact (List.Nodup.getElem_inj_iff hC.nodup).mp (h1.symm.trans h2)
                · have hidx := (List.Nodup.getElem_inj_iff hC.nodup).mp (h1.symm.trans h2)
                  have := hmod_par j hj_lt hj0; omega
                · have hidx := (List.Nodup.getElem_inj_iff hC.nodup).mp (h1.symm.trans h2)
                  have := hmod_par i hi_lt hi0; omega
                · have hidx := (List.Nodup.getElem_inj_iff hC.nodup).mp (h1.symm.trans h2)
                  have hi1 : i + 1 < L.length := by omega
                  have hj1 : j + 1 < L.length := by omega
                  rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hidx; omega
              subst hij; rfl
            · intro v
              unfold deg incident
              rw [Finset.card_le_one]
              intro e₁ he₁ e₂ he₂
              rw [Finset.mem_filter] at he₁ he₂
              simp only [cycleEdgesParity, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he₁ he₂
              rcases he₁ with ⟨⟨i, hi, rfl⟩, hv1⟩
              rcases he₂ with ⟨⟨j, hj, rfl⟩, hv2⟩
              have hi_lt : i < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
              have hj_lt : j < L.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
              have hi1 : i % 2 = 1 := (Finset.mem_filter.mp hi).2
              have hj1 : j % 2 = 1 := (Finset.mem_filter.mp hj).2
              have hmod_par : ∀ x < L.length, x % 2 = 1 → ((x + 1) % L.length) % 2 = 0 := by
                intro x hx hx1
                by_cases hx' : x + 1 < L.length
                · rw [Nat.mod_eq_of_lt hx']; omega
                · have : x + 1 = L.length := by omega
                  rw [this, Nat.mod_self]
              rw [Sym2.mem_iff] at hv1 hv2
              have hij : i = j := by
                rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
                · exact (List.Nodup.getElem_inj_iff hC.nodup).mp (h1.symm.trans h2)
                · have hidx := (List.Nodup.getElem_inj_iff hC.nodup).mp (h1.symm.trans h2)
                  have := hmod_par j hj_lt hj1; omega
                · have hidx := (List.Nodup.getElem_inj_iff hC.nodup).mp (h1.symm.trans h2)
                  have := hmod_par i hi_lt hi1; omega
                · have hidx := (List.Nodup.getElem_inj_iff hC.nodup).mp (h1.symm.trans h2)
                  by_cases hi' : i + 1 < L.length <;> by_cases hj' : j + 1 < L.length
                  · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hidx; omega
                  · have : j + 1 = L.length := by omega
                    rw [Nat.mod_eq_of_lt hi', this, Nat.mod_self] at hidx; omega
                  · have : i + 1 = L.length := by omega
                    rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj'] at hidx; omega
                  · omega
              subst hij; rfl
        obtain ⟨C₁, C₂, hC₁Ec, hC₂Ec, hCdisj, hCunion, hC₁deg, hC₂deg⟩ := hsplit
        have hMrem_disj_Ec : Disjoint Mrem Ec := Finset.sdiff_disjoint
        have hM₁'_sub_Mrem : M₁' ⊆ Mrem := by rw [← hunion']; exact Finset.subset_union_left
        have hM₂'_sub_Mrem : M₂' ⊆ Mrem := by rw [← hunion']; exact Finset.subset_union_right
        -- No edge of `Ec` is incident to any vertex outside `L.toFinset`.
        have hEc_no_out : ∀ v ∉ L.toFinset, deg Ec v = 0 := by
          intro v hv
          rw [deg_eq_card_neighbors (noDiag_subset hEc_sub hndM), Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rw [mem_neighbors] at hw
          have hmem := Finset.mem_filter.mp hw.1
          rcases hmem.2 with ⟨x, hxL, hxe⟩
          rw [Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl
          · exact hv hxL
          · rcases hcomp with hP | hC
            · exact hv (List.mem_toFinset.mpr (isPathList_closed hndM hM.1.2 hP
                (List.mem_toFinset.mp hxL) (by rw [Sym2.eq_swap]; exact hmem.1)))
            · exact hv (List.mem_toFinset.mpr (isCycleList_closed hndM hM.1.2 hC
                (List.mem_toFinset.mp hxL) (by rw [Sym2.eq_swap]; exact hmem.1)))
        refine ⟨M₁' ∪ C₁, M₂' ∪ C₂, ?_, ?_, ?_, ?_⟩
        · refine ⟨Finset.union_subset hM₁'.1 ((hC₁Ec.trans hEc_sub).trans hM.1.1), fun v => ?_⟩
          by_cases hv : v ∈ L.toFinset
          · have h0 : deg M₁' v = 0 := Nat.eq_zero_of_le_zero ((deg_mono hM₁'_sub_Mrem v).trans (le_of_eq (hMrem_no_L v hv)))
            calc deg (M₁' ∪ C₁) v ≤ deg M₁' v + deg C₁ v := deg_union_le _ _ _
              _ ≤ 0 + 1 := Nat.add_le_add (le_of_eq h0) (hC₁deg v)
              _ = 1 := by omega
          · have h0 : deg C₁ v = 0 := Nat.eq_zero_of_le_zero ((deg_mono hC₁Ec v).trans (le_of_eq (hEc_no_out v hv)))
            calc deg (M₁' ∪ C₁) v ≤ deg M₁' v + deg C₁ v := deg_union_le _ _ _
              _ ≤ 1 + 0 := Nat.add_le_add (hM₁'.2 v) (le_of_eq h0)
              _ = 1 := by omega
        · refine ⟨Finset.union_subset hM₂'.1 ((hC₂Ec.trans hEc_sub).trans hM.1.1), fun v => ?_⟩
          by_cases hv : v ∈ L.toFinset
          · have h0 : deg M₂' v = 0 := Nat.eq_zero_of_le_zero ((deg_mono hM₂'_sub_Mrem v).trans (le_of_eq (hMrem_no_L v hv)))
            calc deg (M₂' ∪ C₂) v ≤ deg M₂' v + deg C₂ v := deg_union_le _ _ _
              _ ≤ 0 + 1 := Nat.add_le_add (le_of_eq h0) (hC₂deg v)
              _ = 1 := by omega
          · have h0 : deg C₂ v = 0 := Nat.eq_zero_of_le_zero ((deg_mono hC₂Ec v).trans (le_of_eq (hEc_no_out v hv)))
            calc deg (M₂' ∪ C₂) v ≤ deg M₂' v + deg C₂ v := deg_union_le _ _ _
              _ ≤ 1 + 0 := Nat.add_le_add (hM₂'.2 v) (le_of_eq h0)
              _ = 1 := by omega
        · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨hdisj', hMrem_disj_Ec.mono hM₁'_sub_Mrem hC₂Ec⟩,
                 ⟨hMrem_disj_Ec.symm.mono hC₁Ec hM₂'_sub_Mrem, hCdisj⟩⟩
        · calc (M₁' ∪ C₁) ∪ (M₂' ∪ C₂) = (M₁' ∪ M₂') ∪ (C₁ ∪ C₂) := by
                ext x; simp only [Finset.mem_union]; tauto
            _ = Mrem ∪ Ec := by rw [hunion', hCunion]
            _ = M := Finset.sdiff_union_of_subset hEc_sub
  · -- Backward direction: union of two disjoint matchings is a 2-ECS.
    rintro ⟨M₁, M₂, hM₁, hM₂, hdisj, rfl⟩
    refine ⟨⟨Finset.union_subset hM₁.1 hM₂.1, fun v => ?_⟩, ?_⟩
    · calc deg (M₁ ∪ M₂) v ≤ deg M₁ v + deg M₂ v := deg_union_le _ _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hM₁.2 v) (hM₂.2 v)
        _ = 2 := rfl
    · -- No odd cycle: along any cycle `p`, edges alternate between `M₁` and `M₂`.
      rintro ⟨v, p, hp, hodd⟩
      have hlen3 : 3 ≤ p.length := hp.three_le_length
      have hnd : NoDiag (M₁ ∪ M₂) := noDiag_of_subset_edgeFinset (Finset.union_subset hM₁.1 hM₂.1)
      have hedge : ∀ i < p.length, s(p.getVert i, p.getVert (i + 1)) ∈ M₁ ∪ M₂ := by
        intro i hi
        exact (toSimpleGraph_adj_iff hnd).mp (SimpleGraph.Walk.adj_getVert_succ p hi)
      -- Consecutive edges along `p` cannot both be in `M₁` nor both in `M₂`.
      have hconsec : ∀ i (hi : i + 1 < p.length),
          (s(p.getVert i, p.getVert (i + 1)) ∈ M₁ ↔ s(p.getVert (i + 1), p.getVert (i + 2)) ∉ M₁) := by
        intro i hi
        have he1 := hedge i (by omega)
        have he2 := hedge (i + 1) hi
        have hne_vert : p.getVert i ≠ p.getVert (i + 2) := by
          have hnd_tail : p.support.tail.Nodup := hp.support_nodup
          have hsupp_len : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
          have hget_tail : ∀ j (hj : j < p.length), p.support.tail[j]'(by rw [List.length_tail, hsupp_len]; omega) = p.getVert (j + 1) := by
            intro j hj
            rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
          intro heq
          by_cases hi0 : i = 0
          · subst hi0
            have h0 : p.getVert 0 = p.getVert p.length := by
              rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
            rw [h0] at heq
            have h1 := hget_tail (p.length - 1) (by omega)
            have h2 := hget_tail 1 (by omega)
            have hidx : p.length - 1 + 1 = p.length := by omega
            rw [hidx] at h1
            have heq' : p.support.tail[p.length - 1]'(by rw [List.length_tail, hsupp_len]; omega) =
                p.support.tail[1]'(by rw [List.length_tail, hsupp_len]; omega) := by
              rw [h1, h2]; exact heq
            have := (List.Nodup.getElem_inj_iff hnd_tail).mp heq'
            omega
          · have h1 := hget_tail (i - 1) (by omega)
            have h2 := hget_tail (i + 1) (by omega)
            have hidx1 : i - 1 + 1 = i := by omega
            rw [hidx1] at h1
            have heq' : p.support.tail[i - 1]'(by rw [List.length_tail, hsupp_len]; omega) =
                p.support.tail[i + 1]'(by rw [List.length_tail, hsupp_len]; omega) := by
              rw [h1, h2]; exact heq
            have := (List.Nodup.getElem_inj_iff hnd_tail).mp heq'
            omega
        have hne_edge : s(p.getVert i, p.getVert (i + 1)) ≠ s(p.getVert (i + 1), p.getVert (i + 2)) := by
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact hne_vert (h1.trans h2)
          · exact hne_vert h1
        have hnot_both_M1 : ¬ (s(p.getVert i, p.getVert (i + 1)) ∈ M₁ ∧
                               s(p.getVert (i + 1), p.getVert (i + 2)) ∈ M₁) := by
          rintro ⟨h1, h2⟩
          have hsub : ({s(p.getVert i, p.getVert (i + 1)), s(p.getVert (i + 1), p.getVert (i + 2))} : Finset (Sym2 V)) ⊆
              incident M₁ (p.getVert (i + 1)) := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact mem_incident.mpr ⟨h1, Sym2.mem_mk_right _ _⟩
            · exact mem_incident.mpr ⟨h2, Sym2.mem_mk_left _ _⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hne_edge] at hcard
          have := hM₁.2 (p.getVert (i + 1))
          unfold deg at this
          omega
        have hnot_both_M2 : ¬ (s(p.getVert i, p.getVert (i + 1)) ∈ M₂ ∧
                               s(p.getVert (i + 1), p.getVert (i + 2)) ∈ M₂) := by
          rintro ⟨h1, h2⟩
          have hsub : ({s(p.getVert i, p.getVert (i + 1)), s(p.getVert (i + 1), p.getVert (i + 2))} : Finset (Sym2 V)) ⊆
              incident M₂ (p.getVert (i + 1)) := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · exact mem_incident.mpr ⟨h1, Sym2.mem_mk_right _ _⟩
            · exact mem_incident.mpr ⟨h2, Sym2.mem_mk_left _ _⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_pair hne_edge] at hcard
          have := hM₂.2 (p.getVert (i + 1))
          unfold deg at this
          omega
        rw [Finset.mem_union] at he1 he2
        constructor
        · intro h1 h2; exact hnot_both_M1 ⟨h1, h2⟩
        · intro h2
          rcases he2 with h2' | h2'
          · exact False.elim (h2 h2')
          · rcases he1 with h1' | h1'
            · exact h1'
            · exact False.elim (hnot_both_M2 ⟨h1', h2'⟩)
      -- By induction on `i`, parity of `i` determines membership in `M₁`.
      have halt : ∀ i (hi : i < p.length),
          (s(p.getVert i, p.getVert (i + 1)) ∈ M₁ ↔
            (if i % 2 = 0 then s(p.getVert 0, p.getVert 1) ∈ M₁
             else s(p.getVert 0, p.getVert 1) ∉ M₁)) := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have h1 := hconsec k hk
          have h2 := ih (by omega)
          rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
          · have hk' : (k + 1) % 2 = 1 := by omega
            simp only [hk0, ↓reduceIte] at h2
            simp only [hk', one_ne_zero, ↓reduceIte]
            tauto
          · have hk' : (k + 1) % 2 = 0 := by omega
            simp only [hk1, one_ne_zero, ↓reduceIte] at h2
            simp only [hk', ↓reduceIte]
            tauto
      -- Since `p.length` is odd, `(p.length - 1) % 2 = 0`, so the first and last edges are in the same matching!
      have hlast_par : (p.length - 1) % 2 = 0 := by
        obtain ⟨k, hk⟩ := hodd; omega
      have hsame := halt (p.length - 1) (by omega)
      simp only [hlast_par, ↓reduceIte] at hsame
      -- Both `e_first = s(v, p.getVert 1)` and `e_last = s(p.getVert (p.length - 1), v)` are incident to `v`, and distinct!
      have he_first : s(p.getVert 0, p.getVert 1) = s(v, p.getVert 1) := by
        rw [SimpleGraph.Walk.getVert_zero]
      have he_last : s(p.getVert (p.length - 1), p.getVert (p.length - 1 + 1)) =
          s(p.getVert (p.length - 1), v) := by
        have : p.length - 1 + 1 = p.length := by omega
        rw [this, SimpleGraph.Walk.getVert_length]
      have hne_fl : p.getVert 1 ≠ p.getVert (p.length - 1) :=
        (cycle_two_distinct_neighbors hp).2.2.1
      have hne_e : s(v, p.getVert 1) ≠ s(p.getVert (p.length - 1), v) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨_, h2⟩
        · exact hne_fl (h2.trans h1)
        · exact hne_fl h2
      rw [he_first, he_last] at hsame
      have he1 := hedge 0 (by omega)
      have he2 := hedge (p.length - 1) (by omega)
      rw [he_first, Finset.mem_union] at he1
      rw [he_last, Finset.mem_union] at he2
      by_cases h1 : s(v, p.getVert 1) ∈ M₁
      · have h2 : s(p.getVert (p.length - 1), v) ∈ M₁ := hsame.mpr h1
        have hsub : ({s(v, p.getVert 1), s(p.getVert (p.length - 1), v)} : Finset (Sym2 V)) ⊆ incident M₁ v := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact mem_incident.mpr ⟨h1, Sym2.mem_mk_left _ _⟩
          · exact mem_incident.mpr ⟨h2, Sym2.mem_mk_right _ _⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hne_e] at hcard
        have := hM₁.2 v; unfold deg at this; omega
      · have h2not : s(p.getVert (p.length - 1), v) ∉ M₁ := fun h => h1 (hsame.mp h)
        have h1' : s(v, p.getVert 1) ∈ M₂ := he1.resolve_left h1
        have h2' : s(p.getVert (p.length - 1), v) ∈ M₂ := he2.resolve_left h2not
        have hsub : ({s(v, p.getVert 1), s(p.getVert (p.length - 1), v)} : Finset (Sym2 V)) ⊆ incident M₂ v := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact mem_incident.mpr ⟨h1', Sym2.mem_mk_left _ _⟩
          · exact mem_incident.mpr ⟨h2', Sym2.mem_mk_right _ _⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hne_e] at hcard
        have := hM₂.2 v; unfold deg at this; omega

/-! ### Phase 2: Breaking Odd Cycles (`breakOddCycles`) -/

/-- Edge `e` lies on some odd cycle of `M`. -/
def InOddCycle (M : Finset (Sym2 V)) (e : Sym2 V) : Prop :=
  ∃ (v : V) (p : (toSimpleGraph M).Walk v v), p.IsCycle ∧ Odd p.length ∧ e ∈ p.edges

lemma inOddCycle_mono {M₁ M₂ : Finset (Sym2 V)} (hsub : M₁ ⊆ M₂) {e : Sym2 V}
    (h : InOddCycle M₁ e) : InOddCycle M₂ e := by
  rcases h with ⟨v, p, hp, hodd, he⟩
  refine ⟨v, p.mapLe (toSimpleGraph_mono hsub), hp.mapLe _, by simpa using hodd, ?_⟩
  rw [SimpleGraph.Walk.edges_map]
  have hid : Sym2.map (SimpleGraph.Hom.ofLE (toSimpleGraph_mono hsub)) = id := Sym2.map_id'
  simpa [hid] using List.mem_map_of_mem (f := Sym2.map (SimpleGraph.Hom.ofLE (toSimpleGraph_mono hsub))) he

lemma hasOddCycle_iff_exists_inOddCycle {M : Finset (Sym2 V)} (hM : NoDiag M) :
    HasOddCycle M ↔ ∃ e ∈ M, InOddCycle M e := by
  constructor
  · rintro ⟨v, p, hp, hodd⟩
    cases p with
    | nil => exact False.elim (hp.ne_nil rfl)
    | cons hadj p' =>
      refine ⟨s(v, _), ((toSimpleGraph_adj_iff hM).mp hadj), v, SimpleGraph.Walk.cons hadj p', hp, hodd, ?_⟩
      simp
  · rintro ⟨_, _, v, p, hp, hodd, _⟩
    exact ⟨v, p, hp, hodd⟩

/-- Phase 2: repeatedly delete one edge from an odd cycle until no odd cycles remain. -/
noncomputable def breakOddCycles (M : Finset (Sym2 V)) : Finset (Sym2 V) :=
  by
    classical
    exact if h : ∃ e ∈ M, InOddCycle M e then
      breakOddCycles (M.erase h.choose)
    else
      M
termination_by M.card
decreasing_by
  exact Finset.card_erase_lt_of_mem h.choose_spec.1

lemma breakOddCycles_subset (M : Finset (Sym2 V)) : breakOddCycles M ⊆ M := by
  induction hcard : M.card using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    unfold breakOddCycles
    split_ifs with h
    · have hlt : (M.erase h.choose).card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem h.choose_spec.1
      exact (ih _ hlt _ rfl).trans (Finset.erase_subset _ M)
    · exact Finset.Subset.refl M

lemma breakOddCycles_not_hasOddCycle {M : Finset (Sym2 V)} (hM : NoDiag M) :
    ¬ HasOddCycle (breakOddCycles M) := by
  induction hcard : M.card using Nat.strong_induction_on generalizing M with
  | ind n ih =>
    unfold breakOddCycles
    split_ifs with h
    · have hlt : (M.erase h.choose).card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem h.choose_spec.1
      exact ih _ hlt (noDiag_subset (Finset.erase_subset _ M) hM) rfl
    · rw [hasOddCycle_iff_exists_inOddCycle hM]
      exact h

theorem breakOddCycles_isTwoECS {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : IsTwoMatching G M) :
    IsTwoECS G (breakOddCycles M) := by
  have hsub := breakOddCycles_subset M
  exact ⟨⟨hsub.trans hM.1, fun v => (deg_mono hsub v).trans (hM.2 v)⟩,
    breakOddCycles_not_hasOddCycle (noDiag_of_subset_edgeFinset hM.1)⟩

/-- Number of edges in `M` that belong to an odd cycle of `M`. -/
private noncomputable def oddEdgeCount (M : Finset (Sym2 V)) : ℕ := by
  classical
  exact (M.filter (InOddCycle M)).card

/-- Key potential bound for Phase 2: deleting one edge from an odd cycle of length `≥ 2 * L + 1`
destroys at least `2 * L + 1` odd-cycle edges! -/
theorem breakOddCycles_card_bound {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) :
    2 * L * M.card ≤ (2 * L + 1) * (breakOddCycles M).card := by
  classical
  -- Prove the stronger invariant: `(2 * L + 1) * (M.card - (breakOddCycles M).card) ≤ oddEdgeCount M`.
  have hinv : ∀ n (M : Finset (Sym2 V)), M.card = n → IsCFreeTwoMatching L G M →
      (2 * L + 1) * (M.card - (breakOddCycles M).card) ≤ oddEdgeCount M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro M hcard hCF
      unfold breakOddCycles
      split_ifs with h
      · let e := h.choose
        have heM : e ∈ M := h.choose_spec.1
        have heOdd : InOddCycle M e := h.choose_spec.2
        have hndM : NoDiag M := noDiag_of_subset_edgeFinset hCF.1.1
        -- `M' = M.erase e` is still `C`-free!
        let M' := M.erase e
        have hM'sub : M' ⊆ M := Finset.erase_subset e M
        have hCF' : IsCFreeTwoMatching L G M' := by
          refine ⟨⟨hM'sub.trans hCF.1.1, fun v => (deg_mono hM'sub v).trans (hCF.1.2 v)⟩, ?_⟩
          rintro ⟨v, p, hp, hodd, hlen⟩
          exact hCF.2 ⟨v, p.mapLe (toSimpleGraph_mono hM'sub), hp.mapLe _, by simpa using hodd, by simpa using hlen⟩
        -- Classify the component of `e` in `M`: it must be an odd cycle of length `≥ 2 * L + 1`.
        rcases heOdd with ⟨v₀, p₀, hp₀, hodd₀, he_p₀⟩
        obtain ⟨C, hv₀C, hcomp⟩ := twoMatching_component_classify hndM hCF.1.2 v₀
        have hC : IsCycleList M C := by
          rcases hcomp with hP | hC
          · exact False.elim (pathList_no_cycle hndM hCF.1.2 hP hv₀C p₀ hp₀)
          · exact hC
        have hlen_eq : p₀.length = C.length := cycleList_cycle_length hndM hCF.1.2 hC hv₀C p₀ hp₀
        have hC_odd : Odd C.length := by rwa [← hlen_eq]
        have hC_ge : 2 * L + 1 ≤ C.length := by
          by_contra hlt
          have hle : C.length ≤ 2 * L - 1 := by
            obtain ⟨k, hk⟩ := hC_odd; omega
          exact hCF.2 ⟨v₀, p₀, hp₀, hodd₀, by omega⟩
        -- `e ∈ compEdges M C.toFinset`
        have he_in_C : e ∈ compEdges M C.toFinset := by
          have hex_ab : ∃ a b, e = s(a, b) := by
            induction e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
          obtain ⟨a, b, hab⟩ := hex_ab
          have hmem_supp : a ∈ p₀.support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges p₀ (by rwa [← hab])
          have haC : a ∈ C :=
            walk_support_subset_of_closed hndM
              (fun u w hu huw => isCycleList_closed hndM hCF.1.2 hC hu huw) p₀ hv₀C a hmem_supp
          exact Finset.mem_filter.mpr ⟨heM, a, List.mem_toFinset.mpr haC, by rw [hab]; exact Sym2.mem_mk_left a b⟩
        -- Every edge of `compEdges M C.toFinset` is in `M.filter (InOddCycle M)`.
        have hEc_in_odd : compEdges M C.toFinset ⊆ M.filter (InOddCycle M) := by
          obtain ⟨q, hq, hqlen, hqedges⟩ := isCycleList_exists_cycle hndM hC
          intro e' he'
          obtain ⟨i, hi, rfl⟩ := (isCycleList_mem_compEdges_iff hndM hCF.1.2 hC e').mp he'
          exact Finset.mem_filter.mpr ⟨hC.adj i hi, _, q, hq, by rwa [hqlen], hqedges i hi⟩
        -- In `M' = M.erase e`, `C` becomes a path, so NO edge of `compEdges M C.toFinset` is in `M'.filter (InOddCycle M')`.
        obtain ⟨C', hC'fin, hP'⟩ := isCycleList_erase_edge_isPathList hndM hCF.1.2 hC he_in_C
        have hdisj_odd : Disjoint (M'.filter (InOddCycle M')) (compEdges M C.toFinset) := by
          rw [Finset.disjoint_left]
          intro e' he1 he2
          rw [Finset.mem_filter] at he1
          rcases he1.2 with ⟨v₁, p₁, hp₁, _, he'p₁⟩
          obtain ⟨i, hi, rfl⟩ := (isCycleList_mem_compEdges_iff hndM hCF.1.2 hC e').mp he2
          have hv_mem : C[i]'hi ∈ p₁.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p₁ he'p₁
          have hv_C' : C[i]'hi ∈ C' := by
            rw [← List.mem_toFinset, hC'fin, List.mem_toFinset]
            exact List.getElem_mem hi
          exact pathList_no_cycle (noDiag_subset hM'sub hndM) hCF'.1.2 hP' hv_C'
            (p₁.rotate (C[i]'hi) hv_mem) (hp₁.rotate hv_mem)
        -- And `M'.filter (InOddCycle M') ⊆ M.filter (InOddCycle M)`.
        have hsub_odd : M'.filter (InOddCycle M') ⊆ M.filter (InOddCycle M) := by
          intro e' he'
          rw [Finset.mem_filter] at he' ⊢
          exact ⟨hM'sub he'.1, inOddCycle_mono hM'sub he'.2⟩
        -- Therefore `oddEdgeCount M' + C.length ≤ oddEdgeCount M`!
        have hodd_drop : oddEdgeCount M' + (2 * L + 1) ≤ oddEdgeCount M := by
          unfold oddEdgeCount
          have hcard_union : (M'.filter (InOddCycle M') ∪ compEdges M C.toFinset).card ≤
              (M.filter (InOddCycle M)).card :=
            Finset.card_le_card (Finset.union_subset hsub_odd hEc_in_odd)
          rw [Finset.card_union_of_disjoint hdisj_odd, isCycleList_compEdges_card hndM hCF.1.2 hC] at hcard_union
          omega
        -- Apply IH to `M'`.
        have hM'lt : M'.card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem heM
        have hih := ih M'.card hM'lt M' rfl hCF'
        have hcard_sub : M'.card + 1 = M.card := Finset.card_erase_add_one heM
        have hle_M' : (breakOddCycles M').card ≤ M'.card := Finset.card_le_card (breakOddCycles_subset M')
        have hstep : M.card - (breakOddCycles M').card = (M'.card - (breakOddCycles M').card) + 1 := by omega
        rw [hstep, mul_add, mul_one]
        omega
      · simp
  have h1 := hinv M.card M rfl hM
  have h2 : oddEdgeCount M ≤ M.card := Finset.card_le_card (Finset.filter_subset _ M)
  have h3 : (breakOddCycles M).card ≤ M.card := Finset.card_le_card (breakOddCycles_subset M)
  have h4 : (2 * L + 1) * (M.card - (breakOddCycles M).card) ≤ M.card := h1.trans h2
  have h5 : (2 * L + 1) * M.card = (2 * L + 1) * (M.card - (breakOddCycles M).card) +
      (2 * L + 1) * (breakOddCycles M).card := by
    rw [← mul_add, Nat.sub_add_cancel h3]
  have h6 : (2 * L + 1) * M.card = 2 * L * M.card + M.card := by
    rw [add_mul, one_mul]
  linarith

end Components

end TwoECS
