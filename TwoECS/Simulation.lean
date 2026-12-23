import TwoECS.LocalExchanges

set_option linter.unusedSectionVars false

/-!
# Virtual Simulation, Simultaneous Exchange, Backward Step, and Local-Opt Bound

This file proves:
1. `simultaneous_exchange`: applying pairwise `2 * (L + 3)`-separated `GoodExchange`s
   simultaneously preserves `C`-free 2-matching validity and `|M|`, while increasing
   `|M ∩ O|` by at least `|U|`.
2. `backward_step`: any improving swap of size `≤ k` on `M'` lifts back to an improving
   swap of size `≤ 9 * k` on `M`.
3. `local_opt_bound`: for any `1 ≤ L` and `1 ≤ q`, any `C`-free 2-matching `M₀` with no
   improving swap of size `≤ 3 * 9 ^ (2 * q * 5 ^ (2 * (L + 3)))` satisfies
   `9 * q * O.card ≤ 10 * q * M₀.card + 5 * O.card`.
-/

namespace TwoECS

section Simulation

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `M` admits an improving swap `F ⊆ G.edgeFinset` of size `≤ k` producing a `C`-free 2-matching. -/
def HasImprovingSwapOfSize (L : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V),
    F ⊆ G.edgeFinset ∧ F.card ≤ k ∧ IsCFreeTwoMatching L G (symmDiff M F) ∧ M.card < (symmDiff M F).card

lemma hasImprovingSwapOfSize_mono {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : HasImprovingSwapOfSize L G M k₁) : HasImprovingSwapOfSize L G M k₂ := by
  rcases h with ⟨F, hFG, hFcard, hCF, hlt⟩
  exact ⟨F, hFG, hFcard.trans hle, hCF, hlt⟩

/-- Helper: if `U` is pairwise `2 * (L + 3)`-separated in `H` and each `S u` has all endpoints
in `ball H u 4` (with `1 ≤ L`), then the `S u` are pairwise vertex-disjoint (hence edge-disjoint). -/
lemma separated_exchanges_disjoint {H : Finset (Sym2 V)} (hH : NoDiag H) {L : ℕ} (hL : 1 ≤ L)
    {U : Finset V} {S : V → Finset (Sym2 V)}
    (hsep : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → u₂ ∉ ball H u₁ (2 * (L + 3)))
    (hball : ∀ u ∈ U, ∀ e ∈ S u, ∀ x ∈ e, x ∈ ball H u 4) :
    (∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → Disjoint (ball H u₁ (L + 3)) (ball H u₂ (L + 3))) ∧
    (U : Set V).PairwiseDisjoint S := by
  have hdisj_balls : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ →
      Disjoint (ball H u₁ (L + 3)) (ball H u₂ (L + 3)) := by
    intro u₁ hu₁ u₂ hu₂ hne
    apply disjoint_balls_of_not_mem hH
    have heq : (L + 3) + (L + 3) = 2 * (L + 3) := by omega
    rw [heq]
    exact hsep u₁ hu₁ u₂ hu₂ hne
  refine ⟨hdisj_balls, ?_⟩
  intro u₁ hu₁ u₂ hu₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he1 he2
  obtain ⟨x, hx⟩ : ∃ x, x ∈ e := by
    induction e using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  have hx1 : x ∈ ball H u₁ (L + 3) := ball_mono H u₁ (by omega) (hball u₁ hu₁ e he1 x hx)
  have hx2 : x ∈ ball H u₂ (L + 3) := ball_mono H u₂ (by omega) (hball u₂ hu₂ e he2 x hx)
  exact Finset.disjoint_left.mp (hdisj_balls u₁ hu₁ u₂ hu₂ hne) hx1 hx2

/-- **Simultaneous Exchange Lemma**: Applying pairwise `2 * (L + 3)`-separated `GoodExchange`s
simultaneously yields a `C`-free 2-matching `M' ⊆ M ∪ O` with `M'.card = M.card` and
`(M ∩ O).card + U.card ≤ (M' ∩ O).card`. -/
theorem simultaneous_exchange {L : ℕ} (hL : 1 ≤ L) {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    {U : Finset V} {S : V → Finset (Sym2 V)}
    (hgood : ∀ u ∈ U, GoodExchange L G M O u (S u))
    (hsep : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → u₂ ∉ ball (M ∪ O) u₁ (2 * (L + 3))) :
    let M' := symmDiff M (U.biUnion S)
    M' ⊆ M ∪ O ∧
    IsCFreeTwoMatching L G M' ∧
    M'.card = M.card ∧
    (M ∩ O).card + U.card ≤ (M' ∩ O).card := by
  intro M'
  let H := M ∪ O
  have hHG : H ⊆ G.edgeFinset := Finset.union_subset hM.1.1 hO.1.1
  have hndH : NoDiag H := noDiag_of_subset_edgeFinset hHG
  obtain ⟨hdisj_balls, hdisj_S⟩ :=
    separated_exchanges_disjoint hndH hL hsep (fun u hu => (hgood u hu).2.2.1)
  have hbi_sub_H : U.biUnion S ⊆ H := by
    intro e he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨u, hu, heu⟩
    exact (hgood u hu).1 heu
  have hM'_sub_H : M' ⊆ H := symmDiff_subset_of_subset Finset.subset_union_left hbi_sub_H
  have hM'_sub_G : M' ⊆ G.edgeFinset := hM'_sub_H.trans hHG
  have hndM' : NoDiag M' := noDiag_of_subset_edgeFinset hM'_sub_G
  refine ⟨hM'_sub_H, ?_, ?_, ?_⟩
  · -- `IsCFreeTwoMatching L G M'`
    refine ⟨⟨hM'_sub_G, fun v => ?_⟩, ?_⟩
    · -- Degree bound: at most one `u ∈ U` has an edge of `S u` incident to `v`.
      by_cases hex : ∃ u ∈ U, ∃ e ∈ S u, v ∈ e
      · obtain ⟨u₀, hu₀, e₀, he₀, hve₀⟩ := hex
        have hv_ball : v ∈ ball H u₀ (L + 3) :=
          ball_mono H u₀ (by omega) ((hgood u₀ hu₀).2.2.1 e₀ he₀ v hve₀)
        -- For every other `u ≠ u₀` in `U`, no edge of `S u` is incident to `v`.
        have hinc_eq : incident M' v = incident (symmDiff M (S u₀)) v := by
          ext e
          simp only [mem_incident, M', Finset.mem_symmDiff, Finset.mem_biUnion]
          constructor
          · rintro ⟨⟨hm, hnot⟩ | ⟨⟨u, hu, heu⟩, hnotM⟩, hve⟩
            · exact ⟨Or.inl ⟨hm, fun h => hnot ⟨u₀, hu₀, h⟩⟩, hve⟩
            · have hu_eq : u = u₀ := by
                by_contra hne
                have hv_u : v ∈ ball H u (L + 3) :=
                  ball_mono H u (by omega) ((hgood u hu).2.2.1 e heu v hve)
                exact Finset.disjoint_left.mp (hdisj_balls u hu u₀ hu₀ hne) hv_u hv_ball
              subst hu_eq
              exact ⟨Or.inr ⟨heu, hnotM⟩, hve⟩
          · rintro ⟨⟨hm, hnot⟩ | ⟨heu₀, hnotM⟩, hve⟩
            · refine ⟨Or.inl ⟨hm, ?_⟩, hve⟩
              rintro ⟨u, hu, heu⟩
              have hu_eq : u = u₀ := by
                by_contra hne
                have hv_u : v ∈ ball H u (L + 3) :=
                  ball_mono H u (by omega) ((hgood u hu).2.2.1 e heu v hve)
                exact Finset.disjoint_left.mp (hdisj_balls u hu u₀ hu₀ hne) hv_u hv_ball
              subst hu_eq
              exact hnot heu
            · exact ⟨Or.inr ⟨⟨u₀, hu₀, heu₀⟩, hnotM⟩, hve⟩
        unfold deg
        rw [hinc_eq]
        exact (hgood u₀ hu₀).2.2.2.1.1.2 v
      · push Not at hex
        have hdisj_v : ∀ e ∈ U.biUnion S, v ∉ e := by
          intro e he
          rw [Finset.mem_biUnion] at he
          rcases he with ⟨u, hu, heu⟩
          exact hex u hu e heu
        rw [deg_symmDiff_eq_of_disjoint_incident hdisj_v]
        exact hM.1.2 v
    · -- No short odd cycle in `M'`!
      rintro ⟨v, p, hp, hodd, hlen⟩
      -- Case 1: `p` uses some edge `e₀ ∈ S u₀` for some `u₀ ∈ U`.
      by_cases hex : ∃ u₀ ∈ U, ∃ e₀ ∈ S u₀, e₀ ∈ p.edges
      · obtain ⟨u₀, hu₀, e₀, he₀, he₀_p⟩ := hex
        -- Pick an endpoint `v₀ ∈ e₀`: `v₀ ∈ p.support` and `v₀ ∈ ball H u₀ 4`.
        have hex_v₀ : ∃ v₀, v₀ ∈ e₀ ∧ v₀ ∈ p.support := by
          have : ∃ a b, e₀ = s(a, b) := by
            induction e₀ using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
          obtain ⟨a, b, hab⟩ := this
          exact ⟨a, by rw [hab]; exact Sym2.mem_mk_left a b,
            SimpleGraph.Walk.fst_mem_support_of_mem_edges p (by rwa [← hab])⟩
        obtain ⟨v₀, hv₀_e₀, hv₀_supp⟩ := hex_v₀
        have hv₀_ball : v₀ ∈ ball H u₀ 4 := (hgood u₀ hu₀).2.2.1 e₀ he₀ v₀ hv₀_e₀
        let q := p.rotate v₀ hv₀_supp
        have hq : q.IsCycle := hp.rotate hv₀_supp
        have hq_len : q.length = p.length := SimpleGraph.Walk.length_rotate p v₀ hv₀_supp
        -- By `cycle_vertices_in_ball`, every vertex of `q.support` lies in `ball H u₀ (L + 3)`!
        have hq_in_ball : ∀ x ∈ q.support, x ∈ ball H u₀ (L + 3) :=
          cycle_vertices_in_ball hndH hM'_sub_H hL hv₀_ball q (by omega)
        -- Therefore NO edge of `q` can belong to `S u` for `u ≠ u₀`, so every edge of `q` is in `symmDiff M (S u₀)`!
        have htransfer : ∀ {a b : V} (w : (toSimpleGraph M').Walk a b),
            (∀ x ∈ w.support, x ∈ ball H u₀ (L + 3)) →
            ∃ w' : (toSimpleGraph (symmDiff M (S u₀))).Walk a b,
              w'.length = w.length ∧ w'.support = w.support ∧ w'.edges = w.edges := by
          intro a b w
          induction w with
          | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
          | cons hadj w' ih =>
            rename_i x y z
            intro hw
            have hx : x ∈ ball H u₀ (L + 3) := hw x (by simp)
            have hadj_u0 : (toSimpleGraph (symmDiff M (S u₀))).Adj x y := by
              have hnd0 : NoDiag (symmDiff M (S u₀)) :=
                noDiag_of_subset_edgeFinset (hgood u₀ hu₀).2.2.2.1.1.1
              rw [toSimpleGraph_adj_iff hnd0, Finset.mem_symmDiff]
              have hm' := (toSimpleGraph_adj_iff hndM').mp hadj
              rw [Finset.mem_symmDiff, Finset.mem_biUnion] at hm'
              rcases hm' with ⟨hm, hnot⟩ | ⟨⟨u, hu, heu⟩, hnotM⟩
              · exact Or.inl ⟨hm, fun h => hnot ⟨u₀, hu₀, h⟩⟩
              · have hu_eq : u = u₀ := by
                  by_contra hne
                  have hx_u : x ∈ ball H u (L + 3) :=
                    ball_mono H u (by omega) ((hgood u hu).2.2.1 _ heu x (Sym2.mem_mk_left x y))
                  exact Finset.disjoint_left.mp (hdisj_balls u hu u₀ hu₀ hne) hx_u hx
                subst hu_eq
                exact Or.inr ⟨heu, hnotM⟩
            obtain ⟨r, hrlen, hrsupp, hredges⟩ := ih (fun t ht => hw t (by simp [ht]))
            exact ⟨SimpleGraph.Walk.cons hadj_u0 r, by simp [hrlen], by simp [hrsupp], by simp [hredges]⟩
        obtain ⟨r, hrlen, hrsupp, hredges⟩ := htransfer q hq_in_ball
        have hr_cyc : r.IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def]
          refine ⟨⟨by rw [hredges]; exact hq.edges_nodup⟩, ?_, ?_⟩
          · intro hnil; rw [hnil] at hrlen; have := hq.three_le_length; simp at hrlen; omega
          · rw [hrsupp]; exact hq.support_nodup
        exact (hgood u₀ hu₀).2.2.2.1.2 ⟨v₀, r, hr_cyc, by rwa [hrlen, hq_len], by omega⟩
      · -- Case 2: `p` uses NO edge from `U.biUnion S`, so every edge of `p` is in `M`!
        push Not at hex
        have htransfer : ∀ {a b : V} (w : (toSimpleGraph M').Walk a b),
            (∀ u ∈ U, ∀ e ∈ S u, e ∉ w.edges) →
            ∃ w' : (toSimpleGraph M).Walk a b,
              w'.length = w.length ∧ w'.support = w.support ∧ w'.edges = w.edges := by
          intro a b w
          induction w with
          | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
          | cons hadj w' ih =>
            rename_i x y z
            intro hw
            have hadjM : (toSimpleGraph M).Adj x y := by
              rw [toSimpleGraph_adj_iff (noDiag_of_subset_edgeFinset hM.1.1)]
              have hm' := (toSimpleGraph_adj_iff hndM').mp hadj
              rw [Finset.mem_symmDiff, Finset.mem_biUnion] at hm'
              rcases hm' with ⟨hm, _⟩ | ⟨⟨u, hu, heu⟩, _⟩
              · exact hm
              · exact False.elim (hw u hu s(x, y) heu (by simp))
            obtain ⟨r, hrlen, hrsupp, hredges⟩ :=
              ih (fun u hu e heu hmem => hw u hu e heu (by simp [hmem]))
            exact ⟨SimpleGraph.Walk.cons hadjM r, by simp [hrlen], by simp [hrsupp], by simp [hredges]⟩
        obtain ⟨r, hrlen, hrsupp, hredges⟩ := htransfer p hex
        have hr_cyc : r.IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def]
          refine ⟨⟨by rw [hredges]; exact hp.edges_nodup⟩, ?_, ?_⟩
          · intro hnil; rw [hnil] at hrlen; have := hp.three_le_length; simp at hrlen; omega
          · rw [hrsupp]; exact hp.support_nodup
        exact hM.2 ⟨v, r, hr_cyc, by rwa [hrlen], by omega⟩
  · exact card_symmDiff_biUnion_eq M U S hdisj_S (fun u hu => (hgood u hu).2.2.2.2.1)
  · exact card_symmDiff_biUnion_inter_ge M O U S hdisj_S (fun u hu => (hgood u hu).2.2.2.2.2)

/-- **Backward Step Lemma**: Under the setup of `simultaneous_exchange`, if `M'` admits an
improving swap of size `≤ k`, then `M` admits an improving swap of size `≤ 9 * k`. -/
theorem backward_step {L : ℕ} (hL : 1 ≤ L) {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    {U : Finset V} {S : V → Finset (Sym2 V)}
    (hgood : ∀ u ∈ U, GoodExchange L G M O u (S u))
    (hsep : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → u₂ ∉ ball (M ∪ O) u₁ (2 * (L + 3)))
    {k : ℕ} (himp : HasImprovingSwapOfSize L G (symmDiff M (U.biUnion S)) k) :
    HasImprovingSwapOfSize L G M (9 * k) := by
  let H := M ∪ O
  have hHG : H ⊆ G.edgeFinset := Finset.union_subset hM.1.1 hO.1.1
  have hndH : NoDiag H := noDiag_of_subset_edgeFinset hHG
  obtain ⟨hdisj_balls, hdisj_S⟩ :=
    separated_exchanges_disjoint hndH hL hsep (fun u hu => (hgood u hu).2.2.1)
  let M' := symmDiff M (U.biUnion S)
  have hsim := simultaneous_exchange hL hM hO hgood hsep
  rcases himp with ⟨D, hDG, hDcard, hM'D_CF, hM'D_gt⟩
  -- Define `U'` as those `u ∈ U` whose ball `ball H u (L + 3)` touches some edge of `D`.
  let U' : Finset V := U.filter (fun u => ∃ e ∈ D, ∃ v ∈ e, v ∈ ball H u (L + 3))
  let Urem : Finset V := U \ U'
  let F : Finset (Sym2 V) := symmDiff (U'.biUnion S) D
  let Mres : Finset (Sym2 V) := symmDiff M F
  let M'D : Finset (Sym2 V) := symmDiff M' D
  -- Key algebraic identity: `M'D = symmDiff Mres (Urem.biUnion S)`!
  have hU_split : U.biUnion S = U'.biUnion S ∪ Urem.biUnion S := by
    have : U = U' ∪ Urem := (Finset.union_sdiff_of_subset (Finset.filter_subset _ U)).symm
    conv_lhs => rw [this, Finset.union_biUnion]
  have hdisj_U'rem : Disjoint (U'.biUnion S) (Urem.biUnion S) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [Finset.mem_biUnion] at he1 he2
    rcases he1 with ⟨u1, hu1, he1⟩
    rcases he2 with ⟨u2, hu2, he2⟩
    have hu1U : u1 ∈ U := (Finset.mem_filter.mp hu1).1
    have hu2U : u2 ∈ U := (Finset.mem_sdiff.mp hu2).1
    have hne : u1 ≠ u2 := fun h => (Finset.mem_sdiff.mp hu2).2 (h ▸ hu1)
    exact Finset.disjoint_left.mp (hdisj_S hu1U hu2U hne) he1 he2
  have hU_symm : U.biUnion S = symmDiff (U'.biUnion S) (Urem.biUnion S) := by
    rw [hU_split]
    ext e
    simp only [Finset.mem_union, Finset.mem_symmDiff]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨h, Finset.disjoint_left.mp hdisj_U'rem h⟩
      · exact Or.inr ⟨h, Finset.disjoint_right.mp hdisj_U'rem h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr h
  have hM'D_eq : M'D = symmDiff Mres (Urem.biUnion S) := by
    dsimp only [M'D, Mres, F, M']
    rw [hU_symm, symmDiff_assoc, symmDiff_assoc, symmDiff_comm (Urem.biUnion S) D,
        ← symmDiff_assoc, ← symmDiff_assoc, symmDiff_assoc M]
  -- No edge of `D` has an endpoint in `ball H u (L + 3)` for any `u ∈ Urem`.
  have hD_away : ∀ u ∈ Urem, ∀ e ∈ D, ∀ v ∈ e, v ∉ ball H u (L + 3) := by
    intro u hu e heD v hve hvball
    have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨huU, e, heD, v, hve, hvball⟩)
  -- Hence `F` has NO edge with an endpoint in `ball H u (L + 3)` for any `u ∈ Urem`!
  have hF_away : ∀ u ∈ Urem, ∀ e ∈ F, ∀ v ∈ e, v ∉ ball H u (L + 3) := by
    intro u hu e heF v hve hvball
    rw [Finset.mem_symmDiff] at heF
    rcases heF with ⟨heU', _⟩ | ⟨heD, _⟩
    · rw [Finset.mem_biUnion] at heU'
      rcases heU' with ⟨u', hu', heu'⟩
      have hu'U : u' ∈ U := (Finset.mem_filter.mp hu').1
      have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
      have hne : u' ≠ u := fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hu')
      have hv' : v ∈ ball H u' (L + 3) :=
        ball_mono H u' (by omega) ((hgood u' hu'U).2.2.1 e heu' v hve)
      exact Finset.disjoint_left.mp (hdisj_balls u' hu'U u huU hne) hv' hvball
    · exact hD_away u hu e heD v hve hvball
  -- Size bound on `U'`: `U'.card ≤ 2 * D.card`!
  have hU'_card : U'.card ≤ 2 * D.card := by
    have hsub : U' ⊆ D.biUnion (fun e => U'.filter (fun u => ∃ v ∈ e, v ∈ ball H u (L + 3))) := by
      intro u hu
      obtain ⟨e, heD, v, hve, hvball⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_biUnion.mpr ⟨e, heD, Finset.mem_filter.mpr ⟨hu, v, hve, hvball⟩⟩
    have hle2 : ∀ e ∈ D, (U'.filter (fun u => ∃ v ∈ e, v ∈ ball H u (L + 3))).card ≤ 2 := by
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        let Fa := U'.filter (fun u => a ∈ ball H u (L + 3))
        let Fb := U'.filter (fun u => b ∈ ball H u (L + 3))
        have hsub_ab : U'.filter (fun u => ∃ v ∈ s(a, b), v ∈ ball H u (L + 3)) ⊆ Fa ∪ Fb := by
          intro u hu
          rw [Finset.mem_filter] at hu
          rcases hu.2 with ⟨v, hv, hvball⟩
          rw [Sym2.mem_iff] at hv
          rw [Finset.mem_union]
          rcases hv with rfl | rfl
          · exact Or.inl (Finset.mem_filter.mpr ⟨hu.1, hvball⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hu.1, hvball⟩)
        have hFa : Fa.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro u₁ hu₁ u₂ hu₂
          by_contra hne
          have h1 := Finset.mem_filter.mp hu₁
          have h2 := Finset.mem_filter.mp hu₂
          exact Finset.disjoint_left.mp
            (hdisj_balls u₁ (Finset.mem_filter.mp h1.1).1 u₂ (Finset.mem_filter.mp h2.1).1 hne)
            h1.2 h2.2
        have hFb : Fb.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro u₁ hu₁ u₂ hu₂
          by_contra hne
          have h1 := Finset.mem_filter.mp hu₁
          have h2 := Finset.mem_filter.mp hu₂
          exact Finset.disjoint_left.mp
            (hdisj_balls u₁ (Finset.mem_filter.mp h1.1).1 u₂ (Finset.mem_filter.mp h2.1).1 hne)
            h1.2 h2.2
        calc (U'.filter (fun u => ∃ v ∈ s(a, b), v ∈ ball H u (L + 3))).card
            ≤ (Fa ∪ Fb).card := Finset.card_le_card hsub_ab
          _ ≤ Fa.card + Fb.card := Finset.card_union_le Fa Fb
          _ ≤ 1 + 1 := Nat.add_le_add hFa hFb
          _ = 2 := rfl
    calc U'.card
        ≤ (D.biUnion (fun e => U'.filter (fun u => ∃ v ∈ e, v ∈ ball H u (L + 3)))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ e ∈ D, (U'.filter (fun u => ∃ v ∈ e, v ∈ ball H u (L + 3))).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ D, (2 : ℕ) := Finset.sum_le_sum hle2
      _ = 2 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Now verify `F` is a valid improving swap of size `≤ 9 * k` on `M`!
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · -- `F ⊆ G.edgeFinset`
    apply symmDiff_subset_of_subset _ hDG
    intro e he
    rw [Finset.mem_biUnion] at he
    rcases he with ⟨u, hu, heu⟩
    exact hHG ((hgood u (Finset.mem_filter.mp hu).1).1 heu)
  · -- `F.card ≤ 9 * k`
    have hU'S : (U'.biUnion S).card ≤ 4 * U'.card := by
      calc (U'.biUnion S).card
          ≤ ∑ u ∈ U', (S u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ U', (4 : ℕ) :=
            Finset.sum_le_sum (fun u hu => (hgood u (Finset.mem_filter.mp hu).1).2.1)
        _ = 4 * U'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc F.card ≤ (U'.biUnion S ∪ D).card := Finset.card_le_card Finset.symmDiff_subset_union
      _ ≤ (U'.biUnion S).card + D.card := Finset.card_union_le _ _
      _ ≤ 4 * U'.card + D.card := Nat.add_le_add_right hU'S _
      _ ≤ 4 * (2 * D.card) + D.card := by omega
      _ = 9 * D.card := by omega
      _ ≤ 9 * k := Nat.mul_le_mul_left 9 hDcard
  · -- `IsCFreeTwoMatching L G Mres`
    have hFG : F ⊆ G.edgeFinset := by
      apply symmDiff_subset_of_subset _ hDG
      intro e he
      rw [Finset.mem_biUnion] at he
      rcases he with ⟨u, hu, heu⟩
      exact hHG ((hgood u (Finset.mem_filter.mp hu).1).1 heu)
    have hMresG : Mres ⊆ G.edgeFinset := symmDiff_subset_of_subset hM.1.1 hFG
    have hndMres : NoDiag Mres := noDiag_of_subset_edgeFinset hMresG
    refine ⟨⟨hMresG, fun v => ?_⟩, ?_⟩
    · -- Degrees in `Mres`
      by_cases hv : ∃ u ∈ Urem, v ∈ ball H u (L + 3)
      · obtain ⟨u, hu, hvu⟩ := hv
        rw [deg_symmDiff_eq_of_disjoint_incident (fun e heF hve => hF_away u hu e heF v hve hvu)]
        exact hM.1.2 v
      · push Not at hv
        -- No edge of `Urem.biUnion S` is incident to `v`, so `deg Mres v = deg M'D v ≤ 2`!
        have hdisj_v : ∀ e ∈ Urem.biUnion S, v ∉ e := by
          intro e he hve
          rw [Finset.mem_biUnion] at he
          rcases he with ⟨u, hu, heu⟩
          have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
          exact hv u hu (ball_mono H u (by omega) ((hgood u huU).2.2.1 e heu v hve))
        have hdeg_eq : deg M'D v = deg Mres v := by
          rw [hM'D_eq]
          exact deg_symmDiff_eq_of_disjoint_incident hdisj_v
        rw [← hdeg_eq]
        exact hM'D_CF.1.2 v
    · -- No short odd cycle in `Mres`!
      rintro ⟨v, p, hp, hodd, hlen⟩
      by_cases hex : ∃ u ∈ Urem, ∃ v₀ ∈ p.support, v₀ ∈ ball H u 4
      · obtain ⟨u, hu, v₀, hv₀_supp, hv₀_ball⟩ := hex
        let q := p.rotate v₀ hv₀_supp
        have hq : q.IsCycle := hp.rotate hv₀_supp
        have hq_len : q.length = p.length := SimpleGraph.Walk.length_rotate p v₀ hv₀_supp
        -- `Mres` agrees with `M` on all edges incident to `ball H u (L + 3)`!
        have hagree : ∀ e, (∃ w ∈ ball H u (L + 3), w ∈ e) → (e ∈ Mres ↔ e ∈ M) := by
          rintro e ⟨w, hw, hwe⟩
          have hnotF : e ∉ F := fun heF => hF_away u hu e heF w hwe hw
          simp [Mres, Finset.mem_symmDiff, hnotF]
        have hedges_M : ∀ e ∈ q.edges, e ∈ M :=
          cycle_edges_in_M_of_local_agree hndH hndMres Finset.subset_union_left hL hv₀_ball hagree q (by omega)
        -- Lift `q` to a cycle in `M`, contradicting `¬ HasShortOddCycle L M`!
        have htransfer : ∀ {a b : V} (w : (toSimpleGraph Mres).Walk a b),
            (∀ e ∈ w.edges, e ∈ M) →
            ∃ w' : (toSimpleGraph M).Walk a b,
              w'.length = w.length ∧ w'.support = w.support ∧ w'.edges = w.edges := by
          intro a b w
          induction w with
          | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
          | cons hadj w' ih =>
            rename_i x y z
            intro hw
            have hadjM : (toSimpleGraph M).Adj x y :=
              (toSimpleGraph_adj_iff (noDiag_of_subset_edgeFinset hM.1.1)).mpr (hw s(x, y) (by simp))
            obtain ⟨r, hrlen, hrsupp, hredges⟩ := ih (fun e he => hw e (by simp [he]))
            exact ⟨SimpleGraph.Walk.cons hadjM r, by simp [hrlen], by simp [hrsupp], by simp [hredges]⟩
        obtain ⟨r, hrlen, hrsupp, hredges⟩ := htransfer q hedges_M
        have hr_cyc : r.IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def]
          refine ⟨⟨by rw [hredges]; exact hq.edges_nodup⟩, ?_, ?_⟩
          · intro hnil; rw [hnil] at hrlen; have := hq.three_le_length; simp at hrlen; omega
          · rw [hrsupp]; exact hq.support_nodup
        exact hM.2 ⟨v₀, r, hr_cyc, by rwa [hrlen, hq_len], by omega⟩
      · -- No vertex of `p` is in `ball H u 4` for any `u ∈ Urem`, so NO edge of `p` is in `Urem.biUnion S`!
        -- Therefore every edge of `p` is in `M'D = symmDiff Mres (Urem.biUnion S)`!
        push Not at hex
        have htransfer : ∀ {a b : V} (w : (toSimpleGraph Mres).Walk a b),
            (∀ u ∈ Urem, ∀ x ∈ w.support, x ∉ ball H u 4) →
            ∃ w' : (toSimpleGraph M'D).Walk a b,
              w'.length = w.length ∧ w'.support = w.support ∧ w'.edges = w.edges := by
          intro a b w
          induction w with
          | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
          | cons hadj w' ih =>
            rename_i x y z
            intro hw
            have hadjM'D : (toSimpleGraph M'D).Adj x y := by
              rw [toSimpleGraph_adj_iff (noDiag_of_subset_edgeFinset hM'D_CF.1.1)]
              change s(x, y) ∈ M'D
              rw [hM'D_eq, Finset.mem_symmDiff]
              left
              refine ⟨(toSimpleGraph_adj_iff hndMres).mp hadj, ?_⟩
              rw [Finset.mem_biUnion]
              rintro ⟨u, hu, heu⟩
              have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
              exact hw u hu x (by simp) ((hgood u huU).2.2.1 _ heu x (Sym2.mem_mk_left x y))
            obtain ⟨r, hrlen, hrsupp, hredges⟩ := ih (fun u hu t ht => hw u hu t (by simp [ht]))
            exact ⟨SimpleGraph.Walk.cons hadjM'D r, by simp [hrlen], by simp [hrsupp], by simp [hredges]⟩
        obtain ⟨r, hrlen, hrsupp, hredges⟩ := htransfer p hex
        have hr_cyc : r.IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def]
          refine ⟨⟨by rw [hredges]; exact hp.edges_nodup⟩, ?_, ?_⟩
          · intro hnil; rw [hnil] at hrlen; have := hp.three_le_length; simp at hrlen; omega
          · rw [hrsupp]; exact hp.support_nodup
        exact hM'D_CF.2 ⟨v, r, hr_cyc, by rwa [hrlen], by omega⟩
  · -- `M.card < Mres.card`: show `Mres.card = M'D.card > M'.card = M.card`!
    have hdisj_rem : (Urem : Set V).PairwiseDisjoint S :=
      fun u₁ hu₁ u₂ hu₂ hne => hdisj_S (Finset.mem_sdiff.mp hu₁).1 (Finset.mem_sdiff.mp hu₂).1 hne
    have hpres_rem : ∀ u ∈ Urem, (symmDiff Mres (S u)).card = Mres.card := by
      intro u hu
      have huU : u ∈ U := (Finset.mem_sdiff.mp hu).1
      -- `Mres` agrees with `M` on `S u` (since `F` has no edges touching `ball H u (L + 3)`).
      have hdisj_F_Su : Disjoint F (S u) := by
        rw [Finset.disjoint_left]
        intro e heF heSu
        obtain ⟨x, hx⟩ : ∃ x, x ∈ e := by
          induction e using Sym2.ind with | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
        exact hF_away u hu e heF x hx (ball_mono H u (by omega) ((hgood u huU).2.2.1 e heSu x hx))
      have h1 : Mres ∩ S u = M ∩ S u := by
        ext e; simp only [Mres, Finset.mem_inter, Finset.mem_symmDiff]
        have hnot : e ∈ S u → e ∉ F := fun h => Finset.disjoint_right.mp hdisj_F_Su h
        constructor
        · rintro ⟨⟨hm, _⟩ | ⟨hf, _⟩, hs⟩
          · exact ⟨hm, hs⟩
          · exact False.elim (hnot hs hf)
        · rintro ⟨hm, hs⟩
          exact ⟨Or.inl ⟨hm, hnot hs⟩, hs⟩
      have h2 : S u \ Mres = S u \ M := by
        ext e; simp only [Mres, Finset.mem_sdiff, Finset.mem_symmDiff]
        have hnot : e ∈ S u → e ∉ F := fun h => Finset.disjoint_right.mp hdisj_F_Su h
        constructor
        · rintro ⟨hs, hnm⟩
          exact ⟨hs, fun hm => hnm (Or.inl ⟨hm, hnot hs⟩)⟩
        · rintro ⟨hs, hnm⟩
          refine ⟨hs, ?_⟩
          rintro (⟨hm, _⟩ | ⟨hf, _⟩)
          · exact hnm hm
          · exact hnot hs hf
      rw [card_symmDiff_eq_iff, h1, h2, ← card_symmDiff_eq_iff]
      exact (hgood u huU).2.2.2.2.1
    have hcard_eq : M'D.card = Mres.card := by
      rw [hM'D_eq]
      exact card_symmDiff_biUnion_eq Mres Urem S hdisj_rem hpres_rem
    have hM'_card : M'.card = M.card := hsim.2.2.1
    dsimp only [M'D, Mres, M'] at hcard_eq hM'_card
    omega

/-- **Main Local-Optimality Bound (Virtual Simulation)**:
For any `1 ≤ L` and `1 ≤ q`, if `M₀` is a `C`-free 2-matching of `G` admitting no improving swap
of size `≤ 3 * 9 ^ (2 * q * 5 ^ (2 * (L + 3)))`, and `O` is any 2-ECS of `G`, then
`9 * q * O.card ≤ 10 * q * M₀.card + 5 * O.card`. -/
theorem local_opt_bound {L q : ℕ} (hL : 1 ≤ L) (hq : 1 ≤ q) {G : SimpleGraph V} [DecidableRel G.Adj]
    {M₀ O : Finset (Sym2 V)} (hM₀ : IsCFreeTwoMatching L G M₀) (hO : IsTwoECS G O)
    (hloc : ¬ HasImprovingSwapOfSize L G M₀ (3 * 9 ^ (2 * q * 5 ^ (2 * (L + 3))))) :
    9 * q * O.card ≤ 10 * q * M₀.card + 5 * O.card := by
  by_contra hlt
  push Not at hlt
  have hO_pos : 0 < O.card := by
    by_contra h0
    have hO0 : O.card = 0 := by omega
    simp [hO0] at hlt
  let r := 2 * (L + 3)
  let c := 5 ^ r
  have hc_pos : 0 < c := Nat.pow_pos (by omega : 0 < 5)
  have h2qc_pos : 0 < 2 * q * c := Nat.mul_pos (by omega) hc_pos
  -- Virtual simulation by induction on `t`:
  have hsim_ind : ∀ t : ℕ, ∀ M : Finset (Sym2 V),
      M ⊆ M₀ ∪ O → IsCFreeTwoMatching L G M → M.card = M₀.card →
      2 * q * c * (O.card - (M ∩ O).card) ≤ t * O.card →
      HasImprovingSwapOfSize L G M (3 * 9 ^ t) := by
    intro t
    induction t with
    | zero =>
      intro M _ _ hcard hinv
      simp only [zero_mul, Nat.le_zero, mul_eq_zero] at hinv
      have hsub0 : O.card - (M ∩ O).card = 0 := by
        rcases hinv with h0 | h0
        · exfalso; omega
        · exact h0
      have hle_MO : O.card ≤ (M ∩ O).card := by omega
      have hMO_le_M : (M ∩ O).card ≤ M.card := Finset.card_le_card Finset.inter_subset_left
      have h1 : 9 * q * O.card ≤ 10 * q * O.card := Nat.mul_le_mul_right O.card (by omega)
      have h2 : 10 * q * O.card ≤ 10 * q * M₀.card := Nat.mul_le_mul_left (10 * q) (by omega)
      omega
    | succ t ih =>
      intro M hM_sub hM_CF hM_card hinv
      -- Check if `M` already has an `ImprovingSwap` of size `≤ 3`.
      by_cases hex_imp : ∃ S, ImprovingSwap L G M O S
      · obtain ⟨S, hSsub, hScard, hSCF, hSlt⟩ := hex_imp
        have hSG : S ⊆ G.edgeFinset := hSsub.trans (Finset.union_subset hM_CF.1.1 hO.1.1)
        have hpow_ge : 1 ≤ 9 ^ (t + 1) := Nat.one_le_pow _ _ (by omega)
        exact ⟨S, hSG, by omega, hSCF, hSlt⟩
      · -- Otherwise apply `exists_many_good_verts`!
        let Gverts : Finset V := Finset.univ.filter (fun u => HasGoodExchange L G M O u)
        have hmany : 9 * O.card ≤ 10 * M.card + 9 * Gverts.card :=
          exists_many_good_verts hM_CF hO hex_imp
        -- Multiply by `q`: `9 * q * O.card ≤ 10 * q * M.card + 9 * q * Gverts.card`,
        -- so `5 * O.card < 9 * q * Gverts.card`, hence `O.card < 2 * q * Gverts.card`!
        have hq_many : 9 * q * O.card ≤ 10 * q * M.card + 9 * q * Gverts.card := by
          calc 9 * q * O.card = q * (9 * O.card) := by rw [Nat.mul_comm 9 q, Nat.mul_assoc]
            _ ≤ q * (10 * M.card + 9 * Gverts.card) := Nat.mul_le_mul_left q hmany
            _ = 10 * q * M.card + 9 * q * Gverts.card := by
                rw [mul_add, ← Nat.mul_assoc, Nat.mul_comm q 10, ← Nat.mul_assoc, Nat.mul_comm q 9]
        have h5_lt : 5 * O.card < 9 * (q * Gverts.card) := by
          rw [Nat.mul_assoc 9 q Gverts.card, hM_card] at hq_many; omega
        have hG_big : O.card < 2 * q * Gverts.card := by
          rw [Nat.mul_assoc]; omega
        -- Pick a maximal `r`-separated subset `U ⊆ Gverts` in `H = M ∪ O` (which has max degree ≤ 4).
        let H := M ∪ O
        have hndH : NoDiag H := noDiag_of_subset_edgeFinset (Finset.union_subset hM_CF.1.1 hO.1.1)
        have hdegH : ∀ v, deg H v ≤ 4 := fun v => by
          calc deg H v ≤ deg M v + deg O v := deg_union_le M O v
            _ ≤ 2 + 2 := Nat.add_le_add (hM_CF.1.2 v) (hO.1.2 v)
            _ = 4 := rfl
        obtain ⟨U, hU_sub, hU_sep, hU_card⟩ := exists_maximal_separated hndH hdegH Gverts r
        -- Choose a `GoodExchange` `S u` for each `u ∈ U`.
        let S : V → Finset (Sym2 V) := fun u =>
          if h : HasGoodExchange L G M O u then h.choose else ∅
        have hgood : ∀ u ∈ U, GoodExchange L G M O u (S u) := by
          intro u hu
          have hgu : HasGoodExchange L G M O u := (Finset.mem_filter.mp (hU_sub hu)).2
          simp only [S, dite_eq_left hgu]
          exact hgu.choose_spec
        -- Simultaneous exchange gives `M'`!
        let M' := symmDiff M (U.biUnion S)
        have hsim := simultaneous_exchange hL hM_CF hO hgood hU_sep
        have hM'_sub : M' ⊆ M₀ ∪ O := hsim.1.trans (Finset.union_subset hM_sub Finset.subset_union_right)
        have hM'_card : M'.card = M₀.card := hsim.2.2.1.trans hM_card
        -- Check potential drop: `2 * q * c * U.card > O.card`!
        have hU_big : O.card < 2 * q * c * U.card := by
          have h1 : 2 * q * Gverts.card ≤ 2 * q * (U.card * c) := Nat.mul_le_mul_left (2 * q) hU_card
          have h2 : 2 * q * (U.card * c) = 2 * q * c * U.card := by
            rw [Nat.mul_comm U.card c, ← Nat.mul_assoc]
          omega
        have hgain : (M ∩ O).card + U.card ≤ (M' ∩ O).card := hsim.2.2.2
        have hinv' : 2 * q * c * (O.card - (M' ∩ O).card) ≤ t * O.card := by
          by_cases hdone : O.card ≤ (M' ∩ O).card
          · have : O.card - (M' ∩ O).card = 0 := by omega
            rw [this, mul_zero]; exact Nat.zero_le _
          · have hsub_eq : (O.card - (M ∩ O).card) = (O.card - (M' ∩ O).card) + ((M' ∩ O).card - (M ∩ O).card) := by
              have hle1 : (M ∩ O).card ≤ (M' ∩ O).card := by omega
              omega
            have hstep_ge : U.card ≤ (M' ∩ O).card - (M ∩ O).card := by omega
            have hmul_le : 2 * q * c * U.card ≤ 2 * q * c * ((M' ∩ O).card - (M ∩ O).card) :=
              Nat.mul_le_mul_left (2 * q * c) hstep_ge
            have hdist : 2 * q * c * (O.card - (M ∩ O).card) =
                2 * q * c * (O.card - (M' ∩ O).card) + 2 * q * c * ((M' ∩ O).card - (M ∩ O).card) := by
              rw [hsub_eq, mul_add]
            have htr : (t + 1) * O.card = t * O.card + O.card := by rw [add_mul, one_mul]
            omega
        have himp' : HasImprovingSwapOfSize L G M' (3 * 9 ^ t) :=
          ih M' hM'_sub hsim.2.1 hM'_card hinv'
        have himp_back := backward_step hL hM_CF hO hgood hU_sep himp'
        have h9eq : 9 * (3 * 9 ^ t) = 3 * 9 ^ (t + 1) := by
          rw [pow_succ', ← Nat.mul_assoc, Nat.mul_comm 9 3, Nat.mul_assoc]
        rwa [h9eq] at himp_back
  -- Instantiate at `t = 2 * q * c`, `M = M₀`!
  have hinit : 2 * q * c * (O.card - (M₀ ∩ O).card) ≤ (2 * q * c) * O.card :=
    Nat.mul_le_mul_left (2 * q * c) (Nat.sub_le _ _)
  exact hloc (hsim_ind (2 * q * c) M₀ Finset.subset_union_left hM₀ rfl hinit)

end Simulation

end TwoECS
