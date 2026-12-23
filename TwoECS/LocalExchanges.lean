import TwoECS.Components
import TwoECS.Distance

set_option linter.unusedSectionVars false

/-!
# Local Exchanges and the Component Dichotomy Lemma

This file defines `ImprovingSwap` (size ≤ 3) and `GoodExchange` (size ≤ 4, radius ≤ 4),
verifies the local exchange operations (Op 1–Op 4), proves the Component Dichotomy Lemma
for every path and cycle component of a `C`-free 2-matching `M`, and deduces
`exists_many_good_verts`: if `M` has no `ImprovingSwap`, then
`9 * O.card ≤ 10 * M.card + 9 * |G_verts|`.
-/

namespace TwoECS

section LocalExchanges

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A small (`|S| ≤ 3`) swap inside `M ∪ O` that produces a `C`-free 2-matching with strictly more edges. -/
def ImprovingSwap (L : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (M O S : Finset (Sym2 V)) : Prop :=
  S ⊆ M ∪ O ∧ S.card ≤ 3 ∧ IsCFreeTwoMatching L G (symmDiff M S) ∧ M.card < (symmDiff M S).card

/-- A local (`|S| ≤ 4`, all endpoints in `ball (M ∪ O) u 4`) swap inside `M ∪ O` that preserves
`|M|`, produces a `C`-free 2-matching, and strictly increases `|M ∩ O|`. -/
def GoodExchange (L : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (M O : Finset (Sym2 V)) (u : V) (S : Finset (Sym2 V)) : Prop :=
  S ⊆ M ∪ O ∧
  S.card ≤ 4 ∧
  (∀ e ∈ S, ∀ x ∈ e, x ∈ ball (M ∪ O) u 4) ∧
  IsCFreeTwoMatching L G (symmDiff M S) ∧
  (symmDiff M S).card = M.card ∧
  (M ∩ O).card < (symmDiff M S ∩ O).card

/-- Vertex `u` admits a `GoodExchange` for `(M, O)`. -/
def HasGoodExchange (L : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (M O : Finset (Sym2 V)) (u : V) : Prop :=
  ∃ S : Finset (Sym2 V), GoodExchange L G M O u S

/-! ### Reusable `symmDiff` Helpers -/

lemma symmDiff_singleton_eq_insert {α : Type*} [DecidableEq α] {M : Finset α} {e : α}
    (he : e ∉ M) : symmDiff M {e} = insert e M := by
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨hm, _⟩ | ⟨rfl, _⟩); exact Or.inr hm; exact Or.inl rfl
  · rintro (rfl | hm)
    · exact Or.inr ⟨rfl, he⟩
    · exact Or.inl ⟨hm, fun h => he (h ▸ hm)⟩

lemma symmDiff_pair_eq_insert_erase {α : Type*} [DecidableEq α] {M : Finset α} {e_add e_del : α}
    (hadd : e_add ∉ M) (hdel : e_del ∈ M) :
    symmDiff M {e_add, e_del} = insert e_add (M.erase e_del) := by
  have hne : e_add ≠ e_del := fun h => hadd (h ▸ hdel)
  ext x
  simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
  by_cases h1 : x = e_add
  · subst h1; simp [hadd, hne]
  · by_cases h2 : x = e_del
    · subst h2; simp [hdel, Ne.symm hne]
    · simp [h1, h2]

lemma symmDiff_pair_eq_erase_insert {α : Type*} [DecidableEq α] {M : Finset α} {e_add e_del : α}
    (hadd : e_add ∉ M) (hdel : e_del ∈ M) :
    symmDiff M {e_add, e_del} = (insert e_add M).erase e_del := by
  have hne : e_add ≠ e_del := fun h => hadd (h ▸ hdel)
  rw [symmDiff_pair_eq_insert_erase hadd hdel]
  ext x
  simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases h1 : x = e_add
  · subst h1; simp [hne]
  · by_cases h2 : x = e_del
    · subst h2; simp [Ne.symm hne]
    · simp [h1, h2]

lemma symmDiff_pair_inter_card_gt {α : Type*} [DecidableEq α] {M O : Finset α} {e_add e_del : α}
    (haddM : e_add ∉ M) (hdelM : e_del ∈ M) (haddO : e_add ∈ O) (hdelO : e_del ∉ O) :
    (M ∩ O).card < (symmDiff M {e_add, e_del} ∩ O).card := by
  have h_eq : symmDiff M {e_add, e_del} ∩ O = insert e_add (M ∩ O) := by
    rw [symmDiff_pair_eq_insert_erase haddM hdelM]
    ext e
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_, hm⟩, ho⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hm, ho⟩
    · rintro (rfl | ⟨hm, ho⟩)
      · exact ⟨Or.inl rfl, haddO⟩
      · exact ⟨Or.inr ⟨fun heq => hdelO (heq ▸ ho), hm⟩, ho⟩
  rw [h_eq, Finset.card_insert_of_notMem (fun h => haddM (Finset.mem_inter.mp h).1)]
  omega

/-! ### General Validity Helpers for Local Modifications -/

/-- A vertex set `C` is closed under adjacency in `M`. -/
def ClosedUnder (M : Finset (Sym2 V)) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ w, s(u, w) ∈ M → w ∈ C

lemma walk_all_in_or_all_out {M : Finset (Sym2 V)} (hM : NoDiag M)
    {C : Finset V} (hclosed : ClosedUnder M C)
    {u v : V} (p : (toSimpleGraph M).Walk u v) (hu : u ∉ C) :
    ∀ x ∈ p.support, x ∉ C := by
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
    · apply ih
      · intro hw
        exact hu (hclosed _ hw _ (by rw [Sym2.eq_swap]; exact (toSimpleGraph_adj_iff hM).mp hadj))
      · exact hx'

/-- If `M' = symmDiff M S` only modifies edges with both endpoints in an `M`-closed set `C`,
every vertex in `C` has `deg M' ≤ 2`, and no short odd cycle of `M'` starts in `C`,
then `M'` is a `C`-free 2-matching. -/
lemma local_modify_isCFree {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M S : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hSG : S ⊆ G.edgeFinset)
    {C : Finset V} (hclosed : ClosedUnder M C)
    (hS_in_C : ∀ e ∈ S, ∀ x ∈ e, x ∈ C)
    (hdeg_C : ∀ v ∈ C, deg (symmDiff M S) v ≤ 2)
    (hno_cyc_C : ∀ v ∈ C, ∀ p : (toSimpleGraph (symmDiff M S)).Walk v v,
      p.IsCycle → Odd p.length → p.length ≤ 2 * L - 1 → False) :
    IsCFreeTwoMatching L G (symmDiff M S) := by
  let M' := symmDiff M S
  have hM'G : M' ⊆ G.edgeFinset := symmDiff_subset_of_subset hM.1.1 hSG
  have hndM' : NoDiag M' := noDiag_of_subset_edgeFinset hM'G
  have hclosed' : ClosedUnder M' C := by
    intro u hu w huw
    rw [Finset.mem_symmDiff] at huw
    rcases huw with ⟨hm, _⟩ | ⟨hs, _⟩
    · exact hclosed u hu w hm
    · exact hS_in_C s(u, w) hs w (Sym2.mem_mk_right u w)
  refine ⟨⟨hM'G, fun v => ?_⟩, ?_⟩
  · by_cases hv : v ∈ C
    · exact hdeg_C v hv
    · rw [deg_symmDiff_eq_of_disjoint_incident (fun e he hve => hv (hS_in_C e he v hve))]
      exact hM.1.2 v
  · rintro ⟨v, p, hp, hodd, hlen⟩
    by_cases hv : v ∈ C
    · exact hno_cyc_C v hv p hp hodd hlen
    · have hall_out : ∀ x ∈ p.support, x ∉ C := walk_all_in_or_all_out hndM' hclosed' p hv
      -- Every edge of `p` lies in `M` (none can be in `S`).
      have hedges_M : ∀ u w, (toSimpleGraph M').Adj u w → u ∉ C → (toSimpleGraph M).Adj u w := by
        intro u w hadj hu
        rw [toSimpleGraph_adj_iff hndM', Finset.mem_symmDiff] at hadj
        rcases hadj with ⟨hm, _⟩ | ⟨hs, _⟩
        · exact (toSimpleGraph_adj_iff (noDiag_of_subset_edgeFinset hM.1.1)).mpr hm
        · exact False.elim (hu (hS_in_C s(u, w) hs u (Sym2.mem_mk_left u w)))
      -- Lift `p` to a walk in `toSimpleGraph M`.
      have htransfer : ∀ {a b : V} (q : (toSimpleGraph M').Walk a b),
          (∀ x ∈ q.support, x ∉ C) →
          ∃ q' : (toSimpleGraph M).Walk a b, q'.length = q.length ∧ q'.support = q.support ∧ q'.edges = q.edges := by
        intro a b q
        induction q with
        | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
        | cons hadj q' ih =>
          rename_i x y z
          intro hq
          have hx : x ∉ C := hq x (by simp)
          have hq' : ∀ w ∈ q'.support, w ∉ C := fun w hw => hq w (by simp [hw])
          obtain ⟨r, hrlen, hrsupp, hredges⟩ := ih hq'
          exact ⟨SimpleGraph.Walk.cons (hedges_M x y hadj hx) r,
            by simp [hrlen], by simp [hrsupp], by simp [hredges]⟩
      obtain ⟨q, hqlen, hqsupp, hqedges⟩ := htransfer p hall_out
      have hq_cyc : q.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_def]
        refine ⟨⟨by rw [hqedges]; exact hp.edges_nodup⟩, ?_, ?_⟩
        · intro hnil; rw [hnil] at hqlen; have := hp.three_le_length; simp at hqlen; omega
        · rw [hqsupp]; exact hp.support_nodup
      exact hM.2 ⟨v, q, hq_cyc, by rwa [hqlen], by omega⟩

/-- Bridge lemma: if `e = s(a, b)` is the ONLY edge of `M'` crossing between `C` and `Cᶜ`,
then NO cycle of `M'` can use edge `e`! -/
lemma bridge_not_in_cycle {M' : Finset (Sym2 V)} (hM' : NoDiag M')
    {C : Finset V} {a b : V} (ha : a ∈ C) (hb : b ∉ C)
    (honly : ∀ u ∈ C, ∀ w ∉ C, s(u, w) ∈ M' → s(u, w) = s(a, b))
    {v : V} (p : (toSimpleGraph M').Walk v v) (hp : p.IsCycle) :
    s(a, b) ∉ p.edges := by
  intro hmem
  have ha_supp : a ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p hmem
  let q := p.rotate a ha_supp
  have hq : q.IsCycle := hp.rotate ha_supp
  have hmem_q : s(a, b) ∈ q.edges := by
    have hrot := SimpleGraph.Walk.rotate_darts p a ha_supp
    have hperm : q.edges.Perm p.edges := by
      -- `q.edges = q.darts.map Dart.edge`
      simpa [SimpleGraph.Walk.edges] using hrot.perm.map SimpleGraph.Dart.edge
    exact hperm.mem_iff.mpr hmem
  -- Either the first edge of `q` is `s(a, b)`, or the last edge is `s(a, b)` (then reverse `q`).
  have hfirst_or_rev : ∃ r : (toSimpleGraph M').Walk a a, r.IsCycle ∧
      ∃ (hadj : (toSimpleGraph M').Adj a b) (r' : (toSimpleGraph M').Walk b a),
        r = SimpleGraph.Walk.cons hadj r' := by
    cases hq_eq : q with
    | nil => exact False.elim (hq.ne_nil hq_eq)
    | cons hadj1 q1 =>
      rename_i w1
      by_cases hw1 : w1 = b
      · subst hw1
        exact ⟨SimpleGraph.Walk.cons hadj1 q1, hq_eq ▸ hq, hadj1, q1, rfl⟩
      · -- `s(a, b) ∈ q1.edges`. Since `q.IsCycle` starts and ends at `a` and `q.support.tail.Nodup`,
        -- `a` only appears at start and end of `q`, so `s(a, b)` must be the LAST edge of `q`!
        -- Therefore `q.reverse` starts with `s(a, b)`!
        let r := q.reverse
        have hr : r.IsCycle := hq.reverse
        cases hr_eq : r with
        | nil => exact False.elim (hr.ne_nil hr_eq)
        | cons hadj2 r1 =>
          rename_i w2
          have hw2 : w2 = b := by
            -- `s(a, b)` is in `q.edges`, and `a` is an endpoint of `s(a, b)`.
            -- Since `q.support.tail.Nodup`, the only edges of `q` incident to `a` are the first and last!
            have h1 : s(a, w1) = s(a, b) ∨ s(a, w2) = s(a, b) := by
              -- `q.edges` has `s(a, b)` at some index `i < q.length`.
              have hlen_e : q.edges.length = q.length := SimpleGraph.Walk.length_edges q
              obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem_q
              have hi' : i < q.length := by omega
              have hgi : s(q.getVert i, q.getVert (i + 1)) = s(a, b) := by
                have hget := walk_edges_getElem q i hi'
                rw [← hget, hi_eq]
              -- Since `a ∈ s(q.getVert i, q.getVert (i + 1))`, either `q.getVert i = a` or `q.getVert (i + 1) = a`.
              have ha_in : a ∈ s(q.getVert i, q.getVert (i + 1)) := by rw [hgi]; exact Sym2.mem_mk_left a b
              rw [Sym2.mem_iff] at ha_in
              have hnd := hq.support_nodup
              have hsupp_len := SimpleGraph.Walk.length_support q
              have hget_tail : ∀ j (hj : j < q.length),
                  q.support.tail[j]'(by rw [List.length_tail, hsupp_len]; omega) = q.getVert (j + 1) := by
                intro j hj
                rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem q (by omega)]
              have ha_last : q.getVert q.length = a := SimpleGraph.Walk.getVert_length q
              have hi0_or_last : i = 0 ∨ i = q.length - 1 := by
                rcases ha_in with h_eq | h_eq
                · by_cases hi0 : i = 0
                  · exact Or.inl hi0
                  · have h1' := hget_tail (i - 1) (by omega)
                    have h2' := hget_tail (q.length - 1) (by omega)
                    have hidx1 : i - 1 + 1 = i := by omega
                    have hidx2 : q.length - 1 + 1 = q.length := by omega
                    rw [hidx1] at h1'; rw [hidx2] at h2'
                    have heq_t : q.support.tail[i - 1]'(by rw [List.length_tail, hsupp_len]; omega) =
                        q.support.tail[q.length - 1]'(by rw [List.length_tail, hsupp_len]; omega) := by
                      rw [h1', h2', ha_last]; exact h_eq.symm
                    have := (List.Nodup.getElem_inj_iff hnd).mp heq_t
                    omega
                · have h1' := hget_tail i hi'
                  have h2' := hget_tail (q.length - 1) (by omega)
                  have hidx2 : q.length - 1 + 1 = q.length := by omega
                  rw [hidx2] at h2'
                  have heq_t : q.support.tail[i]'(by rw [List.length_tail, hsupp_len]; omega) =
                      q.support.tail[q.length - 1]'(by rw [List.length_tail, hsupp_len]; omega) := by
                    rw [h1', h2', ha_last]; exact h_eq.symm
                  have := (List.Nodup.getElem_inj_iff hnd).mp heq_t
                  omega
              rcases hi0_or_last with rfl | hil
              · left
                have : q.getVert 0 = a := SimpleGraph.Walk.getVert_zero q
                have h1v : q.getVert 1 = w1 := by
                  rw [hq_eq]; simp
                rw [this, h1v] at hgi; exact hgi
              · right
                have hlast : q.getVert (q.length - 1 + 1) = a := by
                  have : q.length - 1 + 1 = q.length := by have := hq.three_le_length; omega
                  rw [this, ha_last]
                have hpen : q.getVert (q.length - 1) = w2 := by
                  have hrev1 := SimpleGraph.Walk.getVert_reverse q 1
                  have hr1 : r.getVert 1 = w2 := by
                    rw [hr_eq]; simp
                  exact hrev1.symm.trans hr1
                rw [hil, hlast, hpen, Sym2.eq_swap] at hgi; exact hgi
            rcases h1 with h1 | h2
            · rcases Sym2.eq_iff.mp h1 with ⟨_, h⟩ | ⟨h, _⟩
              · exact False.elim (hw1 h)
              · exact False.elim (hb (h ▸ ha))
            · rcases Sym2.eq_iff.mp h2 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact False.elim (hb (h ▸ ha))
          subst hw2
          exact ⟨SimpleGraph.Walk.cons hadj2 r1, hr_eq ▸ hr, hadj2, r1, rfl⟩
  obtain ⟨r, hr, hadj, r', hr_eq⟩ := hfirst_or_rev
  -- `r'` is a walk from `b ∉ C` to `a ∈ C` that does NOT use `s(a, b)` (since `r.edges.Nodup`)!
  have hnot_in_r' : s(a, b) ∉ r'.edges := by
    have hnd := hr.edges_nodup
    rw [hr_eq, SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    exact hnd.1
  -- Show every vertex of `r'` is outside `C` (since `s(a, b)` is the only edge crossing `C` and `r'` doesn't use it).
  have hstay_out : ∀ {x y : V} (w : (toSimpleGraph M').Walk x y),
      x ∉ C → s(a, b) ∉ w.edges → y ∉ C := by
    intro x y w
    induction w with
    | nil => intro hx _; exact hx
    | cons hxy w' ih =>
      rename_i u₁ u₂ u₃
      intro hu₁ hne
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hne
      push Not at hne
      apply ih
      · intro hu₂
        have heq := honly u₂ hu₂ u₁ hu₁ (by rw [Sym2.eq_swap]; exact (toSimpleGraph_adj_iff hM').mp hxy)
        rw [Sym2.eq_swap] at heq
        exact hne.1 heq.symm
      · exact hne.2
  exact hstay_out r' hb hnot_in_r' ha

/-! ### Op 1 & Op 2a: Cross-Component / Leaf Swaps -/

/-- **Op 1a (Different Components)**: `e = s(a, b) ∈ O \ M` with `deg M a ≤ 1`, `deg M b ≤ 1`,
and `b` NOT in `a`'s path component `P` → `S = {e}` is an `ImprovingSwap` (`|S| = 1`). -/
lemma op1_diff_comp {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    {P : List V} (hP : IsPathList M P) {a b : V}
    (haP : a ∈ P) (hbP : b ∉ P) (hab_O : s(a, b) ∈ O)
    (hdega : deg M a ≤ 1) (hdegb : deg M b ≤ 1) :
    ImprovingSwap L G M O {s(a, b)} := by
  have hndM : NoDiag M := noDiag_of_subset_edgeFinset hM.1.1
  have hndO : NoDiag O := noDiag_of_subset_edgeFinset hO.1.1
  have hab_notM : s(a, b) ∉ M := fun hm => hbP (isPathList_closed hndM hM.1.2 hP haP hm)
  have hab_ne : a ≠ b := fun heq => hbP (heq ▸ haP)
  have hM'_eq : symmDiff M {s(a, b)} = insert s(a, b) M :=
    symmDiff_singleton_eq_insert hab_notM
  refine ⟨by intro e he; rw [Finset.mem_singleton] at he; subst he; exact Finset.mem_union_right _ hab_O,
          by simp, ?_, ?_⟩
  · -- `IsCFreeTwoMatching L G (symmDiff M {s(a, b)})`
    have hM'G : symmDiff M {s(a, b)} ⊆ G.edgeFinset :=
      symmDiff_subset_of_subset hM.1.1 (by intro e he; rw [Finset.mem_singleton] at he; subst he; exact hO.1.1 hab_O)
    have hndM' : NoDiag (symmDiff M {s(a, b)}) := noDiag_of_subset_edgeFinset hM'G
    refine ⟨⟨hM'G, fun v => ?_⟩, ?_⟩
    · rw [hM'_eq, deg_insert_of_not_mem hab_notM v]
      split_ifs with hv
      · rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> omega
      · have := hM.1.2 v; omega
    · rintro ⟨v, p, hp, hodd, hlen⟩
      have hnot_ab : s(a, b) ∉ p.edges := by
        apply bridge_not_in_cycle hndM' (C := P.toFinset)
          (List.mem_toFinset.mpr haP) (by simpa using hbP) _ p hp
        intro u hu w hw huw
        rw [hM'_eq, Finset.mem_insert] at huw
        rcases huw with heq | hm
        · exact heq
        · exact False.elim (hw (List.mem_toFinset.mpr (isPathList_closed hndM hM.1.2 hP (List.mem_toFinset.mp hu) hm)))
      -- Every edge of `p` is in `M`!
      have htransfer : ∀ {x y : V} (q : (toSimpleGraph (symmDiff M {s(a, b)})).Walk x y),
          s(a, b) ∉ q.edges →
          ∃ q' : (toSimpleGraph M).Walk x y, q'.length = q.length ∧ q'.support = q.support ∧ q'.edges = q.edges := by
        intro x y q
        induction q with
        | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
        | cons hadj q' ih =>
          rename_i u₁ u₂ u₃
          intro hq
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hq
          push Not at hq
          have hadjM : (toSimpleGraph M).Adj u₁ u₂ := by
            rw [toSimpleGraph_adj_iff hndM]
            have h1 := (toSimpleGraph_adj_iff hndM').mp hadj
            rw [hM'_eq, Finset.mem_insert] at h1
            exact h1.resolve_left (Ne.symm hq.1)
          obtain ⟨r, hrlen, hrsupp, hredges⟩ := ih hq.2
          exact ⟨SimpleGraph.Walk.cons hadjM r, by simp [hrlen], by simp [hrsupp], by simp [hredges]⟩
      obtain ⟨q, hqlen, hqsupp, hqedges⟩ := htransfer p hnot_ab
      have hq_cyc : q.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_def]
        refine ⟨⟨by rw [hqedges]; exact hp.edges_nodup⟩, ?_, ?_⟩
        · intro hnil; rw [hnil] at hqlen; have := hp.three_le_length; simp at hqlen; omega
        · rw [hqsupp]; exact hp.support_nodup
      exact hM.2 ⟨v, q, hq_cyc, by rwa [hqlen], by omega⟩
  · rw [hM'_eq, Finset.card_insert_of_notMem hab_notM]; omega

/-- **Op 2a (Cross-Component / Leaf Swap)**: `s(a, w) ∈ O \ M` with `deg M a ≤ 1`, `deg M w = 2`,
`a ∈ P`, `w ∉ P` → there exists `s(w, x) ∈ M \ O` such that `S = {s(a, w), s(w, x)}` is a
`GoodExchange` anchored at `a`! -/
lemma op2a_cross_comp {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    {P : List V} (hP : IsPathList M P) {a w : V}
    (haP : a ∈ P) (hwP : w ∉ P) (haw_O : s(a, w) ∈ O)
    (hdega : deg M a ≤ 1) (hdegw : deg M w = 2) :
    HasGoodExchange L G M O a := by
  have hndM : NoDiag M := noDiag_of_subset_edgeFinset hM.1.1
  have hndO : NoDiag O := noDiag_of_subset_edgeFinset hO.1.1
  have haw_notM : s(a, w) ∉ M := fun hm => hwP (isPathList_closed hndM hM.1.2 hP haP hm)
  -- Since `deg M w = 2`, `s(a, w) ∈ O \ M`, and `deg O w ≤ 2`, at least one `M`-neighbor `x` of `w` has `s(w, x) ∉ O`!
  have hex_x : ∃ x, s(w, x) ∈ M ∧ s(w, x) ∉ O := by
    by_contra hall
    push Not at hall
    have hsub : insert s(a, w) (incident M w) ⊆ incident O w := by
      intro e he
      rw [Finset.mem_insert] at he
      rcases he with rfl | heM
      · exact mem_incident.mpr ⟨haw_O, Sym2.mem_mk_right a w⟩
      · rw [mem_incident] at heM
        induction e using Sym2.ind with
        | _ u₁ u₂ =>
          rw [Sym2.mem_iff] at heM
          rcases heM.2 with rfl | rfl
          · exact mem_incident.mpr ⟨hall u₂ heM.1, Sym2.mem_mk_left _ _⟩
          · exact mem_incident.mpr ⟨by rw [Sym2.eq_swap]; exact hall u₁ (by rw [Sym2.eq_swap]; exact heM.1), Sym2.mem_mk_right _ _⟩
    have hnot : s(a, w) ∉ incident M w := fun h => haw_notM (mem_incident.mp h).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hcard
    have hdegO := hO.1.2 w
    unfold deg at hdegw hdegO
    omega
  obtain ⟨x, hwx_M, hwx_notO⟩ := hex_x
  have hne_edges : s(a, w) ≠ s(w, x) := fun heq => haw_notM (heq ▸ hwx_M)
  let S : Finset (Sym2 V) := {s(a, w), s(w, x)}
  have hM'_eq : symmDiff M S = insert s(a, w) (M.erase s(w, x)) :=
    symmDiff_pair_eq_insert_erase haw_notM hwx_M
  have haw_notMerase : s(a, w) ∉ M.erase s(w, x) := fun h => haw_notM (Finset.mem_of_mem_erase h)
  have hndH : NoDiag (M ∪ O) := noDiag_union hndM hndO
  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_union_right _ haw_O
    · exact Finset.mem_union_left _ hwx_M
  · simp [S, Finset.card_pair hne_edges]
  · -- All endpoints `{a, w, x}` are in `ball (M ∪ O) a 3` (actually radius 2!).
    intro e he v hv
    have ha0 : a ∈ ball (M ∪ O) a 0 := mem_ball_self _ a 0
    have hw1 : w ∈ ball (M ∪ O) a 1 := mem_ball_succ_of_adj hndH ha0 (Finset.mem_union_right _ haw_O)
    have hx2 : x ∈ ball (M ∪ O) a 2 := mem_ball_succ_of_adj hndH hw1 (Finset.mem_union_left _ hwx_M)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rw [Sym2.mem_iff] at hv
      rcases hv with hv | hv
      · rw [hv]; exact ball_mono _ a (by omega) ha0
      · rw [hv]; exact ball_mono _ a (by omega) hw1
    · rw [Sym2.mem_iff] at hv
      rcases hv with hv | hv
      · rw [hv]; exact ball_mono _ a (by omega) hw1
      · rw [hv]; exact ball_mono _ a (by omega) hx2
  · -- `IsCFreeTwoMatching L G (symmDiff M S)`
    have hM'G : symmDiff M S ⊆ G.edgeFinset := by
      apply symmDiff_subset_of_subset hM.1.1
      intro e he
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hO.1.1 haw_O
      · exact hM.1.1 hwx_M
    have hndM' : NoDiag (symmDiff M S) := noDiag_of_subset_edgeFinset hM'G
    refine ⟨⟨hM'G, fun v => ?_⟩, ?_⟩
    · rw [hM'_eq, deg_insert_of_not_mem haw_notMerase v]
      have her := deg_erase_of_mem hwx_M v
      by_cases hvw : v = w
      · rw [hvw] at her ⊢
        have hm1 : w ∈ s(a, w) := Sym2.mem_mk_right a w
        have hm2 : w ∈ s(w, x) := Sym2.mem_mk_left w x
        simp only [hm1, hm2, ↓reduceIte] at her ⊢
        omega
      · by_cases hva : v = a
        · rw [hva] at her ⊢
          have hm1 : a ∈ s(a, w) := Sym2.mem_mk_left a w
          simp only [hm1, ↓reduceIte]
          omega
        · have hm1 : v ∉ s(a, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hva, hvw⟩
          simp only [hm1, ↓reduceIte]
          have := hM.1.2 v; omega
    · rintro ⟨v, p, hp, hodd, hlen⟩
      -- `s(a, w)` is a bridge between `P.toFinset` and `(P.toFinset)ᶜ`!
      have hnot_aw : s(a, w) ∉ p.edges := by
        apply bridge_not_in_cycle hndM' (C := P.toFinset)
          (List.mem_toFinset.mpr haP) (by simpa using hwP) _ p hp
        intro u hu u' hu' huu'
        rw [hM'_eq, Finset.mem_insert] at huu'
        rcases huu' with heq | hm
        · exact heq
        · exact False.elim (hu' (List.mem_toFinset.mpr
            (isPathList_closed hndM hM.1.2 hP (List.mem_toFinset.mp hu) (Finset.mem_of_mem_erase hm))))
      -- Therefore every edge of `p` is in `M.erase s(w, x) ⊆ M`!
      have htransfer : ∀ {u₁ u₂ : V} (q : (toSimpleGraph (symmDiff M S)).Walk u₁ u₂),
          s(a, w) ∉ q.edges →
          ∃ q' : (toSimpleGraph M).Walk u₁ u₂, q'.length = q.length ∧ q'.support = q.support ∧ q'.edges = q.edges := by
        intro u₁ u₂ q
        induction q with
        | nil => intro _; exact ⟨SimpleGraph.Walk.nil, rfl, rfl, rfl⟩
        | cons hadj q' ih =>
          rename_i x₁ x₂ x₃
          intro hq
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hq
          push Not at hq
          have hadjM : (toSimpleGraph M).Adj x₁ x₂ := by
            rw [toSimpleGraph_adj_iff hndM]
            have h1 := (toSimpleGraph_adj_iff hndM').mp hadj
            rw [hM'_eq, Finset.mem_insert] at h1
            exact Finset.mem_of_mem_erase (h1.resolve_left (Ne.symm hq.1))
          obtain ⟨r, hrlen, hrsupp, hredges⟩ := ih hq.2
          exact ⟨SimpleGraph.Walk.cons hadjM r, by simp [hrlen], by simp [hrsupp], by simp [hredges]⟩
      obtain ⟨q, hqlen, hqsupp, hqedges⟩ := htransfer p hnot_aw
      have hq_cyc : q.IsCycle := by
        rw [SimpleGraph.Walk.isCycle_def]
        refine ⟨⟨by rw [hqedges]; exact hp.edges_nodup⟩, ?_, ?_⟩
        · intro hnil; rw [hnil] at hqlen; have := hp.three_le_length; simp at hqlen; omega
        · rw [hqsupp]; exact hp.support_nodup
      exact hM.2 ⟨v, q, hq_cyc, by rwa [hqlen], by omega⟩
  · rw [hM'_eq, Finset.card_insert_of_notMem haw_notMerase, Finset.card_erase_add_one hwx_M]
  · exact symmDiff_pair_inter_card_gt haw_notM hwx_M haw_O hwx_notO

/-! ### Op 1b & Op 2b/2c/2d: Same-Path Swaps -/

/-- **Op 1b (Closing an even path or long odd path)**: if `P` is a path of `M` with `L_len ≥ 3`,
`s(P[0], P[n-1]) ∈ O \ M`, and either `Even P.length` or `2 * L + 1 ≤ P.length`,
then `S = {s(P[0], P[n-1])}` is an `ImprovingSwap` (`|S| = 1`). -/
lemma op1_close_path {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    {P : List V} (hP : IsPathList M P) (h3 : 3 ≤ P.length)
    (he_O : s(P[0]'(by omega), P[P.length - 1]'(by omega)) ∈ O)
    (he_notM : s(P[0]'(by omega), P[P.length - 1]'(by omega)) ∉ M)
    (hpar : Even P.length ∨ 2 * L + 1 ≤ P.length) :
    ImprovingSwap L G M O {s(P[0]'(by omega), P[P.length - 1]'(by omega))} := by
  let e := s(P[0]'(by omega), P[P.length - 1]'(by omega))
  have hndM : NoDiag M := noDiag_of_subset_edgeFinset hM.1.1
  have hM'_eq : symmDiff M {e} = insert e M :=
    symmDiff_singleton_eq_insert he_notM
  have hdeg0 : deg M (P[0]'(by omega)) = 1 := by
    rcases hP.deg_first with ⟨h1, _⟩ | ⟨_, hd⟩ <;> omega
  have hdeglast : deg M (P[P.length - 1]'(by omega)) = 1 := by
    rcases hP.deg_last with ⟨h1, _⟩ | ⟨_, hd⟩ <;> omega
  have hdegM' : ∀ v ∈ P.toFinset, deg (symmDiff M {e}) v ≤ 2 := by
    intro v _
    rw [hM'_eq, deg_insert_of_not_mem he_notM v]
    split_ifs with hv
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> omega
    · have := hM.1.2 v; omega
  have hC' : IsCycleList (symmDiff M {e}) P := by
    refine ⟨h3, hP.nodup, fun i hi => ?_⟩
    rw [hM'_eq, Finset.mem_insert]
    by_cases hi1 : i + 1 < P.length
    · right
      have hmod : (i + 1) % P.length = i + 1 := Nat.mod_eq_of_lt hi1
      simpa only [hmod] using hP.adj i hi1
    · left
      have hil : i = P.length - 1 := by omega
      subst hil
      have hmod : (P.length - 1 + 1) % P.length = 0 := by
        have : P.length - 1 + 1 = P.length := by omega
        rw [this, Nat.mod_self]
      simp only [hmod]
      exact Sym2.eq_swap
  refine ⟨by intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact Finset.mem_union_right _ he_O,
          by simp, ?_, ?_⟩
  · apply local_modify_isCFree hM (by intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact hO.1.1 he_O)
      (C := P.toFinset)
      (fun u hu w huw => List.mem_toFinset.mpr (isPathList_closed hndM hM.1.2 hP (List.mem_toFinset.mp hu) huw))
      (fun x hx v hv => by
        rw [Finset.mem_singleton] at hx; subst hx
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
      hdegM'
    intro v hv p hp hodd hlen
    have hM'G : symmDiff M {e} ⊆ G.edgeFinset :=
      symmDiff_subset_of_subset hM.1.1 (by intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact hO.1.1 he_O)
    have hdeg_all : ∀ w, deg (symmDiff M {e}) w ≤ 2 := by
      intro w
      by_cases hw : w ∈ P.toFinset
      · exact hdegM' w hw
      · rw [deg_symmDiff_eq_of_disjoint_incident]
        · exact hM.1.2 w
        · intro x hx hwx; rw [Finset.mem_singleton] at hx; subst hx
          rw [Sym2.mem_iff] at hwx
          rcases hwx with rfl | rfl <;> exact hw (List.mem_toFinset.mpr (List.getElem_mem _))
    have hpeq := cycleList_cycle_length (noDiag_of_subset_edgeFinset hM'G) hdeg_all hC' (List.mem_toFinset.mp hv) p hp
    rcases hpar with heven | hbig
    · rw [hpeq] at hodd
      exact Nat.not_even_iff_odd.mpr hodd heven
    · omega
  · rw [hM'_eq, Finset.card_insert_of_notMem he_notM]; omega

/-- **Op 2b (Path Prefix Reversal)**: on path `P`, if `s(P[0], P[j]) ∈ O \ M` (`2 ≤ j ≤ P.length - 2`)
and `s(P[j - 1], P[j]) ∉ O`, then `S = {s(P[0], P[j]), s(P[j - 1], P[j])}` is a `GoodExchange`
anchored at `P[0]` (reorders `P` into `(P.take j).reverse ++ P.drop j`). -/
lemma op2b_prefix_reverse {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    {P : List V} (hP : IsPathList M P) {j : ℕ} (hj2 : 2 ≤ j) (hj_lt : j + 1 < P.length)
    (he_O : s(P[0]'(by omega), P[j]'(by omega)) ∈ O)
    (hprev_notO : s(P[j - 1]'(by omega), P[j]'(by omega)) ∉ O) :
    HasGoodExchange L G M O (P[0]'(by omega)) := by
  have hndM : NoDiag M := noDiag_of_subset_edgeFinset hM.1.1
  have hndO : NoDiag O := noDiag_of_subset_edgeFinset hO.1.1
  have hndH : NoDiag (M ∪ O) := noDiag_union hndM hndO
  let e_add := s(P[0]'(by omega), P[j]'(by omega))
  let e_del := s(P[j - 1]'(by omega), P[j]'(by omega))
  have he_del_M : e_del ∈ M := by
    have := hP.adj (j - 1) (by omega)
    have heq : j - 1 + 1 = j := by omega
    simpa only [heq] using this
  have he_add_notM : e_add ∉ M := by
    intro hm
    have := isPathList_adj_idx hndM hM.1.2 hP (i := 0) (j := j) (by omega) (by omega) hm
    omega
  have hne_e : e_add ≠ e_del := fun heq => he_add_notM (heq ▸ he_del_M)
  let S : Finset (Sym2 V) := {e_add, e_del}
  have hM'_eq : symmDiff M S = insert e_add (M.erase e_del) :=
    symmDiff_pair_eq_insert_erase he_add_notM he_del_M
  have he_add_notMerase : e_add ∉ M.erase e_del := fun h => he_add_notM (Finset.mem_of_mem_erase h)
  -- Degrees in `M' = symmDiff M S`
  have hdeg0 : deg M (P[0]'(by omega)) = 1 := by
    rcases hP.deg_first with ⟨h1, _⟩ | ⟨_, hd⟩ <;> omega
  have hdeglast : deg M (P[P.length - 1]'(by omega)) = 1 := by
    rcases hP.deg_last with ⟨h1, _⟩ | ⟨_, hd⟩ <;> omega
  have hdeg_all : ∀ v, deg (symmDiff M S) v ≤ 2 := by
    intro v
    rw [hM'_eq, deg_insert_of_not_mem he_add_notMerase v]
    have her := deg_erase_of_mem he_del_M v
    by_cases hvj : v = P[j]'(by omega)
    · rw [hvj] at her ⊢
      have hm1 : P[j]'(by omega) ∈ e_add := Sym2.mem_mk_right _ _
      have hm2 : P[j]'(by omega) ∈ e_del := Sym2.mem_mk_right _ _
      simp only [hm1, hm2, ↓reduceIte] at her ⊢
      have := hM.1.2 (P[j]'(by omega)); omega
    · by_cases hv0 : v = P[0]'(by omega)
      · rw [hv0] at her ⊢
        have hm1 : P[0]'(by omega) ∈ e_add := Sym2.mem_mk_left _ _
        simp only [hm1, ↓reduceIte]
        omega
      · have hm1 : v ∉ e_add := by rw [Sym2.mem_iff]; push Not; exact ⟨hv0, hvj⟩
        simp only [hm1, ↓reduceIte]
        have := hM.1.2 v; omega
  -- New path `P' = (P.take j).reverse ++ P.drop j`!
  let P' : List V := (P.take j).reverse ++ P.drop j
  have hP'_len : P'.length = P.length := by
    simp [P', List.length_take, List.length_drop]; omega
  have hP'_fin : P'.toFinset = P.toFinset := by
    ext x
    simp only [P', List.mem_toFinset, List.mem_append, List.mem_reverse]
    constructor
    · rintro (h | h)
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop h
    · intro hx
      have : x ∈ P.take j ++ P.drop j := by rwa [List.take_append_drop]
      exact List.mem_append.mp this
  have hP'_nd : P'.Nodup := by
    have hperm : P'.Perm P := by
      have h1 : List.Perm P' (P.take j ++ P.drop j) :=
        List.Perm.append_right _ (List.reverse_perm _)
      rwa [List.take_append_drop] at h1
    exact hperm.nodup_iff.mpr hP.nodup
  have hP'_get : ∀ i (hi : i < P.length),
      P'[i]'(by omega) = if h : i < j then P[j - 1 - i]'(by omega) else P[i]'hi := by
    intro i hi
    have htk : (P.take j).reverse.length = j := by simp [List.length_take]; omega
    split_ifs with h
    · rw [List.getElem_append_left (by omega : i < (P.take j).reverse.length)]
      rw [List.getElem_reverse]
      rw [List.getElem_take]
      congr 1; simp [List.length_take]; omega
    · rw [List.getElem_append_right (by omega : (P.take j).reverse.length ≤ i)]
      rw [List.getElem_drop]
      congr 1; omega
  have hP'_isPath : IsPathList (symmDiff M S) P' := by
    refine ⟨List.ne_nil_of_length_pos (by omega), hP'_nd, ?_, ?_, ?_⟩
    · intro i hi
      have hi1 : i + 1 < P.length := by omega
      rw [hP'_get i (by omega), hP'_get (i + 1) hi1]
      rw [hM'_eq, Finset.mem_insert, Finset.mem_erase]
      by_cases h1 : i + 1 < j
      · have h0 : i < j := by omega
        simp only [h0, h1, ↓reduceDIte]
        right
        refine ⟨?_, ?_⟩
        · intro heq
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · have := (List.Nodup.getElem_inj_iff hP.nodup).mp hb; omega
          · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
        · have := hP.adj (j - 1 - (i + 1)) (by omega)
          have heq : j - 1 - (i + 1) + 1 = j - 1 - i := by omega
          simp only [heq] at this
          rwa [Sym2.eq_swap]
      · by_cases h0 : i < j
        · -- `i = j - 1`: connects `P[0]` to `P[j]`, which is `e_add`!
          have hij : i = j - 1 := by omega
          simp only [h0, h1, ↓reduceDIte]
          left
          have hsub0 : j - 1 - i = 0 := by omega
          have hi1j : i + 1 = j := by omega
          simp only [hsub0, hi1j, e_add]
        · -- `i ≥ j`: edge `s(P[i], P[i + 1]) ∈ M`, distinct from `e_del = s(P[j - 1], P[j])`.
          simp only [h0, h1, ↓reduceDIte]
          right
          refine ⟨?_, hP.adj i hi1⟩
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
          · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
          · have := (List.Nodup.getElem_inj_iff hP.nodup).mp hb; omega
    · right
      refine ⟨by omega, ?_⟩
      have h0 : P'[0]'(by omega) = P[j - 1]'(by omega) := by
        rw [hP'_get 0 (by omega)]; simp [show 0 < j by omega]
      rw [h0, hM'_eq, deg_insert_of_not_mem he_add_notMerase]
      have hnot_add : P[j - 1]'(by omega) ∉ e_add := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
      have her := deg_erase_of_mem he_del_M (P[j - 1]'(by omega))
      have hm_del : P[j - 1]'(by omega) ∈ e_del := Sym2.mem_mk_left _ _
      have hd2 := (isPathList_deg_interior hndM hM.1.2 hP (i := j - 1) (by omega) (by omega)).1
      simp only [hnot_add, ↓reduceIte]
      simp only [hm_del, ↓reduceIte] at her
      omega
    · right
      refine ⟨by omega, ?_⟩
      have hlast : P'[P'.length - 1]'(by omega) = P[P.length - 1]'(by omega) := by
        rw [hP'_get (P'.length - 1) (by omega), dite_eq_right (by omega : ¬ P'.length - 1 < j)]
        congr 1; omega
      rw [hlast, hM'_eq, deg_insert_of_not_mem he_add_notMerase]
      have hnot_add : P[P.length - 1]'(by omega) ∉ e_add := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
      have hnot_del : P[P.length - 1]'(by omega) ∉ e_del := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
      have her := deg_erase_of_mem he_del_M (P[P.length - 1]'(by omega))
      simp only [hnot_add, ↓reduceIte]
      simp only [hnot_del, ↓reduceIte] at her
      omega
  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_union_right _ he_O
    · exact Finset.mem_union_left _ he_del_M
  · simp [S, Finset.card_pair hne_e]
  · intro e he v hv
    have h0 : P[0]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) 0 := mem_ball_self _ _ 0
    have hj1 : P[j]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) 1 :=
      mem_ball_succ_of_adj hndH h0 (Finset.mem_union_right _ he_O)
    have hjm2 : P[j - 1]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) 2 :=
      mem_ball_succ_of_adj hndH hj1 (Finset.mem_union_left _ (by rw [Sym2.eq_swap]; exact he_del_M))
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact ball_mono _ _ (by omega) h0
      · exact ball_mono _ _ (by omega) hj1
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact ball_mono _ _ (by omega) hjm2
      · exact ball_mono _ _ (by omega) hj1
  · have hSG : S ⊆ G.edgeFinset := by
      intro e he
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hO.1.1 he_O
      · exact hM.1.1 he_del_M
    apply local_modify_isCFree hM hSG
      (C := P.toFinset)
      (fun u hu w huw => List.mem_toFinset.mpr (isPathList_closed hndM hM.1.2 hP (List.mem_toFinset.mp hu) huw))
      (fun e he v hv => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> rw [Sym2.mem_iff] at hv <;>
          rcases hv with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
      (fun v _ => hdeg_all v)
    intro v hv p hp _ _
    have hM'G : symmDiff M S ⊆ G.edgeFinset := symmDiff_subset_of_subset hM.1.1 hSG
    have hv' : v ∈ P' := by rw [← List.mem_toFinset, hP'_fin]; exact hv
    exact pathList_no_cycle (noDiag_of_subset_edgeFinset hM'G) hdeg_all hP'_isPath hv' p hp
  · rw [hM'_eq, Finset.card_insert_of_notMem he_add_notMerase, Finset.card_erase_add_one he_del_M]
  · exact symmDiff_pair_inter_card_gt he_add_notM he_del_M he_O hprev_notO

/-- **Op 2c (Even-Cycle Pinch)**: on path `P`, if `s(P[0], P[j]) ∈ O \ M` (`2 ≤ j ≤ P.length - 2`),
`Odd j`, and `s(P[j], P[j + 1]) ∉ O`, then `S = {s(P[0], P[j]), s(P[j], P[j + 1])}` is a
`GoodExchange` anchored at `P[0]` (splits `P` into even cycle `P.take (j + 1)` and path `P.drop (j + 1)`). -/
lemma op2c_even_pinch {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    {P : List V} (hP : IsPathList M P) {j : ℕ} (hj2 : 2 ≤ j) (hj_lt : j + 1 < P.length)
    (hj_odd : Odd j)
    (he_O : s(P[0]'(by omega), P[j]'(by omega)) ∈ O)
    (hnext_notO : s(P[j]'(by omega), P[j + 1]'hj_lt) ∉ O) :
    HasGoodExchange L G M O (P[0]'(by omega)) := by
  have hndM : NoDiag M := noDiag_of_subset_edgeFinset hM.1.1
  have hndO : NoDiag O := noDiag_of_subset_edgeFinset hO.1.1
  have hndH : NoDiag (M ∪ O) := noDiag_union hndM hndO
  let e_add := s(P[0]'(by omega), P[j]'(by omega))
  let e_del := s(P[j]'(by omega), P[j + 1]'hj_lt)
  have he_del_M : e_del ∈ M := hP.adj j hj_lt
  have he_add_notM : e_add ∉ M := by
    intro hm
    have := isPathList_adj_idx hndM hM.1.2 hP (i := 0) (j := j) (by omega) (by omega) hm
    omega
  have hne_e : e_add ≠ e_del := fun heq => he_add_notM (heq ▸ he_del_M)
  let S : Finset (Sym2 V) := {e_add, e_del}
  have hM'_eq : symmDiff M S = insert e_add (M.erase e_del) :=
    symmDiff_pair_eq_insert_erase he_add_notM he_del_M
  have he_add_notMerase : e_add ∉ M.erase e_del := fun h => he_add_notM (Finset.mem_of_mem_erase h)
  have hdeg0 : deg M (P[0]'(by omega)) = 1 := by
    rcases hP.deg_first with ⟨h1, _⟩ | ⟨_, hd⟩ <;> omega
  have hdeglast : deg M (P[P.length - 1]'(by omega)) = 1 := by
    rcases hP.deg_last with ⟨h1, _⟩ | ⟨_, hd⟩ <;> omega
  have hdeg_all : ∀ v, deg (symmDiff M S) v ≤ 2 := by
    intro v
    rw [hM'_eq, deg_insert_of_not_mem he_add_notMerase v]
    have her := deg_erase_of_mem he_del_M v
    by_cases hvj : v = P[j]'(by omega)
    · rw [hvj] at her ⊢
      have hm1 : P[j]'(by omega) ∈ e_add := Sym2.mem_mk_right _ _
      have hm2 : P[j]'(by omega) ∈ e_del := Sym2.mem_mk_left _ _
      simp only [hm1, hm2, ↓reduceIte] at her ⊢
      have := hM.1.2 (P[j]'(by omega)); omega
    · by_cases hv0 : v = P[0]'(by omega)
      · rw [hv0] at her ⊢
        have hm1 : P[0]'(by omega) ∈ e_add := Sym2.mem_mk_left _ _
        simp only [hm1, ↓reduceIte]
        omega
      · have hm1 : v ∉ e_add := by rw [Sym2.mem_iff]; push Not; exact ⟨hv0, hvj⟩
        simp only [hm1, ↓reduceIte]
        have := hM.1.2 v; omega
  -- `Q' = P.take (j + 1)` is an EVEN cycle of length `j + 1` in `M'`, and `R' = P.drop (j + 1)` is a path in `M'`!
  let Q' : List V := P.take (j + 1)
  let R' : List V := P.drop (j + 1)
  have hQ'_len : Q'.length = j + 1 := by simp [Q', List.length_take]; omega
  have hR'_len : R'.length = P.length - (j + 1) := by simp [R', List.length_drop]
  have hQ'_cyc : IsCycleList (symmDiff M S) Q' := by
    refine ⟨by omega, hP.nodup.take, fun i hi => ?_⟩
    rw [hM'_eq, Finset.mem_insert, Finset.mem_erase]
    by_cases hi1 : i + 1 < j + 1
    · right
      have hmod : (i + 1) % Q'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, Q', List.getElem_take]
      refine ⟨?_, hP.adj i (by omega)⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
      · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
      · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
    · left
      have hij : i = j := by omega
      have hmod : (i + 1) % Q'.length = 0 := by rw [hij, hQ'_len, Nat.mod_self]
      rw [show Q'[(i + 1) % Q'.length]'(Nat.mod_lt _ (by omega)) = Q'[0]'(by omega) by congr 1]
      simp only [Q', List.getElem_take, hij]
      exact Sym2.eq_swap
  have hR'_path : IsPathList (symmDiff M S) R' := by
    refine ⟨List.ne_nil_of_length_pos (by omega), hP.nodup.drop, ?_, ?_, ?_⟩
    · intro i hi
      rw [hM'_eq, Finset.mem_insert, Finset.mem_erase]
      right
      simp only [R', List.getElem_drop]
      have hidx : j + 1 + (i + 1) = j + 1 + i + 1 := by omega
      refine ⟨?_, by simpa only [hidx] using hP.adj (j + 1 + i) (by omega)⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
      · have := (List.Nodup.getElem_inj_iff hP.nodup).mp hb; omega
    · have h0_eq : R'[0]'(by omega) = P[j + 1]'hj_lt := by simp [R', List.getElem_drop]
      have hnot_add : P[j + 1]'hj_lt ∉ e_add := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup hj_lt (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup hj_lt (by omega) (by omega)⟩
      have hm_del : P[j + 1]'hj_lt ∈ e_del := Sym2.mem_mk_right _ _
      have her := deg_erase_of_mem he_del_M (P[j + 1]'hj_lt)
      simp only [hm_del, ↓reduceIte] at her
      by_cases hR1 : R'.length = 1
      · left
        refine ⟨hR1, ?_⟩
        rw [h0_eq, hM'_eq, deg_insert_of_not_mem he_add_notMerase]
        simp only [hnot_add, ↓reduceIte]
        have hlast_eq : j + 1 = P.length - 1 := by omega
        have hd1 : deg M (P[j + 1]'hj_lt) = 1 := by simpa [hlast_eq] using hdeglast
        omega
      · right
        refine ⟨by omega, ?_⟩
        rw [h0_eq, hM'_eq, deg_insert_of_not_mem he_add_notMerase]
        simp only [hnot_add, ↓reduceIte]
        have hd2 := (isPathList_deg_interior hndM hM.1.2 hP (i := j + 1) (by omega) (by omega)).1
        omega
    · have hlast_eq : R'[R'.length - 1]'(by omega) = P[P.length - 1]'(by omega) := by
        simp only [R', List.getElem_drop]; congr 1; simp only [List.length_drop]; omega
      have hnot_add : P[P.length - 1]'(by omega) ∉ e_add := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
      by_cases hR1 : R'.length = 1
      · left
        refine ⟨hR1, ?_⟩
        rw [hlast_eq, hM'_eq, deg_insert_of_not_mem he_add_notMerase]
        simp only [hnot_add, ↓reduceIte]
        have hm_del : P[P.length - 1]'(by omega) ∈ e_del := by
          have : P.length - 1 = j + 1 := by omega
          simp only [this, e_del, Sym2.mem_mk_right]
        have her := deg_erase_of_mem he_del_M (P[P.length - 1]'(by omega))
        simp only [hm_del, ↓reduceIte] at her
        omega
      · right
        refine ⟨by omega, ?_⟩
        rw [hlast_eq, hM'_eq, deg_insert_of_not_mem he_add_notMerase]
        simp only [hnot_add, ↓reduceIte]
        have hnot_del : P[P.length - 1]'(by omega) ∉ e_del := by
          rw [Sym2.mem_iff]; push Not
          exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
                 list_getElem_ne_of_nodup hP.nodup (by omega) hj_lt (by omega)⟩
        have her := deg_erase_of_mem he_del_M (P[P.length - 1]'(by omega))
        simp only [hnot_del, ↓reduceIte] at her
        omega
  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_union_right _ he_O
    · exact Finset.mem_union_left _ he_del_M
  · simp [S, Finset.card_pair hne_e]
  · intro e he v hv
    have h0 : P[0]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) 0 := mem_ball_self _ _ 0
    have hj1 : P[j]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) 1 :=
      mem_ball_succ_of_adj hndH h0 (Finset.mem_union_right _ he_O)
    have hjp2 : P[j + 1]'hj_lt ∈ ball (M ∪ O) (P[0]'(by omega)) 2 :=
      mem_ball_succ_of_adj hndH hj1 (Finset.mem_union_left _ he_del_M)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact ball_mono _ _ (by omega) h0
      · exact ball_mono _ _ (by omega) hj1
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact ball_mono _ _ (by omega) hj1
      · exact ball_mono _ _ (by omega) hjp2
  · have hSG : S ⊆ G.edgeFinset := by
      intro e he
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hO.1.1 he_O
      · exact hM.1.1 he_del_M
    apply local_modify_isCFree hM hSG
      (C := P.toFinset)
      (fun u hu w huw => List.mem_toFinset.mpr (isPathList_closed hndM hM.1.2 hP (List.mem_toFinset.mp hu) huw))
      (fun e he v hv => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> rw [Sym2.mem_iff] at hv <;>
          rcases hv with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
      (fun v _ => hdeg_all v)
    intro v hv p hp hodd _
    have hM'G : symmDiff M S ⊆ G.edgeFinset := symmDiff_subset_of_subset hM.1.1 hSG
    have hvQR : v ∈ Q' ∨ v ∈ R' := by
      have : v ∈ P.take (j + 1) ++ P.drop (j + 1) := by
        rw [List.take_append_drop]; exact List.mem_toFinset.mp hv
      exact List.mem_append.mp this
    rcases hvQR with hvQ | hvR
    · have hlen_eq := cycleList_cycle_length (noDiag_of_subset_edgeFinset hM'G) hdeg_all hQ'_cyc hvQ p hp
      rw [hlen_eq, hQ'_len] at hodd
      obtain ⟨k, hk⟩ := hj_odd
      obtain ⟨m, hm⟩ := hodd
      omega
    · exact pathList_no_cycle (noDiag_of_subset_edgeFinset hM'G) hdeg_all hR'_path hvR p hp
  · rw [hM'_eq, Finset.card_insert_of_notMem he_add_notMerase, Finset.card_erase_add_one he_del_M]
  · exact symmDiff_pair_inter_card_gt he_add_notM he_del_M he_O hnext_notO

/-- **Op 2d (Short Odd Path Close-and-Break)**: on path `P` with `3 ≤ P.length ≤ 9` and `Odd P.length`,
if `s(P[0], P[P.length - 1]) ∈ O \ M`, then since `O` has no odd cycle, some edge `s(P[i], P[i + 1])`
is not in `O`, and swapping `{s(P[0], P[P.length - 1]), s(P[i], P[i + 1])}` is a `GoodExchange`
anchored at `P[0]`. -/
lemma op2d_short_odd_path {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    {P : List V} (hP : IsPathList M P) (h3 : 3 ≤ P.length) (h9 : P.length ≤ 9)
    (hodd_P : Odd P.length)
    (he_O : s(P[0]'(by omega), P[P.length - 1]'(by omega)) ∈ O)
    (he_notM : s(P[0]'(by omega), P[P.length - 1]'(by omega)) ∉ M) :
    HasGoodExchange L G M O (P[0]'(by omega)) := by
  have hndM : NoDiag M := noDiag_of_subset_edgeFinset hM.1.1
  have hndO : NoDiag O := noDiag_of_subset_edgeFinset hO.1.1
  have hndH : NoDiag (M ∪ O) := noDiag_union hndM hndO
  -- Since `O` has no odd cycle, at least one edge `s(P[i], P[i + 1])` of `P` is NOT in `O`.
  have hex_i : ∃ i, ∃ hi : i + 1 < P.length, s(P[i]'(by omega), P[i + 1]'hi) ∉ O := by
    by_contra hall
    push Not at hall
    have hCO : IsCycleList O P := by
      refine ⟨h3, hP.nodup, fun i hi => ?_⟩
      by_cases hi1 : i + 1 < P.length
      · have hmod : (i + 1) % P.length = i + 1 := Nat.mod_eq_of_lt hi1
        simpa only [hmod] using hall i hi1
      · have hil : i = P.length - 1 := by omega
        subst hil
        have hmod : (P.length - 1 + 1) % P.length = 0 := by
          have : P.length - 1 + 1 = P.length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod]
        rw [Sym2.eq_swap]; exact he_O
    obtain ⟨p, hp, hplen, _⟩ := isCycleList_exists_cycle hndO hCO
    exact hO.2 ⟨P[0]'(by omega), p, hp, by rwa [hplen]⟩
  obtain ⟨i, hi, hi_notO⟩ := hex_i
  let e_add := s(P[0]'(by omega), P[P.length - 1]'(by omega))
  let e_del := s(P[i]'(by omega), P[i + 1]'hi)
  have he_del_M : e_del ∈ M := hP.adj i hi
  have hne_e : e_add ≠ e_del := by
    intro heq; apply he_notM; change e_add ∈ M; rw [heq]; exact he_del_M
  let S : Finset (Sym2 V) := {e_add, e_del}
  have hM'_eq : symmDiff M S = (insert e_add M).erase e_del :=
    symmDiff_pair_eq_erase_insert he_notM he_del_M
  have hM'_eq2 : symmDiff M S = insert e_add (M.erase e_del) :=
    symmDiff_pair_eq_insert_erase he_notM he_del_M
  have he_add_notMerase : e_add ∉ M.erase e_del := fun h => he_notM (Finset.mem_of_mem_erase h)
  -- In `M1 = insert e_add M`, `P` is a cycle `IsCycleList M1 P`, and `M' = M1.erase e_del` turns `P` into a path!
  let M1 := insert e_add M
  have hndM1 : NoDiag M1 := by
    intro e he
    rw [Finset.mem_insert] at he
    rcases he with rfl | hm
    · exact hndO e_add he_O
    · exact hndM e hm
  have hdeg0 : deg M (P[0]'(by omega)) = 1 := by
    rcases hP.deg_first with ⟨h1, _⟩ | ⟨_, hd⟩ <;> omega
  have hdeglast : deg M (P[P.length - 1]'(by omega)) = 1 := by
    rcases hP.deg_last with ⟨h1, _⟩ | ⟨_, hd⟩ <;> omega
  have hdegM1 : ∀ v, deg M1 v ≤ 2 := by
    intro v
    rw [deg_insert_of_not_mem he_notM v]
    split_ifs with hv
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> omega
    · have := hM.1.2 v; omega
  have hC1 : IsCycleList M1 P := by
    refine ⟨h3, hP.nodup, fun k hk => ?_⟩
    rw [Finset.mem_insert]
    by_cases hk1 : k + 1 < P.length
    · right
      have hmod : (k + 1) % P.length = k + 1 := Nat.mod_eq_of_lt hk1
      simpa only [hmod] using hP.adj k hk1
    · left
      have hkl : k = P.length - 1 := by omega
      subst hkl
      have hmod : (P.length - 1 + 1) % P.length = 0 := by
        have : P.length - 1 + 1 = P.length := by omega
        rw [this, Nat.mod_self]
      simp only [hmod]
      exact Sym2.eq_swap
  have he_del_in_C1 : e_del ∈ compEdges M1 P.toFinset :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem he_del_M, P[i]'(by omega),
      List.mem_toFinset.mpr (List.getElem_mem _), Sym2.mem_mk_left _ _⟩
  obtain ⟨P', hP'fin, hP'_path⟩ := isCycleList_erase_edge_isPathList hndM1 hdegM1 hC1 he_del_in_C1
  have hdegM' : ∀ v, deg (symmDiff M S) v ≤ 2 := by
    intro v
    rw [hM'_eq]
    exact (deg_mono (Finset.erase_subset e_del M1) v).trans (hdegM1 v)
  -- Every vertex `P[k]` (`k < P.length ≤ 9`) is in `ball (M ∪ O) P[0] 4`!
  have hall_ball : ∀ k (hk : k < P.length), P[k]'hk ∈ ball (M ∪ O) (P[0]'(by omega)) 4 := by
    have hfwd : ∀ k (hk : k < P.length), P[k]'hk ∈ ball (M ∪ O) (P[0]'(by omega)) k := by
      intro k
      induction k with
      | zero => intro _; exact mem_ball_self _ _ 0
      | succ k ih =>
        intro hk
        exact mem_ball_succ_of_adj hndH (ih (by omega)) (Finset.mem_union_left _ (hP.adj k hk))
    have hbwd : ∀ d (hd : d < P.length),
        P[P.length - 1 - d]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) (1 + d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa using mem_ball_succ_of_adj hndH (mem_ball_self _ _ 0) (Finset.mem_union_right _ he_O)
      | succ d ih =>
        intro hd
        have hstep : s(P[P.length - 1 - d]'(by omega), P[P.length - 1 - (d + 1)]'(by omega)) ∈ M := by
          have := hP.adj (P.length - 1 - (d + 1)) (by omega)
          have heq : P.length - 1 - (d + 1) + 1 = P.length - 1 - d := by omega
          simp only [heq] at this
          rwa [Sym2.eq_swap]
        have h1 := mem_ball_succ_of_adj hndH (ih (by omega)) (Finset.mem_union_left _ hstep)
        have heq : 1 + d + 1 = 1 + (d + 1) := by omega
        rwa [heq] at h1
    intro k hk
    by_cases hk4 : k ≤ 4
    · exact ball_mono _ _ hk4 (hfwd k hk)
    · have hd : P.length - 1 - k < P.length := by omega
      have h1 := hbwd (P.length - 1 - k) hd
      have hidx : P.length - 1 - (P.length - 1 - k) = k := by omega
      simp only [hidx] at h1
      exact ball_mono _ _ (by omega) h1
  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_union_right _ he_O
    · exact Finset.mem_union_left _ he_del_M
  · simp [S, Finset.card_pair hne_e]
  · intro e he v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> rw [Sym2.mem_iff] at hv <;> rcases hv with rfl | rfl
    · exact hall_ball 0 (by omega)
    · exact hall_ball (P.length - 1) (by omega)
    · exact hall_ball i (by omega)
    · exact hall_ball (i + 1) hi
  · have hSG : S ⊆ G.edgeFinset := by
      intro e he
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact hO.1.1 he_O
      · exact hM.1.1 he_del_M
    apply local_modify_isCFree hM hSG
      (C := P.toFinset)
      (fun u hu w huw => List.mem_toFinset.mpr (isPathList_closed hndM hM.1.2 hP (List.mem_toFinset.mp hu) huw))
      (fun e he v hv => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> rw [Sym2.mem_iff] at hv <;>
          rcases hv with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
      (fun v _ => hdegM' v)
    intro v hv p hp _ _
    have hM'G : symmDiff M S ⊆ G.edgeFinset := symmDiff_subset_of_subset hM.1.1 hSG
    have hv' : v ∈ P' := by rw [← List.mem_toFinset, hP'fin]; exact hv
    have hP'_path' : IsPathList (symmDiff M S) P' := by rwa [hM'_eq]
    exact pathList_no_cycle (noDiag_of_subset_edgeFinset hM'G) hdegM' hP'_path' hv' p hp
  · rw [hM'_eq2, Finset.card_insert_of_notMem he_add_notMerase, Finset.card_erase_add_one he_del_M]
  · exact symmDiff_pair_inter_card_gt he_notM he_del_M he_O hi_notO

/-! ### Helper Lemmas for Part 2 -/

lemma isPathList_reverse {M : Finset (Sym2 V)} {P : List V} (hP : IsPathList M P) :
    IsPathList M P.reverse := by
  have hlen : P.reverse.length = P.length := List.length_reverse
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hP.ne_nil
  refine ⟨by simp [hP.ne_nil], List.nodup_reverse.mpr hP.nodup, ?_, ?_, ?_⟩
  · intro i hi
    rw [List.getElem_reverse, List.getElem_reverse]
    have := hP.adj (P.length - 1 - (i + 1)) (by omega)
    have heq : P.length - 1 - (i + 1) + 1 = P.length - 1 - i := by omega
    simp only [heq] at this
    rwa [Sym2.eq_swap]
  · have h0 : P.reverse[0]'(by omega) = P[P.length - 1]'(by omega) := by
      rw [List.getElem_reverse]; congr 1
    rw [h0, hlen]; exact hP.deg_last
  · have hl : P.reverse[P.reverse.length - 1]'(by omega) = P[0]'hpos := by
      rw [List.getElem_reverse]; congr 1; omega
    rw [hl, hlen]; exact hP.deg_first

lemma deg_ge_three_contradiction {O : Finset (Sym2 V)} (hO : NoDiag O) {v a b c : V}
    (hdeg : deg O v ≤ 2)
    (ha : s(v, a) ∈ O) (hb : s(v, b) ∈ O) (hc : s(v, c) ∈ O)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hsub : ({a, b, c} : Finset V) ⊆ neighbors O v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_neighbors_iff hO).mpr ha
    · exact (mem_neighbors_iff hO).mpr hb
    · exact (mem_neighbors_iff hO).mpr hc
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hle := Finset.card_le_card hsub
  rw [hcard, ← deg_eq_card_neighbors hO] at hle
  omega

lemma triangle_contradiction {G : SimpleGraph V} [DecidableRel G.Adj] {O : Finset (Sym2 V)}
    (hO : IsTwoECS G O) {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : s(a, b) ∈ O) (h2 : s(b, c) ∈ O) (h3 : s(a, c) ∈ O) : False := by
  have hndO : NoDiag O := noDiag_of_subset_edgeFinset hO.1.1
  have hC : IsCycleList O [a, b, c] := by
    refine ⟨by simp, by simp [hab, hac, hbc], fun i hi => ?_⟩
    simp only [List.length_cons, List.length_nil] at hi
    match i with
    | 0 => simpa using h1
    | 1 => simpa using h2
    | 2 => simpa [Sym2.eq_swap] using h3
  obtain ⟨p, hp, hplen, _⟩ := isCycleList_exists_cycle hndO hC
  exact hO.2 ⟨a, p, hp, by rw [hplen]; exact ⟨1, rfl⟩⟩

/-! ### Op 3 (Unified Even Path → Even Cycle, `|S| = 3`) and Op 4 (Unified Odd Path Double-Swap, `|S| = 4`) -/

/-- **Op 3 (Even Path → Even Cycle, `|S| = 3`)**: On any even-length path `P` (`4 ≤ P.length`,
`Even P.length`), if `2 ≤ j`, `j + 2 ≤ P.length`, `s(P[0], P[j]) ∈ O`, and
`s(P[j - 1], P[P.length - 1]) ∈ O`, then `S = {s(P[0], P[j]), s(P[j - 1], P[j]),
s(P[j - 1], P[P.length - 1])}` turns `P` into the even cycle `P.take j ++ (P.drop j).reverse`
and increases `|M|` by 1 (`ImprovingSwap`). -/
lemma op3_even_path_to_cycle {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    {P : List V} (hP : IsPathList M P) (h4 : 4 ≤ P.length) (heven : Even P.length)
    {j : ℕ} (hj2 : 2 ≤ j) (hj_lt : j + 2 ≤ P.length)
    (h0j : s(P[0]'(by omega), P[j]'(by omega)) ∈ O)
    (hjm_last : s(P[j - 1]'(by omega), P[P.length - 1]'(by omega)) ∈ O) :
    ImprovingSwap L G M O
      {s(P[0]'(by omega), P[j]'(by omega)),
       s(P[j - 1]'(by omega), P[j]'(by omega)),
       s(P[j - 1]'(by omega), P[P.length - 1]'(by omega))} := by
  have hndM : NoDiag M := noDiag_of_subset_edgeFinset hM.1.1
  let e1 := s(P[0]'(by omega), P[j]'(by omega))
  let e_del := s(P[j - 1]'(by omega), P[j]'(by omega))
  let e2 := s(P[j - 1]'(by omega), P[P.length - 1]'(by omega))
  have hm_del : e_del ∈ M := by
    have := hP.adj (j - 1) (by omega)
    have heq : j - 1 + 1 = j := by omega
    simpa only [heq] using this
  have hnot1 : e1 ∉ M := fun h => by
    have := isPathList_adj_idx hndM hM.1.2 hP (i := 0) (j := j) (by omega) (by omega) h; omega
  have hnot2 : e2 ∉ M := fun h => by
    have := isPathList_adj_idx hndM hM.1.2 hP (i := j - 1) (j := P.length - 1) (by omega) (by omega) h; omega
  have hne_12 : e1 ≠ e2 := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega) h
    · exact list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega) h
  have hne_1d : e1 ≠ e_del := fun h => hnot1 (h ▸ hm_del)
  have hne_2d : e2 ≠ e_del := fun h => hnot2 (h ▸ hm_del)
  let S : Finset (Sym2 V) := {e1, e_del, e2}
  have hM'_eq : symmDiff M S = insert e1 (insert e2 (M.erase e_del)) := by
    ext e
    simp only [S, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    by_cases h1 : e = e1
    · subst h1; simp [hnot1, hne_1d, hne_12]
    · by_cases h2 : e = e_del
      · subst h2; simp [hm_del, Ne.symm hne_1d, Ne.symm hne_2d]
      · by_cases h3 : e = e2
        · subst h3; simp [hnot2, Ne.symm hne_12, hne_2d]
        · simp [h1, h2, h3]
  have hnot2' : e2 ∉ M.erase e_del := fun h => hnot2 (Finset.mem_of_mem_erase h)
  have hnot1' : e1 ∉ insert e2 (M.erase e_del) := by
    rw [Finset.mem_insert, Finset.mem_erase]
    rintro (h | ⟨_, h⟩)
    · exact hne_12 h
    · exact hnot1 h
  have hSG : S ⊆ G.edgeFinset := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact hO.1.1 h0j
    · exact hM.1.1 hm_del
    · exact hO.1.1 hjm_last
  have hdeg0 : deg M (P[0]'(by omega)) = 1 := by
    rcases hP.deg_first with ⟨h, _⟩ | ⟨_, hd⟩ <;> omega
  have hdeglast : deg M (P[P.length - 1]'(by omega)) = 1 := by
    rcases hP.deg_last with ⟨h, _⟩ | ⟨_, hd⟩ <;> omega
  have hdeg_all : ∀ v, deg (symmDiff M S) v ≤ 2 := by
    intro v
    rw [hM'_eq, deg_insert_of_not_mem hnot1', deg_insert_of_not_mem hnot2']
    have her := deg_erase_of_mem hm_del v
    have hm := hM.1.2 v
    by_cases hv0 : v = P[0]'(by omega)
    · rw [hv0] at her ⊢
      have h1 : P[0]'(by omega) ∈ e1 := Sym2.mem_mk_left _ _
      have h2 : P[0]'(by omega) ∉ e2 := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
      simp only [h1, h2, ↓reduceIte]; omega
    · by_cases hvjm : v = P[j - 1]'(by omega)
      · rw [hvjm] at her hm ⊢
        have h1 : P[j - 1]'(by omega) ∉ e1 := by
          rw [Sym2.mem_iff]; push Not
          exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
                 list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
        have h2 : P[j - 1]'(by omega) ∈ e2 := Sym2.mem_mk_left _ _
        have h3 : P[j - 1]'(by omega) ∈ e_del := Sym2.mem_mk_left _ _
        simp only [h1, h2, h3, ↓reduceIte] at her ⊢; omega
      · by_cases hvj : v = P[j]'(by omega)
        · rw [hvj] at her hm ⊢
          have h1 : P[j]'(by omega) ∈ e1 := Sym2.mem_mk_right _ _
          have h2 : P[j]'(by omega) ∉ e2 := by
            rw [Sym2.mem_iff]; push Not
            exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
                   list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
          have h3 : P[j]'(by omega) ∈ e_del := Sym2.mem_mk_right _ _
          simp only [h1, h2, h3, ↓reduceIte] at her ⊢; omega
        · by_cases hvl : v = P[P.length - 1]'(by omega)
          · rw [hvl] at her ⊢
            have h1 : P[P.length - 1]'(by omega) ∉ e1 := by
              rw [Sym2.mem_iff]; push Not
              exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
                     list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
            have h2 : P[P.length - 1]'(by omega) ∈ e2 := Sym2.mem_mk_right _ _
            simp only [h1, h2, ↓reduceIte]; omega
          · have h1 : v ∉ e1 := by rw [Sym2.mem_iff]; push Not; exact ⟨hv0, hvj⟩
            have h2 : v ∉ e2 := by rw [Sym2.mem_iff]; push Not; exact ⟨hvjm, hvl⟩
            simp only [h1, h2, ↓reduceIte]; omega
  -- `Q' = P.take j ++ (P.drop j).reverse` is an even cycle of length `P.length` in `symmDiff M S`!
  let Q' : List V := P.take j ++ (P.drop j).reverse
  have hQ'_len : Q'.length = P.length := by
    simp [Q', List.length_take, List.length_drop]; omega
  have hQ'_perm : Q'.Perm P := by
    have h1 : Q'.Perm (P.take j ++ P.drop j) :=
      List.Perm.append_left _ (List.reverse_perm _)
    rwa [List.take_append_drop] at h1
  have hQ'_nd : Q'.Nodup := hQ'_perm.nodup_iff.mpr hP.nodup
  have hQ'_get : ∀ i (hi : i < P.length),
      Q'[i]'(by omega) =
        if h : i < j then P[i]'(by omega) else P[P.length - 1 - (i - j)]'(by omega) := by
    intro i hi
    have htk : (P.take j).length = j := by simp [List.length_take]; omega
    split_ifs with h
    · rw [List.getElem_append_left (by omega : i < (P.take j).length), List.getElem_take]
    · rw [List.getElem_append_right (by omega : (P.take j).length ≤ i), List.getElem_reverse,
          List.getElem_drop]
      congr 1; simp [List.length_drop]; omega
  have hQ'_cyc : IsCycleList (symmDiff M S) Q' := by
    refine ⟨by omega, hQ'_nd, fun i hi => ?_⟩
    have hi_P : i < P.length := by omega
    rw [hM'_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase]
    by_cases hlast : i + 1 = P.length
    · -- Wrap-around edge from `Q'[P.length - 1] = P[j]` to `Q'[0] = P[0]` is `e1`!
      left
      have hmod : (i + 1) % Q'.length = 0 := by rw [hlast, hQ'_len, Nat.mod_self]
      rw [show Q'[(i + 1) % Q'.length]'(Nat.mod_lt _ (by omega)) = Q'[0]'(by omega) by congr 1]
      rw [hQ'_get i hi_P, hQ'_get 0 (by omega)]
      rw [dite_eq_right (by omega : ¬ i < j), dite_eq_left (by omega : 0 < j)]
      have hidx : P.length - 1 - (i - j) = j := by omega
      simp only [hidx, e1]; exact Sym2.eq_swap
    · have hi1_P : i + 1 < P.length := by omega
      have hmod : (i + 1) % Q'.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [show Q'[(i + 1) % Q'.length]'(Nat.mod_lt _ (by omega)) = Q'[i + 1]'(by omega) by congr 1]
      rw [hQ'_get i hi_P, hQ'_get (i + 1) hi1_P]
      by_cases h1 : i + 1 < j
      · have h0 : i < j := by omega
        simp only [h0, h1, ↓reduceDIte]
        right; right
        refine ⟨?_, hP.adj i hi1_P⟩
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩
        · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
        · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
      · by_cases h0 : i < j
        · -- `i = j - 1`: connects `P[j - 1]` to `P[P.length - 1]`, which is `e2`!
          simp only [h0, h1, ↓reduceDIte]
          right; left
          have hij : i = j - 1 := by omega
          have hidx : P.length - 1 - (i + 1 - j) = P.length - 1 := by omega
          simp only [hidx]
          simp only [hij, e2]
        · -- `i ≥ j`: connects `P[k + 1]` to `P[k]` where `k = P.length - 1 - (i + 1 - j) ≥ j`.
          simp only [h0, h1, ↓reduceDIte]
          right; right
          refine ⟨?_, ?_⟩
          · intro heq
            rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
            · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
            · have := (List.Nodup.getElem_inj_iff hP.nodup).mp hb; omega
          · have := hP.adj (P.length - 1 - (i + 1 - j)) (by omega)
            have heq : P.length - 1 - (i + 1 - j) + 1 = P.length - 1 - (i - j) := by omega
            simp only [heq] at this
            rwa [Sym2.eq_swap]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact Finset.mem_union_right _ h0j
    · exact Finset.mem_union_left _ hm_del
    · exact Finset.mem_union_right _ hjm_last
  · calc S.card ≤ ({e_del, e2} : Finset (Sym2 V)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({e2} : Finset (Sym2 V)).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  · apply local_modify_isCFree hM hSG (C := P.toFinset)
      (fun u hu w huw => List.mem_toFinset.mpr (isPathList_closed hndM hM.1.2 hP (List.mem_toFinset.mp hu) huw))
      (fun e he v hv => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hv <;>
          rcases hv with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
      (fun v _ => hdeg_all v)
    intro v hv p hp hodd _
    have hvQ : v ∈ Q' := hQ'_perm.mem_iff.mpr (List.mem_toFinset.mp hv)
    have hM'G : symmDiff M S ⊆ G.edgeFinset := symmDiff_subset_of_subset hM.1.1 hSG
    have hlen_eq := cycleList_cycle_length (noDiag_of_subset_edgeFinset hM'G) hdeg_all hQ'_cyc hvQ p hp
    rw [hlen_eq, hQ'_len] at hodd
    exact Nat.not_even_iff_odd.mpr hodd heven
  · rw [hM'_eq, Finset.card_insert_of_notMem hnot1', Finset.card_insert_of_notMem hnot2',
        Finset.card_erase_add_one hm_del]
    omega

/-- **Op 4 (Unified Odd Path Double-Swap, `|S| = 4`, radius `≤ 4`)**: On any path `P` with
`P.length ≤ 9` and indices `2 ≤ b ≤ 4`, `b < a`, `a + 2 < P.length`, if `s(P[0], P[a]) ∈ O`,
`s(P[b], P[P.length - 1]) ∈ O`, `s(P[b - 1], P[b]) ∉ O`, and `s(P[a], P[a + 1]) ∉ O`, then
`S = {s(P[b - 1], P[b]), s(P[a], P[a + 1]), s(P[0], P[a]), s(P[b], P[P.length - 1])}` is a
`GoodExchange` anchored at `P[0]` (reorders `P` into a single path with endpoints `P[b - 1]`
and `P[a + 1]`). -/
lemma op4_odd_path_double_swap {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    {P : List V} (hP : IsPathList M P) (h9 : P.length ≤ 9)
    {b a : ℕ} (hb2 : 2 ≤ b) (hb4 : b ≤ 4) (hba : b < a) (ha_lt : a + 2 < P.length)
    (h0a : s(P[0]'(by omega), P[a]'(by omega)) ∈ O)
    (hblast : s(P[b]'(by omega), P[P.length - 1]'(by omega)) ∈ O)
    (hb_notO : s(P[b - 1]'(by omega), P[b]'(by omega)) ∉ O)
    (ha_notO : s(P[a]'(by omega), P[a + 1]'(by omega)) ∉ O) :
    HasGoodExchange L G M O (P[0]'(by omega)) := by
  have hndM : NoDiag M := noDiag_of_subset_edgeFinset hM.1.1
  have hndO : NoDiag O := noDiag_of_subset_edgeFinset hO.1.1
  have hndH : NoDiag (M ∪ O) := noDiag_union hndM hndO
  let e_del1 := s(P[b - 1]'(by omega), P[b]'(by omega))
  let e_del2 := s(P[a]'(by omega), P[a + 1]'(by omega))
  let e_add1 := s(P[0]'(by omega), P[a]'(by omega))
  let e_add2 := s(P[b]'(by omega), P[P.length - 1]'(by omega))
  have hm_del1 : e_del1 ∈ M := by
    have := hP.adj (b - 1) (by omega)
    have heq : b - 1 + 1 = b := by omega
    simpa only [heq] using this
  have hm_del2 : e_del2 ∈ M := hP.adj a (by omega)
  have hnot_add1 : e_add1 ∉ M := fun h => by
    have := isPathList_adj_idx hndM hM.1.2 hP (i := 0) (j := a) (by omega) (by omega) h; omega
  have hnot_add2 : e_add2 ∉ M := fun h => by
    have := isPathList_adj_idx hndM hM.1.2 hP (i := b) (j := P.length - 1) (by omega) (by omega) h; omega
  have hne_add : e_add1 ≠ e_add2 := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega) h
    · exact list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega) h
  have hne_del : e_del1 ≠ e_del2 := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega) h
    · exact list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega) h
  have hne_a1d1 : e_add1 ≠ e_del1 := fun h => hnot_add1 (h ▸ hm_del1)
  have hne_a1d2 : e_add1 ≠ e_del2 := fun h => hnot_add1 (h ▸ hm_del2)
  have hne_a2d1 : e_add2 ≠ e_del1 := fun h => hnot_add2 (h ▸ hm_del1)
  have hne_a2d2 : e_add2 ≠ e_del2 := fun h => hnot_add2 (h ▸ hm_del2)
  let S : Finset (Sym2 V) := {e_del1, e_del2, e_add1, e_add2}
  have hM'_eq : symmDiff M S = insert e_add1 (insert e_add2 ((M.erase e_del1).erase e_del2)) := by
    ext e
    simp only [S, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    by_cases h1 : e = e_add1
    · subst h1; simp [hnot_add1, hne_a1d1, hne_a1d2, hne_add]
    · by_cases h2 : e = e_add2
      · subst h2; simp [hnot_add2, hne_a2d1, hne_a2d2, Ne.symm hne_add]
      · by_cases h3 : e = e_del1
        · subst h3; simp [hm_del1, Ne.symm hne_a1d1, Ne.symm hne_a2d1, hne_del]
        · by_cases h4 : e = e_del2
          · subst h4; simp [hm_del2, Ne.symm hne_a1d2, Ne.symm hne_a2d2, Ne.symm hne_del]
          · simp [h1, h2, h3, h4]
  have hm_del2' : e_del2 ∈ M.erase e_del1 := Finset.mem_erase.mpr ⟨Ne.symm hne_del, hm_del2⟩
  have hnot_add2' : e_add2 ∉ (M.erase e_del1).erase e_del2 :=
    fun h => hnot_add2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hnot_add1' : e_add1 ∉ insert e_add2 ((M.erase e_del1).erase e_del2) := by
    rw [Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]
    rintro (h | ⟨_, _, h⟩)
    · exact hne_add h
    · exact hnot_add1 h
  have hSG : S ⊆ G.edgeFinset := by
    intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hM.1.1 hm_del1
    · exact hM.1.1 hm_del2
    · exact hO.1.1 h0a
    · exact hO.1.1 hblast
  have hdeg0 : deg M (P[0]'(by omega)) = 1 := by
    rcases hP.deg_first with ⟨h, _⟩ | ⟨_, hd⟩ <;> omega
  have hdeglast : deg M (P[P.length - 1]'(by omega)) = 1 := by
    rcases hP.deg_last with ⟨h, _⟩ | ⟨_, hd⟩ <;> omega
  have hdeg_bm : deg M (P[b - 1]'(by omega)) = 2 :=
    (isPathList_deg_interior hndM hM.1.2 hP (i := b - 1) (by omega) (by omega)).1
  have hdeg_ap : deg M (P[a + 1]'(by omega)) = 2 :=
    (isPathList_deg_interior hndM hM.1.2 hP (i := a + 1) (by omega) (by omega)).1
  have hdeg_all : ∀ v, deg (symmDiff M S) v ≤ 2 := by
    intro v
    rw [hM'_eq, deg_insert_of_not_mem hnot_add1', deg_insert_of_not_mem hnot_add2']
    have her2 := deg_erase_of_mem hm_del2' v
    have her1 := deg_erase_of_mem hm_del1 v
    have hm := hM.1.2 v
    by_cases hv0 : v = P[0]'(by omega)
    · rw [hv0] at her1 her2 ⊢
      have h1 : P[0]'(by omega) ∈ e_add1 := Sym2.mem_mk_left _ _
      have h2 : P[0]'(by omega) ∉ e_add2 := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
      simp only [h1, h2, ↓reduceIte]; omega
    · by_cases hva : v = P[a]'(by omega)
      · rw [hva] at her1 her2 hm ⊢
        have h1 : P[a]'(by omega) ∈ e_add1 := Sym2.mem_mk_right _ _
        have h2 : P[a]'(by omega) ∉ e_add2 := by
          rw [Sym2.mem_iff]; push Not
          exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
                 list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
        have h3 : P[a]'(by omega) ∈ e_del2 := Sym2.mem_mk_left _ _
        simp only [h1, h2, h3, ↓reduceIte] at her2 ⊢; omega
      · by_cases hvb : v = P[b]'(by omega)
        · rw [hvb] at her1 her2 hm ⊢
          have h1 : P[b]'(by omega) ∉ e_add1 := by
            rw [Sym2.mem_iff]; push Not
            exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
                   list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
          have h2 : P[b]'(by omega) ∈ e_add2 := Sym2.mem_mk_left _ _
          have h3 : P[b]'(by omega) ∈ e_del1 := Sym2.mem_mk_right _ _
          simp only [h1, h2, h3, ↓reduceIte] at her1 ⊢; omega
        · by_cases hvl : v = P[P.length - 1]'(by omega)
          · rw [hvl] at her1 her2 ⊢
            have h1 : P[P.length - 1]'(by omega) ∉ e_add1 := by
              rw [Sym2.mem_iff]; push Not
              exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
                     list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
            have h2 : P[P.length - 1]'(by omega) ∈ e_add2 := Sym2.mem_mk_right _ _
            simp only [h1, h2, ↓reduceIte]; omega
          · have h1 : v ∉ e_add1 := by rw [Sym2.mem_iff]; push Not; exact ⟨hv0, hva⟩
            have h2 : v ∉ e_add2 := by rw [Sym2.mem_iff]; push Not; exact ⟨hvb, hvl⟩
            simp only [h1, h2, ↓reduceIte]; omega
  -- `P' = (P.take b).reverse ++ ((P.drop b).take (a + 1 - b)).reverse ++ (P.drop (a + 1)).reverse`
  let L1 : List V := (P.take b).reverse
  let L2 : List V := ((P.drop b).take (a + 1 - b)).reverse
  let L3 : List V := (P.drop (a + 1)).reverse
  let P' : List V := (L1 ++ L2) ++ L3
  have hL1_len : L1.length = b := by simp [L1, List.length_take]; omega
  have hL2_len : L2.length = a + 1 - b := by simp [L2, List.length_take, List.length_drop]; omega
  have hL3_len : L3.length = P.length - (a + 1) := by simp [L3, List.length_drop]
  have hP'_len : P'.length = P.length := by simp [P', hL1_len, hL2_len, hL3_len]; omega
  have hP'_perm : P'.Perm P := by
    have h1 : L1.Perm (P.take b) := List.reverse_perm _
    have h2 : L2.Perm ((P.drop b).take (a + 1 - b)) := List.reverse_perm _
    have h3 : L3.Perm (P.drop (a + 1)) := List.reverse_perm _
    have h23 : (L2 ++ L3).Perm (P.drop b) := by
      have hdrop : (P.drop b).drop (a + 1 - b) = P.drop (a + 1) := by
        rw [List.drop_drop]; congr 1; omega
      have hperm := List.Perm.append h2 h3
      rw [← hdrop, List.take_append_drop] at hperm
      exact hperm
    have h123 : (L1 ++ (L2 ++ L3)).Perm P := by
      have hperm := List.Perm.append h1 h23
      rwa [List.take_append_drop] at hperm
    simpa [P', List.append_assoc] using h123
  have hP'_nd : P'.Nodup := hP'_perm.nodup_iff.mpr hP.nodup
  have hP'_get : ∀ i (hi : i < P.length),
      P'[i]'(by omega) =
        if h1 : i < b then P[b - 1 - i]'(by omega)
        else if h2 : i < a + 1 then P[a + b - i]'(by omega)
        else P[P.length + a - i]'(by omega) := by
    intro i hi
    split_ifs with h1 h2
    · rw [List.getElem_append_left (by simp [hL1_len, hL2_len]; omega : i < (L1 ++ L2).length)]
      rw [List.getElem_append_left (by omega : i < L1.length)]
      simp only [L1, List.getElem_reverse, List.getElem_take]
      congr 1; simp [List.length_take]; omega
    · rw [List.getElem_append_left (by simp [hL1_len, hL2_len]; omega : i < (L1 ++ L2).length)]
      rw [List.getElem_append_right (by omega : L1.length ≤ i)]
      simp only [L2, List.getElem_reverse, List.getElem_take, List.getElem_drop]
      congr 1; simp [hL1_len, List.length_take, List.length_drop]; omega
    · rw [List.getElem_append_right (by simp [hL1_len, hL2_len]; omega : (L1 ++ L2).length ≤ i)]
      simp only [L3, List.getElem_reverse, List.getElem_drop]
      congr 1; simp [hL1_len, hL2_len, List.length_drop]; omega
  have hP'_path : IsPathList (symmDiff M S) P' := by
    refine ⟨List.ne_nil_of_length_pos (by omega), hP'_nd, ?_, ?_, ?_⟩
    · intro i hi
      have hi1 : i + 1 < P.length := by omega
      rw [hP'_get i (by omega), hP'_get (i + 1) hi1]
      rw [hM'_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase]
      by_cases h1 : i + 1 < b
      · have h0 : i < b := by omega
        simp only [h0, h1, ↓reduceDIte]
        right; right
        refine ⟨?_, ?_, ?_⟩
        · intro heq; rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
          · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
          · have := (List.Nodup.getElem_inj_iff hP.nodup).mp hb; omega
        · intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
          · have := (List.Nodup.getElem_inj_iff hP.nodup).mp hb; omega
          · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
        · have := hP.adj (b - 1 - (i + 1)) (by omega)
          have heq : b - 1 - (i + 1) + 1 = b - 1 - i := by omega
          simp only [heq] at this; rwa [Sym2.eq_swap]
      · by_cases h0 : i < b
        · -- `i = b - 1`: connects `P[0]` to `P[a]` (`e_add1`)!
          have h1a : i + 1 < a + 1 := by omega
          simp only [h0, h1, h1a, ↓reduceDIte]
          left
          have hsub0 : b - 1 - i = 0 := by omega
          have hsuba : a + b - (i + 1) = a := by omega
          simp only [hsub0, hsuba, e_add1]
        · by_cases h2 : i + 1 < a + 1
          · have h20 : i < a + 1 := by omega
            simp only [h0, h1, h2, h20, ↓reduceDIte]
            right; right
            refine ⟨?_, ?_, ?_⟩
            · intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
              · have := (List.Nodup.getElem_inj_iff hP.nodup).mp hb; omega
              · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
            · intro heq; rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
              · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
              · have := (List.Nodup.getElem_inj_iff hP.nodup).mp hb; omega
            · have := hP.adj (a + b - (i + 1)) (by omega)
              have heq : a + b - (i + 1) + 1 = a + b - i := by omega
              simp only [heq] at this; rwa [Sym2.eq_swap]
          · by_cases h20 : i < a + 1
            · -- `i = a`: connects `P[b]` to `P[P.length - 1]` (`e_add2`)!
              simp only [h0, h1, h2, h20, ↓reduceDIte]
              right; left
              have hsubb : a + b - i = b := by omega
              have hsubl : P.length + a - (i + 1) = P.length - 1 := by omega
              simp only [hsubb, hsubl, e_add2]
            · -- `i ≥ a + 1`
              simp only [h0, h1, h2, h20, ↓reduceDIte]
              right; right
              refine ⟨?_, ?_, ?_⟩
              · intro heq; rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
                · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
                · have := (List.Nodup.getElem_inj_iff hP.nodup).mp hb; omega
              · intro heq; rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
                · have := (List.Nodup.getElem_inj_iff hP.nodup).mp ha; omega
                · have := (List.Nodup.getElem_inj_iff hP.nodup).mp hb; omega
              · have := hP.adj (P.length + a - (i + 1)) (by omega)
                have heq : P.length + a - (i + 1) + 1 = P.length + a - i := by omega
                simp only [heq] at this; rwa [Sym2.eq_swap]
    · right
      refine ⟨by omega, ?_⟩
      have hfirst : P'[0]'(by omega) = P[b - 1]'(by omega) := by
        rw [hP'_get 0 (by omega), dite_eq_left (by omega : 0 < b)]; congr 1
      rw [hfirst, hM'_eq, deg_insert_of_not_mem hnot_add1', deg_insert_of_not_mem hnot_add2']
      have her2 := deg_erase_of_mem hm_del2' (P[b - 1]'(by omega))
      have her1 := deg_erase_of_mem hm_del1 (P[b - 1]'(by omega))
      have h1 : P[b - 1]'(by omega) ∉ e_add1 := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
      have h2 : P[b - 1]'(by omega) ∉ e_add2 := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
      have h3 : P[b - 1]'(by omega) ∉ e_del2 := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
      have h4 : P[b - 1]'(by omega) ∈ e_del1 := Sym2.mem_mk_left _ _
      simp only [h1, h2, h3, h4, ↓reduceIte] at her1 her2 ⊢
      omega
    · right
      refine ⟨by omega, ?_⟩
      have hlast : P'[P'.length - 1]'(by omega) = P[a + 1]'(by omega) := by
        rw [hP'_get (P'.length - 1) (by omega),
            dite_eq_right (by omega : ¬ P'.length - 1 < b),
            dite_eq_right (by omega : ¬ P'.length - 1 < a + 1)]
        congr 1; omega
      rw [hlast, hM'_eq, deg_insert_of_not_mem hnot_add1', deg_insert_of_not_mem hnot_add2']
      have her2 := deg_erase_of_mem hm_del2' (P[a + 1]'(by omega))
      have her1 := deg_erase_of_mem hm_del1 (P[a + 1]'(by omega))
      have h1 : P[a + 1]'(by omega) ∉ e_add1 := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
      have h2 : P[a + 1]'(by omega) ∉ e_add2 := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
      have h3 : P[a + 1]'(by omega) ∈ e_del2 := Sym2.mem_mk_right _ _
      have h4 : P[a + 1]'(by omega) ∉ e_del1 := by
        rw [Sym2.mem_iff]; push Not
        exact ⟨list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega),
               list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)⟩
      simp only [h1, h2, h3, h4, ↓reduceIte] at her1 her2 ⊢
      omega
  refine ⟨S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Finset.mem_union_left _ hm_del1
    · exact Finset.mem_union_left _ hm_del2
    · exact Finset.mem_union_right _ h0a
    · exact Finset.mem_union_right _ hblast
  · calc S.card ≤ ({e_del2, e_add1, e_add2} : Finset (Sym2 V)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({e_add1, e_add2} : Finset (Sym2 V)).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ((({e_add2} : Finset (Sym2 V)).card + 1) + 1) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  · -- All endpoints `{P[0], P[b - 1], P[b], P[a], P[a + 1], P[P.length - 1]}` are in `ball (M ∪ O) P[0] 4`!
    have hfwd : ∀ k (hk : k < P.length), P[k]'hk ∈ ball (M ∪ O) (P[0]'(by omega)) k := by
      intro k
      induction k with
      | zero => intro _; exact mem_ball_self _ _ 0
      | succ k ih =>
        intro hk
        exact mem_ball_succ_of_adj hndH (ih (by omega)) (Finset.mem_union_left _ (hP.adj k hk))
    have hb0 : P[0]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) 4 :=
      ball_mono _ _ (by omega) (mem_ball_self _ _ 0)
    have hbbm : P[b - 1]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) 4 :=
      ball_mono _ _ (by omega) (hfwd (b - 1) (by omega))
    have hbb : P[b]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) 4 :=
      ball_mono _ _ (by omega) (hfwd b (by omega))
    have hba1 : P[a]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) 1 :=
      mem_ball_succ_of_adj hndH (mem_ball_self _ _ 0) (Finset.mem_union_right _ h0a)
    have hba4 : P[a]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) 4 :=
      ball_mono _ _ (by omega) hba1
    have hbap : P[a + 1]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) 4 :=
      ball_mono _ _ (by omega)
        (mem_ball_succ_of_adj hndH hba1 (Finset.mem_union_left _ (hP.adj a (by omega))))
    have hblast_ball : P[P.length - 1]'(by omega) ∈ ball (M ∪ O) (P[0]'(by omega)) 4 := by
      by_cases hb3 : b ≤ 3
      · exact ball_mono _ _ (by omega)
          (mem_ball_succ_of_adj hndH (hfwd b (by omega)) (Finset.mem_union_right _ hblast))
      · -- `b = 4`, so `a ≥ 5` and `P.length - 1 - a ≤ 3`; walk from `P[a]` (dist 1) to `P[P.length - 1]`!
        have hfrom_a : ∀ d (hd : a + d < P.length),
            P[a + d]'hd ∈ ball (M ∪ O) (P[0]'(by omega)) (1 + d) := by
          intro d
          induction d with
          | zero => intro _; simpa using hba1
          | succ d ih =>
            intro hd
            have hadj : s(P[a + d]'(by omega), P[a + (d + 1)]'hd) ∈ M := by
              have := hP.adj (a + d) (by omega)
              have heq : a + d + 1 = a + (d + 1) := by omega
              simpa only [heq] using this
            have hstep := mem_ball_succ_of_adj hndH (ih (by omega)) (Finset.mem_union_left _ hadj)
            have heq : 1 + d + 1 = 1 + (d + 1) := by omega
            rwa [heq] at hstep
        have h1 := hfrom_a (P.length - 1 - a) (by omega)
        have hidx : a + (P.length - 1 - a) = P.length - 1 := by omega
        simp only [hidx] at h1
        exact ball_mono _ _ (by omega) h1
    intro e he v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hv <;> rcases hv with rfl | rfl
    · exact hbbm
    · exact hbb
    · exact hba4
    · exact hbap
    · exact hb0
    · exact hba4
    · exact hbb
    · exact hblast_ball
  · apply local_modify_isCFree hM hSG (C := P.toFinset)
      (fun u hu w huw => List.mem_toFinset.mpr (isPathList_closed hndM hM.1.2 hP (List.mem_toFinset.mp hu) huw))
      (fun e he v hv => by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> rw [Sym2.mem_iff] at hv <;>
          rcases hv with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _))
      (fun v _ => hdeg_all v)
    intro v hv p hp _ _
    have hvP' : v ∈ P' := hP'_perm.mem_iff.mpr (List.mem_toFinset.mp hv)
    have hM'G : symmDiff M S ⊆ G.edgeFinset := symmDiff_subset_of_subset hM.1.1 hSG
    exact pathList_no_cycle (noDiag_of_subset_edgeFinset hM'G) hdeg_all hP'_path hvP' p hp
  · rw [hM'_eq, Finset.card_insert_of_notMem hnot_add1', Finset.card_insert_of_notMem hnot_add2',
        Finset.card_erase_add_one hm_del2', Finset.card_erase_add_one hm_del1]
  · have h_eq : symmDiff M S ∩ O = insert e_add1 (insert e_add2 (M ∩ O)) := by
      rw [hM'_eq]
      ext e
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | rfl | ⟨_, _, hm⟩, ho⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hm, ho⟩)
      · rintro (rfl | rfl | ⟨hm, ho⟩)
        · exact ⟨Or.inl rfl, h0a⟩
        · exact ⟨Or.inr (Or.inl rfl), hblast⟩
        · exact ⟨Or.inr (Or.inr ⟨fun h => ha_notO (by rw [h] at ho; exact ho), fun h => hb_notO (by rw [h] at ho; exact ho), hm⟩), ho⟩
    have hnot2_MO : e_add2 ∉ M ∩ O := fun h => hnot_add2 (Finset.mem_inter.mp h).1
    have hnot1_MO : e_add1 ∉ insert e_add2 (M ∩ O) := by
      rw [Finset.mem_insert, Finset.mem_inter]
      rintro (h | ⟨h, _⟩)
      · exact hne_add h
      · exact hnot_add1 h
    rw [h_eq, Finset.card_insert_of_notMem hnot1_MO, Finset.card_insert_of_notMem hnot2_MO]
    omega

/-! ### Endpoint Stuck Structure & Component Dichotomy Lemma -/

/-- If `P` is a path of length `2 ≤ P.length ≤ 9`, no `ImprovingSwap` exists, and `P[0]` has no
`GoodExchange`, then every `O`-neighbor `w` of `P[0]` other than `P[1]` must be `P[j]` with
`2 ≤ j ≤ P.length - 2`, `Even j`, `s(P[j - 1], P[j]) ∈ O`, and `s(P[j], P[j + 1]) ∉ O`. -/
lemma endpoint_stuck_structure {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    (hno_imp : ¬ ∃ S, ImprovingSwap L G M O S)
    {P : List V} (hP : IsPathList M P) (h2 : 2 ≤ P.length) (h9 : P.length ≤ 9)
    (hno_good : ¬ HasGoodExchange L G M O (P[0]'(by omega)))
    {w : V} (hwO : s(P[0]'(by omega), w) ∈ O) (hw_ne1 : w ≠ P[1]'(by omega)) :
    ∃ j, ∃ hj : j + 1 < P.length, 2 ≤ j ∧ Even j ∧ w = P[j]'(by omega) ∧
      s(P[j - 1]'(by omega), P[j]'(by omega)) ∈ O ∧
      s(P[j]'(by omega), P[j + 1]'hj) ∉ O := by
  have hndM : NoDiag M := noDiag_of_subset_edgeFinset hM.1.1
  have hndO : NoDiag O := noDiag_of_subset_edgeFinset hO.1.1
  have hdeg0 : deg M (P[0]'(by omega)) = 1 := by
    rcases hP.deg_first with ⟨h1, _⟩ | ⟨_, hd⟩ <;> omega
  -- First show `w ∈ P` (otherwise Op 1a or Op 2a fires!).
  have hwP : w ∈ P := by
    by_contra hw_notP
    by_cases hdw : deg M w ≤ 1
    · exact hno_imp ⟨{s(P[0]'(by omega), w)},
        op1_diff_comp hM hO hP (List.getElem_mem _) hw_notP hwO (by omega) hdw⟩
    · have hdw2 : deg M w = 2 := by have := hM.1.2 w; omega
      exact hno_good (op2a_cross_comp hM hO hP (List.getElem_mem _) hw_notP hwO (by omega) hdw2)
  obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem hwP
  have hj0 : j ≠ 0 := by
    intro h0; subst h0; exact hndO s(P[0]'(by omega), P[0]'(by omega)) hwO (by simp)
  have hj1 : j ≠ 1 := by
    intro h1; subst h1; exact hw_ne1 rfl
  have hj2 : 2 ≤ j := by omega
  -- `j ≠ P.length - 1` (otherwise Op 1b or Op 2d fires!).
  have hj_not_last : j + 1 < P.length := by
    by_contra hlast
    have hjeq : j = P.length - 1 := by omega
    have hnotM : s(P[0]'(by omega), P[P.length - 1]'(by omega)) ∉ M := by
      intro hm
      have := isPathList_adj_idx hndM hM.1.2 hP (i := 0) (j := P.length - 1) (by omega) (by omega) hm
      omega
    have heO : s(P[0]'(by omega), P[P.length - 1]'(by omega)) ∈ O := by simpa [hjeq] using hwO
    rcases Nat.even_or_odd P.length with heven | hodd
    · exact hno_imp ⟨{s(P[0]'(by omega), P[P.length - 1]'(by omega))},
        op1_close_path hM hO hP (by omega) heO hnotM (Or.inl heven)⟩
    · exact hno_good (op2d_short_odd_path hM hO hP (by omega) h9 hodd heO hnotM)
  -- `s(P[j - 1], P[j]) ∈ O` (otherwise Op 2b fires!).
  have hprev_O : s(P[j - 1]'(by omega), P[j]'hj_lt) ∈ O := by
    by_contra hnot
    exact hno_good (op2b_prefix_reverse hM hO hP hj2 hj_not_last hwO hnot)
  -- Since `P[j]` already has two distinct `O`-neighbors `P[0]` and `P[j - 1]`, `s(P[j], P[j + 1]) ∉ O`!
  have hnext_notO : s(P[j]'hj_lt, P[j + 1]'hj_not_last) ∉ O := by
    intro hnext
    have h0_jm : P[0]'(by omega) ≠ P[j - 1]'(by omega) :=
      list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)
    have h0_jp : P[0]'(by omega) ≠ P[j + 1]'hj_not_last :=
      list_getElem_ne_of_nodup hP.nodup (by omega) hj_not_last (by omega)
    have hjm_jp : P[j - 1]'(by omega) ≠ P[j + 1]'hj_not_last :=
      list_getElem_ne_of_nodup hP.nodup (by omega) hj_not_last (by omega)
    exact deg_ge_three_contradiction hndO (hO.1.2 (P[j]'hj_lt))
      (by rw [Sym2.eq_swap]; exact hwO)
      (by rw [Sym2.eq_swap]; exact hprev_O)
      hnext h0_jm h0_jp hjm_jp
  -- `Even j` (otherwise Op 2c fires!).
  have hj_even : Even j := by
    rcases Nat.even_or_odd j with hev | hodd
    · exact hev
    · exact False.elim (hno_good (op2c_even_pinch hM hO hP hj2 hj_not_last hodd hwO hnext_notO))
  exact ⟨j, hj_not_last, hj2, hj_even, rfl, hprev_O, hnext_notO⟩

/-- Helper: if `deg O v = 2`, then `v` has two distinct `O`-neighbors `a, b`. -/
lemma exists_two_neighbors_of_deg_eq_two {O : Finset (Sym2 V)} (hO : NoDiag O) {v : V}
    (hdeg : deg O v = 2) :
    ∃ a b, a ≠ b ∧ s(v, a) ∈ O ∧ s(v, b) ∈ O := by
  rw [deg_eq_card_neighbors hO, Finset.card_eq_two] at hdeg
  obtain ⟨a, b, hab, heq⟩ := hdeg
  have ha : a ∈ neighbors O v := by rw [heq]; simp
  have hb : b ∈ neighbors O v := by rw [heq]; simp
  exact ⟨a, b, hab, (mem_neighbors_iff hO).mp ha, (mem_neighbors_iff hO).mp hb⟩

/-- Helper for `6 ≤ Q.length ≤ 9`: if `Q[0]` has `deg O = 2` and no `GoodExchange`, then its two
`O`-neighbors are `Q[i1], Q[i2]` with `1 ≤ i1 < i2`, `4 ≤ i2`, `i2 + 1 < Q.length`, `Even i2`,
`s(Q[i2 - 1], Q[i2]) ∈ O`, `s(Q[i2], Q[i2 + 1]) ∉ O`, and `i1 = 1 ∨ (2 ≤ i1 ∧ Even i1)`. -/
lemma endpoint_deg2_indices {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    (hno_imp : ¬ ∃ S, ImprovingSwap L G M O S)
    {Q : List V} (hQ : IsPathList M Q) (h6 : 6 ≤ Q.length) (h9 : Q.length ≤ 9)
    (hng : ¬ HasGoodExchange L G M O (Q[0]'(by omega)))
    (hd2 : deg O (Q[0]'(by omega)) = 2) :
    ∃ i1 i2, ∃ (h1 : i1 < Q.length) (h2 : i2 + 1 < Q.length),
      1 ≤ i1 ∧ i1 < i2 ∧ 4 ≤ i2 ∧ Even i2 ∧
      (i1 = 1 ∨ (2 ≤ i1 ∧ Even i1)) ∧
      s(Q[0]'(by omega), Q[i1]'h1) ∈ O ∧
      s(Q[0]'(by omega), Q[i2]'(by omega)) ∈ O ∧
      s(Q[i2 - 1]'(by omega), Q[i2]'(by omega)) ∈ O ∧
      s(Q[i2]'(by omega), Q[i2 + 1]'h2) ∉ O := by
  have hndO : NoDiag O := noDiag_of_subset_edgeFinset hO.1.1
  obtain ⟨u, v, huv, huO, hvO⟩ := exists_two_neighbors_of_deg_eq_two hndO hd2
  by_cases hu1 : u = Q[1]'(by omega)
  · have hv1 : v ≠ Q[1]'(by omega) := fun h => huv (hu1.trans h.symm)
    obtain ⟨j, hj_lt, hj2, hj_ev, rfl, hprev, hnext⟩ :=
      endpoint_stuck_structure hM hO hno_imp hQ (by omega) h9 hng hvO hv1
    have hj_ne2 : j ≠ 2 := by
      intro hj2eq; subst hj2eq
      exact triangle_contradiction hO
        (list_getElem_ne_of_nodup hQ.nodup (i := 0) (j := 1) (by omega) (by omega) (by omega))
        (list_getElem_ne_of_nodup hQ.nodup (i := 0) (j := 2) (by omega) (by omega) (by omega))
        (list_getElem_ne_of_nodup hQ.nodup (i := 1) (j := 2) (by omega) (by omega) (by omega))
        (hu1 ▸ huO) hprev hvO
    have hj4 : 4 ≤ j := by obtain ⟨k, hk⟩ := hj_ev; omega
    exact ⟨1, j, by omega, hj_lt, le_refl 1, by omega, hj4, hj_ev, Or.inl rfl, hu1 ▸ huO, hvO, hprev, hnext⟩
  · by_cases hv1 : v = Q[1]'(by omega)
    · obtain ⟨j, hj_lt, hj2, hj_ev, rfl, hprev, hnext⟩ :=
        endpoint_stuck_structure hM hO hno_imp hQ (by omega) h9 hng huO hu1
      have hj_ne2 : j ≠ 2 := by
        intro hj2eq; subst hj2eq
        exact triangle_contradiction hO
          (list_getElem_ne_of_nodup hQ.nodup (i := 0) (j := 1) (by omega) (by omega) (by omega))
          (list_getElem_ne_of_nodup hQ.nodup (i := 0) (j := 2) (by omega) (by omega) (by omega))
          (list_getElem_ne_of_nodup hQ.nodup (i := 1) (j := 2) (by omega) (by omega) (by omega))
          (hv1 ▸ hvO) hprev huO
      have hj4 : 4 ≤ j := by obtain ⟨k, hk⟩ := hj_ev; omega
      exact ⟨1, j, by omega, hj_lt, le_refl 1, by omega, hj4, hj_ev, Or.inl rfl, hv1 ▸ hvO, huO, hprev, hnext⟩
    · obtain ⟨ju, hju_lt, hju2, hju_ev, rfl, hprev_u, hnext_u⟩ :=
        endpoint_stuck_structure hM hO hno_imp hQ (by omega) h9 hng huO hu1
      obtain ⟨jv, hjv_lt, hjv2, hjv_ev, rfl, hprev_v, hnext_v⟩ :=
        endpoint_stuck_structure hM hO hno_imp hQ (by omega) h9 hng hvO hv1
      have hne_idx : ju ≠ jv := fun h => huv (by simp [h])
      by_cases hlt : ju < jv
      · have hjv4 : 4 ≤ jv := by obtain ⟨k1, hk1⟩ := hju_ev; obtain ⟨k2, hk2⟩ := hjv_ev; omega
        exact ⟨ju, jv, by omega, hjv_lt, by omega, hlt, hjv4, hjv_ev, Or.inr ⟨hju2, hju_ev⟩,
          huO, hvO, hprev_v, hnext_v⟩
      · have hju4 : 4 ≤ ju := by obtain ⟨k1, hk1⟩ := hju_ev; obtain ⟨k2, hk2⟩ := hjv_ev; omega
        exact ⟨jv, ju, by omega, hju_lt, by omega, by omega, hju4, hju_ev, Or.inr ⟨hjv2, hjv_ev⟩,
          hvO, huO, hprev_u, hnext_u⟩

/-- **Component Dichotomy Lemma**: For any connected component `C` (path or cycle) of a `C`-free
2-matching `M` (assuming no `ImprovingSwap` exists),
`9 * ∑ v ∈ C.toFinset, deg O v ≤ 10 * ∑ v ∈ C.toFinset, deg M v + 18 * (C.toFinset.filter (HasGoodExchange L G M O)).card`. -/
theorem component_dichotomy {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    (hno_imp : ¬ ∃ S, ImprovingSwap L G M O S)
    {C : List V} (hcomp : IsPathList M C ∨ IsCycleList M C) :
    9 * ∑ v ∈ C.toFinset, deg O v ≤
      10 * ∑ v ∈ C.toFinset, deg M v +
      18 * (C.toFinset.filter (fun u => HasGoodExchange L G M O u)).card := by
  classical
  have hndM : NoDiag M := noDiag_of_subset_edgeFinset hM.1.1
  have hndO : NoDiag O := noDiag_of_subset_edgeFinset hO.1.1
  rcases hcomp with hP | hC
  · -- Path component `C`
    have hlen_pos : 0 < C.length := List.length_pos_of_ne_nil hP.ne_nil
    -- First bound: ALWAYS `∑_{v ∈ C} deg O v ≤ ∑_{v ∈ C} deg M v + 2`!
    have hsum_le_add2 : ∑ v ∈ C.toFinset, deg O v ≤ ∑ v ∈ C.toFinset, deg M v + 2 := by
      have h1 : ∑ v ∈ C.toFinset, deg O v ≤ 2 * C.length := by
        calc ∑ v ∈ C.toFinset, deg O v
            ≤ ∑ _v ∈ C.toFinset, (2 : ℕ) := Finset.sum_le_sum (fun v _ => hO.1.2 v)
          _ = C.toFinset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
          _ = 2 * C.length := by rw [List.toFinset_card_of_nodup hP.nodup, mul_comm]
      have h2 := isPathList_sum_deg hndM hM.1.2 hP
      omega
    -- If ANY vertex in `C` has a `GoodExchange`, `18 * card ≥ 18`, done immediately!
    by_cases hgood : ∃ u ∈ C.toFinset, HasGoodExchange L G M O u
    · obtain ⟨u, huC, huG⟩ := hgood
      have hcard1 : 1 ≤ (C.toFinset.filter (fun u => HasGoodExchange L G M O u)).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huC, huG⟩⟩
      omega
    · push Not at hgood
      -- No vertex in `C` has a `GoodExchange`.
      -- If `C.length ≥ 10`, `∑ deg M = 2 * (C.length - 1) ≥ 18`, done immediately!
      by_cases hbig : 10 ≤ C.length
      · have h2 := isPathList_sum_deg hndM hM.1.2 hP
        omega
      · -- Now `1 ≤ C.length ≤ 9`!
        have hsumM := isPathList_sum_deg hndM hM.1.2 hP
        -- Helper: if `deg O C[0] ≤ 1` or `deg O C[C.length - 1] ≤ 1` (for `C.length ≥ 2`),
        -- then `∑_{v ∈ C} deg O v ≤ ∑_{v ∈ C} deg M v + 1`!
        have hsum_le_add1 : (2 ≤ C.length) →
            (deg O (C[0]'hlen_pos) ≤ 1 ∨ deg O (C[C.length - 1]'(by omega)) ≤ 1) →
            ∑ v ∈ C.toFinset, deg O v ≤ ∑ v ∈ C.toFinset, deg M v + 1 := by
          intro h2 hle1
          rw [sum_toFinset_eq_sum_fin hP.nodup]
          have hbound : ∑ i : Fin C.length, deg O C[i] ≤ 2 * C.length - 1 := by
            rcases hle1 with h0 | hl
            · have hsum_add : ∑ i : Fin C.length, (deg O C[i] + if i.val = 0 then 1 else 0) ≤
                  ∑ _i : Fin C.length, (2 : ℕ) := by
                apply Finset.sum_le_sum
                intro i _
                by_cases hi0 : i.val = 0
                · simp only [hi0, ↓reduceIte]
                  have : deg O C[i] ≤ 1 := by simpa [hi0] using h0
                  omega
                · simp only [hi0, ↓reduceIte, add_zero]; exact hO.1.2 _
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_add
              have h1 : ∑ i : Fin C.length, (if i.val = 0 then (1 : ℕ) else 0) = 1 := by
                rw [← Finset.card_filter]
                have hf : (Finset.univ.filter (fun i : Fin C.length => i.val = 0)) = {⟨0, hlen_pos⟩} := by
                  ext i; simp [Fin.ext_iff]
                rw [hf, Finset.card_singleton]
              omega
            · have hsum_add : ∑ i : Fin C.length, (deg O C[i] + if i.val = C.length - 1 then 1 else 0) ≤
                  ∑ _i : Fin C.length, (2 : ℕ) := by
                apply Finset.sum_le_sum
                intro i _
                by_cases hil : i.val = C.length - 1
                · simp only [hil, ↓reduceIte]
                  have : deg O C[i] ≤ 1 := by simpa [hil] using hl
                  omega
                · simp only [hil, ↓reduceIte, add_zero]; exact hO.1.2 _
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_add
              have h1 : ∑ i : Fin C.length, (if i.val = C.length - 1 then (1 : ℕ) else 0) = 1 := by
                rw [← Finset.card_filter]
                have hf : (Finset.univ.filter (fun i : Fin C.length => i.val = C.length - 1)) =
                    {⟨C.length - 1, by omega⟩} := by
                  ext i; simp [Fin.ext_iff]
                rw [hf, Finset.card_singleton]
              omega
          omega
        -- Helper: if BOTH endpoints have `deg O ≤ 1` (for `C.length ≥ 2`), then `∑ deg O ≤ ∑ deg M`!
        have hsum_le_add0 : (2 ≤ C.length) →
            deg O (C[0]'hlen_pos) ≤ 1 → deg O (C[C.length - 1]'(by omega)) ≤ 1 →
            ∑ v ∈ C.toFinset, deg O v ≤ ∑ v ∈ C.toFinset, deg M v := by
          intro h2 h0 hl
          rw [sum_toFinset_eq_sum_fin hP.nodup]
          have hsum_add : ∑ i : Fin C.length, (deg O C[i] + if i.val = 0 ∨ i.val = C.length - 1 then 1 else 0) ≤
              ∑ _i : Fin C.length, (2 : ℕ) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hi0 : i.val = 0
            · simp only [hi0, true_or, ↓reduceIte]
              have : deg O C[i] ≤ 1 := by simpa [hi0] using h0
              omega
            · by_cases hil : i.val = C.length - 1
              · simp only [hil, or_true, ↓reduceIte]
                have : deg O C[i] ≤ 1 := by simpa [hil] using hl
                omega
              · simp only [hi0, hil, or_self, ↓reduceIte, add_zero]; exact hO.1.2 _
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_add
          have hcorr : ∑ i : Fin C.length, (if i.val = 0 ∨ i.val = C.length - 1 then (1 : ℕ) else 0) = 2 := by
            rw [← Finset.card_filter]
            have hf : (Finset.univ.filter (fun i : Fin C.length => i.val = 0 ∨ i.val = C.length - 1)) =
                {⟨0, hlen_pos⟩, ⟨C.length - 1, by omega⟩} := by
              ext i; simp [Fin.ext_iff]
            rw [hf, Finset.card_pair]
            intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          omega
        -- Helper: for `2 ≤ Q.length ≤ 5`, NO endpoint of `Q` can have `deg O = 2`!
        have hno_deg2_le5 : ∀ (Q : List V), IsPathList M Q → (hQ2 : 2 ≤ Q.length) → Q.length ≤ 5 →
            (¬ HasGoodExchange L G M O (Q[0]'(by omega))) → deg O (Q[0]'(by omega)) ≤ 1 := by
          intro Q hQ hQ2 hQ5 hng
          by_contra hgt
          have hd2 : deg O (Q[0]'(by omega)) = 2 := by have := hO.1.2 (Q[0]'(by omega)); omega
          obtain ⟨a, b, hab, haO, hbO⟩ := exists_two_neighbors_of_deg_eq_two hndO hd2
          have h_only2 : ∀ w, s(Q[0]'(by omega), w) ∈ O → w ≠ Q[1]'(by omega) →
              ∃ h3 : 3 ≤ Q.length, w = Q[2]'(by omega) ∧ s(Q[1]'(by omega), Q[2]'(by omega)) ∈ O := by
            intro w hwO hw1
            obtain ⟨j, hj_lt, hj2, hj_even, rfl, hprev, _⟩ :=
              endpoint_stuck_structure hM hO hno_imp hQ hQ2 (by omega) hng hwO hw1
            have hj_eq2 : j = 2 := by
              obtain ⟨k, hk⟩ := hj_even; omega
            subst hj_eq2
            exact ⟨by omega, rfl, hprev⟩
          by_cases ha1 : a = Q[1]'(by omega)
          · have hb1 : b ≠ Q[1]'(by omega) := fun h => hab (ha1.trans h.symm)
            obtain ⟨h3, hb2, h12O⟩ := h_only2 b hbO hb1
            exact triangle_contradiction hO
              (list_getElem_ne_of_nodup hQ.nodup (i := 0) (j := 1) (by omega) (by omega) (by omega))
              (list_getElem_ne_of_nodup hQ.nodup (i := 0) (j := 2) (by omega) (by omega) (by omega))
              (list_getElem_ne_of_nodup hQ.nodup (i := 1) (j := 2) (by omega) (by omega) (by omega))
              (ha1 ▸ haO) h12O (hb2 ▸ hbO)
          · by_cases hb1 : b = Q[1]'(by omega)
            · obtain ⟨h3, ha2, h12O⟩ := h_only2 a haO ha1
              exact triangle_contradiction hO
                (list_getElem_ne_of_nodup hQ.nodup (i := 0) (j := 1) (by omega) (by omega) (by omega))
                (list_getElem_ne_of_nodup hQ.nodup (i := 0) (j := 2) (by omega) (by omega) (by omega))
                (list_getElem_ne_of_nodup hQ.nodup (i := 1) (j := 2) (by omega) (by omega) (by omega))
                (hb1 ▸ hbO) h12O (ha2 ▸ haO)
            · obtain ⟨_, ha2, _⟩ := h_only2 a haO ha1
              obtain ⟨_, hb2, _⟩ := h_only2 b hbO hb1
              exact hab (ha2.trans hb2.symm)
        -- Dispatch by `C.length = 1`, `2 ≤ C.length ≤ 5`, or `6 ≤ C.length ≤ 9`!
        have hlen_cases : C.length = 1 ∨ (2 ≤ C.length ∧ C.length ≤ 5) ∨
            (6 ≤ C.length ∧ C.length ≤ 9) := by omega
        rcases hlen_cases with h1 | ⟨h2, h5⟩ | ⟨h6, h9⟩
        · -- `P_1`: isolated vertex `v = C[0]` must have `deg O v = 0`!
          have hd0 : deg M (C[0]'hlen_pos) = 0 := by
            rcases hP.deg_first with ⟨_, hd⟩ | ⟨hge, _⟩ <;> omega
          have hdO0 : deg O (C[0]'hlen_pos) = 0 := by
            by_contra hne
            have hpos : 0 < (neighbors O (C[0]'hlen_pos)).card := by
              rw [← deg_eq_card_neighbors hndO]; omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
            have hwO : s(C[0]'hlen_pos, w) ∈ O := (mem_neighbors_iff hndO).mp hw
            have hw_notC : w ∉ C := by
              intro hwC
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwC
              have hi0 : i = 0 := by omega
              subst hi0
              exact hndO _ hwO (by simp)
            by_cases hdw : deg M w ≤ 1
            · exact hno_imp ⟨{s(C[0]'hlen_pos, w)},
                op1_diff_comp hM hO hP (List.getElem_mem _) hw_notC hwO (by omega) hdw⟩
            · have hdw2 : deg M w = 2 := by have := hM.1.2 w; omega
              exact hgood (C[0]'hlen_pos) (List.mem_toFinset.mpr (List.getElem_mem _))
                (op2a_cross_comp hM hO hP (List.getElem_mem _) hw_notC hwO (by omega) hdw2)
          have hC_eq : C.toFinset = {C[0]'hlen_pos} := by
            ext x
            simp only [List.mem_toFinset, Finset.mem_singleton]
            constructor
            · intro hx; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
              have hi0 : i = 0 := by omega
              simp [hi0]
            · rintro rfl; exact List.getElem_mem _
          rw [hC_eq, Finset.sum_singleton, hdO0]; simp
        · -- `P_2..P_5`: both endpoints have `deg O ≤ 1`!
          have hfirst := hno_deg2_le5 C hP h2 h5 (hgood _ (List.mem_toFinset.mpr (List.getElem_mem _)))
          have hPrev := isPathList_reverse hP
          have hrev_len : C.reverse.length = C.length := List.length_reverse
          have hrev0 : C.reverse[0]'(by omega) = C[C.length - 1]'(by omega) := by
            rw [List.getElem_reverse]; congr 1
          have hng_last : ¬ HasGoodExchange L G M O (C.reverse[0]'(by omega)) := by
            rw [hrev0]; exact hgood _ (List.mem_toFinset.mpr (List.getElem_mem _))
          have hlast := hno_deg2_le5 C.reverse hPrev (by omega) (by omega) hng_last
          rw [hrev0] at hlast
          have h0 := hsum_le_add0 h2 hfirst hlast
          omega
        · -- `P_6..P_9`: unified proof that `deg O C[0] ≤ 1 ∨ deg O C[n - 1] ≤ 1`
          -- (so `∑ deg O ≤ ∑ deg M + 1`, and `9 * 1 ≤ 10 ≤ 2 * (C.length - 1)`!).
          have hnot_both : deg O (C[0]'hlen_pos) ≤ 1 ∨ deg O (C[C.length - 1]'(by omega)) ≤ 1 := by
            by_contra hboth
            push Not at hboth
            have hd0 : deg O (C[0]'hlen_pos) = 2 := by have := hO.1.2 (C[0]'hlen_pos); omega
            have hdl : deg O (C[C.length - 1]'(by omega)) = 2 := by
              have := hO.1.2 (C[C.length - 1]'(by omega)); omega
            have hng0 : ¬ HasGoodExchange L G M O (C[0]'hlen_pos) :=
              hgood _ (List.mem_toFinset.mpr (List.getElem_mem _))
            have hPrev := isPathList_reverse hP
            have hrev_len : C.reverse.length = C.length := List.length_reverse
            have hrev_get : ∀ k (hk : k < C.length),
                C.reverse[k]'(by omega) = C[C.length - 1 - k]'(by omega) := by
              intro k hk; rw [List.getElem_reverse]
            have hngl : ¬ HasGoodExchange L G M O (C.reverse[0]'(by omega)) := by
              rw [hrev_get 0 (by omega)]; exact hgood _ (List.mem_toFinset.mpr (List.getElem_mem _))
            have hdl' : deg O (C.reverse[0]'(by omega)) = 2 := by
              simpa [hrev_get 0 (by omega)] using hdl
            -- Extract `a₁ < a` from `C[0]` and `j1 < j2` from `C.reverse[0]`.
            obtain ⟨a₁, a, ha1_lt_len, ha_lt, ha1_ge, ha1_lt, ha4, ha_ev, ha1_par, h0a1, h0a, hprev_a, hnext_a⟩ :=
              endpoint_deg2_indices hM hO hno_imp hP h6 h9 hng0 hd0
            obtain ⟨j1, j2, hj1_lt_len, hj2_lt, hj1_ge, hj1_lt, hj2_4, hj2_ev, hj1_par, hr0j1, hr0j2, hrprev, hrnext⟩ :=
              endpoint_deg2_indices hM hO hno_imp hPrev (by omega) (by omega) hngl hdl'
            rw [hrev_len] at hj1_lt_len hj2_lt
            let b := C.length - 1 - j2
            let b₂ := C.length - 1 - j1
            have hblast : s(C[b]'(by omega), C[C.length - 1]'(by omega)) ∈ O := by
              rw [hrev_get 0 (by omega), hrev_get j2 (by omega)] at hr0j2
              rw [Sym2.eq_swap]; exact hr0j2
            have hb2last : s(C[b₂]'(by omega), C[C.length - 1]'(by omega)) ∈ O := by
              rw [hrev_get 0 (by omega), hrev_get j1 (by omega)] at hr0j1
              rw [Sym2.eq_swap]; exact hr0j1
            have hb_next_O : s(C[b]'(by omega), C[b + 1]'(by omega)) ∈ O := by
              rw [hrev_get (j2 - 1) (by omega), hrev_get j2 (by omega)] at hrprev
              have hidx : C.length - 1 - (j2 - 1) = b + 1 := by omega
              simp only [hidx] at hrprev; rw [Sym2.eq_swap]; exact hrprev
            have hb_prev_notO : s(C[b - 1]'(by omega), C[b]'(by omega)) ∉ O := by
              rw [hrev_get j2 (by omega), hrev_get (j2 + 1) (by omega)] at hrnext
              have hidx : C.length - 1 - (j2 + 1) = b - 1 := by omega
              simp only [hidx] at hrnext
              intro h; exact hrnext (by rw [Sym2.eq_swap]; exact h)
            rcases Nat.even_or_odd C.length with heven | hodd
            · -- Even path (`n = 6` or `n = 8`): `a ∈ {4, 6}` even, `b ∈ {1, 3}` odd, so `b ≤ a - 1`.
              have hb_le : b ≤ a - 1 := by
                dsimp only [b]
                obtain ⟨kn, hkn⟩ := heven; obtain ⟨ka, hka⟩ := ha_ev; obtain ⟨kj, hkj⟩ := hj2_ev; omega
              by_cases hbeq : b = a - 1
              · -- Op 3 at `j = a`!
                have hjm_last : s(C[a - 1]'(by omega), C[C.length - 1]'(by omega)) ∈ O := by
                  simpa [hbeq] using hblast
                exact hno_imp ⟨_, op3_even_path_to_cycle hM hO hP (by omega) heven
                  (j := a) (by omega) (by omega) h0a hjm_last⟩
              · -- Either `b = 1` (for `n = 6, a = 4` or `n = 8, a = 6`), or `n = 8, a = 6, b = 3`!
                have hb_cases : b = 1 ∨ (C.length = 8 ∧ a = 6 ∧ b = 3) := by
                  dsimp only [b] at hbeq ⊢
                  obtain ⟨kn, hkn⟩ := heven; obtain ⟨ka, hka⟩ := ha_ev; obtain ⟨kj, hkj⟩ := hj2_ev; omega
                rcases hb_cases with hb1 | ⟨h8, ha6, hb3⟩
                · have ha1_cases : a₁ = 1 ∨ a₁ = 2 ∨ (C.length = 8 ∧ a = 6 ∧ a₁ = 4) := by
                    dsimp only [b] at hb1
                    obtain ⟨kn, hkn⟩ := heven; obtain ⟨ka, hka⟩ := ha_ev; obtain ⟨kj, hkj⟩ := hj2_ev
                    rcases ha1_par with h | ⟨_, ⟨k, hk⟩⟩ <;> omega
                  rcases ha1_cases with ha1_1 | ha1_2 | ⟨h8, ha6, ha1_4⟩
                  · -- `a₁ = 1`: `C[1]` has 3 distinct `O`-neighbors `C[0], C[2], C[n - 1]`!
                    have h1_0 : s(C[1]'(by omega), C[0]'hlen_pos) ∈ O := by
                      rw [Sym2.eq_swap]; simpa [ha1_1] using h0a1
                    have h1_2 : s(C[1]'(by omega), C[2]'(by omega)) ∈ O := by
                      simpa [hb1] using hb_next_O
                    have h1_last : s(C[1]'(by omega), C[C.length - 1]'(by omega)) ∈ O := by
                      simpa [hb1] using hblast
                    exact deg_ge_three_contradiction hndO (hO.1.2 (C[1]'(by omega)))
                      h1_0 h1_2 h1_last
                      (list_getElem_ne_of_nodup hP.nodup (i := 0) (j := 2) (by omega) (by omega) (by omega))
                      (list_getElem_ne_of_nodup hP.nodup (i := 0) (j := C.length - 1) (by omega) (by omega) (by omega))
                      (list_getElem_ne_of_nodup hP.nodup (i := 2) (j := C.length - 1) (by omega) (by omega) (by omega))
                  · -- `a₁ = 2`: Op 3 at `j = 2`!
                    exact hno_imp ⟨_, op3_even_path_to_cycle hM hO hP (by omega) heven
                      (j := 2) (by omega) (by omega)
                      (by simpa [ha1_2] using h0a1) (by simpa [hb1] using hblast)⟩
                  · -- `n = 8, a = 6, a₁ = 4`: split on `b₂ ∈ {3, 5, 6}`!
                    have hb2_cases : b₂ = 3 ∨ b₂ = 5 ∨ b₂ = 6 := by
                      dsimp only [b₂]
                      rcases hj1_par with h | ⟨_, ⟨k, hk⟩⟩ <;> omega
                    rcases hb2_cases with hb2_3 | hb2_5 | hb2_6
                    · -- Op 3 at `j = 4`!
                      exact hno_imp ⟨_, op3_even_path_to_cycle hM hO hP (by omega) heven
                        (j := 4) (by omega) (by omega)
                        (by simpa [ha1_4] using h0a1) (by simpa [hb2_3] using hb2last)⟩
                    · -- Op 3 at `j = 6`!
                      exact hno_imp ⟨_, op3_even_path_to_cycle hM hO hP (by omega) heven
                        (j := 6) (by omega) (by omega)
                        (by simpa [ha6] using h0a) (by simpa [hb2_5] using hb2last)⟩
                    · -- `b₂ = 6`: `C[6]` has 3 distinct `O`-neighbors `C[0], C[5], C[7]`!
                      have h6_0 : s(C[6]'(by omega), C[0]'hlen_pos) ∈ O := by
                        rw [Sym2.eq_swap]; simpa [ha6] using h0a
                      have h6_5 : s(C[6]'(by omega), C[5]'(by omega)) ∈ O := by
                        rw [Sym2.eq_swap]; simpa [ha6] using hprev_a
                      have h6_7 : s(C[6]'(by omega), C[C.length - 1]'(by omega)) ∈ O := by
                        simpa [hb2_6] using hb2last
                      exact deg_ge_three_contradiction hndO (hO.1.2 (C[6]'(by omega)))
                        h6_0 h6_5 h6_7
                        (list_getElem_ne_of_nodup hP.nodup (i := 0) (j := 5) (by omega) (by omega) (by omega))
                        (list_getElem_ne_of_nodup hP.nodup (i := 0) (j := C.length - 1) (by omega) (by omega) (by omega))
                        (list_getElem_ne_of_nodup hP.nodup (i := 5) (j := C.length - 1) (by omega) (by omega) (by omega))
                · -- `n = 8, a = 6, b = 3`: `b₂ ∈ {5, 6}`!
                  have hb2_cases : b₂ = 5 ∨ b₂ = 6 := by
                    dsimp only [b, b₂] at hb3 ⊢
                    rcases hj1_par with h | ⟨_, ⟨k, hk⟩⟩ <;> omega
                  rcases hb2_cases with hb2_5 | hb2_6
                  · -- Op 3 at `j = 6`!
                    exact hno_imp ⟨_, op3_even_path_to_cycle hM hO hP (by omega) heven
                      (j := 6) (by omega) (by omega)
                      (by simpa [ha6] using h0a) (by simpa [hb2_5] using hb2last)⟩
                  · -- `b₂ = 6`: `C[6]` has 3 distinct `O`-neighbors `C[0], C[5], C[7]`!
                    have h6_0 : s(C[6]'(by omega), C[0]'hlen_pos) ∈ O := by
                      rw [Sym2.eq_swap]; simpa [ha6] using h0a
                    have h6_5 : s(C[6]'(by omega), C[5]'(by omega)) ∈ O := by
                      rw [Sym2.eq_swap]; simpa [ha6] using hprev_a
                    have h6_7 : s(C[6]'(by omega), C[C.length - 1]'(by omega)) ∈ O := by
                      simpa [hb2_6] using hb2last
                    exact deg_ge_three_contradiction hndO (hO.1.2 (C[6]'(by omega)))
                      h6_0 h6_5 h6_7
                      (list_getElem_ne_of_nodup hP.nodup (i := 0) (j := 5) (by omega) (by omega) (by omega))
                      (list_getElem_ne_of_nodup hP.nodup (i := 0) (j := C.length - 1) (by omega) (by omega) (by omega))
                      (list_getElem_ne_of_nodup hP.nodup (i := 5) (j := C.length - 1) (by omega) (by omega) (by omega))
            · -- Odd path (`n = 7` or `n = 9`): `b ∈ {2, 4}` even, `a ∈ {4, 6}` even, `b ≤ a`.
              have hb2 : 2 ≤ b := by
                dsimp only [b]
                obtain ⟨kn, hkn⟩ := hodd; obtain ⟨kj, hkj⟩ := hj2_ev; omega
              have hb4 : b ≤ 4 := by dsimp only [b]; omega
              have ha_lt2 : a + 2 < C.length := by
                obtain ⟨kn, hkn⟩ := hodd; obtain ⟨ka, hka⟩ := ha_ev; omega
              by_cases hba : b < a
              · exact hng0 (op4_odd_path_double_swap hM hO hP h9 hb2 hb4 hba ha_lt2
                  h0a hblast hb_prev_notO hnext_a)
              · -- `b = a`: `C[a]` has 3 distinct `O`-neighbors `C[0], C[a - 1], C[C.length - 1]`!
                have hba_eq : b = a := by omega
                have halast : s(C[a]'(by omega), C[C.length - 1]'(by omega)) ∈ O := by
                  simpa [hba_eq] using hblast
                have hne01 : C[0]'(by omega) ≠ C[a - 1]'(by omega) :=
                  list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)
                have hne02 : C[0]'(by omega) ≠ C[C.length - 1]'(by omega) :=
                  list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)
                have hne12 : C[a - 1]'(by omega) ≠ C[C.length - 1]'(by omega) :=
                  list_getElem_ne_of_nodup hP.nodup (by omega) (by omega) (by omega)
                exact deg_ge_three_contradiction hndO (hO.1.2 (C[a]'(by omega)))
                  (by rw [Sym2.eq_swap]; exact h0a)
                  (by rw [Sym2.eq_swap]; exact hprev_a)
                  halast hne01 hne02 hne12
          have h1 := hsum_le_add1 (by omega) hnot_both
          omega
  · -- Cycle component `C`: every vertex has `deg M = 2 ≥ deg O`, trivial!
    have hle : ∑ v ∈ C.toFinset, deg O v ≤ ∑ v ∈ C.toFinset, deg M v := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
      have h2 := (isCycleList_deg_and_neighbors hndM hM.1.2 hC hi).1
      have hO2 := hO.1.2 C[i]
      omega
    omega

/-- **Global Counting Theorem**: If `M` is a `C`-free 2-matching and `O` is a 2-ECS with
no `ImprovingSwap` of size `≤ 3`, then
`9 * O.card ≤ 10 * M.card + 9 * |{u | HasGoodExchange L G M O u}|`. -/
theorem exists_many_good_verts {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M O : Finset (Sym2 V)} (hM : IsCFreeTwoMatching L G M) (hO : IsTwoECS G O)
    (hno_imp : ¬ ∃ S, ImprovingSwap L G M O S) :
    9 * O.card ≤ 10 * M.card +
      9 * (by classical exact (Finset.univ.filter (fun u => HasGoodExchange L G M O u)).card) := by
  classical
  have hndM : NoDiag M := noDiag_of_subset_edgeFinset hM.1.1
  have hndO : NoDiag O := noDiag_of_subset_edgeFinset hO.1.1
  -- Prove by strong induction on `S.card` for any `M`-closed vertex set `S`.
  have hclosed_bound : ∀ n (S : Finset V), S.card = n → ClosedUnder M S →
      9 * ∑ v ∈ S, deg O v ≤
        10 * ∑ v ∈ S, deg M v +
        18 * (S.filter (fun u => HasGoodExchange L G M O u)).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard hcl
      by_cases hne : S = ∅
      · subst hne; simp
      · obtain ⟨u, huS⟩ := Finset.ne_empty_iff_nonempty.mp hne
        obtain ⟨C, huC, hcomp⟩ := twoMatching_component_classify hndM hM.1.2 u
        -- `C.toFinset ⊆ S` because `S` is `ClosedUnder M` and `C` is connected in `M`.
        have hC_sub_S : C.toFinset ⊆ S := by
          intro x hx
          obtain ⟨i0, hi0, hu_eq⟩ := List.getElem_of_mem huC
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
          rcases hcomp with hP | hC
          · -- Path connectivity: walk from `i0` to `j`
            by_cases hij : i0 ≤ j
            · have hfwd : ∀ d (hd : i0 + d < C.length), C[i0 + d]'hd ∈ S := by
                intro d
                induction d with
                | zero => intro _; simpa [hu_eq] using huS
                | succ d ihd =>
                  intro hd
                  have hd' : i0 + d + 1 < C.length := by omega
                  exact hcl _ (ihd (by omega)) _ (by
                    have := hP.adj (i0 + d) hd'
                    have heq : i0 + d + 1 = i0 + (d + 1) := by omega
                    simpa only [heq] using this)
              have h1 := hfwd (j - i0) (by omega)
              have heq : i0 + (j - i0) = j := by omega
              simpa only [heq] using h1
            · have hbwd : ∀ d, d ≤ i0 → C[i0 - d]'(by omega) ∈ S := by
                intro d
                induction d with
                | zero => intro _; simpa [hu_eq] using huS
                | succ d ihd =>
                  intro hd
                  exact hcl _ (ihd (by omega)) _ (by
                    have := hP.adj (i0 - (d + 1)) (by omega)
                    have heq : i0 - (d + 1) + 1 = i0 - d := by omega
                    simp only [heq] at this
                    rwa [Sym2.eq_swap])
              have h1 := hbwd (i0 - j) (by omega)
              have heq : i0 - (i0 - j) = j := by omega
              simpa only [heq] using h1
          · -- Cycle connectivity: walk forward around `C`
            have hlen := hC.len_ge
            have hreach : ∀ d, C[(i0 + d) % C.length]'(Nat.mod_lt _ (by omega)) ∈ S := by
              intro d
              induction d with
              | zero => simp only [Nat.add_zero, Nat.mod_eq_of_lt hi0]; rwa [hu_eq]
              | succ d ihd =>
                have hstep := hC.adj ((i0 + d) % C.length) (Nat.mod_lt _ (by omega))
                have hmod : ((i0 + d) % C.length + 1) % C.length = (i0 + (d + 1)) % C.length := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                simp only [hmod] at hstep
                exact hcl _ ihd _ hstep
            let d := (j + C.length - i0) % C.length
            have hmod : (i0 + d) % C.length = j := by
              dsimp [d]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have h1 : i0 + (j + C.length - i0) = j + C.length := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            simpa only [hmod] using hreach d
        -- `S \ C.toFinset` is also `ClosedUnder M` and has strictly smaller card!
        let Srem := S \ C.toFinset
        have hSrem_cl : ClosedUnder M Srem := by
          intro x hx w hxw
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hcl x hx.1 w hxw, fun hwC => hx.2 ?_⟩
          rw [List.mem_toFinset] at hwC ⊢
          rcases hcomp with hP | hC
          · exact isPathList_closed hndM hM.1.2 hP hwC (by rw [Sym2.eq_swap]; exact hxw)
          · exact isCycleList_closed hndM hM.1.2 hC hwC (by rw [Sym2.eq_swap]; exact hxw)
        have hSrem_lt : Srem.card < n := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
          have : u ∈ Srem := heq.symm ▸ huS
          exact (Finset.mem_sdiff.mp this).2 (List.mem_toFinset.mpr huC)
        have hih := ih Srem.card hSrem_lt Srem rfl hSrem_cl
        have hcomp_b := component_dichotomy hM hO hno_imp hcomp
        have hdisj : Disjoint Srem C.toFinset := Finset.sdiff_disjoint
        have hunion : Srem ∪ C.toFinset = S := Finset.sdiff_union_of_subset hC_sub_S
        have hsumO : ∑ v ∈ S, deg O v = ∑ v ∈ Srem, deg O v + ∑ v ∈ C.toFinset, deg O v := by
          rw [← hunion, Finset.sum_union hdisj]
        have hsumM : ∑ v ∈ S, deg M v = ∑ v ∈ Srem, deg M v + ∑ v ∈ C.toFinset, deg M v := by
          rw [← hunion, Finset.sum_union hdisj]
        have hfilt : (S.filter (fun u => HasGoodExchange L G M O u)).card =
            (Srem.filter (fun u => HasGoodExchange L G M O u)).card +
            (C.toFinset.filter (fun u => HasGoodExchange L G M O u)).card := by
          rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint]
          exact hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        omega
  have hall := hclosed_bound (Finset.univ : Finset V).card Finset.univ rfl
    (fun _ _ _ _ => Finset.mem_univ _)
  rw [sum_deg_eq_two_mul_card hndO, sum_deg_eq_two_mul_card hndM] at hall
  omega

end LocalExchanges

end TwoECS
