import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith

set_option linter.unusedSectionVars false

/-!
# Basic Definitions for Maximum 2-Edge-Colorable Subgraph (2-ECS)

This file defines finite edge-set representations of subgraphs, vertex degrees,
handshaking, symmetric difference cardinality identities, matchings, 2-matchings,
odd cycles, C-free 2-matchings, 2-ECS, and `opt2ECS`.
-/

namespace TwoECS

section Basic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The simple graph induced by a finite set of unordered pairs `M : Finset (Sym2 V)`. -/
def toSimpleGraph (M : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (M : Set (Sym2 V))

/-- An edge set contains no self-loops (diagonal elements). -/
def NoDiag (M : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ M, ¬ e.IsDiag

lemma noDiag_subset {M₁ M₂ : Finset (Sym2 V)} (h : M₁ ⊆ M₂) (h₂ : NoDiag M₂) : NoDiag M₁ :=
  fun e he => h₂ e (h he)

lemma noDiag_empty : NoDiag (∅ : Finset (Sym2 V)) := by
  intro e he; simp at he

lemma noDiag_union {M₁ M₂ : Finset (Sym2 V)} (h₁ : NoDiag M₁) (h₂ : NoDiag M₂) :
    NoDiag (M₁ ∪ M₂) := by
  intro e he
  rcases Finset.mem_union.mp he with h | h
  · exact h₁ e h
  · exact h₂ e h

lemma noDiag_symmDiff {M₁ M₂ : Finset (Sym2 V)} (h₁ : NoDiag M₁) (h₂ : NoDiag M₂) :
    NoDiag (symmDiff M₁ M₂) :=
  noDiag_subset Finset.symmDiff_subset_union (noDiag_union h₁ h₂)

lemma noDiag_of_subset_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : M ⊆ G.edgeFinset) : NoDiag M := by
  intro e he
  have hmem : e ∈ G.edgeSet := (SimpleGraph.mem_edgeFinset).mp (hM he)
  exact G.not_isDiag_of_mem_edgeSet hmem

@[simp]
lemma toSimpleGraph_adj {M : Finset (Sym2 V)} {u v : V} :
    (toSimpleGraph M).Adj u v ↔ s(u, v) ∈ M ∧ u ≠ v := by
  simp [toSimpleGraph, SimpleGraph.fromEdgeSet_adj]

lemma toSimpleGraph_adj_iff {M : Finset (Sym2 V)} (hM : NoDiag M) {u v : V} :
    (toSimpleGraph M).Adj u v ↔ s(u, v) ∈ M := by
  rw [toSimpleGraph_adj]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    intro heq
    subst heq
    exact hM s(u, u) h (by simp)

lemma toSimpleGraph_mono {M₁ M₂ : Finset (Sym2 V)} (h : M₁ ⊆ M₂) :
    toSimpleGraph M₁ ≤ toSimpleGraph M₂ := by
  intro u v huv
  rw [toSimpleGraph_adj] at huv ⊢
  exact ⟨h huv.1, huv.2⟩

/-- The set of edges in `M` incident to vertex `v`. -/
def incident (M : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) :=
  M.filter (fun e => v ∈ e)

/-- The degree of vertex `v` in edge set `M`. -/
def deg (M : Finset (Sym2 V)) (v : V) : ℕ :=
  (incident M v).card

/-- The set of neighbors of vertex `v` in edge set `M`. -/
def neighbors (M : Finset (Sym2 V)) (v : V) : Finset V :=
  Finset.univ.filter (fun u => s(v, u) ∈ M ∧ v ≠ u)

lemma mem_incident {M : Finset (Sym2 V)} {v : V} {e : Sym2 V} :
    e ∈ incident M v ↔ e ∈ M ∧ v ∈ e := by
  simp [incident]

lemma mem_neighbors {M : Finset (Sym2 V)} {v u : V} :
    u ∈ neighbors M v ↔ s(v, u) ∈ M ∧ v ≠ u := by
  simp [neighbors]

lemma mem_neighbors_iff {M : Finset (Sym2 V)} (hM : NoDiag M) {v u : V} :
    u ∈ neighbors M v ↔ s(v, u) ∈ M := by
  rw [mem_neighbors]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    intro heq
    subst heq
    exact hM s(v, v) h (by simp)

lemma deg_eq_card_neighbors {M : Finset (Sym2 V)} (hM : NoDiag M) (v : V) :
    deg M v = (neighbors M v).card := by
  unfold deg
  symm
  apply Finset.card_bij (fun u _ => s(v, u))
  · intro u hu
    rw [mem_neighbors] at hu
    rw [mem_incident]
    exact ⟨hu.1, Sym2.mem_mk_left v u⟩
  · intro u₁ _ u₂ _ heq
    have := (Sym2.eq_iff.mp heq)
    rcases this with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · intro e he
    rw [mem_incident] at he
    rcases he with ⟨heM, hve⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := by
        intro hab
        subst hab
        exact hM s(a, a) heM (by simp)
      rw [Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact ⟨b, mem_neighbors.mpr ⟨heM, hne⟩, rfl⟩
      · exact ⟨a, mem_neighbors.mpr ⟨by rwa [Sym2.eq_swap], hne.symm⟩, Sym2.eq_swap⟩

@[simp]
lemma deg_empty (v : V) : deg (∅ : Finset (Sym2 V)) v = 0 := by
  simp [deg, incident]

lemma deg_mono {M₁ M₂ : Finset (Sym2 V)} (h : M₁ ⊆ M₂) (v : V) :
    deg M₁ v ≤ deg M₂ v := by
  apply Finset.card_le_card
  intro e he
  rw [mem_incident] at he ⊢
  exact ⟨h he.1, he.2⟩

lemma deg_union_le (M₁ M₂ : Finset (Sym2 V)) (v : V) :
    deg (M₁ ∪ M₂) v ≤ deg M₁ v + deg M₂ v := by
  unfold deg incident
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

lemma deg_insert_of_not_mem {M : Finset (Sym2 V)} {e : Sym2 V} (he : e ∉ M) (v : V) :
    deg (insert e M) v = deg M v + (if v ∈ e then 1 else 0) := by
  unfold deg incident
  rw [Finset.filter_insert]
  split_ifs with hv
  · rw [Finset.card_insert_of_notMem]
    · simp [he]
  · simp

lemma deg_erase_of_mem {M : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ M) (v : V) :
    deg (M.erase e) v + (if v ∈ e then 1 else 0) = deg M v := by
  have h := deg_insert_of_not_mem (M := M.erase e) (e := e) (Finset.notMem_erase e M) v
  rw [Finset.insert_erase he] at h
  exact h.symm

lemma deg_symmDiff_eq_of_disjoint_incident {M F : Finset (Sym2 V)} {v : V}
    (h : ∀ e ∈ F, v ∉ e) : deg (symmDiff M F) v = deg M v := by
  unfold deg incident
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_symmDiff]
  constructor
  · rintro ⟨⟨hm, _⟩ | ⟨hf, _⟩, hv⟩
    · exact ⟨hm, hv⟩
    · exact False.elim (h e hf hv)
  · rintro ⟨hm, hv⟩
    refine ⟨Or.inl ⟨hm, ?_⟩, hv⟩
    intro hf
    exact h e hf hv

/-- Handshaking lemma for a loop-free finite edge set: `∑ v, deg M v = 2 * M.card`. -/
lemma sum_deg_eq_two_mul_card {M : Finset (Sym2 V)} (hM : NoDiag M) :
    ∑ v : V, deg M v = 2 * M.card := by
  unfold deg incident
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hterm : ∀ e ∈ M, ∑ v : V, (if v ∈ e then (1 : ℕ) else 0) = 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := by
        intro hab
        subst hab
        exact hM s(a, a) he (by simp)
      have hfilt : (Finset.univ.filter (fun v : V => v ∈ s(a, b))) = {a, b} := by
        ext v
        simp [Sym2.mem_iff]
      rw [← Finset.card_filter, hfilt, Finset.card_pair hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Symmetric Difference Identities -/

lemma symmDiff_subset_of_subset {α : Type*} [DecidableEq α] {M F E : Finset α}
    (hM : M ⊆ E) (hF : F ⊆ E) : symmDiff M F ⊆ E :=
  Finset.symmDiff_subset_union.trans (Finset.union_subset hM hF)

lemma symmDiff_inter_right {α : Type*} [DecidableEq α] (M F O : Finset α) :
    symmDiff M F ∩ O = symmDiff (M ∩ O) (F ∩ O) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_symmDiff]
  tauto

lemma card_symmDiff_add_card_inter {α : Type*} [DecidableEq α] (M F : Finset α) :
    (symmDiff M F).card + (M ∩ F).card = M.card + (F \ M).card := by
  have h1 : symmDiff M F = (M \ F) ∪ (F \ M) := rfl
  have hdisj1 : Disjoint (M \ F) (F \ M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  rw [h1, Finset.card_union_of_disjoint hdisj1]
  have h2 : (M \ F).card + (M ∩ F).card = M.card := Finset.card_sdiff_add_card_inter M F
  omega

lemma card_symmDiff_eq_iff {α : Type*} [DecidableEq α] (M F : Finset α) :
    (symmDiff M F).card = M.card ↔ (F \ M).card = (M ∩ F).card := by
  have h := card_symmDiff_add_card_inter M F
  omega

lemma card_symmDiff_gt_iff {α : Type*} [DecidableEq α] (M F : Finset α) :
    M.card < (symmDiff M F).card ↔ (M ∩ F).card < (F \ M).card := by
  have h := card_symmDiff_add_card_inter M F
  omega

lemma card_symmDiff_biUnion_of_pairwiseDisjoint {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Finset α) (U : Finset β) (S : β → Finset α)
    (hdisj : (U : Set β).PairwiseDisjoint S) :
    (symmDiff M (U.biUnion S)).card + ∑ u ∈ U, (M ∩ S u).card =
      M.card + ∑ u ∈ U, (S u \ M).card := by
  have h := card_symmDiff_add_card_inter M (U.biUnion S)
  have h1 : M ∩ U.biUnion S = U.biUnion (fun u => M ∩ S u) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun ⟨hm, a, ha, hsa⟩ => ⟨a, ha, hm, hsa⟩, fun ⟨a, ha, hm, hsa⟩ => ⟨hm, a, ha, hsa⟩⟩
  have h2 : U.biUnion S \ M = U.biUnion (fun u => S u \ M) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨a, ha, hsa⟩, hm⟩ => ⟨a, ha, hsa, hm⟩, fun ⟨a, ha, hsa, hm⟩ => ⟨⟨a, ha, hsa⟩, hm⟩⟩
  have hd1 : (U : Set β).PairwiseDisjoint (fun u => M ∩ S u) := by
    intro u hu v hv huv
    exact (hdisj hu hv huv).mono Finset.inter_subset_right Finset.inter_subset_right
  have hd2 : (U : Set β).PairwiseDisjoint (fun u => S u \ M) := by
    intro u hu v hv huv
    exact (hdisj hu hv huv).mono Finset.sdiff_subset Finset.sdiff_subset
  rw [h1, Finset.card_biUnion hd1, h2, Finset.card_biUnion hd2] at h
  exact h

lemma card_symmDiff_biUnion_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Finset α) (U : Finset β) (S : β → Finset α)
    (hdisj : (U : Set β).PairwiseDisjoint S)
    (hpres : ∀ u ∈ U, (symmDiff M (S u)).card = M.card) :
    (symmDiff M (U.biUnion S)).card = M.card := by
  have h := card_symmDiff_biUnion_of_pairwiseDisjoint M U S hdisj
  have heq : ∑ u ∈ U, (S u \ M).card = ∑ u ∈ U, (M ∩ S u).card := by
    apply Finset.sum_congr rfl
    intro u hu
    exact (card_symmDiff_eq_iff M (S u)).mp (hpres u hu)
  omega

lemma card_symmDiff_biUnion_inter_ge {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M O : Finset α) (U : Finset β) (S : β → Finset α)
    (hdisj : (U : Set β).PairwiseDisjoint S)
    (hgain : ∀ u ∈ U, (M ∩ O).card < (symmDiff M (S u) ∩ O).card) :
    (M ∩ O).card + U.card ≤ (symmDiff M (U.biUnion S) ∩ O).card := by
  rw [symmDiff_inter_right]
  have hbi : U.biUnion S ∩ O = U.biUnion (fun u => S u ∩ O) := by
    ext x; simp only [Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun ⟨⟨a, ha, hsa⟩, ho⟩ => ⟨a, ha, hsa, ho⟩, fun ⟨a, ha, hsa, ho⟩ => ⟨⟨a, ha, hsa⟩, ho⟩⟩
  rw [hbi]
  have hd : (U : Set β).PairwiseDisjoint (fun u => S u ∩ O) := by
    intro u hu v hv huv
    exact (hdisj hu hv huv).mono Finset.inter_subset_left Finset.inter_subset_left
  have h := card_symmDiff_biUnion_of_pairwiseDisjoint (M ∩ O) U (fun u => S u ∩ O) hd
  have hsum : ∑ u ∈ U, ((M ∩ O) ∩ (S u ∩ O)).card + U.card ≤
      ∑ u ∈ U, ((S u ∩ O) \ (M ∩ O)).card := by
    have h1 : ∀ u ∈ U, ((M ∩ O) ∩ (S u ∩ O)).card + 1 ≤ ((S u ∩ O) \ (M ∩ O)).card := by
      intro u hu
      have hg := hgain u hu
      rw [symmDiff_inter_right] at hg
      have hlt := (card_symmDiff_gt_iff (M ∩ O) (S u ∩ O)).mp hg
      omega
    calc ∑ u ∈ U, ((M ∩ O) ∩ (S u ∩ O)).card + U.card
        = ∑ u ∈ U, (((M ∩ O) ∩ (S u ∩ O)).card + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ u ∈ U, ((S u ∩ O) \ (M ∩ O)).card := Finset.sum_le_sum h1
  omega

/-! ### Core 2-ECS Definitions -/

/-- A matching of `G`: a subset of `G.edgeFinset` with maximum degree at most 1. -/
def IsMatching (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ v : V, deg M v ≤ 1

/-- A 2-matching of `G`: a subset of `G.edgeFinset` with maximum degree at most 2. -/
def IsTwoMatching (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ v : V, deg M v ≤ 2

/-- `M` contains an odd cycle. -/
def HasOddCycle (M : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (p : (toSimpleGraph M).Walk v v), p.IsCycle ∧ Odd p.length

/-- `M` contains an odd cycle of length at most `2 * L - 1`. -/
def HasShortOddCycle (L : ℕ) (M : Finset (Sym2 V)) : Prop :=
  ∃ (v : V) (p : (toSimpleGraph M).Walk v v), p.IsCycle ∧ Odd p.length ∧ p.length ≤ 2 * L - 1

/-- A `C`-free 2-matching of `G` (forbidding all odd cycles of length at most `2 * L - 1`). -/
def IsCFreeTwoMatching (L : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset (Sym2 V)) : Prop :=
  IsTwoMatching G M ∧ ¬ HasShortOddCycle L M

/-- A 2-edge-colorable subgraph (2-ECS) of `G`: a 2-matching with no odd cycles. -/
def IsTwoECS (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V)) : Prop :=
  IsTwoMatching G M ∧ ¬ HasOddCycle M

lemma isTwoMatching_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTwoMatching G ∅ := by
  refine ⟨Finset.empty_subset _, fun v => by simp⟩

lemma not_hasOddCycle_empty : ¬ HasOddCycle (∅ : Finset (Sym2 V)) := by
  rintro ⟨v, p, hp, _⟩
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons hadj _ =>
    rw [toSimpleGraph_adj] at hadj
    exact Finset.notMem_empty _ hadj.1

lemma not_hasShortOddCycle_empty (L : ℕ) : ¬ HasShortOddCycle L (∅ : Finset (Sym2 V)) := by
  rintro ⟨v, p, hp, hodd, _⟩
  exact not_hasOddCycle_empty ⟨v, p, hp, hodd⟩

lemma isTwoECS_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsTwoECS G ∅ :=
  ⟨isTwoMatching_empty G, not_hasOddCycle_empty⟩

lemma isCFreeTwoMatching_empty (L : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCFreeTwoMatching L G ∅ :=
  ⟨isTwoMatching_empty G, not_hasShortOddCycle_empty L⟩

lemma isTwoECS_subset {G : SimpleGraph V} [DecidableRel G.Adj] {M₁ M₂ : Finset (Sym2 V)}
    (hsub : M₁ ⊆ M₂) (hM₂ : IsTwoECS G M₂) : IsTwoECS G M₁ := by
  refine ⟨⟨hsub.trans hM₂.1.1, fun v => (deg_mono hsub v).trans (hM₂.1.2 v)⟩, ?_⟩
  rintro ⟨v, p, hp, hodd⟩
  exact hM₂.2 ⟨v, p.mapLe (toSimpleGraph_mono hsub), hp.mapLe _, by simpa using hodd⟩

lemma isCFreeTwoMatching_of_isTwoECS {L : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (h : IsTwoECS G M) : IsCFreeTwoMatching L G M := by
  refine ⟨h.1, ?_⟩
  rintro ⟨v, p, hp, hodd, _⟩
  exact h.2 ⟨v, p, hp, hodd⟩

/-- The maximum number of edges in a 2-ECS of `G`. -/
noncomputable def opt2ECS (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := by
  classical
  exact (G.edgeFinset.powerset.filter (IsTwoECS G)).sup Finset.card

lemma card_le_opt2ECS {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : IsTwoECS G M) : M.card ≤ opt2ECS G := by
  classical
  unfold opt2ECS
  apply Finset.le_sup (f := Finset.card)
  simp [hM, hM.1.1]

lemma exists_opt2ECS (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ O : Finset (Sym2 V), IsTwoECS G O ∧ O.card = opt2ECS G := by
  classical
  have hne : (G.edgeFinset.powerset.filter (IsTwoECS G)).Nonempty :=
    ⟨∅, by simp [isTwoECS_empty]⟩
  obtain ⟨O, hOmem, hOmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter] at hOmem
  exact ⟨O, hOmem.2, hOmax.symm⟩

end Basic

end TwoECS
