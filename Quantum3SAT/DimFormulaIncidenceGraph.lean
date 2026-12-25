/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaTreeBuild
public import Quantum3SAT.DimFormulaTreeResults
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The bipartite incidence graph

We relate the numerical tree criterion and the recursive message construction
to `SimpleGraph.IsTree`. The vertices are the disjoint union of the index type
and the site type, so repeated supports still give separate clause vertices.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {e : I → Finset V} {A B : Finset I} {T U R Q : Finset V} {r : V} {i : I}

/-- A site is adjacent to precisely the clauses containing it. -/
def incidenceGraph (e : I → Finset V) : SimpleGraph (I ⊕ V) where
  Adj
    | .inl i, .inr v => v ∈ e i
    | .inr v, .inl i => v ∈ e i
    | _, _ => False
  symm := by
    constructor
    rintro (_ | _) (_ | _) h <;> exact h
  loopless := by
    constructor
    rintro (_ | _) h <;> exact h

namespace IncidenceGraph

private def flagEdge (e : I → Finset V) (p : Σ i, ↥(e i)) : (incidenceGraph e).edgeSet :=
  ⟨s(Sum.inl p.1, Sum.inr p.2.val), (SimpleGraph.mem_edgeSet _).mpr p.2.property⟩

omit [DecidableEq I] [DecidableEq V] in
private theorem flagEdge_bijective (e : I → Finset V) : Function.Bijective (flagEdge e) := by
  constructor
  · rintro ⟨i, v⟩ ⟨j, w⟩ he
    have h : s(Sum.inl i, Sum.inr v.val) = s(Sum.inl j, Sum.inr w.val) :=
      congrArg Subtype.val he
    rcases Sym2.eq_iff.mp h with ⟨hi, hv⟩ | ⟨h, _⟩
    · obtain rfl := Sum.inl.inj hi
      have this : v = w := Subtype.ext (Sum.inr.inj hv)
      rw [this]
    · contradiction
  · rintro ⟨x, hx⟩
    induction x using Sym2.inductionOn with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at hx
      cases a <;> cases b
      · exact False.elim hx
      · exact ⟨⟨_, _, hx⟩, rfl⟩
      · exact ⟨⟨_, _, hx⟩, Subtype.ext Sym2.eq_swap⟩
      · exact False.elim hx

omit [DecidableEq I] [DecidableEq V] in
/-- Count incidences by clause vertices. -/
theorem edge_count [Fintype I] (e : I → Finset V) :
    (incidenceGraph e).edgeSet.ncard = ∑ i, (e i).card := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective _ (flagEdge_bijective e)),
    Nat.card_sigma]
  simp

/-- Restricting the clauses and shortening their supports induces an embedding. -/
def block (e : I → Finset V) (A : Finset I) (T : Finset V) :
    incidenceGraph (blockSupports e A T) ↪g incidenceGraph e where
  toEmbedding := (Function.Embedding.subtype (· ∈ A)).sumMap
    (Function.Embedding.subtype (· ∈ T))
  map_rel_iff' := by
    rintro (_ | _) (_ | _) <;> simp [incidenceGraph, blockSupports]

omit [DecidableEq I] in
theorem block_edge_count (e : I → Finset V) (A : Finset I) (T : Finset V) :
    (incidenceGraph (blockSupports e A T)).edgeSet.ncard =
      ∑ i ∈ A, (e i ∩ T).card := by
  rw [edge_count, ← sum_coe_sort A]
  simp only [blockSupports, card_subtype, filter_mem_eq_inter]

omit [DecidableEq I] in
theorem strict_of_acyclic (h : (incidenceGraph e).IsAcyclic)
    (A : Finset I) (hne : A.Nonempty) (T : Finset V) :
    (∑ i ∈ A, (e i ∩ T).card) < A.card + T.card := by
  obtain ⟨i, hi⟩ := hne
  let _ : Nonempty (↥A ⊕ ↥T) := ⟨Sum.inl ⟨i, hi⟩⟩
  have h' := (h.embedding (block e A T)).ncard_edgeSet_add_one_le_card
  rw [block_edge_count, Nat.card_sum] at h'
  simpa using h'

omit [DecidableEq I] in
theorem counts [Fintype I] [Fintype V] (h : (incidenceGraph e).IsTree)
    (hs : ∀ i, 2 ≤ (e i).card) : IncidenceTree e univ univ := by
  refine ⟨fun _ _ => subset_univ _, fun i _ => hs i, ?_, ?_⟩
  · have h' := h.ncard_edgeSet_add_one
    rw [edge_count, Nat.card_sum] at h'
    simpa using h'
  · intro S _ hS
    have h' := strict_of_acyclic h.isAcyclic S hS (S.biUnion e)
    have heq : (∑ i ∈ S, (e i ∩ S.biUnion e).card) = ∑ i ∈ S, (e i).card :=
      sum_congr rfl fun _ hi => by rw [inter_eq_left.mpr (subset_biUnion_of_mem e hi)]
    rwa [heq] at h'

end IncidenceGraph

/-- In each component the root reaches every clause and site in that component. -/
theorem ForestMessage.reaches {a : TreeMessage} (h : ForestMessage e A T R a) :
    (∀ i ∈ A, ∃ r ∈ R, (incidenceGraph e).Reachable (.inr r) (.inl i)) ∧
    (∀ v ∈ T, ∃ r ∈ R, (incidenceGraph e).Reachable (.inr r) (.inr v)) := by
  induction h with
  | leaf r =>
    refine ⟨by simp, ?_⟩
    intro v hv
    exact ⟨v, hv, SimpleGraph.Reachable.refl _⟩
  | join _ _ _ _ h₁ h₂ =>
    constructor
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · obtain ⟨s, hs, hp⟩ := h₁.1 _ hi
        exact ⟨s, mem_union_left _ hs, hp⟩
      · obtain ⟨s, hs, hp⟩ := h₂.1 _ hi
        exact ⟨s, mem_union_right _ hs, hp⟩
    · intro v hv
      rcases mem_union.mp hv with hv | hv
      · obtain ⟨s, hs, hp⟩ := h₁.2 _ hv
        exact ⟨s, mem_union_left _ hs, hp⟩
      · obtain ⟨s, hs, hp⟩ := h₂.2 _ hv
        exact ⟨s, mem_union_right _ hs, hp⟩
  | @attach A B T U Q s j a b _ _ _ _ _ he h₁ h₂ =>
    have hr : (incidenceGraph e).Reachable (.inr s) (.inl j) :=
      SimpleGraph.Adj.reachable (show s ∈ e j by simp [he])
    have hc (u) (hu : u ∈ Q) : (incidenceGraph e).Reachable (.inr s) (.inr u) :=
      hr.trans (SimpleGraph.Adj.reachable (show u ∈ e j by simp [he, hu]))
    constructor
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨s, mem_singleton_self _, hr⟩
      rcases mem_union.mp hi with hi | hi
      · exact h₁.1 _ hi
      obtain ⟨u, hu, hp⟩ := h₂.1 _ hi
      exact ⟨s, mem_singleton_self _, (hc u hu).trans hp⟩
    · intro v hv
      rcases mem_union.mp hv with hv | hv
      · exact h₁.2 _ hv
      obtain ⟨u, hu, hp⟩ := h₂.2 _ hv
      exact ⟨s, mem_singleton_self _, (hc u hu).trans hp⟩

omit [DecidableEq I] in
theorem IncidenceTree.nonempty (h : IncidenceTree e A T) : T.Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · have hs : T.card = 1 := by simpa using h.total.symm
    exact card_pos.mp (by omega)
  · exact (card_pos.mp (show 0 < (e i).card by have := h.size i hi; omega)).mono (h.covers i hi)

variable [Fintype I] [Fintype V]

theorem IncidenceTree.isTree (h : IncidenceTree e univ univ) :
    (incidenceGraph e).IsTree := by
  obtain ⟨r, hr⟩ := h.nonempty
  obtain ⟨a, ha⟩ := h.construct hr
  rw [SimpleGraph.isTree_iff_connected_and_card, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨.inr r, ?_⟩, ?_⟩
  · rintro (i | v)
    · obtain ⟨s, hs, hp⟩ := ha.reaches.1 i (mem_univ _)
      rwa [mem_singleton.mp hs] at hp
    · obtain ⟨s, hs, hp⟩ := ha.reaches.2 v (mem_univ _)
      rwa [mem_singleton.mp hs] at hp
  · rw [Nat.card_coe_set_eq, IncidenceGraph.edge_count, Nat.card_sum]
    simpa using h.total

/-- Equivalence of the tree count test and the usual graph predicate. -/
theorem incidenceGraph_tree_iff :
    IncidenceTree e univ univ ↔ (incidenceGraph e).IsTree ∧ ∀ i, 2 ≤ (e i).card :=
  ⟨fun h => ⟨h.isTree, fun i => h.size i (mem_univ _)⟩,
    fun ⟨h, hs⟩ => IncidenceGraph.counts h hs⟩

/-- Every root of an incidence tree admits a unique message value. -/
theorem incidenceGraph_rooted (h : (incidenceGraph e).IsTree) (hs : ∀ i, 2 ≤ (e i).card)
    (r : V) : ∃! a, ForestMessage e univ univ {r} a := by
  obtain ⟨a, ha⟩ := (IncidenceGraph.counts h hs).construct (mem_univ r)
  refine ⟨a, ha, fun b hb => TreeMessage.ext ?_ ?_⟩
  · exact hb.values.1.trans ha.values.1.symm
  · exact hb.values.2.trans ha.values.2.symm

/-- At any root the first entry is the common generic dimension. -/
theorem incidenceTree_dimensions (h : (incidenceGraph e).IsTree) (hs : ∀ i, 2 ≤ (e i).card)
    (r : V) : ∃ a, ForestMessage e univ univ {r} a ∧
      (gDim e : ℤ) = a.D ∧ (pDim e : ℤ) = a.D ∧ SDR e := by
  obtain ⟨a, ha, _⟩ := incidenceGraph_rooted h hs r
  exact ⟨a, ha, ha.dimensions⟩

/-- For a tree of two-site clauses, the dimension is one more than the number of sites. -/
theorem graph_tree_dimensions (h : (incidenceGraph e).IsTree) (h₂ : ∀ i, (e i).card = 2) :
    gDim e = Fintype.card V + 1 ∧ pDim e = Fintype.card V + 1 := by
  have hc := IncidenceGraph.counts h (fun i => (h₂ i).ge)
  obtain ⟨r, hr⟩ := hc.nonempty
  obtain ⟨a, ha⟩ := hc.construct hr
  exact ha.graph_dimensions h₂

end Quantum3SAT
