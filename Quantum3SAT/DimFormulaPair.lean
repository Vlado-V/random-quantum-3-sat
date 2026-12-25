/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairKernelDefs
public import Quantum3SAT.DimFormulaGraphResults

/-!
# The tree case for indexed pairs

The site cut condition implies connectedness of the full incidence graph.
For pairs the count of incidences is twice the number of clauses. The
incidence tree theorem therefore applies at the usual tree count, including
the one-site graph with no edges.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  {e : I → Finset V}

namespace PairConnected

omit [DecidableEq I] [Fintype I] in
/-- A cut across the sites suffices for the connectivity of the bipartite graph
provided every clause has at least one site. -/
theorem incidence_connected_of_nonempty (h : PairConnected e) (he : ∀ i, (e i).Nonempty) :
    (incidenceGraph e).Connected := by
  classical
  obtain ⟨r⟩ := h.1
  let S := univ.filter fun v => (incidenceGraph e).Reachable (.inr r) (.inr v)
  have hr : r ∈ S := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hS : S = univ := by
    by_contra hne
    obtain ⟨i, a, b, ha, hb, hai, hbi⟩ := h.2 S ⟨r, hr⟩ hne
    have ha' : (incidenceGraph e).Reachable (.inr r) (.inr a) := (mem_filter.mp ha).2
    have hpath : (incidenceGraph e).Reachable (.inr a) (.inl i) :=
      SimpleGraph.Adj.reachable hai
    exact hb (mem_filter.mpr ⟨mem_univ _, (ha'.trans hpath).trans (SimpleGraph.Adj.reachable hbi)⟩)
  have all (v : V) : (incidenceGraph e).Reachable (.inr r) (.inr v) :=
    (mem_filter.mp (show v ∈ S by rw [hS]; exact mem_univ _)).2
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨.inr r, ?_⟩
  rintro (i | v)
  · obtain ⟨v, hv⟩ := he i
    exact (all v).trans (SimpleGraph.Adj.reachable hv)
  · exact all v

omit [DecidableEq I] in
theorem incidence_connected (h : PairConnected e) (h₂ : PairFamily e) :
    (incidenceGraph e).Connected :=
  h.incidence_connected_of_nonempty fun i => card_pos.mp (by rw [h₂.1]; decide)

omit [DecidableEq I] in
/-- The incidence graph of a connected graph with `n-1` pairs is a tree. -/
theorem tree (h : PairConnected e) (h₂ : PairFamily e)
    (hc : Fintype.card I + 1 = Fintype.card V) : (incidenceGraph e).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨h.incidence_connected h₂, ?_⟩
  rw [Nat.card_coe_set_eq, IncidenceGraph.edge_count, Nat.card_sum]
  simp only [h₂.1, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  omega

omit [DecidableEq I] in
/-- Up to `n` pairs, each connected incidence graph is a pseudoforest. -/
theorem pseudoforest (h : PairConnected e) (h₂ : PairFamily e)
    (hc : Fintype.card I ≤ Fintype.card V) : IncidencePseudoforest e := by
  have hg : AtMostOneCycle (incidenceGraph e) := by
    rw [AtMostOneCycle.iff_connected (h.incidence_connected h₂),
      IncidenceGraph.edge_count, Nat.card_sum]
    simp only [h₂.1, sum_const, card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
    omega
  rw [incidenceGraph_pseudoforest_iff]
  exact fun c => hg.comap c.toSimpleGraph_hom Subtype.val_injective

/-- The tree dimension is the number of sites plus one, in either model. -/
theorem tree_dimensions (h : PairConnected e) (h₂ : PairFamily e)
    (hc : Fintype.card I + 1 = Fintype.card V) :
    gDim e = Fintype.card V + 1 ∧ pDim e = Fintype.card V + 1 :=
  graph_tree_dimensions (h.tree h₂ hc) h₂.1

/-- Tree contribution to the component factorization. -/
theorem tree_formula (h : PairConnected e) (h₂ : PairFamily e)
    (hc : Fintype.card I + 1 = Fintype.card V) :
    formula e = (Fintype.card V : ℤ) + 1 := by
  obtain ⟨r⟩ := h.1
  obtain ⟨a, ha, _⟩ := incidenceGraph_rooted (h.tree h₂ hc) (fun i => (h₂.1 i).ge) r
  rw [ha.formula_eq, (ha.graph_tree (card_singleton _) (fun i _ => h₂.1 i)).1, card_univ]

end PairConnected
end Quantum3SAT
