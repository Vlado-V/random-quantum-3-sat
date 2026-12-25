/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# A finite graph criterion for incidence pseudoforests

Cycles are identified by their edge sets, independently of the starting
vertex and the direction. A connected graph has at most one cycle if and
only if its number of edges is at most its number of vertices. Deleting
an edge of a cycle gives both implications.
-/

@[expose] public section

namespace Quantum3SAT
open SimpleGraph
variable {X Y : Type*} {G : SimpleGraph X} {H : SimpleGraph Y}

/-- Count an undirected cycle only once, regardless of its parametrization. -/
def AtMostOneCycle (G : SimpleGraph X) : Prop :=
  ∀ ⦃u v : X⦄ (p : G.Walk u u) (q : G.Walk v v),
    p.IsCycle → q.IsCycle → p.edgeSet = q.edgeSet

/-- The graph-theoretic pseudoforest condition. -/
def AtMostOneCyclePerComponent (G : SimpleGraph X) : Prop :=
  ∀ c : G.ConnectedComponent, AtMostOneCycle c.toSimpleGraph

namespace AtMostOneCycle

/-- Pull back cycle uniqueness along an injective homomorphism. -/
theorem comap (h : AtMostOneCycle G) (f : H →g G) (hf : Function.Injective f) :
    AtMostOneCycle H := by
  intro u v p q hp hq
  have he := h (p.map f) (q.map f) (hp.map hf) (hq.map hf)
  have mem (z : Y) (c : H.Walk z z) (e : Sym2 Y) :
      Sym2.map f e ∈ (c.map f).edgeSet ↔ e ∈ c.edgeSet := by
    simp only [Walk.mem_edgeSet, Walk.edges_map, List.mem_map]
    exact ⟨fun ⟨a, ha, he⟩ => Sym2.map.injective hf he ▸ ha, fun h => ⟨_, h, rfl⟩⟩
  ext e
  rw [← mem u p e, ← mem v q e, he]

/-- Any edge on a cycle meets every cycle, so deleting it leaves a forest. -/
theorem acyclic_delete (h : AtMostOneCycle G) {x : X} {p : G.Walk x x}
    (hp : p.IsCycle) {e : Sym2 X} (he : e ∈ p.edges) :
    (G.deleteEdges {e}).IsAcyclic := by
  intro y q hq
  have hle : G.deleteEdges {e} ≤ G := deleteEdges_le _
  have hmem : e ∈ (q.mapLe hle).edgeSet := (h p _ hp (hq.mapLe hle)) ▸
    (show e ∈ p.edgeSet from he)
  rw [Walk.mem_edgeSet, Walk.edges_mapLe_eq_edges] at hmem
  have hh := q.edges_subset_edgeSet hmem
  rw [edgeSet_deleteEdges] at hh
  exact hh.2 (Set.mem_singleton _)

variable [Finite X]

theorem edge_bound (h : AtMostOneCycle G) : G.edgeSet.ncard ≤ Nat.card X := by
  by_cases hacy : G.IsAcyclic
  · have := hacy.ncard_edgeSet_add_card_connectedComponent
    omega
  obtain ⟨x, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hacy
  let _ : Nonempty X := ⟨x⟩
  obtain ⟨e, he, _⟩ :=
    (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp p.start_mem_support
  have hcard := (h.acyclic_delete hp he).ncard_edgeSet_add_one_le_card
  rwa [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_add_one (p.edges_subset_edgeSet he)] at hcard

private theorem cycle_subset (hc : G.Connected) (hle : G.edgeSet.ncard ≤ Nat.card X)
    {u v : X} (p : G.Walk u u) (q : G.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle) :
    p.edgeSet ⊆ q.edgeSet := by
  intro e he
  have hnb : ¬G.IsBridge e := fun hb => hb.notMem_edges_of_isCycle hp he
  have hd := hc.preconnected.connected_deleteEdges_of_not_isBridge hnb
  have ht : (G.deleteEdges {e}).IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hd, le_antisymm ?_ hd.card_vert_le_card_edgeSet_add_one⟩
    rwa [Nat.card_coe_set_eq, edgeSet_deleteEdges,
      Set.ncard_sdiff_singleton_add_one (p.edges_subset_edgeSet he)]
  by_contra hn
  have hmem : ∀ a ∈ q.edges, a ∈ (G.deleteEdges {e}).edgeSet := by
    intro a ha
    rw [edgeSet_deleteEdges]
    exact ⟨q.edges_subset_edgeSet ha, fun heq => hn ((Set.mem_singleton_iff.mp heq) ▸ ha)⟩
  exact ht.isAcyclic _ (hq.transfer hmem)

theorem iff_connected (hc : G.Connected) :
    AtMostOneCycle G ↔ G.edgeSet.ncard ≤ Nat.card X := by
  refine ⟨edge_bound, ?_⟩
  intro h u v p q hp hq
  exact Set.Subset.antisymm (cycle_subset hc h p q hp hq) (cycle_subset hc h q p hq hp)

end AtMostOneCycle

namespace AtMostOneCyclePerComponent

/-- A connected graph maps into one component. -/
theorem connected_comap (h : AtMostOneCyclePerComponent G) (f : H →g G)
    (hf : Function.Injective f) (hc : H.Connected) : AtMostOneCycle H := by
  obtain ⟨y⟩ := hc.nonempty
  let c := G.connectedComponentMk (f y)
  have mem (v : Y) : f v ∈ c.supp := (c.mem_supp_iff _).mpr
    (ConnectedComponent.sound ((hc.preconnected v y).map f))
  let g : H →g c.toSimpleGraph := {
    toFun := fun v => ⟨f v, mem v⟩
    map_rel' := fun hadj => f.map_rel' hadj }
  exact (h c).comap g fun _ _ he => hf (congrArg Subtype.val he)

theorem comap (h : AtMostOneCyclePerComponent G) (f : H →g G) (hf : Function.Injective f) :
    AtMostOneCyclePerComponent H := by
  intro c
  exact h.connected_comap (f.comp c.toSimpleGraph_hom)
    (hf.comp (show Function.Injective c.toSimpleGraph_hom from Subtype.val_injective))
    c.connected_toSimpleGraph

/-- Sum the component inequalities over the graph. -/
theorem edge_bound [Finite X] (h : AtMostOneCyclePerComponent G) :
    G.edgeSet.ncard ≤ Nat.card X := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  rw [← G.sum_connectedComponent_ncard_edgeSet, ← G.sum_connectedComponent_ncard_supp]
  apply Finset.sum_le_sum
  intro c _
  exact (h c).edge_bound.trans_eq (Nat.card_coe_set_eq c.supp)

end AtMostOneCyclePerComponent
end Quantum3SAT
