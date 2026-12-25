/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairKernelBasic
public import Quantum3SAT.DimFormulaComponents

/-!
# Canonical connected components of an indexed pair family

The component of a vertex is the least set containing it with no edge
crossing its boundary. This definition includes isolated vertices. Each
edge belongs to exactly one component, even when an edge is repeated.
-/

@[expose] public section
open Finset
open scoped Classical
namespace Quantum3SAT
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
  {e : I → Finset V} {T U : Finset V}

/-- A closed vertex set contains every edge it meets. -/
def PairClosed (e : I → Finset V) (T : Finset V) : Prop :=
  ∀ i v, v ∈ T → v ∈ e i → e i ⊆ T

/-- The connected component of a site, expressed through cuts. -/
noncomputable def pairComponent (e : I → Finset V) (x : V) : Finset V :=
  univ.filter fun y => ∀ S : Finset V, PairClosed e S → x ∈ S → y ∈ S

/-- Each component occurs once, as a vertex set. -/
noncomputable def pairComponents (e : I → Finset V) : Finset (Finset V) :=
  univ.image (pairComponent e)

/-- All indexed edges lying in a set of sites. -/
def pairEdges (e : I → Finset V) (T : Finset V) : Finset I :=
  univ.filter fun i => e i ⊆ T

section
omit [Fintype I]

theorem PairClosed.compl (h : PairClosed e T) : PairClosed e Tᶜ := by
  intro i v hv hi w hw
  exact mem_compl.mpr fun h' => mem_compl.mp hv (h i w h' hw hi)

theorem pairComponent_self (e : I → Finset V) (x : V) : x ∈ pairComponent e x :=
  mem_filter.mpr ⟨mem_univ _, fun _ _ hx => hx⟩

theorem PairClosed.component_subset (h : PairClosed e T) {x : V} (hx : x ∈ T) :
    pairComponent e x ⊆ T :=
  fun _ hy => (mem_filter.mp hy).2 T h hx

theorem pairComponent_closed (e : I → Finset V) (x : V) : PairClosed e (pairComponent e x) := by
  intro i v hv hi w hw
  apply mem_filter.mpr
  exact ⟨mem_univ _, fun S hS hx => hS i v (hS.component_subset hx hv) hi hw⟩

theorem pairComponent_of_mem (hT : T ∈ pairComponents e) {x : V} (hx : x ∈ T) :
    pairComponent e x = T := by
  obtain ⟨y, _, rfl⟩ := mem_image.mp hT
  refine Subset.antisymm ((pairComponent_closed e y).component_subset hx)
    ((pairComponent_closed e x).component_subset ?_)
  by_contra hn
  have h := (pairComponent_closed e x).compl.component_subset (mem_compl.mpr hn) hx
  exact mem_compl.mp h (pairComponent_self e x)

theorem pairComponents_disjoint (T : Finset V) (hT : T ∈ pairComponents e)
    (U : Finset V) (hU : U ∈ pairComponents e) (hne : T ≠ U) : Disjoint T U :=
  disjoint_left.mpr fun _ hx hy =>
    hne ((pairComponent_of_mem hT hx).symm.trans (pairComponent_of_mem hU hy))

theorem pairComponents_cover (e : I → Finset V) :
    (pairComponents e).biUnion id = univ :=
  eq_univ_of_forall fun x => mem_biUnion.mpr ⟨pairComponent e x,
    mem_image_of_mem _ (mem_univ x), pairComponent_self e x⟩

end

theorem PairFamily.cover_edges [DecidableEq I] (hp : PairFamily e) :
    (pairComponents e).biUnion (pairEdges e) = univ := by
  apply eq_univ_of_forall
  intro i
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (e i).card by rw [hp.1]; decide)
  exact mem_biUnion.mpr ⟨pairComponent e v, mem_image_of_mem _ (mem_univ v),
    mem_filter.mpr ⟨mem_univ _, pairComponent_closed e v i v (pairComponent_self e v) hv⟩⟩

theorem PairFamily.disjoint_edges (hp : PairFamily e)
    (T : Finset V) (hT : T ∈ pairComponents e) (U : Finset V) (hU : U ∈ pairComponents e)
    (hne : T ≠ U) : Disjoint (pairEdges e T) (pairEdges e U) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (e i).card by rw [hp.1]; decide)
  exact disjoint_left.mp (pairComponents_disjoint T hT U hU hne)
    ((mem_filter.mp hi).2 hv) ((mem_filter.mp hj).2 hv)

omit [Fintype V] in
/-- Relabelling an induced subgraph by its own vertex set preserves multiplicities. -/
theorem PairFamily.block (hp : PairFamily e) (T : Finset V) :
    PairFamily (blockSupports e (pairEdges e T) T) := by
  let a := Function.Embedding.subtype (· ∈ pairEdges e T)
  let b := Function.Embedding.subtype (· ∈ T)
  let d := blockSupports e (pairEdges e T) T
  have hmap (i : pairEdges e T) : (d i).map b = e (a i) := by
    have hi : e i.val ⊆ T := (mem_filter.mp i.property).2
    simp only [d, a, b, blockSupports, subtype_map, filter_mem_eq_inter,
      inter_eq_left.mpr hi, Function.Embedding.subtype_apply]
  refine ⟨fun i => ?_, fun E => ?_⟩
  · exact ((card_map (s := d i) (f := b)).symm.trans (congrArg card (hmap i))).trans (hp.1 _)
  · refine (card_le_card ?_).trans ((hp.comp a).2 (E.map b))
    intro i hi
    have he : d i = E := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, (hmap i).symm.trans (congrArg (·.map b) he)⟩

/-- Every canonical component is connected in the nontrivial cut sense. -/
theorem pairConnected_block (hT : T ∈ pairComponents e) :
    PairConnected (blockSupports e (pairEdges e T) T) := by
  have hclosed : PairClosed e T := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hT
    exact pairComponent_closed e v
  constructor
  · obtain ⟨v, _, rfl⟩ := mem_image.mp hT
    exact ⟨⟨v, pairComponent_self e v⟩⟩
  intro S hS hne
  by_contra hn
  let b := Function.Embedding.subtype (· ∈ T)
  have hc : PairClosed e (S.map b) := by
    intro i v hv hi w hw
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
    have hsub := hclosed i x.val x.property hi
    let y : T := ⟨w, hsub hw⟩
    by_contra hnot
    have hy : y ∉ S := fun h => hnot (mem_map.mpr ⟨y, h, rfl⟩)
    let j : pairEdges e T := ⟨i, mem_filter.mpr ⟨mem_univ _, hsub⟩⟩
    exact hn ⟨j, x, y, hx, hy, mem_subtype.mpr hi, mem_subtype.mpr hw⟩
  obtain ⟨x, hx⟩ := hS
  have hsub := hc.component_subset (x := x.val) (mem_map.mpr ⟨x, hx, rfl⟩)
  rw [pairComponent_of_mem hT x.property] at hsub
  exact hne (eq_univ_of_forall fun y => (mem_map' b).mp (hsub y.property))

/-- Components multiply in the signed formula even before the component
dimensions have been evaluated. -/
theorem PairFamily.factor [DecidableEq I] (hp : PairFamily e) :
    formula e = ∏ T ∈ pairComponents e, formula (blockSupports e (pairEdges e T) T) :=
  formula_components (pairComponents e) e (pairEdges e) id
    (fun _ _ _ hi => (mem_filter.mp hi).2) hp.cover_edges (pairComponents_cover e)
    hp.disjoint_edges pairComponents_disjoint

end Quantum3SAT
