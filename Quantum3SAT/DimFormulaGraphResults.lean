/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaIncidenceGraph
public import Quantum3SAT.DimFormulaCycles

/-!
# Product spanning on incidence pseudoforests

In an incidence graph the induced subgraph on a vertex set is the incidence
graph on the selected clauses after intersecting their supports with the
selected sites. This gives the equivalence between the graph-theoretic
statement and the edge count used for the dimension theorem.
-/

@[expose] public section

namespace Quantum3SAT
open Finset
variable {I V : Type} [DecidableEq I] [DecidableEq V]
  {e : I → Finset V}

/-- Identify a vertex-induced subgraph with the incidence graph of a block. -/
def IncidenceGraph.blockIso (e : I → Finset V) (A : Finset I) (T : Finset V) (U : Set (I ⊕ V))
    (hA : ∀ i, i ∈ A ↔ Sum.inl i ∈ U) (hT : ∀ v, v ∈ T ↔ Sum.inr v ∈ U) :
    incidenceGraph (blockSupports e A T) ≃g (incidenceGraph e).induce U where
  toEquiv := {
    toFun := fun
      | .inl i => ⟨.inl i.val, (hA _).mp i.property⟩
      | .inr v => ⟨.inr v.val, (hT _).mp v.property⟩
    invFun := fun
      | ⟨.inl i, hi⟩ => .inl ⟨i, (hA _).mpr hi⟩
      | ⟨.inr v, hv⟩ => .inr ⟨v, (hT _).mpr hv⟩
    left_inv := by rintro (_ | _) <;> rfl
    right_inv := by rintro ⟨_ | _, _⟩ <;> rfl }
  map_rel_iff' := by
    rintro (_ | _) (_ | _)
    · rfl
    · exact mem_subtype.symm
    · exact mem_subtype.symm
    · rfl

omit [DecidableEq I] in
theorem IncidencePseudoforest.induced [Fintype I] [Fintype V]
    (h : IncidencePseudoforest e) (U : Set (I ⊕ V)) :
    ((incidenceGraph e).induce U).edgeSet.ncard ≤ Nat.card U := by
  classical
  let A := univ.filter fun i => Sum.inl i ∈ U
  let T := univ.filter fun v => Sum.inr v ∈ U
  let iso := IncidenceGraph.blockIso e A T U (by simp [A]) (by simp [T])
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr iso.mapEdgeSet, Nat.card_coe_set_eq,
    IncidenceGraph.block_edge_count, ← Nat.card_congr iso.toEquiv, Nat.card_sum]
  simpa using h A T

omit [DecidableEq I] in
theorem incidenceGraph_pseudoforest_iff [Fintype I] [Fintype V] :
    IncidencePseudoforest e ↔ AtMostOneCyclePerComponent (incidenceGraph e) := by
  constructor
  · intro h c
    exact (AtMostOneCycle.iff_connected c.connected_toSimpleGraph).mpr (h.induced c.supp)
  · intro h A T
    let f := IncidenceGraph.block e A T
    have hc := (h.comap f.toHom f.injective).edge_bound
    rw [IncidenceGraph.block_edge_count, Nat.card_sum] at hc
    simpa using hc

/-- Every subfamily enjoys the alternating dimension formula and product
spanning in both models, simultaneously on two principal opens. -/
theorem pseudoforest_generic_subfamilies [Fintype I] [Fintype V]
    (h : AtMostOneCyclePerComponent (incidenceGraph e)) :
    ∃ (P : MvPolynomial (I × Word V) ℂ) (Q : MvPolynomial (I × V × Bit) ℂ),
      P ≠ 0 ∧ Q ≠ 0 ∧
      (∀ c : I → Vec V, MvPolynomial.eval (Function.uncurry c) P ≠ 0 →
        ∀ S : Finset I,
          let d := fun i : S => e i.1
          let b := rows d (fun i => c i.1)
          Spanned d b ∧ (dim d b : ℤ) = formula d) ∧
      (∀ f : I → V → LocalVec, MvPolynomial.eval (factorVars f) Q ≠ 0 →
        ∀ S : Finset I,
          let d := fun i : S => e i.1
          let b := prodRows d (fun i => f i.1)
          Spanned d b ∧ (dim d b : ℤ) = formula d) :=
  (incidenceGraph_pseudoforest_iff.mpr h).generic_subfamilies

end Quantum3SAT
