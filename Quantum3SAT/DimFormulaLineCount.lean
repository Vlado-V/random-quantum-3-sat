/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaLineBranches
public import Quantum3SAT.DimFormulaLineCompact
public import Quantum3SAT.DimFormulaLineSystem

/-!
# Exact count of product lines in square systems

For any square incidence system, the generic full model has one product
line per matching in cardinality. This count needs no sparsity hypothesis.
Under sparsity these lines form a basis, as in the transverse model.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators

namespace Quantum3SAT

variable {I V J : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V} {z : J → V → LocalVec}

open MvPolynomial

/-- The given factors represent all nonzero product solutions modulo scaling,
with no repetitions. -/
def AllProductLines (e : I → Finset V) (c : I → Vec V) (z : J → V → LocalVec) : Prop :=
  DistinctProducts e c z ∧
    ∀ w : V → LocalVec, pureState w ∈ solution e c → pureState w ≠ 0 →
      ∃! j, ∃ t : ℂ, pureState w = t • pureState (z j)

variable [Fintype I] [DecidableEq I]

/-- Upper bound transferred from local uniqueness at transverse coefficients. -/
theorem generic_square_upper (e : I → Finset V) (hc : Fintype.card I = Fintype.card V)
    (J : Type) [Fintype J] (hj : sdrCount e < Fintype.card J) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 →
        ¬ HasProductLines J e (rows e c) := by
  obtain ⟨f, ht⟩ := exists_transverse e
  have h := ht.nearby_product_upper hc hj
  simpa only [iff_false] using HasProductLines.polynomial_iff False
    (h.mono fun _ hv => iff_false_intro hv)

/-- The generic number of product solution lines in a square system equals
the number of distinct representative assignments, even without sparsity. -/
theorem generic_square_line_count (e : I → Finset V) (hc : Fintype.card I = Fintype.card V) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 →
        ∃ z : Representative e → V → LocalVec, AllProductLines e (rows e c) z := by
  obtain ⟨f, ht⟩ := exists_transverse e
  obtain ⟨P, hP, hl⟩ := HasProductLines.polynomial_iff True
    ((ht.nearby_product_lower hc).mono fun _ h => iff_true_intro h)
  obtain ⟨Q, hQ, hu⟩ := generic_square_upper e hc (Option (Representative e))
    (by simp [card_representative])
  refine ⟨P * Q, mul_ne_zero hP hQ, ?_⟩
  intro c hv
  rw [map_mul, mul_ne_zero_iff] at hv
  obtain ⟨z, hz⟩ := (hl c hv.1).mpr trivial
  exact ⟨z, hz, fun _ hw hn => hz.exhaustive (hu c hv.2) hw hn⟩

/-- For square sparse supports all the product solution lines form a basis
at generic full coefficients. -/
theorem Sparse.square_generic_line_basis (hs : Sparse e)
    (hc : Fintype.card I = Fintype.card V) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 →
        ∃ z : Fin (sdrCount e) → V → LocalVec,
          AllProductLines e (rows e c) z ∧
          LinearIndependent ℂ (fun j => pureState (z j)) ∧
          solution e (rows e c) = Submodule.span ℂ (Set.range fun j => pureState (z j)) := by
  obtain ⟨P, hP, h⟩ := hs.square_generic_basis hc
  obtain ⟨Q, hQ, hu⟩ := generic_square_upper e hc (Option (Fin (sdrCount e))) (by simp)
  refine ⟨P * Q, mul_ne_zero hP hQ, ?_⟩
  intro c hv
  rw [map_mul, mul_ne_zero_iff] at hv
  obtain ⟨z, hi, he⟩ := h c hv.1
  have hz : DistinctProducts e (rows e c) z := by
    refine .of_linearIndependent ?_ hi
    intro j
    rw [he]
    exact Submodule.subset_span ⟨j, rfl⟩
  exact ⟨z, ⟨hz, fun _ hw hn => hz.exhaustive (hu c hv.2) hw hn⟩, hi, he⟩

omit [DecidableEq I] in
/-- For transverse product clauses each matching supplies exactly one line. -/
theorem Transverse.square_lines {f : I → V → LocalVec} (ht : Transverse e f)
    (hc : Fintype.card I = Fintype.card V) :
    AllProductLines e (prodRows e f) (matchingState (e := e) f hc) := by
  have hd := ProductChart.matching_distinct ht hc
  refine ⟨hd, ?_⟩
  intro w hw hn
  obtain ⟨a, t, ht⟩ := ht.matchingState_cover hc hn hw
  refine ⟨a, ⟨t, ht⟩, ?_⟩
  rintro b ⟨s, hs⟩
  by_contra hne
  have hs₀ : s ≠ 0 := fun h₀ => hn (by simpa [h₀] using hs)
  apply hd.2.2 b a hne (s⁻¹ * t)
  rw [← smul_smul, ← ht, hs, inv_smul_smul₀ hs₀]

/-- The corresponding line basis at every transverse product instance. -/
theorem Sparse.square_transverse_line_basis {f : I → V → LocalVec}
    (hs : Sparse e) (ht : Transverse e f) (hc : Fintype.card I = Fintype.card V) :
    AllProductLines e (prodRows e f) (matchingState (e := e) f hc) ∧
    LinearIndependent ℂ (fun a : Representative e => pureState (matchingState f hc a)) ∧
    solution e (prodRows e f) = Submodule.span ℂ
      (Set.range fun a : Representative e => pureState (matchingState f hc a)) :=
  ⟨ht.square_lines hc, hs.square_matching_basis ht hc⟩

end Quantum3SAT
