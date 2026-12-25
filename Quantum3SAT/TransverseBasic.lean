/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.TransverseDefs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! # Contractions of product constraints with pure states

The lifted equation for a product state factors into local pairings on the support and
amplitudes on its complement. For a nonzero state the complement can always be evaluated
nontrivially, so the equation reduces to the vanishing of one of the local pairings.
-/
@[expose] public section
open Finset
namespace Quantum3SAT

variable {I V : Type} {e : I → Finset V} {f : I → V → LocalVec} {z : V → LocalVec}

theorem pureState_ne_zero_iff [Fintype V] : pureState z ≠ 0 ↔ ∀ v, z v ≠ 0 := by
  constructor
  · intro h v hv
    apply h
    funext x
    exact prod_eq_zero (mem_univ v) (by simp [hv])
  · intro hz
    choose x hx using fun v => Function.ne_iff.mp (hz v)
    exact Function.ne_iff.mpr ⟨x, prod_ne_zero_iff.mpr fun v _ => hx v⟩

section
variable [Fintype V] [DecidableEq V]

theorem sum_lifted_prodRow_pure (E : Finset V) (f z : V → LocalVec) (y : Word V) :
    ∑ x, lifted E (prodRow E f) y x * pureState z x =
    (∏ v ∈ E, pairing (f v) (z v)) * ∏ v ∈ Eᶜ, z v (y v) := by
  let g (v : V) (b : Bit) :=
    if v ∈ E then f v b * z v b else if b = y v then z v b else 0
  have h (x : Word V) :
      lifted E (prodRow E f) y x * pureState z x = ∏ v, g v (x v) := by
    by_cases hx : ∀ v ∉ E, x v = y v
    · rw [lifted, ite_eq_left hx, prodRow, pureState, ← prod_mul_prod_compl E (fun v => z v (x v)),
        ← prod_mul_prod_compl E (fun v => g v (x v)), ← mul_assoc, ← prod_mul_distrib]
      congr 1
      · exact prod_congr rfl fun v hv => by simp [g, hv]
      · refine prod_congr rfl fun v hv => ?_
        have hv' := mem_compl.mp hv
        simp [g, hv', hx v hv']
    · rw [lifted, ite_eq_right hx, zero_mul]
      push Not at hx
      obtain ⟨v, hv, hxy⟩ := hx
      exact (prod_eq_zero (mem_univ v) (by simp [g, hv, hxy])).symm
  simp_rw [h]
  rw [← Fintype.prod_sum g, ← prod_mul_prod_compl E]
  congr 1
  · exact prod_congr rfl fun v hv => by simp [g, hv, Fin.sum_univ_two, pairing]
  · exact prod_congr rfl fun v hv => by simp [g, mem_compl.mp hv]

theorem pure_mem_prod_iff (hz : ∀ v, z v ≠ 0) :
    pureState z ∈ solution e (prodRows e f) ↔ ∀ i, ∃ v ∈ e i, pairing (f i v) (z v) = 0 := by
  rw [mem_solution]
  simp only [prodRows, sum_lifted_prodRow_pure]
  constructor
  · intro h i
    choose y hy using fun v => Function.ne_iff.mp (hz v)
    exact prod_eq_zero_iff.mp <| (mul_eq_zero.mp (h i y)).resolve_right
      (prod_ne_zero_iff.mpr fun v _ => hy v)
  · intro h i y
    exact mul_eq_zero_of_left (prod_eq_zero_iff.mpr (h i)) _

theorem Clean.mem (hc : Clean e f z) : pureState z ∈ solution e (prodRows e f) := by
  obtain ⟨hz, a, _, ha, h⟩ := hc
  exact (pure_mem_prod_iff hz).mpr fun i => ⟨a i, ha i, (h i _ (ha i)).mpr rfl⟩

end

/-- An explicit transverse specialization. Distinct clauses receive distinct slopes. -/
theorem exists_transverse [Fintype I] [DecidableEq V] (e : I → Finset V) :
    ∃ f, Transverse e f := by
  let a := Fintype.equivFin I
  refine ⟨fun i _ b => if b = 0 then 1 else ((a i).val : ℂ), ?_, ?_⟩
  · intro i v _ h
    simpa using congrFun h 0
  · intro i j hij v _
    simp only [one_ne_zero, ↓reduceIte, one_mul, mul_one]
    exact sub_ne_zero.mpr fun h => hij (a.injective (Fin.ext (Nat.cast_injective (R := ℂ) h.symm)))

end Quantum3SAT
