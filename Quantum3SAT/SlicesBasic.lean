/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProductProofDefs
public import Quantum3SAT.TransverseDefs

/-! # Product tests for a supported constraint -/
@[expose] public section
noncomputable section
open Finset Function Module
open scoped Classical BigOperators
namespace Quantum3SAT.Slices
variable {V I : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {f : I → V → LocalVec}
  {E : Finset V} {g : V → LocalVec} {v : V} {ψ : Vec V}


/-- Pairing against all pure rows that coincide with the prescribed one on the support.
The unconstrained factors can in particular be coordinate projections. -/
def Tests (E : Finset V) (g : V → LocalVec) (ψ : Vec V) : Prop :=
  ∀ h : V → LocalVec, (∀ v ∈ E, h v = g v) → ∑ x, pureState h x * ψ x = 0

/-- Use one representative per assignment off the support. -/
def weight (E : Finset V) (h : V → LocalVec) (y : Word V) : ℂ :=
  if ∀ v ∈ E, y v = 0 then ∏ v ∈ Eᶜ, h v (y v) else 0

theorem expand_row {h : V → LocalVec} (hh : ∀ v ∈ E, h v = g v) (x : Word V) :
    pureState h x = ∑ y, weight E h y * lifted E (prodRow E g) y x := by
  let y₀ : Word V := fun v => if v ∈ E then 0 else x v
  rw [sum_eq_single y₀]
  · have ha : ∀ v ∈ E, y₀ v = 0 := fun v hv => ite_eq_left hv
    have hb : ∀ v ∉ E, x v = y₀ v := fun v hv => (ite_eq_right hv).symm
    have hc : (∏ v ∈ Eᶜ, h v (y₀ v)) = ∏ v ∈ Eᶜ, h v (x v) := by
      apply prod_congr rfl
      intro v hv
      rw [hb v (mem_compl.mp hv)]
    have hd : prodRow E g x = ∏ v ∈ E, h v (x v) := by
      apply prod_congr rfl
      intro v hv
      rw [hh v hv]
    rw [weight, ite_eq_left ha, lifted, ite_eq_left hb, hc, hd, mul_comm,
      prod_mul_prod_compl]
    rfl
  · intro y _ hy
    by_cases ha : ∀ v ∈ E, y v = 0
    · by_cases hb : ∀ v ∉ E, x v = y v
      · exfalso
        apply hy
        funext v
        by_cases hv : v ∈ E
        · exact (ha v hv).trans (ite_eq_left hv).symm
        · exact (hb v hv).symm.trans (ite_eq_right hv).symm
      · rw [lifted, ite_eq_right hb, mul_zero]
    · rw [weight, ite_eq_right ha, zero_mul]
  · simp

theorem lifted_row (E : Finset V) (g : V → LocalVec) (y : Word V) :
    ∃ h : V → LocalVec, (∀ v ∈ E, h v = g v) ∧
      lifted E (prodRow E g) y = pureState h := by
  let h : V → LocalVec := fun v => if v ∈ E then g v else fun b => if b = y v then 1 else 0
  refine ⟨h, fun v hv => ite_eq_left hv, ?_⟩
  funext x
  by_cases hx : ∀ v ∉ E, x v = y v
  · rw [lifted, ite_eq_left hx, prodRow, pureState]
    calc
      _ = ∏ v ∈ E, h v (x v) := by
        apply prod_congr rfl
        intro v hv
        simp [h, hv]
      _ = _ := by
        apply prod_subset (subset_univ _)
        intro v _ hv
        simp [h, hv, hx v hv]
  · rw [lifted, ite_eq_right hx, pureState]
    simp only [not_forall, exists_prop] at hx
    obtain ⟨v, hv, hxy⟩ := hx
    exact (prod_eq_zero (mem_univ v) (by simp [h, hv, hxy])).symm

theorem mem_product :
    ψ ∈ solution e (prodRows e f) ↔ ∀ i, Tests (e i) (f i) ψ := by
  rw [mem_solution]
  constructor
  · intro hψ i h hh
    simp_rw [expand_row hh, sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro y _
    simp only [mul_assoc, ← mul_sum]
    rw [show ∑ x, lifted (e i) (prodRow (e i) (f i)) y x * ψ x = 0 from hψ i y,
      mul_zero]
  · intro hψ i y
    obtain ⟨h, hh, hy⟩ := lifted_row (e i) (f i) y
    change ∑ x, lifted (e i) (prodRow (e i) (f i)) y x * ψ x = 0
    rw [hy]
    exact hψ i h hh

end Quantum3SAT.Slices
end
