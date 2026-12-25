/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDefs
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Interpolation and saturation at a site

A matrix with independent rows realizes all prescribed values of those
covectors. At a site carrying at least as many vanishing forms as the local
dimension, the square submatrix on any full set of rows forces the vector to
vanish. The pairing here is bilinear over the complex numbers.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

/-- Interpolate the coordinate functional at one row of an independent family. -/
theorem exists_dual_of_independent {d : ℕ} {J : Type} [DecidableEq J]
    {x : J → Fin d → ℂ} (h : LinearIndependent ℂ x) (i : J) :
    ∃ u : Fin d → ℂ, ∀ j, pair (x j) u = if j = i then 1 else 0 := by
  have hs := LinearIndependent.mulVec_surjective (M := Matrix.of x) h
  obtain ⟨u, hu⟩ := hs (fun j => if j = i then 1 else 0)
  exact ⟨u, fun j => congrFun hu j⟩

variable {V I : Type} {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

/-- A direction normalized for one incident clause and annihilating all the
others in a family no larger than the local dimension. -/
theorem GeneralPosition.exists_dual (hg : GeneralPosition e f) {v : V} {S : Finset I}
    (hS : ∀ i ∈ S, v ∈ e i) (hc : S.card ≤ q v) {i : I} (hi : i ∈ S) :
    ∃ z : Fin (q v) → ℂ, pair (f i v) z = 1 ∧ ∀ j ∈ S, j ≠ i → pair (f j v) z = 0 := by
  classical
  obtain ⟨z, hz⟩ := exists_dual_of_independent (hg v S hS hc) ⟨i, hi⟩
  refine ⟨z, by simpa using hz ⟨i, hi⟩, ?_⟩
  intro j hj hji
  have hne : (⟨j, hj⟩ : S) ≠ ⟨i, hi⟩ := fun h => hji (congrArg Subtype.val h)
  simpa [hne] using hz ⟨j, hj⟩

/-- No nonzero local vector is annihilated by a full set of incident forms. -/
theorem GeneralPosition.eq_zero (hg : GeneralPosition e f) {v : V} {S : Finset I}
    (hS : ∀ i ∈ S, v ∈ e i) (hc : q v ≤ S.card) {z : Fin (q v) → ℂ}
    (hz : ∀ i ∈ S, pair (f i v) z = 0) : z = 0 := by
  obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq hc
  let A : Matrix T (Fin (q v)) ℂ := Matrix.of fun i : T => f i.val v
  have hsur : Function.Surjective A.mulVecLin :=
    LinearIndependent.mulVec_surjective (M := A) (hg v T (fun i hi => hS i (hT hi)) hcard.le)
  have he : Module.finrank ℂ (Fin (q v) → ℂ) = Module.finrank ℂ (T → ℂ) := by
    simp [hcard]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hsur
  apply hinj
  rw [map_zero]
  exact funext fun i => hz i.val (hT i.property)

end Quantum3SAT.LocalDim
