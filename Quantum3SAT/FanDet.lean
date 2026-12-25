/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanDetMap
public import Quantum3SAT.FanDetRows
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # The additional test annihilates every product solution -/

@[expose] public section
open Finset
namespace Quantum3SAT.Flower
open Contraction

/-- For a nonzero product solution the two shared factors give a nonzero
kernel vector of the contracted matrix. The determinant test therefore
vanishes on the entire product span. -/
theorem extra_vanish (c : Fin 3 → Vec Site) (z : Site → LocalVec)
    (h : pureState z ∈ solution edge c) (hc : rows edge c = c) :
    ∑ w, extra c w * pureState z w = 0 := by
  by_cases hz : pureState z = 0
  · simp [hz]
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hz
  change pureState z y ≠ 0 at hy
  rw [sum_extra]
  by_contra hdet
  apply root_ne_zero hy
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  funext i
  cases i using Fin.lastCases with
  | last => exact polarization c z
  | cast i =>
    rw [clause, Pi.zero_apply]
    rw [← hc] at h
    have hl := mem_solution.mp h i y
    rw [rows, sum_lifted_localize_pure] at hl
    exact (mul_eq_zero_iff_right
      (prod_ne_zero_iff.mpr fun v _ => prod_ne_zero_iff.mp hy v (mem_univ _))).mp hl

end Quantum3SAT.Flower
