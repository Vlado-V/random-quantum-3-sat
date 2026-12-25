/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorDefs
public import Quantum3SAT.AllocTiltBounds

/-! # Alternating part of the even-load transform -/

@[expose] public section
open Finset
namespace Quantum3SAT

/-- For a negative argument of magnitude at most three, every tail starting at
degree two or later is its first term times a factor in the unit interval. -/
private theorem truncTwo_alternating {D j : ℕ} (hj : 2 ≤ j) (hjD : j ≤ D + 1)
    {t : ℝ} (ht : -3 ≤ t) (ht' : t ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧
      (∑ i ∈ Icc j D, t ^ i / i.factorial) = t ^ j / j.factorial * c := by
  refine Nat.decreasingInduction' (fun i hi hji ih ↦ ?_) hjD ?_
  · obtain ⟨c, hc, hc', heq⟩ := ih
    have hi' : 3 ≤ (i : ℝ) + 1 := by exact_mod_cast (show 3 ≤ i+1 by omega)
    have hp : 0 < (i : ℝ) + 1 := by positivity
    have hr : -1 ≤ t / ((i : ℝ) + 1) := (le_div_iff₀ hp).mpr (by linarith)
    have hr' := div_nonpos_of_nonpos_of_nonneg ht' hp.le
    refine ⟨1 + t / ((i : ℝ) + 1) * c, ?_, ?_, ?_⟩
    · linarith only [hc', mul_le_mul_of_nonneg_right hr hc]
    · exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hr' hc)
    · rw [← insert_Icc_add_one_left_eq_Icc (show i ≤ D by omega),
        sum_insert (by simp), heq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one, pow_succ]
      field_simp
  · exact ⟨0, le_rfl, zero_le_one, by simp⟩

/-- Control of the signed contribution to the even-load probability when
the splitting parameter is at least one half. -/
theorem truncTwo_negative {D : ℕ} {z u : ℝ} (hD : 10 ≤ D) (hz : 2.14 ≤ z)
    (hz' : z ≤ 2.16) (hu : -1 ≤ u) (hu' : u ≤ 0) :
    0 ≤ truncTwo D (z * u) / truncTwo D z ∧
    truncTwo D (z * u) / truncTwo D z ≤ 0.47 * u ^ 2 := by
  have hz₀ : 0 ≤ z := by linarith
  have hzu : -3 ≤ z * u := by linarith [mul_le_mul_of_nonneg_left hu hz₀]
  obtain ⟨c, hc, hc', heq⟩ := truncTwo_alternating le_rfl (by omega : 2 ≤ D + 1)
    hzu (mul_nonpos_of_nonneg_of_nonpos hz₀ hu')
  change truncTwo D (z * u) = _ at heq
  norm_num [Nat.factorial] at heq
  have hf := truncTwo_five_le hD hz
  have hf' : 0 < truncTwo D z := by linarith
  rw [heq]
  refine ⟨by positivity, (div_le_iff₀ hf').mpr ?_⟩
  have hs : z ^ 2 / 2 ≤ 0.47 * truncTwo D z := by
    linarith [pow_le_pow_left₀ hz₀ hz' 2]
  calc
    _ ≤ (z * u) ^ 2 / 2 := mul_le_of_le_one_right (by positivity) hc'
    _ = z ^ 2 / 2 * u ^ 2 := by ring
    _ ≤ 0.47 * truncTwo D z * u ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ = _ := by ring

end Quantum3SAT
