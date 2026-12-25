/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CriticalBrackets
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The critical Poisson parameter

For a positive parameter the defining equation reduces to
`(3 - ξ) * exp ξ = 3 + 2 * ξ`. Taking logarithms gives a function
whose derivative changes sign just once, at `3/2`. This excludes the
spurious root at zero and proves uniqueness of the positive root.
-/

@[expose] public section
open Set
namespace Quantum3SAT
namespace Critical

variable {ξ : ℝ}

theorem pos (h : Critical ξ) : 0 < ξ := h.1

theorem exp_mul_iff (hξ : 0 < ξ) :
    Critical ξ ↔ (3 - ξ) * Real.exp ξ = 3 + 2 * ξ := by
  have hden : 0 < Real.exp ξ - 1 - ξ := by linarith [Real.add_one_lt_exp hξ.ne']
  rw [Critical, and_iff_right hξ, div_eq_iff hden.ne']
  constructor <;> intro h <;> linarith

theorem exp_mul (h : Critical ξ) : (3 - ξ) * Real.exp ξ = 3 + 2 * ξ :=
  (exp_mul_iff h.pos).mp h

theorem lt_three (h : Critical ξ) : ξ < 3 := by
  by_contra! hξ
  have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hξ) (Real.exp_pos ξ).le
  linarith [h.exp_mul]

private noncomputable def test (x : ℝ) :=
  Real.log (3 + 2 * x) - Real.log (3 - x) - x

private theorem test_zero_iff (h : ξ ∈ Ioo (0:ℝ) 3) : test ξ = 0 ↔ Critical ξ := by
  have h₁ : 0 < 3 + 2 * ξ := by linarith [h.1]
  have h₂ : 0 < 3 - ξ := sub_pos.mpr h.2
  rw [test, sub_eq_zero, ← Real.log_div h₁.ne' h₂.ne', ← Real.exp_injective.eq_iff,
     Real.exp_log (div_pos h₁ h₂), div_eq_iff h₂.ne', exp_mul_iff h.1, mul_comm (Real.exp ξ)]
  exact eq_comm

private theorem test_hasDerivAt (h : ξ ∈ Ico (0:ℝ) 3) :
    HasDerivAt test (ξ * (2 * ξ - 3) / ((3 + 2 * ξ) * (3 - ξ))) ξ := by
  have h₁ : 0 < 3 + 2 * ξ := by linarith [h.1]
  have h₂ : 0 < 3 - ξ := sub_pos.mpr h.2
  have hx := hasDerivAt_id' ξ
  convert! (((((hx.const_mul 2).const_add 3).log h₁.ne').sub
    ((hx.const_sub 3).log h₂.ne')).sub hx) using 1
  have hξ : 0 ≤ ξ := h.1
  field_simp
  ring

private theorem test_cont : ContinuousOn test (Ico (0:ℝ) 3) :=
  fun _ h => (test_hasDerivAt h).continuousAt.continuousWithinAt

private theorem test_anti : StrictAntiOn test (Icc 0 1.5) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact test_cont.mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩)
  intro x hx
  rw [interior_Icc] at hx
  have h₁ := hx.1
  have h₂ : x < 3 := lt_trans hx.2 (by norm_num)
  rw [(test_hasDerivAt ⟨h₁.le, h₂⟩).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h₁ (by linarith [hx.2]))
    (mul_pos (by positivity) (sub_pos.mpr h₂))

private theorem test_mono : StrictMonoOn test (Ico 1.5 3) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · exact test_cont.mono (fun x hx => ⟨le_trans (by norm_num) hx.1, hx.2⟩)
  intro x hx
  rw [interior_Ico] at hx
  have h₁ : 0 < x := lt_trans (by norm_num) hx.1
  rw [(test_hasDerivAt ⟨h₁.le, hx.2⟩).deriv]
  exact div_pos (mul_pos h₁ (by linarith [hx.1]))
    (mul_pos (by positivity) (sub_pos.mpr hx.2))

private theorem test_lower : test 2.149125799907062 < 0 := by
  rw [test, sub_neg, ← Real.log_div (by norm_num) (by norm_num)]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr exp_bracket_lower

private theorem test_upper : 0 < test 2.149125799907063 := by
  rw [test, sub_pos, ← Real.log_div (by norm_num) (by norm_num)]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr exp_bracket_upper

private theorem test_zero (h : Critical ξ) : test ξ = 0 :=
  (test_zero_iff ⟨h.pos, h.lt_three⟩).mpr h

private theorem mem_mono (h : Critical ξ) : ξ ∈ Ico (1.5:ℝ) 3 := by
  refine ⟨?_, h.lt_three⟩
  by_contra! hξ
  have hlt := test_anti (show (0:ℝ) ∈ Icc 0 1.5 by norm_num) ⟨h.pos.le, hξ.le⟩ h.pos
  rw [h.test_zero] at hlt
  simp [test] at hlt

theorem xi_decimal (h : Critical ξ) : 2.149125799907062 < ξ ∧ ξ < 2.149125799907063 := by
  constructor
  · exact (test_mono.lt_iff_lt (by norm_num) h.mem_mono).mp (by rw [h.test_zero]; exact test_lower)
  · exact (test_mono.lt_iff_lt h.mem_mono (by norm_num)).mp (by rw [h.test_zero]; exact test_upper)

theorem xi_bounds (h : Critical ξ) : 2.14912579 < ξ ∧ ξ < 2.14912581 :=
  ⟨lt_trans (by norm_num) h.xi_decimal.1, lt_trans h.xi_decimal.2 (by norm_num)⟩

theorem two_lt (h : Critical ξ) : 2 < ξ := lt_trans (by norm_num) h.xi_bounds.1

end Critical

open Critical in
theorem existsUnique_critical : ∃! ξ : ℝ, Critical ξ := by
  have hsub : Icc (2.149125799907062:ℝ) 2.149125799907063 ⊆ Ioo 0 3 :=
    fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩
  obtain ⟨ξ, hξ, hzero⟩ := intermediate_value_Icc (by norm_num)
    (test_cont.mono (hsub.trans Ioo_subset_Ico_self)) ⟨test_lower.le, test_upper.le⟩
  have hc := (test_zero_iff (hsub hξ)).mp hzero
  exact ⟨ξ, hc, fun _ hy => test_mono.injOn hy.mem_mono hc.mem_mono
    (hy.test_zero.trans hc.test_zero.symm)⟩

end Quantum3SAT
