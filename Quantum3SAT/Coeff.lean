/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CoeffSplit
public import Mathlib.Algebra.BigOperators.Field

/-!
# Exponential generating functions for constrained allocations

Weight an allocation of `t` slots by `z ^ t / t!`. Removing a constrained bin
then gives ordinary convolution by `coeffWeight D z` for every `t ≤ D`. When
every bin is constrained this computes the exact coefficient of the tilted
power. With unrestricted bins we bound the residual coefficient by the
exponential series, retaining the dependence on the number of such bins.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

namespace AllocEnum

/-- With exponential weights the choice of a designated fiber cancels the
binomial factor and separates the two sets of slots. -/
theorem choose_weight {j t : ℕ} (hj : j ≤ t) (c : ℕ) (z : ℝ) :
    ((t.choose j * c : ℕ) : ℝ) * z ^ t / t.factorial =
      z ^ j / j.factorial * ((c : ℝ) * z ^ (t-j) / (t-j).factorial) := by
  have hfact : (t.choose j : ℝ) * j.factorial * (t-j).factorial = t.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hpow : z ^ t = z ^ j * z ^ (t-j) := by rw [← pow_add, Nat.add_sub_of_le hj]
  rw [Nat.cast_mul, hpow]
  field_simp
  rw [← hfact]
  ring

private theorem weight_succ (r n : ℕ) {t D : ℕ} (hD : t ≤ D) (z : ℝ) :
    (allocEnum r (n+1) t : ℝ) * z ^ t / t.factorial =
      ∑ j ∈ range (t+1), coeffWeight D z j *
        ((allocEnum r n (t-j) : ℝ) * z ^ (t-j) / (t-j).factorial) := by
  rw [allocEnum, Nat.cast_sum, sum_mul, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have hjt := Nat.le_of_lt_succ (mem_range.mp hj)
  by_cases h : 2 ≤ j
  · rw [ite_eq_left h, coeffWeight, ite_eq_left (mem_Icc.mpr ⟨h, hjt.trans hD⟩)]
    exact choose_weight hjt _ _
  · simp [coeffWeight, h]

/-- No unrestricted bins gives exactly a power of the one-bin series. -/
theorem weight_eq (n : ℕ) {t D : ℕ} (hD : t ≤ D) (z : ℝ) :
    (allocEnum 0 n t : ℝ) * z ^ t / t.factorial = coeffPower (coeffWeight D z) n t := by
  induction n generalizing t with
  | zero =>
    rw [allocEnum, coeffPower]
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht]
  | succ n ih =>
    rw [weight_succ 0 n hD, coeffPower]
    exact sum_congr rfl fun j _ => congrArg (coeffWeight D z j * ·)
      (ih ((Nat.sub_le t j).trans hD))

/-- Each constrained bin contributes a factor of `truncTwo D z` to the
upper bound. The unrestricted assignments contribute at most `exp (r*z)`. -/
theorem weight_le (r n : ℕ) {t D : ℕ} (hD : t ≤ D) {z : ℝ} (hz : 0 ≤ z) :
    (allocEnum r n t : ℝ) * z ^ t / t.factorial ≤
      truncTwo D z ^ n * Real.exp ((r : ℝ) * z) := by
  induction n generalizing t with
  | zero =>
    rw [allocEnum, Nat.cast_pow, ← mul_pow, pow_zero, one_mul]
    exact Real.pow_div_factorial_le_exp _ (by positivity) _
  | succ n ih =>
    have hsum : ∑ j ∈ range (t+1), coeffWeight D z j ≤ truncTwo D z := by
      rw [← coeffWeight_sum]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hD))
        fun _ _ _ => coeffWeight_nonneg hz
    have ht : 0 ≤ truncTwo D z := by
      rw [← coeffWeight_sum]
      exact sum_nonneg fun _ _ => coeffWeight_nonneg hz
    rw [weight_succ r n hD]
    calc
      _ ≤ ∑ j ∈ range (t+1), coeffWeight D z j *
            (truncTwo D z ^ n * Real.exp ((r : ℝ) * z)) := by
        exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (ih ((Nat.sub_le t j).trans hD)) (coeffWeight_nonneg hz)
      _ ≤ _ := by
        rw [← sum_mul, pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_right hsum (by positivity)

end AllocEnum

variable (A : Type) [Fintype A] [DecidableEq A] (B : Type) [Fintype B] [DecidableEq B]

private theorem alloc_card_all_eq :
    Fintype.card {w : A → B // ∀ b, 2 ≤ allocLoad w b} =
      allocEnum 0 (Fintype.card B) (Fintype.card A) := by
  simpa using AllocEnum.card_eq A (univ : Finset B)

/-- Exact weighted count in the uniform allocation space of a core. -/
theorem alloc_card_eq_coeffPower {D : ℕ} (hD : Fintype.card A ≤ D) (z : ℝ) :
    (Fintype.card {w : A → B // ∀ b, 2 ≤ allocLoad w b} : ℝ) *
      z ^ Fintype.card A / (Fintype.card A).factorial =
    coeffPower (coeffWeight D z) (Fintype.card B) (Fintype.card A) := by
  rw [alloc_card_all_eq]
  exact AllocEnum.weight_eq _ hD z

/-- Upper bound when only the bins in `U` have a prescribed minimum load. -/
theorem alloc_card_le_truncTwo (U : Finset B) {D : ℕ} (hD : Fintype.card A ≤ D)
    {z : ℝ} (hz : 0 ≤ z) :
    (Fintype.card {w : A → B // ∀ b ∈ U, 2 ≤ allocLoad w b} : ℝ) *
      z ^ Fintype.card A / (Fintype.card A).factorial ≤
    truncTwo D z ^ U.card * Real.exp (((Fintype.card B - U.card : ℕ) : ℝ) * z) := by
  rw [AllocEnum.card_eq]
  exact AllocEnum.weight_le _ _ hD hz

/-- Upper bound on the number of assignments inside a candidate Hall obstruction. -/
theorem alloc_card_all_le_truncTwo {D : ℕ} (hD : Fintype.card A ≤ D)
    {z : ℝ} (hz : 0 ≤ z) :
    (Fintype.card {w : A → B // ∀ b, 2 ≤ allocLoad w b} : ℝ) *
      z ^ Fintype.card A / (Fintype.card A).factorial ≤
    truncTwo D z ^ Fintype.card B := by
  rw [alloc_card_all_eq]
  simpa using AllocEnum.weight_le 0 (Fintype.card B) hD hz

end Quantum3SAT
