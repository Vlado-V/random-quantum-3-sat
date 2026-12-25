/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.RatioDefs
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # A uniform geometric bound for consecutive slot counts

The cubic on the right of the symmetric estimate has its maximum at
one third of the available sum. Bounding the falling factorial explicitly
then gives ratio at most `24/25` for all sizes once `1000 ≤ n`.
-/

@[expose] public section
namespace Quantum3SAT
open Finset

variable {n M j : ℕ}

theorem slotBound_nonneg (n M j : ℕ) : 0 ≤ slotBound n M j := by
  unfold slotBound
  positivity

namespace SlotRatio

theorem falling_lower (hn : 1000 ≤ n) :
    997 / 1000 * (n : ℝ)^3 ≤ n.descFactorial 3 := by
  have h : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show n.descFactorial 3 = (n-2) * ((n-1) * n) from by
    simp [Nat.descFactorial]]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_ofNat]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (n : ℝ)), Nat.cast_nonneg (α := ℝ) n]

private theorem choose_step {a b : ℕ} (h : b ≤ a) :
    (a.choose (b + 1) : ℝ) = (a.choose b : ℝ) * (a - (b : ℝ)) / (b + 1) := by
  rw [eq_div_iff (by positivity)]
  rw [← Nat.cast_sub h]
  exact_mod_cast Nat.choose_succ_right_eq a b

private theorem step_factorial (j : ℕ) :
    ((3*(j+1)).factorial : ℝ) =
      (3*(j : ℝ) + 3) * (3*j + 2) * (3*j + 1) * (3*j).factorial := by
  rw [show 3 * (j+1) = 3*j+1+1+1 by omega,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring


theorem ratio_eq (hn : 1000 ≤ n) (hj : 1 ≤ j) (hm : j ≤ M) (hnj : j ≤ n+1) :
    slotBound n M (j+1) = slotBound n M j *
      (9/2 * (M - (j : ℝ)) * ((n : ℝ) - j + 1) *
        (j + 1 + 2 / (9 * (j : ℝ))) / n.descFactorial 3) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn0 : 0 < n := by omega
  have hd : 0 < (n.descFactorial 3 : ℝ) :=
    lt_of_lt_of_le (by positivity) (falling_lower hn)
  have h' := choose_step (a := n) (b := j-1) (by omega)
  rw [Nat.sub_add_cancel hj, Nat.cast_sub hj, Nat.cast_one, sub_add_cancel] at h'
  unfold slotBound
  rw [Nat.add_sub_cancel, choose_step hm, h', step_factorial, pow_succ, pow_succ]
  field_simp
  ring

/-- Cubic envelope of the unrounded ratio. -/
private theorem cubic {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    9/2 * y * z * x ≤ 2/3 * (x + (y+z)/2)^3 := by
  have h : 9/2 * y * z * x ≤ 9/2 * ((y+z)/2)^2 * x := by
    nlinarith only [mul_nonneg (sq_nonneg (y-z)) hx]
  apply h.trans
  have h' := mul_nonneg (sq_nonneg (x-(y+z)/4)) (show 0 ≤ x + 2*(y+z) by positivity)
  nlinarith only [h']


theorem ratio_le (hn : 1000 ≤ n) (hM : M ≤ 5*n/4) (hj : 1 ≤ j) (hm : j ≤ M)
    (hnj : j ≤ n+1) :
    9/2 * (M - (j : ℝ)) * ((n : ℝ) - j + 1) *
        (j + 1 + 2 / (9 * (j : ℝ))) / n.descFactorial 3 ≤ 24/25 := by
  have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hd : 0 < (n.descFactorial 3 : ℝ) :=
    lt_of_lt_of_le (by positivity) (falling_lower hn)
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hy : 0 ≤ M - (j : ℝ) := sub_nonneg.mpr (by exact_mod_cast hm)
  have hz : 0 ≤ (n : ℝ) - j + 1 := by
    linarith only [show (j:ℝ) ≤ n + 1 by exact_mod_cast hnj]
  have hM' : 4 * (M : ℝ) ≤ 5 * n := by
    exact_mod_cast (show 4*M ≤ 5*n by omega)
  have hq : 2 / (9 * (j:ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [div_le_iff₀ hd]
  calc
    _ ≤ 9/2 * (M - (j : ℝ)) * ((n : ℝ) - j + 1) * (j + 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hq]
    _ ≤ _ := (cubic (by positivity : 0 ≤ (j:ℝ) + 2) hy hz)
    _ ≤ 2/3 * ((1128/1000)*(n:ℝ))^3 := by
      gcongr
      linarith only [hM', hn']
    _ ≤ _ := by nlinarith only [falling_lower hn, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3]

end SlotRatio


theorem slotBound_step (hn : 1000 ≤ n) (hM : M ≤ 5*n/4) (hj : 1 ≤ j) :
    slotBound n M (j+1) ≤ slotBound n M j * (24/25) := by
  by_cases hm : j ≤ M
  · by_cases hnj : j ≤ n+1
    · rw [SlotRatio.ratio_eq hn hj hm hnj]
      exact mul_le_mul_of_nonneg_left (SlotRatio.ratio_le hn hM hj hm hnj)
        (slotBound_nonneg ..)
    · have he : slotBound n M (j+1) = 0 := by
        simp [slotBound, Nat.choose_eq_zero_of_lt (show n < j by omega)]
      rw [he]
      exact mul_nonneg (slotBound_nonneg ..) (by norm_num)
  · have he : slotBound n M (j+1) = 0 := by
      simp [slotBound, Nat.choose_eq_zero_of_lt (show M < j+1 by omega)]
    rw [he]
    exact mul_nonneg (slotBound_nonneg ..) (by norm_num)

end Quantum3SAT
