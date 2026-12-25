/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CriticalDefs
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Rational certificates for the transition point

Split each endpoint as `2 + t` so that only the first eleven terms of
the Taylor polynomial for `exp t` are needed.
-/

@[expose] public section
namespace Quantum3SAT.Critical

private theorem exp_one_bounds :
    2.7182818284590452353 < Real.exp 1 ∧ Real.exp 1 < 2.7182818284590452354 := by
  obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp Real.exp_one_near_20
  constructor <;> linarith

private theorem exp_lower : 1.1608190109478254 < Real.exp 0.149125799907062 := by
  have h := (abs_sub_le_iff.mp (Real.exp_bound (x := 0.149125799907062) (n := 11)
    (by norm_num) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem exp_upper : Real.exp 0.149125799907063 < 1.1608190109478267 := by
  apply lt_of_le_of_lt (Real.exp_bound' (x := 0.149125799907063) (n := 11)
    (by norm_num) (by norm_num) (by decide))
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem exp_bracket_lower :
    (3 + 2 * 2.149125799907062) / (3 - 2.149125799907062) < Real.exp 2.149125799907062 := by
  rw [show (2.149125799907062:ℝ) = (1 + 1) + 0.149125799907062 by norm_num,
    Real.exp_add, Real.exp_add]
  calc
    _ < (2.7182818284590452353 : ℝ) * 2.7182818284590452353 * 1.1608190109478254 := by norm_num
    _ ≤ _ := by gcongr <;> first | exact exp_one_bounds.1.le | exact exp_lower.le

theorem exp_bracket_upper :
    Real.exp 2.149125799907063 < (3 + 2 * 2.149125799907063) / (3 - 2.149125799907063) := by
  rw [show (2.149125799907063:ℝ) = (1 + 1) + 0.149125799907063 by norm_num,
    Real.exp_add, Real.exp_add]
  calc
    _ ≤ (2.7182818284590452354 : ℝ) * 2.7182818284590452354 * 1.1608190109478267 := by
      gcongr <;> first | exact exp_one_bounds.2.le | exact exp_upper.le
    _ < _ := by norm_num

end Quantum3SAT.Critical
