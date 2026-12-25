/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Controlling large Hall obstructions by exponential tilting

Here `u` is the fraction of rows outside a putative minimal obstruction.
For `0 < u ≤ 3/4` we use `u` as the second tilt. The factorial series with
its constant and linear terms removed satisfies a uniform bound after
division by its quadratic term. This reduces the estimate to one logarithm.
-/

@[expose] public section
open Finset Real
namespace Quantum3SAT.HallLarge

variable {D : ℕ} {u z : ℝ}

lemma trunc_pos (hd : 2 ≤ D) (hu : 0 < u) : 0 < truncTwo D u := by
  exact sum_pos (fun i _ => div_pos (pow_pos hu _) (by exact_mod_cast Nat.factorial_pos i))
    ⟨2, mem_Icc.mpr ⟨le_rfl, hd⟩⟩

/-- Beyond order five the ratio of consecutive terms is at most one eighth. -/
private lemma trunc_tail (hd : 5 ≤ D) (hu : 0 < u) (hu' : u ≤ 0.75) :
    truncTwo D u + u^D / D.factorial / 7 ≤ u^2/2 + u^3/6 + u^4/24 + u^5/105 := by
  induction D, hd using Nat.le_induction with
  | base =>
    unfold truncTwo
    rw [sum_Icc_succ_top (b := 4) (by decide), sum_Icc_succ_top (b := 3) (by decide),
      sum_Icc_succ_top (b := 2) (by decide), Icc_self, sum_singleton]
    norm_num [Nat.factorial]
    exact le_of_eq (by ring)
  | succ n hn ih =>
    have hpos : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hstep : 8 * (u^(n+1) / ((n+1).factorial : ℝ)) ≤ u^n / n.factorial := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
      field_simp
      linarith only [hn', hu']
    rw [show truncTwo (n+1) u = truncTwo n u + u^(n+1) / (n+1).factorial from
      sum_Icc_succ_top (by omega) _]
    linarith only [hstep, ih]

/-- A uniform exponential envelope for the truncated series. -/
lemma trunc_exp (hd : 5 ≤ D) (hu : 0 < u) (hu' : u ≤ 0.75) :
    truncTwo D u ≤ u^2/2 * exp (0.36*u) := by
  have hpos : 0 < (D.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos D
  calc
    truncTwo D u ≤ u^2/2 + u^3/6 + u^4/24 + u^5/105 :=
      le_trans (le_add_of_nonneg_right (by positivity)) (trunc_tail hd hu hu')
    _ ≤ u^2/2 * (∑ i ∈ range 4, (0.36*u)^i / (i.factorial : ℝ)) := by
      norm_num [sum_range_succ, Nat.factorial]
      linarith only [pow_nonneg hu.le 3, mul_le_mul_of_nonneg_left hu' (pow_nonneg hu.le 3),
        mul_le_mul_of_nonneg_left hu' (pow_nonneg hu.le 4)]
    _ ≤ u^2/2 * exp (0.36*u) :=
      mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg (by positivity) _) (by positivity)

lemma trunc_half (hd : 5 ≤ D) (hu : 0 < u) (hu' : u ≤ 0.75)
    (hf : 5 ≤ truncTwo D z) : u⁻¹ * (truncTwo D u / truncTwo D z) ≤ 1/2 := by
  have he : exp (0.36*u) ≤ 2 := by
    refine (exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - 0.36 * u)]
    linarith
  have hb : truncTwo D u ≤ u := by
    calc
      _ ≤ u^2/2 * exp (0.36*u) := trunc_exp hd hu hu'
      _ ≤ u^2/2 * 2 := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ u := by nlinarith
  have hp : 0 < truncTwo D z := by linarith
  field_simp
  nlinarith

/-- The first six logarithm coefficients suffice on the whole interval.
After cancellation, the terms of degree at least three have the same sign. -/
lemma log_balance (hu : 0 < u) (hu' : u ≤ 0.75) :
    (1-u) * log (1-u) + u * (1-u) + u * (-0.08 + 0.36 * u) ≤ 0 := by
  have hsum := hasSum_pow_div_log_of_abs_lt_one
    (show |u| < 1 by rw [abs_of_pos hu]; linarith)
  have hlog := sum_le_hasSum (range 6) (fun i _ => by positivity) hsum
  norm_num [sum_range_succ] at hlog
  have hc (j : ℕ) := mul_le_mul_of_nonneg_left hu' (pow_nonneg hu.le j)
  linarith only [hu, hc 1, hc 2, hc 3, hc 4, hc 5, hc 6,
    mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1-u by linarith)]

/-- Entropy cost after tilting, normalized by the number of rows. -/
lemma exponent_le_zero (hd : 5 ≤ D) (hu : 0 < u) (hu' : u ≤ 0.75) (hz : 0 < z)
    (hr : z^3 / (2 * truncTwo D z) ≤ 0.92) :
    (1-u) * log (1-u) + u * log u + 3*u * log (z/u) +
      u * log (truncTwo D u / truncTwo D z) + (1-u)*u ≤ 0 := by
  have hp := trunc_pos (D := D) (by omega) hu
  have hq := trunc_pos (D := D) (by omega) hz
  have ha : log (z^3 / (2 * truncTwo D z)) ≤ -0.08 := by
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    linarith only [hr]
  have hb : log (truncTwo D u) ≤ log (u^2/2 * exp (0.36*u)) :=
    log_le_log hp (trunc_exp hd hu hu')
  rw [log_div (by positivity) (by positivity), log_pow,
    log_mul (by norm_num) hq.ne'] at ha
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by norm_num),
    log_pow, log_exp] at hb
  rw [log_div hz.ne' hu.ne', log_div hp.ne' hq.ne']
  norm_num only [Nat.cast_ofNat] at ha hb
  linarith only [log_balance hu hu', mul_le_mul_of_nonneg_left ha hu.le,
    mul_le_mul_of_nonneg_left hb hu.le]

end Quantum3SAT.HallLarge
