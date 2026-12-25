/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairRatioLimit
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Comparing fixed components at complementary densities

For `c > 1/2` the normalized contribution of the tree components of each
fixed size gains a factor strictly larger than `(1-c)/c`. The same factor
works for all sizes, with the starting index allowed to depend on the size.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {c d : ℝ}

/-- The ratio for any two positive densities, at each fixed component size. -/
theorem partWeight_ratio_limit (hc : 0 < c) (hd : 0 < d) (t : ℕ) :
    Tendsto (fun n : ℕ => partWeight n ⌊c*n⌋₊ t / partWeight n ⌊d*n⌋₊ t) atTop
      (𝓝 ((c/d)^(t-1) * Real.exp (-2*(c-d)*t))) := by
  have h := (partWeight_scale_limit hc t).div (partWeight_scale_limit hd t) (by positivity)
  rw [mul_div_mul_comm, ← div_pow, ← Real.exp_sub,
    show -2*c*t - -2*d*t = -2*(c-d)*t by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Pi.div_apply, div_div_div_cancel_right₀ (by positivity), mul_div_mul_left _ _ (by positivity)]

private noncomputable def gapLog (x : ℝ) :=
  Real.log x - Real.log (1-x) - 4*x

private theorem gapLog_deriv {x : ℝ} (hx : x ∈ Set.Ico (1/2:ℝ) 1) :
    HasDerivAt gapLog ((2*x-1)^2 / (x*(1-x))) x := by
  have hx₀ : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hx₁ : 0 < 1-x := sub_pos.mpr hx.2
  have hi := hasDerivAt_id' x
  convert! (((hi.log hx₀.ne').sub ((hi.const_sub 1).log hx₁.ne')).sub
    (hi.const_mul 4)) using 1
  field_simp
  ring

/-- Strict gain follows from the positive derivative of the log odds minus
four times the density, to the right of one half. -/
theorem part_log_gain (hc : 1/2 < c) (hc1 : c < 1) :
    2*(c-(1-c)) < Real.log c - Real.log (1-c) := by
  have hm : StrictMonoOn gapLog (Set.Ico (1/2:ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    · exact fun x hx => (gapLog_deriv hx).continuousAt.continuousWithinAt
    intro x hx
    rw [interior_Ico] at hx
    rw [(gapLog_deriv ⟨hx.1.le, hx.2⟩).deriv]
    have hp : 0 < 2*x-1 := by linarith [hx.1]
    have h₀ : 0 < x := by linarith
    have h₁ : 0 < 1-x := sub_pos.mpr hx.2
    positivity
  have h := hm (show (1/2:ℝ) ∈ Set.Ico (1/2:ℝ) 1 from ⟨le_rfl, by norm_num⟩) ⟨hc.le, hc1⟩ hc
  unfold gapLog at h
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  linarith

private theorem part_limit_factor (x : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    x^(t-1) * Real.exp (-2*x*t) =
    (x * Real.exp (-2*x))^(t-1) * Real.exp (-2*x) := by
  rw [mul_pow, ← Real.exp_nat_mul, mul_assoc (x^(t-1)), ← Real.exp_add, Nat.cast_sub ht, Nat.cast_one]
  congr 2
  ring

/-- A single gain applies eventually for each fixed positive size. -/
theorem exists_part_gain (hc : 1/2 < c) (hc1 : c < 1) :
    ∃ r : ℝ, (1-c)/c < r ∧ 0 < r ∧ ∀ t : ℕ, 1 ≤ t →
      ∀ᶠ n : ℕ in atTop, r * partWeight n ⌊(1-c)*n⌋₊ t ≤ partWeight n ⌊c*n⌋₊ t := by
  have hp : 0 < c := by linarith
  have hd : 0 < 1-c := sub_pos.mpr hc1
  have hbase : (1-c) * Real.exp (-2*(1-c)) < c * Real.exp (-2*c) := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),
      Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_mul hp.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    linarith [part_log_gain hc hc1]
  have hgap : (1-c)/c < Real.exp (-2*c) / Real.exp (-2*(1-c)) :=
    (div_lt_div_iff₀ hp (Real.exp_pos _)).mpr (by simpa only [mul_comm c] using hbase)
  obtain ⟨r, hr, hr'⟩ := exists_between hgap
  have hr₀ := (div_pos hd hp).trans hr
  refine ⟨r, hr, hr₀, fun t ht => ?_⟩
  have hbound : r * ((1-c)^(t-1) * Real.exp (-2*(1-c)*t)) < c^(t-1) * Real.exp (-2*c*t) := by
    rw [part_limit_factor _ ht, part_limit_factor _ ht, mul_left_comm r]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
      (pow_le_pow_left₀ (by positivity) hbase.le _)
      ((lt_div_iff₀ (Real.exp_pos _)).mp hr') (by positivity) (by positivity)
  have h := ((partWeight_scale_limit hd t).const_mul r).eventually_lt
    (partWeight_scale_limit hp t) hbound
  filter_upwards [eventually_gt_atTop 0, h] with n hn hn'
  have hf : (0:ℝ) < (t-1).factorial := by positivity
  rw [← mul_div_assoc, mul_left_comm r] at hn'
  exact le_of_lt (lt_of_mul_lt_mul_left
    ((div_lt_div_iff_of_pos_right (by positivity)).mp hn') hf.le)

end Quantum3SAT
