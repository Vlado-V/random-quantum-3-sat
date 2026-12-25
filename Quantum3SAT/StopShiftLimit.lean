/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.StopShiftError
public import Quantum3SAT.StopScale
public import Quantum3SAT.LimitsShift
public import Quantum3SAT.TossSDRDefs

/-! # Transfer to the number of core rows and their surplus -/

@[expose] public section
open Filter Topology Finset ProbabilityTheory
open scoped BigOperators
namespace Quantum3SAT

variable {ξ x : ℝ} {m : ℕ → ℕ} (hc : Critical ξ)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x))
    (hstop : Tendsto (fun n => pr (fun w : Toss n (m n) => GoodStop ξ w)) atTop (𝓝 1))

include hc hx hstop

theorem Critical.pr_core_density (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => pr (fun w : Toss n (m n) =>
      |(coreM w:ℝ) / n - alpha ξ * rho ξ ^ 3| < ε)) atTop (𝓝 1) := by
  have ht := tendsto_gap.const_mul 2001
  rw [mul_zero] at ht
  refine pr_tendsto_mono ?_ hstop
  filter_upwards [ht.eventually (gt_mem_nhds hε), density_gap_of_centeredCount hx]
    with n hn ha w hw
  rw [core_time_identity, ← hc.alpha_sub_stopFrac, abs_lt]
  constructor <;> linarith only [abs_le.mp ha, abs_le.mp hw.1, hn]

theorem Critical.pr_surplus_shift (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => pr (fun w : Toss n (m n) =>
      |((coreM w:ℝ) - coreN w) / Real.sqrt n -
        ((postScore false ξ n (m n) (peel (stopH ξ n) w) - n * target false ξ) /
          Real.sqrt n + x * rho ξ ^ 3)| < ε)) atTop (𝓝 1) := by
  have ht := (tendsto_sqrt_mul_gap_sq.const_mul 500000000).add
    (((hx.mul_const (rho ξ ^ 3)).sub_const (x * rho ξ ^ 3)).abs)
  rw [mul_zero, sub_self, abs_zero, add_zero] at ht
  refine pr_tendsto_mono ?_ hstop
  filter_upwards [ht.eventually (gt_mem_nhds hε), density_gap_of_centeredCount hx,
    eventually_gt_atTop 0, tendsto_gap.eventually_le_const (by norm_num : (0:ℝ) < 0.00001)]
    with n hn ha hn' hd w hw
  have h := hc.stop_shift w hn' hd ha hw
  refine lt_of_le_of_lt ((abs_sub_le _ _ _).trans (add_le_add h ?_)) hn
  rw [add_sub_add_left_eq_sub]

theorem Critical.pr_core_surplus
    (hclt : ∀ y : ℝ, Tendsto (fun n => pr (fun w : Toss n (m n) =>
      (postScore false ξ n (m n) (peel (stopH ξ n) w) - n * target false ξ) /
        Real.sqrt n ≤ y)) atTop (𝓝 (cdf (gaussianReal 0 (variance ξ).toNNReal) y)))
    (y : ℝ) :
    Tendsto (fun n => pr (fun w : Toss n (m n) =>
        ((coreM w:ℝ) - coreN w) / Real.sqrt n ≤ y)) atTop
      (𝓝 (cdf (gaussianReal (x * rho ξ ^ 3) (variance ξ).toNNReal) y)) :=
  pr_gaussian_shift (Real.toNNReal_pos.mpr hc.variance_pos) hclt
    (hc.pr_surplus_shift hx hstop) y

end Quantum3SAT
