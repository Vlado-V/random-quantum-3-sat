/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.StopDefs
public import Quantum3SAT.LimitsFloor
public import Quantum3SAT.Critical

/-! # Scales of the stopping window

The buffer shrinks more slowly than the density fluctuations. Its square
shrinks more rapidly. Both comparisons have a margin of a sixth power of n.
-/

@[expose] public section
open Filter Topology
namespace Quantum3SAT

theorem gap_pos {n : ℕ} (hn : 0 < n) : 0 < gap n :=
  Real.rpow_pos_of_pos (by positivity) _

theorem tendsto_gap : Tendsto gap atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

theorem tendsto_gap_mul_sqrt :
    Tendsto (fun n : ℕ => gap n * Real.sqrt n) atTop atTop := by
  refine ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/6)).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : 0 < (n : ℝ) := by positivity
  change (n : ℝ) ^ (1/6 : ℝ) = _
  rw [gap, Real.sqrt_eq_rpow, ← Real.rpow_add hpos]
  norm_num

theorem tendsto_sqrt_mul_gap_sq :
    Tendsto (fun n : ℕ => Real.sqrt n * gap n ^ 2) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/6)).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpos : 0 < (n : ℝ) := by positivity
  change (n : ℝ) ^ (-(1/6 : ℝ)) = _
  rw [gap, Real.sqrt_eq_rpow, sq, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
  norm_num

theorem density_gap_of_centeredCount {x a : ℝ} {m : ℕ → ℕ}
    (hx : Tendsto (fun n => centeredCount a n (m n)) atTop (𝓝 x)) :
    ∀ᶠ n : ℕ in atTop, |density n (m n) - a| ≤ gap n := by
  filter_upwards [eventually_gt_atTop 0,
    hx.abs.eventually (gt_mem_nhds (lt_add_one |x|)),
    tendsto_gap_mul_sqrt.eventually (eventually_ge_atTop (|x|+1))] with n hn h₁ h₂
  have hs : 0 < Real.sqrt n := by positivity
  have heq : density n (m n) - a = centeredCount a n (m n) / Real.sqrt n := by
    unfold density centeredCount
    rw [div_div, Real.mul_self_sqrt (Nat.cast_nonneg n)]
    field_simp
  rw [heq, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  exact h₁.le.trans h₂

theorem timeAt_stopH_ge (ξ : ℝ) {n : ℕ} (hn : 0 < n) :
    stopFrac ξ + 2000 * gap n ≤ timeAt n (stopH ξ n) := by
  have hn' : 0 < (n : ℝ) := by positivity
  unfold timeAt stopH
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), le_div_iff₀ hn', mul_comm]
  exact Nat.le_ceil _

variable {ξ : ℝ}
theorem Critical.timeAt_stopH_lt (hc : Critical ξ) {n : ℕ} (hn : 0 < n) :
    timeAt n (stopH ξ n) < stopFrac ξ + 2000 * gap n + 1 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hδ := gap_pos hn
  have ht := hc.stopFrac_pos
  unfold timeAt stopH
  push_cast
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_lt_iff₀ hn', add_mul,
    div_mul_cancel₀ _ hn'.ne', mul_comm (stopFrac ξ + 2000 * gap n)]
  exact Nat.ceil_lt_add_one (by positivity)

theorem Critical.tendsto_stopH (hc : Critical ξ) :
    Tendsto (fun n => timeAt n (stopH ξ n)) atTop (𝓝 (stopFrac ξ)) := by
  have hlo : Tendsto (fun n => stopFrac ξ + 2000 * gap n) atTop (𝓝 (stopFrac ξ)) := by
    simpa using (tendsto_gap.const_mul 2000).const_add (stopFrac ξ)
  have hhi : Tendsto (fun n => stopFrac ξ + 2000 * gap n + 1 / (n : ℝ))
      atTop (𝓝 (stopFrac ξ)) := by
    simpa using hlo.add tendsto_one_div_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    ((eventually_gt_atTop 0).mono fun _ hn => timeAt_stopH_ge ξ hn)
    ((eventually_gt_atTop 0).mono fun _ hn => (hc.timeAt_stopH_lt hn).le)

end Quantum3SAT
