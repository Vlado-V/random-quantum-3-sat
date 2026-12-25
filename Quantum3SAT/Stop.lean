/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.StopWindow
public import Quantum3SAT.ScoreConcentration
public import Quantum3SAT.ProbTendsto

/-! # Concentration of the peeling time

Uniformity of the backwards estimates permits a union bound over the
deterministic range of clock values, including trajectories already frozen.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

theorem pr_not_stopControl_le :
    ∀ᶠ n : ℕ in atTop, ∀ {m H : ℕ}, Safe n m H →
      pr (fun w : Toss n m => ¬ StopControl H w) ≤ 1 / (n : ℝ)^2 := by
  filter_upwards [postScore_concentration] with n h
  intro m H hs
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hs.n_pos
  have hsize : H + 1 ≤ n := by
    have := hs.integer_bounds.2.2
    have := hs.1
    omega
  let bad := fun (i : ℕ) (w : Toss n m) =>
    (n : ℝ) * gap n < |postScore true (stopParam n m i) n m (peel i w) -
      n * target true (stopParam n m i)|
  calc
    _ ≤ pr (fun w => ∃ i ∈ range (H+1), bad i w) := by
      refine pr_mono fun w hw => ?_
      unfold StopControl at hw
      push Not at hw
      obtain ⟨i, hi, hbad⟩ := hw
      exact ⟨i, mem_range.mpr (by omega), hbad⟩
    _ ≤ ∑ i ∈ range (H+1), pr (bad i) := pr_exists_mem_le _ _
    _ ≤ ∑ _i ∈ range (H+1), 1 / (n : ℝ)^3 := by
      refine sum_le_sum fun i hi => ?_
      have hi' := hs.mono (Nat.le_of_lt_succ (mem_range.mp hi))
      exact h hi' hi'.stopParam true
    _ = ((H+1 : ℕ) : ℝ) * (1 / (n : ℝ)^3) := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (1 / (n : ℝ)^3) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) (by positivity)
    _ = 1 / (n : ℝ)^2 := by field_simp

variable {ξ x : ℝ} {m : ℕ → ℕ}

/-- A uniform bound at all densities within the buffer of the critical load. -/
theorem Critical.pr_not_goodStop_le (hc : Critical ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ}, Safe n m (stopH ξ n) →
      |density n m - alpha ξ| ≤ gap n →
      pr (fun w : Toss n m => ¬ GoodStop ξ w) ≤ 1 / (n : ℝ)^2 := by
  filter_upwards [pr_not_stopControl_le] with n h
  intro m hs ha
  exact (pr_mono fun _ hw hw' => hw (hc.goodStop_of_control hs ha hw')).trans (h hs)

/-- The peeling process freezes in the buffered window with high probability. -/
theorem Critical.tendsto_goodStop (hc : Critical ξ)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x)) :
    Tendsto (fun n => pr (fun w : Toss n (m n) => GoodStop ξ w)) atTop (𝓝 1) := by
  have hΩ : ∀ᶠ n : ℕ in atTop, Nonempty (Toss n (m n)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨fun _ _ => ⟨0, hn⟩⟩
  have hf : Tendsto (fun n : ℕ => 1 / (n : ℝ)^2) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have hp : Tendsto (fun n => pr (fun w : Toss n (m n) => ¬ GoodStop ξ w)) atTop (𝓝 0) := by
    refine pr_tendsto_zero ?_ hf
    filter_upwards [hc.pr_not_goodStop_le, density_gap_of_centeredCount hx,
      hc.eventually_safe_stopH (tendsto_density_of_centeredCount hx)] with n h ha hs
    exact h hs ha
  simpa only [not_not] using pr_tendsto_not hΩ hp

/-- Convergence in probability of the rescaled clock of the last deletion. -/
theorem Critical.tendsto_stop (hc : Critical ξ)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => pr (fun w : Toss n (m n) =>
      |timeAt n (2 * (m n - coreM w)) - stopFrac ξ| < ε)) atTop (𝓝 1) := by
  refine pr_tendsto_mono ?_ (hc.tendsto_goodStop hx)
  have ht : Tendsto (fun n => 2000 * gap n) atTop (𝓝 0) := by
    simpa using tendsto_gap.const_mul 2000
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  exact fun _ hw => hw.1.trans_lt hn

end Quantum3SAT
