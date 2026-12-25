/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TossSDRDefs
public import Quantum3SAT.Critical
public import Quantum3SAT.LimitsFloor
public import Quantum3SAT.LimitsUniform
public import Quantum3SAT.ProbTendsto

/-! # Joint convergence of core sizes and the surplus distribution -/

@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
namespace Quantum3SAT

private lemma cdf_along_sequence {G : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {a : ℕ → ℝ} {c : ℝ}
    (hg : TendstoUniformly G F atTop) (ha : Tendsto (fun n => F (a n)) atTop (𝓝 c)) :
    Tendsto (fun n => G n (a n)) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h : 0 < ε / 2 := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hg _ h,
    Metric.tendsto_nhds.mp ha _ h] with n hn hn'
  exact (dist_triangle _ (F (a n)) _).trans_lt
    ((add_lt_add (by rw [dist_comm]; exact hn (a n)) hn').trans_eq (add_halves ε))

private lemma densities_close {n : ℕ} {M N c ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hM : |M / n - c| < ε/2)
    (hl : ¬(M - N) / Real.sqrt n ≤ -(ε/2 * Real.sqrt n))
    (hu : (M - N) / Real.sqrt n ≤ ε/2 * Real.sqrt n) :
    |M / n - c| < ε ∧ |N / n - c| < ε := by
  have hs : 0 < Real.sqrt n := by positivity
  have hs' := (lt_div_iff₀ hs).mp (lt_of_not_ge hl)
  rw [neg_mul, mul_assoc, Real.mul_self_sqrt (by positivity)] at hs'
  rw [div_le_iff₀ hs, mul_assoc, Real.mul_self_sqrt (by positivity)] at hu
  have hΔ : |M / n - N / n| ≤ ε / 2 := by
    rw [← sub_div, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), neg_mul]
    exact ⟨hs'.le, hu⟩
  refine ⟨hM.trans (by linarith), ?_⟩
  rw [abs_le] at hΔ
  rw [abs_lt] at hM ⊢
  constructor <;> linarith

theorem CoreLimits.asymptotics {ξ x : ℝ} {m : ℕ → ℕ} (h : CoreLimits ξ) (hc : Critical ξ)
    (hx : Tendsto (fun n => centeredCount (alpha ξ) n (m n)) atTop (𝓝 x)) :
    (∀ ε > (0:ℝ), Tendsto (fun n => pr (fun w : Toss n (m n) =>
      |(coreM w:ℝ) / n - alpha ξ * rho ξ ^ 3| < ε ∧
      |(coreN w:ℝ) / n - alpha ξ * rho ξ ^ 3| < ε)) atTop (𝓝 1)) ∧
    TendstoUniformly (fun n y => pr (fun w : Toss n (m n) =>
      ((coreM w:ℝ) - coreN w) / Real.sqrt n ≤ y))
      (cdf (gaussianReal (x * rho ξ ^ 3) (variance ξ).toNNReal)) atTop := by
  obtain ⟨hM, hΔ⟩ := h m x hx
  let μ := gaussianReal (x * rho ξ ^ 3) (variance ξ).toNNReal
  let G : ℕ → ℝ → ℝ := fun n y => pr (fun w : Toss n (m n) =>
      ((coreM w : ℝ) - coreN w) / Real.sqrt n ≤ y)
  have hn : NullSingletonClass μ :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hc.variance_pos).ne'
  have hu : TendstoUniformly G (cdf μ) atTop := by
    refine tendstoUniformly_of_cdf (continuous_cdf_of_null μ) (monotone_cdf μ)
      (fun y => ⟨cdf_nonneg μ y, cdf_le_one μ y⟩) (tendsto_cdf_atBot μ)
      (tendsto_cdf_atTop μ) (.of_forall fun n => ?_) hΔ
    exact ⟨fun _ _ h => pr_mono fun _ hw => hw.trans h, fun _ => ⟨pr_nonneg _, pr_le_one _⟩⟩
  refine ⟨?_, hu⟩
  intro ε hε
  have hn' := hM (ε/2) (by positivity)
  have hs := sqrt_nat_atTop.const_mul_atTop (show 0 < ε/2 by positivity)
  have hl := cdf_along_sequence hu ((tendsto_cdf_atBot μ).comp (tendsto_neg_atTop_atBot.comp hs))
  have hr := cdf_along_sequence hu ((tendsto_cdf_atTop μ).comp hs)
  have hlo := pr_tendsto_not (pr_eventually_nonempty hn') hl
  refine pr_tendsto_mono ?_ (pr_tendsto_and hn' (pr_tendsto_and hlo hr))
  filter_upwards [eventually_gt_atTop 0] with n hn₀ w hw
  exact densities_close hn₀ hε hw.1 hw.2.1 hw.2.2

end Quantum3SAT
