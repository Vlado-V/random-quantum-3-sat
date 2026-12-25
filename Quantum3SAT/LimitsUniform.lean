/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.LimitsGaussian

/-! # Uniform convergence to a continuous distribution function

The finite subcover argument works for any sequence of nondecreasing functions taking
values in the unit interval, even when the approximating functions are step functions.
-/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped NNReal
namespace Quantum3SAT

private theorem small_oscillation {F : ℝ → ℝ} (hc : Continuous F)
    {ε : ℝ} (he : 0 < ε) (x : ℝ) :
    ∃ a b : ℝ, x ∈ Ioo a b ∧ F b - F a < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x))
    (ε/2) (by positivity)
  refine ⟨x-δ/2, x+δ/2, ⟨by linarith, by linarith⟩, ?_⟩
  simp only [Real.dist_eq, abs_lt] at h
  have ha := (h (x := x-δ/2) (by constructor <;> linarith)).1
  have hb := (h (x := x+δ/2) (by constructor <;> linarith)).2
  linarith

/-- Pólya's uniform convergence argument for a continuous limiting CDF. -/
theorem tendstoUniformly_of_cdf {G : ℕ → ℝ → ℝ} {F : ℝ → ℝ}
    (hc : Continuous F) (hm : Monotone F) (hb : ∀ x, F x ∈ Icc (0:ℝ) 1)
    (hL : Tendsto F atBot (𝓝 0)) (hR : Tendsto F atTop (𝓝 1))
    (hg : ∀ᶠ n in atTop, Monotone (G n) ∧ ∀ x, G n x ∈ Icc (0:ℝ) 1)
    (hp : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (F x))) :
    TendstoUniformly G F atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have he : 0 < ε/2 := by positivity
  obtain ⟨L, hL'⟩ := (hL.eventually (gt_mem_nhds he)).exists
  obtain ⟨R, hR'⟩ := (hR.eventually (lt_mem_nhds (show 1 - ε/2 < 1 by linarith))).exists
  have ht (x : ℝ) : ∀ᶠ n in atTop, -ε/2 < G n x - F x ∧ G n x - F x < ε/2 := by
    simpa only [Real.dist_eq, abs_lt, neg_div] using Metric.tendsto_nhds.mp (hp x) _ he
  choose a b hab using small_oscillation hc he
  obtain ⟨t, hcover⟩ := (isCompact_Icc (a := L) (b := R)).elim_finite_subcover
    (fun x => Ioo (a x) (b x)) (fun _ => isOpen_Ioo)
    (fun x _ => mem_iUnion.mpr ⟨x, (hab x).1⟩)
  have hept : ∀ᶠ n in atTop, ∀ x ∈ t,
      -ε/2 < G n (a x) - F (a x) ∧ G n (b x) - F (b x) < ε/2 := by
    rw [eventually_all_finset]
    intro x _
    exact ((ht (a x)).and (ht (b x))).mono fun _ h => ⟨h.1.1, h.2.2⟩
  filter_upwards [hg, ht L, ht R, hept] with n hn hl hr hn'
  intro y
  rw [Real.dist_eq, abs_lt]
  by_cases hy : y ≤ L
  · constructor <;> linarith only [he, hL', (hb y).1, (hn.2 y).1, hl.2, hm hy, hn.1 hy]
  by_cases hz : R ≤ y
  · constructor <;> linarith only [he, hR', (hb y).2, (hn.2 y).2, hr.1, hm hz, hn.1 hz]
  obtain ⟨x, hx, hay, hyb⟩ := mem_iUnion₂.mp (hcover ⟨le_of_not_ge hy, le_of_not_ge hz⟩)
  constructor
  · linarith only [(hab x).2, (hn' x hx).2, hm hay.le, hn.1 hyb.le]
  · linarith only [(hab x).2, (hn' x hx).1, hm hyb.le, hn.1 hay.le]

/-- Standardize the limit and apply the CDF argument. -/
theorem tendstoUniformly_normalCDF {G : ℕ → ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hg : ∀ᶠ n in atTop, Monotone (G n) ∧ ∀ x, G n x ∈ Icc (0:ℝ) 1)
    (hp : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (normalCDF (x/σ)))) :
    TendstoUniformly G (fun x => normalCDF (x/σ)) atTop := by
  exact tendstoUniformly_of_cdf (continuous_normalCDF.comp (continuous_id.div_const σ))
    (fun _ _ h => monotone_normalCDF (div_le_div_of_nonneg_right h hσ.le))
    (fun _ => ⟨normalCDF_nonneg _, normalCDF_le_one _⟩)
    (tendsto_normalCDF_bot.comp (tendsto_id.atBot_div_const hσ))
    (tendsto_normalCDF_top.comp (tendsto_id.atTop_div_const hσ)) hg hp

end Quantum3SAT
