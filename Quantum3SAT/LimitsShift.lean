/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.LimitsUniform
public import Quantum3SAT.ProbTendsto

/-! # Moving cutoffs and shifts of a continuous limiting law -/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped NNReal
namespace Quantum3SAT

theorem cdf_shift (μ : ℝ) (v : ℝ≥0) (y : ℝ) :
    cdf (gaussianReal μ v) y = cdf (gaussianReal 0 v) (y - μ) := by
  have hm : (gaussianReal 0 v).map (fun z => z + μ) = gaussianReal μ v := by
    rw [gaussianReal_map_add_const, zero_add]
  have he : (fun z : ℝ => z + μ) ⁻¹' Iic y = Iic (y - μ) := by
    ext
    simp only [mem_preimage, mem_Iic, le_sub_iff_add_le]
  have ha : Measurable (fun z : ℝ => z + μ) := measurable_id.add_const μ
  rw [← hm, cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply ha measurableSet_Iic, he]

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    {X Y : (n : ℕ) → Ω n → ℝ}

/-- The CLT can be evaluated along any convergent sequence of cutoffs. -/
theorem pr_cdf_moving {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hp : ∀ y : ℝ, Tendsto (fun n => pr (fun w => X n w ≤ y)) atTop (𝓝 (cdf μ y)))
    {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => pr (fun w => X n w ≤ a n)) atTop (𝓝 (cdf μ b)) := by
  have hu : TendstoUniformly (fun n y => pr (fun w => X n w ≤ y))
      (cdf μ : ℝ → ℝ) atTop := by
    refine tendstoUniformly_of_cdf (continuous_cdf_of_null μ) (monotone_cdf μ)
      (fun y => ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)
      (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ) ?_ hp
    exact Eventually.of_forall fun _ => ⟨fun _ _ h => pr_mono fun _ hw => hw.trans h,
      fun _ => ⟨pr_nonneg _, pr_le_one _⟩⟩
  exact hu.tendsto_comp (continuous_cdf_of_null μ).continuousAt ha

/-- Stability under an additive perturbation converging in probability to a constant. -/
theorem pr_cdf_shift {μ : ℝ} {F : ℝ → ℝ} (hc : Continuous F)
    (hy : ∀ y : ℝ, Tendsto (fun n => pr (fun w => Y n w ≤ y)) atTop (𝓝 (F y)))
    (hd : ∀ ε > (0:ℝ), Tendsto (fun n => pr (fun w => |X n w - (Y n w + μ)| < ε))
      atTop (𝓝 1)) (y : ℝ) :
    Tendsto (fun n => pr (fun w => X n w ≤ y)) atTop (𝓝 (F (y - μ))) := by
  let E := fun (ε : ℝ) n (w : Ω n) => |X n w - (Y n w + μ)| < ε
  rw [tendsto_order]
  constructor
  · intro b hb
    have hlt : ∀ᶠ z in 𝓝[<] (y - μ), z < y - μ := self_mem_nhdsWithin
    obtain ⟨z, hz, hb'⟩ := (hlt.and ((hc.continuousAt.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds hb))).exists
    let δ := y - μ - z
    have hδ := hd δ (sub_pos.mpr hz)
    have ht := ((hy z).add hδ).sub_const 1
    rw [add_sub_cancel_right] at ht
    filter_upwards [ht.eventually (lt_mem_nhds hb'), pr_eventually_nonempty hδ] with n hn _
    refine hn.trans_le ((pr_and_ge _ (E δ n)).trans (pr_mono ?_))
    intro w hw
    have h := (abs_lt.mp (show |X n w - (Y n w + μ)| < y - μ - z from hw.2)).2
    linarith only [h, hw.1]
  · intro b hb
    have hgt : ∀ᶠ z in 𝓝[>] (y - μ), y - μ < z := self_mem_nhdsWithin
    obtain ⟨z, hz, hb'⟩ := (hgt.and ((hc.continuousAt.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds hb))).exists
    let δ := z - (y - μ)
    have hδ := hd δ (sub_pos.mpr hz)
    have ht := ((hy z).add_const 1).sub hδ
    rw [add_sub_cancel_right] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hb'), pr_eventually_nonempty hδ] with n hn _
    have hle : pr (fun w => X n w ≤ y) + pr (E δ n) - 1 ≤ pr (fun w => Y n w ≤ z) := by
      refine (pr_and_ge _ _).trans (pr_mono ?_)
      intro w hw
      have h := (abs_lt.mp (show |X n w - (Y n w + μ)| < z - (y - μ) from hw.2)).1
      linarith only [h, hw.1]
    change pr (fun w => Y n w ≤ z) + 1 - pr (E δ n) < b at hn
    linarith only [hle, hn]

theorem pr_gaussian_shift {μ : ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hy : ∀ y : ℝ, Tendsto (fun n => pr (fun w => Y n w ≤ y)) atTop
      (𝓝 (cdf (gaussianReal 0 v) y)))
    (hd : ∀ ε > (0:ℝ), Tendsto (fun n => pr (fun w => |X n w - (Y n w + μ)| < ε))
      atTop (𝓝 1)) (y : ℝ) :
    Tendsto (fun n => pr (fun w => X n w ≤ y)) atTop (𝓝 (cdf (gaussianReal μ v) y)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv.ne'
  rw [cdf_shift]
  exact pr_cdf_shift (continuous_cdf_of_null _) hy hd y

end Quantum3SAT
