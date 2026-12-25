/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.LimitsDefs

/-! # Distribution functions of Gaussian laws -/

@[expose] public section
open ProbabilityTheory MeasureTheory Filter Topology Set
open scoped NNReal
namespace Quantum3SAT

theorem normalCDF_nonneg (x : ℝ) : 0 ≤ normalCDF x := cdf_nonneg _ _
theorem normalCDF_le_one (x : ℝ) : normalCDF x ≤ 1 := cdf_le_one _ _
theorem monotone_normalCDF : Monotone normalCDF := monotone_cdf _
theorem tendsto_normalCDF_bot : Tendsto normalCDF atBot (𝓝 0) := tendsto_cdf_atBot _
theorem tendsto_normalCDF_top : Tendsto normalCDF atTop (𝓝 1) := tendsto_cdf_atTop _

theorem continuous_cdf_of_null (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (cdf μ : ℝ → ℝ) := by
  refine continuous_iff_continuousAt.mpr ?_
  intro x
  rw [(monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  apply le_antisymm ((monotone_cdf μ).leftLim_le le_rfl)
  rw [← sub_nonpos, ← ENNReal.ofReal_eq_zero, ← StieltjesFunction.measure_singleton,
    measure_cdf]
  exact measure_singleton x

theorem continuous_normalCDF : Continuous normalCDF := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact continuous_cdf_of_null _

theorem normalCDF_neg (x : ℝ) : normalCDF (-x) = 1 - normalCDF x := by
  let μ := gaussianReal 0 1
  have hn : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have href : μ.map (fun z => -z) = μ := by
    simpa [μ] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have he : (fun z : ℝ => -z) ⁻¹' Iic (-x) = (Iio x)ᶜ := by ext z; simp
  change cdf μ (-x) = 1 - cdf μ x
  rw [cdf_eq_real, cdf_eq_real]
  calc
    μ.real (Iic (-x)) = (μ.map (fun z => -z)).real (Iic (-x)) := by rw [href]
    _ = μ.real (Iio x)ᶜ := by
      rw [Measure.real, Measure.map_apply measurable_neg measurableSet_Iic, he]
      rfl
    _ = 1 - μ.real (Iic x) := by
      rw [probReal_compl_eq_one_sub measurableSet_Iio, measureReal_congr Iio_ae_eq_Iic]

theorem cdf_gaussianReal_scaled (μ σ : ℝ) (hσ : 0 < σ) (x : ℝ) :
    cdf (gaussianReal μ ⟨σ^2, sq_nonneg _⟩) x = normalCDF ((x-μ)/σ) := by
  have hm : ((gaussianReal 0 1).map (fun y => σ*y)).map (fun z => z+μ) =
      gaussianReal μ ⟨σ^2, sq_nonneg _⟩ := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
    rfl
  have he : (fun y : ℝ => σ*y) ⁻¹' ((fun z : ℝ => z+μ) ⁻¹' Iic x) = Iic ((x-μ)/σ) := by
    ext z
    simp only [mem_preimage, mem_Iic, le_div_iff₀ hσ, mul_comm σ, le_sub_iff_add_le]
  have ha : Measurable (fun z : ℝ => z+μ) := measurable_id.add_const μ
  have hb : Measurable (fun y : ℝ => σ*y) := measurable_id.const_mul σ
  unfold normalCDF
  rw [← hm, cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply ha measurableSet_Iic,
    Measure.map_apply hb
      (ha measurableSet_Iic), he]

theorem cdf_gaussianReal_of_pos (μ v : ℝ) (hv : 0 < v) (x : ℝ) :
    cdf (gaussianReal μ v.toNNReal) x = normalCDF ((x-μ) / Real.sqrt v) := by
  have h := cdf_gaussianReal_scaled μ (Real.sqrt v) (by positivity) x
  have he : (⟨(Real.sqrt v)^2, sq_nonneg _⟩:ℝ≥0) = v.toNNReal := by
    ext
    simp [Real.toNNReal_of_nonneg hv.le, Real.sq_sqrt hv.le]
  rwa [he] at h

end Quantum3SAT
