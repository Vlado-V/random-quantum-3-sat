/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # From finite characteristic functions to Gaussian distribution functions

The sample spaces in a triangular array can change both their type and
their cardinality with the row. We pass to measures only at the last step.
-/

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Quantum3SAT.Chain

variable {Ω : Type} [Fintype Ω]

noncomputable def phase (t x : ℝ) : ℂ :=
  Complex.exp ((↑(t * x) : ℂ) * Complex.I)

noncomputable def damp (t a : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (-(t ^ 2 / 2) * a))

noncomputable def empirical (X : Ω → ℝ) (t : ℝ) : ℂ :=
  (∑ w, phase t (X w)) / Fintype.card Ω

/-- The empirical distribution. The empty-row convention matters only at finitely
many indices, for instance at zero sites. -/
private noncomputable def empiricalLaw (X : Ω → ℝ) : ProbabilityMeasure ℝ := by
  classical
  exact if h : Nonempty Ω then
    ⟨(Fintype.card Ω : ℝ≥0∞)⁻¹ • ∑ w, Measure.dirac (X w), by
      constructor
      rw [smul_apply, smul_eq_mul, sum_apply]
      simp only [measure_univ, sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)⟩
  else ⟨Measure.dirac 0, by infer_instance⟩

private lemma empiricalLaw_eq [Nonempty Ω] (X : Ω → ℝ) :
    (empiricalLaw X : Measure ℝ) =
      (Fintype.card Ω : ℝ≥0∞)⁻¹ • ∑ w, Measure.dirac (X w) := by
  simp [empiricalLaw, show Nonempty Ω from inferInstance]

private lemma charFun_empiricalLaw [Nonempty Ω] (X : Ω → ℝ) (t : ℝ) :
    charFun (empiricalLaw X) t = empirical X t := by
  rw [charFun_apply_real, empiricalLaw_eq, integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, empirical, phase,
      Complex.ofReal_mul, div_eq_inv_mul]
  · exact fun w _ => integrable_dirac (by simp)

private lemma empiricalLaw_real [Nonempty Ω] (X : Ω → ℝ) (y : ℝ) :
    (empiricalLaw X : Measure ℝ).real (Set.Iic y) = pr (fun w => X w ≤ y) := by
  classical
  rw [Measure.real, empiricalLaw_eq, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    sum_apply, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp [pr, Set.indicator, div_eq_inv_mul, apply_ite ENNReal.toReal]

/-- Lévy's continuity theorem on finite rows, followed by the continuity-set
criterion for the Gaussian distribution function. -/
theorem normal_limit_of_empirical {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (X : ∀ n, Ω n → ℝ) (hne : ∀ᶠ n in atTop, Nonempty (Ω n))
    {A : ℝ} (hA : 0 < A)
    (h : ∀ t : ℝ, Tendsto (fun n => empirical (X n) t) atTop (𝓝 (damp t A))) (y : ℝ) :
    Tendsto (fun n => pr (fun w => X n w ≤ y))
      atTop (𝓝 (cdf (gaussianReal 0 A.toNNReal) y)) := by
  let μ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 A.toNNReal, by infer_instance⟩
  have hm : Tendsto (fun n => empiricalLaw (X n)) atTop (𝓝 μ) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    have he : charFun (μ : Measure ℝ) t = damp t A := by
      simp only [μ, ProbabilityMeasure.coe_mk, charFun_gaussianReal, Complex.ofReal_zero,
        Real.coe_toNNReal A hA.le, damp]
      congr 1
      push_cast
      ring
    rw [he]
    refine (h t).congr' ?_
    filter_upwards [hne] with n hn
    exact (charFun_empiricalLaw (X n) t).symm
  have hn : NullSingletonClass (μ : Measure ℝ) :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hA).ne'
  have hb : (μ : Measure ℝ) (frontier (Set.Iic y)) = 0 := by
    rw [frontier_Iic, measure_singleton]
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hm hb
  rw [cdf_eq_real]
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).congr' ?_
  filter_upwards [hne] with n hne'
  exact empiricalLaw_real (X n) y

end Quantum3SAT.Chain
