/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.MinorsMeasure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Uniform directions of complex covectors

Normalize a uniform draw from the Euclidean unit ball. This gives a probability
law supported on unit covectors and invariant under every complex linear
change of coordinates preserving squared length. The coordinates use the
ordinary function type, so the Euclidean norm is written out explicitly.
-/

@[expose] public section

open Finset MeasureTheory Filter
open scoped ENNReal

namespace Quantum3SAT

variable {J : Type} [Fintype J]

noncomputable def rowSqNorm (x : J → ℂ) : ℝ := ∑ j, ‖x j‖ ^ 2

theorem continuous_rowSqNorm : Continuous (rowSqNorm (J := J)) := by
  unfold rowSqNorm
  fun_prop

theorem rowSqNorm_pos {x : J → ℂ} (hx : x ≠ 0) : 0 < rowSqNorm x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ i, pow_pos (norm_pos_iff.mpr hi) _⟩

noncomputable def unitScale (x : J → ℂ) : ℂ := (Real.sqrt (rowSqNorm x) : ℂ)⁻¹

noncomputable def unitRow (x : J → ℂ) : J → ℂ := unitScale x • x

theorem unitScale_ne_zero {x : J → ℂ} (hx : x ≠ 0) : unitScale x ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (rowSqNorm_pos hx)).ne')

theorem rowSqNorm_unitRow {x : J → ℂ} (hx : x ≠ 0) : rowSqNorm (unitRow x) = 1 := by
  have hs : rowSqNorm (unitRow x) = ‖unitScale x‖ ^ 2 * rowSqNorm x := by
    simp only [unitRow, rowSqNorm, Pi.smul_apply, norm_smul, mul_pow, mul_sum]
  rw [hs, unitScale, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (rowSqNorm_pos hx).le,
    inv_mul_cancel₀ (rowSqNorm_pos hx).ne']

theorem measurable_unitRow : Measurable (unitRow (J := J)) := by
  unfold unitRow unitScale
  have h := continuous_rowSqNorm (J := J)
  fun_prop

/-- The Euclidean ball in the raw coefficient array. -/
noncomputable def rowBall (J : Type) [Fintype J] :
    TopologicalSpace.PositiveCompacts (J → ℂ) where
  carrier := {x | rowSqNorm x ≤ 1}
  isCompact' := by
    refine (isCompact_closedBall (0 : J → ℂ) 1).of_isClosed_subset
      (isClosed_le continuous_rowSqNorm continuous_const) ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hj : ‖x j‖ ^ 2 ≤ rowSqNorm x :=
      single_le_sum (f := fun k => ‖x k‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    have h := hj.trans hx
    nlinarith
  interior_nonempty' := by
    refine ⟨0, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset ((isOpen_lt continuous_rowSqNorm continuous_const).mem_nhds
      (show rowSqNorm (0 : J → ℂ) < 1 by simp [rowSqNorm])) (fun _ h => le_of_lt h)

/-- Uniform probability on the Euclidean ball. -/
noncomputable def rowBallLaw (J : Type) [Fintype J] : Measure (J → ℂ) :=
  (volume (rowBall J : Set (J → ℂ)))⁻¹ • volume.restrict (rowBall J)

instance (J : Type) [Fintype J] : IsProbabilityMeasure (rowBallLaw J) where
  measure_univ := by
    rw [rowBallLaw, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel
      (Measure.measure_pos_of_nonempty_interior volume (rowBall J).interior_nonempty).ne'
      (rowBall J).isCompact.measure_ne_top

/-- Unitarily invariant probability on unit covectors. -/
noncomputable def rowSphereLaw (J : Type) [Fintype J] : Measure (J → ℂ) :=
  (rowBallLaw J).map unitRow

instance (J : Type) [Fintype J] : IsProbabilityMeasure (rowSphereLaw J) :=
  (Measure.isProbabilityMeasure_map_iff measurable_unitRow.aemeasurable).mpr inferInstance

theorem rowSphereLaw_unit [Nonempty J] : ∀ᵐ x ∂rowSphereLaw J, rowSqNorm x = 1 := by
  refine (ae_map_iff measurable_unitRow.aemeasurable
    (measurableSet_eq_fun continuous_rowSqNorm.measurable measurable_const)).mpr ?_
  have ha : rowBallLaw J ≪ volume :=
    Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
  exact ((show ∀ᵐ x : J → ℂ, x ≠ 0 by simp [ae_iff]).filter_mono ha.ae_le).mono
    fun _ h => rowSqNorm_unitRow h

/-- Every unitary coordinate change preserves the sphere law. Haar
uniqueness applies to ambient volume with the closed ball as normalizer. -/
theorem rowSphereLaw_invariant (T : (J → ℂ) ≃ₗ[ℂ] (J → ℂ))
    (hT : ∀ x, rowSqNorm (T x) = rowSqNorm x) :
    MeasurePreserving T (rowSphereLaw J) (rowSphereLaw J) := by
  have hm : Measurable T := T.toContinuousLinearEquiv.continuous.measurable
  have hb : T ⁻¹' (rowBall J : Set (J → ℂ)) = (rowBall J : Set (J → ℂ)) :=
    Set.ext fun x => show rowSqNorm (T x) ≤ 1 ↔ rowSqNorm x ≤ 1 by rw [hT]
  have hs := (rowBall J).isCompact.measurableSet
  have hv : (volume : Measure (J → ℂ)).map T = volume := by
    have : ((volume : Measure (J → ℂ)).map T).IsAddHaarMeasure :=
      Measure.MapLinearEquiv.isAddHaarMeasure volume T
    refine (Measure.addHaarMeasure_unique _ (rowBall J)).trans ?_
    rw [Measure.map_apply hm hs, hb]
    exact (Measure.addHaarMeasure_unique _ (rowBall J)).symm
  have hl : (rowBallLaw J).map T = rowBallLaw J := by
    rw [rowBallLaw, Measure.map_smul _ hm.aemeasurable]
    congr 1
    simpa only [hv, hb] using
      (Measure.restrict_map (μ := (volume : Measure (J → ℂ))) hm hs).symm
  have hc : T ∘ unitRow = unitRow ∘ T := by
    funext x
    simp only [Function.comp_apply, unitRow, map_smul, unitScale, hT]
  refine ⟨hm, ?_⟩
  rw [rowSphereLaw, Measure.map_map hm measurable_unitRow, hc,
    ← Measure.map_map measurable_unitRow hm, hl]

/-- Uniform restriction to a measurable region, up to a scalar. -/
private def ScaledRestriction {X : Type} [MeasureSpace X] (μ : Measure X) : Prop :=
  ∃ (c : ℝ≥0∞) (S : Set X), μ = c • volume.restrict S

private theorem ScaledRestriction.ac {X : Type} [MeasureSpace X] {μ : Measure X}
    (h : ScaledRestriction μ) : μ ≪ volume := by
  obtain ⟨_, _, rfl⟩ := h
  exact Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict

private theorem rowBallLaw_scaled (J : Type) [Fintype J] : ScaledRestriction (rowBallLaw J) :=
  ⟨_, _, rfl⟩

private theorem ScaledRestriction.pi {X : J → Type} [∀ i, MeasureSpace (X i)]
    [∀ i, SigmaFinite (volume : Measure (X i))] {μ : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (μ i)] (h : ∀ i, ScaledRestriction (μ i)) :
    ScaledRestriction (Measure.pi μ) := by
  unfold ScaledRestriction at h
  choose c S hc using h
  refine ⟨∏ i, c i, Set.univ.pi S, Measure.pi_eq (fun s _ => ?_)⟩
  change ((∏ i, c i) • (Measure.pi (fun i => (volume : Measure (X i)))).restrict
    (Set.univ.pi S)) (Set.univ.pi s) = _
  rw [Measure.restrict_pi_pi, smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [hc, smul_apply, smul_eq_mul, prod_mul_distrib]

variable {I V : Type} [Fintype I]

theorem localBallLaw_ac [DecidableEq V] (e : I → Finset V) :
    Measure.pi (fun i => rowBallLaw (Word ↥(e i))) ≪ volume :=
  (ScaledRestriction.pi (fun i => rowBallLaw_scaled (Word ↥(e i)))).ac

theorem factorBallLaw_ac (e : I → Finset V) :
    Measure.pi (fun i => Measure.pi (fun _ : ↥(e i) => rowBallLaw Bit)) ≪ volume :=
  (ScaledRestriction.pi (fun i =>
    ScaledRestriction.pi (fun _ : ↥(e i) => rowBallLaw_scaled Bit))).ac

/-- Independent uniform directions in the true local coefficient spaces. -/
noncomputable def localHaar [DecidableEq V] (e : I → Finset V) : Measure (LocalArray e) :=
  Measure.pi (fun i => rowSphereLaw (Word ↥(e i)))

/-- Independent uniform qubit directions for every incidence. -/
noncomputable def factorHaar (e : I → Finset V) : Measure (FactorArray e) :=
  Measure.pi (fun i => Measure.pi (fun _ : ↥(e i) => rowSphereLaw Bit))

instance [DecidableEq V] (e : I → Finset V) : IsProbabilityMeasure (localHaar e) := by
  unfold localHaar
  infer_instance

instance (e : I → Finset V) : IsProbabilityMeasure (factorHaar e) := by
  unfold factorHaar
  infer_instance

theorem localHaar_eq_map [DecidableEq V] (e : I → Finset V) :
    localHaar e = (Measure.pi (fun i => rowBallLaw (Word ↥(e i)))).map
      (fun x i => unitRow (x i)) := by
  unfold localHaar rowSphereLaw
  exact (Measure.pi_map_pi (fun _ => measurable_unitRow.aemeasurable)).symm

theorem factorHaar_eq_map (e : I → Finset V) :
    factorHaar e = (Measure.pi (fun i => Measure.pi (fun _ : ↥(e i) => rowBallLaw Bit))).map
      (fun x i v => unitRow (x i v)) := by
  have he (i : I) : (Measure.pi (fun _ : ↥(e i) => rowBallLaw Bit)).map
      (fun x v => unitRow (x v)) = Measure.pi (fun _ : ↥(e i) => rowSphereLaw Bit) :=
    Measure.pi_map_pi (fun _ => measurable_unitRow.aemeasurable)
  have hm (i : I) : Measurable (fun x : ↥(e i) → LocalVec => fun v => unitRow (x v)) :=
    Measurable.of_eval fun v => measurable_unitRow.comp (measurable_pi_apply v)
  rw [Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
  simp only [he, factorHaar]

end Quantum3SAT
