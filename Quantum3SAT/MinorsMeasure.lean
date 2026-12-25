/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.MinorsActive
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Almost sure dimensions in both coefficient models

A nonvanishing polynomial at one parameter has only finitely many zeros
along every real line through that parameter. Fubini and a nonzero dilation
then give a null exceptional set. The law of the coefficients can be chosen
separately for every support list.
-/

@[expose] public section

open Finset Filter Topology Module MeasureTheory

namespace Quantum3SAT

/-- The exceptional set of a polynomial is Haar null whenever the polynomial
is nonzero at one point of the parameter space. -/
theorem ae_polynomial_ne_zero {X σ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] (read : X →ₗ[ℝ] (σ → ℂ)) (p : MvPolynomial σ ℂ)
    (y : X) (hy : MvPolynomial.eval (read y) p ≠ 0) :
    ∀ᵐ x ∂μ, MvPolynomial.eval (read x) p ≠ 0 := by
  let P := fun x => MvPolynomial.eval (read x) p ≠ 0
  have ho : IsOpen {x | P x} :=
    isOpen_ne_fun (p.continuous_eval.comp read.continuous_of_finiteDimensional)
      (continuous_const (y := 0))
  have hs : MeasurableSet {z : X × ℝ | P (z.2 • z.1 + y)} :=
    ho.measurableSet.preimage (f := fun z : X × ℝ => z.2 • z.1 + y)
      (show Continuous (fun z : X × ℝ => z.2 • z.1 + y) by fun_prop).measurable
  have hcof : ae (volume : Measure ℝ) ≤ cofinite := by
    refine le_cofinite_iff_eventually_ne.mpr fun t => ?_
    simp [ae_iff]
  have hline : ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, P (t • x + y) :=
    Eventually.of_forall fun x => (cofinite_polynomial_ne_zero read p y hy x).filter_mono hcof
  have hswap : ∀ᵐ t : ℝ, ∀ᵐ x ∂μ, P (t • x + y) :=
    (Measure.ae_ae_comm (p := fun x t => P (t • x + y)) hs).mp hline
  obtain ⟨t, ht, ht₀⟩ := (hswap.and (le_cofinite_iff_eventually_ne.mp hcof 0)).exists
  have hshift := (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero ht₀)).ae ht
  have h := (measurePreserving_add_right μ (-y)).quasiMeasurePreserving.ae hshift
  simpa [smul_inv_smul₀ ht₀, P] using h

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

/-- Any proper algebraic exceptional set of general covectors is null
for any law absolutely continuous in the coefficient coordinates. -/
theorem ae_nonzero_local (μ : Measure (I → Vec V)) (hμ : μ ≪ volume)
    {p : MvPolynomial (I × Word V) ℂ} (hp : p ≠ 0) :
    ∀ᵐ c ∂μ, MvPolynomial.eval (Function.uncurry c) p ≠ 0 := by
  have : (volume : Measure (I → Vec V)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : I => (volume : Measure (Vec V)))
  obtain ⟨c, hc⟩ := exists_eval_ne_zero localVars localVars_surjective hp
  exact (ae_polynomial_ne_zero (X := I → Vec V) (σ := I × Word V)
    volume localVars p c hc).filter_mono hμ.ae_le

omit [DecidableEq V] in
/-- Analogous full-measure conclusion in the one-site parameters. -/
theorem ae_nonzero_factor (μ : Measure (I → V → LocalVec)) (hμ : μ ≪ volume)
    {p : MvPolynomial (I × V × Bit) ℂ} (hp : p ≠ 0) :
    ∀ᵐ f ∂μ, MvPolynomial.eval (factorVars f) p ≠ 0 := by
  have : (volume : Measure (V → LocalVec)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : V => (volume : Measure LocalVec))
  have : (volume : Measure (I → V → LocalVec)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : I => (volume : Measure (V → LocalVec)))
  obtain ⟨f, hf⟩ := exists_eval_ne_zero factorVars factorVars_surjective hp
  exact (ae_polynomial_ne_zero (X := I → V → LocalVec) (σ := I × V × Bit)
    volume factorVars p f hf).filter_mono hμ.ae_le

theorem ae_gDim (e : I → Finset V) (μ : Measure (I → Vec V)) (hμ : μ ≪ volume) :
    ∀ᵐ c ∂μ, dim e (rows e c) = gDim e := by
  obtain ⟨p, hp, hp'⟩ := gDim_polynomial e
  exact (ae_nonzero_local μ hμ hp).mono hp'

theorem ae_pDim (e : I → Finset V) (μ : Measure (I → V → LocalVec)) (hμ : μ ≪ volume) :
    ∀ᵐ f ∂μ, dim e (prodRows e f) = pDim e := by
  obtain ⟨p, hp, hp'⟩ := pDim_polynomial e
  exact (ae_nonzero_factor μ hμ hp).mono hp'

/-- With probability one, an array of ambient factors is transverse for every support list. -/
theorem ae_transverse (μ : Measure (I → V → LocalVec)) (hμ : μ ≪ volume) :
    ∀ᵐ f ∂μ, ∀ e : I → Finset V, Transverse e f := by
  obtain ⟨p, hp, hp'⟩ := transverse_polynomial I V
  exact (ae_nonzero_factor μ hμ hp).mono hp'

theorem eventually_transverse (I V : Type) [Fintype I] [Fintype V] [DecidableEq V] :
    ∀ᶠ f : I → V → LocalVec in denseOpen _, ∀ e : I → Finset V, Transverse e f := by
  obtain ⟨p, hp, hp'⟩ := transverse_polynomial I V
  exact (eventually_nonzero_factor hp).mono hp'

section Active

variable (e : I → Finset V)

omit [Fintype V] in
theorem ae_nonzero_local_active (μ : Measure (LocalArray e)) (hμ : μ ≪ volume)
    {p : MvPolynomial (LocalIndex e) ℂ} (hp : p ≠ 0) :
    ∀ᵐ c ∂μ, MvPolynomial.eval (localRead e c) p ≠ 0 := by
  have : (volume : Measure (LocalArray e)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun i => (volume : Measure (Word ↥(e i) → ℂ)))
  obtain ⟨c, hc⟩ := exists_eval_ne_zero (localRead e) (localRead_surjective e) hp
  exact (ae_polynomial_ne_zero (X := LocalArray e) (σ := LocalIndex e)
    volume (localRead e) p c hc).filter_mono hμ.ae_le

omit [Fintype V] [DecidableEq V] in
theorem ae_nonzero_factor_active (μ : Measure (FactorArray e)) (hμ : μ ≪ volume)
    {p : MvPolynomial (FactorIndex e) ℂ} (hp : p ≠ 0) :
    ∀ᵐ f ∂μ, MvPolynomial.eval (factorRead e f) p ≠ 0 := by
  have (i : I) : (volume : Measure (↥(e i) → LocalVec)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun _ : ↥(e i) => (volume : Measure LocalVec))
  have : (volume : Measure (FactorArray e)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure (fun i => (volume : Measure (↥(e i) → LocalVec)))
  obtain ⟨f, hf⟩ := exists_eval_ne_zero (factorRead e) (factorRead_surjective e) hp
  exact (ae_polynomial_ne_zero (X := FactorArray e) (σ := FactorIndex e)
    volume (factorRead e) p f hf).filter_mono hμ.ae_le

/-- The minimum is attained almost surely using only the actual local coefficients. -/
theorem ae_gDim_active (μ : Measure (LocalArray e)) (hμ : μ ≪ volume) :
    ∀ᵐ c ∂μ, dim e (activeRows e c) = gDim e := by
  obtain ⟨p, hp, hp'⟩ := gDim_active_polynomial e
  exact (ae_nonzero_local_active e μ hμ hp).mono hp'

theorem ae_pDim_active (μ : Measure (FactorArray e)) (hμ : μ ≪ volume) :
    ∀ᵐ f ∂μ, dim e (activeProdRows e f) = pDim e := by
  obtain ⟨p, hp, hp'⟩ := pDim_active_polynomial e
  exact (ae_nonzero_factor_active e μ hμ hp).mono hp'

theorem ae_transverse_active (μ : Measure (FactorArray e)) (hμ : μ ≪ volume) :
    ∀ᵐ f ∂μ, Transverse e (activeFactors e f) := by
  obtain ⟨p, hp, hp'⟩ := transverse_active_polynomial e
  exact (ae_nonzero_factor_active e μ hμ hp).mono hp'

end Active

end Quantum3SAT
