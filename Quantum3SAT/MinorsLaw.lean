/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.MinorsMeasure
public import Quantum3SAT.TransferKernelDefs

/-!
# Simultaneous rank statements for continuous coefficient laws

The law is arbitrary absolutely continuous in the true coordinates, conditional
on the support list. The conclusion survives pointwise nonzero rescaling,
including normalization of every clause or of every one-site factor.
-/

@[expose] public section

open Finset MvPolynomial MeasureTheory Filter

namespace Quantum3SAT

variable {V I : Type} [Fintype V] [DecidableEq V] {e : I → Finset V}

/-- Rescale the individual clauses without changing their common kernel. -/
theorem solution_rescale (e : I → Finset V) (c : I → Vec V) (s : I → ℂ)
    (hs : ∀ i, s i ≠ 0) : solution e (fun i => s i • c i) = solution e c := by
  have h (ψ : Vec V) (i : I) (y : Word V) :
      ∑ w, lifted (e i) (s i • c i) y w * ψ w =
        s i * ∑ w, lifted (e i) (c i) y w * ψ w := by
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [lifted, Pi.smul_apply, smul_eq_mul]
    split <;> simp [mul_assoc]
  ext ψ
  simp only [mem_solution, h, mul_eq_zero, hs, false_or]

theorem SubfamilyRanks.rescale {c : I → Vec V} (h : SubfamilyRanks e c)
    (s : I → ℂ) (hs : ∀ i, s i ≠ 0) :
    SubfamilyRanks e (fun i => s i • c i) := by
  intro S
  let d := fun i : S => e i.1
  let b := fun i : S => c i.1
  have he := solution_rescale d b (fun i => s i.1) (fun i => hs i.1)
  have hd : dim d (fun i => s i.1 • b i) = dim d b :=
    congrArg (fun K : Plane V => Module.finrank ℂ K) he
  dsimp only [d, b] at he hd
  simpa only [Spanned, hd, he] using h S

/-- The full-model principal open may be taken in just the local coefficients. -/
theorem UniformKernels.active_local (h : UniformKernels e) :
    ∃ p : MvPolynomial (LocalIndex e) ℂ, p ≠ 0 ∧
      ∀ a : LocalArray e, eval (localRead e a) p ≠ 0 →
        SubfamilyRanks e (activeRows e a) := by
  obtain ⟨p, hp, h'⟩ := h.1
  obtain ⟨q, hq, k⟩ := local_active_polynomial e hp
  refine ⟨q, hq, fun a ha => ?_⟩
  obtain ⟨c, hc, hc'⟩ := k a ha
  rw [← hc]
  exact h' c hc'

variable [Fintype I]

/-- The product-model principal open uses just the two coefficients per incidence. -/
theorem UniformKernels.active_factor (h : UniformKernels e) :
    ∃ p : MvPolynomial (FactorIndex e) ℂ, p ≠ 0 ∧
      ∀ f : FactorArray e, eval (factorRead e f) p ≠ 0 →
        SubfamilyRanks e (activeProdRows e f) := by
  obtain ⟨p, hp, h'⟩ := transverse_active_polynomial e
  refine ⟨p, hp, fun f hf => ?_⟩
  rw [← prodRows_activeFactors]
  exact h.2 _ (h' f hf)

theorem UniformKernels.ae_local (h : UniformKernels e)
    (μ : Measure (LocalArray e)) (hμ : μ ≪ volume) :
    ∀ᵐ a ∂μ, SubfamilyRanks e (activeRows e a) := by
  obtain ⟨p, hp, h'⟩ := h.active_local
  exact (ae_nonzero_local_active e μ hμ hp).mono h'

theorem UniformKernels.ae_factor (h : UniformKernels e)
    (μ : Measure (FactorArray e)) (hμ : μ ≪ volume) :
    ∀ᵐ f ∂μ, SubfamilyRanks e (activeProdRows e f) := by
  obtain ⟨p, hp, h'⟩ := h.active_factor
  exact (ae_nonzero_factor_active e μ hμ hp).mono h'

omit [Fintype V] in
theorem ae_local_rows_ne_zero (e : I → Finset V)
    (μ : Measure (LocalArray e)) (hμ : μ ≪ volume) : ∀ᵐ a ∂μ, ∀ i, a i ≠ 0 := by
  refine ae_all_iff.mpr fun i => ?_
  let j : LocalIndex e := ⟨i, fun _ => 0⟩
  filter_upwards [ae_nonzero_local_active e μ hμ (X_ne_zero j)] with a h
  rw [eval_X] at h
  exact fun hz => h (congrFun hz (fun _ => 0))

theorem ae_site_factors_ne_zero (e : I → Finset V)
    (μ : Measure (FactorArray e)) (hμ : μ ≪ volume) : ∀ᵐ f ∂μ, ∀ i v, f i v ≠ 0 := by
  filter_upwards [ae_transverse_active e μ hμ] with f ht i v
  simpa [activeFactors, v.property] using ht.1 i v.val v.property

/-- All local rows are nonzero, and all their nonzero rescalings satisfy the
rank and product-spanning conclusions simultaneously. -/
theorem UniformKernels.ae_local_rescale (h : UniformKernels e)
    (μ : Measure (LocalArray e)) (hμ : μ ≪ volume) :
    ∀ᵐ a ∂μ, (∀ i, a i ≠ 0) ∧ ∀ s : I → ℂ, (∀ i, s i ≠ 0) →
      SubfamilyRanks e (activeRows e (fun i => s i • a i)) := by
  filter_upwards [h.ae_local μ hμ, ae_local_rows_ne_zero e μ hμ] with a hr hn
  exact ⟨hn, fun s hs => hr.rescale s hs⟩

/-- All incidence factors are nonzero, and arbitrary nonzero one-site
rescalings multiply each clause by a nonzero scalar. -/
theorem UniformKernels.ae_factor_rescale (h : UniformKernels e)
    (μ : Measure (FactorArray e)) (hμ : μ ≪ volume) :
    ∀ᵐ f ∂μ, (∀ i v, f i v ≠ 0) ∧
      ∀ s : ∀ i, ↥(e i) → ℂ, (∀ i v, s i v ≠ 0) →
        SubfamilyRanks e (activeProdRows e (fun i v => s i v • f i v)) := by
  filter_upwards [h.ae_factor μ hμ, ae_site_factors_ne_zero e μ hμ] with f hr hn
  refine ⟨hn, fun s hs => ?_⟩
  · have he : activeProdRows e (fun i v => s i v • f i v) =
        fun i => (∏ v, s i v) • activeProdRows e f i := by
      funext i w
      simp only [activeProdRows, Pi.smul_apply, smul_eq_mul, prod_mul_distrib]
    rw [he]
    exact hr.rescale _ fun i => prod_ne_zero_iff.mpr fun v _ => hs i v

end Quantum3SAT
