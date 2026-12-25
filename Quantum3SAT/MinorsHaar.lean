/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.MinorsLaw
public import Quantum3SAT.MinorsSphere
public import Quantum3SAT.TransferKernel

/-!
# The random-prefix theorem for independent Haar clauses

A principal open set of good arrays may lose its defining inequality after
pointwise normalization. Its saturation under nonzero row scalings is still
open. This lets us push the conclusion forward to the sphere without any
measurability assumption on the product-spanning predicate.
-/

@[expose] public section

open Finset Filter MvPolynomial MeasureTheory

namespace Quantum3SAT

private theorem ae_map_of_open {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {g : X → X} (hg : Measurable g)
    {U : Set X} (ho : IsOpen U) {P : X → Prop} (hP : ∀ x ∈ U, P x)
    (h : ∀ᵐ x ∂μ, x ∈ U ∧ ∃ k : X → X, Continuous k ∧ k (g x) = x ∧
      ∀ y, P (k y) → P y) : ∀ᵐ y ∂μ.map g, P y := by
  have hint : ∀ᵐ y ∂μ.map g, y ∈ interior {z | P z} := by
    refine (ae_map_iff hg.aemeasurable isOpen_interior.measurableSet).mpr ?_
    filter_upwards [h] with x hx
    obtain ⟨hU, k, hk, he, hs⟩ := hx
    have hx' : g x ∈ k ⁻¹' U := show k (g x) ∈ U by rwa [he]
    exact mem_interior_iff_mem_nhds.mpr <|
      Filter.mem_of_superset ((ho.preimage hk).mem_nhds hx') fun y hy => hs y (hP _ hy)
  exact hint.mono fun _ hy => interior_subset hy

variable {V I : Type} [Fintype V] [DecidableEq V] {e : I → Finset V}

private theorem ranks_of_rescale (e : I → Finset V) (c : I → Vec V)
    (s : I → ℂ) (hs : ∀ i, s i ≠ 0)
    (h : SubfamilyRanks e (fun i => s i • c i)) : SubfamilyRanks e c := by
  have h' := h.rescale (fun i => (s i)⁻¹) (fun i => inv_ne_zero (hs i))
  have he : (fun i => (s i)⁻¹ • (s i • c i)) = c :=
    funext fun i => inv_smul_smul₀ (hs i) (c i)
  rwa [he] at h'

variable [Fintype I]

private theorem ae_localHaar_of_principal (e : I → Finset V) (P : (I → Vec V) → Prop)
    (h : ∃ p : MvPolynomial (LocalIndex e) ℂ, p ≠ 0 ∧
      ∀ a : LocalArray e, eval (localRead e a) p ≠ 0 → P (activeRows e a))
    (hr : ∀ c (s : I → ℂ), (∀ i, s i ≠ 0) → P (fun i => s i • c i) → P c) :
    ∀ᵐ a ∂localHaar e, P (activeRows e a) := by
  obtain ⟨p, hp, hgood⟩ := h
  let U := {a : LocalArray e | eval (localRead e a) p ≠ 0}
  have ho : IsOpen U :=
    isOpen_ne_fun (p.continuous_eval.comp (localRead e).continuous_of_finiteDimensional)
      (continuous_const (y := 0))
  have hm : Measurable (fun x : LocalArray e => fun i => unitRow (x i)) :=
    Measurable.of_eval fun i => measurable_unitRow.comp (measurable_pi_apply i)
  rw [localHaar_eq_map]
  refine ae_map_of_open hm ho hgood ?_
  filter_upwards [ae_nonzero_local_active e _ (localBallLaw_ac e) hp,
    ae_local_rows_ne_zero e _ (localBallLaw_ac e)] with a ha hn
  let s := fun i => (unitScale (a i))⁻¹
  have hs (i : I) : s i ≠ 0 := inv_ne_zero (unitScale_ne_zero (hn i))
  refine ⟨ha, fun x i => s i • x i, ?_, ?_, ?_⟩
  · fun_prop
  · exact funext fun i => inv_smul_smul₀ (unitScale_ne_zero (hn i)) (a i)
  · exact fun y => hr (activeRows e y) s hs

private theorem ae_factorHaar_of_principal (e : I → Finset V) (P : (I → Vec V) → Prop)
    (h : ∃ p : MvPolynomial (FactorIndex e) ℂ, p ≠ 0 ∧
      ∀ a : FactorArray e, eval (factorRead e a) p ≠ 0 → P (activeProdRows e a))
    (hr : ∀ c (s : I → ℂ), (∀ i, s i ≠ 0) → P (fun i => s i • c i) → P c) :
    ∀ᵐ f ∂factorHaar e, P (activeProdRows e f) := by
  obtain ⟨p, hp, hgood⟩ := h
  let U := {a : FactorArray e | eval (factorRead e a) p ≠ 0}
  have ho : IsOpen U :=
    isOpen_ne_fun (p.continuous_eval.comp (factorRead e).continuous_of_finiteDimensional)
      (continuous_const (y := 0))
  have hm : Measurable (fun x : FactorArray e => fun i v => unitRow (x i v)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun v =>
      measurable_unitRow.comp ((measurable_pi_apply v).comp (measurable_pi_apply i))
  rw [factorHaar_eq_map]
  refine ae_map_of_open hm ho hgood ?_
  filter_upwards [ae_nonzero_factor_active e _ (factorBallLaw_ac e) hp,
    ae_site_factors_ne_zero e _ (factorBallLaw_ac e)] with a ha hn
  let s := fun i v => (unitScale (a i v))⁻¹
  have hs (i : I) (v : ↥(e i)) : s i v ≠ 0 := inv_ne_zero (unitScale_ne_zero (hn i v))
  refine ⟨ha, fun x i v => s i v • x i v, ?_, ?_, ?_⟩
  · fun_prop
  · exact funext fun i => funext fun v =>
      inv_smul_smul₀ (unitScale_ne_zero (hn i v)) (a i v)
  · intro y hy
    have he : activeProdRows e (fun i v => s i v • y i v) =
        fun i => (∏ v, s i v) • activeProdRows e y i := by
      funext i w
      simp only [activeProdRows, Pi.smul_apply, smul_eq_mul, prod_mul_distrib]
    apply hr (activeProdRows e y) (fun i => ∏ v, s i v)
      (fun i => prod_ne_zero_iff.mpr fun v _ => hs i v)
    rwa [← he]

/-- Independent unit vectors in the local dual spaces. -/
theorem UniformKernels.localHaar (h : UniformKernels e) :
    ∀ᵐ a ∂localHaar e, SubfamilyRanks e (activeRows e a) :=
  ae_localHaar_of_principal e _ h.active_local (ranks_of_rescale e)

/-- Independent unit qubit factors, one for each incidence. -/
theorem UniformKernels.factorHaar (h : UniformKernels e) :
    ∀ᵐ f ∂factorHaar e, SubfamilyRanks e (activeProdRows e f) :=
  ae_factorHaar_of_principal e _ h.active_factor (ranks_of_rescale e)

omit [Fintype I] in
private theorem dim_of_rescale (e : I → Finset V) (d : ℕ) (c : I → Vec V)
    (s : I → ℂ) (hs : ∀ i, s i ≠ 0) (h : dim e (fun i => s i • c i) = d) :
    dim e c = d :=
  (congrArg (fun K : Plane V => Module.finrank ℂ K) (solution_rescale e c s hs)).symm.trans h

/-- Haar draws attain the general minimum on any support list, sparse or otherwise. -/
theorem ae_gDim_haar (e : I → Finset V) :
    ∀ᵐ a ∂localHaar e, dim e (activeRows e a) = gDim e :=
  ae_localHaar_of_principal e (fun c => dim e c = gDim e) (gDim_active_polynomial e)
    (dim_of_rescale e _)

/-- The corresponding assertion for independent Haar factors. -/
theorem ae_pDim_haar (e : I → Finset V) :
    ∀ᵐ f ∂factorHaar e, dim e (activeProdRows e f) = pDim e :=
  ae_factorHaar_of_principal e (fun c => dim e c = pDim e) (pDim_active_polynomial e)
    (dim_of_rescale e _)

/-- In either support law, a set of lists of probability at least
`1 - 7548/n` gives the joint conclusion and, conditionally on the list,
almost sure product spanning and the rank and matching formulas for every
subfamily in each of the two independent unit-vector models. -/
theorem random_quantum_prefix_haar (s : Sampling) {n : ℕ} (hn : 1000 ≤ n) :
    1 - 7548 / (n:ℝ) ≤ sampleProb s (fun w : Fin (horizon n) → Triple n =>
      JointEvent w ∧
      (∀ᵐ a ∂localHaar (supports w),
        SubfamilyRanks (supports w) (activeRows (supports w) a)) ∧
      (∀ᵐ f ∂factorHaar (supports w),
        SubfamilyRanks (supports w) (activeProdRows (supports w) f))) := by
  refine sampleProb_of_sparse s hn le_rfl fun w hw => ?_
  have h := jointEvent_of_sparse (by omega) hw
  exact ⟨h, h.1.localHaar, h.1.factorHaar⟩

end Quantum3SAT
