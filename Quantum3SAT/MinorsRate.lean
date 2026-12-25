/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.MinorsHaar

/-!
# Exact satisfiability probabilities with Haar coefficients

Average the probability of existence of a nonzero solution over the support
lists. The resulting quantities equal the generic rank probabilities for all
finite sizes. This identifies the probabilities in the threshold and window
theorems without any sparseness assumption or asymptotic approximation.
-/

@[expose] public section

open Finset Filter MeasureTheory
open scoped BigOperators

namespace Quantum3SAT

variable {V I : Type} [Fintype V] [DecidableEq V] {n m : ℕ}

def HasQuantumSolution (e : I → Finset V) (c : I → Vec V) : Prop :=
  ∃ ψ : Vec V, ψ ∈ solution e c ∧ ψ ≠ 0

theorem hasQuantumSolution_iff (e : I → Finset V) (c : I → Vec V) :
    HasQuantumSolution e c ↔ 0 < dim e c := by
  rw [dim, Module.finrank_pos_iff_exists_ne_zero]
  constructor
  · rintro ⟨ψ, hψ, hne⟩
    exact ⟨⟨ψ, hψ⟩, fun he => hne (congrArg Subtype.val he)⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨ψ, ψ.property, fun he => hψ (Subtype.ext he)⟩

theorem isClosed_local_sat [Fintype I] (e : I → Finset V) :
    IsClosed {a | HasQuantumSolution e (activeRows e a)} := by
  have hc : Continuous (activeRows e) := by
    unfold activeRows
    fun_prop
  have he (a : LocalArray e) : rows e (activeRows e a) = activeRows e a := by
    funext i w
    exact congrArg (a i) (funext fun v => by simp [v.property])
  apply isOpen_compl_iff.mp
  have h : {a | HasQuantumSolution e (activeRows e a)}ᶜ =
      activeRows e ⁻¹' {c | dim e (rows e c) ≤ 0} := by
    ext a
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hasQuantumSolution_iff,
      Set.mem_preimage, he, not_lt]
  rw [h]
  exact (isOpen_dim_rows_le e 0).preimage hc

theorem isClosed_factor_sat [Fintype I] (e : I → Finset V) :
    IsClosed {f | HasQuantumSolution e (activeProdRows e f)} := by
  have hc : Continuous (activeFactors e) := by
    refine continuous_pi fun i => continuous_pi fun v => ?_
    by_cases h : v ∈ e i <;> simp only [activeFactors, h, ↓reduceDIte] <;> fun_prop
  apply isOpen_compl_iff.mp
  have h : {f | HasQuantumSolution e (activeProdRows e f)}ᶜ =
      activeFactors e ⁻¹' {g | dim e (prodRows e g) ≤ 0} := by
    ext f
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hasQuantumSolution_iff,
      Set.mem_preimage, prodRows_activeFactors, not_lt]
  rw [h]
  exact (isOpen_dim_prodRows_le e 0).preimage hc

private theorem sat_measure_of_dim {X : Type} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {e : I → Finset V} {c : X → I → Vec V} {d : ℕ}
    (h : ∀ᵐ x ∂μ, dim e (c x) = d) :
    μ.real {x | HasQuantumSolution e (c x)} = if 0 < d then 1 else 0 := by
  have he : {x | HasQuantumSolution e (c x)} =ᵐ[μ] {_x : X | 0 < d} := by
    filter_upwards [h] with x hx
    exact (hasQuantumSolution_iff e (c x)).trans (by rw [hx])
  rw [measureReal_congr he]
  by_cases hd : 0 < d <;> simp [hd]

theorem localHaar_sat [Fintype I] (e : I → Finset V) :
    (localHaar e).real {a | HasQuantumSolution e (activeRows e a)} =
      if 0 < gDim e then 1 else 0 :=
  sat_measure_of_dim (ae_gDim_haar e)

theorem factorHaar_sat [Fintype I] (e : I → Finset V) :
    (factorHaar e).real {f | HasQuantumSolution e (activeProdRows e f)} =
      if 0 < pDim e then 1 else 0 :=
  sat_measure_of_dim (ae_pDim_haar e)

/-- Uniform average over all lists or all injective lists, respectively. -/
noncomputable def sampleAverage (s : Sampling) (G : (Fin m → Triple n) → ℝ) : ℝ :=
  match s with
  | .iid => 𝔼 w, G w
  | .distinct => 𝔼 w : Fin m ↪ Triple n, G w

noncomputable def localHaarRate (s : Sampling) (n m : ℕ) : ℝ :=
  sampleAverage s (fun w : Fin m → Triple n =>
    (localHaar (supports w)).real
      {a | HasQuantumSolution (supports w) (activeRows (supports w) a)})

noncomputable def factorHaarRate (s : Sampling) (n m : ℕ) : ℝ :=
  sampleAverage s (fun w : Fin m → Triple n =>
    (factorHaar (supports w)).real
      {f | HasQuantumSolution (supports w) (activeProdRows (supports w) f)})

/-- Exact equality of the Haar and generic probabilities for full rows. -/
theorem localHaarRate_eq (s : Sampling) : localHaarRate s = rate s .general := by
  classical
  funext n m
  cases s <;> simp only [localHaarRate, rate, sampleAverage, sampleProb,
    localHaar_sat, Test.holds, pr_eq_expect]

/-- Exact equality of the Haar and generic probabilities for product rows. -/
theorem factorHaarRate_eq (s : Sampling) : factorHaarRate s = rate s .product := by
  classical
  funext n m
  cases s <;> simp only [factorHaarRate, rate, sampleAverage, sampleProb,
    factorHaar_sat, Test.holds, pr_eq_expect]

/-- The same window law applies to the explicit sphere probabilities. -/
theorem matching_to_haar_window {α σ : ℝ}
    (h : GaussianWindow (rate .iid .matching) α σ) (s : Sampling) :
    GaussianWindow (localHaarRate s) α σ ∧ GaussianWindow (factorHaarRate s) α σ := by
  rw [localHaarRate_eq, factorHaarRate_eq]
  exact ⟨matching_to_quantum_window h s .general, matching_to_quantum_window h s .product⟩

end Quantum3SAT
