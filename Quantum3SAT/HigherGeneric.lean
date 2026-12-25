/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherGenericSpan
public import Quantum3SAT.HigherFormula

/-!
# The dimension and spanning theorem for varying local dimensions

The obstruction criterion gives the common dimension and the capacitated
matching test. Under the stronger bound the common dimension is the
alternating binomial sum. In both coefficient models the certificates
are polynomials in the independent local coordinates.
-/
@[expose] public section
open MvPolynomial
open scoped Classical
namespace Quantum3SAT.LocalDim
variable {I V : Type} [Fintype V] [DecidableEq V] [Fintype I]
  {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

/-! ## Product solutions for unrestricted support families -/

/-- A matching suffices for arbitrary local covectors, including singular choices. -/
theorem CapSDR.hasPureSolution_active (h : CapSDR q e) (c : LocalArray q e) :
    HasPureSolution e (activeRows q e c) := by
  have he : rows q e (activeRows q e c) = activeRows q e c := by
    funext i w
    exact congrArg (c i) (funext fun v => ite_eq_left v.property)
  exact he ▸ h.hasPureSolution (activeRows q e c)

/-- The universal implication includes all factorizable choices. -/
theorem CapSDR.hasPureSolution_active_product (h : CapSDR q e) (f : FactorArray q e) :
    HasPureSolution e (activeProdRows q e f) := by
  rw [← prodRows_activeFactors]
  simpa only [rows_prodRows] using h.hasPureSolution (prodRows e (activeFactors q e f))

/-- The generic converse uses only the independent local coordinates. -/
theorem generic_active_pure_iff_capSDR (q : V → ℕ) (e : I → Finset V) :
    ∃ P : MvPolynomial (LocalIndex q e) ℂ, P ≠ 0 ∧
      ∀ c : LocalArray q e, eval (localRead q e c) P ≠ 0 →
        (HasPureSolution e (activeRows q e c) ↔ CapSDR q e) :=
  generic_active_rows q e (fun c => HasPureSolution e c ↔ CapSDR q e)
    (generic_pure_iff_capSDR q e)

/-- For product clauses the same criterion holds on the general position locus. -/
theorem generic_active_product_pure_iff_capSDR (q : V → ℕ) (e : I → Finset V) :
    ∃ P : MvPolynomial (FactorIndex q e) ℂ, P ≠ 0 ∧
      ∀ f : FactorArray q e, eval (factorRead q e f) P ≠ 0 →
        (HasPureSolution e (activeProdRows q e f) ↔ CapSDR q e) := by
  obtain ⟨P, hP, h⟩ := generalPosition_active_polynomial q e
  refine ⟨P, hP, fun f hf => ?_⟩
  rw [← prodRows_activeFactors]
  exact (capSDR_iff_pure (h f hf)).symm

/-! ## Dimension formula under the strong bound -/

/-- Equality of the minima, the exact formula, and positivity in both models. -/
theorem Strong.generic_dims (hs : Strong q e) (hq : Good q) :
    gDim q e = pDim q e ∧ (gDim q e : ℚ) = formula q e ∧
      (0 < gDim q e ↔ CapSDR q e) ∧ (0 < pDim q e ↔ CapSDR q e) := by
  obtain ⟨f, hf⟩ := exists_generalPosition q e
  obtain ⟨hgp, hp⟩ := hs.noObstruction.generic_dims hq
  have hd := (hs.noObstruction.kernel_of_generalPosition hq hf).2
  exact ⟨hgp, by rw [hgp, ← hd, hs.prodDim_formula hq hf], hp⟩

/-- For product clauses local general position already suffices. -/
theorem Strong.kernel_of_generalPosition (hs : Strong q e) (hq : Good q)
    (hf : GeneralPosition e f) :
    Spanned e (prodRows e f) ∧ (dim e (prodRows e f) : ℚ) = formula q e ∧
      (0 < dim e (prodRows e f) ↔ CapSDR q e) :=
  ⟨hs.noObstruction.prodSpanned hq hf, hs.prodDim_formula hq hf,
    hs.noObstruction.prodDim_pos_iff hq hf⟩

/-- All three assertions hold together on a principal open for general clauses. -/
theorem Strong.generic_kernel (hs : Strong q e) (hq : Good q) :
    ∃ P : MvPolynomial (LocalIndex q e) ℂ, P ≠ 0 ∧
      ∀ c : LocalArray q e, eval (localRead q e c) P ≠ 0 →
        let b := activeRows q e c
        Spanned e b ∧ (dim e b : ℚ) = formula q e ∧ (0 < dim e b ↔ CapSDR q e) := by
  obtain ⟨P, hP, h⟩ := hs.noObstruction.generic_active_kernel hq
  obtain ⟨_, he, hg, _⟩ := hs.generic_dims hq
  refine ⟨P, hP, fun c hc => ?_⟩
  obtain ⟨hp, hd⟩ := h c hc
  exact ⟨hp, by rwa [hd], by rwa [hd]⟩

/-- The corresponding certificate in one-site coordinates for product clauses. -/
theorem Strong.generic_product_kernel (hs : Strong q e) (hq : Good q) :
    ∃ P : MvPolynomial (FactorIndex q e) ℂ, P ≠ 0 ∧
      ∀ f : FactorArray q e, eval (factorRead q e f) P ≠ 0 →
        let b := activeProdRows q e f
        Spanned e b ∧ (dim e b : ℚ) = formula q e ∧ (0 < dim e b ↔ CapSDR q e) := by
  obtain ⟨P, hP, h⟩ := generalPosition_active_polynomial q e
  refine ⟨P, hP, fun f hf => ?_⟩
  simpa only [prodRows_activeFactors] using hs.kernel_of_generalPosition hq (h f hf)

end Quantum3SAT.LocalDim
