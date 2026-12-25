/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherGenericCore
public import Quantum3SAT.HigherGenericPure
public import Quantum3SAT.HigherMinorsActive
public import Quantum3SAT.HigherSpan

/-!
# The obstruction criterion in both clause models

A product instance in general position computes both minima. In each model,
product spanning and minimal dimension hold together on a principal open in
the true coefficient space. No regularity or uniformity of the supports is
required.
-/
@[expose] public section

open Finset MvPolynomial
namespace Quantum3SAT.LocalDim
variable {I V : Type} [Fintype V] [DecidableEq V] [Fintype I]
  {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

/-- Every product family in general position realizes the common dimension. -/
theorem NoObstruction.kernel_of_generalPosition (ho : NoObstruction q e) (hq : Good q)
    (hf : GeneralPosition e f) :
    Spanned e (prodRows e f) ∧ dim e (prodRows e f) = pDim q e := by
  have hs := ho.prodSpanned hq hf
  exact ⟨hs, (hf.generic_kernel hs).2.1.symm⟩

/-- Equality of generic dimensions and the capacitated matching criterion. -/
theorem NoObstruction.generic_dims (ho : NoObstruction q e) (hq : Good q) :
    gDim q e = pDim q e ∧ (0 < gDim q e ↔ CapSDR q e) ∧ (0 < pDim q e ↔ CapSDR q e) := by
  obtain ⟨f, hf⟩ := exists_generalPosition q e
  have hs := ho.prodSpanned hq hf
  have hpos := hf.pos_iff_capSDR hs
  obtain ⟨hgp, hpd, _⟩ := hf.generic_kernel hs
  exact ⟨hgp, by rwa [hgp, hpd], by rwa [hpd]⟩

theorem NoObstruction.generic_kernel (ho : NoObstruction q e) (hq : Good q) :
    ∃ P : MvPolynomial (I × Word q) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec q, eval (Function.uncurry c) P ≠ 0 →
        Spanned e (rows q e c) ∧ dim e (rows q e c) = gDim q e := by
  obtain ⟨f, hf⟩ := exists_generalPosition q e
  exact (hf.generic_kernel (ho.prodSpanned hq hf)).2.2

theorem NoObstruction.generic_product_kernel (ho : NoObstruction q e) (hq : Good q) :
    ∃ P : MvPolynomial (I × (Σ v, Fin (q v))) ℂ, P ≠ 0 ∧
      ∀ f : I → Factors q, eval (factorVars f) P ≠ 0 →
        GeneralPosition e f ∧ Spanned e (prodRows e f) ∧ dim e (prodRows e f) = pDim q e := by
  obtain ⟨P, hP, h⟩ := generalPosition_polynomial I q
  exact ⟨P, hP, fun f hf => ⟨h f hf e, ho.kernel_of_generalPosition hq (h f hf e)⟩⟩

/-- A certificate in the independent coefficient coordinates on each support. -/
theorem NoObstruction.generic_active_kernel (ho : NoObstruction q e) (hq : Good q) :
    ∃ P : MvPolynomial (LocalIndex q e) ℂ, P ≠ 0 ∧
      ∀ c : LocalArray q e, eval (localRead q e c) P ≠ 0 →
        Spanned e (activeRows q e c) ∧ dim e (activeRows q e c) = gDim q e :=
  generic_active_rows q e (fun c => Spanned e c ∧ dim e c = gDim q e) (ho.generic_kernel hq)

/-- A certificate using only one-site covectors at actual incidences. -/
theorem NoObstruction.generic_active_product_kernel (ho : NoObstruction q e) (hq : Good q) :
    ∃ P : MvPolynomial (FactorIndex q e) ℂ, P ≠ 0 ∧
      ∀ f : FactorArray q e, eval (factorRead q e f) P ≠ 0 →
        GeneralPosition e (activeFactors q e f) ∧ Spanned e (activeProdRows q e f) ∧
          dim e (activeProdRows q e f) = pDim q e := by
  obtain ⟨P, hP, h⟩ := generalPosition_active_polynomial q e
  refine ⟨P, hP, fun f hf => ⟨h f hf, ?_⟩⟩
  rw [← prodRows_activeFactors]
  exact ho.kernel_of_generalPosition hq (h f hf)

/-- The obstruction forced by any failure of spanning in general position. -/
theorem GeneralPosition.obstruction (hf : GeneralPosition e f) (hq : Good q)
    (h : ¬ Spanned e (prodRows e f)) :
    ∃ F : Finset I, 2 ≤ F.card ∧ admissible q e F ∧ heavySum q e F + 1 = F.card := by
  by_contra! hn
  exact h (NoObstruction.prodSpanned hn hq hf)

/-- For general clauses the same obstruction is necessary on a nonempty
principal open, whether or not any obstruction occurs. -/
theorem generic_obstruction (hq : Good q) (e : I → Finset V) :
    ∃ P : MvPolynomial (LocalIndex q e) ℂ, P ≠ 0 ∧
      ∀ c : LocalArray q e, eval (localRead q e c) P ≠ 0 → ¬ Spanned e (activeRows q e c) →
        ∃ F : Finset I, 2 ≤ F.card ∧ admissible q e F ∧ heavySum q e F + 1 = F.card := by
  by_cases ho : NoObstruction q e
  · obtain ⟨P, hp, h⟩ := ho.generic_active_kernel hq
    exact ⟨P, hp, fun c hc hn => (hn (h c hc).1).elim⟩
  · unfold NoObstruction at ho
    push Not at ho
    exact ⟨1, one_ne_zero, fun _ _ _ => ho⟩

end Quantum3SAT.LocalDim
