/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherChevalley
public import Quantum3SAT.HigherMinors
public import Quantum3SAT.HigherPerturb
public import Quantum3SAT.HigherPure

/-!
# Transfer from one product-spanned specialization

At any product instance in general position, the clean products span the
same subspace as all the pure solutions. Each clean product continues
locally. When they span the kernel, the resulting generic lower bound on
the number of independent products meets the upper bound from specialization.
-/
@[expose] public section

open MvPolynomial
namespace Quantum3SAT.LocalDim
variable {I V : Type} [Fintype V] [DecidableEq V] [Fintype I]
  {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

/-- A product-spanned instance in general position determines the general
and product minima and supplies product spanning for general coefficients. -/
theorem GeneralPosition.generic_kernel (hf : GeneralPosition e f)
    (hs : Spanned e (prodRows e f)) :
    gDim q e = pDim q e ∧ pDim q e = dim e (prodRows e f) ∧
      ∃ P : MvPolynomial (I × Word q) ℂ, P ≠ 0 ∧
        ∀ c : I → Vec q, eval (Function.uncurry c) P ≠ 0 →
          Spanned e (rows q e c) ∧ dim e (rows q e c) = gDim q e := by
  have he : solution e (prodRows e f) =
      Submodule.span ℂ {ψ | ∃ z, (∃ a, Clean e f a z) ∧ pureState z = ψ} := by
    rw [show solution e (prodRows e f) = _ from hs, pure_span_eq_clean hf]
    congr 1
    ext ψ
    exact ⟨fun ⟨a, z, hz, he⟩ => ⟨z, ⟨a, hz⟩, he⟩,
      fun ⟨z, ⟨a, hz⟩, he⟩ => ⟨a, z, hz, he⟩⟩
  obtain ⟨P, hP, hprod⟩ := HasPureFamily.of_branches (p := fun z => ∃ a, Clean e f a z) he
    (fun _ ⟨_, hz⟩ => exists_solution_branch hf (hz.assignment hf) hz)
  obtain ⟨Q, hQ, hmin⟩ := gDim_polynomial q e
  have hle := (gDim_le_pDim q e).trans (pDim_le q e f)
  -- Intersect the principal opens for independence and minimal dimension.
  have h (c : I → Vec q) (hc : eval (Function.uncurry c) (P * Q) ≠ 0) :
      gDim q e = dim e (prodRows e f) ∧
        Spanned e (rows q e c) ∧ dim e (rows q e c) = gDim q e := by
    rw [map_mul, mul_ne_zero_iff] at hc
    have hd := hmin c hc.2
    obtain ⟨hd', hp⟩ := (hprod c hc.1).saturate (by rwa [Fintype.card_fin, hd])
    rw [Fintype.card_fin, hd] at hd'
    exact ⟨hd', hp, hd⟩
  have hn := mul_ne_zero hP hQ
  obtain ⟨x, hx⟩ := exists_eval_ne_zero localVars localVars_surjective hn
  have hd := (h x hx).1
  exact ⟨le_antisymm (gDim_le_pDim q e) ((pDim_le q e f).trans hd.ge),
    le_antisymm (pDim_le q e f) (hd.ge.trans (gDim_le_pDim q e)),
    P * Q, hn, fun c hc => (h c hc).2⟩

end Quantum3SAT.LocalDim
