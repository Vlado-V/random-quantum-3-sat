/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.GenericTransfer
public import Quantum3SAT.Minors
public import Quantum3SAT.Perturb
public import Quantum3SAT.Transverse

/-!
# Generic kernels from one transverse specialization

No sparsity condition is needed in this step. It is enough to produce one
transverse product instance whose solution space is spanned by product states.
-/
@[expose] public section

open MvPolynomial
namespace Quantum3SAT

variable {I V : Type} [Fintype V] [DecidableEq V] [Fintype I]
  {e : I → Finset V} {f : I → V → LocalVec}

/-- Transfer product spanning from a transverse specialization to general rows,
and identify both generic dimensions with the dimension of the specialization. -/
theorem Transverse.generic_kernel (ht : Transverse e f) (hp : Spanned e (prodRows e f)) :
    gDim e = pDim e ∧ pDim e = dim e (prodRows e f) ∧
      ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
        ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 →
          Spanned e (rows e c) ∧ dim e (rows e c) = gDim e := by
  obtain ⟨P, hP, hprod⟩ := HasPureFamily.of_branches (ht.clean_span hp)
    (fun _ hz => exists_solution_branch ht hz)
  obtain ⟨Q, hQ, hmin⟩ := gDim_polynomial e
  have hle := (gDim_le_pDim e).trans (pDim_le e f)
  -- Intersect the principal opens for independence and minimal dimension.
  have h (c : I → Vec V) (hc : eval (Function.uncurry c) (P * Q) ≠ 0) :
      gDim e = dim e (prodRows e f) ∧
        Spanned e (rows e c) ∧ dim e (rows e c) = gDim e := by
    rw [map_mul, mul_ne_zero_iff] at hc
    have hd := hmin c hc.2
    obtain ⟨he, hs⟩ := (hprod c hc.1).saturate (by rwa [Fintype.card_fin, hd])
    rw [Fintype.card_fin, hd] at he
    exact ⟨he, hs, hd⟩
  have hn := mul_ne_zero hP hQ
  obtain ⟨x, hx⟩ : ∃ x, eval x (P * Q) ≠ 0 := by
    by_contra! hz
    exact hn (MvPolynomial.funext fun x => (hz x).trans (map_zero _).symm)
  have he := (h (Function.curry x) hx).1
  exact ⟨le_antisymm (gDim_le_pDim e) ((pDim_le e f).trans he.ge),
    le_antisymm (pDim_le e f) (he.ge.trans (gDim_le_pDim e)),
    P * Q, hn, fun c hc => (h c hc).2⟩

end Quantum3SAT
