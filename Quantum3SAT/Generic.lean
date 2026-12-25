/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.GenericPure
public import Quantum3SAT.ProductProof
public import Quantum3SAT.TransversePolynomial

/-!
# Generic kernels on families of qubit constraints

The two models agree in dimension, with product spanning and the SDR criterion.
A single polynomial in the parameters of each model suffices to certify these
statements for every subfamily simultaneously. The bound on heavy sites need only be checked
on admissible subfamilies, those with no site of degree two.
-/
@[expose] public section
open Finset MvPolynomial
open scoped BigOperators

namespace Quantum3SAT
variable {I V : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {e : I → Finset V} {f : I → V → LocalVec}

/-- Every transverse product instance realizes the product minimum on sparse supports. -/
theorem AdmissibleBound.transverse_kernel (hs : AdmissibleBound e) (ht : Transverse e f) :
    Spanned e (prodRows e f) ∧ dim e (prodRows e f) = pDim e := by
  have hp := (product_kernel_of_admissible hs ht).1
  exact ⟨hp, (ht.generic_kernel hp).2.1.symm⟩

/-- For general coefficients product spanning holds on a nonempty principal open. -/
theorem AdmissibleBound.generic_kernel (hs : AdmissibleBound e) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 →
        Spanned e (rows e c) ∧ dim e (rows e c) = gDim e := by
  obtain ⟨f, ht⟩ := exists_transverse e
  exact (ht.generic_kernel (product_kernel_of_admissible hs ht).1).2.2

/-- The common dimension formula and the distinct representative criterion. -/
theorem AdmissibleBound.generic_dims (hs : AdmissibleBound e) :
    gDim e = pDim e ∧ (gDim e : ℤ) = formula e ∧
      (0 < gDim e ↔ SDR e) ∧ (0 < pDim e ↔ SDR e) := by
  obtain ⟨f, ht⟩ := exists_transverse e
  obtain ⟨hp, hd, hpos⟩ := product_kernel_of_admissible hs ht
  obtain ⟨hgp, hpd, _⟩ := ht.generic_kernel hp
  exact ⟨hgp, by rwa [hgp, hpd], by rwa [hgp, hpd], by rwa [hpd]⟩

theorem AdmissibleBound.sdr_iff (hs : AdmissibleBound e) :
    (0 < gDim e ↔ SDR e) ∧ (0 < pDim e ↔ SDR e) :=
  hs.generic_dims.2.2

/-- Simultaneous product spanning and minimal dimension for general clauses.
Pull the polynomial for each subfamily back along its coordinate restriction. -/
theorem AdmissibleBound.generic_subfamilies (hs : AdmissibleBound e) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 →
        ∀ S : Finset I,
          let d := fun i : S => e i.1
          let b := rows d (fun i => c i.1)
          Spanned d b ∧ dim d b = gDim d := by
  choose P hP h using fun S : Finset I =>
    (hs.comp (Function.Embedding.subtype (· ∈ S))).generic_kernel
  let a (S : Finset I) : S × Word V → I × Word V := fun p => (p.1.val, p.2)
  have hi (S : Finset I) : Function.Injective (a S) := by
    rintro ⟨i, w⟩ ⟨j, y⟩ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    exact Prod.ext (Subtype.ext h₁) h₂
  refine ⟨∏ S, rename (a S) (P S), prod_ne_zero_iff.mpr ?_, ?_⟩
  · exact fun S _ hz => hP S (rename_injective (a S) (hi S) (hz.trans (map_zero _).symm))
  · intro c hc S
    rw [map_prod, prod_ne_zero_iff] at hc
    have hS := hc S (mem_univ S)
    rw [eval_rename] at hS
    exact h S (fun i => c i.val) hS

/-- Simultaneous product spanning and minimal dimension for product clauses. -/
theorem AdmissibleBound.generic_product_subfamilies (hs : AdmissibleBound e) :
    ∃ P : MvPolynomial (I × V × Bit) ℂ, P ≠ 0 ∧
      ∀ f : I → V → LocalVec, eval (factorVars f) P ≠ 0 →
        ∀ S : Finset I,
          let d := fun i : S => e i.1
          let b := prodRows d (fun i => f i.1)
          Spanned d b ∧ dim d b = pDim d := by
  obtain ⟨P, hP, h⟩ := transverse_polynomial I V
  refine ⟨P, hP, ?_⟩
  intro f hf S
  let a := Function.Embedding.subtype (· ∈ S)
  exact (hs.comp a).transverse_kernel ((h f hf e).comp a)

/-! ## Specialization to a bound on all subfamilies -/

theorem Sparse.transverse_kernel (hs : Sparse e) (ht : Transverse e f) :
    Spanned e (prodRows e f) ∧ dim e (prodRows e f) = pDim e :=
  hs.admissibleBound.transverse_kernel ht

theorem Sparse.generic_kernel (hs : Sparse e) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 →
        Spanned e (rows e c) ∧ dim e (rows e c) = gDim e :=
  hs.admissibleBound.generic_kernel

theorem Sparse.generic_dims (hs : Sparse e) :
    gDim e = pDim e ∧ (gDim e : ℤ) = formula e ∧
      (0 < gDim e ↔ SDR e) ∧ (0 < pDim e ↔ SDR e) :=
  hs.admissibleBound.generic_dims

theorem Sparse.sdr_iff (hs : Sparse e) :
    (0 < gDim e ↔ SDR e) ∧ (0 < pDim e ↔ SDR e) :=
  hs.admissibleBound.sdr_iff

theorem Sparse.generic_subfamilies (hs : Sparse e) :
    ∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, eval (Function.uncurry c) P ≠ 0 →
        ∀ S : Finset I,
          let d := fun i : S => e i.1
          let b := rows d (fun i => c i.1)
          Spanned d b ∧ dim d b = gDim d :=
  hs.admissibleBound.generic_subfamilies

theorem Sparse.generic_product_subfamilies (hs : Sparse e) :
    ∃ P : MvPolynomial (I × V × Bit) ℂ, P ≠ 0 ∧
      ∀ f : I → V → LocalVec, eval (factorVars f) P ≠ 0 →
        ∀ S : Finset I,
          let d := fun i : S => e i.1
          let b := prodRows d (fun i => f i.1)
          Spanned d b ∧ dim d b = pDim d :=
  hs.admissibleBound.generic_product_subfamilies

end Quantum3SAT
