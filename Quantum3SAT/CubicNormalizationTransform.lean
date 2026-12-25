/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.TransverseBasic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Ring

/-! # Tensor product of invertible local tests

Applying a two-by-two invertible matrix at every qubit defines a global linear
isomorphism. Its inverse takes pure tensors to pure tensors.
-/
@[expose] public section
open Finset
namespace Quantum3SAT

private theorem exists_inverse_test (u : Bit → LocalVec)
    (h : u 0 0 * u 1 1 - u 0 1 * u 1 0 ≠ 0) :
    ∃ w : Bit → LocalVec, ∀ a b, ∑ i, w a i * u i b = if a = b then 1 else 0 := by
  let d := u 0 0 * u 1 1 - u 0 1 * u 1 0
  let w (i j : Bit) := (if i = j then u (1 - i) (1 - j) else -u i j) / d
  refine ⟨w, ?_⟩
  rw [Fin.forall_fin_two]
  constructor <;> rw [Fin.forall_fin_two] <;> constructor <;>
    simp only [Fin.sum_univ_two, w, d, sub_zero, sub_self, one_ne_zero, zero_ne_one, ↓reduceIte] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h] <;> ring

variable {I : Type} [Fintype I] [DecidableEq I]

private noncomputable def tensorTest (u : I → Bit → LocalVec) : Vec I →ₗ[ℂ] Vec I where
  toFun ψ a := ∑ x, (∏ v, u v (a v) (x v)) * ψ x
  map_add' ψ φ := by
    funext a
    simp [mul_add, sum_add_distrib]
  map_smul' c ψ := by
    funext a
    simp [mul_sum, mul_left_comm]

private theorem tensorTest_leftInverse (u w : I → Bit → LocalVec)
    (hw : ∀ v a b, ∑ i, w v a i * u v i b = if a = b then 1 else 0) :
    Function.LeftInverse (tensorTest w) (tensorTest u) := by
  intro ψ
  funext a
  change (∑ x : Word I, (∏ v, w v (a v) (x v)) *
    ∑ b, (∏ v, u v (x v) (b v)) * ψ b) = ψ a
  simp only [mul_sum, ← mul_assoc, ← prod_mul_distrib]
  rw [sum_comm]
  have h (b : Word I) :
      (∑ x : Word I, ∏ v, w v (a v) (x v) * u v (x v) (b v)) =
        if a = b then 1 else 0 := by
    rw [← Fintype.prod_sum (fun v i => w v (a v) i * u v i (b v))]
    simp only [hw, prod_boole, mem_univ, forall_const, ← funext_iff]
  simp_rw [← sum_mul, h]
  simp

/-- Local changes of basis yield an invertible coefficient transform with a
product-preserving inverse. -/
theorem cubic_transform (u : I → Bit → LocalVec)
    (hu : ∀ v, u v 0 0 * u v 1 1 - u v 0 1 * u v 1 0 ≠ 0) :
    ∃ T : Vec I ≃ₗ[ℂ] Vec I, (∀ ψ a, T ψ a = ∑ x, (∏ v, u v (a v) (x v)) * ψ x) ∧
      ∀ z, ∃ z', pureState z' = T.symm (pureState z) := by
  choose w hw using fun v => exists_inverse_test (u v) (hu v)
  have hi := tensorTest_leftInverse u w hw
  let T := LinearEquiv.ofInjectiveEndo (tensorTest u) hi.injective
  refine ⟨T, fun _ _ => rfl, ?_⟩
  intro z
  have hψ (ψ : Vec I) : T.symm ψ = tensorTest w ψ := by
    calc
      T.symm ψ = tensorTest w (T (T.symm ψ)) := (hi _).symm
      _ = tensorTest w ψ := by rw [T.apply_symm_apply]
  refine ⟨fun v b => ∑ i, w v b i * z v i, ?_⟩
  rw [hψ]
  funext a
  change (∏ v, ∑ i, w v (a v) i * z v i) =
    ∑ x : Word I, (∏ v, w v (a v) (x v)) * ∏ v, z v (x v)
  simp only [Fintype.prod_sum, prod_mul_distrib]

end Quantum3SAT
