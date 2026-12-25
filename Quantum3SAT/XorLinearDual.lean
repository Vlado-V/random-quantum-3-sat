/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorRankProb
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Exact parity certificates and counts

An arbitrary binary right-hand side is consistent precisely when its sum
on every even row set vanishes. The number of even row sets, including
the empty one, is two to the power of the row-rank deficit.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators Classical

namespace Quantum3SAT

variable {I V : Type} [Fintype I] [DecidableEq V]

private noncomputable def mask (S : Finset I) (i : I) : ZMod 2 :=
  if i ∈ S then 1 else 0

private noncomputable def supportMask (x : I → ZMod 2) : Finset I :=
  univ.filter fun i => x i ≠ 0

private theorem mask_support (x : I → ZMod 2) : mask (supportMask x) = x := by
  funext i
  have h : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  by_cases hi : x i = 0
  · simp [mask, supportMask, hi]
  · simp [mask, supportMask, h (x i) hi]

private theorem support_mask (S : Finset I) : supportMask (mask S) = S := by
  ext i
  by_cases h : i ∈ S <;> simp [mask, supportMask, h]

private theorem mask_dot (S : Finset I) (b : I → ZMod 2) :
    mask S ⬝ᵥ b = ∑ i ∈ S, b i := by
  simp only [dotProduct, mask, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
    univ_inter]

private theorem evenRows_iff_mask (w : I → Fin 3 → V) (S : Finset I) :
    evenRows w S ↔ mask S ᵥ* Matrix.of (xorRow w) = 0 := by
  rw [evenRows_iff_sum_xorRow_eq_zero, vecMul_eq_sum]
  change _ ↔ ∑ i, mask S i • xorRow w i = 0
  simp only [mask, ite_smul, one_smul, zero_smul, ← sum_filter, filter_mem_eq_inter, univ_inter]

variable [Fintype V]

/-- Every inconsistent right-hand side is refuted by a nonempty even set. -/
theorem xorSolvable_iff_forall_evenRows (w : I → Fin 3 → V) (b : I → ZMod 2) :
    xorSolvable w b ↔ ∀ S : Finset I, evenRows w S → ∑ i ∈ S, b i = 0 := by
  rw [xorSolvable_iff_mulVec]
  let A := Matrix.of (xorRow w)
  constructor
  · rintro ⟨x, rfl⟩ S hS
    rw [← mask_dot, dotProduct_mulVec, (evenRows_iff_mask w S).mp hS, zero_dotProduct]
  · intro h
    change b ∈ LinearMap.range A.mulVecLin
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp ?_
    intro φ hφ
    let B := Pi.basisFun (ZMod 2) I
    let c : I → ZMod 2 := fun i => φ (B i)
    have hc (y : I → ZMod 2) : c ⬝ᵥ y = φ y := by
      have he := congrArg φ (B.sum_repr y)
      simp only [map_sum, map_smul, smul_eq_mul, B, Pi.basisFun_repr] at he
      exact (sum_congr rfl fun i _ => mul_comm (c i) (y i)).trans he
    have hv : c ᵥ* A = 0 := by
      funext v
      change c ⬝ᵥ A.col v = 0
      rw [hc]
      refine (Submodule.mem_dualAnnihilator _).mp hφ _ ?_
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨v, rfl⟩
    have hS : evenRows w (supportMask c) :=
      (evenRows_iff_mask w _).mpr (by rw [mask_support]; exact hv)
    rw [← hc, ← mask_support c, mask_dot]
    exact h _ hS

/-- Number of row subsets with even endpoint multiplicity, including the empty set. -/
theorem card_evenRows_eq_pow (w : I → Fin 3 → V) :
    Fintype.card {S : Finset I // evenRows w S} =
      2 ^ (Fintype.card I - (Matrix.of (xorRow w)).rank) := by
  let A := Matrix.of (xorRow w)
  let K := LinearMap.ker A.transpose.mulVecLin
  have he (S : Finset I) : evenRows w S ↔ mask S ∈ K := by
    rw [evenRows_iff_mask]
    change mask S ᵥ* A = 0 ↔ A.transpose.mulVecLin (mask S) = 0
    rw [mulVecLin_apply, mulVec_transpose]
  let E : {S : Finset I // evenRows w S} ≃ K :=
    { toFun S := ⟨mask S.val, (he S.val).mp S.property⟩
      invFun x := ⟨supportMask x.val, (he _).mpr (by rw [mask_support]; exact x.property)⟩
      left_inv S := Subtype.ext (support_mask S.val)
      right_inv x := Subtype.ext (mask_support x.val) }
  have hr : Module.finrank (ZMod 2) K = Fintype.card I - A.rank := by
    have hr' : A.transpose.rank + Module.finrank (ZMod 2) K =
        Module.finrank (ZMod 2) (I → ZMod 2) :=
      A.transpose.mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.rank_transpose, Module.finrank_pi] at hr'
    exact Nat.eq_sub_of_add_eq' hr'
  rw [Fintype.card_congr E, Module.card_eq_pow_finrank (K := ZMod 2), hr, ZMod.card]

/-- A uniform right-hand side is consistent with probability reciprocal
to the number of even subsets of rows. -/
theorem pr_xorSolvable_eq_inv_card_evenRows (w : I → Fin 3 → V) :
    pr (xorSolvable w) = 1 / (Fintype.card {S : Finset I // evenRows w S} : ℝ) := by
  rw [pr_xorSolvable_eq, card_evenRows_eq_pow]
  push_cast
  rfl

/-- A family of rows supported on fewer vertices forces at least the
corresponding rank deficit in the full matrix. -/
theorem xor_rank_deficit_ge (w : I → Fin 3 → V) (S : Finset I) :
    S.card - (S.biUnion (allocEnds w)).card ≤
      Fintype.card I - (Matrix.of (xorRow w)).rank := by
  let U := S.biUnion (allocEnds w)
  let T := Sᶜ
  let j (i : I) (hi : i ∈ S) (k : Fin 3) : U :=
    ⟨w i k, mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨k, mem_univ k, rfl⟩⟩⟩
  let F : ((↥U → ZMod 2) × (↥T → ZMod 2)) →ₗ[ZMod 2] (I → ZMod 2) :=
    { toFun := fun z i => if hi : i ∈ S then ∑ k, z.1 (j i hi k)
        else z.2 ⟨i, mem_compl.mpr hi⟩
      map_add' := by
        intro x y
        funext i
        by_cases hi : i ∈ S <;> simp [hi, sum_add_distrib]
      map_smul' := by
        intro a x
        funext i
        by_cases hi : i ∈ S <;> simp [hi, mul_sum] }
  let A := Matrix.of (xorRow w)
  have hs : LinearMap.range A.mulVecLin ≤ LinearMap.range F := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(fun v => x v.val, fun i => A.mulVec x i.val), ?_⟩
    funext i
    by_cases hi : i ∈ S
    · simp [F, hi, A, j, xorRow_mulVec]
    · simp [F, hi]
  have hr : A.rank ≤ Fintype.card ↥U + Fintype.card ↥T := by
    refine (Submodule.finrank_mono hs).trans ?_
    simpa only [Module.finrank_prod, Module.finrank_pi] using F.finrank_range_le
  simp only [Fintype.card_coe, T, card_compl] at hr
  have hS : S.card ≤ Fintype.card I := card_le_univ S
  change S.card - U.card ≤ Fintype.card I - A.rank
  omega

end Quantum3SAT
