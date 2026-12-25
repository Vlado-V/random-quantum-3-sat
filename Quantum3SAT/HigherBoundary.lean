/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherBoundarySigns

/-!
# Boundary, link, and cone identities

The boundary is the sum of the signed links, and the dual operation on
families of clauses is the sum of the signed cones. Their identities follow
from the pairwise anticommutation relations, including the term where a
link and a cone use the same flag.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {J A : Type} [LinearOrder J] [AddCommGroup A] [Module ℂ A]

theorem cone_linkAt (i : J) (c : Finset J → A) {U : Finset J} (hi : i ∈ U) :
    cone i (linkAt i c) U = c U := by
  simp [cone, linkAt, hi, insert_erase hi]

theorem linkAt_cone (i : J) (c : Finset J → A) {U : Finset J} (hi : i ∉ U) :
    linkAt i (cone i c) U = c U := by
  simp [linkAt, cone, hi]

@[simp] theorem cone_zero (i : J) : cone i (0 : Finset J → A) = 0 := by
  ext U
  simp [cone]

@[simp] theorem linkAt_zero (i : J) : linkAt i (0 : Finset J → A) = 0 := by
  ext U
  simp [linkAt]

@[simp] theorem linkAt_linkAt (i : J) (c : Finset J → A) : linkAt i (linkAt i c) = 0 := by
  ext U
  simp [linkAt]

@[simp] theorem cone_cone (i : J) (c : Finset J → A) : cone i (cone i c) = 0 := by
  ext U
  simp [cone]

private theorem linkAt_swap_lt (c : Finset J → A) {i j : J} (h : i < j) :
    linkAt i (linkAt j c) + linkAt j (linkAt i c) = 0 := by
  ext U
  by_cases hi : i ∈ U
  · simp [linkAt, hi]
  by_cases hj : j ∈ U
  · simp [linkAt, hj]
  simp only [Pi.add_apply, Pi.zero_apply, linkAt, ite_eq_right hi, ite_eq_right hj,
    mem_insert, h.ne, h.ne', false_or, signAt_insert_lt hi h, signAt_insert_ge U h.le,
    neg_smul, smul_neg, insert_comm i j]
  rw [smul_comm (signAt U i)]
  simp

theorem linkAt_swap (c : Finset J → A) (i j : J) :
    linkAt i (linkAt j c) + linkAt j (linkAt i c) = 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact linkAt_swap_lt c h
  · simp
  · rw [add_comm]
    exact linkAt_swap_lt c h

private theorem cone_swap_lt (c : Finset J → A) {i j : J} (h : i < j) :
    cone i (cone j c) + cone j (cone i c) = 0 := by
  ext U
  by_cases hi : i ∈ U
  · by_cases hj : j ∈ U
    · simp only [Pi.add_apply, Pi.zero_apply, cone, mem_erase, ne_eq,
        h.ne, h.ne', hi, hj, not_false_eq_true, and_self, ↓reduceIte, signAt_erase_lt hi h,
        signAt_erase_ge U h.le, neg_smul, smul_neg,
        erase_right_comm (a := i) (b := j)]
      rw [smul_comm (signAt U i)]
      simp
    · simp [cone, hj]
  · simp [cone, hi]

theorem cone_swap (c : Finset J → A) (i j : J) :
    cone i (cone j c) + cone j (cone i c) = 0 := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact cone_swap_lt c h
  · simp
  · rw [add_comm]
    exact cone_swap_lt c h

theorem linkAt_cone_swap (c : Finset J → A) (i j : J) :
    linkAt j (cone i c) + cone i (linkAt j c) = if i = j then c else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    ext U
    by_cases hi : i ∈ U
    · rw [Pi.add_apply, cone_linkAt i c hi]
      simp [linkAt, hi]
    · rw [Pi.add_apply, linkAt_cone i c hi]
      simp [cone, hi]
  rw [ite_eq_right h]
  ext U
  by_cases hi : i ∈ U
  · by_cases hj : j ∈ U
    · simp [linkAt, cone, hi, hj, Ne.symm h]
    · simp only [Pi.add_apply, Pi.zero_apply, linkAt, cone, mem_insert, mem_erase, hi, hj,
        h, or_true, and_false, ↓reduceIte, erase_insert_of_ne (Ne.symm h)]
      rcases lt_or_gt_of_ne h with h' | h'
      · rw [signAt_insert_ge U h'.le, signAt_erase_lt hi h', smul_comm]
        simp
      · rw [signAt_insert_lt hj h', signAt_erase_ge U h'.le, neg_smul, smul_neg, smul_comm]
        simp
  · simp [linkAt, cone, hi, h]


theorem cone_sum {ι : Type} (i : J) (s : Finset ι) (c : ι → Finset J → A) :
    cone i (∑ k ∈ s, c k) = ∑ k ∈ s, cone i (c k) := by
  ext U
  by_cases hi : i ∈ U <;> simp [cone, hi, smul_sum]

theorem linkAt_sum {ι : Type} (i : J) (s : Finset ι) (c : ι → Finset J → A) :
    linkAt i (∑ k ∈ s, c k) = ∑ k ∈ s, linkAt i (c k) := by
  ext U
  by_cases hi : i ∈ U <;> simp [linkAt, hi, smul_sum]

variable [Fintype J]

theorem bd_eq_sum (c : Finset J → A) : bd c = ∑ i, linkAt i c := by
  ext U
  have h := sum_ite_mem univ Uᶜ (fun i => signAt U i • c (insert i U))
  simpa [bd, linkAt, ite_not] using h.symm

theorem faces_eq_sum (c : Finset J → A) : faces c = ∑ i, cone i c := by
  ext U
  simp [faces, cone, sum_ite_mem]

theorem bd_add (a c : Finset J → A) : bd (a + c) = bd a + bd c := by
  ext U
  simp [bd, smul_add, sum_add_distrib]

theorem bd_sub (a c : Finset J → A) : bd (a - c) = bd a - bd c := by
  ext U
  simp [bd, smul_sub, sum_sub_distrib]

@[simp] theorem bd_zero : bd (0 : Finset J → A) = 0 := by
  ext U
  simp [bd]

theorem bd_cone (i : J) (c : Finset J → A) : bd (cone i c) + cone i (bd c) = c := by
  rw [bd_eq_sum, bd_eq_sum, cone_sum, ← sum_add_distrib]
  simp only [linkAt_cone_swap, sum_ite_eq, mem_univ, ↓reduceIte]

theorem bd_linkAt (i : J) (c : Finset J → A) : bd (linkAt i c) + linkAt i (bd c) = 0 := by
  rw [bd_eq_sum, bd_eq_sum, linkAt_sum, ← sum_add_distrib]
  exact sum_eq_zero fun j _ => linkAt_swap c j i

theorem bd_cone_of_bd_eq_zero (i : J) {c : Finset J → A} (h : bd c = 0) :
    bd (cone i c) = c := by
  simpa only [h, cone_zero, add_zero] using bd_cone i c

theorem bd_linkAt_of_bd_eq_zero (i : J) {c : Finset J → A} (h : bd c = 0) :
    bd (linkAt i c) = 0 := by
  simpa only [h, linkAt_zero, add_zero] using bd_linkAt i c

omit [LinearOrder J] in
private theorem sum_cancel (f : J → J → A) (h : ∀ i j, f i j + f j i = 0) :
    ∑ i, ∑ j, f i j = 0 := by
  have hz : (2 : ℂ) • (∑ i, ∑ j, f i j) = 0 := by
    rw [two_smul]
    conv_lhs => lhs; rw [sum_comm]
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro j _
    rw [← sum_add_distrib]
    exact sum_eq_zero fun i _ => h i j
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

@[simp] theorem bd_bd (c : Finset J → A) : bd (bd c) = 0 := by
  rw [bd_eq_sum, bd_eq_sum]
  simp only [linkAt_sum]
  exact sum_cancel _ (linkAt_swap c)

@[simp] theorem faces_faces (c : Finset J → A) : faces (faces c) = 0 := by
  rw [faces_eq_sum, faces_eq_sum]
  simp only [cone_sum]
  exact sum_cancel _ (cone_swap c)

theorem bd_faces {I : Type} [LinearOrder I] (c : Finset I → Finset J → A) (F : Finset I) :
    bd (faces c F) = faces (fun G => bd (c G)) F := by
  ext U
  simp only [bd, faces, Finset.sum_apply, Pi.smul_apply, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [smul_comm]

end Quantum3SAT.LocalDim
