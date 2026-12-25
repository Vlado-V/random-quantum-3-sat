/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherChainDefs

/-!
# Signs for augmented chains

The sign of a flagged face is the parity of the number of earlier flags.
Inserting or erasing an earlier flag changes the sign. The flag itself is
not counted.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {J A : Type} [LinearOrder J] [AddCommGroup A] [Module ℂ A]

@[simp] theorem signAt_sq (U : Finset J) (i : J) : signAt U i * signAt U i = 1 := by
  simp [signAt, ← mul_pow]

@[simp] theorem signAt_smul_smul (U : Finset J) (i : J) (x : A) :
    signAt U i • signAt U i • x = x := by
  rw [smul_smul, signAt_sq, one_smul]

theorem signAt_ne_zero (U : Finset J) (i : J) : signAt U i ≠ 0 := by
  unfold signAt
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

theorem signAt_insert_lt {U : Finset J} {i j : J} (hi : i ∉ U) (h : i < j) :
    signAt (insert i U) j = -signAt U j := by
  have hf : i ∉ U.filter (· < j) := by simp [hi]
  rw [signAt, filter_insert, ite_eq_left h, card_insert_of_notMem hf, pow_succ]
  simp [signAt]

theorem signAt_insert_ge (U : Finset J) {i j : J} (h : j ≤ i) :
    signAt (insert i U) j = signAt U j := by
  simp [signAt, filter_insert, not_lt.mpr h]

theorem signAt_erase_lt {U : Finset J} {i j : J} (hi : i ∈ U) (h : i < j) :
    signAt (U.erase i) j = -signAt U j := by
  have m := signAt_insert_lt (notMem_erase i U) h
  rw [insert_erase hi] at m
  rw [m, neg_neg]

theorem signAt_erase_ge (U : Finset J) {i j : J} (h : j ≤ i) :
    signAt (U.erase i) j = signAt U j := by
  have hf : i ∉ U.filter (· < j) := by simp [not_lt.mpr h]
  simp [signAt, filter_erase, erase_eq_of_notMem hf]

@[simp] theorem signAt_insert_self (U : Finset J) (i : J) :
    signAt (insert i U) i = signAt U i := signAt_insert_ge U le_rfl

@[simp] theorem signAt_erase_self (U : Finset J) (i : J) :
    signAt (U.erase i) i = signAt U i := signAt_erase_ge U le_rfl

end Quantum3SAT.LocalDim
