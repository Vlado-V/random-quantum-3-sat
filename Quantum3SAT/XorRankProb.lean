/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorRank
public import Quantum3SAT.ProbBasic
public import Mathlib.FieldTheory.Finiteness

/-! # The exact conditional probability of consistency

For a fixed binary matrix the attainable right-hand sides form a subspace
of dimension equal to the rank. Each unit of rank deficit therefore halves
the probability of consistency with a uniform right-hand side.
-/

@[expose] public section
namespace Quantum3SAT

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V]

theorem pr_binary_consistent (A : Matrix I V (ZMod 2)) :
    pr (fun b : I → ZMod 2 => ∃ x, A.mulVec x = b) =
      1 / (2 : ℝ) ^ (Fintype.card I - A.rank) := by
  classical
  let U := LinearMap.range A.mulVecLin
  have hcard : Fintype.card {b : I → ZMod 2 // ∃ x, A.mulVec x = b} = 2 ^ A.rank := by
    have e : {b : I → ZMod 2 // ∃ x, A.mulVec x = b} ≃ U := Equiv.refl _
    rw [Fintype.card_congr e, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    rfl
  rw [pr_eq_card, hcard, Fintype.card_fun, ZMod.card]
  push_cast
  have he : (2 : ℝ) ^ Fintype.card I = 2 ^ A.rank * 2 ^ (Fintype.card I - A.rank) := by
    rw [← pow_add, Nat.add_sub_of_le A.rank_le_card_height]
  rw [he, ← div_div, div_self (pow_ne_zero _ two_ne_zero)]

theorem pr_xorSolvable_eq [DecidableEq V] (w : I → Fin 3 → V) :
    pr (xorSolvable w) = 1 / (2 : ℝ) ^ (Fintype.card I - (Matrix.of (xorRow w)).rank) := by
  rw [← pr_binary_consistent]
  exact pr_congr (xorSolvable_iff_mulVec w)

theorem pr_XorConsistent_eq {n m : ℕ} (w : Fin m → Triple n) :
    pr (XorConsistent w) = 1 / (2 : ℝ) ^ (m - (binaryIncidence w).rank) := by
  change pr (fun b => ∃ x, (binaryIncidence w).mulVec x = b) = _
  simpa only [Fintype.card_fin] using pr_binary_consistent (binaryIncidence w)

end Quantum3SAT
