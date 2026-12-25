/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FullChainBasic

/-! # Deterministic centering before the first throw -/
@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

variable {n m : ℕ}

theorem par_at_zero (B : ℝ) (n m : ℕ) : par B n m 0 = B / (3 * density n m) := by
  simp [par, lam, radius, timeAt]

theorem leftMean_at_zero (hn : 0 < n) (hm : 0 < m) (B : ℝ) :
    leftMean B n m 0 = B := by
  simp only [leftMean, par_at_zero, density, Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem fullScore_zero (hn : 0 < n) (hm : 0 < m) (heavy : Bool) (B : ℝ) (w : Toss n m) :
    fullScore heavy B n m 0 (fullState 0 w) = (n : ℝ) * target heavy B := by
  rw [fullScore, ite_eq_left (show 0 < 3*m by omega), fullState_zero]
  have hs : score heavy (par B n m 0) B 0 = target heavy B := by
    cases heavy <;> simp [score, target]
    ring
  simp [preScore, leftMean_at_zero hn hm, hs]

end
end Quantum3SAT
