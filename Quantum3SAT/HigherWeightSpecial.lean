/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherWeightBasic

/-! # Negative upper binomial entries and the qubit specialization -/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim

noncomputable section

/-- Above the local dimension the upper binomial entry is negative. Extracting
a minus sign from each falling factor gives the usual positive binomial. -/
theorem siteWeight_heavy {d j : ℕ} (hd : 2 ≤ d) (hj : d < j) :
    siteWeight d j = (-1 : ℚ)^(d-1) * ((j-2).choose (d-1) : ℚ) := by
  have hfac : ((d-1).factorial : ℚ) ≠ 0 := by positivity
  have hprod : (∏ i ∈ range (d-1), ((d:ℚ) - j - i)) =
      (-1:ℚ)^(d-1) * ((j-d).ascFactorial (d-1) : ℚ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod,
      show (-1:ℚ)^(d-1) = ∏ _i ∈ range (d-1), (-1:ℚ) by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_add, Nat.cast_sub hj.le]
    ring
  rw [siteWeight, hprod, Nat.ascFactorial_eq_factorial_mul_choose',
    show j-d+(d-1)-1 = j-2 by omega, Nat.cast_mul, div_eq_iff hfac]
  ring

theorem siteWeight_qubit (j : ℕ) : siteWeight 2 j = 2 - (j : ℚ) := by
  norm_num [siteWeight]

/-- In local dimension two the alternating formula recovers the integer
formula for qubits without any assumption on degrees or supports. -/
theorem formula_qubit {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    (e : I → Finset V) : formula (fun _ => 2) e = (Quantum3SAT.formula e : ℚ) := by
  simp only [formula, Quantum3SAT.formula, siteWeight_qubit, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_prod, Int.cast_sub, Int.cast_ofNat,
    Int.cast_natCast]

end
end Quantum3SAT.LocalDim
