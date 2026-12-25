/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDefs
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic

/-! # The site weight at low local degrees

At a site of local dimension `d`, the factors at degrees zero and one
are `d` and `1`. Every degree from two through `d` has zero weight.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim

noncomputable section

private theorem siteWeight_small {d j : ℕ} (hd : 2 ≤ d) (hj : j ≤ 1) :
    siteWeight d j = ((d-j).choose (d-1) : ℚ) := by
  have hfac : ((d-1).factorial : ℚ) ≠ 0 := by positivity
  rw [siteWeight, div_eq_iff hfac, mul_comm, ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  refine prod_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [Nat.cast_sub (show i ≤ d-j by omega), Nat.cast_sub (show j ≤ d by omega)]

theorem siteWeight_zero {d : ℕ} (hd : 2 ≤ d) : siteWeight d 0 = (d : ℚ) := by
  rw [siteWeight_small hd (by decide : 0 ≤ 1), Nat.sub_zero,
    Nat.choose_symm (by omega : 1 ≤ d), Nat.choose_one_right]

theorem siteWeight_one {d : ℕ} (hd : 2 ≤ d) : siteWeight d 1 = 1 := by
  rw [siteWeight_small hd le_rfl, Nat.choose_self, Nat.cast_one]

theorem siteWeight_vanish {d j : ℕ} (hj : 2 ≤ j) (hjd : j ≤ d) : siteWeight d j = 0 := by
  unfold siteWeight
  rw [prod_eq_zero (mem_range.mpr (by omega : d-j < d-1)) ?_, zero_div]
  rw [Nat.cast_sub hjd, sub_self]

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] {q : V → ℕ}

/-- For no clauses only the empty subfamily contributes. -/
theorem formula_empty [IsEmpty I] (hq : Good q) (e : I → Finset V) :
    formula q e = ∏ v, (q v : ℚ) := by
  unfold formula
  rw [sum_eq_single (∅ : Finset I)]
  · simp only [card_empty, pow_zero, one_mul, deg, filter_empty]
    exact prod_congr rfl fun v _ => siteWeight_zero (hq v)
  · intro F _ hF
    exact (hF (eq_empty_iff_forall_notMem.mpr fun i => isEmptyElim i)).elim
  · exact fun h => (h (mem_univ _)).elim

end
end Quantum3SAT.LocalDim
