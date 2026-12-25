/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProbPrefix

/-! # Independent resampling off a prescribed row set -/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
namespace FanCount

variable {I A : Type} [DecidableEq I] [Fintype I] [Fintype A]

/-- Interchange the entries outside the fixed labels. -/
def switch (S : Finset I) : Equiv.Perm ((I → A) × (I → A)) where
  toFun z := (S.piecewise z.1 z.2, S.piecewise z.2 z.1)
  invFun z := (S.piecewise z.1 z.2, S.piecewise z.2 z.1)
  left_inv z := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [piecewise,hi]
  right_inv z := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ S <;> simp [piecewise,hi]

private theorem pr_double {X : Type} [Fintype X] (P : X → X → Prop) :
    pr (fun z : X × X => P z.1 z.2) = (∑ w, pr (P w)) / Fintype.card X := by
  simp_rw [pr_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div, div_div]

/-- Expose only a prescribed subset of coordinates. A uniform bound with
these coordinates held fixed transfers to the intersection probability. -/
theorem pr_inter_piecewise_le [Nonempty A] (S : Finset I) (P Q : (I → A) → Prop) (c : ℝ)
    (hP : ∀ w z, P (S.piecewise w z) ↔ P w)
    (hQ : ∀ w, P w → pr (fun z => Q (S.piecewise w z)) ≤ c) :
    pr (fun w => P w ∧ Q w) ≤ pr P * c := by
  have he : pr (fun w => P w ∧ Q w) =
      (∑ w, pr (fun z => P w ∧ Q (S.piecewise w z))) / Fintype.card (I → A) := by
    rw [← pr_left (A := I → A), ← pr_equiv (switch S),
      ← pr_double (fun w z => P w ∧ Q (S.piecewise w z))]
    exact pr_congr fun z => and_congr_left' (hP z.1 z.2)
  rw [he, pr_eq_sum P, div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
  by_cases hw : P w
  · simpa [hw] using hQ w hw
  · simp [hw]

end FanCount
end Quantum3SAT
