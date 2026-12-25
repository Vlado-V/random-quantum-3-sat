/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.MixtureDistinctLower

/-! # Transferring mixture estimates to sampling without replacement

For a fixed sequence of support sizes, requiring injective supports amounts
to conditioning on no repeats separately within each size. The cost bound
is uniform over all such sequences and all events.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

variable {n m : ℕ} {d : Fin m → ℕ}

theorem pr_conditional_distinct_le (hn : 1000 ≤ n) (hm : m ≤ horizon n)
    (hd : ∀ i, 2 ≤ d i ∧ d i ≤ 3) (P : Mixture n d → Prop) :
    pr (fun w : {w : Mixture n d // Function.Injective (mixSupports w)} => P w.val) ≤
      100 * pr P := by
  have : Nonempty (Mixture n d) := MixtureBound.sized_nonempty hn hd
  let D := fun w : Mixture n d => Function.Injective (mixSupports w)
  have hD : 1 / 100 ≤ pr D := pr_mixture_distinct hn hm hd
  rw [pr_subtype D P]
  calc
    _ ≤ pr P / pr D :=
      div_le_div_of_nonneg_right (pr_mono fun _ h => h.2) (pr_nonneg _)
    _ ≤ pr P / (1 / 100) :=
      div_le_div_of_nonneg_left (pr_nonneg _) (by norm_num) hD
    _ = 100 * pr P := by ring

theorem pr_conditional_distinct_ge (hn : 1000 ≤ n) (hm : m ≤ horizon n)
    (hd : ∀ i, 2 ≤ d i ∧ d i ≤ 3) (P : Mixture n d → Prop) {ε : ℝ}
    (hP : 1 - ε ≤ pr P) :
    1 - 100 * ε ≤ pr (fun w : {w : Mixture n d // Function.Injective (mixSupports w)} => P w.val) := by
  have : Nonempty (Mixture n d) := MixtureBound.sized_nonempty hn hd
  let D := fun w : Mixture n d => Function.Injective (mixSupports w)
  have hD : 1 / 100 ≤ pr D := pr_mixture_distinct hn hm hd
  have hne : Nonempty {w // D w} := by
    by_contra h
    have hzero := (pr_eq_zero_iff D).mpr (fun w hw => h ⟨⟨w,hw⟩⟩)
    linarith
  have he := pr_conditional_distinct_le hn hm hd (fun w => ¬ P w)
  rw [pr_not P, pr_not (fun w : {w // D w} => P w.val)] at he
  linarith

end
end Quantum3SAT
