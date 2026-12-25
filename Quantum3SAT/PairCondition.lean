/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairConditionLift

/-! # Conditioning the two-choice model

Excluding loops has bounded cost for independent endpoint draws. Requiring
the resulting unordered pairs to be distinct also has bounded cost. Hence
both sampling laws preserve events of vanishing and overwhelming probability.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

open PairCondition

theorem pr_pair_condition (s : Sampling) {n m : ℕ} (hn : 1000 ≤ n) (hm : m ≤ n)
    (P : (Fin m → Finset (Fin n)) → Prop) :
    mixtureProb (n := n) (d := fun _ : Fin m => 2) s (fun w => P (mixSupports w)) ≤
      1000 * pr (fun w : PairDraw n m => P (pairEnds w)) := by
  have h := pr_pair_iid_condition hn hm P
  cases s with
  | iid => exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (pr_nonneg _))
  | distinct =>
    have hm' : m ≤ horizon n := by unfold horizon; omega
    refine (pr_conditional_distinct_le (d := fun _ : Fin m => 2) hn hm'
      (fun _ => by omega) (fun w => P (mixSupports w))).trans ?_
    rw [show (1000 : ℝ) = 100 * 10 by norm_num, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem pr_pair_condition_compl (s : Sampling) {n m : ℕ} (hn : 1000 ≤ n) (hm : m ≤ n)
    (P : (Fin m → Finset (Fin n)) → Prop) :
    1 - 1000 * (1 - pr (fun w : PairDraw n m => P (pairEnds w))) ≤
      mixtureProb (n := n) (d := fun _ : Fin m => 2) s (fun w => P (mixSupports w)) := by
  have hn' : NeZero n := ⟨by omega⟩
  have hd : ∀ _ : Fin m, 2 ≤ (2 : ℕ) ∧ 2 ≤ (3 : ℕ) := fun _ => by omega
  have : Nonempty (Samples n m) :=
    MixtureBound.sized_nonempty (d := fun _ : Fin m => 2) hn hd
  have h := pr_pair_iid_condition hn hm (fun e => ¬ P e)
  rw [pr_not (fun w : Samples n m => P (mixSupports w)),
    pr_not (fun w : PairDraw n m => P (pairEnds w))] at h
  cases s with
  | iid =>
    rw [mixtureProb]
    linarith [pr_le_one (fun w : PairDraw n m => P (pairEnds w))]
  | distinct =>
    have hm' : m ≤ horizon n := by unfold horizon; omega
    rw [show (1000 : ℝ) = 100 * 10 by norm_num, mul_assoc]
    refine pr_conditional_distinct_ge (d := fun _ : Fin m => 2) hn hm' hd
      (fun w => P (mixSupports w)) ?_
    linarith

theorem tendsto_pair_condition_zero (s : Sampling) {m : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, m n ≤ n)
    (P : (n : ℕ) → (Fin (m n) → Finset (Fin n)) → Prop)
    (h : Tendsto (fun n => pr (fun w : PairDraw n (m n) => P n (pairEnds w))) atTop (𝓝 0)) :
    Tendsto (fun n => mixtureProb (n := n) (d := fun _ : Fin (m n) => 2) s
      (fun w => P n (mixSupports w))) atTop (𝓝 0) := by
  have hu := h.const_mul 1000
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun n => by cases s <;> exact pr_nonneg _
  · filter_upwards [hm,eventually_ge_atTop 1000] with n hmn hn
    exact pr_pair_condition s hn hmn (P n)

theorem tendsto_pair_condition_one (s : Sampling) {m : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, m n ≤ n)
    (P : (n : ℕ) → (Fin (m n) → Finset (Fin n)) → Prop)
    (h : Tendsto (fun n => pr (fun w : PairDraw n (m n) => P n (pairEnds w))) atTop (𝓝 1)) :
    Tendsto (fun n => mixtureProb (n := n) (d := fun _ : Fin (m n) => 2) s
      (fun w => P n (mixSupports w))) atTop (𝓝 1) := by
  have hl := ((h.const_sub 1).const_mul 1000).const_sub 1
  rw [sub_self, mul_zero, sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hm,eventually_ge_atTop 1000] with n hmn hn
    exact pr_pair_condition_compl s hn hmn (P n)
  · exact Eventually.of_forall fun n => by cases s <;> exact pr_le_one _

end
end Quantum3SAT
