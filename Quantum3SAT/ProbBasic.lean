/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Powerset

/-!
# Uniform probability on finite sample spaces

The event probability is a ratio of finite counts. The upper bounds apply
also when the sample space is empty. Normalization and complementation
require a nonempty space.
-/

@[expose] public section

open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

theorem triple_card (n : ℕ) : Fintype.card (Triple n) = n.choose 3 := by
  unfold Triple
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem triple_nonempty {n : ℕ} (hk : 3 ≤ n) : Nonempty (Triple n) :=
  Fintype.card_pos_iff.mp (by rw [triple_card]; exact Nat.choose_pos hk)

variable {Ω I A : Type} [Fintype Ω] {P Q : Ω → Prop}

theorem pr_eq_sum (P : Ω → Prop) [DecidablePred P] :
    pr P = (∑ w, if P w then (1:ℝ) else 0) / Fintype.card Ω := by
  unfold pr
  congr 1
  refine sum_congr rfl fun w _ => ?_
  by_cases h : P w <;> simp [h]

theorem pr_eq_expect (P : Ω → Prop) [DecidablePred P] :
    pr P = 𝔼 w, if P w then (1:ℝ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card, pr_eq_sum]

theorem pr_eq_card_filter (P : Ω → Prop) [DecidablePred P] :
    pr P = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  rw [pr_eq_sum, sum_boole]

theorem pr_eq_card (P : Ω → Prop) [DecidablePred P] :
    pr P = (Fintype.card {w // P w} : ℝ) / Fintype.card Ω := by
  rw [pr_eq_card_filter, Fintype.card_subtype]

theorem pr_nonneg (P : Ω → Prop) : 0 ≤ pr P := by
  classical
  rw [pr_eq_card_filter]
  positivity

theorem pr_le_one (P : Ω → Prop) : pr P ≤ 1 := by
  classical
  rw [pr_eq_card_filter]
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)

@[simp] theorem pr_false : pr (fun _ : Ω => False) = 0 := by
  simp [pr_eq_sum]

@[simp] theorem pr_true [Nonempty Ω] : pr (fun _ : Ω => True) = 1 := by
  rw [pr_eq_sum]
  simp

theorem pr_not [Nonempty Ω] (P : Ω → Prop) : pr (fun w => ¬ P w) = 1 - pr P := by
  classical
  rw [eq_sub_iff_add_eq, pr_eq_sum, pr_eq_sum, ← add_div, ← sum_add_distrib]
  have hi (w : Ω) : (if ¬P w then (1 : ℝ) else 0) + (if P w then 1 else 0) = 1 := by
    by_cases h : P w <;> simp [h]
  simp_rw [hi]
  simp

theorem pr_mono (h : ∀ w, P w → Q w) : pr P ≤ pr Q := by
  classical
  rw [pr_eq_card_filter, pr_eq_card_filter]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro w hw
  exact mem_filter.mpr ⟨mem_univ w, h w (mem_filter.mp hw).2⟩

theorem pr_congr (h : ∀ w, P w ↔ Q w) : pr P = pr Q :=
  congrArg _ (funext fun w => propext (h w))

theorem pr_or_le (P Q : Ω → Prop) :
    pr (fun w => P w ∨ Q w) ≤ pr P + pr Q := by
  classical
  rw [pr_eq_sum, pr_eq_sum, pr_eq_sum, ← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
  by_cases hP : P w <;> by_cases hQ : Q w <;> norm_num [hP, hQ]

/-- Events that agree away from a small exceptional set have close probabilities. -/
theorem pr_diff_le (B : Ω → Prop) (h : ∀ w, ¬ B w → (P w ↔ Q w)) :
    |pr P - pr Q| ≤ pr B := by
  have h₁ : pr P ≤ pr Q + pr B := by
    refine le_trans (pr_mono ?_) (pr_or_le Q B)
    exact fun w hw => or_iff_not_imp_right.mpr fun hB => (h w hB).mp hw
  have h₂ : pr Q ≤ pr P + pr B := by
    refine le_trans (pr_mono ?_) (pr_or_le P B)
    exact fun w hw => or_iff_not_imp_right.mpr fun hB => (h w hB).mpr hw
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem pr_and_ge [Nonempty Ω] (P Q : Ω → Prop) :
    pr P + pr Q - 1 ≤ pr (fun w => P w ∧ Q w) := by
  have h := pr_or_le (fun w => ¬P w) (fun w => ¬Q w)
  rw [pr_congr (Q := fun w => ¬(P w ∧ Q w)) (fun w => by tauto),
    pr_not, pr_not, pr_not] at h
  linarith

theorem pr_eq_zero_iff (P : Ω → Prop) : pr P = 0 ↔ ∀ w, ¬ P w := by
  classical
  constructor
  · intro h w hw
    have : Nonempty Ω := ⟨w⟩
    have hpos : 0 < (univ.filter P).card := card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩⟩
    rw [pr_eq_card_filter] at h
    exact (div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card Ω : ℝ))).ne' h
  · intro h
    exact (pr_congr (Q := fun _ => False) fun w => by simp [h w]).trans pr_false

theorem pr_exists_mem_le (s : Finset I) (P : I → Ω → Prop) :
    pr (fun w => ∃ i ∈ s, P i w) ≤ ∑ i ∈ s, pr (P i) := by
  classical
  simp_rw [pr_eq_sum]
  rw [← Finset.sum_div, Finset.sum_comm (s := s)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
  split
  · rename_i h
    obtain ⟨i, hi, hw⟩ := h
    simpa only [ite_eq_left hw] using
      (single_le_sum (f := fun i => if P i w then (1 : ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hi)
  · exact sum_nonneg fun i _ => by split <;> norm_num

theorem pr_exists_le [Fintype I] (P : I → Ω → Prop) :
    pr (fun w => ∃ i, P i w) ≤ ∑ i, pr (P i) := by
  simpa using pr_exists_mem_le univ P

theorem pr_equiv [Fintype A] (e : Ω ≃ A) (P : A → Prop) :
    pr (fun w => P (e w)) = pr P := by
  classical
  rw [pr_eq_sum, pr_eq_sum, Fintype.card_congr e]
  exact congrArg (· / (Fintype.card A : ℝ)) (e.sum_comp (fun a => if P a then (1:ℝ) else 0))

theorem pr_le_sum (P : Ω → Prop) (f : Ω → ℝ) (h : ∀ w, 0 ≤ f w) (hp : ∀ w, P w → 1 ≤ f w) :
    pr P ≤ (∑ w, f w) / Fintype.card Ω := by
  classical
  rw [pr_eq_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
  split
  · exact hp w ‹P w›
  · exact h w

/-- Markov's inequality for the uniform distribution on a finite set. -/
theorem pr_markov (f : Ω → ℝ) (h : ∀ w, 0 ≤ f w) {t : ℝ} (ht : 0 < t) :
    pr (fun w => t ≤ f w) ≤ ((∑ w, f w) / Fintype.card Ω) / t := by
  rw [div_right_comm, Finset.sum_div]
  exact pr_le_sum _ _ (fun w => div_nonneg (h w) ht.le)
    (fun w hw => (one_le_div ht).mpr hw)

end Quantum3SAT
