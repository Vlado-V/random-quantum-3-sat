/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProbPrefix

/-!
# Uniform comparison with sampling without replacement

For every event on lists of triples, conditioning on no repeated triple
changes its probability by at most the collision probability. The bound
below is simultaneous over all list lengths up to the horizon.
-/

@[expose] public section

open Finset Filter Topology
namespace Quantum3SAT

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {n m : ℕ}

theorem pr_subtype (A P : Ω → Prop) [Fintype {w // A w}] :
    pr (fun w : {w // A w} => P w.1) = pr (fun w => A w ∧ P w) / pr A := by
  classical
  rw [pr_eq_sum, pr_eq_sum, pr_eq_card_filter, Fintype.card_subtype A,
    div_div_div_cancel_right₀ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card Ω).ne']
  congr 1
  have h := (univ.filter A).sum_subtype (p := A) (F := inferInstance) (fun w => by simp)
    (fun w => if P w then (1:ℝ) else 0)
  rw [← h, Finset.sum_filter]
  refine sum_congr rfl fun w _ => ?_
  by_cases ha : A w <;> simp [ha]

theorem pr_subtype_mul (A P : Ω → Prop) [Fintype {w // A w}] :
    pr (fun w : {w // A w} => P w.1) * pr A = pr (fun w => A w ∧ P w) := by
  by_cases h : pr A = 0
  · rw [h, mul_zero]
    exact (pr_nonneg _).antisymm ((pr_mono fun _ hw => hw.1).trans h.le)
  rw [pr_subtype, div_mul_cancel₀ _ h]

/-- The bound also holds when the conditioning event is empty. -/
theorem pr_subtype_diff (A P : Ω → Prop) [Fintype {w // A w}] :
    |pr (fun w : {w // A w} => P w.1) - pr P| ≤ pr (fun w => ¬ A w) := by
  let Q := fun w : {w // A w} => P w.1
  have hl := pr_and_ge A P
  have hu : pr (fun w => A w ∧ P w) ≤ pr P := pr_mono fun _ hw => hw.2
  rw [← pr_subtype_mul] at hl hu
  have ha := sub_nonneg.mpr (pr_le_one A)
  rw [pr_not, abs_le]
  constructor
  · linarith [mul_nonneg (pr_nonneg Q) ha]
  · linarith [mul_nonneg (sub_nonneg.mpr (pr_le_one Q)) ha]

theorem pr_collision_le (n m : ℕ) :
    pr (fun w : Fin m → Triple n => ¬Function.Injective w) ≤ (m : ℝ)^2 / n.choose 3 := by
  simpa only [Fintype.card_fin, triple_card] using pr_not_injective_le (Fin m) (Triple n)

theorem cube_le_choose_three (hn : 4 ≤ n) : n ^ 3 ≤ 24 * n.choose 3 := by
  have h : (n - 2) * ((n - 1) * n) = 6 * n.choose 3 := by
    simpa [Nat.descFactorial_succ, Nat.factorial_succ] using
      Nat.descFactorial_eq_factorial_mul_choose n 3
  calc
    n ^ 3 = n * (n * n) := by ring
    _ ≤ (2 * (n - 2)) * ((2 * (n - 1)) * n) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right n (by omega))
    _ = 4 * ((n - 2) * ((n - 1) * n)) := by ring
    _ = 24 * n.choose 3 := by rw [h]; ring

theorem horizon_le_triples (hn : 100 ≤ n) : horizon n ≤ Fintype.card (Triple n) := by
  rw [triple_card]
  have hc := cube_le_choose_three (n := n) (by omega)
  have h : 100 ^ 2 * n ≤ n ^ 3 := by
    rw [show n ^ 3 = n ^ 2 * n by ring]
    exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left hn _)
  unfold horizon
  omega

theorem pr_collision_bound (hn : 4 ≤ n) (hm : m ≤ horizon n) :
    pr (fun w : Fin m → Triple n => ¬Function.Injective w) ≤ 48 / (n:ℝ) := by
  refine (pr_collision_le n m).trans ?_
  have h₁ : 0 < (n.choose 3 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h₂ : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ h₁ h₂]
  have hm' : 4 * m ≤ 5 * n := by unfold horizon at hm; omega
  have hsq : m ^ 2 ≤ 2 * n ^ 2 := by nlinarith [Nat.pow_le_pow_left hm' 2]
  have h : m ^ 2 * n ≤ 48 * n.choose 3 := by
    calc
      _ ≤ 2 * n ^ 2 * n := Nat.mul_le_mul_right n hsq
      _ = 2 * n ^ 3 := by ring
      _ ≤ 48 * n.choose 3 := by have := cube_le_choose_three hn; omega
  exact_mod_cast h

/-- Changing the sampling law affects each event by at most `48 / n`. -/
theorem pr_embedding_diff (hn : 4 ≤ n) (hm : m ≤ horizon n) (P : (Fin m → Triple n) → Prop) :
    |pr (fun w : Fin m ↪ Triple n => P w) - pr P| ≤ 48 / (n:ℝ) := by
  classical
  have : Nonempty (Triple n) := triple_nonempty (by omega)
  rw [← pr_equiv (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (Triple n))
    (fun w => P w)]
  exact (pr_subtype_diff Function.Injective P).trans (pr_collision_bound hn hm)

end Quantum3SAT
