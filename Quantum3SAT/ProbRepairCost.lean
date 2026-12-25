/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Prob

/-!
# The number of added vertices

Each new vertex in a row is charged to a pair of coincident endpoints.
The three pairs coincide with probability `1 / n` each, giving an expected
cost at most `3m / n` over the whole list.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

variable {n m : ℕ}

/-- Sum of row deficits before completing every row to a triple. -/
def repairCost (w : Toss n m) : ℕ := ∑ i, (3 - (ends w i).card)

private theorem row_deficit_le (x y z : Fin n) :
    ((3 - ({x, y, z} : Finset (Fin n)).card : ℕ) : ℝ) ≤
      (if x = y then 1 else 0) + (if x = z then 1 else 0) + (if y = z then 1 else 0) := by
  by_cases hxy : x = y
  · subst x
    by_cases hyz : y = z
    · norm_num [hyz]
    · simp [hyz, card_pair hyz]
  by_cases hxz : x = z
  · subst z
    simp [hxy, Ne.symm hxy, card_pair (Ne.symm hxy)]
  by_cases hyz : y = z
  · subst z
    simp [hxy, card_pair hxy]
  have hx : x ∉ ({y, z} : Finset (Fin n)) := by simp [hxy, hxz]
  simp [hxy, hxz, hyz, card_insert_of_notMem hx, card_pair hyz]

private theorem row_cost_le (w : Toss n m) (i : Fin m) :
    ((3 - (ends w i).card : ℕ) : ℝ) ≤
      (if w i 0 = w i 1 then 1 else 0) + (if w i 0 = w i 2 then 1 else 0) +
      (if w i 1 = w i 2 then 1 else 0) := by
  have he : ends w i = {w i 0, w i 1, w i 2} := by
    unfold ends
    rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    simp only [image_insert, image_singleton]
  rw [he]
  exact row_deficit_le _ _ _

private theorem pr_toss_pair_eq_le (hn : 0 < n) (i : Fin m) {a b : Fin 3} (hab : a ≠ b) :
    pr (fun w : Toss n m => w i a = w i b) ≤ 1 / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [pr_coord i (fun w : Fin 3 → Fin n => w a = w b)]
  simpa only [hab, ne_eq, not_false_eq_true, true_and, Fintype.card_fin] using
    pr_pair_eq_le (Fin n) a b

private theorem row_cost_expect_le (hn : 0 < n) (i : Fin m) :
    (∑ w : Toss n m, ((3 - (ends w i).card : ℕ) : ℝ)) / Fintype.card (Toss n m) ≤
      1 / (n:ℝ) + 1 / n + 1 / n := by
  calc
    _ ≤ (∑ w : Toss n m, ((if w i 0 = w i 1 then (1 : ℝ) else 0) +
        (if w i 0 = w i 2 then 1 else 0) + (if w i 1 = w i 2 then 1 else 0))) /
        Fintype.card (Toss n m) :=
      div_le_div_of_nonneg_right (sum_le_sum fun w _ => row_cost_le w i) (by positivity)
    _ = pr (fun w : Toss n m => w i 0 = w i 1) +
        pr (fun w : Toss n m => w i 0 = w i 2) +
        pr (fun w : Toss n m => w i 1 = w i 2) := by
      simp only [sum_add_distrib, add_div, pr_eq_sum]
    _ ≤ _ := add_le_add (add_le_add (pr_toss_pair_eq_le hn i (by decide))
        (pr_toss_pair_eq_le hn i (by decide))) (pr_toss_pair_eq_le hn i (by decide))

theorem repairCost_expect_le (hn : 0 < n) :
    (∑ w : Toss n m, (repairCost w : ℝ)) / Fintype.card (Toss n m) ≤ 3 * m / (n:ℝ) := by
  simp only [repairCost, Nat.cast_sum]
  rw [sum_comm, Finset.sum_div]
  refine (sum_le_sum fun i _ => row_cost_expect_le hn i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem pr_repairCost_le (hn : 0 < n) {t : ℕ} (ht : 0 < t) :
    pr (fun w : Toss n m => t ≤ repairCost w) ≤ (3 * m / (n:ℝ)) / t := by
  have ht' : 0 < (t : ℝ) := by positivity
  refine le_trans ?_ (div_le_div_of_nonneg_right (repairCost_expect_le (m := m) hn) ht'.le)
  simpa only [Nat.cast_le] using
    pr_markov (fun w : Toss n m => (repairCost w : ℝ)) (fun _ => by positivity) ht'

end Quantum3SAT
