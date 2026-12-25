/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.MixtureDistinctProduct
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Uniform cost of conditioning on distinct supports

The worst allowed alphabet is the set of pairs. An elementary exponential
bound keeps the probability of a collision-free list above a fixed constant
for every allowed length.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

namespace MixtureBound
variable {n m : ℕ}

theorem pairs_twice (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  simpa [Nat.descFactorial_succ, Nat.factorial_succ, mul_comm] using
    (Nat.descFactorial_eq_factorial_mul_choose n 2).symm

theorem size_bounds (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    2 * m ≤ n.choose 2 ∧ m * (m - 1) ≤ 4 * n.choose 2 := by
  have h : 4 * m ≤ 5 * n := by unfold horizon at hm; omega
  have hs := Nat.pow_le_pow_left h 2
  have he := pairs_twice n
  have he' : n * (n - 1) + n = n ^ 2 := by
    rw [← Nat.mul_succ, show (n - 1).succ = n by omega, sq]
  have hn' := Nat.mul_le_mul_left n hn
  constructor <;> nlinarith [Nat.mul_le_mul_left m (Nat.sub_le m 1)]

theorem two_exp {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm (1 - x)]
  calc
    _ ≤ (2 * x + 1) * (1 - x) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith)

theorem lower_product {B : ℕ} (hB : 0 < B) (hm : 2 * m ≤ B)
    (hm' : m * (m - 1) ≤ 4 * B) :
    1 / 100 ≤ ∏ j ∈ range m, (1 - (j : ℝ) / B) := by
  have hp : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hexp : 1 / 100 ≤ Real.exp (-4) := by
    rw [one_div, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    have hx := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4
    rw [← Real.exp_nat_mul] at hx
    norm_num at hx
    linarith
  calc
    _ ≤ Real.exp (-4) := hexp
    _ ≤ Real.exp (∑ j ∈ range m, -(2 * ((j : ℝ) / B))) := by
      rw [Real.exp_le_exp, sum_neg_distrib, ← Finset.mul_sum, ← sum_div,
        ← mul_div_assoc, neg_le_neg_iff, div_le_iff₀ hp, mul_comm 2, ← Nat.cast_sum]
      exact_mod_cast (sum_range_id_mul_two m).le.trans hm'
    _ = ∏ j ∈ range m, Real.exp (-(2 * ((j : ℝ) / B))) := Real.exp_sum _ _
    _ ≤ _ := by
      refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun j hj => ?_
      apply two_exp (by positivity)
      rw [div_le_div_iff₀ hp (by norm_num : (0 : ℝ) < 2), one_mul]
      have : j * 2 ≤ B := by have := mem_range.mp hj; omega
      exact_mod_cast this

theorem sized_card (n k : ℕ) : Fintype.card (SizedEdge n k) = n.choose k := by
  unfold SizedEdge
  rw [Fintype.card_finset_len, Fintype.card_fin]

theorem sized_nonempty {d : Fin m → ℕ} (hn : 1000 ≤ n)
    (hd : ∀ i, 2 ≤ d i ∧ d i ≤ 3) : Nonempty (Mixture n d) := by
  have h : ∀ i, Nonempty (SizedEdge n (d i)) := by
    intro i
    rw [← Fintype.card_pos_iff, sized_card]
    exact Nat.choose_pos ((hd i).2.trans (by omega))
  exact ⟨fun i => Classical.choice (h i)⟩

end MixtureBound
open MixtureBound
variable {n m : ℕ} {d : Fin m → ℕ}

/-- A mixture is at least as likely to have no repeats as sampling only pairs. -/
theorem pr_mixture_distinct_product (hn : 1000 ≤ n) (hm : m ≤ horizon n)
    (hd : ∀ i, 2 ≤ d i ∧ d i ≤ 3) :
    (∏ j ∈ range m, (1 - (j : ℝ) / n.choose 2)) ≤
      pr (fun w : Mixture n d => Function.Injective (mixSupports w)) := by
  have h : ∀ i, n.choose 2 ≤ Fintype.card (SizedEdge n (d i)) := by
    intro i
    rw [sized_card]
    obtain ⟨h₁,h₂⟩ := hd i
    rcases (show d i = 2 ∨ d i = 3 by omega) with e|e
    · exact e ▸ le_rfl
    · rw [e]
      exact Nat.choose_le_succ_of_lt_half_left (by omega)
  have hI : Fintype.card (Fin m) ≤ n.choose 2 := by
    rw [Fintype.card_fin]
    have := (size_bounds hn hm).1
    omega
  simpa only [Fintype.card_fin] using
    (prob_product (fun (i : Fin m) (a : SizedEdge n (d i)) => a.val)
      (fun _ => Subtype.val_injective) (Nat.choose_pos (by omega)) h hI)

theorem pr_mixture_distinct (hn : 1000 ≤ n) (hm : m ≤ horizon n)
    (hd : ∀ i, 2 ≤ d i ∧ d i ≤ 3) :
    1 / 100 ≤ pr (fun w : Mixture n d => Function.Injective (mixSupports w)) := by
  obtain ⟨h₁,h₂⟩ := size_bounds hn hm
  exact (lower_product (Nat.choose_pos (by omega)) h₁ h₂).trans
    (pr_mixture_distinct_product hn hm hd)

end
end Quantum3SAT
