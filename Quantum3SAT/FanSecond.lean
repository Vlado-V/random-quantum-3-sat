/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanSecondPair

/-!
# Second factorial moment for fans

We bound the contribution of further fans relative to a fixed first fan.
Sorting by the number of fresh rows distinguishes the intersecting cases
from disjoint pairs. The estimate remains uniform up to the full horizon.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT

namespace FanCount

variable {n m : ℕ} {S : Finset (Fin m)}

def others (S : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  ((univ : Finset (Fin m)).powersetCard 3).erase S

theorem mem_others {T : Finset (Fin m)} : T ∈ others S ↔ T ≠ S ∧ T.card = 3 := by
  simp [others]

theorem fresh_range (hS : S.card = 3) {T : Finset (Fin m)} (hT : T ∈ others S) :
    (T \ S).card ∈ ({1,2,3} : Finset ℕ) := by
  obtain ⟨hne,hT'⟩ := mem_others.mp hT
  have hpos : 0 < (T \ S).card := by
    rw [card_pos, sdiff_nonempty]
    exact fun h => hne (eq_of_subset_of_card_le h (by omega))
  have hle := card_sdiff_add_card_inter T S
  simp only [mem_insert, mem_singleton]
  omega

theorem fresh_card_le (hS : S.card = 3) (t : ℕ) :
    ((others S).filter fun T => (T \ S).card = t).card ≤ 8 * m^t := by
  let A := (univ : Finset (Fin m)).powersetCard t ×ˢ S.powerset
  have ha : A.card ≤ 8 * m^t := by
    unfold A
    rw [card_product, card_powersetCard, card_univ, Fintype.card_fin,
      card_powerset, hS, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_pow m t)
  refine le_trans (card_le_card_of_injOn (fun T => (T \ S,T ∩ S)) ?_ ?_) ha
  · intro T hT
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hT).2⟩,
      mem_powerset.mpr inter_subset_right⟩
  · intro T _ U _ h
    have he := congrArg (fun a : Finset (Fin m) × Finset (Fin m) => a.1 ∪ a.2) h
    exact (sdiff_union_inter T S).symm.trans (he.trans (sdiff_union_inter U S))

theorem cost_sum_le (hn : 4 ≤ n) :
    (∑ t ∈ ({1,2,3} : Finset ℕ), 8 * (2*(n:ℝ))^t * pairCost n t) ≤ 1000000 / (n:ℝ) := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith
  calc
    _ = (1152 / (n:ℝ) + (55296 / (n:ℝ)^2 + 884736 / (n:ℝ))) := by
      norm_num [pairCost]
      field_simp
      ring
    _ ≤ _ := by
      field_simp
      linarith

theorem cost_all_le (hn : 4 ≤ n) (hm : m ≤ horizon n) (hS : S.card = 3) :
    (∑ T ∈ others S, pairCost n (T \ S).card) ≤ 1000000 / (n:ℝ) := by
  have hm' : (m:ℝ) ≤ 2 * (n:ℝ) := by
    unfold horizon at hm
    exact_mod_cast (show m ≤ 2*n by omega)
  rw [← sum_fiberwise_of_maps_to (g := fun T => (T \ S).card) (s := others S)
    (t := ({1,2,3} : Finset ℕ)) (fun _ h => fresh_range hS h)]
  refine le_trans (sum_le_sum fun t _ => ?_) (cost_sum_le hn)
  calc
    _ = ∑ _T ∈ (others S).filter (fun T => (T \ S).card = t), pairCost n t := by
      exact sum_congr rfl fun _ h => congrArg _ (mem_filter.mp h).2
    _ ≤ 8 * (2*(n:ℝ))^t * pairCost n t := by
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (pairCost_nonneg _ _)
      exact le_trans (by exact_mod_cast fresh_card_le hS t : _ ≤ 8 * (m:ℝ)^t)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm' _) (by norm_num))

end FanCount
open FanCount

/-- Joint probabilities summed over all possible second witnesses. -/
theorem fanOn_inter_sum_le {n m : ℕ} (hn : 4 ≤ n) (hm : m ≤ horizon n)
    {S : Finset (Fin m)} (hS : S.card = 3) :
    (∑ T ∈ ((univ : Finset (Fin m)).powersetCard 3).erase S,
      pr (fun w : Fin m → Triple n => FanOn w S ∧ FanOn w T)) ≤
      pr (fun w : Fin m → Triple n => FanOn w S) * (1000000 / (n:ℝ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost_all_le hn hm hS) (pr_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun T hT => pr_inter_le hn S (mem_others.mp hT).2

end Quantum3SAT
