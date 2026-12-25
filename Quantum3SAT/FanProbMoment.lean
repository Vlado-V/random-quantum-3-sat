/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanProbBasic
public import Quantum3SAT.FanCount

/-! # First and second factorial moments of the fan count -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {n m : ℕ}

/-- Expected number of fans on a list of `m` triples. -/
noncomputable def fanMean (s : Sampling) (n m : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin m)).powersetCard 3,
    sampleProb s (fun w : Fin m → Triple n => FanOn w S)

/-- Expected number of ordered pairs of different fans. -/
noncomputable def fanPairs (s : Sampling) (n m : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin m)).powersetCard 3,
    ∑ T ∈ ((univ : Finset (Fin m)).powersetCard 3).erase S,
      sampleProb s (fun w : Fin m → Triple n => FanOn w S ∧ FanOn w T)

theorem fanMean_iid (hn : 3 ≤ n) (m : ℕ) :
    fanMean .iid n m =
      (m.choose 3 : ℝ) * ((n.choose 2 : ℝ) * (n-2).descFactorial 3 / (n.choose 3 : ℝ)^3) := by
  simp only [fanMean, sampleProb]
  rw [sum_congr rfl (fun S hS => pr_fanOn hn S (mem_powersetCard.mp hS).2)]
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem fanMean_distinct (hm : m ≤ Fintype.card (Triple n)) :
    fanMean .distinct n m =
      (m.choose 3 : ℝ) * ((n.choose 2 : ℝ) * (n-2).descFactorial 3 /
        ((n.choose 3).descFactorial 3 : ℝ)) := by
  simp only [fanMean, sampleProb]
  rw [sum_congr rfl (fun S hS => pr_fanOn_distinct hm S (mem_powersetCard.mp hS).2)]
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem fan_error_le_pairs (s : Sampling) (n m : ℕ) :
    |sampleProb s (Fan (n := n) (m := m)) - fanMean s n m| ≤ fanPairs s n m := by
  cases s with
  | iid => exact pr_bonferroni _ (fun S (w : Fin m → Triple n) => FanOn w S)
  | distinct => exact pr_bonferroni _ (fun S (w : Fin m ↪ Triple n) => FanOn w S)

theorem fanPairs_le_twice (s : Sampling) (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    fanPairs s n m ≤ 2 * fanPairs .iid n m := by
  unfold fanPairs
  rw [mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun _ _ => sampleProb_le_twice s hn hm _

end Quantum3SAT
