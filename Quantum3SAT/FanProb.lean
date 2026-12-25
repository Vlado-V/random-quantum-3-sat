/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanProbMoment
public import Quantum3SAT.FanRate
public import Quantum3SAT.FanSecond

/-! # The leading exceptional probability

A fan has three distinct supports through a common pair of sites. The
expected number of these witnesses is `18 * (m/n)^3 / n` to second order.
Overlaps contribute only a second-order error, as do obstructions with at
least four clauses. The bounds are uniform through the sparsity horizon.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {n m : ℕ}

/-- Use the exact first moment for each sampling law. -/
theorem fanMean_error (s : Sampling) (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    |fanMean s n m - 18 * ((m:ℝ)/n)^3/n| ≤ 100000 / (n:ℝ)^2 := by
  cases s with
  | iid =>
    rw [fanMean_iid (by omega)]
    exact fan_rate_iid hn hm
  | distinct =>
    rw [fanMean_distinct (hm.trans (horizon_le_triples (by omega)))]
    exact fan_rate_distinct hn hm

/-- Sum the intersection bound first over the second fan, then over the first.
For the second moment only, condition on distinctness at a cost of at most two. -/
theorem fanPairs_le (s : Sampling) (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    fanPairs s n m ≤ 400000000 / (n:ℝ)^2 := by
  have hpair : fanPairs .iid n m ≤ fanMean .iid n m * (1000000 / (n:ℝ)) := by
    unfold fanPairs fanMean
    rw [sum_mul]
    exact sum_le_sum fun S hS => fanOn_inter_sum_le (by omega) hm (mem_powersetCard.mp hS).2
  have hmean : fanMean .iid n m ≤ 200 / (n:ℝ) := by
    rw [fanMean_iid (by omega)]
    exact fan_mean_iid_le hn hm
  calc
    _ ≤ 2 * fanPairs .iid n m := fanPairs_le_twice s hn hm
    _ ≤ 2 * (fanMean .iid n m * (1000000 / (n:ℝ))) := by gcongr
    _ ≤ 2 * ((200 / (n:ℝ)) * (1000000 / (n:ℝ))) := by gcongr
    _ = _ := by ring

/-- A finite bound with the density evaluated at the actual clause count. -/
theorem sampleProb_fan_error (s : Sampling) (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    |sampleProb s (Fan (n := n) (m := m)) - 18 * ((m:ℝ)/n)^3/n| ≤ 500000000 / (n:ℝ)^2 := by
  refine (abs_sub_le _ (fanMean s n m) _).trans ?_
  refine (add_le_add ((fan_error_le_pairs s n m).trans (fanPairs_le s hn hm))
    (fanMean_error s hn hm)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- Uniform two-sided estimate at all fixed densities up to and including `5/4`. -/
theorem sampleProb_fan_floor (s : Sampling) (hn : 1000 ≤ n) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1.25) :
    |sampleProb s (Fan (n := n) (m := ⌊ρ * n⌋₊)) - 18 * ρ^3/n| ≤ 500000000 / (n:ℝ)^2 := by
  have hm := fan_floor_le_horizon n hρ'
  refine (abs_sub_le _ (fanMean s n ⌊ρ * n⌋₊) _).trans ?_
  refine (add_le_add ((fan_error_le_pairs s n _).trans (fanPairs_le s hn hm))
    ((abs_sub_le _ (18 * ((⌊ρ * n⌋₊ : ℝ) / n)^3 / n) _).trans
      (add_le_add (fanMean_error s hn hm) (fan_rate_floor hn hρ hρ')))).trans ?_
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

end Quantum3SAT
