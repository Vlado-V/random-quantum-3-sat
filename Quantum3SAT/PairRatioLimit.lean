/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairLocalDefs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! # The contribution of a fixed component size

Normalize by the same factor `(t-1)! / n^(t-1)` at every density. The
binomial part tends to a power of the density and the probability of avoiding
all `t` sites contributes the exponential factor.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {c : ℝ}

private theorem part_floor_shift (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ => ((⌊c*n⌋₊ - k : ℕ) : ℝ) / n) atTop (𝓝 c) := by
  have ht : Tendsto (fun n : ℕ => ⌊c*n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have h := ((tendsto_nat_floor_mul_div_atTop hc.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (k:ℝ))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop k)] with n hn
  simp only [Function.comp_apply, Nat.cast_sub hn, sub_div]

private theorem part_desc_limit (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ => (⌊c*n⌋₊.descFactorial k : ℝ) / (n:ℝ)^k)
      atTop (𝓝 (c^k)) := by
  have h := tendsto_finsetProd (range k) (fun i _ => part_floor_shift hc i)
  simp only [prod_div_distrib, prod_const, card_range] at h
  simpa only [Nat.descFactorial_eq_prod_range, Nat.cast_prod] using h

private theorem part_avoid_limit (hc : 0 < c) (t k : ℕ) :
    Tendsto (fun n : ℕ => (1 - (t:ℝ)/n)^(2*(⌊c*n⌋₊-k))) atTop
      (𝓝 (Real.exp (-2*c*t))) := by
  have hl : Tendsto (fun n : ℕ => (n:ℝ) * Real.log (1 - (t:ℝ)/n)) atTop (𝓝 (-(t:ℝ))) := by
    simpa only [Function.comp_def, neg_div, sub_eq_add_neg] using
      (Real.tendsto_mul_log_one_add_div_atTop (-(t:ℝ))).comp tendsto_natCast_atTop_atTop
  have hmul := ((part_floor_shift hc k).const_mul 2).mul hl
  rw [show 2 * c * -(t:ℝ) = -2*c*t by ring] at hmul
  refine ((Real.continuous_exp.tendsto _).comp hmul).congr' ?_
  filter_upwards [eventually_gt_atTop t] with n hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < 1 - (t:ℝ)/n := sub_pos.mpr ((div_lt_one hn').mpr (by exact_mod_cast hn))
  simp only [Function.comp_apply]
  rw [show 2 * (((⌊c*n⌋₊ - k : ℕ) : ℝ) / n) * (n * Real.log (1 - (t:ℝ)/n)) =
    ((2*(⌊c*n⌋₊-k) : ℕ) : ℝ) * Real.log (1 - (t:ℝ)/n) by
      push_cast
      field_simp,
    Real.exp_nat_mul, Real.exp_log hpos]

/-- Fixed-size limit of the normalized allocation weight. -/
theorem partWeight_scale_limit (hc : 0 < c) (t : ℕ) :
    Tendsto (fun n : ℕ => ((t-1).factorial : ℝ) * partWeight n ⌊c*n⌋₊ t / (n:ℝ)^(t-1))
      atTop (𝓝 (c^(t-1) * Real.exp (-2*c*t))) := by
  refine ((part_desc_limit hc (t-1)).mul (part_avoid_limit hc t (t-1))).congr ?_
  intro n
  rw [partWeight, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

end Quantum3SAT
