/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorCoreRows

/-!
# Uniform right-hand sides in a core with positive excess

An assignment on the surviving bins fixes every right-hand side on the
surviving rows. The probability of consistency is at most the number of
such assignments divided by the number of local right-hand sides.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT

variable {n m : ℕ}

theorem xorSolvable_prob_ratio (w : Toss n m) :
    pr (xorSolvable w) ≤ (2:ℝ)^(coreN w) / (2:ℝ)^(coreM w) := by
  let X := ↥(coreBins w) → ZMod 2
  let rhs (x : X) (i : Fin m) : ZMod 2 :=
    if hi : i ∈ coreRows w then ∑ j, x ⟨w i j, mem_coreBins_of_row hi j⟩ else 0
  let E (x : X) (b : Fin m → ZMod 2) := ∀ i ∈ coreRows w, b i = rhs x i
  have he (x : X) : pr (E x) = (1 / 2 : ℝ) ^ coreM w := by
    rw [show pr (E x) = _ from pr_all_mem (coreRows w) (fun i y => y = rhs x i)]
    simp only [pr_eq_value, ZMod.card, prod_const, coreM, Nat.cast_ofNat]
  calc
    pr (xorSolvable w) ≤ pr (fun b => ∃ x, E x b) := by
      apply pr_mono
      rintro b ⟨z,hz⟩
      refine ⟨fun v => z v.val, fun i hi => ?_⟩
      simp only [rhs, dite_eq_left hi, hz]
    _ ≤ ∑ x, pr (E x) := pr_exists_le E
    _ = _ := by
      simp only [he, sum_const, card_univ, X, Fintype.card_fun, ZMod.card,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, coreN, one_mul, inv_pow,
        div_eq_mul_inv]

theorem pr_xorSolvable_le (w : Toss n m) (d : ℕ) (h : coreN w + d ≤ coreM w) :
    pr (xorSolvable w) ≤ (1 / 2 : ℝ) ^ d := by
  refine (xorSolvable_prob_ratio w).trans ?_
  have hp : (2:ℝ)^(coreN w + d) ≤ (2:ℝ)^coreM w :=
    pow_le_pow_right₀ (by norm_num) h
  refine le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hp) ?_
  rw [pow_add, div_mul_eq_div_div, div_self (by positivity), one_div, one_div, inv_pow]

theorem xorSolvable_prob_gap (w : Toss n m) {k : ℕ} (h : coreN w + k ≤ coreM w) :
    pr (fun b : Fin m → ZMod 2 => xorSolvable w b) ≤ 1 / (2:ℝ)^k := by
  simpa only [one_div, inv_pow] using pr_xorSolvable_le w k h

theorem xorSolvable_prob_le (w : Toss n m) :
    pr (fun b : Fin m → ZMod 2 => xorSolvable w b) ≤ 1 / (2:ℝ)^(coreM w - coreN w) := by
  by_cases h : coreN w ≤ coreM w
  · exact xorSolvable_prob_gap w (by omega)
  · rw [Nat.sub_eq_zero_of_le (by omega : coreM w ≤ coreN w), pow_zero, div_one]
    exact pr_le_one _

end Quantum3SAT
