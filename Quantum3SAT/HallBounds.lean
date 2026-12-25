/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HallSmall
public import Quantum3SAT.HallLarge
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Summing the first moment of Hall obstructions -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

/-- The loss from conditioning, including the target factor `M²`, grows polynomially. -/
private theorem hall_loss_le {M N : ℕ} (hm : 1 ≤ M) (hr : 9999*N ≤ 10000*M) :
    ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2 * ((M:ℝ)+1) * (M:ℝ)^2 ≤ 242 * (M:ℝ)^7 := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  calc
    _ ≤ 121 * (M:ℝ)^4 * (2*M) * (M:ℝ)^2 := by
      gcongr
      · exact hall_prefactor_le hm hr
      · linarith
    _ = _ := by ring

/-- The saving from the surplus of vertices dominates every polynomial loss. -/
private theorem hall_tail_le :
    ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, 9999*N ≤ 10000*M → M ≤ (N-M)^4 →
      ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2 * ((M:ℝ)+1) * (1/2:ℝ)^(N-M) ≤
        1 / (M:ℝ)^2 := by
  have ht : ∀ᶠ j : ℕ in atTop, 242 * ((j:ℝ)^28 * (1/2:ℝ)^j) ≤ 1 :=
    ((tendsto_pow_const_mul_const_pow_of_lt_one 28 (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).const_mul 242).eventually_le_const (by norm_num)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ht
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (J^4)] with M hm hJ' N hr hgap
  have hj := hJ (N-M) (le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) (hJ'.trans hgap))
  have hm' : (0:ℝ) < M := Nat.cast_pos.mpr hm
  have hpow : (M:ℝ)^7 ≤ (↑(N-M:ℕ):ℝ)^28 := by
    rw [show 28 = 4*7 by rfl, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hgap 7
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ((hall_loss_le hm hr).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))) (by positivity)).trans
      (by simpa only [mul_assoc] using hj)

/-- Uniform first-moment estimate over all eligible core sizes and tilts.
The cutoff excludes the bounded sizes already handled by switchings. -/
theorem hallTerm_sum_le_inv :
    ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, 9999*N ≤ 10000*M → M ≤ N → M ≤ (N-M)^4 →
      ∀ z : ℝ, 2.14 ≤ z → z ≤ 2.16 →
      (∑ l ∈ Ico 20 M, hallTerm M N l z (if 4*l ≤ M then z else 1 - (l:ℝ) / M)) ≤ 1 / (M:ℝ) := by
  filter_upwards [eventually_ge_atTop 20, hallTerm_small_le, hall_tail_le] with
      M hm hsmall htail N hr hmn hg z hz hz'
  have hmp : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
  calc
    _ ≤ #(Ico 20 M) • (1 / (M:ℝ)^2) := by
      apply sum_le_card_nsmul
      intro l h
      obtain ⟨hl, hℓ⟩ := mem_Ico.mp h
      split <;> rename_i hsize
      · exact hsmall N l hr hmn hl hsize z hz hz'
      · exact (hallTerm_large hm hmn hℓ (lt_of_not_ge hsize) hz hz').trans (htail N hr hg)
    _ ≤ (M:ℝ) * (1 / (M:ℝ)^2) := by
      rw [nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
    _ = 1 / (M:ℝ) := by rw [sq, ← mul_div_assoc, mul_div_mul_left _ _ hmp.ne']

/-- For any prescribed tolerance, the bound is uniform as the number of rows grows. -/
theorem hallTerm_sum_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, 9999*N ≤ 10000*M → M ≤ N → M ≤ (N-M)^4 →
      ∀ z : ℝ, 2.14 ≤ z → z ≤ 2.16 →
      (∑ l ∈ Ico 20 M, hallTerm M N l z (if 4*l ≤ M then z else 1 - (l:ℝ) / M)) ≤ ε := by
  filter_upwards [hallTerm_sum_le_inv, tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const hε]
    with M h hε' N hr hmn hg z hz hz'
  exact (h N hr hmn hg z hz hz').trans hε'

end Quantum3SAT
