/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorChooseDefs
public import Mathlib.Topology.Order.IntermediateValue

/-! # Choosing the two-color parameter

For a fraction `t` of marked rows, choose the color parameter so that
the two cubed weights are proportional to `t²` and `(1 - t)²`. The common
factor is the scalar envelope `xorR` used in the bin estimate. All identities
include the endpoint where every row is marked.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

/-- A polynomial equation for the desired tilt, with an explicit lower cutoff. -/
private theorem exists_xor_balance {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (ht : a ≤ t) (ht' : t ≤ 1) :
    ∃ θ : ℝ, a ≤ θ ∧ θ ≤ 1 ∧ (1-t)^2 * θ^3 = t^2 * (1-θ)^3 := by
  let F (x : ℝ) := (1-t)^2 * x^3 - t^2 * (1-x)^3
  have hc : Continuous F := by unfold F; fun_prop
  have h₀ : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have h₁ : 0 ≤ 1-a := by linarith
  have hleft : F a ≤ 0 := by
    refine sub_nonpos.mpr ?_
    calc
      _ ≤ (1-a)^2 * a^3 := by gcongr
      _ = a^2 * (1-a)^2 * a := by ring
      _ ≤ a^2 * (1-a)^2 * (1-a) := by gcongr; linarith
      _ = a^2 * (1-a)^3 := by ring
      _ ≤ t^2 * (1-a)^3 := by gcongr
  have hright : 0 ≤ F 1 := by simp [F, sq_nonneg]
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc (ha'.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    hc.continuousOn ⟨hleft, hright⟩
  exact ⟨θ, hθ.1, hθ.2, sub_eq_zero.mp he⟩

/-- Taking the nonnegative square roots of the balance equation recovers
the common factor without division by either color weight. -/
private theorem xor_cube_weights {θ t : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : (1-t)^2 * θ^3 = t^2 * (1-θ)^3) :
    θ^3 = t^2 * xorR θ ∧ (1-θ)^3 = (1-t)^2 * xorR θ := by
  let x := θ * Real.sqrt θ
  let y := (1-θ) * Real.sqrt (1-θ)
  have h₀ := sub_nonneg.mpr hθ'
  have h₁ := sub_nonneg.mpr ht'
  have hx : x^2 = θ^3 := by
    unfold x
    rw [mul_pow, Real.sq_sqrt hθ]
    ring
  have hy : y^2 = (1-θ)^3 := by
    unfold y
    rw [mul_pow, Real.sq_sqrt h₀]
    ring
  have hx' : 0 ≤ x := by unfold x; positivity
  have hy' : 0 ≤ y := by unfold y; positivity
  have hbal : (1-t) * x = t * y := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow (1-t) x, mul_pow t y, hx, hy]
  have hx₀ : x = t * (x+y) := by linarith
  have hy₀ : y = (1-t) * (x+y) := by linarith
  change θ^3 = t^2 * (x+y)^2 ∧ (1-θ)^3 = (1-t)^2 * (x+y)^2
  constructor
  · rw [← hx, ← mul_pow, ← hx₀]
  · rw [← hy, ← mul_pow, ← hy₀]

private theorem xor_weight_power {l M : ℕ} {t θ : ℝ} (hl : l ≤ M)
    (hw : θ^3 = t^2 * xorR θ ∧ (1-θ)^3 = (1-t)^2 * xorR θ) :
    θ^(3*l) * (1-θ)^(3*(M-l)) = (t^l * (1-t)^(M-l))^2 * xorR θ ^ M := by
  have hr : xorR θ ^ M = xorR θ ^ l * xorR θ ^ (M-l) := by
    rw [← pow_add, Nat.add_sub_of_le hl]
  rw [pow_mul, pow_mul, hw.1, hw.2, mul_pow, mul_pow, hr, mul_pow (t^l),
    ← pow_mul t, ← pow_mul (1-t), Nat.mul_comm 2 l, Nat.mul_comm 2 (M-l), pow_mul, pow_mul]
  ring

/-- For every large level, choose a tilt in the range of the scalar
estimate and extract the exact binomial-power factor. -/
theorem exists_xor_theta {l M : ℕ} (hM : 0 < M) (hl : l ≤ M) (hcut : M ≤ 100000000*l) :
    ∃ θ : ℝ, 1 / 100000000 ≤ θ ∧ θ ≤ 1 ∧ 0 < xorR θ ∧
      θ^(3*l) * (1-θ)^(3*(M-l)) =
        (((l:ℝ)/M)^l * (1-(l:ℝ)/M)^(M-l))^2 * xorR θ ^ M := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have ht : 1 / 100000000 ≤ (l:ℝ)/M := by
    rw [div_le_div_iff₀ (by norm_num) hM', one_mul, mul_comm]
    exact_mod_cast hcut
  have ht' : (l:ℝ)/M ≤ 1 := (div_le_one hM').mpr (by exact_mod_cast hl)
  obtain ⟨θ, hθ, hθ', hbal⟩ := exists_xor_balance (by norm_num) (by norm_num) ht ht'
  have hθp : 0 < θ := lt_of_lt_of_le (by norm_num) hθ
  refine ⟨θ, hθ, hθ', ?_, xor_weight_power hl
    (xor_cube_weights hθp.le hθ' (by positivity) ht' hbal)⟩
  have h₀ := sub_nonneg.mpr hθ'
  unfold xorR
  positivity

end Quantum3SAT
