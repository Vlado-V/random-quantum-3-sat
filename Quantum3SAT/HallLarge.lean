/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HallLargeCoeff
public import Quantum3SAT.HallLargeExp
public import Quantum3SAT.AllocTiltBounds

/-! # Summand bound for Hall obstructions larger than a quarter of the rows -/

@[expose] public section
open Real
namespace Quantum3SAT
namespace HallLarge

/-- On the large-set range the exponential part, excluding the extra bins,
is at most one. -/
lemma bulk {M l D : ℕ} {z u : ℝ} (hd : 10 ≤ D) (hℓ : l < M)
    (hu : 0 < u) (hu' : u ≤ 0.75) (he : u = 1 - (l:ℝ)/M)
    (hz : 2.14 ≤ z) (hz' : z ≤ 2.16) :
    exp ((l:ℝ) * log ((l:ℝ)/M) + ((M:ℝ)-l) * log u) *
      (z/u)^(3*(M-l)) * (truncTwo D u / truncTwo D z)^(M-l) *
      exp (((l-1:ℕ):ℝ) * u) ≤ 1 := by
  have hm : (0:ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt hℓ
  have hz₀ : 0 < z := by linarith
  have hp := trunc_pos (D := D) (by omega) hu
  have hq := trunc_pos (D := D) (by omega) hz₀
  have hc := exponent_le_zero (by omega) hu hu' hz₀ (truncTwo_cube_le hd hz hz')
  rw [show 1-u = (l:ℝ)/M by rw [he]; ring] at hc
  have hm1 : (M:ℝ) * ((l:ℝ)/M) = l := by field_simp
  have hmu : (M:ℝ) * u = (M:ℝ) - l := by rw [he, mul_sub, hm1, mul_one]
  have hl : (↑(l-1:ℕ):ℝ) ≤ l := by exact_mod_cast Nat.sub_le l 1
  apply (log_nonpos_iff (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp, log_exp,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hℓ.le]
  linarith only [mul_le_mul_of_nonneg_left hc hm.le, mul_le_mul_of_nonneg_right hl hu.le,
    congrArg (· * log ((l:ℝ)/M)) hm1, congrArg (· * log u) hmu,
    congrArg (· * log (z/u)) hmu, congrArg (· * log (truncTwo D u / truncTwo D z)) hmu,
    congrArg (· * u) hm1]

end HallLarge
open HallLarge

/-- Every excess bin saves a factor of two after the second tilt. -/
theorem hallTerm_large {M N l : ℕ} {z : ℝ} (hm : 20 ≤ M) (hmn : M ≤ N)
    (hℓ : l < M) (ht : M < 4*l) (hz : 2.14 ≤ z) (hz' : z ≤ 2.16) :
    hallTerm M N l z (1 - (l:ℝ) / M) ≤
      ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2 * ((M:ℝ)+1) * (1/2:ℝ)^(N-M) := by
  let u := 1 - (l:ℝ)/M
  let D := 3*M+2
  let A := ((N:ℝ) * (D:ℝ) + 1)^2
  let B := exp ((l:ℝ) * log ((l:ℝ)/M) + ((M:ℝ)-l) * log u)
  have hM : (0:ℝ) < M := by exact_mod_cast Nat.zero_lt_of_lt hℓ
  have hd : 10 ≤ D := by unfold D; omega
  have hl : 0 < l := by omega
  have hz₀ : 0 < z := by linarith
  have hu : 0 < u := sub_pos.mpr ((div_lt_one hM).mpr (by exact_mod_cast hℓ))
  have hu' : u ≤ 0.75 := by
    have ht' : (M:ℝ) < 4*l := by exact_mod_cast ht
    unfold u
    field_simp
    linarith
  have hp := trunc_pos (D := D) (by omega) hu
  have hq := trunc_pos (D := D) (by omega) hz₀
  have hc := coefficient (show 0 ≤ A by unfold A; positivity) hmn hl hℓ hu rfl
  have he := trunc_half (by omega) hu hu' (truncTwo_five_le hd hz)
  have hs : (u⁻¹ * (truncTwo D u / truncTwo D z))^(N-M+1) ≤ (1/2:ℝ)^(N-M) :=
    (pow_le_pow_left₀ (by positivity) he _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hb := bulk hd hℓ hu hu' rfl hz hz'
  change hallTerm M N l z u ≤ A * ((M:ℝ)+1) * (1/2:ℝ)^(N-M)
  calc
    _ ≤ A * ((M:ℝ)+1) * B * u⁻¹^(N-M+1) *
        (z/u)^(3*(M-l)) * (truncTwo D u / truncTwo D z)^(N-l+1) *
        exp (((l-1:ℕ):ℝ) * u) := by
      unfold hallTerm
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (by positivity))
        (pow_nonneg (div_nonneg hp.le hq.le) _)) (by positivity)
    _ = A * ((M:ℝ)+1) * ((u⁻¹ * (truncTwo D u / truncTwo D z))^(N-M+1) *
        (B * (z/u)^(3*(M-l)) * (truncTwo D u / truncTwo D z)^(M-l) *
          exp (((l-1:ℕ):ℝ) * u))) := by
      rw [show N-l+1 = (N-M+1) + (M-l) by omega, pow_add, mul_pow]
      ring
    _ ≤ A * ((M:ℝ)+1) * ((1/2:ℝ)^(N-M) * 1) := by
      have hB : 0 < B := exp_pos _
      exact mul_le_mul_of_nonneg_left (mul_le_mul hs hb (by positivity) (by positivity))
        (by unfold A; positivity)
    _ = _ := by rw [mul_one]

end Quantum3SAT
