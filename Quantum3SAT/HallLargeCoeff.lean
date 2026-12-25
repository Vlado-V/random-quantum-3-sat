/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HallBoundsBinomial

/-! # The binomial factor for large Hall obstructions -/

@[expose] public section
open Real
namespace Quantum3SAT.HallLarge

variable {M N l : ℕ} {u : ℝ}

/-- Compare binomial coefficients one row at a time. Each extra bin costs
at most the reciprocal of the missing fraction, as does the shift by one. -/
lemma choose_extra (hmn : M ≤ N) (hl : 0 < l) (hℓ : l < M)
    (hu : 0 < u) (he : u = 1 - (l:ℝ)/M) :
    (N.choose (l-1) : ℝ) ≤ M.choose l * u⁻¹^(N-M+1) := by
  have hm : (0:ℝ) < M := by exact_mod_cast hl.trans hℓ
  have hc (n : ℕ) (hn : M ≤ n) : (n:ℝ)*u ≤ (n:ℝ) - (↑(l-1:ℕ) : ℝ) := by
    have hn' : (M:ℝ) ≤ n := by exact_mod_cast hn
    rw [he, Nat.cast_sub hl, Nat.cast_one]
    field_simp
    linarith only [hm, mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) l)]
  induction N, hmn using Nat.le_induction with
  | base =>
    have hmr : 0 < (M:ℝ) - (↑(l-1:ℕ) : ℝ) := by
      exact sub_pos.mpr (by exact_mod_cast show l-1 < M by omega)
    have hcr : (M.choose (l-1):ℝ) * ((M:ℝ) - (↑(l-1:ℕ) : ℝ)) = M.choose l * (l:ℝ) := by
      rw [← Nat.cast_sub (show l-1 ≤ M by omega)]
      exact_mod_cast (show M.choose (l-1) * (M-(l-1)) = M.choose l * l by
        simpa only [Nat.sub_add_cancel hl] using (Nat.choose_succ_right_eq M (l-1)).symm)
    rw [Nat.sub_self, zero_add, pow_one, ← div_eq_mul_inv, le_div_iff₀ hu]
    apply (mul_le_mul_iff_left₀ hmr).mp
    rw [mul_right_comm, hcr, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ.le) hu.le).trans (hc M le_rfl))
      (by positivity)
  | succ n hn ih =>
    have hn' : (0:ℝ) < (↑(n+1:ℕ) : ℝ) := by positivity
    have hstep : ((n+1).choose (l-1):ℝ) * u ≤ n.choose (l-1) := by
      apply (mul_le_mul_iff_left₀ hn').mp
      rw [mul_assoc, mul_comm u]
      refine (mul_le_mul_of_nonneg_left (hc (n+1) (by omega)) (by positivity)).trans_eq ?_
      rw [← Nat.cast_sub (show l-1 ≤ n+1 by omega)]
      exact_mod_cast (Nat.choose_mul_succ_eq n (l-1)).symm
    rw [show n+1-M+1 = (n-M+1)+1 by omega, pow_succ, ← mul_assoc,
      ← div_eq_mul_inv, le_div_iff₀ hu]
    exact hstep.trans ih

/-- The entropy bound absorbs the row count and the choice of occupied bins. -/
lemma coefficient {A : ℝ} (hA : 0 ≤ A) (hmn : M ≤ N) (hl : 0 < l) (hℓ : l < M)
    (hu : 0 < u) (he : u = 1 - (l:ℝ)/M) :
    A * M.choose l * N.choose (l-1) / (3*M).choose (3*l) ≤
      A * ((M:ℝ)+1) * exp ((l:ℝ) * log ((l:ℝ)/M) + ((M:ℝ)-l) * log u) *
        u⁻¹^(N-M+1) := by
  have hp : (0:ℝ) < M.choose l := by exact_mod_cast Nat.choose_pos hℓ.le
  have hb := choose_entropy_inv hl hℓ
  rw [← he] at hb
  calc
    _ ≤ A * M.choose l * (M.choose l * u⁻¹^(N-M+1)) / (M.choose l : ℝ)^3 := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (choose_mono_triples hℓ.le)
      exact mul_le_mul_of_nonneg_left (choose_extra hmn hl hℓ hu he) (by positivity)
    _ = A * (M.choose l : ℝ)⁻¹ * u⁻¹^(N-M+1) := by field_simp
    _ ≤ A * (((M:ℝ)+1) * exp ((l:ℝ) * log ((l:ℝ)/M) + ((M:ℝ)-l) * log u)) *
        u⁻¹^(N-M+1) := by gcongr
    _ = _ := by ring

end Quantum3SAT.HallLarge
