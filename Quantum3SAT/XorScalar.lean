/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorScalarAlgebra
public import Quantum3SAT.XorTaylor
public import Quantum3SAT.XorNegative

/-! # Uniform parity estimate for the large-row first moment -/

@[expose] public section
open Finset
namespace Quantum3SAT

/-- The parity probability is bounded by the binomial envelope and is
uniformly separated from one. The second estimate gives decay in the
difference between the number of bins and the number of rows. -/
theorem evenTilt_bounds {M N : ℕ} {z θ : ℝ}
    (hM : 10 ≤ M) (hMN : 9999999 * N ≤ 10000000 * M) (hN : M ≤ N)
    (hz : 2.14 ≤ z) (hz' : z ≤ 2.16) (ht : balancedTilt M N z)
    (hθ : 1 / 100000000 ≤ θ) (hθ' : θ ≤ 1) :
    0 ≤ evenTilt (3*M+2) z θ ∧ evenTilt (3*M+2) z θ ≤ xorR θ ∧
    evenTilt (3*M+2) z θ ≤ 1 - 1 / 1000000000 := by
  have hθ₀ : 0 ≤ θ := le_trans (by norm_num) hθ
  unfold evenTilt
  rcases le_total 0 (1 - 2*θ) with hu | hu
  · have hpoly := xor_taylor hM hMN hN hz hz' ht hu (by linarith only [hθ₀])
    refine ⟨?_, XorScalar.of_positive hθ hu hpoly⟩
    have hz₀ : 0 ≤ z := le_trans (by norm_num) hz
    have hnum : 0 ≤ truncTwo (3*M+2) (z * (1 - 2*θ)) :=
      sum_nonneg fun _ _ => div_nonneg (pow_nonneg (mul_nonneg hz₀ hu) _) (by positivity)
    have hden : 0 ≤ truncTwo (3*M+2) z :=
      le_trans (by norm_num) (truncTwo_five_le (by omega) hz)
    positivity
  · obtain ⟨hlo, hhi⟩ := truncTwo_negative (D := 3*M+2) (by omega)
      hz hz' (by linarith only [hθ']) hu
    exact ⟨by linarith only [hlo], XorScalar.of_negative hθ₀ hθ' hhi⟩

end Quantum3SAT
