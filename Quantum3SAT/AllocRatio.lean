/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocDefs

/-!
# Dividing the split count by the constrained count

The two row classes have `p` and `q` slots. In the numerator their exponential
generating functions are evaluated at `z` and `y`, while the denominator uses
`z` throughout. The quotient of the factorials leaves the inverse binomial
coefficient.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT.Allocation

private theorem ratio_arith {L R C z y F G E D A B K : ℝ} {p q s t : ℕ}
    (hR : 0 ≤ R) (hz : 0 < z) (hy : 0 < y) (hF : 0 < F)
    (hD : 0 < D) (hA : 0 < A) (hB : 0 < B) (hK : 0 < K)
    (hleft : L * z^p / A ≤ F^s)
    (hright : R * y^q / B ≤ G^t * E)
    (hden : F^(s+t) ≤ D * (C * z^(p+q) / (K*A*B))) :
    L * R / C ≤ D / K * (z/y)^q * (G/F)^t * E := by
  have hl : L ≤ F^s * A / z^p := by
    rwa [le_div_iff₀ (by positivity), ← div_le_iff₀ hA]
  have hr : R ≤ G^t * E * B / y^q := by
    rwa [le_div_iff₀ (by positivity), ← div_le_iff₀ hB]
  have hc : F^(s+t) * (K*A*B) / (D * z^(p+q)) ≤ C := by
    rw [div_le_iff₀ (by positivity), mul_left_comm C, ← le_div_iff₀ (by positivity : 0 < K*A*B),
      mul_div_assoc D]
    exact hden
  calc
    _ ≤ (F^s * A / z^p) * (G^t * E * B / y^q) /
        (F^(s+t) * (K*A*B) / (D * z^(p+q))) :=
      div_le_div₀ (mul_nonneg (by positivity) (hR.trans hr))
        (mul_le_mul hl hr hR (by positivity)) (by positivity) hc
    _ = _ := by
      rw [pow_add, pow_add, div_pow, div_pow]
      field_simp

/-- Bound for one designated pair of sets of rows and bins. -/
noncomputable def pairBound (M N l : ℕ) (z y : ℝ) : ℝ :=
  ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2 / (3*M).choose (3*l) *
    (z/y)^(3*(M-l)) * (truncTwo (3*M+2) y / truncTwo (3*M+2) z)^(N-l+1) *
    Real.exp (((l-1:ℕ):ℝ) * y)

theorem pairBound_choose (M N l : ℕ) (z y : ℝ) :
    (M.choose l : ℝ) * N.choose (l-1) * pairBound M N l z y = hallTerm M N l z y := by
  unfold hallTerm pairBound
  simp only [div_eq_mul_inv]
  ac_rfl

theorem ratio_le_pairBound {M N l : ℕ} {L R C z y : ℝ}
    (hl : 1 ≤ l) (hlM : l ≤ M) (hMN : M ≤ N)
    (hR : 0 ≤ R) (hz : 0 < z) (hy : 0 < y) (hF : 0 < truncTwo (3*M+2) z)
    (hleft : L * z^(3*l) / (3*l).factorial ≤ truncTwo (3*M+2) z ^ (l-1))
    (hright : R * y^(3*(M-l)) / (3*(M-l)).factorial ≤
      truncTwo (3*M+2) y ^ (N-l+1) * Real.exp (((l-1 : ℕ) : ℝ) * y))
    (hden : truncTwo (3*M+2) z ^ N ≤ ((N : ℝ) * ((3*M+2 : ℕ) : ℝ) + 1)^2 *
      (C * z^(3*M) / (3*M).factorial)) :
    L * R / C ≤ pairBound M N l z y := by
  have hl' : 3*l ≤ 3*M := by omega
  have hfact :
      (((3*M).choose (3*l) : ℝ) * (3*l).factorial * (3*(M-l)).factorial) =
        (3*M).factorial := by
    rw [Nat.mul_sub]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hl'
  refine ratio_arith hR hz hy hF (by positivity)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (Nat.choose_pos hl')) hleft hright ?_
  rw [hfact, show 3*l + 3*(M-l) = 3*M by omega, show l-1 + (N-l+1) = N by omega]
  exact hden

end Quantum3SAT.Allocation
