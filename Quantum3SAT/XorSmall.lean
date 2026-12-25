/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorSmallCount
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A summable estimate for small binary dependences

Squaring the bound avoids fractional exponents. The inequality
`2 * t ≤ 3 * l` then allows all factors to be combined into one
power of degree `l`.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
namespace XorSmall

theorem choose_bound {d m : ℕ} (hd : d ≤ m) :
    (m.choose d : ℝ) ≤ (3 * (m:ℝ) / d)^d := by
  calc
    _ ≤ ∑ j ∈ range (d+1), (m.choose j : ℝ) :=
      single_le_sum (f := fun j => (m.choose j : ℝ)) (fun _ _ => by positivity)
        (mem_range.mpr (Nat.lt_succ_self d))
    _ ≤ (Real.exp 1 / d * m)^d := Real.sum_choose_le_exp_pow hd
    _ ≤ (3 / (d:ℝ) * m)^d := by gcongr; exact Real.exp_one_lt_three.le
    _ = _ := by rw [div_mul_eq_mul_div]

theorem square_base {l t M N : ℝ} (hl : 0 < l) (ht : 0 < t) (hM : 0 < M)
    (hMN : M ≤ N) (htl : 2*t ≤ 3*l) :
    (3*M/l)^2 * (3*N/t)^3 * (3*t/N)^6 ≤ 1000^2 * (l/M) := by
  have hN := hM.trans_le hMN
  have hr : t/N ≤ (3*l/2)/M :=
    div_le_div₀ (by positivity) (by linarith) hM hMN
  calc
    _ = 3^11 * (M/l)^2 * (t/N)^3 := by field_simp
    _ ≤ 3^11 * (M/l)^2 * ((3*l/2)/M)^3 := by gcongr
    _ = 3^11 * (3/2)^3 * (l/M) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem scale_bound {l t M N : ℕ} (hl : 0 < l) (ht : 0 < t)
    (hlM : l ≤ M) (htN : t ≤ N) (hMN : M ≤ N) (htl : 2*t ≤ 3*l) :
    (M.choose l : ℝ) * N.choose t * (3 * (t:ℝ) / N)^(3*l) ≤
      (1000 * Real.sqrt ((l:ℝ)/M))^l := by
  have hl' : (0:ℝ) < l := by positivity
  have ht' : (0:ℝ) < t := by positivity
  have hM : (0:ℝ) < M := by exact_mod_cast hl.trans_le hlM
  have hone : 1 ≤ 3 * (N:ℝ) / t := by
    rw [one_le_div ht']
    linarith [show (t:ℝ) ≤ N by exact_mod_cast htN]
  have hb := square_base hl' ht' hM (by exact_mod_cast hMN : (M:ℝ) ≤ N)
    (by exact_mod_cast htl)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (choose_bound hlM) (choose_bound htN) (by positivity) (by positivity))
    (by positivity)) ?_
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ = ((3 * (M:ℝ) / l)^2)^l * (3 * (N:ℝ) / t)^(2*t) * ((3 * (t:ℝ) / N)^6)^l := by
      rw [mul_pow, mul_pow]
      simp only [← pow_mul, Nat.mul_comm l 2, Nat.mul_comm t 2,
        show 3*l*2 = 6*l by omega]
    _ ≤ ((3 * (M:ℝ) / l)^2)^l * (3 * (N:ℝ) / t)^(3*l) * ((3 * (t:ℝ) / N)^6)^l :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone htl) (by positivity)) (by positivity)
    _ = ((3 * (M:ℝ)/l)^2 * (3 * (N:ℝ)/t)^3 * (3 * (t:ℝ)/N)^6)^l := by
      rw [mul_pow, mul_pow, pow_mul (3 * (N:ℝ)/t) 3]
    _ ≤ (1000^2 * ((l:ℝ)/M))^l := pow_le_pow_left₀ (by positivity) hb _
    _ = _ := by
      rw [← pow_mul, Nat.mul_comm l 2, pow_mul,
        mul_pow (1000 : ℝ) (Real.sqrt ((l:ℝ)/M)) 2, Real.sq_sqrt (by positivity)]

end XorSmall

/-- Small nonzero levels have both a geometric majorant and a bound
tending to zero at every fixed positive level. -/
theorem xorLevel_small {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] {M N l : ℕ}
    (hI : Fintype.card I = M) (hV : Fintype.card V = N)
    (hMN : M ≤ N) (hl : 1 ≤ l) (hsmall : 10^8*l ≤ M) :
    xorLevel (I := I) (V := V) l ≤ (1000 * Real.sqrt ((l:ℝ)/M))^l := by
  let t := 3*l/2
  have ht : 0 < t := by omega
  have htN : t ≤ N := by omega
  have h := XorSmall.level_le (l := l) (t := t) I V le_rfl (by omega)
  rw [hI, hV] at h
  exact h.trans (XorSmall.scale_bound hl ht (by omega) htN hMN (by omega))

end Quantum3SAT
