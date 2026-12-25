/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HallBoundsBinomial
public import Quantum3SAT.XorChoose
public import Quantum3SAT.XorMoment
public import Quantum3SAT.XorScalar

/-! # Binary dependences among a positive fraction of the rows

The weight of the two colors at the balancing tilt is `W² * xorR θ ^ M`,
where `W` is the probability of one fixed pattern of marked rows. The binomial
estimate bounds the ratio from choosing rows and slots by `(M + 1)² * W²`.
The first `M` bin factors contribute at most `xorR θ ^ M`, leaving a uniform
geometric bound from the remaining `N - M` bins.
-/

@[expose] public section
namespace Quantum3SAT

/-- The mass at the binomial mean is at least the average mass, including
the endpoint where all rows are selected. -/
private lemma choose_inv_le_binomial {M l : ℕ} (hl : 0 < l) (hlM : l ≤ M) :
    (M.choose l : ℝ)⁻¹ ≤ ((M:ℝ)+1) * (((l:ℝ)/M)^l * (1-(l:ℝ)/M)^(M-l)) := by
  have hm : (0:ℝ) < M := by exact_mod_cast hl.trans_le hlM
  rcases hlM.eq_or_lt with rfl | hlt
  · simp [div_self hm.ne']
  have hp : (0:ℝ) < M.choose l := by exact_mod_cast Nat.choose_pos hlt.le
  have hu : 1 - (l:ℝ)/M = (↑(M-l : ℕ) : ℝ)/M := by
    rw [Nat.cast_sub hlt.le, sub_div, div_self hm.ne']
  rw [hu, div_pow, div_pow, ← mul_div_mul_comm, ← pow_add, Nat.add_sub_of_le hlt.le,
    inv_le_iff_one_le_mul₀ hp, ← mul_div_assoc, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), one_mul]
  exact (choose_entropy_pow hl hlt).trans_eq (by ring)

/-- Three copies of the row selection fit inside the choice of all colored slots. -/
private lemma choose_triple_ratio {M l : ℕ} (hlM : l ≤ M) {A : ℝ} (hA : 0 ≤ A) :
    A * M.choose l / (3*M).choose (3*l) ≤ A * ((M.choose l : ℝ)⁻¹)^2 := by
  have hp : (0:ℝ) < M.choose l := by exact_mod_cast Nat.choose_pos hlM
  calc
    _ ≤ A * M.choose l / (M.choose l:ℝ)^3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (choose_mono_triples hlM)
    _ = _ := by field_simp

/-- At the balancing tilt, the bound decays geometrically in the difference
between the numbers of bins and rows, up to an explicit polynomial factor. -/
theorem xorLevel_large {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] {M N l : ℕ} {z : ℝ}
    (hI : Fintype.card I = M) (hV : Fintype.card V = N) (hM : 10 ≤ M)
    (hMN : M ≤ N) (hNM : 9999999*N ≤ 10000000*M) (hl : l ≤ M)
    (hl' : M ≤ 100000000*l) (hz : 2.14 ≤ z) (hz' : z ≤ 2.16)
    (hmean : balancedTilt M N z) :
    xorLevel (I := I) (V := V) l ≤
      ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2 * ((M:ℝ)+1)^2 * (1 - 0.000000001)^(N-M) := by
  obtain ⟨θ, hθ, hθ', hR, hw⟩ := exists_xor_theta (by omega : 0 < M) hl hl'
  obtain ⟨hK, hKR, hKs⟩ := evenTilt_bounds hM hNM hMN hz hz' hmean hθ hθ'
  have hsave : evenTilt (3*M+2) z θ ≤ 1 - 0.000000001 := by
    convert hKs using 1
    norm_num
  have hpow : evenTilt (3*M+2) z θ ^ N ≤ xorR θ ^ M * (1 - 0.000000001)^(N-M) := by
    calc
      _ = evenTilt (3*M+2) z θ ^ M * evenTilt (3*M+2) z θ ^ (N-M) := by
        rw [← pow_add, Nat.add_sub_of_le hMN]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hK hKR _) (pow_le_pow_left₀ hK hsave _)
        (pow_nonneg hK _) (pow_nonneg hR.le _)
  let W := ((l:ℝ)/M)^l * (1-(l:ℝ)/M)^(M-l)
  let A := ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2
  have hA : 0 ≤ A := sq_nonneg _
  have hp : (0:ℝ) < M.choose l := by exact_mod_cast Nat.choose_pos hl
  have hb : (M.choose l : ℝ)⁻¹ ≤ ((M:ℝ)+1) * W := choose_inv_le_binomial (by omega) hl
  have hW : 0 < W := pos_of_mul_pos_right ((inv_pos.mpr hp).trans_le hb) (by positivity)
  have hmoment := xorLevel_le_evenRate hI hV (by omega) hMN hl hz hmean
    (le_trans (by norm_num) hθ) hθ'
  apply (mul_le_mul_iff_left₀ (show 0 < W^2 * xorR θ ^ M by positivity)).mp
  calc
    _ = xorLevel (I := I) (V := V) l * θ^(3*l) * (1-θ)^(3*(M-l)) := by
      rw [mul_assoc (xorLevel _), hw]
    _ ≤ evenRate M N l z θ := hmoment
    _ ≤ A * ((M.choose l : ℝ)⁻¹)^2 * (xorR θ ^ M * (1 - 0.000000001)^(N-M)) :=
      mul_le_mul (choose_triple_ratio hl hA) hpow (pow_nonneg hK _) (by positivity)
    _ ≤ A * (((M:ℝ)+1)*W)^2 * (xorR θ ^ M * (1 - 0.000000001)^(N-M)) := by
      gcongr
    _ = _ := by
      dsimp [A]
      ring

end Quantum3SAT
