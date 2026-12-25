/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreTimeBounds

/-!
# The one-step correction for the peeling score

If `r` is the ratio of the next thinning radius to the current one then
`1 - r^3 = 1 / (2*m - h)`, while the relative change of the score parameter
is `1 - r^2`. The cubic identity below compares the latter with the reciprocal
of the actual (parity-dependent) pool size, with a quadratic error.
-/

@[expose] public section
namespace Quantum3SAT

variable {n m H h : ℕ} {B : ℝ}

private theorem relative_step {x d T r : ℝ} (hx : 0 < x) (hd : x ≤ d) (ht : x ≤ T)
    (hp : 0 ≤ 3*d - 2*T ∧ 3*d - 2*T ≤ 2) (hr : 0 ≤ r) (hc : 1 - r^3 = 1/d) :
    |1 - r^2| ≤ 1/x ∧ |1 - r^2 - 1/T| ≤ (1/x)^2 := by
  have hd₀ := lt_of_lt_of_le hx hd
  have ht₀ := lt_of_lt_of_le hx ht
  have hr₁ : r ≤ 1 := by
    apply (pow_le_pow_iff_left₀ hr zero_le_one (by decide : 3 ≠ 0)).mp
    rw [one_pow]
    linarith [one_div_pos.mpr hd₀]
  have h₂ : r^2 ≤ r := by nlinarith
  have h₃ : r^3 ≤ r^2 := by nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hr₁)]
  have h₄ : 1 - r^3 ≤ 1/x := hc.trans_le (one_div_le_one_div_of_le hx hd)
  have h₅ : (1-r)^2 ≤ (1/x)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hr₁) (by linarith) _
  have hpoly : 0 ≤ 1-r^2 - 2/(3*d) ∧ 1-r^2 - 2/(3*d) ≤ (1/x)^2 := by
    have he : 1 - r^2 - 2/(3*d) = ((1+2*r)/3) * (1-r)^2 := by
      rw [show 2 / (3*d) = 2/3 * (1/d) by ring, ← hc]
      ring
    rw [he]
    exact ⟨by positivity, (mul_le_of_le_one_left (sq_nonneg _) (by linarith)).trans h₅⟩
  have hpool : 0 ≤ 1/T - 2/(3*d) ∧ 1/T - 2/(3*d) ≤ (1/x)^2 := by
    have he : 1/T - 2/(3*d) = (3*d-2*T)/(3*d*T) := by field_simp
    rw [he]
    refine ⟨div_nonneg hp.1 (by positivity), le_trans ?_ (show 2/(3*x*x) ≤ (1/x)^2 by
      field_simp
      norm_num)⟩
    exact div_le_div₀ (by norm_num) hp.2 (by positivity) (by gcongr)
  rw [abs_le, abs_le]
  constructor
  · constructor <;> linarith [one_div_pos.mpr hx]
  · constructor <;> linarith [hpoly.1, hpoly.2, hpool.1, hpool.2]

private theorem Safe.pool_compare (hs : Safe n m h) :
    (n:ℝ) ≤ 2*m - h ∧
    0 ≤ 3*(2*(m:ℝ)-h) - 2*((3 * (m - h / 2) - 1 - h % 2 : ℕ) : ℝ) ∧
    3*(2*(m:ℝ)-h) - 2*((3 * (m - h / 2) - 1 - h % 2 : ℕ) : ℝ) ≤ 2 := by
  let T := 3 * (m - h / 2) - 1 - h % 2
  have hn := hs.1
  obtain ⟨hm, _, hh⟩ := hs.integer_bounds
  have h₁ : (n:ℝ) + h ≤ 2*m := by exact_mod_cast (by omega : n + h ≤ 2*m)
  have h₂ : 2*(T:ℝ) + 3*h ≤ 6*m := by
    exact_mod_cast (by unfold T; omega : 2*T + 3*h ≤ 6*m)
  have h₃ : 6*(m:ℝ) ≤ 2*T + 3*h + 2 := by
    exact_mod_cast (by unfold T; omega : 6*m ≤ 2*T + 3*h + 2)
  unfold T at h₂ h₃
  constructor
  · linarith
  · constructor <;> linarith

private theorem Safe.radius_cube_eq (hs : Safe n m h) :
    radius (density n m) (timeAt n h) ^ 3 = (2 * (m:ℝ) - h) / (2 * m) := by
  have hd : 0 < density n m := by linarith [hs.density_bounds.1]
  have ht : timeAt n h ≤ density n m := by linarith [hs.density_bounds.1, hs.time_bounds.2]
  rw [radius_cube hd ht]
  have hn : (0:ℝ) < n := by exact_mod_cast hs.n_pos
  have hm : (0:ℝ) < m := by linarith [hs.pool_compare.1, Nat.cast_nonneg (α := ℝ) h]
  unfold density timeAt
  field_simp

private theorem Safe.radius_ratio (hs : Safe n m (h+1)) (B : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ 1 - r ^ 3 = 1 / (2 * (m:ℝ) - h) ∧
      par B n m (h+1) - par B n m h = par B n m (h+1) * (1-r^2) := by
  have hs₀ := hs.mono (Nat.le_succ h)
  have hn : (0:ℝ) < n := by exact_mod_cast hs.n_pos
  have hd := lt_of_lt_of_le hn hs₀.pool_compare.1
  have hm : (0:ℝ) < m := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have ha : 0 < density n m := by linarith [hs.density_bounds.1]
  have hr : 0 < radius (density n m) (timeAt n h) := by linarith [hs₀.radius_bounds.1]
  have hs' : 0 < radius (density n m) (timeAt n (h+1)) := by linarith [hs.radius_bounds.1]
  refine ⟨radius (density n m) (timeAt n (h+1)) / radius (density n m) (timeAt n h),
    (div_pos hs' hr).le, ?_, ?_⟩
  · rw [div_pow, hs.radius_cube_eq, hs₀.radius_cube_eq, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  · unfold par lam
    field_simp

private theorem Safe.par_step_both (hs : Safe n m (h+1)) (hb : Param B) :
    |par B n m (h+1) - par B n m h| ≤ 100 / (n : ℝ) ∧
    |par B n m (h+1) - par B n m h - par B n m (h+1) /
      ((3 * (m - h / 2) - 1 - h % 2 : ℕ) : ℝ)| ≤ 1000 / (n : ℝ)^2 := by
  have hs₀ := hs.mono (Nat.le_succ h)
  have hn : (0:ℝ) < n := by exact_mod_cast hs.n_pos
  have ht : (n:ℝ) ≤ ((3 * (m - h / 2) - 1 - h % 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr hs₀.pool_bounds.1
  obtain ⟨r, hr, hc, he⟩ := hs.radius_ratio B
  obtain ⟨hd, hp⟩ := hs₀.pool_compare
  obtain ⟨h₁, h₂⟩ := relative_step hn hd ht hp hr hc
  obtain ⟨hb₁, hb₂⟩ := hs.par_bounds hb
  have hb₀ : 0 ≤ par B n m (h+1) := by linarith
  rw [he]
  constructor
  · rw [abs_mul, abs_of_nonneg hb₀, div_eq_mul_one_div 100]
    exact mul_le_mul (by linarith) h₁ (abs_nonneg _) (by norm_num)
  · rw [div_eq_mul_one_div (par B n m (h+1)), ← mul_sub, abs_mul, abs_of_nonneg hb₀,
       div_eq_mul_one_div 1000]
    rw [div_pow, one_pow] at h₂
    exact mul_le_mul (by linarith) h₂ (abs_nonneg _) (by norm_num)

theorem Safe.par_step (hs : Safe n m H) (hb : Param B) (hh : h < H) :
    |par B n m (h+1) - par B n m h| ≤ 100 / (n : ℝ) :=
  ((hs.mono hh).par_step_both hb).1

theorem Safe.par_step_error (hs : Safe n m H) (hb : Param B) (hh : h < H) :
    |par B n m (h+1) - par B n m h - par B n m (h+1) /
      ((3 * (m - h / 2) - 1 - h % 2 : ℕ) : ℝ)| ≤ 1000 / (n : ℝ)^2 :=
  ((hs.mono hh).par_step_both hb).2

end Quantum3SAT
