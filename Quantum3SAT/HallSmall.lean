/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HallBoundsBinomial
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

/-! # Hall obstructions on at most one quarter of the rows

An entropy estimate at the single point `l / M = 1 / 4` suffices. Moving the
ambient population from `4*l` to `M` supplies a factor `(M/(4*l))^l` in the
binomial coefficient. We retain just seven powers of this factor and absorb
the resulting polynomial in `l` into a fixed geometric saving.
-/

private theorem choose_scaled_le {a b l : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i < l, ((a-i:ℕ):ℝ) ≤ r * ((b-i:ℕ):ℝ)) :
    (a.choose l : ℝ) ≤ r^l * b.choose l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have step (n : ℕ) : (n.choose (l+1) : ℝ) * (l+1:ℕ) =
        (n.choose l : ℝ) * (n-l:ℕ) := by
      exact_mod_cast Nat.choose_succ_right_eq n l
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (l+1:ℕ) by positivity)
    rw [step, mul_assoc, step, pow_succ]
    calc
      _ ≤ (r^l * (b.choose l:ℝ)) * (r * ((b-l:ℕ):ℝ)) :=
        mul_le_mul (ih fun i hi => h i (by omega)) (h l (by omega)) (by positivity)
          (by positivity)
      _ = _ := by ring

private theorem small_choose_upper {M N l : ℕ} (hr : 9999*N ≤ 10000*M)
    (hmn : M ≤ N) (hl : 20 ≤ l) (ht : 4*l ≤ M) :
    (N.choose (l-1):ℝ) ≤ 1.001^l * M.choose l := by
  have h : N.choose (l-1) ≤ N.choose l := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ l)] using
      Nat.choose_le_succ_of_lt_half_left (by omega : l-1 < N/2)
  refine le_trans (Nat.cast_le.mpr h) (choose_scaled_le (by norm_num) ?_)
  intro i hi
  rw [Nat.cast_sub (by omega : i ≤ N), Nat.cast_sub (by omega : i ≤ M)]
  have h₁ : 9999*(N:ℝ) ≤ 10000*(M:ℝ) := by exact_mod_cast hr
  have h₂ : 4*(i:ℝ) ≤ M := by exact_mod_cast (show 4*i ≤ M by omega)
  linarith

private theorem small_choose_scale {M l : ℕ} (hl : 20 ≤ l) (ht : 4*l ≤ M) :
    (M:ℝ)^7 * (4*l).choose l ≤ (4*(l:ℝ))^7 * M.choose l := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have ht' : 4*(l:ℝ) ≤ M := by exact_mod_cast ht
  have hr : 4*(l:ℝ) / M ≤ 1 := (div_le_one hM).mpr ht'
  have hd : ((4*l).choose l : ℝ) ≤ (4*(l:ℝ) / M)^l * M.choose l := by
    refine choose_scaled_le (by positivity) ?_
    intro i hi
    rw [Nat.cast_sub (by omega : i ≤ 4*l), Nat.cast_sub (by omega : i ≤ M),
      Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_mul_div]
    apply (le_div_iff₀ hM).mpr
    nlinarith [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) i)]
  calc
    _ ≤ (M:ℝ)^7 * ((4*(l:ℝ) / M)^7 * M.choose l) :=
      mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by positivity) hr (by omega : 7 ≤ l)) (by positivity)))
        (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hM.ne']

private theorem small_exponential {l : ℕ} {z : ℝ} (hz : 0 < z) (hz' : z ≤ 2.16) :
    (1.001:ℝ)^l * Real.exp (((l-1:ℕ):ℝ) * z) ≤ 9^l := by
  have h : 1.001 * Real.exp (2.16) ≤ 9 := by
    rw [show (2.16:ℝ) = (1+1) + 0.16 by norm_num, Real.exp_add, Real.exp_add]
    have h₁ : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h₂ : Real.exp 0.16 ≤ 1 / (1 - 0.16) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    calc
      _ ≤ (1.001:ℝ) * (2.72 * 2.72 * (1 / (1 - 0.16))) := by gcongr
      _ ≤ _ := by norm_num
  calc
    _ ≤ (1.001:ℝ)^l * Real.exp ((l:ℝ) * 2.16) := by
      gcongr
      exact Nat.sub_le _ _
    _ ≤ _ := by
      rw [Real.exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h _

private theorem small_quarter {l : ℕ} (hl : 0 < l) :
    (256/27:ℝ)^l ≤ 5*(l:ℝ) * (4*l).choose l := by
  have h := choose_entropy_pow hl (by omega : l < 4*l)
  rw [show 4*l-l = 3*l by omega, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_ofNat] at h
  have hone : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  apply le_of_mul_le_mul_right _ (show 0 < (l:ℝ)^l * (3*(l:ℝ))^(3*l) by positivity)
  calc
    _ = (4*(l:ℝ))^(4*l) := by
      rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      ring
    _ ≤ _ := h.trans (by rw [← mul_assoc]; gcongr; linarith)

private theorem small_choose_saving {M l : ℕ} (hl : 20 ≤ l) (ht : 4*l ≤ M) :
    (M:ℝ)^7 * 9^l ≤ 5*4^7 * ((l:ℝ)^8 * (243/256)^l) * M.choose l := by
  have hq : (9:ℝ)^l ≤ (243/256)^l * (5*(l:ℝ) * (4*l).choose l) := by
    calc
      _ = (243/256:ℝ)^l * (256/27)^l := by rw [← mul_pow]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (small_quarter (by omega)) (by positivity)
  calc
    _ ≤ (M:ℝ)^7 * ((243/256)^l * (5*(l:ℝ) * (4*l).choose l)) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (243/256:ℝ)^l * (5*l) * ((M:ℝ)^7 * (4*l).choose l) := by ring
    _ ≤ (243/256:ℝ)^l * (5*l) * ((4*(l:ℝ))^7 * M.choose l) :=
      mul_le_mul_of_nonneg_left (small_choose_scale hl ht) (by positivity)
    _ = _ := by ring

/-- The reciprocal central-atom bound contributes a prefactor of order `M^4`. -/
theorem hall_prefactor_le {M N : ℕ} (hM : 0 < M) (hr : 9999*N ≤ 10000*M) :
    ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2 ≤ 121 * (M:ℝ)^4 := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hn : (N:ℝ) ≤ 2 * M := by exact_mod_cast (show N ≤ 2*M by omega)
  calc
    _ ≤ (11 * (M:ℝ)^2)^2 := by
      push_cast
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hn (show 0 ≤ 3 * (M:ℝ) + 2 by positivity)]
    _ = _ := by ring

private theorem small_factor_cancel {M N l : ℕ} {z : ℝ} (hr : 9999*N ≤ 10000*M)
    (hmn : M ≤ N) (hl : 20 ≤ l) (ht : 4*l ≤ M) (hz : 0 < z) (hz' : z ≤ 2.16) :
    hallTerm M N l z z ≤ 121 * (M:ℝ)^4 * 9^l / M.choose l := by
  have hM : 0 < M := by omega
  have hc : (0:ℝ) < M.choose l := by
    exact_mod_cast Nat.choose_pos (by omega : l ≤ M)
  have hp : 0 < truncTwo (3*M+2) z := by
    exact Finset.sum_pos (fun _ _ => by positivity) ⟨2, mem_Icc.mpr (by omega)⟩
  have he : (N.choose (l-1):ℝ) * Real.exp (((l-1:ℕ):ℝ) * z) ≤ M.choose l * (9:ℝ)^l := by
    calc
      _ ≤ (1.001^l * (M.choose l:ℝ)) * Real.exp (((l-1:ℕ):ℝ) * z) :=
        mul_le_mul_of_nonneg_right (small_choose_upper hr hmn hl ht) (by positivity)
      _ = (M.choose l:ℝ) * (1.001^l * Real.exp (((l-1:ℕ):ℝ) * z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (small_exponential hz hz') hc.le
  unfold hallTerm
  rw [div_self hz.ne', div_self hp.ne', one_pow, one_pow, mul_one, mul_one, div_mul_eq_mul_div,
    mul_assoc, mul_assoc]
  calc
    _ ≤ (121*(M:ℝ)^4 * (M.choose l * (M.choose l * (9:ℝ)^l))) / (M.choose l:ℝ)^3 := by
      apply div_le_div₀ (by positivity) _ (by positivity) (choose_mono_triples (by omega))
      exact mul_le_mul (hall_prefactor_le hM hr) (mul_le_mul_of_nonneg_left he hc.le)
        (by positivity) (by positivity)
    _ = _ := by field_simp

/-- Uniform bound for minimal Hall obstructions with between twenty and
one quarter of all the rows. The estimate sums to at most `1 / M`. -/
theorem hallTerm_small_le : ∀ᶠ M : ℕ in atTop, ∀ N l : ℕ,
    9999*N ≤ 10000*M → M ≤ N → 20 ≤ l → 4*l ≤ M → ∀ z : ℝ, 2.14 ≤ z → z ≤ 2.16 →
    hallTerm M N l z z ≤ 1 / (M:ℝ)^2 := by
  obtain ⟨K, hK⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 8
    (by norm_num : (0:ℝ) ≤ 243/256) (by norm_num)).bddAbove_range
  obtain ⟨B, hB⟩ := exists_nat_ge (121 * (5 * 4^7) * K)
  filter_upwards [eventually_ge_atTop B] with M hBM
  intro N l hr hmn hl ht z hz hz'
  have hm : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hc : (0:ℝ) < M.choose l := by exact_mod_cast Nat.choose_pos (by omega : l ≤ M)
  have hrK : (l:ℝ)^8 * (243/256)^l ≤ K := hK (Set.mem_range_self l)
  have hb : 121 * (5 * (4:ℝ)^7) * ((l:ℝ)^8 * (243/256)^l) ≤ M :=
    (mul_le_mul_of_nonneg_left hrK (by positivity)).trans (hB.trans (by exact_mod_cast hBM))
  apply le_trans (small_factor_cancel hr hmn hl ht (by linarith : 0 < z) hz')
  rw [div_le_div_iff₀ hc (by positivity), one_mul]
  apply le_of_mul_le_mul_left _ hm
  calc
    _ = 121 * ((M:ℝ)^7 * 9^l) := by ring
    _ ≤ 121 * (5*4^7 * ((l:ℝ)^8 * (243/256)^l) * M.choose l) :=
      mul_le_mul_of_nonneg_left (small_choose_saving hl ht) (by norm_num)
    _ = 121 * (5 * (4:ℝ)^7) * ((l:ℝ)^8 * (243/256)^l) * M.choose l := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb hc.le

end Quantum3SAT
