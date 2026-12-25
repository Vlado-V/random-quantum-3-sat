/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocDefs
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring

/-! # Binomial estimates for the first moment of Hall obstructions -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

private theorem choose_mul_le_add_choose (m n i j : ℕ) :
    m.choose i * n.choose j ≤ (m+n).choose (i+j) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun p : ℕ × ℕ => m.choose p.1 * n.choose p.2)
    (fun _ _ => Nat.zero_le _) (a := (i,j)) (mem_antidiagonal.mpr rfl)

/-- Choosing the same number from each block is one summand in Vandermonde's identity. -/
theorem choose_mono_triples {M l : ℕ} (_hℓ : l ≤ M) :
    (M.choose l : ℝ)^3 ≤ (3*M).choose (3*l) := by
  have h := (Nat.mul_le_mul_right (M.choose l) (choose_mul_le_add_choose M M l l)).trans
    (choose_mul_le_add_choose (M+M) M (l+l) l)
  rw [show 3*M = M+M+M by omega, show 3*l = l+l+l by omega, pow_succ, sq]
  exact_mod_cast h

private def binWeight (M l i : ℕ) := l^i * (M-l)^(M-i) * M.choose i

private theorem binWeight_step {M l i : ℕ} (hi : i < M) :
    binWeight M l (i+1) * ((i+1)*(M-l)) = binWeight M l i * (l*(M-i)) := by
  unfold binWeight
  rw [pow_succ, show M-i = M-(i+1)+1 by omega, pow_succ]
  calc
    _ = l^i * l * (M-l)^(M-(i+1)) * (M-l) * (M.choose (i+1) * (i+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq, show M-i = M-(i+1)+1 by omega]; ring

private theorem binWeight_peak {M l : ℕ} (hℓ : l < M) (i : ℕ) (hi : i ≤ M) :
    binWeight M l i ≤ binWeight M l l := by
  rcases le_total i l with h | h
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      apply le_trans _ ih
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos j) (Nat.sub_pos_of_lt hℓ))
      rw [binWeight_step (hj.trans hℓ)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hj (Nat.sub_le_sub_left hj.le M))
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply le_trans _ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos j) (Nat.sub_pos_of_lt hℓ))
      rw [binWeight_step hi]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.sub_le_sub_left hj M))

/-- The largest term of the binomial expansion at its integral mean bounds its average. -/
theorem choose_entropy_pow {M l : ℕ} (_hl : 0 < l) (hℓ : l < M) :
    (M:ℝ)^M ≤ (M+1:ℝ) * M.choose l * (l:ℝ)^l * ((M-l:ℕ):ℝ)^(M-l) := by
  have h : M^M ≤ (M+1) * M.choose l * l^l * (M-l)^(M-l) := by
    calc
      M^M = (l + (M-l))^M := by rw [Nat.add_sub_of_le hℓ.le]
      _ = ∑ i ∈ range (M+1), binWeight M l i := by simp [binWeight, add_pow]
      _ ≤ #(range (M+1)) • binWeight M l l :=
        sum_le_card_nsmul _ _ _ (fun i hi => binWeight_peak hℓ i (mem_range_succ_iff.mp hi))
      _ = _ := by rw [card_range, nsmul_eq_mul, Nat.cast_id]; unfold binWeight; ring
  exact_mod_cast h

/-- Entropy form of the binomial lower bound, written for the reciprocal coefficient. -/
theorem choose_entropy_inv {M l : ℕ} (hl : 0 < l) (hℓ : l < M) :
    (M.choose l : ℝ)⁻¹ ≤ ((M:ℝ)+1) * Real.exp
      ((l:ℝ)*Real.log ((l:ℝ)/M) + ((M:ℝ)-l)*Real.log (1 - (l:ℝ)/M)) := by
  have hm : (0:ℝ) < M := by exact_mod_cast hl.trans hℓ
  have hd : (0:ℝ) < (↑(M-l : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hℓ
  have hp : (0:ℝ) < M.choose l := by exact_mod_cast Nat.choose_pos hℓ.le
  have hu : 1 - (l:ℝ)/M = (↑(M-l : ℕ) : ℝ)/M := by
    rw [Nat.cast_sub hℓ.le, sub_div, div_self hm.ne']
  rw [hu, ← Nat.cast_sub hℓ.le, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by positivity), Real.exp_log (by positivity), div_pow, div_pow,
      ← mul_div_mul_comm, ← pow_add, Nat.add_sub_of_le hℓ.le, inv_le_iff_one_le_mul₀ hp,
      ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul]
  exact (choose_entropy_pow hl hℓ).trans_eq (by ring)

end Quantum3SAT
