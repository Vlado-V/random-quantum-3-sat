/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScorePreTaylor
public import Quantum3SAT.ScoreTimeBounds

/-!
# Uniform drift and bounded changes during initial throws

Summing the quadratic one-bin residuals bounds the drift by `12/n`.
The difference between the realized increment and the drift is the centered
one-bin raise, uniformly bounded by 16. We state both bounds with a common
constant for concatenation with the peeling phase.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {n m i H : ℕ} {B : ℝ}

namespace ScorePre

theorem mean_step (n : ℕ) (B : ℝ) (hi : i < 3*m) :
    leftMean B n m i = leftMean B n m (i+1) + par B n m 0 / n := by
  have h : 3*m-i = 3*m-(i+1)+1 := by omega
  rw [leftMean, leftMean, h, Nat.cast_add, Nat.cast_one, add_div, mul_add, ← mul_div_assoc _ (1 : ℝ), mul_one]

theorem mean_nonneg (hs : Safe n m H) (hB : Param B) (i : ℕ) :
    0 ≤ leftMean B n m i := by
  have hp := ((hs.mono (Nat.zero_le H)).par_bounds hB).1
  exact mul_nonneg (by linarith) (by positivity)

private theorem sum_bound {f : Fin n → ℝ} {C : ℝ} (h : ∀ v, |f v| ≤ C) :
    |∑ v, f v| ≤ (n : ℝ) * C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_card_nsmul univ (fun v => |f v|) C fun v _ => h v

theorem drift_tight (hs : Safe n m H) (hB : Param B) (hi : i < 3*m)
    (heavy : Bool) (s : PeelState n) :
    |drift (fullProb n m) (fullStep n m) (fullScore heavy B n m) i s| ≤ 12 / n := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hs.n_pos
  obtain ⟨hb, hb'⟩ := (hs.mono (Nat.zero_le H)).par_bounds hB
  rw [drift_sum hs.n_pos heavy B hi]
  simp_rw [mean_step n B hi]
  refine (sum_bound (C := 12 / (n : ℝ)^2) ?_).trans (le_of_eq (by field_simp))
  exact fun v => residual_le heavy hb hb' (mean_nonneg hs hB (i+1)) (by exact_mod_cast hs.1)
    (s.load v)

end ScorePre

/-- The drift bound holds on arbitrary load vectors, including the last
transition from the initial throws to time zero of peeling. -/
theorem drift_pre_le (hs : Safe n m H) (hB : Param B) (hi : i < 3*m)
    (heavy : Bool) (s : PeelState n) :
    |drift (fullProb n m) (fullStep n m) (fullScore heavy B n m) i s| ≤ 1000 / n := by
  exact (ScorePre.drift_tight hs hB hi heavy s).trans
    (div_le_div_of_nonneg_right (by norm_num) (by positivity))

/-- The observed change differs from the drift by a centered one-bin raise. -/
theorem change_pre_le (hs : Safe n m H) (hB : Param B) (hi : i < 3*m)
    (heavy : Bool) (s : PeelState n) (v : Fin n) :
    |change (fullStep n m) (fullScore heavy B n m) i s v| ≤ 1000 := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr hs.n_pos
  have hn' : 10 ≤ (n : ℝ) := by exact_mod_cast hs.1
  obtain ⟨hb, hb'⟩ := (hs.mono (Nat.zero_le H)).par_bounds hB
  let f (u : Fin n) := ScorePre.inc heavy (par B n m 0) (leftMean B n m (i+1)) (s.load u)
  have hf (u : Fin n) : |f u| ≤ 8 :=
    ScorePre.inc_le heavy hb hb' (ScorePre.mean_nonneg hs hB _) _
  have hav : |(∑ u, f u) / n| ≤ 8 := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn, mul_comm]
    exact ScorePre.sum_bound hf
  have hc : change (fullStep n m) (fullScore heavy B n m) i s v =
      drift (fullProb n m) (fullStep n m) (fullScore heavy B n m) i s +
        (f v - (∑ u, f u) / n) := by
    rw [ScorePre.change_eq heavy B hi, ScorePre.drift_eq hs.n_pos heavy B hi]
    unfold f
    ring
  rw [hc]
  refine (abs_add_le _ _).trans ((add_le_add (ScorePre.drift_tight hs hB hi heavy s)
    ((abs_sub _ _).trans (add_le_add (hf v) hav))).trans ?_)
  have h : 12 / (n : ℝ) ≤ 2 := (div_le_iff₀ hn).mpr (by linarith)
  linarith

end Quantum3SAT
