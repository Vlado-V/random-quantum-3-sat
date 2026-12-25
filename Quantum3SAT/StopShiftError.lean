/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.StopShiftScore
public import Quantum3SAT.CriticalShift

/-! # Fluctuations of the stopped score and the core surplus -/

@[expose] public section
open Filter Topology Finset ProbabilityTheory
open scoped BigOperators
namespace Quantum3SAT

private theorem normalize_shift {n r M N Q z a u A C T B δ : ℝ}
    (hr : 0 < r) (hr₂ : r * r = n) (hM : M = n * (a-u)) (hz : z*r = n*(a-A))
    (hQ : |Q - (n*B - N)| ≤ n * (20000 * δ)^2)
    (hT : |B - (a-u) - T + (a-A)*C| ≤ 100000000 * δ^2) :
    |(M-N)/r - ((Q - n*T)/r + z*C)| ≤ 500000000 * (r * δ^2) := by
  have hn : 0 ≤ n := hr₂ ▸ mul_self_nonneg r
  have hid : (M-N)/r - ((Q - n*T)/r + z*C) =
      -((Q - (n*B - N)) + n * (B - (a-u) - T + (a-A)*C))/r := by
    field_simp
    linear_combination hM - C * hz
  rw [hid, abs_div, abs_neg, abs_of_pos hr, div_le_iff₀ hr]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul n, abs_of_nonneg hn]
  refine (add_le_add hQ (mul_le_mul_of_nonneg_left hT hn)).trans_eq ?_
  rw [← hr₂]
  ring

variable {n m : ℕ} {ξ : ℝ}

private theorem score_affine_error (w : Toss n m)
    (hn : 0 < n) (hw : GoodStop ξ w)
    (ha : 0 < density n m) (hu : timeAt n (2 * (m - coreM w)) < density n m)
    (hd : gap n ≤ 0.00001)
    (hb : |1 - par ξ n m (2 * (m - coreM w))| ≤ 20000 * gap n) :
    |postScore false ξ n m (peel (stopH ξ n) w) -
      (n * (ξ * radius (density n m) (timeAt n (2 * (m - coreM w)))) - coreN w)| ≤
    n * (20000 * gap n)^2 := by
  have hM : (coreM w : ℝ) =
      n * (density n m - timeAt n (2 * (m - coreM w))) := by
    rw [← core_time_identity w, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  have hid : 3 * (coreM w:ℝ) * par ξ n m (2 * (m - coreM w)) =
      n * (ξ * radius (density n m) (timeAt n (2 * (m - coreM w)))) := by
    rw [← shift_identity ξ ha hu, par]
    linear_combination 3 * (ξ / lam (density n m) (timeAt n (2 * (m - coreM w)))) * hM
  rw [peel_stopped _ w hw.2, ← hid]
  refine (postScore_final_bound w ξ (by linarith only [hb, hd])).trans ?_
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hb.trans (le_abs_self _))) (Nat.cast_nonneg n)

/-- The location shift can be evaluated before taking any probability limits.
The deterministic tolerance is of order `n^(-1/6)` in standard units. -/
theorem Critical.stop_shift (hc : Critical ξ) (w : Toss n m)
    (hn : 0 < n) (hd : gap n ≤ 0.00001) (ha : |density n m - alpha ξ| ≤ gap n)
    (hw : GoodStop ξ w) :
    |((coreM w:ℝ) - coreN w) / Real.sqrt n -
      ((postScore false ξ n m (peel (stopH ξ n) w) - n * target false ξ) / Real.sqrt n +
        centeredCount (alpha ξ) n m * rho ξ ^ 3)| ≤
    500000000 * (Real.sqrt n * gap n ^ 2) := by
  have ha' : 0.91 ≤ density n m := by
    linarith only [(abs_le.mp ha).1, hc.alpha_bounds.1, hd]
  have hu : timeAt n (2 * (m - coreM w)) < density n m := by
    linarith only [(abs_le.mp hw.1).2, hc.stopFrac_bounds.2, hd, ha']
  have hM : (coreM w:ℝ) = n * (density n m - timeAt n (2 * (m - coreM w))) := by
    rw [← core_time_identity w, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  exact normalize_shift (by positivity) (Real.mul_self_sqrt (Nat.cast_nonneg n)) hM
    (centeredCount_mul_sqrt (alpha ξ) hn m)
    (score_affine_error w hn hw (by linarith only [ha']) hu hd (hc.par_near hd ha hw.1))
    (hc.shift_near hd ha hw.1)

end Quantum3SAT
