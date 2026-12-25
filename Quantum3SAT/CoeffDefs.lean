/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocDefs

/-!
# Weighted coefficients for minimum-load allocations

The coefficient of order `t` in a product of `n` copies of a series with
coefficients `a` is obtained by convolution. The tilted, truncated series used
for one bin has coefficient `z ^ j / j!` at each admissible load `j`.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

noncomputable def coeffWeight (D : ℕ) (z : ℝ) (j : ℕ) : ℝ :=
  if j ∈ Icc 2 D then z ^ j / j.factorial else 0

noncomputable def coeffPower (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, t => if t = 0 then 1 else 0
  | n+1, t => ∑ j ∈ range (t+1), a j * coeffPower a n (t-j)

theorem coeffWeight_nonneg {D j : ℕ} {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ coeffWeight D z j := by
  unfold coeffWeight
  split <;> positivity

theorem coeffPower_nonneg {a : ℕ → ℝ} {n t : ℕ} (ha : ∀ j, 0 ≤ a j) :
    0 ≤ coeffPower a n t := by
  induction n generalizing t with
  | zero => rw [coeffPower]; split <;> simp
  | succ n ih =>
    rw [coeffPower]
    exact sum_nonneg fun j _ => mul_nonneg (ha j) ih

theorem coeffWeight_sum (D : ℕ) (z : ℝ) :
    ∑ j ∈ range (D + 1), coeffWeight D z j = truncTwo D z := by
  unfold coeffWeight truncTwo
  rw [← sum_filter]
  congr 1
  ext j
  simp [and_comm]

end Quantum3SAT
