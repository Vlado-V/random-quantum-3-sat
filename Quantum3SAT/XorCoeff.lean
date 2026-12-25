/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Coeff
public import Quantum3SAT.XorBin
public import Quantum3SAT.XorCoeffSplit

/-!
# Weighted counts of two-color allocations

Multiplying the count by an exponential weight in each color removes both
binomial coefficients from the recurrence. Dropping the two total-load
constraints then gives the product of the even-load generating sums.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

namespace XorEnum

private noncomputable def binWeight (D : ℕ) (x y : ℝ) (a b : ℕ) : ℝ :=
  if Even a ∧ 2 ≤ a+b ∧ a+b ≤ D then x^a / a.factorial * (y^b / b.factorial) else 0

private theorem normalize {m n a b D : ℕ} (ha : a ≤ m) (hb : b ≤ n) (hd : m+n ≤ D)
    (c : ℕ) (x y : ℝ) :
    ((m.choose a * (n.choose b * if Even a ∧ 2 ≤ a+b then c else 0) : ℕ) : ℝ) *
      (x^m / m.factorial) * (y^n / n.factorial) =
    binWeight D x y a b * ((c : ℝ) *
      (x^(m-a) / (m-a).factorial) * (y^(n-b) / (n-b).factorial)) := by
  have hab : a+b ≤ D := (Nat.add_le_add ha hb).trans hd
  by_cases h : Even a ∧ 2 ≤ a+b
  · rw [ite_eq_left h, binWeight, ite_eq_left ⟨h.1, h.2, hab⟩, Nat.cast_mul, Nat.cast_mul]
    have h₁ := AllocEnum.choose_weight ha 1 x
    have h₂ := AllocEnum.choose_weight hb 1 y
    simp only [mul_one, Nat.cast_one, one_mul] at h₁ h₂
    calc
      _ = ((m.choose a : ℝ) * x^m / m.factorial) *
            ((n.choose b : ℝ) * y^n / n.factorial) * c := by ring
      _ = _ := by rw [h₁, h₂]; ring
  · simp [binWeight, hab, h]

/-- The weighted count for fixed totals is bounded by the unrestricted sum
over all admissible per-bin loads. Both weights may vanish. -/
private theorem weight_le (r : ℕ) {m n D : ℕ} (hd : m+n ≤ D)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (xorEnum r m n : ℝ) * (x^m / m.factorial) * (y^n / n.factorial) ≤
      (∑ a ∈ range (D+1), ∑ b ∈ range (D+1), binWeight D x y a b)^r := by
  let C := ∑ a ∈ range (D+1), ∑ b ∈ range (D+1), binWeight D x y a b
  have hw (a b : ℕ) : 0 ≤ binWeight D x y a b := by
    unfold binWeight
    split <;> positivity
  have hC : 0 ≤ C := sum_nonneg fun a _ => sum_nonneg fun b _ => hw a b
  induction r generalizing m n with
  | zero =>
    rw [xorEnum, pow_zero]
    by_cases hm : m = 0
    · by_cases hn : n = 0 <;> simp [hm, hn]
    · simp [hm]
  | succ r ih =>
    rw [xorEnum, pow_succ']
    simp_rw [Nat.cast_sum, sum_mul]
    calc
      _ ≤ ∑ a ∈ range (m+1), ∑ b ∈ range (n+1), binWeight D x y a b * C^r := by
        refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
        rw [normalize (Nat.le_of_lt_succ (mem_range.mp ha))
          (Nat.le_of_lt_succ (mem_range.mp hb)) hd]
        exact mul_le_mul_of_nonneg_left (ih (by omega)) (hw a b)
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (range_mono (show m+1 ≤ D+1 by omega))
          (fun a _ _ => sum_nonneg fun b _ => mul_nonneg (hw a b) (pow_nonneg hC _)) |>.trans' ?_
        refine sum_le_sum fun a _ => ?_
        exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun b _ _ =>
          mul_nonneg (hw a b) (pow_nonneg hC _)

end XorEnum

/-- Exponential generating function bound for the two slot sets. For a fixed
bin, its total load is at least two and its first load is even. -/
theorem xor_card_le (A B V : Type) [Fintype A] [Fintype B] [Fintype V]
    [DecidableEq A] [DecidableEq B] [DecidableEq V]
    {D : ℕ} (hD : Fintype.card A + Fintype.card B ≤ D)
    {z θ : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    (Fintype.card {w : (A → V) × (B → V) //
      ∀ v, Even (allocLoad w.1 v) ∧ 2 ≤ allocLoad w.1 v + allocLoad w.2 v} : ℝ) *
      ((z*θ)^Fintype.card A / (Fintype.card A).factorial) *
      ((z*(1-θ))^Fintype.card B / (Fintype.card B).factorial) ≤
    ((truncTwo D z + truncTwo D (z*(1-2*θ))) / 2)^Fintype.card V := by
  rw [XorEnum.card_eq, ← xorBin]
  exact XorEnum.weight_le _ hD (mul_nonneg hz ht) (mul_nonneg hz (sub_nonneg.mpr ht'))

end Quantum3SAT
