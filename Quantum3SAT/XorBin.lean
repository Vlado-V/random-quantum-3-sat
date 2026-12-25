/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorDefs

/-!
# Even loads in a two-color allocation

Regrouping the two colors by their total load gives a truncated
exponential. Averaging the first color with its negative then retains
exactly the terms of even degree in that color.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

private theorem xorBin_degree (n : ℕ) (x y : ℝ) :
    ∑ a ∈ range (n+1), x^a / a.factorial * (y^(n-a) / (n-a).factorial) =
      (x+y)^n / n.factorial := by
  rw [add_pow, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun a ha => ?_
  have h : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [← div_eq_mul_inv, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity),
    ← Nat.choose_mul_factorial_mul_factorial h]
  push_cast
  ring

private theorem xorBin_two_colors (D : ℕ) (x y : ℝ) :
    (∑ a ∈ range (D+1), ∑ b ∈ range (D+1), if 2 ≤ a+b ∧ a+b ≤ D then
      x^a / a.factorial * (y^b / b.factorial) else 0) = truncTwo D (x+y) := by
  unfold truncTwo
  simp_rw [← xorBin_degree]
  rw [← sum_product', ← sum_filter, sum_sigma' (σ := fun _ => ℕ)]
  symm
  refine sum_bij (fun t _ => (t.2, t.1 - t.2)) ?_ ?_ ?_ ?_
  · rintro ⟨n,a⟩ h
    simp only [mem_sigma, mem_Icc, mem_range, mem_filter, mem_product] at *
    omega
  · rintro ⟨n,a⟩ ht ⟨m,b⟩ hu h
    simp only [mem_sigma, mem_Icc, mem_range, Prod.mk.injEq] at *
    obtain rfl : a = b := h.1
    obtain rfl : n = m := by omega
    rfl
  · rintro ⟨a,b⟩ h
    refine ⟨⟨a+b,a⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_Icc, mem_range, mem_filter, mem_product] at *
      omega
    · simp
  · intro t _
    rfl

/-- A single bin of total load between two and `D`, with even red load. -/
theorem xorBin (D : ℕ) (z θ : ℝ) :
    (∑ a ∈ range (D+1), ∑ b ∈ range (D+1), if Even a ∧ 2 ≤ a+b ∧ a+b ≤ D then
      (z*θ)^a / a.factorial * ((z*(1-θ))^b / b.factorial) else 0) =
      (truncTwo D z + truncTwo D (z*(1-2*θ))) / 2 := by
  have h₁ := xorBin_two_colors D (z*θ) (z*(1-θ))
  have h₂ := xorBin_two_colors D (-(z*θ)) (z*(1-θ))
  rw [show z*θ + z*(1-θ) = z by ring] at h₁
  rw [show -(z*θ) + z*(1-θ) = z*(1-2*θ) by ring] at h₂
  rw [← h₁, ← h₂, eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases hn : 2 ≤ a+b ∧ a+b ≤ D
  · by_cases ha : Even a
    · simp [ha, ha.neg_pow, hn]
      ring
    · simp [ha, (Nat.not_even_iff_odd.mp ha).neg_pow, hn]
      ring
  · simp [hn]

/-- Factor out the uncolored generating sum to obtain the even probability. -/
theorem xorBin_tilt {D : ℕ} {z : ℝ} (hz : 0 < truncTwo D z) (θ : ℝ) :
    (truncTwo D z + truncTwo D (z*(1-2*θ))) / 2 = truncTwo D z * evenTilt D z θ := by
  unfold evenTilt
  rw [← mul_div_assoc, mul_add, mul_one, mul_div_cancel₀ _ hz.ne']

end Quantum3SAT
