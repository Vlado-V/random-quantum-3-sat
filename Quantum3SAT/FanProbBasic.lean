/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanDefs
public import Quantum3SAT.TransferCompare

/-! # Finite union and conditioning estimates for fans

The first Bonferroni error is bounded by a sum over ordered pairs.
Conditioning on an injective list costs a bounded factor in this error
and in the probability of larger obstructions. -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

section

variable {I Ω : Type} [DecidableEq I] [Fintype Ω]

/-- Bound the excess of the expected number of events over the probability
of their union. Using ordered pairs avoids any choice of ordering on the indices. -/
theorem pr_bonferroni (s : Finset I) (P : I → Ω → Prop) :
    |pr (fun w => ∃ i ∈ s, P i w) - ∑ i ∈ s, pr (P i)| ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, pr (fun w => P i w ∧ P j w) := by
  classical
  let B (i : I) (w : Ω) := P i w ∧ ∀ j ∈ s.erase i, ¬ P j w
  have hsing : ∑ i ∈ s, pr (B i) ≤ pr (fun w => ∃ i ∈ s, P i w) := by
    simp_rw [pr_eq_sum]
    rw [← Finset.sum_div, Finset.sum_comm (s := s)]
    refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
    rw [sum_boole]
    split
    · have hone : (s.filter fun i => B i w).card ≤ 1 := by
        refine card_le_one.mpr fun i hi j hj => ?_
        obtain ⟨_, _, huniq⟩ := mem_filter.mp hi
        obtain ⟨hj, hP, _⟩ := mem_filter.mp hj
        exact by_contra fun hne => huniq j (mem_erase.mpr ⟨Ne.symm hne, hj⟩) hP
      exact_mod_cast hone
    · rename_i hn
      have hempty : (s.filter fun i => B i w) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
        obtain ⟨hi, hp, _⟩ := mem_filter.mp hi
        exact hn ⟨i, hi, hp⟩
      simp [hempty]
  have hi (i : I) : pr (P i) ≤
      pr (B i) + ∑ j ∈ s.erase i, pr (fun w => P i w ∧ P j w) := by
    let Q (j : I) (w : Ω) := P i w ∧ P j w
    refine le_trans ?_ (add_le_add le_rfl (pr_exists_mem_le (s.erase i) Q))
    refine le_trans (pr_mono ?_) (pr_or_le (B i) (fun w => ∃ j ∈ s.erase i, Q j w))
    intro w hw
    by_cases h : ∀ j ∈ s.erase i, ¬ P j w
    · exact Or.inl ⟨hw, h⟩
    push Not at h
    obtain ⟨j, hj, hp⟩ := h
    exact Or.inr ⟨j, hj, hw, hp⟩
  have hs := sum_le_sum (s := s) (fun i _ => hi i)
  rw [sum_add_distrib] at hs
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (pr_exists_mem_le s P))]
  exact sub_le_iff_le_add'.mpr (hs.trans (add_le_add hsing le_rfl))

end

variable {n m : ℕ}

/-- A multiplicative comparison preserves the order of rare-event bounds. -/
theorem sampleProb_le_twice (s : Sampling) (hn : 1000 ≤ n) (hm : m ≤ horizon n)
    (P : (Fin m → Triple n) → Prop) : sampleProb s P ≤ 2 * pr P := by
  cases s with
  | iid => exact le_mul_of_one_le_left (pr_nonneg P) (by norm_num)
  | distinct =>
    classical
    have : Nonempty (Triple n) := triple_nonempty (by omega)
    have hcol := pr_collision_bound (by omega) hm
    rw [pr_not] at hcol
    have hn' : (1000:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (1:ℝ)/2 ≤ pr (Function.Injective (α := Fin m) (β := Triple n)) := by
      have : 48 / (n:ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith)
      linarith
    change pr (fun w : Fin m ↪ Triple n => P w) ≤ 2 * pr P
    rw [← pr_equiv (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (Triple n))
      (fun w => P w)]
    change pr (fun w : {w : Fin m → Triple n // Function.Injective w} => P w.1) ≤ 2 * pr P
    rw [pr_subtype Function.Injective P]
    rw [div_le_iff₀ (by linarith : 0 < pr (Function.Injective (α := Fin m) (β := Triple n)))]
    refine (pr_mono (Q := P) (fun _ h => h.2)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hp (pr_nonneg P)]

theorem sampleProb_heavyFour_le (s : Sampling) (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    sampleProb s (HeavyFour (n := n) (m := m)) ≤ 350000 / (n:ℝ)^2 := by
  have hi : pr (HeavyFour (n := n) (m := m)) ≤ 175000 / (n:ℝ)^2 :=
    (pr_large_obstruction_le_sum (by omega) 4).trans (slotBound_tail_le hn hm _)
  exact (sampleProb_le_twice s hn hm _).trans
    ((mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end Quantum3SAT
