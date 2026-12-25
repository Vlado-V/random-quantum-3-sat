/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransferProb
public import Quantum3SAT.ProbDistinct

/-! # First failure as a random variable

For a fixed finite list, restricting to a prefix truncates the first failure
at one plus its new length. At the chosen horizon a matching has already
failed deterministically. -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {n m b : ℕ}

theorem firstFailure_prefix (d : Test) (w : Fin b → Triple n) (h : m ≤ b) :
    firstFailure d (fun i => w (Fin.castLE h i)) = min (firstFailure d w) (m + 1) := by
  apply eq_of_forall_lt_iff
  intro j
  rw [lt_min_iff, lt_firstFailure_iff, lt_firstFailure_iff, Nat.lt_succ_iff]
  exact ⟨fun ⟨hj, hw⟩ => ⟨⟨hj.trans h, hw⟩, hj⟩, fun ⟨⟨_, hw⟩, hj⟩ => ⟨hj, hw⟩⟩

theorem firstProb_law (s : Sampling) (d : Test) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ℕ → Prop, firstProb s d n (fun t => ¬ P t) = 1 - firstProb s d n P ∧
      firstProb s d n P ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [eventually_ge_atTop 100] with n hn
  exact fun P => ⟨sampleProb_not s (by omega) (horizon_le_triples hn)
    (fun w => P (firstFailure d w)), sampleProb_mem s _⟩

/-- The rate is the survival function of the first failure up to the censoring point. -/
theorem rate_eq_firstProb (s : Sampling) (d : Test) (hn : 100 ≤ n) (hm : m ≤ horizon n) :
    rate s d n m = firstProb s d n (fun t => m < t) := by
  unfold rate firstProb
  rw [← sampleProb_prefix s (by omega) hm (fun _ => horizon_le_triples hn)]
  refine sampleProb_congr _ fun w => ?_
  simp only [lt_firstFailure_iff]
  exact ⟨fun hw => ⟨hm, hw⟩, fun ⟨_, hw⟩ => hw⟩

/-- Sampling without replacement moves probabilities by at most a collision bound. -/
theorem sampleProb_iid_diff_le (s : Sampling) (hn : 4 ≤ n) (hm : m ≤ horizon n)
    (P : (Fin m → Triple n) → Prop) :
    |sampleProb s P - pr P| ≤ 48 / (n : ℝ) := by
  cases s with
  | iid =>
    simp only [sampleProb, sub_self, abs_zero]
    positivity
  | distinct => exact pr_embedding_diff hn hm P

end Quantum3SAT
