/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransferPath
public import Quantum3SAT.Slots
public import Quantum3SAT.Ratio

/-! # Finite-size comparison for all list lengths

The independent model costs at most `7500 / n` for the sparsity exception.
Changing to an ordered sample without replacement costs at most `48 / n`.
A single exceptional set controls all prefixes and hence all events depending
on the first failure. -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {n m b : ℕ}

/-- Independent triples satisfy the sparse-subfamily condition with high probability. -/
theorem pr_not_sparse_le (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    pr (fun w : Fin m → Triple n => ¬ Sparse (supports w)) ≤ 7500 / n :=
  (pr_not_sparse_le_sum (by omega)).trans (slotBound_sum_le hn hm _)

theorem sampleProb_not_sparse_le (s : Sampling) (hn : 1000 ≤ n) (hm : m ≤ horizon n) :
    sampleProb s (fun w : Fin m → Triple n => ¬ Sparse (supports w)) ≤ 7548 / n := by
  have hr := (abs_le.mp (sampleProb_iid_diff_le s (by omega) hm
    (fun w : Fin m → Triple n => ¬ Sparse (supports w)))).2
  rw [show (7548:ℝ) = 7500 + 48 by norm_num, add_div]
  linarith [pr_not_sparse_le hn hm]

/-- The bound remains valid if the larger space of ordered distinct lists is empty. -/
theorem sampleProb_prefix_le (s : Sampling) (hn : 3 ≤ n) (h : m ≤ b)
    (P : (Fin m → Triple n) → Prop) :
    sampleProb s (fun w : Fin b → Triple n => P (fun i => w (Fin.castLE h i))) ≤
      sampleProb s P := by
  by_cases hb : s = .distinct → b ≤ Fintype.card (Triple n)
  · exact (sampleProb_prefix s hn h hb P).le
  obtain ⟨rfl, hlt⟩ := not_imp.mp hb
  have hemp (w : Fin b ↪ Triple n) : False := hlt (by simpa using Fintype.card_le_of_embedding w)
  unfold sampleProb
  rw [(pr_eq_zero_iff _).mpr (fun w _ => hemp w)]
  exact pr_nonneg _

theorem sampleProb_not_sparseInitial_le (s : Sampling) (hn : 1000 ≤ n) (m : ℕ) :
    sampleProb s (fun w : Fin m → Triple n => ¬ SparseInitial w) ≤ 7548 / n :=
  (sampleProb_prefix_le s (by omega) (min_le_left m (horizon n))
    (fun w : Fin (min m (horizon n)) → Triple n => ¬ Sparse (supports w))).trans
      (sampleProb_not_sparse_le s hn (min_le_right _ _))

theorem sampleProb_of_sparse (s : Sampling) (hn : 1000 ≤ n) (hm : m ≤ horizon n)
    {P : (Fin m → Triple n) → Prop} (hP : ∀ w, Sparse (supports w) → P w) :
    1 - 7548 / (n:ℝ) ≤ sampleProb s P := by
  have hp := (sampleProb_mono s fun w => mt (hP w)).trans (sampleProb_not_sparse_le s hn hm)
  rw [sampleProb_not s (by omega) (hm.trans (horizon_le_triples (by omega)))] at hp
  linarith

/-- Uniform comparison, including lengths greater than the horizon. -/
theorem rate_diff_le (hc : SparseCriterion) (s : Sampling) (d : Test)
    (hn : 1000 ≤ n) (m : ℕ) :
    |rate s d n m - rate s .matching n m| ≤ 7548 / n :=
  (sampleProb_diff_le s (fun w : Fin m → Triple n => ¬ SparseInitial w)
    (fun _ hw => (not_not.mp hw).test hc (by omega) d)).trans
      (sampleProb_not_sparseInitial_le s hn m)

/-- Total variation comparison on the first failure of any finite list. -/
theorem firstFailure_diff_le (hc : SparseCriterion) (s : Sampling) (d : Test)
    (hn : 1000 ≤ n) (m : ℕ) (P : ℕ → Prop) :
    |sampleProb s (fun w : Fin m → Triple n => P (firstFailure d w)) -
      sampleProb s (fun w : Fin m → Triple n => P (firstFailure .matching w))| ≤ 7548 / n := by
  refine (sampleProb_diff_le s (fun w => ¬ SparseInitial w) ?_).trans
    (sampleProb_not_sparseInitial_le s hn m)
  intro w hw
  rw [(not_not.mp hw).firstFailure_eq hc (by omega) d]

theorem firstProb_diff_le (hc : SparseCriterion) (s : Sampling) (d : Test)
    (hn : 1000 ≤ n) (P : ℕ → Prop) :
    |firstProb s d n P - firstProb s .matching n P| ≤ 7548 / n :=
  firstFailure_diff_le hc s d hn (horizon n) P

/-- The same matching law works for both sampling models. -/
theorem rate_iid_diff_le (hc : SparseCriterion) (s : Sampling) (d : Test)
    (hn : 1000 ≤ n) (m : ℕ) :
    |rate s d n m - rate .iid .matching n m| ≤ 7548 / n := by
  by_cases hm : m ≤ horizon n
  · have ha : |rate s d n m - rate .iid d n m| ≤ 48 / n :=
      sampleProb_iid_diff_le s (by omega) hm _
    have hb : |rate .iid d n m - rate .iid .matching n m| ≤ 7500 / n :=
      (pr_diff_le (fun w : Fin m → Triple n => ¬ Sparse (supports w))
        (fun _ hw => hc.test d (not_not.mp hw))).trans (pr_not_sparse_le hn hm)
    refine (abs_sub_le _ (rate .iid d n m) _).trans ((add_le_add ha hb).trans ?_)
    rw [← add_div]
    norm_num
  have hl : n < m := by unfold horizon at hm; omega
  rw [rate_matching_zero .iid hl, ← rate_matching_zero s hl]
  exact rate_diff_le hc s d hn m

end Quantum3SAT
