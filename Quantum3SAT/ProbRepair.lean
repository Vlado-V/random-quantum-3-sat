/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProbRepairCoupling
public import Quantum3SAT.ProbRepairCost
public import Quantum3SAT.ProbRepairDefs
public import Quantum3SAT.TransferDefs

/-!
# Matching probabilities after repairing repeated endpoints

A matching of the endpoint throws remains a matching after repair. In
the opposite direction, the new vertices can compensate for a Hall
deficiency of at most the total repair cost. The resulting probability
bounds give a squeeze between two events on the raw endpoint space.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

variable {n m : ℕ}

/-- For every set of rows simultaneously, a matching of enlarged supports
can use at most `repairCost w` vertices outside the old neighborhood. -/
theorem hall_le_repairCost {w : Toss n m} {v : Fin m → Triple n}
    (he : ∀ i, ends w i ⊆ supports v i) (h : SDR (supports v)) (S : Finset (Fin m)) :
    S.card ≤ (S.biUnion (ends w)).card + repairCost w := by
  obtain ⟨a, ha, ham⟩ := h
  let added (i : Fin m) := supports v i \ ends w i
  have hc (i : Fin m) : (added i).card = 3 - (ends w i).card := by
    rw [show added i = supports v i \ ends w i by rfl, card_sdiff_of_subset (he i)]
    exact congrArg (· - (ends w i).card) (v i).property
  have hm : Set.MapsTo a ↑S ↑(S.biUnion (ends w) ∪ univ.biUnion added) := by
    intro i hi
    apply mem_union.mpr
    by_cases he' : a i ∈ ends w i
    · exact Or.inl (mem_biUnion.mpr ⟨i, hi, he'⟩)
    · exact Or.inr (mem_biUnion.mpr ⟨i, mem_univ _, mem_sdiff.mpr ⟨ham i, he'⟩⟩)
  refine (card_le_card_of_injOn a hm ha.injOn).trans ((card_union_le _ _).trans ?_)
  apply Nat.add_le_add_left
  refine card_biUnion_le.trans ?_
  simp only [hc, repairCost, le_refl]

theorem rawSDR_le_rate (hn : 3 ≤ n) : rawSDR n m ≤ rate .iid .matching n m := by
  change pr (fun w : Toss n m => SDR (ends w)) ≤
    pr (fun v : Fin m → Triple n => SDR (supports v))
  rw [← pr_rawToss, ← pr_repaired hn]
  apply pr_mono
  rintro z ⟨a, ha, ham⟩
  exact ⟨a, ha, fun i => ends_subset_repaired hn z i (ham i)⟩

theorem rate_le_rawNearSDR (hn : 3 ≤ n) (hcut : 0 < fourthCut n) :
    rate .iid .matching n m ≤ rawNearSDR n m + (3 * m / (n:ℝ)) / fourthCut n := by
  let good (w : Toss n m) := ∀ S : Finset (Fin m),
    S.card ≤ (S.biUnion (ends w)).card + fourthCut n
  let bad (w : Toss n m) := fourthCut n ≤ repairCost w
  calc
    _ = pr (fun z : RepairSpace n m => SDR (supports (repaired hn z))) :=
      (pr_repaired hn (fun v : Fin m → Triple n => SDR (supports v))).symm
    _ ≤ pr (fun z : RepairSpace n m => good (rawToss z) ∨ bad (rawToss z)) := by
      apply pr_mono
      intro z h
      by_cases hb : bad (rawToss z)
      · exact Or.inr hb
      refine Or.inl fun S => (hall_le_repairCost (ends_subset_repaired hn z) h S).trans ?_
      exact Nat.add_le_add_left (Nat.le_of_not_ge hb) _
    _ = pr (fun w => good w ∨ bad w) := pr_rawToss (fun w => good w ∨ bad w)
    _ ≤ pr good + pr bad := pr_or_le good bad
    _ ≤ _ := add_le_add le_rfl (pr_repairCost_le (by omega : 0 < n) hcut)

theorem gaussianWindow_repair {α σ : ℝ} (h : GaussianWindow rawSDR α σ)
    (hnear : GaussianWindow rawNearSDR α σ) : GaussianWindow (rate .iid .matching) α σ := by
  intro m x hx
  have hcost : Tendsto (fun n => (3 * m n / (n:ℝ)) / fourthCut n) atTop (𝓝 0) := by
    have hc : Tendsto (fun n => (fourthCut n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp fourthCut_tendsto_atTop
    simpa only [mul_div_assoc] using
      ((tendsto_density_of_centeredCount hx).const_mul 3).div_atTop hc
  have hu := (hnear m x hx).add hcost
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h m x hx) hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact rawSDR_le_rate hn
  · filter_upwards [eventually_ge_atTop 3, fourthCut_tendsto_atTop.eventually
      (eventually_gt_atTop 0)] with n hn hcut
    exact rate_le_rawNearSDR hn hcut

end Quantum3SAT
