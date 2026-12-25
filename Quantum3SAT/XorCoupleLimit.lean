/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorCoupleProb
public import Quantum3SAT.XorRankProb
public import Quantum3SAT.XorCondition
public import Quantum3SAT.LimitsMoving

/-! # Transferring the binary comparison to triples of distinct vertices -/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

variable {m : ℕ → ℕ}

/-- The raw model allows repeated endpoints inside any row. Conditioning
away these repetitions preserves the vanishing error, since the conditioning
event has probability bounded away from zero. -/
theorem xor_disagreement_of_raw (s : Sampling) (hm : ∀ᶠ n in atTop, m n ≤ horizon n)
    (hraw : Tendsto (fun n => pr (fun z : Toss n (m n) × (Fin (m n) → ZMod 2) =>
      ¬ ((¬ xorBad z.1 ↔ SDR (ends z.1)) ∧
        (xorSolvable z.1 z.2 ↔ SDR (ends z.1))))) atTop (𝓝 0)) :
    Tendsto (fun n => coupledProb s
      (fun w b => ¬ XorAgreement (n := n) (m := m n) w b)) atTop (𝓝 0) := by
  let Q := fun n (z : (Fin (m n) → Triple n) × (Fin (m n) → ZMod 2)) =>
    XorError z.1 z.2
  have hq : Tendsto (fun n => pr (Q n)) atTop (𝓝 0) := by
    refine tendsto_triple_condition (m := m) (B := fun n => Fin (m n) → ZMod 2)
      (Q := Q) hm hraw ?_
    intro n u t b hu
    dsimp only [Q, XorError]
    rw [fullBinaryRank_iff hu.symm, xorConsistent_iff hu.symm, hu]
    exact id
  have hq' := hq.add (tendsto_const_div_atTop_nhds_zero_nat (7500:ℝ))
  rw [zero_add] at hq'
  let R := fun n (z : (Fin (m n) → Triple n) × (Fin (m n) → ZMod 2)) =>
    ¬ XorAgreement z.1 z.2
  have hr : Tendsto (fun n => pr (R n)) atTop (𝓝 0) := by
    refine pr_tendsto_zero ?_ hq'
    filter_upwards [hm, eventually_ge_atTop 1000] with n hn hn'
    exact iid_xor_disagreement_le hn' hn
  cases s with
  | iid => exact hr
  | distinct =>
    simp only [coupledProb]
    exact tendsto_embedding_prod_zero (m := m) (B := fun n => Fin (m n) → ZMod 2)
      (Q := R) hm hr

theorem xor_agreement_of_disagreement (s : Sampling)
    (hm : ∀ᶠ n in atTop, m n ≤ horizon n)
    (h : Tendsto (fun n => coupledProb s
      (fun w b => ¬ XorAgreement (n := n) (m := m n) w b)) atTop (𝓝 0)) :
    Tendsto (fun n => coupledProb s (XorAgreement (n := n) (m := m n))) atTop (𝓝 1) := by
  have h' := h.const_sub 1
  rw [sub_zero] at h'
  refine h'.congr' ?_
  filter_upwards [hm, eventually_ge_atTop 100] with n hn hn'
  rw [coupledProb_not s hn' hn XorAgreement, sub_sub_cancel]

/-- Any event agreeing with the matching test on the joint event inherits
the same limiting success probability. -/
theorem xor_tendsto_of_agreement (s : Sampling) {p : ℝ}
    (hs : Tendsto (fun n => rate s .matching n (m n)) atTop (𝓝 p))
    (hbad : Tendsto (fun n => coupledProb s
      (fun w b => ¬ XorAgreement (n := n) (m := m n) w b)) atTop (𝓝 0))
    (P : (n : ℕ) → (Fin (m n) → Triple n) → (Fin (m n) → ZMod 2) → Prop)
    (hP : ∀ n w b, XorAgreement w b → (P n w b ↔ SDR (supports w))) :
    Tendsto (fun n => coupledProb s (P n)) atTop (𝓝 p) := by
  refine hs.congr_dist ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbad
    (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards with n
  rw [dist_comm, Real.dist_eq, rate, ← coupledProb_support]
  exact coupledProb_diff_le s _ (fun w b h => hP n w b (not_not.mp h))

end Quantum3SAT
