/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreBounds
public import Quantum3SAT.ChainAzuma
public import Quantum3SAT.FullChain
public import Quantum3SAT.FullChainStart

/-! # Concentration for allocation and peeling observables -/
@[expose] public section
open Filter
namespace Quantum3SAT

/-- The threshold in sample size is independent of the density, target
parameter, observation time, and choice of observable in the safe region. -/
theorem score_concentration :
    ∀ᶠ n : ℕ in atTop, ∀ {m H : ℕ} {B : ℝ} {i : ℕ}, Safe n m H → Param B → i ≤ 3*m+H →
      ∀ heavy : Bool, pr (fun w : Toss n m =>
        (n : ℝ) * gap n < |fullScore heavy B n m i (fullState i w) - n * target heavy B|) ≤
          1 / (n : ℝ)^3 := by
  filter_upwards [Chain.azuma (by norm_num : (0 : ℝ) < 10^30)] with n h
  intro m H B i hs hb hi heavy
  have : Nonempty (Fin n) := ⟨⟨0, hs.n_pos⟩⟩
  have hK : i ≤ 3*m + 2*m := hi.trans (Nat.add_le_add_left hs.h_le_two_mul _)
  have hlen : (i : ℝ) ≤ 10^30 * (n : ℝ) :=
    (Nat.cast_le.mpr hi).trans (hs.chain_le.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)))
  exact h (F := fullScore heavy B n m) (full_chain hs.n_pos hK)
    (fullScore_zero hs.n_pos hs.m_pos heavy B) hlen
    (fun j hj w => (score_bounds hs hb (hj.trans_le hi) heavy w).1)
    (fun j hj w => (score_bounds hs hb (hj.trans_le hi) heavy w).2)

/-- The same estimate on the peeling clock, including frozen trajectories. -/
theorem postScore_concentration :
    ∀ᶠ n : ℕ in atTop, ∀ {m h : ℕ} {B : ℝ}, Safe n m h → Param B → ∀ heavy : Bool,
      pr (fun w : Toss n m =>
        (n : ℝ) * gap n < |postScore heavy B n m (peel h w) - n * target heavy B|) ≤
          1 / (n : ℝ)^3 := by
  filter_upwards [score_concentration] with n hn
  intro m j B hs hb heavy
  have h := hn hs hb (le_refl (3*m+j)) heavy
  simpa only [fullScore, fullState_peel, ite_eq_right (by omega : ¬ 3*m+j < 3*m)] using h

/-- A support-only jump estimate suffices for the conditional second moment. -/
theorem Chain.abs_secondMoment_le {Ω S V : Type} [Fintype Ω] [Fintype V]
    {K i : ℕ} {X : ℕ → Ω → S} {p : ℕ → S → V → ℝ} {step : ℕ → S → V → S}
    {F : ℕ → S → ℝ} {C : ℝ} (h : Chain K X p step) (hi : i < K) (w : Ω)
    (hb : ∀ a, 0 < p i (X i w) a → |change step F i (X i w) a| ≤ C) :
    |secondMoment p step F i (X i w)| ≤ C^2 := by
  have h₀ : 0 ≤ secondMoment p step F i (X i w) :=
    Finset.sum_nonneg fun a _ => mul_nonneg (h.nonneg i hi w a) (sq_nonneg _)
  rw [abs_of_nonneg h₀, secondMoment]
  calc
    _ ≤ ∑ a, p i (X i w) a * C^2 := by
      apply Finset.sum_le_sum
      intro a _
      rcases (h.nonneg i hi w a).eq_or_lt with ha | ha
      · simp [← ha]
      · apply mul_le_mul_of_nonneg_left _ ha.le
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb a ha) _
    _ = _ := by rw [← Finset.sum_mul, h.total i hi w, one_mul]

/-- A uniform second moment bound on all actual states, including frozen states. -/
theorem score_secondMoment_le {n m H i : ℕ} {B : ℝ} (hs : Safe n m H) (hB : Param B)
    (hi : i < 3*m+H) (heavy : Bool) (w : Toss n m) :
    |secondMoment (fullProb n m) (fullStep n m) (fullScore heavy B n m) i (fullState i w)| ≤
      (10 : ℝ)^60 := by
  have h := full_chain hs.n_pos (Nat.add_le_add_left hs.h_le_two_mul (3*m))
  exact (h.abs_secondMoment_le hi w (score_bounds hs hB hi heavy w).1).trans (by norm_num)

end Quantum3SAT
