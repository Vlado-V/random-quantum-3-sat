/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorCouplePrefix
public import Quantum3SAT.XorCoupleScale

/-! # Uniform coupling of the five tests across clause counts -/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

variable {n m : ℕ}

/-- Full binary rank implies both matching and consistency. Consequently,
each possible binary disagreement is a difference of nested events. -/
theorem xor_disagreement_bound (s : Sampling) (hn : 1000 ≤ n) (m : ℕ) :
    coupledProb s (fun w b => ¬ XorAgreement (n := n) (m := m) w b) ≤
      7548 / n +
      ((rate s .matching n m - sampleProb s (FullBinaryRank (n := n) (m := m))) +
        (coupledProb s (XorConsistent (n := n) (m := m)) -
          sampleProb s (FullBinaryRank (n := n) (m := m)))) := by
  let A := fun w : Fin m → Triple n => fun _ : Fin m → ZMod 2 => ¬ SparseInitial w
  let B := fun w : Fin m → Triple n => fun _ : Fin m → ZMod 2 =>
    SDR (supports w) ∧ ¬ FullBinaryRank w
  let C := fun w : Fin m → Triple n => fun b : Fin m → ZMod 2 =>
    XorConsistent w b ∧ ¬ FullBinaryRank w
  have hA : coupledProb s A ≤ 7548 / n := by
    rw [show coupledProb s A = _ from coupledProb_support s (fun w => ¬ SparseInitial w)]
    exact sampleProb_not_sparseInitial_le s hn m
  have hB : coupledProb s B =
      rate s .matching n m - sampleProb s (FullBinaryRank (n := n) (m := m)) := by
    unfold B
    rw [coupledProb_sub_of_imp s
      (P := fun w _ => FullBinaryRank w) (Q := fun w _ => SDR (supports w))
      (fun _ _ h => h.sdr), coupledProb_support, coupledProb_support]
    rfl
  have hC : coupledProb s C =
      coupledProb s (XorConsistent (n := n) (m := m)) -
      sampleProb s (FullBinaryRank (n := n) (m := m)) := by
    unfold C
    rw [coupledProb_sub_of_imp s
      (P := fun w _ => FullBinaryRank w) (Q := XorConsistent)
      (fun _ b h => h.xorConsistent b), coupledProb_support]
  rw [← hB, ← hC]
  refine le_trans (coupledProb_mono s ?_) ((coupledProb_or_le s A (fun w b => B w b ∨ C w b)).trans
    (add_le_add hA (coupledProb_or_le s B C)))
  intro w b hbad
  by_contra h
  have hs : SparseInitial w := not_not.mp (fun ha => h (Or.inl ha))
  apply hbad
  refine ⟨hs.test sparseCriterion (by omega) .general, hs.test sparseCriterion (by omega) .product,
    ⟨fun hr => hr.sdr, fun hm => ?_⟩, ⟨fun hx => ?_, fun hm => ?_⟩⟩
  · exact not_not.mp fun hr => h (.inr (.inl ⟨hm, hr⟩))
  · have hr : FullBinaryRank w := not_not.mp fun hr => h (.inr (.inr ⟨hx, hr⟩))
    exact hr.sdr
  · have hr : FullBinaryRank w := not_not.mp fun hr => h (.inr (.inl ⟨hm, hr⟩))
    exact hr.xorConsistent b

/-- The probability of disagreement tends to zero uniformly in the chosen
clause count. The five events are compared on the same ordered list. -/
theorem Critical.xor_uniform {ξ : ℝ} (hc : Critical ξ) (s : Sampling) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      coupledProb s (fun w b => ¬ XorAgreement (n := n) (m := m) w b) < ε := by
  intro ε hε
  have he : 0 < ε / 5 := by positivity
  have hq := (hc.xor_matching_window s).uniform hc.alpha_pos hc.sigma_pos
    (prefixLaw_rate s .matching) _ he
  have hr := (hc.xor_window_laws s).1.uniform hc.alpha_pos hc.sigma_pos
    (prefixLaw_fullBinaryRank s) _ he
  have hx := (hc.xor_window_laws s).2.uniform hc.alpha_pos hc.sigma_pos
    (prefixLaw_xorConsistent s) _ he
  have ha := (tendsto_const_div_atTop_nhds_zero_nat (7548:ℝ)).eventually (gt_mem_nhds he)
  filter_upwards [hq, hr, hx, ha, eventually_ge_atTop 1000] with n hq hr hx ha hn m
  refine (xor_disagreement_bound s hn m).trans_lt ?_
  linarith only [ha, (abs_lt.mp (hq m)).2, (abs_lt.mp (hr m)).1, (abs_lt.mp (hx m)).2]

/-- Equivalent success-probability formulation on every nonempty sample space. -/
theorem Critical.xor_uniform_agreement {ξ : ℝ} (hc : Critical ξ) (s : Sampling) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (s = .distinct → m ≤ Fintype.card (Triple n)) →
      1 - ε < coupledProb s (XorAgreement (n := n) (m := m)) := by
  intro ε hε
  filter_upwards [hc.xor_uniform s ε hε, eventually_ge_atTop 3] with n h hn m hm
  specialize h m
  have he : coupledProb s (fun w b => ¬ XorAgreement (n := n) (m := m) w b) =
      1 - coupledProb s (XorAgreement (n := n) (m := m)) := by
    cases s with
    | iid =>
      have : Nonempty (Triple n) := triple_nonempty hn
      exact pr_not (fun z : (Fin m → Triple n) × (Fin m → ZMod 2) => XorAgreement z.1 z.2)
    | distinct =>
      have : Nonempty (Fin m ↪ Triple n) :=
        Function.Embedding.nonempty_of_card_le (by simpa using hm rfl)
      exact pr_not (fun z : (Fin m ↪ Triple n) × (Fin m → ZMod 2) => XorAgreement z.1 z.2)
  rw [he] at h
  exact sub_lt_comm.mp h

end Quantum3SAT
