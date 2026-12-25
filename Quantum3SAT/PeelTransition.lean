/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PeelExchange
public import Quantum3SAT.PeelPool

/-! # The two successive partner transitions -/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

namespace Peeling
variable {n m : ℕ}

variable {S : Rows m} {u : Slot m} {t : ℕ} {w : Toss n m}

theorem before_hit (hp : pick w S = some u) :
    (before w S).hit (w (partner u).1 (partner u).2) = between w S u := by
  rw [PeelState.hit, ite_eq_left (before_active_some hp), before_pool hp,
    ← counts_erase w (partner_mem (pick_mem hp))]
  rfl

theorem between_hit (hu : u ∈ slots S) :
    (between w S u).hit (w (partner (partner u)).1 (partner (partner u)).2) =
      before w (S.erase u.1) := by
  rw [PeelState.hit, ite_eq_left (between_active w S u), between_pool,
    ← counts_erase w (second_mem hu), poolTwo_erase, counts_slots]
  have hs := mem_slots.mp hu
  have hc : S.card ≤ m := by simpa using card_le_univ S
  have hp := card_pos.mpr ⟨_,hs⟩
  unfold between before
  rw [card_erase_of_mem hs]
  congr 1
  change 2 * (m - S.card) + 1 + 1 = 2 * (m - (S.card - 1))
  omega

theorem fibre_even (hu : u ∈ slots S) (f : PeelState n → ℝ) :
    ∑ w ∈ fibre n t S (some u), f (peel (2*t+1) w) =
    ∑ w ∈ fibre n t S (some u),
      ∑ v, (peel (2*t) w).prob v * f ((peel (2*t) w).hit v) := by
  have hX : ∀ w ∈ fibre n t S (some u),
      (before w S).active ∧ (before w S).pool = counts w (poolOne S u) := by
    intro w hw
    obtain ⟨_,hp⟩ := mem_fibre.mp hw
    exact ⟨before_active_some hp, before_pool hp⟩
  have hs : ∀ b ∈ poolOne S u, ∀ w : Toss n m, before (swap (partner u) b w) S = before w S := by
    intro b hb w
    unfold before
    rw [tossLoad_swap w (mem_of_mem_erase (partner_mem hu)) (mem_of_mem_erase hb)]
  refine Eq.trans ?_ ((partner_weight (Subset.rfl : poolOne S u ⊆ poolOne S u) (partner_mem hu)
    (fun w => before w S) hX hs f).trans ?_)
  · refine sum_congr rfl fun w hw => ?_
    obtain ⟨hS,hp⟩ := mem_fibre.mp hw
    subst S
    rw [peel_odd_some hp, before_hit hp]
  · refine sum_congr rfl fun w hw => ?_
    rw [peel_even, (mem_fibre.mp hw).1]

theorem fibre_odd (hu : u ∈ slots S) (f : PeelState n → ℝ) :
    ∑ w ∈ fibre n t S (some u), f (peel (2*t+1+1) w) =
    ∑ w ∈ fibre n t S (some u),
      ∑ v, (peel (2*t+1) w).prob v * f ((peel (2*t+1) w).hit v) := by
  have hA : poolTwo S u ⊆ poolOne S u := erase_subset _ _
  have hX : ∀ w ∈ fibre n t S (some u),
      (between w S u).active ∧ (between w S u).pool = counts w (poolTwo S u) :=
    fun _ _ => ⟨between_active _ _ _, between_pool _ _ _⟩
  have hs : ∀ b ∈ poolTwo S u, ∀ w : Toss n m,
      between (swap (partner (partner u)) b w) S u = between w S u := by
    intro b hb w
    unfold between
    rw [counts_swap w (second_mem hu) hb]
  refine Eq.trans ?_ ((partner_weight hA (second_mem hu) (fun w => between w S u) hX hs f).trans ?_)
  · refine sum_congr rfl fun w hw => ?_
    obtain ⟨hS,hp⟩ := mem_fibre.mp hw
    subst S
    rw [show 2*t+1+1 = 2*(t+1) by omega, peel_even, live_succ_some hp, between_hit hu]
  · refine sum_congr rfl fun w hw => ?_
    obtain ⟨hS,hp⟩ := mem_fibre.mp hw
    subst S
    rw [peel_odd_some hp]

theorem stopped_step (hn : 0 < n) (h : ℕ) (w : Toss n m) (hstop : 2 * (m - coreM w) ≤ h)
    (f : PeelState n → ℝ) :
    f (peel (h+1) w) = ∑ v, (peel h w).prob v * f ((peel h w).hit v) := by
  have hi : ¬(peel h w).active := by rw [peel_active]; omega
  simp only [PeelState.hit, hi, ↓reduceIte, ← sum_mul, peel_prob_total hn, one_mul]
  rw [peel_stopped (h+1) w (by omega), peel_stopped h w hstop]

theorem transition (hn : 0 < n) (m h : ℕ) (f : PeelState n → ℝ) :
    ∑ w : Toss n m, f (peel (h+1) w) =
    ∑ w : Toss n m, ∑ v, (peel h w).prob v * f ((peel h w).hit v) := by
  rw [sum_fibres (h / 2) (fun w : Toss n m => f (peel (h+1) w)),
    sum_fibres (h / 2) (fun w : Toss n m => ∑ v, (peel h w).prob v * f ((peel h w).hit v))]
  refine sum_congr rfl fun S _ => sum_congr rfl fun o _ => ?_
  cases o with
  | none =>
    refine sum_congr rfl fun w hw => ?_
    obtain ⟨hS,hp⟩ := mem_fibre.mp hw
    subst S
    have hle := live_none_le hp
    exact stopped_step hn h w (by omega) f
  | some u =>
    by_cases hu : u ∈ slots S
    · obtain ⟨t,rfl|rfl⟩ := split_clock h
      · rw [show 2*t/2 = t by omega]
        exact fibre_even hu f
      · rw [show (2*t+1)/2 = t by omega]
        exact fibre_odd hu f
    · exact sum_congr rfl fun w hw => (hu (pick_mem (mem_fibre.mp hw).2)).elim

end Peeling
end
end Quantum3SAT
