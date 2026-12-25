/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PeelProcess
public import Quantum3SAT.CoreLawBasic

/-! # Singleton choices and the remaining labelled slots -/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

namespace Peeling
variable {n m : ℕ}

variable {w : Toss n m} {S : Rows m} {u : Slot m}

theorem counts_slots (w : Toss n m) (S : Rows m) :
    counts w (slots S) = tossLoad w S := rfl

@[simp] theorem mem_slots : u ∈ slots S ↔ u.1 ∈ S := by simp [slots]

theorem slots_card (S : Rows m) : (slots S).card = 3 * S.card := by
  simp [slots, mul_comm]

theorem counts_erase (w : Toss n m) {A : Finset (Slot m)} (hu : u ∈ A) :
    counts w (A.erase u) = PeelState.dropBall (counts w A) (w u.1 u.2) := by
  funext v
  unfold counts PeelState.dropBall
  rw [filter_erase]
  split
  · rename_i e
    exact card_erase_of_mem (mem_filter.mpr ⟨hu, e.symm⟩)
  · rename_i e
    rw [erase_eq_of_notMem (fun h => e (mem_filter.mp h).2.symm)]

theorem counts_sum (w : Toss n m) (A : Finset (Slot m)) :
    ∑ v, counts w A v = A.card := by
  simpa [counts] using sum_fiberwise A (fun a => w a.1 a.2) (fun _ => (1 : ℕ))

theorem partner_mem (hu : u ∈ slots S) : partner u ∈ poolOne S u := by
  refine mem_erase.mpr ⟨?_, mem_slots.mpr ((mem_slots (u := u)).mp hu)⟩
  intro h
  exact (by decide : ∀ k : Fin 3, k + 1 ≠ k) u.2 (congrArg Prod.snd h)

theorem second_mem (hu : u ∈ slots S) : partner (partner u) ∈ poolTwo S u := by
  have hp : partner u ∈ slots S := mem_of_mem_erase (partner_mem hu)
  refine mem_erase.mpr ⟨(mem_erase.mp (partner_mem hp)).1, mem_erase.mpr
    ⟨?_, mem_slots.mpr ((mem_slots (u := u)).mp hu)⟩⟩
  intro h
  exact (by decide : ∀ k : Fin 3, k + 1 + 1 ≠ k) u.2 (congrArg Prod.snd h)

theorem poolTwo_erase (S : Rows m) (u : Slot m) :
    (poolTwo S u).erase (partner (partner u)) = slots (S.erase u.1) := by
  ext a
  simp only [poolTwo, poolOne, mem_erase, mem_slots]
  constructor
  · rintro ⟨h₂,h₁,h₀,hS⟩
    refine ⟨fun e => ?_, hS⟩
    rcases (by decide : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 1 + 1)
      a.2 u.2 with h | h | h
    · exact h₀ (Prod.ext e h)
    · exact h₁ (Prod.ext e h)
    · exact h₂ (Prod.ext e h)
  · rintro ⟨e,hS⟩
    have hf : ∀ x : Slot m, x.1 = u.1 → a ≠ x := by
      intro x hx ha
      exact e ((congrArg Prod.fst ha).trans hx)
    exact ⟨hf _ rfl, hf _ rfl, hf _ rfl, hS⟩

theorem pick_none : pick w S = none ↔ IsStable w S := by
  simp [pick, IsStable]

theorem pick_spec (hp : pick w S = some u) :
    u ∈ slots S ∧ ∃ h : ∃ v, tossLoad w S v = 1,
      w u.1 u.2 = PeelState.chosen (tossLoad w S) h := by
  unfold pick at hp
  split at hp
  · rename_i h
    cases Option.some.inj hp
    exact ⟨(Classical.choose_spec (has_slot w S h)).1,
      h, (Classical.choose_spec (has_slot w S h)).2⟩
  · contradiction

theorem pick_mem (hp : pick w S = some u) : u ∈ slots S := (pick_spec hp).1

theorem pick_one (hp : pick w S = some u) : tossLoad w S (w u.1 u.2) = 1 := by
  obtain ⟨h,he⟩ := (pick_spec hp).2
  rw [he]
  exact Classical.choose_spec h

theorem live_succ_none {t : ℕ} (h : pick w (live w t) = none) :
    live w (t+1) = live w t := by simp [live, h]

theorem live_succ_some {t : ℕ} (h : pick w (live w t) = some u) :
    live w (t+1) = (live w t).erase u.1 := by simp [live, h]

theorem before_active : (before w S).active ↔ ∃ v, tossLoad w S v = 1 := by
  simp [PeelState.active, before]

theorem before_active_some (h : pick w S = some u) : (before w S).active :=
  before_active.mpr ⟨_, pick_one h⟩

theorem before_inactive (h : pick w S = none) : ¬(before w S).active := by
  rw [before_active]
  exact fun ⟨v,hv⟩ => pick_none.mp h v hv

theorem between_active (w : Toss n m) (S : Rows m) (u : Slot m) :
    (between w S u).active := by
  left
  change (2 * (m - S.card) + 1) % 2 = 1
  omega

theorem before_pool (hp : pick w S = some u) :
    (before w S).pool = counts w (poolOne S u) := by
  obtain ⟨hu,h,e⟩ := pick_spec hp
  rw [poolOne, counts_erase w hu, counts_slots, e]
  simp [PeelState.pool, before, h]

theorem between_pool (w : Toss n m) (S : Rows m) (u : Slot m) :
    (between w S u).pool = counts w (poolTwo S u) := by
  have hc : (between w S u).clock % 2 = 1 := by
    change (2 * (m - S.card) + 1) % 2 = 1
    omega
  rw [PeelState.pool, ite_eq_left hc]
  rfl

theorem peel_even (t : ℕ) (w : Toss n m) :
    peel (2*t) w = before w (live w t) := by
  simp [peel]

theorem peel_odd_some {t : ℕ} (h : pick w (live w t) = some u) :
    peel (2*t+1) w = between w (live w t) u := by
  simp [peel, show (2*t+1)/2 = t by omega, show (2*t+1)%2 = 1 by omega, h]

theorem peel_odd_none {t : ℕ} (h : pick w (live w t) = none) :
    peel (2*t+1) w = before w (live w t) := by
  simp [peel, show (2*t+1)/2 = t by omega, show (2*t+1)%2 = 1 by omega, h]

end Peeling
end
end Quantum3SAT
