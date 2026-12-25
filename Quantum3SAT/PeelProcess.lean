/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PeelDefs

/-! # Peeling on labelled slots

At the start of each round choose a singleton from the occupancy vector alone.
Its unique labelled slot determines two cyclically ordered partners. The odd
clock records the intermediate state before the second partner disappears.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

namespace Peeling
variable {n m : ℕ}

abbrev Slot (m : ℕ) := Fin m × Fin 3
abbrev Rows (m : ℕ) := Finset (Fin m)

def slots (S : Rows m) : Finset (Slot m) := S ×ˢ univ

def counts (w : Toss n m) (A : Finset (Slot m)) : Loads n :=
  fun v => (A.filter fun a => w a.1 a.2 = v).card

def partner (u : Slot m) : Slot m := (u.1, u.2 + 1)

def poolOne (S : Rows m) (u : Slot m) := (slots S).erase u
def poolTwo (S : Rows m) (u : Slot m) := (poolOne S u).erase (partner u)

theorem has_slot (w : Toss n m) (S : Rows m) (h : ∃ v, tossLoad w S v = 1) :
    ∃ a : Slot m, a ∈ slots S ∧ w a.1 a.2 = PeelState.chosen (tossLoad w S) h := by
  have h1 : tossLoad w S (PeelState.chosen (tossLoad w S) h) = 1 := Classical.choose_spec h
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (tossSlots w S _).card from h1.symm ▸ Nat.zero_lt_one)
  exact ⟨a, mem_filter.mp ha⟩

def pick (w : Toss n m) (S : Rows m) : Option (Slot m) :=
  if h : ∃ v, tossLoad w S v = 1 then some (Classical.choose (has_slot w S h)) else none

def live (w : Toss n m) : ℕ → Rows m
  | 0 => univ
  | t + 1 =>
    let S := live w t
    match pick w S with
    | none => S
    | some u => S.erase u.1

def before (w : Toss n m) (S : Rows m) : PeelState n :=
  ⟨2 * (m - S.card), tossLoad w S⟩

def between (w : Toss n m) (S : Rows m) (u : Slot m) : PeelState n :=
  ⟨2 * (m - S.card) + 1, counts w (poolTwo S u)⟩

end Peeling

open Peeling

/-- The exploration on the original uniform assignments, stopped as soon as
there is no singleton to expose. Only partner draws advance the clock. -/
def peel {n m : ℕ} (h : ℕ) (w : Toss n m) : PeelState n :=
  let S := live w (h / 2)
  if h % 2 = 0 then before w S else
    match pick w S with
    | none => before w S
    | some u => between w S u

end
end Quantum3SAT
