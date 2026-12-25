/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.Chain
public import Quantum3SAT.CoreDefs
public import Mathlib.Data.Finset.Max

/-! # Successive partner draws in the peeling process -/
@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

abbrev Loads (n : ℕ) := Fin n → ℕ

structure PeelState (n : ℕ) where
  clock : ℕ
  load : Loads n

namespace PeelState
variable {n : ℕ} (s : PeelState n)

def active : Prop := s.clock % 2 = 1 ∨ ∃ v, s.load v = 1

def chosen (b : Loads n) (h : ∃ v, b v = 1) := Classical.choose h

def dropBall (b : Loads n) (v : Fin n) : Loads n :=
  fun u => if u = v then b u - 1 else b u

def pool : Loads n :=
  if s.clock % 2 = 1 then s.load else
    if h : ∃ v, s.load v = 1 then dropBall s.load (chosen s.load h) else s.load

def prob (v : Fin n) : ℝ :=
  if s.active then (s.pool v : ℝ) / ∑ u, (s.pool u : ℝ) else 1 / n

def hit (v : Fin n) : PeelState n :=
  if s.active then ⟨s.clock + 1, dropBall s.pool v⟩ else s

def initial {m : ℕ} (w : Toss n m) : PeelState n :=
  ⟨0, tossLoad w univ⟩

def final {m : ℕ} (w : Toss n m) : PeelState n :=
  ⟨2 * (m - coreM w), tossLoad w (coreRows w)⟩

end PeelState
end
end Quantum3SAT
