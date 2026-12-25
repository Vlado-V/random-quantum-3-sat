/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocDefs

/-! # The two-core of an ordered allocation

Loads always count slots, so a repeated endpoint contributes its multiplicity.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators
namespace Quantum3SAT
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

def tossSlots (w : I → Fin 3 → V) (S : Finset I) (v : V) : Finset (I × Fin 3) :=
  (S ×ˢ univ).filter fun p => w p.1 p.2 = v

def tossLoad (w : I → Fin 3 → V) (S : Finset I) (v : V) : ℕ := (tossSlots w S v).card

def IsStable (w : I → Fin 3 → V) (S : Finset I) : Prop := ∀ v, tossLoad w S v ≠ 1

noncomputable def coreRows (w : I → Fin 3 → V) : Finset I :=
  univ.filter fun i => ∃ S, i ∈ S ∧ IsStable w S

noncomputable def coreBins (w : I → Fin 3 → V) : Finset V :=
  (coreRows w).biUnion (allocEnds w)

noncomputable def coreM (w : I → Fin 3 → V) : ℕ := (coreRows w).card

noncomputable def coreN (w : I → Fin 3 → V) : ℕ := (coreBins w).card

end Quantum3SAT
