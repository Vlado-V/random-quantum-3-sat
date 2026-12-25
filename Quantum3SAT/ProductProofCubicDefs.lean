/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model

/-! # The exact obstruction to product spanning on qubits -/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {I V : Type} [Fintype V] [DecidableEq V]

/-- Exclude exactly one fewer heavy sites than clauses in any admissible
subfamily of size at least two. -/
def NoObstruction (e : I → Finset V) : Prop :=
  ∀ S : Finset I, 2 ≤ S.card → (∀ v, deg e S v ≠ 2) → (heavy e S).card + 1 ≠ S.card

end Quantum3SAT
