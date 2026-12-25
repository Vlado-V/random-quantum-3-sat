/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model

/-! # Loopless multigraphs with indexed edges -/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]

/-- Each edge joins two distinct sites, and each unordered pair occurs at most twice. -/
def PairFamily (e : I → Finset V) : Prop :=
  (∀ i, (e i).card = 2) ∧ ∀ E : Finset V, (univ.filter fun i => e i = E).card ≤ 2

/-- A nonempty graph with an edge across every nontrivial cut. -/
def PairConnected (e : I → Finset V) : Prop :=
  Nonempty V ∧ ∀ S : Finset V, S.Nonempty → S ≠ univ →
    ∃ i a b, a ∈ S ∧ b ∉ S ∧ a ∈ e i ∧ b ∈ e i

end Quantum3SAT
