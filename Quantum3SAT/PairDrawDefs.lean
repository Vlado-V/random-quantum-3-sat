/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Mixture
public import Quantum3SAT.TransferDefs

/-! # Two-choice allocations and tree components -/
@[expose] public section
open Finset Filter
open scoped Classical
namespace Quantum3SAT
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq V] [Fintype V] {n m : ℕ}

/-- Ordered draws before removing loops and repeated pairs. -/
abbrev PairDraw (n m : ℕ) := Fin m → Fin 2 → Fin n

def pairEnds (w : I → Fin 2 → V) (i : I) : Finset V := univ.image (w i)

/-- Rows meeting a set of sites. -/
def touching (e : I → Finset V) (S : Finset V) := univ.filter fun i => ¬ Disjoint (e i) S

/-- A minimal deficient set on the site side of the incidence relation. -/
def TreePart (e : I → Finset V) (S : Finset V) : Prop :=
  (touching e S).card < S.card ∧ ∀ T : Finset V, T ⊂ S → T.card ≤ (touching e T).card

/-- Tree components including isolated vertices. -/
def treeParts (e : I → Finset V) : Finset (Finset V) :=
  univ.filter (TreePart e)

/-- Success probability for a uniform pair at every position. -/
def pairRate (s : Sampling) (d : Test) (n m : ℕ) :=
  mixtureProb (n := n) (d := fun _ : Fin m => 2) s
    (fun w => d.holds (mixSupports w))

end
end Quantum3SAT
