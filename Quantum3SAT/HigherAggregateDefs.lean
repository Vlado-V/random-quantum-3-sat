/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherBoundarySigns
public import Mathlib.Order.Prod.Lex.Basic

/-! # Projecting incidence flags onto clauses

Ordering the flags lexicographically makes the owner map monotone.
Only faces on which the map is injective contribute to the projected chain.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim
noncomputable section

variable {J I A : Type} [Fintype J] [LinearOrder J] [Fintype I] [LinearOrder I]
  [AddCommGroup A] [Module ℂ A]

theorem exists_flag_order (I V : Type) :
    ∃ (_ : LinearOrder I) (_ : LinearOrder (I × V)), Monotone (@Prod.fst I V) := by
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let : LinearOrder (I × V) := LinearOrder.lift' toLex toLex.injective
  refine ⟨inferInstance, inferInstance, ?_⟩
  exact fun {a b} h => Prod.Lex.monotone_fst (toLex a) (toLex b) h

def aggregate (p : J → I) (c : Finset J → A) (F : Finset I) : A :=
  ∑ T ∈ univ.filter (fun T : Finset J => T.image p = F ∧ T.card = F.card), c T

end
end Quantum3SAT.LocalDim
