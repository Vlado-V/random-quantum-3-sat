/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDual
public import Quantum3SAT.HigherPerturbChart

/-! # Continuation of clean product solutions in arbitrary local dimensions -/

@[expose] public section
open Filter Topology
namespace Quantum3SAT.LocalDim

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {q : V → ℕ}
    {e : I → Finset V} {f : I → Factors q} {z : Factors q} {a : I → V}

/-- In general position each clean assignment gives a continuous choice of
product solutions near the product instance, allowing arbitrary changes of
the coefficients on the given supports. -/
theorem exists_solution_branch (ht : GeneralPosition e f) (ha : Assignment q e a)
    (hz : Clean e f a z) :
    ∃ Z : (I → Vec q) → Factors q, ContinuousAt Z (prodRows e f) ∧
    Z (prodRows e f) = z ∧ ∀ᶠ c in 𝓝 (prodRows e f), pureState (Z c) ∈ solution e (rows q e c) :=
  solution_branch_of_directions ha hz (ht.exists_direction ha)

end Quantum3SAT.LocalDim
