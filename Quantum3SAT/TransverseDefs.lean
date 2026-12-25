/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model

/-! # Simple zeros for product constraints -/
@[expose] public section
namespace Quantum3SAT

variable {I V : Type}

/-- The bilinear pairing of a one-site covector and a local state. -/
noncomputable def pairing (f z : LocalVec) : ℂ := f 0 * z 0 + f 1 * z 1

/-- Nonzero local factors with exactly one vanishing incidence per clause,
and with the vanishing incidences on distinct sites. -/
def Clean (e : I → Finset V) (f : I → V → LocalVec) (z : V → LocalVec) : Prop :=
  (∀ v, z v ≠ 0) ∧ ∃ a : I → V, Function.Injective a ∧
    (∀ i, a i ∈ e i) ∧ ∀ i, ∀ v ∈ e i, pairing (f i v) (z v) = 0 ↔ v = a i

end Quantum3SAT
