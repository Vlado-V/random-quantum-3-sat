/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model

/-!
# A cubic instance as a directed graph

Identify sites with their matched clauses. Each site points to its other two
clauses. A word chooses one outgoing edge at each vertex.
-/
@[expose] public section
namespace Quantum3SAT
variable {I : Type}

def Compatible [DecidableEq I] (e : I → Finset I) (out : I → Bit → I) : Prop :=
  (∀ v, Function.Injective (out v)) ∧ (∀ v b, out v b ≠ v) ∧
  ∀ i v, v ∈ e i ↔ i = v ∨ ∃ b, out v b = i

/-- The value is unchanged when flipping the outgoing edge at a vertex
that no edge of the current word enters. -/
def FlipInvariant (out : I → Bit → I) (ψ : Vec I) : Prop :=
  ∀ (a b : Word I) (v : I), (∀ w, out w (a w) ≠ v) →
    (∀ w, w ≠ v → a w = b w) → ψ a = ψ b

/-- A nonempty set of vertices cannot drain through one vertex with both
outgoing neighbors outside, when every outside vertex has an exit. -/
def NoTrap (out : I → Bit → I) : Prop :=
  ∀ (F : Finset I) (v : I), v ∈ F →
    (∀ u ∈ F, u ≠ v → ∀ b, out u b ∈ F) →
    (∀ b, out v b ∉ F) →
    (∀ u ∉ F, ∃ b, out u b ∉ F) → ∀ u ∈ F, u = v

end Quantum3SAT
