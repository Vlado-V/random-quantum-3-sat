/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Minimum-load allocations and the first moment for Hall obstructions -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

/-- Number of labelled slots assigned to one bin. -/
def allocLoad {A B : Type} [Fintype A] [DecidableEq B] (w : A → B) (b : B) :=
  (univ.filter fun a => w a = b).card

/-- Truncated exponential generating function for a bin with minimum load two. -/
noncomputable def truncTwo (D : ℕ) (z : ℝ) := ∑ i ∈ Icc 2 D, z ^ i / i.factorial

/-- In a core each bin receives at least two slots, counted with multiplicity. -/
def coreAlloc {I V : Type} [Fintype I] [DecidableEq V] (w : I → Fin 3 → V) : Prop :=
  ∀ v, 2 ≤ allocLoad (Function.uncurry w) v

instance {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] (w : I → Fin 3 → V) :
    Decidable (coreAlloc w) := by unfold coreAlloc; infer_instance

/-- The support of a row forgets multiplicity, as required for matching. -/
def allocEnds {I V : Type} [DecidableEq V] (w : I → Fin 3 → V) (i : I) : Finset V :=
  univ.image (w i)

/-- First-moment bound on minimal Hall obstructions of size `l`, with the tilt `z`
used in the whole allocation and `y` on the complement of the selected rows. -/
noncomputable def hallTerm (M N l : ℕ) (z y : ℝ) : ℝ :=
  ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2 *
    M.choose l * N.choose (l-1) / (3*M).choose (3*l) *
    (z/y)^(3*(M-l)) * (truncTwo (3*M+2) y / truncTwo (3*M+2) z)^(N-l+1) *
    Real.exp (((l-1:ℕ):ℝ) * y)

end Quantum3SAT
