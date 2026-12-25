/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Fintype.EquivFin

/-! # Prefixes, satisfiability events and first failure

All indexed triples use distinct endpoints. Sampling without replacement is
uniform on ordered injective lists. The two generic quantum events concern
the minimum joint kernel dimensions, with their row families varied separately.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {n m : ℕ}

/-- Three tests on a common indexed support family. -/
inductive Test
  | general
  | product
  | matching

/-- Satisfiability for either family of rows, or existence of a matching. -/
def Test.holds {I V : Type} [Fintype V] [DecidableEq V] (d : Test)
    (e : I → Finset V) : Prop :=
  match d with
  | .general => 0 < gDim e
  | .product => 0 < pDim e
  | .matching => SDR e

/-- Probability that the selected test succeeds on the first `m` clauses. -/
noncomputable def rate (s : Sampling) (d : Test) (n m : ℕ) : ℝ :=
  sampleProb s (fun w : Fin m → Triple n => d.holds (supports w))

/-- First failing prefix. If all prefixes pass, return one beyond the end. -/
noncomputable def firstFailure (d : Test) (w : Fin m → Triple n) : ℕ :=
  sInf {j : ℕ | ¬ ∃ h : j ≤ m, d.holds (supports (fun i => w (Fin.castLE h i)))}

/-- Distribution of the first failure, censored after `⌊5n/4⌋` clauses. -/
noncomputable def firstProb (s : Sampling) (d : Test) (n : ℕ) (P : ℕ → Prop) : ℝ :=
  sampleProb s (fun w : Fin (horizon n) → Triple n => P (firstFailure d w))

/-- Deterministic input needed for translating matching probabilities. -/
def SparseCriterion : Prop :=
  ∀ ⦃n m : ℕ⦄ (w : Fin m → Triple n), Sparse (supports w) →
    (0 < gDim (supports w) ↔ SDR (supports w)) ∧
    (0 < pDim (supports w) ↔ SDR (supports w))

end Quantum3SAT
