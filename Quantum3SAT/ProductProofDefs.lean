/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model

/-!
# Two kinds of subinstance at a qubit of degree one or two

Both choices keep the original set of qubits. The erased qubit is free in
each subinstance, accounting for the factor two in the dimension recursion.
-/

@[expose] public section
namespace Quantum3SAT
variable {I V : Type}

/-- Remove the site from every support and retain all clauses. -/
def eraseSite [DecidableEq V] (e : I → Finset V) (v : V) : I → Finset V :=
  fun i => (e i).erase v

/-- Omit clause `i` and remove the site from every remaining support. -/
def skipSite [DecidableEq V] (e : I → Finset V) (v : V) (i : I) : {j : I // j ≠ i} → Finset V :=
  fun j => (e j.val).erase v

/-- Restrict the local forms to the clauses other than `i`. -/
def skipForms (f : I → V → LocalVec) (i : I) : {j : I // j ≠ i} → V → LocalVec :=
  fun j => f j.val

variable [Fintype V] [DecidableEq V]

/-- Product states in the kernel span it. -/
def ProductSpanned (e : I → Finset V) (f : I → V → LocalVec) :=
  Spanned e (prodRows e f)

/-- Dimension of the kernel cut out by a family of product rows. -/
noncomputable def prodDim (e : I → Finset V) (f : I → V → LocalVec) :=
  dim e (prodRows e f)

end Quantum3SAT
