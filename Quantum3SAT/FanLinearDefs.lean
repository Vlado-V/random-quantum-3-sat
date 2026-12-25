/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The three clauses sharing a pair of sites

Two sites form a common pair. Each of the three remaining sites belongs to
a single clause. Twelve lifted equations and a determinant give thirteen tests
on the five-site space.
-/

@[expose] public section

namespace Quantum3SAT.Flower

abbrev Site := Fin 2 ⊕ Fin 3

def edge (i : Fin 3) : Finset Site := {Sum.inl 0, Sum.inl 1, Sum.inr i}

/-- The four assignments to the common pair, in lexicographic order. -/
def pair : Fin 4 → Bit → Bit := ![fun _ => 0, fun b => b, fun b => 1 - b, fun _ => 1]

/-- The first three rows evaluate the clauses. The last row represents
the polarization of the two-by-two determinant on the common sites. -/
def stack {R : Type} [CommRing R] (c : Fin 3 → Word Site → R) (w : Word Site) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of (Fin.snoc (fun i j =>
    c i (Sum.elim (pair j) (fun k => if k = i then w (.inr i) else 0)))
    (fun j => if (∀ b, w (.inl b) = 1 - pair j b)
      then (if pair j 0 = pair j 1 then 1 else -1) else 0))

/-- An additional linear test on the five-site state vector. -/
noncomputable def extra {R : Type} [CommRing R] (c : Fin 3 → Word Site → R)
    (w : Word Site) : R := (stack c w).det

/-- A clause and an assignment to the two sites outside the clause. -/
abbrev Test := Σ i : Fin 3, {y : Word (Fin 3) // y i = 0}

def padded (y : Word (Fin 3)) : Word Site := Sum.elim (fun _ => 0) y

noncomputable def ordinary (c : Fin 3 → Vec Site) (t : Test) : Vec Site :=
  lifted (edge t.1) (c t.1) (padded t.2.1)

noncomputable def tests (c : Fin 3 → Vec Site) (t : Option Test) : Vec Site :=
  Option.elim t (extra c) (ordinary c)

end Quantum3SAT.Flower
