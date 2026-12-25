/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorDefs
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The binary matrix associated to a list of triples -/

@[expose] public section
namespace Quantum3SAT
variable {n m : ℕ}

/-- Rows are the characteristic vectors of the triples over the field with two elements. -/
def binaryIncidence (w : Fin m → Triple n) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun i v => if v ∈ supports w i then 1 else 0

/-- All rows of the binary incidence matrix are independent. -/
def FullBinaryRank (w : Fin m → Triple n) : Prop :=
  (binaryIncidence w).rank = m

/-- The binary system with the specified right-hand side has a solution. -/
def XorConsistent (w : Fin m → Triple n) (b : Fin m → ZMod 2) : Prop :=
  ∃ x, (binaryIncidence w).mulVec x = b

end Quantum3SAT
