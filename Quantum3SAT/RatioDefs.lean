/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-! # The first moment for marked triples -/

@[expose] public section
namespace Quantum3SAT

/-- Choose the clause labels, then the vertices marked three times, and
then the disjoint slots occupied by the markings. Only three slots remain
unassigned. The denominator uses ordered triples of distinct vertices. -/
noncomputable def slotBound (n M j : ℕ) : ℝ :=
  (M.choose j : ℝ) * (n.choose (j-1) : ℝ) * ((3*j).factorial * (n:ℝ)^3) /
    (6^j * (n.descFactorial 3 : ℝ)^j)

end Quantum3SAT
