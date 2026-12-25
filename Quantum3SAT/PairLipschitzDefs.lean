/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairDrawDefs

/-! # The number of tree components for ordered pair draws -/

@[expose] public section
namespace Quantum3SAT

/-- Count tree components, including isolated sites, as a real-valued statistic. -/
noncomputable def partCount {n m : ℕ} (w : PairDraw n m) : ℝ :=
  (treeParts (pairEnds w)).card

end Quantum3SAT
