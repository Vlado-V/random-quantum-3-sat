/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairDrawDefs

/-! # Sampling weight of a fixed tree component -/
@[expose] public section
namespace Quantum3SAT

/-- Choose the touching rows and require every other row to avoid the
specified set of sites. -/
noncomputable def partWeight (n m t : ℕ) : ℝ :=
  (m.choose (t-1) : ℝ) * (1 - (t : ℝ)/n)^(2*(m-(t-1)))

end Quantum3SAT
