/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreDefs
public import Quantum3SAT.CriticalDefs

/-! # Deterministic horizon and window for the end of peeling -/

@[expose] public section
namespace Quantum3SAT

/-- Round the end of the buffered window up to the next pair of draws. -/
noncomputable def stopH (ξ : ℝ) (n : ℕ) : ℕ :=
  2 * ⌈(n : ℝ) * (stopFrac ξ + 2000 * gap n)⌉₊

/-- The exploration has reached the core by the horizon, inside the specified window. -/
def GoodStop (ξ : ℝ) {n m : ℕ} (w : Toss n m) : Prop :=
  |timeAt n (2 * (m - coreM w)) - stopFrac ξ| ≤ 2000 * gap n ∧
  2 * (m - coreM w) ≤ stopH ξ n

end Quantum3SAT
