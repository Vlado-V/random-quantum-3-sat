/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PeelTransition

/-! # The exact law of singleton peeling

The same uniform toss table provides the initial independent assignments,
every intermediate occupancy, and the terminal two-core. Conditional on the
surviving row labels and the selected singleton slot, exchangeability of the
other labels gives two successive size-biased draws. The stopped process
therefore obeys the finite transition identities of `Chain`.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section


/-- The deterministic exploration of a uniform table has the partner-draw
transition law. Inactive states are absorbing. -/
theorem peel_chain {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Chain (2 * m) (@peel n m) (fun _ => PeelState.prob) (fun _ => PeelState.hit) where
  nonneg h _ w v := peel_prob_nonneg w h v
  total h _ w := peel_prob_total hn w h
  transition h _ f := Peeling.transition hn m h f

end
end Quantum3SAT
