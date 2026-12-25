/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Prob
public import Quantum3SAT.LimitsMoving

/-!
# Matching and approximate Hall inequalities in the endpoint model

The approximate Hall event permits a deficiency of at most a fourth-root
number of vertices, to absorb all endpoints introduced by repairs.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

noncomputable def rawSDR (n m : ℕ) := pr (fun w : Toss n m => SDR (ends w))

noncomputable def rawNearSDR (n m : ℕ) := pr (fun w : Toss n m =>
    ∀ S : Finset (Fin m), S.card ≤ (S.biUnion (ends w)).card + fourthCut n)

end Quantum3SAT
