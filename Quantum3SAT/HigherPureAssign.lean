/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherPureBasic
public import Quantum3SAT.HigherDualBasic

/-! # Extracting a capacitated assignment from a product solution -/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {V I : Type} [Fintype I] [DecidableEq V] {q : V → ℕ}
    {e : I → Finset V} {f : I → Factors q} {z : Factors q} {a : I → V}

/-- A nonzero local vector cannot be killed by a full set of incident
covectors. Thus every choice of vanishing sites respects the capacities. -/
theorem GeneralPosition.assignment_of_pair (hf : GeneralPosition e f)
    (hz : ∀ v, z v ≠ 0) (ha : ∀ i, a i ∈ e i)
    (hp : ∀ i, pair (f i (a i)) (z (a i)) = 0) : Assignment q e a := by
  refine ⟨ha, fun v => lt_of_not_ge fun h => hz v (hf.eq_zero ?_ h ?_)⟩
  · intro i hi
    rw [← (mem_filter.mp hi).2]
    exact ha i
  · intro i hi
    rw [← (mem_filter.mp hi).2]
    exact hp i

theorem Clean.assignment (hc : Clean e f a z) (hf : GeneralPosition e f) : Assignment q e a :=
  hf.assignment_of_pair hc.1 hc.2.1 fun i => (hc.2.2 i _ (hc.2.1 i)).mpr rfl

theorem GeneralPosition.extract_assignment [Fintype V] (hf : GeneralPosition e f)
    (hz : pureState z ≠ 0) (hs : pureState z ∈ solution e (prodRows e f)) :
    ∃ a : I → V, Assignment q e a ∧ ∀ i, pair (f i (a i)) (z (a i)) = 0 := by
  have h := pureState_ne_zero_iff.mp hz
  choose a ha hp using (pure_mem_prod_iff h).mp hs
  exact ⟨a, hf.assignment_of_pair h ha hp, hp⟩

end Quantum3SAT.LocalDim
