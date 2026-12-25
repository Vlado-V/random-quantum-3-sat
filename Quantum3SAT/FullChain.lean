/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FullChainThrow
public import Quantum3SAT.Peel

/-!
# Joining the uniform throws to singleton peeling

The first phase ends with the same state at which peeling begins. Each
identity holds on the single uniform space of ordered tables, including
the transition at that boundary.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT

/-- Joint exploration law up to any deterministic horizon. -/
theorem full_chain {n m K : ℕ} (hn : 0 < n) (hK : K ≤ 3*m+2*m) :
    Chain K (@fullState n m) (fullProb n m) (fullStep n m) where
  nonneg i hi w v := by
    by_cases h : i < 3*m
    · rw [fullProb, ite_eq_left h]
      positivity
    · rw [fullProb, ite_eq_right h, fullState, ite_eq_right h]
      exact (peel_chain hn m).nonneg _ (by omega) w v
  total i hi w := by
    by_cases h : i < 3*m
    · simp [fullProb, h, hn.ne']
    · simp only [fullProb, ite_eq_right h, fullState]
      exact (peel_chain hn m).total _ (by omega) w
  transition i hi f := by
    by_cases h : i < 3*m
    · simp only [fullProb, fullStep, ite_eq_left h]
      exact throw_transition hn h f
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      simp only [fullProb, fullStep, ite_eq_right h, Nat.add_assoc (3*m) t 1, fullState_peel]
      exact (peel_chain hn m).transition t (by omega) f

end Quantum3SAT
