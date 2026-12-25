/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherBoundary
public import Quantum3SAT.HigherDeletionBasic

/-! # Lifting a single constraint to a chain of incidence flags

The degree-zero chain carries a vector at the empty face. A decomposition
over flags lifts to degree one by coning each component over its own flag.
-/

@[expose] public section
open Finset
open scoped BigOperators Classical
namespace Quantum3SAT.LocalDim

namespace Filling

variable {J A : Type} [LinearOrder J] [AddCommGroup A] [Module ℂ A]
    {P : Finset J → Submodule ℂ A} {D L : Finset J} {d : ℕ}

/-- The coefficient at the empty face of the augmented complex. -/
noncomputable def base (x : A) (T : Finset J) : A := if T = ∅ then x else 0

theorem base_onFaces {x : A} (hx : x ∈ P D) : OnFaces P D L 0 (base x) where
  support T h := by
    by_cases ht : T = ∅
    · simp [ht]
    · exact (h (by simp [base, ht])).elim
  local_mem T := by
    by_cases ht : T = ∅
    · simpa [base, ht] using hx
    · simp [base, ht]

theorem sum_onFaces {K : Type} {S : Finset K} {c : K → Finset J → A}
    (h : ∀ k ∈ S, OnFaces P D L d (c k)) :
    OnFaces P D L d (∑ k ∈ S, c k) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact OnFaces.zero
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

theorem smul_onFaces {c : Finset J → A} (h : OnFaces P D L d c) (z : ℂ) :
    OnFaces P D L d (z • c) where
  support T hT := h.support T fun hzero => hT (by simp [hzero])
  local_mem T := (P _).smul_mem z (h.local_mem T)

variable [Fintype J]

theorem bd_base (x : A) : bd (base (J := J) x) = 0 := by
  funext U
  simp [bd, base]

private theorem bd_sum {K : Type} (S : Finset K) (c : K → Finset J → A) :
    bd (∑ k ∈ S, c k) = ∑ k ∈ S, bd (c k) := by
  funext U
  simp only [bd, Finset.sum_apply, smul_sum]
  rw [sum_comm]

theorem singleton_lift {K : Type} (S : Finset K) (p : K → J) (x : K → A)
    (hp : ∀ k ∈ S, p k ∈ L) (hx : ∀ k ∈ S, x k ∈ P {p k}) :
    ∃ c : Finset J → A, OnFaces P ∅ L 1 c ∧ bd c = base (∑ k ∈ S, x k) := by
  refine ⟨∑ k ∈ S, cone (p k) (base (x k)), sum_onFaces ?_, ?_⟩
  · intro k hk
    exact OnFaces.cone (i := p k) (D := ∅) (d := 0)
      (base_onFaces (hx k hk)) (hp k hk)
  · rw [bd_sum]
    simp only [bd_cone_of_bd_eq_zero _ (bd_base _)]
    funext U
    by_cases hu : U = ∅ <;> simp [base, hu]

end Filling
end Quantum3SAT.LocalDim
