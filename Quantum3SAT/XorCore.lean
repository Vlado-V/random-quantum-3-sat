/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorCoreRhs

/-! # Averaging the binary dependence estimate over the core labels -/
@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT

/-- The conditional probability bound transfers to the original model
on any prescribed event for the sizes of the two-core. -/
theorem xor_core_bad_prob_le (n m : ℕ) (P : ℕ → ℕ → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hP : ∀ (M N : ℕ), P M N →
      ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V],
        Fintype.card I = M → Fintype.card V = N →
        pr (fun w : {w : I → Fin 3 → V // coreAlloc w} => xorBad w.val) ≤ ε) :
    pr (fun w : Toss n m => P (coreM w) (coreN w) ∧ xorBad w) ≤ ε := by
  refine pr_le_of_fiberwise (fun w : Toss n m => (coreRows w,coreBins w)) _ hε ?_
  rintro ⟨S,B⟩ hne
  let E : {w : Toss n m // (coreRows w,coreBins w) = (S,B)} ≃ CoreFiber S B :=
    Equiv.subtypeEquiv (Equiv.refl _) fun _ => Prod.mk.injEq _ _ _ _ |>.to_iff
  have : Nonempty (CoreFiber S B) := hne.map E
  have he : pr (fun w : {w : Toss n m // (coreRows w,coreBins w) = (S,B)} =>
      P (coreM w.val) (coreN w.val) ∧ xorBad w.val) =
      pr (fun w : CoreFiber S B => P S.card B.card ∧ xorBad w.val) := by
    rw [← pr_equiv E]
    apply pr_congr
    intro w
    obtain ⟨hS,hB⟩ := Prod.mk.inj w.property
    rw [coreM, coreN, hS, hB]
    rfl
  rw [he]
  by_cases hp : P S.card B.card
  · simp only [hp, true_and]
    exact pr_xorBad_core_le.trans (hP _ _ hp ↥S ↥B (Fintype.card_coe S) (Fintype.card_coe B))
  · simpa only [hp, false_and, pr_false] using hε

end Quantum3SAT
