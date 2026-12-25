/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CoreLawReplace
public import Quantum3SAT.ProbDistinct

/-!
# The conditional distribution inside the core

Condition on the sets of surviving rows and bins. Every allocation on
those sets whose loads are at least two has the same number of extensions
to a full instance. In particular a uniform bound for the probability of
a Hall obstruction in such allocations transfers to the original model.
-/

@[expose] public section

open Finset Filter Topology
open scoped Classical BigOperators
namespace Quantum3SAT

variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] {S : Finset I} {B : Finset V}

/-- A matching in the original instance exists exactly when one exists
in the core, regarded as an allocation on the surviving bins. -/
theorem CoreFiber.sdr_iff (w : CoreFiber S B) :
    SDR (allocEnds w.val) ↔ SDR (allocEnds w.draw.val) := by
  constructor
  · rintro ⟨f,hf,hm⟩
    have hB (i : ↥S) : f i ∈ B := by
      obtain ⟨k,hk⟩ := mem_allocEnds_iff.mp (hm i)
      rw [← hk]
      exact w.slot_mem i k
    refine ⟨fun i => ⟨f i,hB i⟩, ?_, ?_⟩
    · intro i j hij
      exact Subtype.ext (hf (congrArg Subtype.val hij))
    · intro i
      obtain ⟨k,hk⟩ := mem_allocEnds_iff.mp (hm i)
      exact mem_allocEnds_iff.mpr ⟨k,Subtype.ext hk⟩
  · rintro ⟨f,hf,hm⟩
    apply sdr_of_coreRows
    rw [w.property.1]
    refine ⟨fun i => (f i).val, fun i j hij => hf (Subtype.ext hij), ?_⟩
    intro i
    obtain ⟨k,hk⟩ := mem_allocEnds_iff.mp (hm i)
    exact mem_allocEnds_iff.mpr ⟨k,congrArg Subtype.val hk⟩

variable [Fintype V]

/-- Conditional on the surviving sets, the surviving ordered slots
are uniform among allocations with minimum load at least two. -/
theorem pr_coreDraw [Nonempty (CoreFiber S B)] (P : CoreDraw S B → Prop) :
    pr (fun w : CoreFiber S B => P w.draw) = pr P :=
  pr_map_of_equiv_fibers _ (fun a b => ⟨CoreFiber.equiv a b⟩) P

theorem pr_core_no_sdr [Nonempty (CoreFiber S B)] :
    pr (fun w : CoreFiber S B => ¬ SDR (allocEnds w.val)) =
      pr (fun a : CoreDraw S B => ¬ SDR (allocEnds a.val)) := by
  rw [← pr_coreDraw]
  exact pr_congr fun w => not_congr w.sdr_iff

section Averaging

variable {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]

theorem pr_le_of_fiberwise (f : Ω → A) (P : Ω → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a, Nonempty {w // f w = a} → pr (fun w : {w // f w = a} => P w.val) ≤ ε) :
    pr P ≤ ε := by
  cases isEmpty_or_nonempty Ω with
  | inl h0 =>
    rw [(pr_eq_zero_iff P).mpr (fun w => isEmptyElim w)]
    exact hε
  | inr h0 =>
    have hs : (∑ a, pr (fun w => f w = a)) = 1 := by
      simp_rw [pr_eq_sum]
      rw [← Finset.sum_div, sum_comm]
      simp
    calc
      pr P ≤ pr (fun w => ∃ a, f w = a ∧ P w) := pr_mono fun w hw => ⟨f w, rfl, hw⟩
      _ ≤ ∑ a, pr (fun w => f w = a ∧ P w) := pr_exists_le _
      _ ≤ ∑ a, ε * pr (fun w => f w = a) := by
        refine sum_le_sum fun a _ => ?_
        rw [← pr_subtype_mul]
        refine mul_le_mul_of_nonneg_right ?_ (pr_nonneg _)
        cases isEmpty_or_nonempty {w // f w = a} with
        | inl h1 =>
          rw [(pr_eq_zero_iff _).mpr (fun w => isEmptyElim w)]
          exact hε
        | inr h1 => exact h a h1
      _ = ε := by rw [← mul_sum, hs, mul_one]

end Averaging

/-- A conditional obstruction bound transfers without loss to any
event specified by the two sizes of the core. -/
theorem core_bad_prob_le (n m : ℕ) (P : ℕ → ℕ → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hP : ∀ (M N : ℕ), P M N →
      ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V], Fintype.card I = M → Fintype.card V = N →
        pr (fun w : {w : I → Fin 3 → V // coreAlloc w} => ¬ SDR (allocEnds w.val)) ≤ ε) :
    pr (fun w : Toss n m => P (coreM w) (coreN w) ∧ ¬ SDR (ends w)) ≤ ε := by
  refine pr_le_of_fiberwise (fun w : Toss n m => (coreRows w,coreBins w)) _ hε ?_
  rintro ⟨S,B⟩ hne
  let E : {w : Toss n m // (coreRows w,coreBins w) = (S,B)} ≃ CoreFiber S B :=
    Equiv.subtypeEquiv (Equiv.refl _) fun w => Prod.mk.injEq _ _ _ _ |>.to_iff
  have : Nonempty (CoreFiber S B) := hne.map E
  have he : pr (fun w : {w : Toss n m // (coreRows w,coreBins w) = (S,B)} =>
      P (coreM w.val) (coreN w.val) ∧ ¬ SDR (ends w.val)) =
      pr (fun w : CoreFiber S B => P S.card B.card ∧ ¬ SDR (allocEnds w.val)) := by
    rw [← pr_equiv E]
    apply pr_congr
    intro w
    obtain ⟨hS,hB⟩ := Prod.mk.inj w.property
    rw [coreM, coreN, hS, hB]
    rfl
  rw [he]
  by_cases hp : P S.card B.card
  · simp only [hp, true_and, pr_core_no_sdr]
    exact hP _ _ hp ↥S ↥B (Fintype.card_coe S) (Fintype.card_coe B)
  · simpa only [hp, false_and, pr_false] using hε

end Quantum3SAT
