/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Transfer
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # The simultaneous rank and spanning event

A single polynomial excludes exceptional rows for all subfamilies. For
product rows the conclusion holds for every choice of transverse factors.
Here subfamilies are subsets of clause indices, so coincident supports do
not identify distinct clauses.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {I J V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Product spanning, the exact rank formula and the matching criterion,
simultaneously on all subfamilies of the specified rows. -/
def SubfamilyRanks (e : I → Finset V) (c : I → Vec V) : Prop :=
  ∀ S : Finset I, let d := fun i : S => e i.1
                  let b := fun i : S => c i.1
                  Spanned d b ∧ (dim d b : ℤ) = formula d ∧ (0 < dim d b ↔ SDR d)

/-- Uniform conclusion for generic full rows and all transverse product rows. -/
def UniformKernels (e : I → Finset V) : Prop :=
  (∃ P : MvPolynomial (I × Word V) ℂ, P ≠ 0 ∧
      ∀ c : I → Vec V, MvPolynomial.eval (Function.uncurry c) P ≠ 0 →
        SubfamilyRanks e (rows e c)) ∧
    (∀ f : I → V → LocalVec, Transverse e f → SubfamilyRanks e (prodRows e f))

/-- All ranks, spanning, and the common first failure in the first `⌊5n/4⌋` clauses. -/
def JointEvent (w : Fin (horizon n) → Triple n) : Prop :=
  UniformKernels (supports w) ∧ firstFailure .matching w ≤ n + 1 ∧
    ∀ d : Test, firstFailure d w = firstFailure .matching w

private theorem kernel_reindex (e : I → Finset V) (c : I → Vec V) (u : J ≃ I) :
    solution (e ∘ u) (c ∘ u) = solution e c := by
  ext ψ
  simp only [mem_solution, Function.comp_apply]
  refine ⟨fun h i => ?_, fun h j => h (u j)⟩
  obtain ⟨j, rfl⟩ := u.surjective i
  exact h j

omit [Fintype V] [DecidableEq V] in
private theorem sdr_reindex (e : I → Finset V) (u : J ≃ I) : SDR (e ∘ u) ↔ SDR e := by
  constructor
  · rintro ⟨a, ha, hm⟩
    refine ⟨a ∘ u.symm, ha.comp u.symm.injective, fun i => ?_⟩
    simpa using hm (u.symm i)
  · rintro ⟨a, ha, hm⟩
    exact ⟨a ∘ u, ha.comp u.injective, fun i => hm (u i)⟩

private theorem formula_reindex [Fintype I] [Fintype J]
    (e : I → Finset V) (u : J ≃ I) : formula (e ∘ u) = formula e := by
  unfold formula
  apply Fintype.sum_equiv u.finsetCongr
  intro S
  simp only [Equiv.finsetCongr_apply, card_map, deg, filter_map, Equiv.coe_toEmbedding]
  rfl

/-- Indexed restriction, including a prefix with its usual `Fin` indexing. -/
theorem SubfamilyRanks.restrict [Fintype J]
    {e : I → Finset V} {c : I → Vec V} (h : SubfamilyRanks e c) (u : J ↪ I) :
    Spanned (e ∘ u) (c ∘ u) ∧ (dim (e ∘ u) (c ∘ u) : ℤ) = formula (e ∘ u) ∧
      (0 < dim (e ∘ u) (c ∘ u) ↔ SDR (e ∘ u)) := by
  let S := univ.map u
  let a : J → S := fun j => ⟨u j, mem_map.mpr ⟨j, mem_univ _, rfl⟩⟩
  have ha : Function.Bijective a := by
    refine ⟨fun _ _ h' => u.injective (congrArg Subtype.val h'), fun i => ?_⟩
    obtain ⟨j, _, hj⟩ := mem_map.mp i.property
    exact ⟨j, Subtype.ext hj⟩
  let v := Equiv.ofBijective a ha
  let d := fun i : S => e i.1
  let b := fun i : S => c i.1
  change Spanned (d ∘ v) (b ∘ v) ∧ (dim (d ∘ v) (b ∘ v) : ℤ) = formula (d ∘ v) ∧
    (0 < dim (d ∘ v) (b ∘ v) ↔ SDR (d ∘ v))
  unfold Spanned dim
  rw [kernel_reindex d b v, sdr_reindex d v, formula_reindex d v]
  exact h S

end Quantum3SAT
