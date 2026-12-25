/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaDimensions

/-!
# Families of distinct product lines

A family is separated if its vectors are nonzero product solutions, with no
two scalar multiples of one another. Two-by-two minors express this condition
without quantifying over possible multipliers.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators

namespace Quantum3SAT

variable {I V J : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V} {z : J → V → LocalVec}

/-- Nonzero product solutions representing pairwise distinct lines. -/
def DistinctProducts (e : I → Finset V) (c : I → Vec V) (z : J → V → LocalVec) : Prop :=
  (∀ j, pureState (z j) ∈ solution e c) ∧ (∀ j, pureState (z j) ≠ 0) ∧
    ∀ j k, j ≠ k → ∀ t : ℂ, pureState (z j) ≠ t • pureState (z k)

/-- There exist at least as many product lines as elements of `J`. -/
def HasProductLines (J : Type) (e : I → Finset V) (c : I → Vec V) : Prop :=
  ∃ z : J → V → LocalVec, DistinctProducts e c z

/-- Independent product solutions give distinct lines. -/
theorem DistinctProducts.of_linearIndependent
    (hm : ∀ j, pureState (z j) ∈ solution e c)
    (hi : LinearIndependent ℂ (fun j => pureState (z j))) :
    DistinctProducts e c z := by
  refine ⟨hm, fun j => hi.ne_zero j, ?_⟩
  intro j k hjk t he
  apply hi.notMem_span j
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Ne.symm hjk, rfl⟩)

/-- If one cannot enlarge a separated family by one index, every nonzero
product solution lies on exactly one of its lines. -/
theorem DistinctProducts.exhaustive (h : DistinctProducts e c z)
    (hmax : ¬ HasProductLines (Option J) e c)
    {w : V → LocalVec} (hw : pureState w ∈ solution e c) (hn : pureState w ≠ 0) :
    ∃! j, ∃ t : ℂ, pureState w = t • pureState (z j) := by
  have hex : ∃ j, ∃ t : ℂ, pureState w = t • pureState (z j) := by
    by_contra hnone
    apply hmax
    let z' : Option J → V → LocalVec := fun j => j.elim w z
    refine ⟨z', ?_, ?_, ?_⟩
    · rintro (_ | j)
      · exact hw
      · exact h.1 j
    · rintro (_ | j)
      · exact hn
      · exact h.2.1 j
    · rintro (_ | j) (_ | k) hne t he
      · exact hne rfl
      · exact hnone ⟨k, t, he⟩
      · change pureState (z j) = t • pureState w at he
        have ht : t ≠ 0 := fun ht => h.2.1 j (by simpa [ht] using he)
        exact hnone ⟨j, t⁻¹, by rw [he, inv_smul_smul₀ ht]⟩
      · exact h.2.2 j k (fun he => hne (congrArg some he)) t he
  obtain ⟨j, t, ht⟩ := hex
  refine ⟨j, ⟨t, ht⟩, ?_⟩
  rintro k ⟨s, hs⟩
  by_contra hne
  have hs₀ : s ≠ 0 := fun h₀ => hn (by simpa [h₀] using hs)
  apply h.2.2 k j hne (s⁻¹ * t)
  rw [← smul_smul, ← ht, hs, inv_smul_smul₀ hs₀]

namespace DistinctProducts

/-- Diagonal tests detect a zero vector. Off-diagonal tests are minors of
the two vectors. -/
noncomputable def minor (z : J → V → LocalVec) (j k : J) (p : Word V × Word V) : ℂ :=
  if j = k then pureState (z j) p.1 else
    pureState (z j) p.1 * pureState (z k) p.2 - pureState (z j) p.2 * pureState (z k) p.1

omit [DecidableEq V] in
private theorem exists_minor {x y : Vec V} (hy : y ≠ 0) (hne : ∀ t : ℂ, x ≠ t • y) :
    ∃ p : Word V × Word V, x p.1 * y p.2 - x p.2 * y p.1 ≠ 0 := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hy
  change y u ≠ 0 at hu
  by_contra! hz
  apply hne (x u / y u)
  funext v
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu]
  exact sub_eq_zero.mp (hz (v, u))

theorem minor_iff :
    DistinctProducts e c z ↔ (∀ j, pureState (z j) ∈ solution e c) ∧
      ∀ j k, ∃ p, minor z j k p ≠ 0 := by
  constructor
  · rintro ⟨hm, hn, hd⟩
    refine ⟨hm, fun j k => ?_⟩
    by_cases hjk : j = k
    · obtain ⟨x, hx⟩ := Function.ne_iff.mp (hn j)
      exact ⟨(x, x), by simpa [minor, hjk] using hx⟩
    · simpa only [minor, ite_eq_right hjk] using exists_minor (hn k) (hd j k hjk)
  · rintro ⟨hm, ht⟩
    refine ⟨hm, ?_, ?_⟩
    · intro j h
      obtain ⟨p, hp⟩ := ht j j
      exact hp (by simp [minor, h])
    · intro j k hjk t he
      obtain ⟨p, hp⟩ := ht j k
      apply hp
      simp only [minor, ite_eq_right hjk, he, Pi.smul_apply, smul_eq_mul]
      ring

end DistinctProducts
end Quantum3SAT
