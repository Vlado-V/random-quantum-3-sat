/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransferKernelDefs

/-! # Product spanning for arbitrary continuations

Once a prefix with more clauses than sites obeys the matching criterion,
its kernel is zero. Further rows may be arbitrary. Thus on the same event
as the simultaneous rank theorem the product span assertion propagates
to all later prefixes, with no condition on the new supports or rows. -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {I J V : Type} [Fintype V] [DecidableEq V] {n m b : ℕ}

/-- An overloaded subsystem with the rank property forces the entire kernel to vanish. -/
theorem SubfamilyRanks.extension [Fintype I] (u : I ↪ J) {e : J → Finset V} {c : J → Vec V}
    (h : SubfamilyRanks (e ∘ u) (c ∘ u)) (hm : Fintype.card V < Fintype.card I) :
    solution e c = ⊥ ∧ Spanned e c ∧ ¬ SDR e := by
  have hno : ¬ SDR (e ∘ u) := by
    rintro ⟨a, ha, _⟩
    exact hm.not_ge (Fintype.card_le_of_injective a ha)
  have hzero : dim (e ∘ u) (c ∘ u) = 0 := Nat.eq_zero_of_not_pos
    (mt (h.restrict (Function.Embedding.refl I)).2.2.mp hno)
  have hsub : solution e c ≤ solution (e ∘ u) (c ∘ u) :=
    fun _ hψ i => mem_solution.mp hψ (u i)
  have he : solution e c = ⊥ :=
    eq_bot_iff.mpr (hsub.trans (Submodule.finrank_eq_zero.mp hzero).le)
  refine ⟨he, le_antisymm ?_ (Submodule.span_le.mpr fun _ hψ => hψ.1), ?_⟩
  · exact he.le.trans bot_le
  · rintro ⟨a, ha, hv⟩
    exact hno ⟨a ∘ u, ha.comp u.injective, fun i => hv (u i)⟩

/-- One list determines the first failure and the product span for every prefix
of every extension, including extensions whose later supports are dense. -/
theorem SubfamilyRanks.all_prefixes {w : Fin m → Triple n} {c : Fin m → Vec (Fin n)}
    (h : SubfamilyRanks (supports w) c) (hm : n < m) (hb : m ≤ b)
    (v : Fin b → Triple n) (r : Fin b → Vec (Fin n))
    (hv : (fun i => v (Fin.castLE hb i)) = w) (hr : (fun i => r (Fin.castLE hb i)) = c)
    (j : ℕ) (hj : j ≤ b) :
    let e := supports (fun i => v (Fin.castLE hj i))
    let a := fun i => r (Fin.castLE hj i)
    Spanned e a ∧ (0 < dim e a ↔ SDR e) ∧
      (0 < dim e a ↔ j < firstFailure .matching v) := by
  subst w c
  let e := supports (fun i => v (Fin.castLE hj i))
  let a := fun i => r (Fin.castLE hj i)
  have hsdr : SDR e ↔ j < firstFailure .matching v := by
    rw [lt_firstFailure_iff]
    exact ⟨fun hs => ⟨hj, hs⟩, fun ⟨_, hs⟩ => hs⟩
  suffices hs : Spanned e a ∧ (0 < dim e a ↔ SDR e) from
    ⟨hs.1, hs.2, hs.2.trans hsdr⟩
  rcases le_total j m with hjm | hjm
  · have hj' := h.restrict (Fin.castLEEmb hjm)
    exact ⟨hj'.1, hj'.2.2⟩
  · obtain ⟨hzero, hspan, hno⟩ :=
      SubfamilyRanks.extension (e := e) (c := a) (Fin.castLEEmb hjm) h (by simpa using hm)
    have hd : dim e a = 0 := Submodule.finrank_eq_zero.mpr hzero
    exact ⟨hspan, iff_of_false (not_lt.mpr hd.le) hno⟩

end Quantum3SAT
