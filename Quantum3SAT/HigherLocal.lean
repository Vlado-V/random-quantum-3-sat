/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherLocalStep
public import Quantum3SAT.HigherResonance
public import Quantum3SAT.HigherProject

/-! # Local exactness away from the obstruction degree

The induction deletes an optional incidence. Making that incidence
mandatory gives the link. General position controls the two cases in
which one can avoid passing to the link, either by splitting along an
independent family of forms or by having zero coefficient space.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  [LinearOrder (I × V)] {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}
  {D L : Finset (I × V)} {d : ℕ}

omit [DecidableEq I] in
private theorem fills_empty (hnr : ¬ Resonant q D (∅ : Finset (I × V)) d) :
    Fills (W f) D ∅ d := by
  have hd : d ≠ 0 := by
    intro h
    exact hnr (by simp [Resonant, h])
  intro c hc _
  refine ⟨0, OnFaces.zero, ?_⟩
  have hz : c = 0 := by
    funext T
    by_contra hT
    obtain ⟨hsub, hcard⟩ := hc.support T hT
    exact hd (hcard.symm.trans (card_eq_zero.mpr (subset_empty.mp hsub)))
  funext T
  simp [bd, hz]

/-- Outside the possible resonance degree every cycle with the prescribed
local coefficient spaces can be filled. -/
theorem fills_of_not_resonant (_hq : Good q) (hf : GeneralPosition e f)
    (hvalid : ∀ t ∈ D ∪ L, t.2 ∈ e t.1) (hdisj : Disjoint D L)
    (hnr : ¬ Resonant q D L d) :
    Fills (W f) D L d := by
  induction L using Finset.strongInductionOn generalizing D d with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact fills_empty hnr
    have hiD : i ∉ D := disjoint_left.mp hdisj.symm hi
    have hi' : insert i D ⊆ D ∪ L :=
      insert_subset (mem_union.mpr (.inr hi)) subset_union_left
    have hsub : L.erase i ⊆ D ∪ L := (erase_subset _ _).trans subset_union_right
    have hd : Disjoint D (L.erase i) := hdisj.mono_right (erase_subset _ _)
    refine fills_local_step (k := q i.2 - load D i.2) (r := load L i.2)
      (W_antitone f) hi ?_ ?_ ?_ ?_
    · intro hload
      exact ih (L.erase i) (erase_ssubset hi)
        (fun t ht => hvalid t (union_subset subset_union_left hsub ht))
        hd (not_resonant_delete hnr hi hload)
    · intro hload hk hpos
      exact ih (L.erase i) (erase_ssubset hi)
        (fun t ht => hvalid t (union_subset hi' hsub ht))
        (disjoint_insert_left.mpr ⟨notMem_erase _ _, hd⟩)
        (not_resonant_link hnr hi hiD hload hk hpos)
    · intro hk
      refine W_eq_bot_of_load hf (fun t ht => hvalid t (hi' ht)) i.2 ?_
      rw [load_insert hiD, ite_eq_left rfl]
      omega
    · intro hload
      have hr := load_pos_of_mem hi
      obtain ⟨P, hP, hfix, hQ⟩ := exists_project hf hvalid hi (by omega)
      refine ⟨P, hP, hfix, ?_⟩
      intro htwo
      obtain ⟨j, hj, hne⟩ := exists_mem_ne htwo i
      obtain ⟨hjL, hjv⟩ := mem_filter.mp hj
      exact ⟨j, hjL, hQ j hjL hne hjv⟩

/-- The local filling used when extending a compatible family of clause
chains to a new set of at least two clauses. -/
theorem NoObstruction.fills (ho : NoObstruction q e) (hq : Good q)
    (hf : GeneralPosition e f) {F : Finset I} (hF : 2 ≤ F.card) :
    Fills (W f) ∅ (flags e F) (F.card - 1) := by
  refine fills_of_not_resonant hq hf ?_ (by simp) (ho.not_resonant hF)
  intro t ht
  rw [empty_union] at ht
  exact (mem_filter.mp ht).2.2

end Quantum3SAT.LocalDim
