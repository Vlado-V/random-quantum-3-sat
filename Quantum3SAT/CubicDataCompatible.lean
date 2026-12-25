/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProductProofCubicDefs
public import Quantum3SAT.GenericCubicDefs

/-!
# Matched cubic supports as a directed graph

A site has one matched clause and two other clauses. Label the other two
clauses by a bit. A set that violates the directed graph condition then has
a single vertex of degree one, all its other vertices of degree three and
no outside vertex of degree two.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {I : Type} [Fintype I] [DecidableEq I]
  {e : I → Finset I} {out : I → Bit → I}

/-- Enumerate the two unmatched incidences at each site by a bit. -/
theorem exists_compatible (hd : ∀ i, deg e univ i = 3) (ha : ∀ i, i ∈ e i) :
    ∃ out, Compatible e out := by
  have h (v : I) : ∃ f : Bit → I, Function.Injective f ∧ (∀ b, f b ≠ v) ∧
      ∀ i, v ∈ e i ↔ i = v ∨ ∃ b, f b = i := by
    let T := univ.filter fun i => v ∈ e i
    have hv : v ∈ T := mem_filter.mpr ⟨mem_univ _, ha v⟩
    have hc : Fintype.card ↥(T.erase v) = 2 := by
      rw [Fintype.card_coe, card_erase_of_mem hv, show T.card = 3 from hd v]
    let a : Bit ≃ ↥(T.erase v) := (Fintype.equivFinOfCardEq hc).symm
    refine ⟨fun b => (a b).val, fun _ _ h => a.injective (Subtype.ext h),
      fun b => (mem_erase.mp (a b).property).1, ?_⟩
    intro i
    constructor
    · intro hi
      by_cases hiv : i = v
      · exact Or.inl hiv
      · have hit : i ∈ T.erase v := mem_erase.mpr ⟨hiv, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
        exact Or.inr ⟨a.symm ⟨i, hit⟩, by simp⟩
    · rintro (rfl | ⟨b, rfl⟩)
      · exact ha _
      · exact (mem_filter.mp (mem_erase.mp (a b).property).2).2
  choose out hi hn he using h
  exact ⟨out, hi, hn, fun i v => he v i⟩

/-- A forbidden exit pattern would give a subfamily with exactly one fewer
heavy site than clauses and no degree-two site. -/
theorem Compatible.noTrap (h : Compatible e out) (ho : NoObstruction e) :
    NoTrap out := by
  intro F v hv hi hvout hout u hu
  by_contra huv
  have hF : 2 ≤ F.card := one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
  have h3 (w : I) (hw : w ∈ F.erase v) : deg e F w = 3 := by
    obtain ⟨hwv, hwF⟩ := mem_erase.mp hw
    refine card_eq_three.mpr ⟨out w 0, out w 1, w, h.1 w |>.ne (by decide),
      h.2.1 w 0, h.2.1 w 1, ?_⟩
    ext i
    simp only [mem_filter, h.2.2, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, rfl | ⟨b, rfl⟩⟩
      · exact Or.inr (Or.inr rfl)
      · fin_cases b
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨hi w hwF hwv 0, Or.inr ⟨0, rfl⟩⟩
      · exact ⟨hi w hwF hwv 1, Or.inr ⟨1, rfl⟩⟩
      · exact ⟨hwF, Or.inl rfl⟩
  have h1 (w : I) (hw : w ∉ F.erase v) : deg e F w ≤ 1 := by
    apply card_le_one.mpr
    intro i hiF j hjF
    obtain ⟨hi, hi'⟩ := mem_filter.mp hiF
    obtain ⟨hj, hj'⟩ := mem_filter.mp hjF
    rw [h.2.2] at hi' hj'
    by_cases hwv : w = v
    · subst w
      have he (k : I) (hk : k ∈ F) : ¬ ∃ b, out v b = k := by
        rintro ⟨b, rfl⟩
        exact hvout b hk
      exact (hi'.resolve_right (he i hi)).trans (hj'.resolve_right (he j hj)).symm
    · have hwF : w ∉ F := fun hm => hw (mem_erase.mpr ⟨hwv, hm⟩)
      obtain ⟨b, hb⟩ := hout w hwF
      obtain ⟨c, rfl⟩ := hi'.resolve_left (fun he => hwF (he ▸ hi))
      obtain ⟨d, rfl⟩ := hj'.resolve_left (fun he => hwF (he ▸ hj))
      have hc : c ≠ b := by rintro rfl; exact hb hi
      have hd : d ≠ b := by rintro rfl; exact hb hj
      have he : ∀ b c d : Bit, c ≠ b → d ≠ b → c = d := by decide
      exact congrArg (out w) (he b c d hc hd)
  refine ho F hF (fun w => ?_) ?_
  · by_cases hw : w ∈ F.erase v
    · rw [h3 w hw]
      decide
    · exact (h1 w hw).trans_lt (by decide) |>.ne
  · have heq : heavy e F = F.erase v := by
      ext w
      simp only [heavy, mem_filter, mem_univ, true_and]
      exact ⟨fun h => by_contra fun hw => by have := h1 w hw; omega,
        fun hw => (h3 w hw).ge⟩
    rw [heq, card_erase_add_one hv]

end Quantum3SAT
