/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.GenericCubicFlip

/-!
# The cyclic part of an assignment

The union of finite sets on which the successor map is surjective is exactly
the union of directed cycles. Agreement on these cycles is a preorder on words.
Under the no-trap condition, a flip-invariant function is constant on each
equivalence class of this preorder.
-/
@[expose] public section
open Finset
open scoped Classical
namespace Quantum3SAT
namespace Cubic
variable {I : Type} [DecidableEq I] {out : I → Bit → I} {a b c : Word I}

/-- Vertices on directed cycles of the chosen arrows. -/
noncomputable def cycles [Fintype I] (out : I → Bit → I) (a : Word I) : Finset I :=
  univ.filter fun i => ∃ S : Finset I, i ∈ S ∧ S.image (fun u => out u (a u)) = S

private theorem cyclic_subset (f : I → I) (T : Finset I) (hn : T.Nonempty)
    (hc : T.image f ⊆ T) : ∃ S ⊆ T, S.Nonempty ∧ S.image f = S := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T.image f = T
    · exact ⟨T, Subset.rfl, hn, he⟩
    · obtain ⟨S, hS, hne, h⟩ := ih _ (ssubset_of_subset_of_ne hc he)
        (hn.image f) (image_mono f hc)
      exact ⟨S, hS.trans hc, hne, h⟩

variable [Fintype I]

theorem mem_cycles {i : I} : i ∈ cycles out a ↔
    ∃ S : Finset I, i ∈ S ∧ S.image (fun u => out u (a u)) = S := by
  simp [cycles]

theorem cycles_image :
    (cycles out a).image (fun u => out u (a u)) = cycles out a := by
  apply Subset.antisymm
  · intro i hi
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    obtain ⟨S, hs, he⟩ := mem_cycles.mp hu
    exact mem_cycles.mpr ⟨S, he ▸ mem_image_of_mem _ hs, he⟩
  · intro i hi
    obtain ⟨S, hs, he⟩ := mem_cycles.mp hi
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (show i ∈ S.image _ from he.symm ▸ hs)
    exact mem_image.mpr ⟨u, mem_cycles.mpr ⟨S, hu, he⟩, rfl⟩

theorem drains_cycles : Drains out a (cycles out a)ᶜ := by
  intro T hT hn
  by_contra! h
  have hc : T.image (fun u => out u (a u)) ⊆ T := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact h j hj
  obtain ⟨S, hS, ⟨i, hi⟩, he⟩ := cyclic_subset _ T hn hc
  exact mem_compl.mp (hT (hS hi)) (mem_cycles.mpr ⟨S, hi, he⟩)

/-- `Extends out a b` means that `b` contains all cycles of `a`. -/
def Extends (out : I → Bit → I) (a b : Word I) : Prop :=
  ∀ i ∈ cycles out a, b i = a i

theorem Extends.refl (out : I → Bit → I) (a : Word I) : Extends out a a :=
  fun _ _ => rfl

theorem Extends.subset (h : Extends out a b) : cycles out a ⊆ cycles out b := by
  intro i hi
  refine mem_cycles.mpr ⟨cycles out a, hi, ?_⟩
  exact (image_congr (fun j hj => congrArg (out j) (h j hj))).trans cycles_image

theorem Extends.trans (h : Extends out a b) (g : Extends out b c) : Extends out a c :=
  fun i hi => (g i (h.subset hi)).trans (h i hi)

theorem Extends.reverse (h : Extends out a b)
    (hle : (cycles out b).card ≤ (cycles out a).card) : Extends out b a := by
  have he := eq_of_subset_of_card_le h.subset hle
  exact fun i hi => (h i (he.symm ▸ hi)).symm

theorem Extends.equal {ψ : Vec I} (h : Extends out a b) (g : Extends out b a)
    (ht : NoTrap out) (hψ : FlipInvariant out ψ) : ψ a = ψ b := by
  have he := Subset.antisymm h.subset g.subset
  refine determined ht hψ ?_ ?_ drains_cycles (by rw [he]; exact drains_cycles)
  · intro i hi
    rw [notMem_compl] at hi ⊢
    exact cycles_image (out := out) (a := a) ▸ mem_image_of_mem _ hi
  · exact fun i hi => (h i (notMem_compl.mp hi)).symm

end Cubic
end Quantum3SAT
