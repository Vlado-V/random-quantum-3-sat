/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Prob
public import Mathlib.Data.Fintype.Perm

/-!
# A monotone coupling of endpoint throws with uniform triples

Complete each row to a three-element set, choosing arbitrarily. Apply the
same uniform permutation of the vertices to both versions of that row,
independently across rows. The original and completed lists now have the
desired laws and the completed rows contain all the original endpoints.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

variable {n m : ℕ}

theorem exists_extension (hn : 3 ≤ n) (w : Fin 3 → Fin n) :
    ∃ s : Triple n, ∀ j, w j ∈ s.val := by
  obtain ⟨s, hs, _, hc⟩ := exists_subsuperset_card_eq (subset_univ (univ.image w))
    (card_image_le.trans (by simp : #(univ : Finset (Fin 3)) ≤ 3)) (by simpa using hn)
  exact ⟨⟨s, hc⟩, fun j => hs (mem_image_of_mem _ (mem_univ j))⟩

noncomputable def extendRow (hn : 3 ≤ n) (w : Fin 3 → Fin n) : Triple n :=
  Classical.choose (exists_extension hn w)

def renameTriple (σ : Equiv.Perm (Fin n)) (s : Triple n) : Triple n :=
  ⟨s.val.map σ.toEmbedding, by rw [card_map, s.property]⟩

private theorem renameTriple_injective (σ : Equiv.Perm (Fin n)) :
    Function.Injective (renameTriple σ) :=
  fun _ _ h => Subtype.ext (map_injective σ.toEmbedding (congrArg Subtype.val h))

private theorem renameTriple_mul (σ τ : Equiv.Perm (Fin n)) (s : Triple n) :
    renameTriple (σ * τ) s = renameTriple σ (renameTriple τ s) := by
  apply Subtype.ext
  exact (map_map τ.toEmbedding σ.toEmbedding s.val).symm

private theorem exists_renameTriple (s t : Triple n) :
    ∃ σ : Equiv.Perm (Fin n), renameTriple σ s = t := by
  let e := equivOfCardEq (s.property.trans t.property.symm)
  let σ := Equiv.extendSubtype (p := fun x => x ∈ s.val)
    (q := fun x => x ∈ t.val) e
  refine ⟨σ, Subtype.ext ?_⟩
  apply Finset.eq_of_subset_of_card_le _ (by rw [(renameTriple σ s).property, t.property])
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  exact Equiv.extendSubtype_mem e x hx

/-- The auxiliary independent row permutations effect the coupling. -/
abbrev RepairSpace (n m : ℕ) := Toss n m × (Fin m → Equiv.Perm (Fin n))

def rawToss (z : RepairSpace n m) : Toss n m := fun i j => z.2 i (z.1 i j)

noncomputable def repaired (hn : 3 ≤ n) (z : RepairSpace n m) : Fin m → Triple n :=
  fun i => renameTriple (z.2 i) (extendRow hn (z.1 i))

theorem ends_subset_repaired (hn : 3 ≤ n) (z : RepairSpace n m) (i : Fin m) :
    ends (rawToss z) i ⊆ supports (repaired hn z) i := by
  intro y hy
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  exact mem_map.mpr ⟨z.1 i j, Classical.choose_spec (exists_extension hn (z.1 i)) j, rfl⟩

theorem pr_rawToss (P : Toss n m → Prop) :
    pr (fun z : RepairSpace n m => P (rawToss z)) = pr P := by
  let e : Equiv.Perm (RepairSpace n m) :=
    Equiv.prodCongrLeft fun σ => Equiv.piCongrRight fun i =>
      (Equiv.refl (Fin 3)).arrowCongr (σ i)
  exact (pr_equiv e (fun z => P z.1)).trans (pr_left P)

theorem pr_repaired (hn : 3 ≤ n) (P : (Fin m → Triple n) → Prop) :
    pr (fun z : RepairSpace n m => P (repaired hn z)) = pr P := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  apply pr_map_of_equiv_fibers (repaired hn)
  intro a b
  choose σ hσ using fun i => exists_renameTriple (a i) (b i)
  let e : Equiv.Perm (RepairSpace n m) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.mulLeft σ)
  refine ⟨Equiv.subtypeEquiv e ?_⟩
  intro z
  have he (i : Fin m) : repaired hn (e z) i = renameTriple (σ i) (repaired hn z i) :=
    renameTriple_mul (σ i) (z.2 i) (extendRow hn (z.1 i))
  constructor
  · intro h
    exact funext fun i => by rw [he, h, hσ]
  · intro h
    exact funext fun i => renameTriple_injective (σ i)
      ((he i).symm.trans ((congrFun h i).trans (hσ i).symm))

end Quantum3SAT
