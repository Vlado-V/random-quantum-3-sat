/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Prob
public import Mathlib.Data.Fintype.Perm

/-!
# Coupling ordered lists by random permutations

Use an independent uniform permutation of the sites at each position.
The first three images form a uniform triple and the first two form a
uniform pair inside it. More generally any prescribed initial segment
has the uniform law on supports of its size.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {n m k : ℕ} {d : Fin m → ℕ}

private theorem exists_edge_perm (a b : SizedEdge n k) :
    ∃ σ : Equiv.Perm (Fin n), a.val.map σ.toEmbedding = b.val := by
  let e : a.val ≃ b.val := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, a.property, b.property])
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : a.val => i.val) (fun i => (e i).val)
    Subtype.val_injective (Subtype.val_injective.comp e.injective)
  refine ⟨σ, eq_of_subset_of_card_le ?_ (by rw [card_map, a.property, b.property])⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  change σ y ∈ b.val
  exact (hσ ⟨y,hy⟩).symm ▸ (e ⟨y,hy⟩).property

private def permuteSites (τ : Fin m → Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin m → Equiv.Perm (Fin n)) where
  toFun w i := (w i).trans (τ i)
  invFun w i := (w i).trans (τ i).symm
  left_inv w := by funext i; ext j; simp
  right_inv w := by funext i; ext j; simp

/-- Use the first prescribed number of images of each permutation. -/
def initialSupports (h : ∀ i, d i ≤ n) (w : Fin m → Equiv.Perm (Fin n)) : Mixture n d :=
  fun i => ⟨(univ.map (Fin.castLEEmb (h i))).map (w i).toEmbedding, by simp⟩

private theorem initialSupports_permute (h : ∀ i, d i ≤ n)
    (τ w : Fin m → Equiv.Perm (Fin n)) (i : Fin m) :
    (initialSupports h (permuteSites τ w) i).val =
      (initialSupports h w i).val.map (τ i).toEmbedding := by
  simp only [initialSupports, map_map]
  rfl

/-- Uniform permutations give exactly the independent support law. -/
theorem pr_initialSupports (h : ∀ i, d i ≤ n) (P : Mixture n d → Prop) :
    pr (fun w => P (initialSupports h w)) = pr P := by
  apply pr_map_of_equiv_fibers (initialSupports h)
  intro a b
  choose τ hτ using fun i => exists_edge_perm (a i) (b i)
  refine ⟨Equiv.subtypeEquiv (permuteSites τ) ?_⟩
  intro w
  constructor
  · intro he
    funext i
    apply Subtype.ext
    rw [initialSupports_permute, he, hτ]
  · intro he
    funext i
    apply Subtype.ext
    apply map_injective (τ i).toEmbedding
    rw [← initialSupports_permute, he, hτ]

/-- Under the shared permutations, smaller prescribed sizes give
pointwise subsets of the larger supports. -/
theorem initialSupports_subset {b : Fin m → ℕ} (h : ∀ i, d i ≤ n)
    (g : ∀ i, b i ≤ n) (hd : ∀ i, d i ≤ b i)
    (w : Fin m → Equiv.Perm (Fin n)) (i : Fin m) :
    mixSupports (initialSupports h w) i ⊆ mixSupports (initialSupports g w) i := by
  apply map_subset_map.mpr
  intro v hv
  obtain ⟨x, _, rfl⟩ := mem_map.mp hv
  exact mem_map.mpr ⟨Fin.castLE (hd i) x, mem_univ _, rfl⟩

end Quantum3SAT
