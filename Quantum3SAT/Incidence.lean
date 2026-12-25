/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.SlotsBasic

/-!
# Sparsity under restrictions of clauses

Consider a sparse family of at least two clauses. If every site in the union
has degree at least three, deleting one clause still leaves more clauses than
sites available for distinct representatives.
-/

@[expose] public section
open Finset

namespace Quantum3SAT

variable {I J V : Type} [DecidableEq V]
  {e : I → Finset V} {d : J → Finset V} {f : I → V → LocalVec}

theorem Transverse.subset_map (hf : Transverse e f) (a : J ↪ I)
    (hd : ∀ j, d j ⊆ e (a j)) : Transverse d (f ∘ a) := by
  refine ⟨fun j v hv => hf.1 (a j) v (hd j hv), ?_⟩
  intro i j hij v hv
  rcases mem_inter.mp hv with ⟨hi, hj⟩
  exact hf.2 (a i) (a j) (fun he => hij (a.injective he)) v
    (mem_inter.mpr ⟨hd i hi, hd j hj⟩)

theorem Transverse.comp (hf : Transverse e f) (a : J ↪ I) :
    Transverse (e ∘ a) (f ∘ a) := hf.subset_map a (fun _ => Subset.rfl)

theorem Transverse.shrink {e' : I → Finset V} (hf : Transverse e f)
    (he : ∀ i, e' i ⊆ e i) : Transverse e' f :=
  hf.subset_map (Function.Embedding.refl I) he

variable [Fintype V]

theorem Sparse.subset_map (hs : Sparse e) (a : J ↪ I) (hd : ∀ j, d j ⊆ e (a j)) :
    Sparse d :=
  (hs.comp a).shrink hd

/-- If all used sites have degree at least three and there are at least two
more clauses than heavy sites, deleting any single clause leaves no SDR. -/
theorem no_sdr_sub_of_heavy_bound [Fintype I]
    (hsum : (heavy e univ).card + 2 ≤ Fintype.card I)
    (h : ∀ v, deg e univ v ≠ 1 ∧ deg e univ v ≠ 2) (i : I) :
    ¬ SDR (fun j : {j : I // j ≠ i} => e j.val) := by
  classical
  rintro ⟨a, ha, he⟩
  have him : univ.image a ⊆ heavy e univ := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    have hp : 0 < deg e univ (a j) :=
      card_pos.mpr ⟨j.val, mem_filter.mpr ⟨mem_univ _, he j⟩⟩
    obtain ⟨h1, h2⟩ := h (a j)
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hcard := card_le_card him
  rw [card_image_of_injective _ ha, card_univ, Fintype.card_subtype_compl] at hcard
  have heq : Fintype.card {x : I // x = i} = 1 := Fintype.card_unique
  rw [heq] at hcard
  omega

/-- Without degree-one or degree-two sites, even the deletion of any one
clause leaves a deficient family. -/
theorem no_sdr_sub_of_dense [Fintype I] (hs : Sparse e) (hi : 2 ≤ Fintype.card I)
    (h : ∀ v, deg e univ v ≠ 1 ∧ deg e univ v ≠ 2) (i : I) :
    ¬ SDR (fun j : {j : I // j ≠ i} => e j.val) := by
  apply no_sdr_sub_of_heavy_bound _ h i
  simpa only [card_univ] using hs univ (by rwa [card_univ])

end Quantum3SAT
