/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDefs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fintype

/-!
# Coordinates adapted to the rows at one site

An independent partial family of covectors can be prescribed at any
specified set of coordinate labels. This fixes the correspondence between
incident rows and branches of the dimension recursion.
-/

@[expose] public section
noncomputable section
open Finset Function Module
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim

namespace Slice

variable {d : ℕ} {J : Type} [Finite J]

theorem prescribe_basis {f : J → Fin d → ℂ} (h : LinearIndependent ℂ f) (ℓ : J ↪ Fin d) :
    ∃ B : Basis (Fin d) ℂ (Fin d → ℂ), ∀ i, B (ℓ i) = f i := by
  let A := Basis.extend h.linearIndepOn_id
  let E := A.indexEquiv (Pi.basisFun ℂ (Fin d))
  let u : J → ↥(h.linearIndepOn_id.extend (Set.subset_univ _)) :=
    fun i => ⟨f i, h.linearIndepOn_id.subset_extend _ (Set.mem_range_self i)⟩
  have hu : Injective u := fun _ _ h' => h.injective (congrArg Subtype.val h')
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair ℓ (E ∘ u) ℓ.injective
    (E.injective.comp hu)
  refine ⟨A.reindex (E.trans σ.symm), fun i => ?_⟩
  rw [Basis.reindex_apply]
  change A (E.symm (σ (ℓ i))) = f i
  rw [hσ, comp_apply, Equiv.symm_apply_apply]
  exact Basis.extend_apply_self h.linearIndepOn_id (u i)

theorem prescribe_coords {f : J → Fin d → ℂ} (h : LinearIndependent ℂ f) (ℓ : J ↪ Fin d) :
    ∃ D : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ), ∀ i z, D z (ℓ i) = pair (f i) z := by
  obtain ⟨B,hB⟩ := prescribe_basis h ℓ
  let A : Matrix (Fin d) (Fin d) ℂ := Matrix.of B
  have hs : Surjective A.mulVecLin :=
    LinearIndependent.mulVec_surjective (M := A) B.linearIndependent
  refine ⟨LinearEquiv.ofBijective A.mulVecLin ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩,
    fun i z => ?_⟩
  change pair (B (ℓ i)) z = _
  rw [hB]

end Slice

variable {I V : Type} [Fintype I] [DecidableEq V]
  {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

theorem GeneralPosition.slice_coords (hf : GeneralPosition e f) (v : V)
    (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) :
    ∃ D : (Fin (q v) → ℂ) ≃ₗ[ℂ] (Fin (q v) → ℂ),
      ∀ (i : I) (hi : v ∈ e i) z, D z (ℓ ⟨i,hi⟩) = pair (f i v) z := by
  let S := univ.filter fun i => v ∈ e i
  have hc : S.card ≤ q v := by
    simpa only [S, Fintype.card_fin, Fintype.card_subtype] using Fintype.card_le_of_embedding ℓ
  let r : {i : I // v ∈ e i} → ↥S := fun i => ⟨i.1,mem_filter.mpr ⟨mem_univ _,i.2⟩⟩
  have hr : Injective r := fun _ _ he => Subtype.ext (congrArg (fun i : ↥S => i.val) he)
  have h : LinearIndependent ℂ (fun i : {i : I // v ∈ e i} => f i.val v) :=
    (hf v S (fun i hi => (mem_filter.mp hi).2) hc).comp r hr
  obtain ⟨D,hD⟩ := Slice.prescribe_coords h ℓ
  exact ⟨D, fun i hi => hD ⟨i,hi⟩⟩

end Quantum3SAT.LocalDim
end
