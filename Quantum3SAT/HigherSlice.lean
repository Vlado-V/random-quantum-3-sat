/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherSliceBranch

/-!
# The low-degree slice identity

The erased site remains in each branch as a free tensor factor. Swapping
that coordinate with the index of a copy gives the linear equivalence
behind the factor of the local dimension on the left.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
  {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

namespace Slice

def branchEquiv (hq : Good q) (hf : GeneralPosition e f) (v : V)
    (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) (D : Coords (q v))
    (hD : ∀ (i : I) (hi : v ∈ e i) z, D z (ℓ ⟨i,hi⟩) = pair (f i v) z) :
    (Fin (q v) → ↥(solution e (prodRows e f))) ≃ₗ[ℂ]
      (∀ j : Fin (q v), ↥(branch e f v ℓ j)) where
  toFun ψ j := ⟨forward v D (fun a => (ψ a).val) j,
    forward_mem hq hf hD (fun a => (ψ a).property) j⟩
  invFun φ a := ⟨inverse v D (fun j => (φ j).val) a,
    inverse_mem hq hf hD (fun j => (φ j).property) a⟩
  left_inv ψ := by
    funext a
    exact Subtype.ext (congrFun (inverse_forward v D (fun b => (ψ b).val)) a)
  right_inv φ := by
    funext j
    exact Subtype.ext (congrFun (forward_inverse v D (fun k => (φ k).val)) j)
  map_add' ψ ψ' := by
    funext j
    exact Subtype.ext (congrFun (map_add (forward v D) (fun a => (ψ a).val)
      (fun a => (ψ' a).val)) j)
  map_smul' c ψ := by
    funext j
    exact Subtype.ext (congrFun (map_smul (forward v D) c (fun a => (ψ a).val)) j)

end Slice

/-- A site carrying at most as many clauses as its dimension can be
eliminated exactly. This identity requires no assumptions about the
degrees or incidence patterns of the other sites. -/
theorem prodDim_residual (hq : Good q) (hf : GeneralPosition e f) (v : V)
    (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) :
    q v * dim e (prodRows e f) =
      ∑ j : Fin (q v), dim (residual q e v ℓ j)
        (prodRows (residual q e v ℓ j) (residualFactors q e v ℓ j f)) := by
  obtain ⟨D,hD⟩ := hf.slice_coords v ℓ
  have h := (Slice.branchEquiv hq hf v ℓ D hD).finrank_eq
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  exact h

end Quantum3SAT.LocalDim
end
