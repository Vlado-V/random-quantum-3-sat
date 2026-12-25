/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherSliceBasis
public import Quantum3SAT.HigherSliceClause
public import Quantum3SAT.HigherResidual

/-!
# Matching the forward and inverse maps to the residual clauses

For a retained row, the new coordinate of its incident factor is exactly
its evaluation. For an omitted row, the inverse map takes values in the
kernel of that evaluation.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim.Slice

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
  {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

abbrev branch (e : I → Finset V) (f : I → Factors q) (v : V)
    (ℓ : {i : I // v ∈ e i} ↪ Fin (q v)) (j : Fin (q v)) : Plane q :=
  solution (residual q e v ℓ j) (prodRows (residual q e v ℓ j) (residualFactors q e v ℓ j f))

variable (hq : Good q) (hf : GeneralPosition e f) {v : V}
  {ℓ : {i : I // v ∈ e i} ↪ Fin (q v)} {D : Coords (q v)}
  (hD : ∀ (i : I) (hi : v ∈ e i) z, D z (ℓ ⟨i,hi⟩) = pair (f i v) z)

include hq hf hD

theorem forwardOp_mem (a j : Fin (q v))
    {ψ : Vec q} (hψ : ψ ∈ solution e (prodRows e f)) :
    siteOp q v (forwardOp D j a) ψ ∈ branch e f v ℓ j := by
  apply mem_iff_rows.mpr
  intro i
  change siteOp q v (forwardOp D j a) ψ ∈ rowKernel ((e i.val).erase v) (f i.val)
  apply siteOp_row_of_kernel hq hf i.val v _ _ _ hψ
  · exact fun w hw hv => mem_erase.mpr ⟨hv, hw⟩
  · intro hi z hz
    have hj := (mem_retained q e v ℓ j).mp i.property hi
    apply forwardOp_zero
    rw [← hj, hD _ hi, hz]

theorem inverseOp_mem (a j : Fin (q v)) {φ : Vec q}
    (hφ : φ ∈ branch e f v ℓ j) :
    siteOp q v (inverseOp D a j) φ ∈ solution e (prodRows e f) := by
  apply mem_iff_rows.mpr
  intro i
  by_cases hi : i ∈ retained q e v ℓ j
  · let k : ↥(retained q e v ℓ j) := ⟨i,hi⟩
    exact siteOp_row_of_kernel hq (hf.residual v ℓ j) k v (inverseOp D a j)
      (fun _ hw _ => (mem_erase.mp hw).2) (fun hv => False.elim (notMem_erase v _ hv)) hφ
  · rw [mem_retained] at hi
    push Not at hi
    obtain ⟨hv,hne⟩ := hi
    apply siteOp_row_of_range _ hv
    intro z
    rw [← hD i hv]
    exact inverseOp_zero D a hne z

theorem forward_mem {ψ : Fin (q v) → Vec q}
    (hψ : ∀ a, ψ a ∈ solution e (prodRows e f)) (j : Fin (q v)) :
    forward v D ψ j ∈ branch e f v ℓ j := by
  rw [forward_eq_sum]
  exact Submodule.sum_mem _ fun a _ => forwardOp_mem hq hf hD a j (hψ a)

theorem inverse_mem {φ : Fin (q v) → Vec q}
    (hφ : ∀ j, φ j ∈ branch e f v ℓ j) (a : Fin (q v)) :
    inverse v D φ a ∈ solution e (prodRows e f) := by
  rw [inverse_eq_sum]
  exact Submodule.sum_mem _ fun j _ => inverseOp_mem hq hf hD a j (hφ j)

end Quantum3SAT.LocalDim.Slice
end
