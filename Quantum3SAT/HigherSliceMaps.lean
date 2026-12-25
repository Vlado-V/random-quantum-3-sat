/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherSiteBasic

/-!
# Interchanging the free site and the copy index

Take one copy of the solution space per value of the site. In each fiber
we change coordinates by the same invertible map, placing the transformed
coordinate in the copy index. The old copy index occupies the free site.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim.Slice

variable {V : Type} [DecidableEq V] {q : V → ℕ} {d : ℕ}

abbrev Coords (d : ℕ) := (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)

def forwardOp (D : Coords d) (j a : Fin d) : Module.End ℂ (Fin d → ℂ) where
  toFun z b := if b = a then D z j else 0
  map_add' x y := by funext b; by_cases h : b = a <;> simp [h]
  map_smul' r x := by funext b; by_cases h : b = a <;> simp [h]

def inverseOp (D : Coords d) (a j : Fin d) : Module.End ℂ (Fin d → ℂ) where
  toFun z := D.symm (fun b => if b = j then z a else 0)
  map_add' x y := by
    rw [← map_add]
    apply congrArg D.symm
    funext b
    by_cases h : b = j <;> simp [h]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    apply congrArg D.symm
    funext b
    by_cases h : b = j <;> simp [h]

theorem forwardOp_zero {D : Coords d} {j : Fin d} {z : Fin d → ℂ}
    (h : D z j = 0) (a : Fin d) : forwardOp D j a z = 0 := by
  funext b
  change (if b = a then D z j else 0) = 0
  simp [h]

theorem inverseOp_zero (D : Coords d) (a : Fin d) {i j : Fin d}
    (h : i ≠ j) (z : Fin d → ℂ) : D (inverseOp D a j z) i = 0 := by
  change D (D.symm (fun b => if b = j then z a else 0)) i = 0
  simp [h]

variable (v : V) (D : Coords (q v))

def forward : Module.End ℂ (Fin (q v) → Vec q) where
  toFun ψ j x := D (fun b => ψ (x v) (update x v b)) j
  map_add' ψ φ := by
    funext j x
    exact congrFun (map_add D (fun b => ψ (x v) (update x v b))
      (fun b => φ (x v) (update x v b))) j
  map_smul' c ψ := by
    funext j x
    exact congrFun (map_smul D c (fun b => ψ (x v) (update x v b))) j

def inverse : Module.End ℂ (Fin (q v) → Vec q) where
  toFun φ a x := D.symm (fun j => φ j (update x v a)) (x v)
  map_add' ψ φ := by
    funext a x
    exact congrFun (map_add D.symm (fun j => ψ j (update x v a))
      (fun j => φ j (update x v a))) (x v)
  map_smul' c ψ := by
    funext a x
    exact congrFun (map_smul D.symm c (fun j => ψ j (update x v a))) (x v)

theorem inverse_forward (ψ : Fin (q v) → Vec q) : inverse v D (forward v D ψ) = ψ := by
  funext a x
  change D.symm (fun j => D (fun b => ψ (update x v a v) (update (update x v a) v b)) j)
    (x v) = ψ a x
  simp

theorem forward_inverse (φ : Fin (q v) → Vec q) : forward v D (inverse v D φ) = φ := by
  funext j x
  change D (fun b => D.symm (fun k => φ k (update (update x v b) v (x v))) (update x v b v))
    j = φ j x
  simp

theorem forward_eq_sum (ψ : Fin (q v) → Vec q) (j : Fin (q v)) :
    forward v D ψ j = ∑ a, siteOp q v (forwardOp D j a) (ψ a) := by
  funext x
  simp only [Finset.sum_apply]
  change D (fun b => ψ (x v) (update x v b)) j =
    ∑ a, if x v = a then D (fun b => ψ a (update x v b)) j else 0
  simp

theorem inverse_eq_sum (φ : Fin (q v) → Vec q) (a : Fin (q v)) :
    inverse v D φ a = ∑ j, siteOp q v (inverseOp D a j) (φ j) := by
  funext x
  let u (j b : Fin (q v)) := if b = j then φ j (update x v a) else 0
  have hu : ∑ j, u j = fun j => φ j (update x v a) := by
    funext b
    simp [u]
  simp only [Finset.sum_apply]
  change D.symm (fun j => φ j (update x v a)) (x v) = ∑ j, D.symm (u j) (x v)
  calc
    _ = D.symm (∑ j, u j) (x v) := by rw [hu]
    _ = _ := by rw [map_sum, Finset.sum_apply]

end Quantum3SAT.LocalDim.Slice
end
