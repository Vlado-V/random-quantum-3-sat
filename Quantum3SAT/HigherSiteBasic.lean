/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDefs

/-! # Action of one site and the standard product basis -/
@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim
variable {V I : Type} {q : V → ℕ} [DecidableEq V]

/-- Act on every fiber of the specified coordinate by the same matrix. -/
def siteOp (q : V → ℕ) (v : V) (A : Module.End ℂ (Fin (q v) → ℂ)) :
    Module.End ℂ (Vec q) where
  toFun ψ x := A (fun b => ψ (update x v b)) (x v)
  map_add' ψ φ := by
    funext x
    exact congrFun (map_add A (fun b => ψ (update x v b)) (fun b => φ (update x v b))) (x v)
  map_smul' a ψ := by
    funext x
    exact congrFun (map_smul A a (fun b => ψ (update x v b))) (x v)

theorem siteOp_apply (v : V) (A : Module.End ℂ (Fin (q v) → ℂ)) (ψ : Vec q) (x : Word q) :
    siteOp q v A ψ x = A (fun b => ψ (update x v b)) (x v) := rfl

theorem siteOp_sub (v : V) (A B : Module.End ℂ (Fin (q v) → ℂ)) :
    siteOp q v (A-B) = siteOp q v A - siteOp q v B := rfl

theorem siteOp_id (q : V → ℕ) (v : V) :
    siteOp q v LinearMap.id = LinearMap.id := by
  apply LinearMap.ext
  intro ψ
  funext x
  simp only [siteOp_apply, LinearMap.id_apply, update_eq_self]

variable [Fintype V]

theorem pureState_update_word (v : V) (z : Factors q) (x : Word q) (b : Fin (q v)) :
    pureState z (update x v b) = z v b * ∏ w ∈ univ.erase v, z w (x w) := by
  rw [pureState, ← mul_prod_erase _ _ (mem_univ v), update_self]
  congr 1
  apply prod_congr rfl
  intro w hw
  rw [update_of_ne (mem_erase.mp hw).1]

theorem pureState_update_factor (v : V) (z : Factors q) (x : Word q) (u : Fin (q v) → ℂ) :
    pureState (update z v u) x = u (x v) * ∏ w ∈ univ.erase v, z w (x w) := by
  rw [pureState, ← mul_prod_erase _ _ (mem_univ v), update_self]
  congr 1
  apply prod_congr rfl
  intro w hw
  rw [update_of_ne (mem_erase.mp hw).1]

/-- A one-site operator changes just the corresponding factor of a pure vector. -/
theorem siteOp_pure (v : V) (A : Module.End ℂ (Fin (q v) → ℂ)) (z : Factors q) :
    siteOp q v A (pureState z) = pureState (update z v (A (z v))) := by
  funext x
  have hs : (fun b => pureState z (update x v b)) =
      (∏ w ∈ univ.erase v, z w (x w)) • z v := by
    funext b
    rw [pureState_update_word, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [siteOp_apply, hs, map_smul, pureState_update_factor, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Local coordinate vectors for the word `x`. -/
def coord (x : Word q) : Factors q := fun v b => if b = x v then 1 else 0

omit [DecidableEq V] in
theorem pureState_coord (x y : Word q) :
    pureState (coord x) y = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp [pureState, coord]
  · rw [ite_eq_right h, pureState]
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ v) (by simp [coord, Ne.symm hv])

/-- The standard basis is formed by pure states. -/
theorem pureState_expansion (ψ : Vec q) :
    ψ = ∑ x, ψ x • pureState (coord x) := by
  funext y
  simp [pureState_coord]

theorem pureState_induction {P : Vec q → Prop} (ψ : Vec q)
    (hp : ∀ z, P (pureState z)) (h₀ : P 0)
    (ha : ∀ x y, P x → P y → P (x + y)) (hs : ∀ (a : ℂ) x, P x → P (a • x)) : P ψ := by
  rw [pureState_expansion ψ]
  exact sum_induction _ P ha h₀ (fun x _ => hs _ _ (hp _))

theorem W_empty (f : I → Factors q) : W f ∅ = ⊤ := by
  apply top_unique
  intro ψ _
  apply pureState_induction ψ
  · intro z
    exact Submodule.subset_span ⟨z, rfl, by simp⟩
  · exact (W f ∅).zero_mem
  · exact fun _ _ => (W f ∅).add_mem
  · exact fun a _ => (W f ∅).smul_mem a

end Quantum3SAT.LocalDim
end
