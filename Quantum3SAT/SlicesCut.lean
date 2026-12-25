/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.SlicesBasic

/-! # Contraction and extension at a single qubit -/
@[expose] public section
noncomputable section
open Finset Function Module
open scoped Classical BigOperators
namespace Quantum3SAT.Slices
variable {V I : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {f : I → V → LocalVec}
  {E : Finset V} {g : V → LocalVec} {v : V} {ψ : Vec V}


variable {u a : LocalVec}

/-- The copy of the space on the remaining sites obtained by ignoring the bit at `v`. -/
def flat (v : V) : Plane V where
  carrier := {ψ | ∀ (x : Word V) (b : Bit), ψ (update x v b) = ψ x}
  zero_mem' := by intro x b; rfl
  add_mem' := by
    intro φ ψ hφ hψ x b
    rw [Pi.add_apply, Pi.add_apply, hφ x b, hψ x b]
  smul_mem' := by
    intro z ψ hψ x b
    rw [Pi.smul_apply, Pi.smul_apply, hψ x b]

/-- Contract the tensor with `u` at `v`, regarding the result as independent of bit `v`. -/
def cut (v : V) (u : LocalVec) : Vec V →ₗ[ℂ] Vec V where
  toFun ψ x := ∑ b, u b * ψ (update x v b)
  map_add' φ ψ := by funext x; simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' z ψ := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Adjoin a local factor. Only the restriction to `flat v` is used as a tensor product. -/
def put (v : V) (a : LocalVec) : Vec V →ₗ[ℂ] Vec V where
  toFun ψ x := a (x v) * ψ x
  map_add' φ ψ := by funext x; exact mul_add _ _ _
  map_smul' z ψ := by funext x; exact mul_left_comm _ _ _

omit [Fintype V] in
theorem cut_apply (v : V) (u : LocalVec) (ψ : Vec V) (x : Word V) :
    cut v u ψ x = ∑ b, u b * ψ (update x v b) := rfl

omit [Fintype V] [DecidableEq V] in
theorem put_apply (v : V) (a : LocalVec) (ψ : Vec V) (x : Word V) :
    put v a ψ x = a (x v) * ψ x := rfl

omit [Fintype V] in
theorem cut_flat (v : V) (u : LocalVec) (ψ : Vec V) : cut v u ψ ∈ flat v := by
  intro x b
  simp only [cut_apply, update_idem]

omit [Fintype V] in
theorem cut_put (u a : LocalVec) (hψ : ψ ∈ flat v) : cut v u (put v a ψ) = pairing u a • ψ := by
  funext x
  have hc : ∀ b : Bit, ψ (update x v b) = ψ x := hψ x
  simp only [cut_apply, put_apply, Fin.sum_univ_two, update_self, hc, pairing, Pi.smul_apply,
    smul_eq_mul, add_mul, mul_assoc]

theorem pure_bit (h : V → LocalVec) (x : Word V) (v : V) (b : Bit) :
    pureState h (update x v b) = h v b * ∏ w ∈ univ.erase v, h w (x w) := by
  rw [pureState, ← mul_prod_erase _ _ (mem_univ v), update_self]
  congr 1
  apply prod_congr rfl
  intro w hw
  rw [update_of_ne (mem_erase.mp hw).1]

theorem pure_factor (h : V → LocalVec) (x : Word V) (v : V) (u : LocalVec) :
    pureState (update h v u) x = u (x v) * ∏ w ∈ univ.erase v, h w (x w) := by
  rw [pureState, ← mul_prod_erase _ _ (mem_univ v), update_self]
  congr 1
  apply prod_congr rfl
  intro w hw
  rw [update_of_ne (mem_erase.mp hw).1]

/-- Swap an extra bit with the entry at a chosen location. -/
theorem exchange (v : V) (F : Word V → Bit → ℂ) :
    ∑ x, ∑ b, F x b = ∑ x, ∑ b, F (update x v b) (x v) := by
  let s : Word V × Bit → Word V × Bit := fun p => (update p.1 v p.2, p.1 v)
  have hs : Involutive s := by
    rintro ⟨x, b⟩
    simp [s, update_idem]
  let G : Word V × Bit → ℂ := fun p => F p.1 p.2
  have H := Fintype.sum_equiv (show Word V × Bit ≃ Word V × Bit from ⟨s, s, hs, hs⟩)
    (G ∘ s) G (fun _ => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type G] at H
  exact H.symm

theorem test_cut (v : V) (u : LocalVec) (h : V → LocalVec) (ψ : Vec V) :
    ∑ x, pureState h x * cut v u ψ x =
      (∑ b, h v b) * ∑ x, pureState (update h v u) x * ψ x := by
  simp only [cut_apply, mul_sum]
  rw [exchange v]
  apply sum_congr rfl
  intro x _
  rw [sum_mul]
  apply sum_congr rfl
  intro b _
  rw [pure_bit, pure_factor, update_idem, update_eq_self]
  ring

/-- An incident row must have precisely this local factor. For a nonincident row
the contraction is unrestricted. -/
theorem Tests.cut (hψ : Tests E g ψ) (hv : v ∈ E → g v = u) :
    Tests (E.erase v) g (Slices.cut v u ψ) := by
  intro h hh
  rw [test_cut]
  have h' : ∀ w ∈ E, update h v u w = g w := by
    intro w hw
    by_cases hne : w = v
    · subst w
      rw [update_self, hv hw]
    · rw [update_of_ne hne, hh w (mem_erase.mpr ⟨hne, hw⟩)]
  rw [hψ _ h', mul_zero]

theorem Tests.put (a : LocalVec) (hψ : Tests (E.erase v) g ψ) :
    Tests E g (Slices.put v a ψ) := by
  intro h hh
  let h' := update h v (fun b => h v b * a b)
  have hh' : ∀ w ∈ E.erase v, h' w = g w := by
    intro w hw
    obtain ⟨hv, hw⟩ := mem_erase.mp hw
    exact (update_of_ne hv _ _).trans (hh w hw)
  rw [← hψ h' hh']
  apply sum_congr rfl
  intro x _
  have hx := pure_bit h x v (x v)
  rw [update_eq_self] at hx
  unfold h'
  rw [put_apply, hx, pure_factor]
  ring

/-- Select the zero-coordinate slice. -/
def coord : LocalVec := fun b => if b = 0 then 1 else 0

omit [Fintype V] in
theorem sample (v : V) (ψ : Vec V) (x : Word V) :
    cut v coord ψ x = ψ (update x v 0) := by
  simp [cut_apply, coord]

omit [Fintype V] in
theorem sample_flat (hψ : ψ ∈ flat v) : cut v coord ψ = ψ := by
  funext x
  exact (sample v ψ x).trans (hψ x 0)

/-- Replacing one local factor of a pure tensor still gives a pure tensor, including
when the sampled coordinate vanishes. -/
theorem put_sample_pure (v : V) (a : LocalVec) (z : V → LocalVec) :
    put v a (cut v coord (pureState z)) =
      pureState (update z v (fun b => a b * z v 0)) := by
  funext x
  rw [put_apply, sample, pure_bit, pure_factor, mul_assoc]

/-- The column killed by an incidence automatically satisfies that entire clause. -/
theorem tests_annihilated (hv : v ∈ E) (ha : pairing (g v) a = 0) (hψ : ψ ∈ flat v) :
    Tests E g (put v a ψ) := by
  intro h hh
  have H := test_cut v (g v) (update h v coord) (put v a ψ)
  have hc : ∑ b, coord b = 1 := by simp [coord]
  rw [cut_put _ _ hψ, ha, zero_smul, update_idem, ← hh v hv, update_eq_self,
    update_self, hc, one_mul] at H
  rw [← H]
  simp

end Quantum3SAT.Slices
end
