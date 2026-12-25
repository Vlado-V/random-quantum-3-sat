/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanLinearDefs
public import Mathlib.Data.Fintype.BigOperators

/-! # Contraction of the determinant test with a product state

Each permutation of the columns uses each petal exactly once. The fourth
factor is a signed coordinate on the complementary pair of bits. The sum
over all words therefore separates into five independent one-bit sums.
-/

@[expose] public section
noncomputable section
open Finset
namespace Quantum3SAT.Flower.Contraction

/-- An assignment to one clause, padded with zero on the other two petals. -/
def assignment (i : Fin 3) (j : Fin 4) (b : Bit) : Word Site :=
  Sum.elim (pair j) (fun k => if k = i then b else 0)

/-- A coordinate on the common two sites of a product state. -/
def root (z : Site → LocalVec) (j : Fin 4) : ℂ :=
  ∏ b, z (.inl b) (pair j b)

def parity (j : Fin 4) : ℂ := if pair j 0 = pair j 1 then 1 else -1

/-- The three clauses evaluated on their petals, followed by the polarization
of the determinant on the two common sites. -/
def contracted (c : Fin 3 → Vec Site) (z : Site → LocalVec) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of (Fin.snoc
    (fun i j => ∑ b, c i (assignment i j b) * z (.inr i) b)
    (fun j => parity j * ∏ b, z (.inl b) (1 - pair j b)))

private theorem term (c : Fin 3 → Vec Site) (z : Site → LocalVec) (σ : Fin 4 → Fin 4) :
    ∑ w, (∏ i, stack c w i (σ i)) * pureState z w =
      ∏ i, contracted c z i (σ i) := by
  let j := σ (Fin.last 3)
  let g : Site → Bit → ℂ := Sum.elim
    (fun k b => if b = 1 - pair j k then z (.inl k) b else 0)
    (fun i b => c i (assignment i (σ i.castSucc) b) * z (.inr i) b)
  have h (w : Word Site) :
      (∏ i, stack c w i (σ i)) * pureState z w = parity j * ∏ v, g v (w v) := by
    rw [Fin.prod_univ_castSucc, pureState, Fintype.prod_sum_type,
      Fintype.prod_sum_type (fun v => g v (w v))]
    simp only [stack, Matrix.of_apply, Fin.snoc_last, Fin.snoc_castSucc, g, Sum.elim_inl,
      Sum.elim_inr, Fintype.prod_ite_zero, prod_mul_distrib]
    by_cases hp : ∀ k, w (.inl k) = 1 - pair j k
    · rw [ite_eq_left hp, ite_eq_left hp]
      unfold parity assignment
      ac_rfl
    · rw [ite_eq_right hp, ite_eq_right hp, mul_zero, zero_mul, zero_mul, mul_zero]
  simp_rw [h]
  rw [← mul_sum, ← Fintype.prod_sum g, Fintype.prod_sum_type,
    Fin.prod_univ_castSucc (fun i => contracted c z i (σ i))]
  simp only [contracted, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last,
    g, Sum.elim_inl, Sum.elim_inr, sum_ite_eq', mem_univ, ↓reduceIte]
  ac_rfl

private theorem det_rows (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det = ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem sum_extra (c : Fin 3 → Vec Site) (z : Site → LocalVec) :
    ∑ w, extra c w * pureState z w = (contracted c z).det := by
  simp_rw [extra, det_rows, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  simp only [mul_assoc, ← mul_sum, term]

end Quantum3SAT.Flower.Contraction
end
