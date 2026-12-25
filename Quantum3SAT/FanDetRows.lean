/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanDetExpand
public import Quantum3SAT.PerturbLocal
public import Mathlib.Tactic.Ring

/-! # The common-pair vector lies in the kernel of the contracted matrix

The first three rows evaluate the three clauses on the product state. The
last equation is the vanishing of the determinant of a two-by-two matrix
of rank at most one.
-/

@[expose] public section
open Finset Matrix
namespace Quantum3SAT.Flower.Contraction

private theorem pair_surjective : Function.Surjective pair := by
  have h : ∀ b c : Bit, ∃ j, pair j 0 = b ∧ pair j 1 = c := by decide
  intro p
  obtain ⟨j, h₀, h₁⟩ := h (p 0) (p 1)
  refine ⟨j, ?_⟩
  funext b
  exact (Fin.forall_fin_two.mpr ⟨h₀, h₁⟩ : ∀ k : Bit, pair j k = p k) b

private theorem pair_mem (i : Fin 3) : ∀ b : Bit, Sum.inl b ∈ edge i := by
  rw [Fin.forall_fin_two]
  simp [edge]

/-- Group the eight bit patterns on a clause by their common-pair assignment. -/
private theorem patterns (i : Fin 3) :
    Function.Bijective (fun (p : Fin 4 × Bit) (v : edge i) => assignment i p.1 p.2 v) := by
  constructor
  · intro p q h
    apply Prod.ext
    · have hinj : ∀ j k : Fin 4, pair j 0 = pair k 0 → pair j 1 = pair k 1 → j = k := by decide
      exact hinj _ _ (congrFun h ⟨_, pair_mem i 0⟩) (congrFun h ⟨_, pair_mem i 1⟩)
    · simpa [assignment] using congrFun h ⟨.inr i, by simp [edge]⟩
  · intro w
    obtain ⟨j, hj⟩ := pair_surjective (fun b => w ⟨_, pair_mem i b⟩)
    refine ⟨(j, w ⟨.inr i, by simp [edge]⟩), ?_⟩
    funext v
    rcases v with ⟨b | k, hv⟩
    · exact congrFun hj b
    · have hk : k = i := by simpa [edge] using hv
      subst k
      simp [assignment]

theorem clause (c : Fin 3 → Vec Site) (z : Site → LocalVec) (i : Fin 3) :
    ((contracted c z) *ᵥ root z) i.castSucc = localEval (edge i) (c i) z := by
  calc
    _ = ∑ p : Fin 4 × Bit,
          c i (assignment i p.1 p.2) * z (.inr i) p.2 * root z p.1 := by
      rw [Fintype.sum_prod_type]
      change (∑ j, contracted c z i.castSucc j * root z j) = _
      simp only [contracted, Matrix.of_apply, Fin.snoc_castSucc, sum_mul]
    _ = _ := by
      apply Fintype.sum_bijective _ (patterns i)
      intro p
      have he : (fun v : Site => if _h : v ∈ edge i then assignment i p.1 p.2 v else 0) =
          assignment i p.1 p.2 := by
        funext v
        cases v with
        | inl b => exact dite_eq_left (pair_mem i b)
        | inr k =>
          by_cases hk : k = i
          · exact dite_eq_left (by simp [edge, hk])
          · rw [dite_eq_right (by simp [edge, hk])]
            simp [assignment, hk]
      rw [he, prod_coe_sort _ (fun v => z v (assignment i p.1 p.2 v))]
      simp [edge, assignment, root, Fin.prod_univ_two]
      ac_rfl

theorem polarization (c : Fin 3 → Vec Site) (z : Site → LocalVec) :
    ((contracted c z) *ᵥ root z) (Fin.last 3) = 0 := by
  change (∑ j, contracted c z (Fin.last 3) j * root z j) = 0
  simp only [contracted, Matrix.of_apply, Fin.snoc_last, root, parity, Fin.sum_univ_four,
    Fin.prod_univ_two]
  simp [pair]
  ring

theorem root_ne_zero {z : Site → LocalVec} {y : Word Site} (hy : pureState z y ≠ 0) :
    root z ≠ 0 := by
  obtain ⟨j, hj⟩ := pair_surjective (fun b => y (.inl b))
  apply Function.ne_iff.mpr
  refine ⟨j, prod_ne_zero_iff.mpr ?_⟩
  intro b _
  rw [hj]
  exact prod_ne_zero_iff.mp hy (.inl b) (mem_univ _)

end Quantum3SAT.Flower.Contraction
