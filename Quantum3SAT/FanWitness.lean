/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.FanLinearDefs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-! # A product specialization with thirteen independent tests

The common-pair rows are the indicators of `00` and `11`, followed by the all-ones
row. All petal rows are the indicator of zero. Three coordinate functionals on
each petal slice recover the coefficients of the twelve lifted tests. At the zero
petal word, a fourth functional separates the determinant from their span.
-/
@[expose] public section
open Finset
namespace Quantum3SAT.Flower

private noncomputable def common (i : Fin 3) (b : Bit) : ℂ :=
  if i = 0 then (if b = 0 then 1 else 0)
  else if i = 1 then (if b = 1 then 1 else 0) else 1

private noncomputable def witness (i : Fin 3) : Site → LocalVec :=
  Sum.elim (fun _ => common i) (fun _ b => if b = 0 then 1 else 0)

private noncomputable def coeff := prodRows edge witness

private noncomputable def table (i : Fin 3) (j : Fin 4) : ℂ :=
  common i (pair j 0) * common i (pair j 1)

private def word (j : Fin 4) (y : Word (Fin 3)) : Word Site := Sum.elim (pair j) y

private theorem coeff_word (i : Fin 3) (j : Fin 4) (y : Word (Fin 3)) :
    coeff i (word j y) = if y i = 0 then table i j else 0 := by
  simp [coeff, prodRows, prodRow, edge, word, witness, table, mul_ite]

private theorem off_edge (t : Test) (j : Fin 4) (y : Word (Fin 3)) :
    (∀ v ∉ edge t.1, word j y v = padded t.2.val v) ↔ ∀ k, k ≠ t.1 → y k = t.2.val k := by
  constructor
  · intro h k hk
    exact h (.inr k) (by simp [edge, hk])
  · rintro h (b | k) hv
    · fin_cases b <;> simp [edge] at hv
    · exact h k (by simpa [edge] using hv)

private theorem ordinary_word (t : Test) (j : Fin 4) (y : Word (Fin 3)) :
    ordinary coeff t (word j y) = if y = t.2.val then table t.1 j else 0 := by
  simp only [ordinary, lifted, off_edge, coeff_word]
  by_cases h : y = t.2.val
  · subst y
    simp [t.2.property]
  rw [ite_eq_right h]
  split
  · rename_i ho
    apply ite_eq_right
    intro hy
    apply h
    funext k
    by_cases hk : k = t.1
    · rw [hk, hy, t.2.property]
    · exact ho k hk
  · rfl

private noncomputable def coordinate (j : Fin 4) (y : Word (Fin 3)) :
    Vec Site →ₗ[ℂ] ℂ := LinearMap.proj (word j y)

private noncomputable def isolate (t : Test) : Vec Site →ₗ[ℂ] ℂ :=
  let atPair := fun j => coordinate j t.2.val
  if t.1 = 0 then atPair 0 - atPair 1 else if t.1 = 1 then atPair 3 - atPair 1 else atPair 1

private theorem coordinate_ordinary (j : Fin 4) (y : Word (Fin 3)) (s : Test) :
    coordinate j y (ordinary coeff s) = if y = s.2.val then table s.1 j else 0 :=
  ordinary_word s j y

private theorem isolate_ordinary (t s : Test) :
    isolate t (ordinary coeff s) = if t = s then 1 else 0 := by
  have he : t = s ↔ t.1 = s.1 ∧ t.2.val = s.2.val := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rcases t with ⟨i, y, hy⟩
      rcases s with ⟨j, z, hz⟩
      rintro ⟨hij : i = j, hyz : y = z⟩
      subst j z
      rfl
  simp only [isolate, apply_ite (fun φ : Vec Site →ₗ[ℂ] ℂ => φ (ordinary coeff s)),
    LinearMap.sub_apply, coordinate_ordinary, he]
  generalize t.2.val = y
  generalize s.2.val = z
  generalize t.1 = i
  generalize s.1 = k
  by_cases h : y = z
  · fin_cases i <;> fin_cases k <;> norm_num [h, table, common, pair]
  · simp [h]

private theorem ordinary_independent : LinearIndependent ℂ (ordinary coeff) := by
  rw [Fintype.linearIndependent_iff]
  intro g h t
  have ht := congrArg (isolate t) h
  simpa [map_sum, map_smul, isolate_ordinary] using ht


private theorem stack_at_zero (j : Fin 4) (i : Fin 3) (k : Fin 4) :
    stack coeff (word j 0) i.castSucc k = table i k := by
  rw [stack, Matrix.of_apply, Fin.snoc_castSucc]
  change coeff i (word k (fun l => if l = i then (0 : Word (Fin 3)) i else 0)) = _
  simp [coeff_word]

private theorem determinant_reduction (A : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ i : Fin 3, ∀ k, A i.castSucc k = table i k) :
    A.det = A 3 2 - A 3 1 := by
  have h0 (k : Fin 4) : A 0 k = table 0 k := h 0 k
  have h1 (k : Fin 4) : A 1 k = table 1 k := h 1 k
  have h2 (k : Fin 4) : A 2 k = table 2 k := h 2 k
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  norm_num [h0, h1, h2, table, common, pair, Matrix.det_fin_three, Fin.zero_succAbove]

private theorem stack_last (j k : Fin 4) :
    stack coeff (word j 0) 3 k =
      if ∀ b, pair j b = 1 - pair k b then
        (if pair k 0 = pair k 1 then (1 : ℂ) else -1) else 0 := by
  change stack coeff (word j 0) (Fin.last 3) k = _
  rw [stack, Matrix.of_apply, Fin.snoc_last]
  rfl

private theorem extra_distinguishes :
    extra coeff (word 1 0) ≠ extra coeff (word 2 0) := by
  simp only [extra, determinant_reduction _ (stack_at_zero _), stack_last, Fin.forall_fin_two]
  norm_num [pair]


private theorem extra_not_mem :
    extra coeff ∉ Submodule.span ℂ (Set.range (ordinary coeff)) := by
  let D := coordinate 1 0 - coordinate 2 0
  have hd : Submodule.span ℂ (Set.range (ordinary coeff)) ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro ψ ⟨t, rfl⟩
    apply LinearMap.mem_ker.mpr
    dsimp only [D]
    rw [LinearMap.sub_apply, sub_eq_zero]
    have hr (i : Fin 3) : table i 1 = table i 2 := by
      fin_cases i <;> norm_num [table, common, pair]
    simp only [coordinate_ordinary, hr]
  intro h
  have hz := LinearMap.mem_ker.mp (hd h)
  exact extra_distinguishes (sub_eq_zero.mp hz)

/-- A product-clause witness to the independence of the twelve lifted equations and
the additional determinant test. -/
theorem specialization :
    ∃ f : Fin 3 → Site → LocalVec, LinearIndependent ℂ (tests (prodRows edge f)) := by
  exact ⟨witness, linearIndependent_option.mpr ⟨ordinary_independent, extra_not_mem⟩⟩

end Quantum3SAT.Flower
