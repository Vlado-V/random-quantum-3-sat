/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanLinearDefs
public import Quantum3SAT.Transverse

/-!
# Nineteen independent product solutions on the five-site fan

Specialize the common tests to the two coordinate projections and their
sum. Each petal tests its first coordinate. Group words on the petals
by how many tests still need to be killed at the two common sites.
There are four products for the all-one word, three for each word with
one zero, and two for each word with two zeros. The all-zero word
requires three kills and contributes no product. Integral dual tests
certify independence without a large determinant.
-/
@[expose] public section
open Finset
namespace Quantum3SAT.Flower
namespace Products

/-- The three kinds of witnesses, indexed by the active petal tests. -/
abbrev Label := (Bit × Bit) ⊕ (Fin 3 × Option Bit) ⊕ (Fin 3 × Bit)

theorem card_label : Fintype.card Label = 19 := by
  simp [Label, Bit]

private abbrev Two := Bit → ℤ

private def dot (u v : Two) := u 0 * v 0 + u 1 * v 1

private def unit (a : Bit) : Two := fun b => if a = b then 1 else 0

private def form : Fin 3 → Two := ![unit 0, unit 1, ![1, 1]]

private def ker : Fin 3 → Two := ![unit 1, unit 0, ![1, -1]]

private def free : Bit → Two := ![![1, 1], ![1, 2]]

private def dual : Bit → Two := ![![2, -1], ![-1, 1]]

private def step (i : Fin 3) (d : Bit) := if d = 0 then i + 1 else i + 2

private def center : Label → Bit → Two
  | .inl (d, e) => ![free d, free e]
  | .inr (.inl (i, some d)) => ![ker i, free d]
  | .inr (.inl (i, none)) => ![free 0, ker i]
  | .inr (.inr (i, d)) => ![ker (step i d), ker (step i (1 - d))]

private def probe : Label → Bit → Two
  | .inl (d, e) => ![dual d, dual e]
  | .inr (.inl (_, some d)) => ![![1, -1], dual d]
  | .inr (.inl (i, none)) => ![form i, ker i]
  | .inr (.inr (i, d)) => ![form (step i (1 - d)), form (step i d)]

private def petal : Label → Fin 3 → Bit
  | .inl _ => fun _ => 1
  | .inr (.inl (i, _)) => fun k => if k = i then 0 else 1
  | .inr (.inr (i, _)) => fun k => if k = i then 1 else 0

private def assign : Label → Fin 3 → Site
  | .inl _ => Sum.inr
  | .inr (.inl (i, some _)) => fun k => if k = i then .inl 0 else .inr k
  | .inr (.inl (i, none)) => fun k => if k = i then .inl 1 else .inr k
  | .inr (.inr (i, d)) => fun k =>
    if k = i then .inr k else if k = step i d then .inl 0 else .inl 1

private def localForm (i : Fin 3) : Site → Two := Sum.elim (fun _ => form i) (fun _ => unit 0)

private def factors (j : Label) : Site → Two :=
  Sum.elim (center j) (fun i => unit (petal j i))

private def probes (j : Label) : Site → Two :=
  Sum.elim (probe j) (fun i => unit (petal j i))

private theorem forms_regular :
    (∀ i v, ∃ d, localForm i v d ≠ 0) ∧
    (∀ i k, i ≠ k → ∀ v ∈ edge i ∩ edge k,
      localForm i v 0 * localForm k v 1 - localForm i v 1 * localForm k v 0 ≠ 0) := by
  decide +kernel

private theorem clean_table : ∀ j : Label,
    (∀ i k, assign j i = assign j k → i = k) ∧ (∀ i, assign j i ∈ edge i) ∧
      (∀ i, ∀ v ∈ edge i, dot (localForm i v) (factors j v) = 0 ↔ v = assign j i) := by
  decide +kernel

private theorem diagonal : ∀ j v, dot (probes j v) (factors j v) ≠ 0 := by
  decide +kernel

private theorem off_diagonal :
    ∀ j k, j ≠ k → ∃ v, dot (probes j v) (factors k v) = 0 := by
  decide +kernel

private noncomputable def asLocal (u : Two) : LocalVec := fun d => u d

private theorem pairing_int (u v : Two) :
    pairing (asLocal u) (asLocal v) = (dot u v : ℂ) := by
  simp [asLocal, pairing, dot]

private noncomputable def clause (i : Fin 3) (v : Site) := asLocal (localForm i v)

private noncomputable def factorsC (j : Label) (v : Site) := asLocal (factors j v)

private theorem transverse : Transverse edge clause := by
  constructor
  · intro i v _ h
    obtain ⟨d, hd⟩ := forms_regular.1 i v
    exact hd (Int.cast_eq_zero.mp (congrFun h d : (localForm i v d : ℂ) = 0))
  · intro i k hik v hv
    change (localForm i v 0 : ℂ) * localForm k v 1 -
      localForm i v 1 * localForm k v 0 ≠ 0
    rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub]
    exact Int.cast_ne_zero.mpr (forms_regular.2 i k hik v hv)

private theorem clean (j : Label) : Clean edge clause (factorsC j) := by
  obtain ⟨hinj, hm, hp⟩ := clean_table j
  refine ⟨?_, assign j, fun _ _ => hinj _ _, hm, ?_⟩
  · intro v hv
    have h : pairing (asLocal (probes j v)) (factorsC j v) ≠ 0 := by
      rw [factorsC, pairing_int]
      exact Int.cast_ne_zero.mpr (diagonal j v)
    exact h (by simp [hv, pairing])
  · intro i v hv
    rw [clause, factorsC, pairing_int, Int.cast_eq_zero]
    exact hp i v hv

private noncomputable def dualTest (j : Label) : Vec Site →ₗ[ℂ] ℂ :=
  ∑ w, pureState (fun v => asLocal (probes j v)) w • LinearMap.proj w

private theorem dualTest_apply (j k : Label) :
    dualTest j (pureState (factorsC k)) = ∏ v, (dot (probes j v) (factors k v) : ℂ) := by
  simp only [dualTest, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul, pureState, factorsC, ← prod_mul_distrib, ← pairing_int]
  rw [← Fintype.prod_sum (fun v b => asLocal (probes j v) b * asLocal (factors k v) b)]
  exact prod_congr rfl fun _ _ => by rw [Fin.sum_univ_two, pairing]

private theorem independent : LinearIndependent ℂ (fun j => pureState (factorsC j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g h j
  have hj := congrArg (dualTest j) h
  simp only [map_sum, map_zero, map_smul, smul_eq_mul, dualTest_apply] at hj
  rw [sum_eq_single j] at hj
  · exact (mul_eq_zero.mp hj).resolve_right
      (prod_ne_zero_iff.mpr fun v _ => Int.cast_ne_zero.mpr (diagonal j v))
  · intro k _ hkj
    obtain ⟨v, hv⟩ := off_diagonal j k hkj.symm
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ v) (Int.cast_eq_zero.mpr hv))
  · simp

/-- A certificate of nineteen independent, continuously deformable pure solutions. -/
theorem lower_witness :
    ∃ (f : Fin 3 → Site → LocalVec) (z : Label → Site → LocalVec),
      Transverse edge f ∧ (∀ j, Clean edge f (z j)) ∧
        LinearIndependent ℂ (fun j => pureState (z j)) :=
  ⟨clause, factorsC, transverse, clean, independent⟩

end Products
end Quantum3SAT.Flower
