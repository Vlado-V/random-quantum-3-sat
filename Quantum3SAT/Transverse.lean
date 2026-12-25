/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.TransverseSDR

/-! # Spanning by clean product solutions

Once a representative is fixed for each clause, the assigned sites have exactly the
required zeros by transversality. At each free site we avoid finitely many kernel lines.
The original tensor is a linear combination of two tensors with a regular factor at
that site. Iterating gives an exact spanning statement.
-/
@[expose] public section
open Finset
namespace Quantum3SAT

variable {I V : Type} {e : I → Finset V} {f : I → V → LocalVec} {z : V → LocalVec}

private theorem exists_shift (s : Finset I) (a b : I → ℂ)
    (h : ∀ i ∈ s, b i = 0 → a i ≠ 0) (c : ℂ) :
    ∃ t : ℂ, t ≠ c ∧ ∀ i ∈ s, a i + b i * t ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := (insert c (s.image fun i => -a i / b i)).exists_notMem
  refine ⟨t, fun hc => ht (mem_insert.mpr (Or.inl hc)), ?_⟩
  intro i hi hz
  by_cases hb : b i = 0
  · exact h i hi hb (by simpa [hb] using hz)
  · apply ht
    refine mem_insert_of_mem (mem_image.mpr ⟨i, hi, (div_eq_iff hb).mpr ?_⟩)
    linear_combination -hz

private def RegularAt (e : I → Finset V) (f : I → V → LocalVec) (v : V) (w : LocalVec) :=
  w ≠ 0 ∧ ∀ i, v ∈ e i → pairing (f i v) w ≠ 0

private theorem regular_shift [Fintype I] [DecidableEq V] (ht : Transverse e f)
    (v : V) (u : LocalVec) :
    ∃ (w : LocalVec) (t : ℂ), RegularAt e f v w ∧ RegularAt e f v (u + t • w) := by
  let s := univ.filter fun i => v ∈ e i
  have hs (i : I) : i ∈ s ↔ v ∈ e i := by simp [s]
  have hf (i : I) (hi : i ∈ s) (h1 : f i v 1 = 0) : f i v 0 ≠ 0 := by
    intro h0
    exact ht.1 i v ((hs i).mp hi) (funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩))
  obtain ⟨r, _, hr⟩ := exists_shift s (fun i => f i v 0) (fun i => f i v 1) hf 0
  let w : LocalVec := fun b => if b = 0 then 1 else r
  have h0 : w 0 = 1 := rfl
  have hw (i : I) (hi : i ∈ s) : pairing (f i v) w ≠ 0 := by
    simpa [pairing, w] using hr i hi
  obtain ⟨t, ht0, ht'⟩ := exists_shift s (fun i => pairing (f i v) u)
    (fun i => pairing (f i v) w) (fun i hi h => (hw i hi h).elim) (-u 0)
  refine ⟨w, t, ⟨Function.ne_iff.mpr ⟨0, one_ne_zero⟩, fun i hi => hw i ((hs i).mpr hi)⟩, ?_, ?_⟩
  · intro hu
    have h : u 0 + t = 0 := by simpa [h0] using congrFun hu 0
    exact ht0 (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h))
  · intro i hi
    have heq : pairing (f i v) (u + t • w) = pairing (f i v) u + pairing (f i v) w * t := by
      simp only [pairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact ht' i ((hs i).mpr hi)

variable [Fintype V] [DecidableEq V]

private theorem pure_update_add_smul (z : V → LocalVec) (v : V) (w : LocalVec) (t : ℂ) :
    pureState (Function.update z v (z v + t • w)) =
      pureState z + t • pureState (Function.update z v w) := by
  funext x
  have step (u : LocalVec) :
      pureState (Function.update z v u) x =
        u (x v) * ∏ j ∈ univ.erase v, z j (x j) := by
    rw [pureState, ← mul_prod_erase _ _ (mem_univ v), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [Pi.add_apply, Pi.smul_apply, step, step, pureState, ← mul_prod_erase _ _ (mem_univ v)]
  simp [add_mul, mul_assoc]


variable [Fintype I]

/-- Outside a finite set of sites all unassigned factors are regular. Clear the
exceptional sites one at a time, leaving the representatives unchanged. -/
private theorem mem_clean_span (ht : Transverse e f) {a : I → V}
    (hinj : Function.Injective a) (ha : ∀ i, a i ∈ e i) (s : Finset V)
    (hz : ∀ v, z v ≠ 0) (hp : ∀ i, pairing (f i (a i)) (z (a i)) = 0)
    (hr : ∀ v ∉ s, v ∉ Set.range a → RegularAt e f v (z v)) :
    pureState z ∈ Submodule.span ℂ {ψ | ∃ z, Clean e f z ∧ pureState z = ψ} := by
  induction s using Finset.induction_on generalizing z with
  | empty =>
    refine Submodule.subset_span ⟨z, ⟨hz, a, hinj, ha, ?_⟩, rfl⟩
    intro i v hi
    constructor
    · intro h
      by_cases hv : v ∈ Set.range a
      · obtain ⟨j, rfl⟩ := hv
        exact congrArg a (ht.eq_of_pairing_eq_zero (hz _) (ha j) hi (hp j) h)
      · exact ((hr v (notMem_empty _) hv).2 i hi h).elim
    · rintro rfl
      exact hp i
  | @insert v s _ ih =>
    by_cases hv : v ∈ Set.range a
    · refine ih hz hp fun u hu h => hr u ?_ h
      exact mt mem_insert.mp (not_or.mpr ⟨fun huv => h (huv.symm ▸ hv), hu⟩)
    have step (u : LocalVec) (hu : RegularAt e f v u) :
        pureState (Function.update z v u) ∈
          Submodule.span ℂ {ψ | ∃ z, Clean e f z ∧ pureState z = ψ} := by
      apply ih
      · intro j
        by_cases hj : j = v
        · subst j
          rw [Function.update_self]
          exact hu.1
        · rw [Function.update_of_ne hj]
          exact hz j
      · intro i
        rw [Function.update_of_ne (show a i ≠ v from fun h => hv ⟨i, h⟩)]
        exact hp i
      · intro j hj hj'
        by_cases hjv : j = v
        · subst j
          rw [Function.update_self]
          exact hu
        · rw [Function.update_of_ne hjv]
          exact hr j (mt mem_insert.mp (not_or.mpr ⟨hjv, hj⟩)) hj'
    obtain ⟨w, t, hw, h⟩ := regular_shift ht v (z v)
    rw [eq_sub_of_add_eq (pure_update_add_smul z v w t).symm]
    exact Submodule.sub_mem _ (step _ h) (Submodule.smul_mem _ t (step w hw))

/-- A system of distinct representatives produces a clean product solution. -/
theorem Transverse.exists_clean (ht : Transverse e f) (h : SDR e) :
    ∃ z, Clean e f z := by
  obtain ⟨z, hψ, hz'⟩ := ht.sdr_iff.mp h
  have hz := pureState_ne_zero_iff.mp hz'
  obtain ⟨a, hinj, ha, hp⟩ := ht.extract_sdr hz hψ
  have hm := mem_clean_span ht hinj ha univ hz hp fun v hv => (hv (mem_univ v)).elim
  by_contra hnone
  have he : {ψ | ∃ z, Clean e f z ∧ pureState z = ψ} = (∅ : Set (Vec V)) := by
    apply Set.eq_empty_of_forall_notMem
    rintro ψ ⟨w, hw, _⟩
    exact hnone ⟨w, hw⟩
  rw [he, Submodule.span_empty] at hm
  exact hz' hm

/-- In the transverse specialization it is enough to span by simple products. -/
theorem Transverse.clean_span (ht : Transverse e f) (hs : Spanned e (prodRows e f)) :
    solution e (prodRows e f) =
      Submodule.span ℂ {ψ | ∃ z, Clean e f z ∧ pureState z = ψ} := by
  apply le_antisymm
  · rw [show solution e (prodRows e f) = _ from hs]
    apply Submodule.span_le.mpr
    rintro ψ ⟨hψ, z, rfl⟩
    by_cases h : pureState z = 0
    · rw [h]
      exact Submodule.zero_mem _
    have hz := pureState_ne_zero_iff.mp h
    obtain ⟨a, hinj, ha, hp⟩ := ht.extract_sdr hz hψ
    exact mem_clean_span ht hinj ha univ hz hp fun v hv => (hv (mem_univ v)).elim
  · apply Submodule.span_le.mpr
    rintro ψ ⟨z, hz, rfl⟩
    exact hz.mem

end Quantum3SAT
