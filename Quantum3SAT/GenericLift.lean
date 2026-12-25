/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProductProofCubicLift
public import Quantum3SAT.SlicesSplit
public import Quantum3SAT.FanLiftBasic

/-!
# Dimensions after adjoining unused qubits

The kernel and the span of its pure states both split as one copy of the
smaller space for each word on the unused sites. The dimension multipliers
therefore agree, even when the initial kernel fails to be product-spanned.
-/
@[expose] public section
open Finset Module
open scoped Classical BigOperators
namespace Quantum3SAT.ProductLift

variable {U V J : Type} (a : U ↪ V) [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {P : Plane V} {Q : Plane U}

omit [DecidableEq U] in
/-- Each coordinate slice of a pure tensor is a scalar times a pure tensor. -/
theorem cut_pure (y : Word (Away a)) (z : V → LocalVec) :
    cut a y (pureState z) =
      (∏ j : Away a, z j.val (y j)) • pureState (z ∘ a) := by
  funext x
  rw [cut, pureState, ← (sites a).prod_comp, Fintype.prod_sum_type]
  let t := (words a).symm (x, y)
  change (∏ i, z (a i) ((words a t).1 i)) * (∏ j : Away a, z j.val ((words a t).2 j)) = _
  rw [show words a t = (x, y) from Equiv.apply_symm_apply _ _, mul_comm]
  rfl

omit [DecidableEq U] in
/-- A slice decomposition of a subspace yields its dimension. -/
theorem rank_of_slices (hm : ∀ ψ, ψ ∈ P ↔ ∀ y, cut a y ψ ∈ Q) :
    finrank ℂ P = 2 ^ (Fintype.card V - Fintype.card U) * finrank ℂ Q := by
  let T : P →ₗ[ℂ] (Word (Away a) → Q) :=
    { toFun := fun ψ y => ⟨cut a y ψ, (hm ψ).mp ψ.property y⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective T := by
    intro ψ φ h
    apply Subtype.ext
    funext x
    have he := congrFun (congrArg Subtype.val (congrFun h (words a x).2)) (words a x).1
    change ψ.val ((words a).symm ((words a x).1, (words a x).2)) =
      φ.val ((words a).symm ((words a x).1, (words a x).2)) at he
    simpa using he
  have hs : Function.Surjective T := by
    intro f
    let ψ : Vec V := fun x => (f (words a x).2).val (words a x).1
    have hy (y : Word (Away a)) : cut a y ψ = (f y).val := by
      funext x
      simp [cut, ψ]
    have hp : ψ ∈ P := (hm ψ).mpr fun y => by rw [hy]; exact (f y).property
    exact ⟨⟨ψ, hp⟩, funext fun y => Subtype.ext (hy y)⟩
  have hc : Fintype.card (Away a) = Fintype.card V - Fintype.card U := by
    have h := Fintype.card_congr (sites a)
    rw [Fintype.card_sum] at h
    omega
  rw [(LinearEquiv.ofBijective T ⟨hi, hs⟩).finrank_eq, finrank_pi_fintype]
  simp [Word, Bit, hc]

omit [DecidableEq U] in
/-- The product span has the same slice decomposition as the original space. -/
theorem pure_slices (hm : ∀ ψ, ψ ∈ P ↔ ∀ y, cut a y ψ ∈ Q) (ψ : Vec V) :
    ψ ∈ Slices.pureSpan P ↔ ∀ y, cut a y ψ ∈ Slices.pureSpan Q := by
  constructor
  · intro hψ y
    let L : Vec V →ₗ[ℂ] Vec U :=
      { toFun := cut a y
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hl : Slices.pureSpan P ≤ (Slices.pureSpan Q).comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨hz, z, rfl⟩
      have hx := (hm _).mp hz y
      change cut a y (pureState z) ∈ Slices.pureSpan Q
      rw [cut_pure] at hx ⊢
      let r := ∏ j : Away a, z j.val (y j)
      by_cases hr : r = 0
      · rw [show (∏ j : Away a, z j.val (y j)) = 0 from hr, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨(Q.smul_mem_iff hr).mp hx, z ∘ a, rfl⟩)
    exact hl hψ
  · intro h
    have hp (y : Word (Away a)) : Slices.pureSpan Q ≤
        (Slices.pureSpan P).comap (put a y) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨hz, z, rfl⟩
      apply Submodule.subset_span
      refine ⟨(hm _).mpr ?_, put_pure a y z⟩
      intro t
      rw [cut_put]
      split
      · exact hz
      · exact Submodule.zero_mem _
    rw [reassemble a ψ]
    exact Submodule.sum_mem _ fun y _ => hp y (h y)

omit [Fintype V] [Fintype U] in
private theorem localize_words (D : Finset U) (c : Vec V) (x : Word V) :
    localize (D.map a) c x = localize D (c ∘ FanLift.pad a) (words a x).1 := by
  rw [← FanLift.localize_pad]
  apply congrArg c
  funext v
  split
  · rename_i hv
    obtain ⟨u, _, rfl⟩ := mem_map.mp hv
    rw [FanLift.pad_on, first]
  · rfl

private theorem lifted_localize (D : Finset U) (c : Vec V) (y x : Word V) :
    lifted (D.map a) (localize (D.map a) c) y x =
      if (words a x).2 = (words a y).2 then
        lifted D (localize D (c ∘ FanLift.pad a)) (words a y).1 (words a x).1
      else 0 := by
  have he : (∀ v ∉ D.map a, x v = y v) ↔
      (words a x).2 = (words a y).2 ∧ ∀ i ∉ D, x (a i) = y (a i) := by
    constructor
    · intro h
      refine ⟨funext (fun j => h j.val ?_), fun i hi => h (a i) ?_⟩
      · intro hj
        obtain ⟨k, _, hk⟩ := mem_map.mp hj
        exact j.property ⟨k, hk⟩
      · simpa using hi
    · rintro ⟨h, h'⟩ v hv
      by_cases hmem : v ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hmem
        exact h' i (by simpa using hv)
      · exact congrFun h ⟨v, hmem⟩
  simp only [lifted, he, localize_words, first, ite_and]
  rfl

/-- General local coefficients, as well as product coefficients, act separately
on the slices obtained by fixing a word away from the active sites. -/
theorem mem_iff_rows {e : J → Finset V} {d : J → Finset U} {c : J → Vec V}
    (he : ∀ j, (d j).map a = e j) (ψ : Vec V) :
    ψ ∈ solution e (rows e c) ↔
      ∀ y, cut a y ψ ∈ solution d (rows d (fun j => c j ∘ FanLift.pad a)) := by
  have heq (j : J) (y : Word V) :
      ∑ x, lifted (e j) (rows e c j) y x * ψ x =
        ∑ u, lifted (d j) (localize (d j) (c j ∘ FanLift.pad a)) (words a y).1 u *
          cut a (words a y).2 ψ u := by
    rw [← (words a).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl (fun u _ => ?_)
    simp only [rows, ← he j, lifted_localize, Equiv.apply_symm_apply, ite_mul, zero_mul,
      Fintype.sum_ite_eq', cut]
  constructor
  · intro h y
    apply mem_solution.mpr
    intro j u
    have hz := mem_solution.mp h j ((words a).symm (u, y))
    rw [heq, Equiv.apply_symm_apply] at hz
    exact hz
  · intro h
    apply mem_solution.mpr
    intro j y
    rw [heq]
    exact mem_solution.mp (h _) j _

end Quantum3SAT.ProductLift
