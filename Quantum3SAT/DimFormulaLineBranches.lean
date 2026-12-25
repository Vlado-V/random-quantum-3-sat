/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaLineData

/-!
# Distinct branches from all perfect matchings

At transverse data, an annihilated local factor determines its clause
uniquely. Thus every perfect matching supplies a different product line.
These finitely many lines stay distinct under a small common variation
of the coefficients, without any sparsity assumption.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical BigOperators

namespace Quantum3SAT

variable {I V J : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V} {z : J → V → LocalVec}

namespace ProductChart

omit [DecidableEq V] in
private theorem local_factor {x y : V → LocalVec} {t : ℂ}
    (hx : ∀ v, x v ≠ 0) (h : pureState x = t • pureState y)
    (v : V) (u : LocalVec) (hu : pairing u (y v) = 0) :
    pairing u (x v) = 0 := by
  classical
  choose w hw using fun v => Function.ne_iff.mp (hx v)
  let P (z : V → LocalVec) := ∏ j ∈ univ.erase v, z j (w j)
  have hn : P x ≠ 0 := prod_ne_zero_iff.mpr fun j _ => hw j
  have hfactor (z : V → LocalVec) (b : Bit) :
      pureState z (Function.update w v b) = z v b * P z := by
    rw [pureState, ← mul_prod_erase _ _ (mem_univ v), Function.update_self]
    apply congrArg (z v b * ·)
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  have he (b : Bit) : x v b * P x = t * (y v b * P y) := by
    rw [← hfactor, h, Pi.smul_apply, smul_eq_mul, hfactor]
  suffices hzero : pairing u (x v) * P x = 0 from (mul_eq_zero.mp hzero).resolve_right hn
  unfold pairing at hu ⊢
  rw [add_mul, mul_assoc, mul_assoc, he, he]
  linear_combination t * P y * hu

variable [Fintype I] {f : I → V → LocalVec}

theorem matching_clean (ht : Transverse e f) (hc : Fintype.card I = Fintype.card V)
    (a : Representative e) :
    (∀ v, matchingState f hc a v ≠ 0) ∧
      ∀ i, ∀ v ∈ e i, pairing (f i v) (matchingState f hc a v) = 0 ↔ v = a.val i := by
  have hmatch i : matchingState f hc a (a.val i) = annihilatorQubit (f i (a.val i)) := by
    unfold matchingState
    rw [a.property.1 (Function.surjInv_eq (a.surjective_of_square hc) (a.val i))]
  have hn (v) : matchingState f hc a v ≠ 0 := by
    obtain ⟨i, rfl⟩ := a.surjective_of_square hc v
    rw [hmatch]
    intro he
    apply ht.1 i _ (a.property.2 i)
    apply funext
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simpa [annihilatorQubit] using congrFun he 1
    · simpa [annihilatorQubit] using congrFun he 0
  have hp (i) : pairing (f i (a.val i)) (matchingState f hc a (a.val i)) = 0 := by
    rw [hmatch]
    simp [pairing, annihilatorQubit, mul_comm]
  refine ⟨hn, ?_⟩
  intro i v hv
  constructor
  · obtain ⟨j, rfl⟩ := a.surjective_of_square hc v
    intro h
    exact congrArg a.val (ht.eq_of_pairing_eq_zero (hn _) (a.property.2 j) hv (hp j) h)
  · rintro rfl
    exact hp i

theorem matching_distinct (ht : Transverse e f) (hc : Fintype.card I = Fintype.card V) :
    DistinctProducts e (prodRows e f) (matchingState (e := e) f hc) := by
  refine ⟨ht.matchingState_mem hc, fun a => pureState_ne_zero_iff.mpr (matching_clean ht hc a).1,
    ?_⟩
  intro a b hab t he
  apply hab
  apply Subtype.ext
  funext i
  have hi := b.property.2 i
  have hb := ((matching_clean ht hc b).2 i _ hi).mpr rfl
  have ha := local_factor (matching_clean ht hc a).1 he _ _ hb
  exact (((matching_clean ht hc a).2 i _ hi).mp ha).symm

end ProductChart

omit [DecidableEq V] in
private theorem continuous_minor (j k : J) (p : Word V × Word V) :
    Continuous (fun z : J → V → LocalVec => DistinctProducts.minor z j k p) := by
  unfold DistinctProducts.minor pureState
  split <;> fun_prop

/-- The projective separation of finitely many product solutions persists
along continuous local branches. -/
theorem DistinctProducts.nearby [Fintype J] (hd : DistinctProducts e c z)
    (h : ∀ j, ∃ Z : (I → Vec V) → V → LocalVec, ContinuousAt Z c ∧ Z c = z j ∧
      ∀ᶠ d in 𝓝 c, pureState (Z d) ∈ solution e (rows e d)) :
    ∀ᶠ d in 𝓝 c, HasProductLines J e (rows e d) := by
  choose Z hZ hval hm using h
  let W (d : I → Vec V) (j) := Z j d
  have hw : ContinuousAt W c := continuousAt_pi.mpr hZ
  have hwc : W c = z := funext hval
  have hn (j k : J) : ∀ᶠ d in 𝓝 c, ∃ p, minor (W d) j k p ≠ 0 := by
    obtain ⟨p, hp⟩ := (minor_iff.mp hd).2 j k
    have hcont : ContinuousAt (fun d => minor (W d) j k p) c :=
      (continuous_minor j k p).continuousAt.comp hw
    rw [← hwc] at hp
    exact (hcont.eventually_ne hp).mono fun _ h => ⟨p, h⟩
  filter_upwards [eventually_all.mpr hm,
    eventually_all.mpr fun j => eventually_all.mpr (hn j)] with d h₁ h₂
  exact ⟨W d, minor_iff.mpr ⟨h₁, h₂⟩⟩

/-- Each matching at a transverse specialization contributes a persistent
product line. -/
theorem Transverse.nearby_product_lower [Fintype I] {f : I → V → LocalVec}
    (ht : Transverse e f) (hc : Fintype.card I = Fintype.card V) :
    ∀ᶠ c in 𝓝 (prodRows e f), HasProductLines (Representative e) e (rows e c) := by
  apply (ProductChart.matching_distinct ht hc).nearby
  intro a
  obtain ⟨hn, hp⟩ := ProductChart.matching_clean ht hc a
  exact exists_solution_branch ht
    ⟨hn, a.val, a.property.1, a.property.2, hp⟩

end Quantum3SAT
