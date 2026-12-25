/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.TransverseBasic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Tactic.LinearCombination

/-! # Distinct representatives from transverse product constraints

Two different transverse covectors cannot annihilate the same nonzero qubit. Choosing
a vanishing pairing in each clause therefore gives distinct representatives, and conversely
one can assign each representative its clause's kernel line.
-/
@[expose] public section
open Finset
namespace Quantum3SAT

private theorem exists_annihilated {g : LocalVec} (hg : g ≠ 0) :
    ∃ w : LocalVec, w ≠ 0 ∧ pairing g w = 0 := by
  refine ⟨fun b => if b = 0 then -g 1 else g 0, ?_, ?_⟩
  · intro h
    apply hg
    apply funext
    refine Fin.forall_fin_two.mpr ?_
    constructor
    · simpa using congrFun h 1
    · simpa using congrFun h 0
  · simp [pairing, mul_comm]

namespace Transverse
variable {I V : Type} [DecidableEq V] {e : I → Finset V} {f : I → V → LocalVec} {z : V → LocalVec}

/-- At a fixed site a nonzero qubit can annihilate at most one incident clause. -/
theorem eq_of_pairing_eq_zero (ht : Transverse e f) {i j : I} {v : V} {w : LocalVec}
    (hw : w ≠ 0) (hi : v ∈ e i) (hj : v ∈ e j)
    (h : pairing (f i v) w = 0) (h' : pairing (f j v) w = 0) : i = j := by
  by_contra hne
  have hd := ht.2 i j hne v (mem_inter.mpr ⟨hi, hj⟩)
  apply hw
  apply funext
  refine Fin.forall_fin_two.mpr ?_
  unfold pairing at h h'
  change w 0 = 0 ∧ w 1 = 0
  constructor
  · refine (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination f j v 1 * h - f i v 1 * h'
  · refine (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination f i v 0 * h' - f j v 0 * h

variable [Fintype V]

theorem extract_sdr (ht : Transverse e f) (hz : ∀ v, z v ≠ 0)
    (hs : pureState z ∈ solution e (prodRows e f)) :
    ∃ a : I → V, Function.Injective a ∧ (∀ i, a i ∈ e i) ∧
      ∀ i, pairing (f i (a i)) (z (a i)) = 0 := by
  choose a ha h using (pure_mem_prod_iff hz).mp hs
  refine ⟨a, ?_, ha, h⟩
  intro i j hij
  exact ht.eq_of_pairing_eq_zero (hz (a j)) (hij ▸ ha i) (ha j) (hij ▸ h i) (h j)

theorem sdr_iff (ht : Transverse e f) :
    SDR e ↔ ∃ z, pureState z ∈ solution e (prodRows e f) ∧ pureState z ≠ 0 := by
  constructor
  · rintro ⟨a, hinj, ha⟩
    have h (v : V) : ∃ w : LocalVec, w ≠ 0 ∧ ∀ i, a i = v → pairing (f i v) w = 0 := by
      by_cases hv : ∃ i, a i = v
      · obtain ⟨i, rfl⟩ := hv
        obtain ⟨w, hw, hi⟩ := exists_annihilated (ht.1 i _ (ha i))
        refine ⟨w, hw, fun j hj => ?_⟩
        rwa [hinj hj]
      · exact ⟨1, one_ne_zero, fun i hi => (hv ⟨i, hi⟩).elim⟩
    choose z hz hp using h
    exact ⟨z, (pure_mem_prod_iff hz).mpr (fun i => ⟨a i, ha i, hp _ i rfl⟩),
      pureState_ne_zero_iff.mpr hz⟩
  · rintro ⟨z, hs, hz⟩
    obtain ⟨a, hinj, ha, _⟩ := ht.extract_sdr (pureState_ne_zero_iff.mp hz) hs
    exact ⟨a, hinj, ha⟩

/-- For a product-spanned solution space, positivity of the dimension is equivalent
to the existence of a system of distinct representatives. -/
theorem pos_iff_sdr (ht : Transverse e f) (hs : Spanned e (prodRows e f)) :
    0 < dim e (prodRows e f) ↔ SDR e := by
  rw [dim, Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero, ht.sdr_iff]
  constructor
  · intro h
    by_contra hnone
    apply h
    refine le_bot_iff.mp ?_
    rw [show solution e (prodRows e f) = _ from hs]
    apply Submodule.span_le.mpr
    rintro ψ ⟨hψ, z, rfl⟩
    change pureState z = 0
    exact Classical.byContradiction fun hz => hnone ⟨z, hψ, hz⟩
  · rintro ⟨z, hs, hz⟩ h
    exact hz ((Submodule.eq_bot_iff _).mp h _ hs)

end Transverse
end Quantum3SAT
