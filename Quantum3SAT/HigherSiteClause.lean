/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherSiteBasic
public import Mathlib.LinearAlgebra.DFinsupp

/-! # Decomposing a single product constraint into incidence kernels -/
@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim
variable {V I : Type} {q : V → ℕ} [DecidableEq V]

namespace SingleClause

variable [Fintype V] {f : I → Factors q} {e : I → Finset V}

/-- Replace each factor in `E` by its projection onto the chosen section of the
local covector. Only the action on the standard product basis is needed. -/
def clamp (g z : Factors q) (E : Finset V) (x : Word q) : Factors q :=
  fun v => if v ∈ E then g v (x v) • z v else coord x v

/-- If only one factor changes and its pairing stays fixed, the difference
belongs to the corresponding incidence kernel. -/
theorem difference (i : I) (v : V) (u z : Factors q)
    (hoff : ∀ w, w ≠ v → u w = z w)
    (hon : pair (f i v) (u v) = pair (f i v) (z v)) :
    pureState u - pureState z ∈ W f {(i, v)} := by
  refine Submodule.subset_span ⟨update u v (u v - z v), ?_, ?_⟩
  · funext y
    have hu := pureState_update_word v u y (y v)
    have hz := pureState_update_word v z y (y v)
    rw [update_eq_self] at hu hz
    have hrest : (∏ w ∈ univ.erase v, u w (y w)) = ∏ w ∈ univ.erase v, z w (y w) := by
      refine prod_congr rfl fun w hw => ?_
      rw [hoff _ (mem_erase.mp hw).1]
    rw [pureState_update_factor, Pi.sub_apply, Pi.sub_apply, hu, hz, hrest, sub_mul]
  · intro t ht
    obtain rfl := mem_singleton.mp ht
    change pair (f i v) (update u v (u v - z v) v) = 0
    rw [update_self]
    change ∑ k, f i v k * (u v k - z v k) = 0
    simp only [mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr hon

theorem one_replacement (i : I) (z : Factors q) (x : Word q) (E : Finset V)
    (v : V) (hv : v ∉ E) (hz : pair (f i v) (z v) = 1) :
    pureState (clamp (f i) z E x) - pureState (clamp (f i) z (insert v E) x)
      ∈ W f {(i, v)} := by
  apply difference
  · intro w hw
    simp [clamp, hw]
  · have h₁ : pair (f i v) (coord x v) = f i v (x v) := by simp [pair, coord]
    have h₂ : pair (f i v) (f i v (x v) • z v) = f i v (x v) := by
      simp only [pair, Pi.smul_apply, smul_eq_mul]
      conv_lhs => arg 2; ext; rw [mul_left_comm]
      rw [← mul_sum, show ∑ k, f i v k * z v k = 1 from hz, mul_one]
    simp only [clamp, hv, mem_insert_self, ↓reduceIte, h₁, h₂]

theorem telescope (i : I) (z : Factors q) (x : Word q) (E : Finset V)
    (hz : ∀ v ∈ E, pair (f i v) (z v) = 1) :
    pureState (coord x) - pureState (clamp (f i) z E x) ∈ ⨆ v ∈ E, W f {(i, v)} := by
  let P := ⨆ v ∈ E, W f {(i, v)}
  suffices h : ∀ T ⊆ E, pureState (coord x) - pureState (clamp (f i) z T x) ∈ P from
    h E (Subset.refl E)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have he : clamp (f i) z ∅ x = coord x := by funext v; simp [clamp]
    rw [he, sub_self]
    exact P.zero_mem
  | @insert v T hv ih =>
    intro hT
    have hve := hT (mem_insert_self v T)
    have hle : W f {(i, v)} ≤ P :=
      le_iSup_of_le v (le_iSup_of_le hve le_rfl)
    rw [← sub_add_sub_cancel _ (pureState (clamp (f i) z T x))]
    exact P.add_mem (ih (Subset.trans (subset_insert _ _) hT))
      (hle (one_replacement i z x T v hv (hz _ hve)))

/-- After the replacements on the entire support, each coordinate is a
multiple of the lifted clause row indexed by that coordinate. -/
theorem clamp_eval (i : I) (z : Factors q) (x y : Word q) :
    pureState (clamp (f i) z (e i) x) y =
      (∏ v ∈ e i, z v (y v)) * lifted (e i) (prodRows e f i) y x := by
  by_cases hy : ∀ v ∉ e i, x v = y v
  · rw [pureState, lifted, ite_eq_left hy, prodRows, ← prod_mul_distrib]
    symm
    calc
      _ = ∏ v ∈ e i, clamp (f i) z (e i) x v (y v) := by
        apply prod_congr rfl
        intro v hv
        rw [clamp, ite_eq_left hv, Pi.smul_apply, smul_eq_mul, mul_comm]
      _ = _ := by
        apply prod_subset (subset_univ _)
        intro v _ hv
        simp [clamp, hv, coord, hy v hv]
  · rw [pureState, lifted, ite_eq_right hy, mul_zero]
    simp only [not_forall, exists_prop] at hy
    obtain ⟨v, hv, hxy⟩ := hy
    exact prod_eq_zero (mem_univ v) (by simp [clamp, coord, hv, Ne.symm hxy])

theorem clamp_sum_zero (i : I) (z : Factors q) {ψ : Vec q}
    (hψ : ψ ∈ solution e (prodRows e f)) :
    ∑ x, ψ x • pureState (clamp (f i) z (e i) x) = 0 := by
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, clamp_eval, Pi.zero_apply]
  conv_lhs => arg 2; ext x; rw [mul_comm (ψ x), mul_assoc]
  rw [← mul_sum, mem_solution.mp hψ i y, mul_zero]

theorem mem_sum (i : I) (z : Factors q) (hz : ∀ v ∈ e i, pair (f i v) (z v) = 1)
    {ψ : Vec q} (hψ : ψ ∈ solution e (prodRows e f)) :
    ψ ∈ ⨆ v ∈ e i, W f {(i, v)} := by
  let P := ⨆ v ∈ e i, W f {(i, v)}
  have hm : ∑ x, ψ x • (pureState (coord x) - pureState (clamp (f i) z (e i) x)) ∈ P :=
    P.sum_mem fun x _ => P.smul_mem _ (telescope i z x (e i) hz)
  simp only [smul_sub, sum_sub_distrib, clamp_sum_zero i z hψ, sub_zero] at hm
  rwa [← pureState_expansion] at hm

end SingleClause

end Quantum3SAT.LocalDim
end
