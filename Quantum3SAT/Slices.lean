/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.SlicesSplit

/-! # Deletion at degree-one and degree-two sites -/
@[expose] public section
open Finset
namespace Quantum3SAT
variable {V I : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {f : I → V → LocalVec}

namespace Slices
variable {u a : LocalVec} {v : V}

noncomputable abbrev kernel (e : I → Finset V) (f : I → V → LocalVec) := solution e (prodRows e f)

/-- In a smaller problem, deletion of the site from all supports makes it free. -/
theorem free_of_absent (h : ∀ i, v ∉ e i) : FreeSite (kernel e f) v := by
  intro u a
  constructor
  · intro ψ hψ
    apply mem_product.mpr
    intro i
    have H := (mem_product.mp hψ i).cut (v := v) (u := u) (fun hv => (h i hv).elim)
    rwa [erase_eq_of_notMem (h i)] at H
  · intro ψ hψ _
    apply mem_product.mpr
    intro i
    apply Tests.put (v := v)
    rw [erase_eq_of_notMem (h i)]
    exact mem_product.mp hψ i

/-- In this branch all clauses remain and lose one site, if present. -/
theorem link_erase (h : ∀ i, v ∈ e i → f i v = u) :
    Link (kernel e f) (kernel (eraseSite e v) f) v u a := by
  constructor
  · intro ψ hψ
    exact mem_product.mpr fun i => (mem_product.mp hψ i).cut (h i)
  · intro ψ hψ _
    exact mem_product.mpr fun i => Tests.put a (mem_product.mp hψ i)

/-- In this branch the column automatically satisfies clause `i`. All other rows
meeting the chosen site must agree with the test used in this branch. -/
theorem link_skip (i : I) (hi : v ∈ e i) (ha : pairing (f i v) a = 0)
    (h : ∀ j, j ≠ i → v ∈ e j → f j v = u) :
    Link (kernel e f) (kernel (skipSite e v i) (skipForms f i)) v u a := by
  constructor
  · intro ψ hψ
    exact mem_product.mpr fun j => (mem_product.mp hψ j.val).cut (h j.val j.property)
  · intro ψ hψ hflat
    apply mem_product.mpr
    intro j
    by_cases hji : j = i
    · subst j
      exact tests_annihilated hi ha hflat
    · exact Tests.put a (mem_product.mp hψ ⟨j, hji⟩)

end Slices

open Slices

/-- At degree one, one slice discards the incident clause and the other retains
its restriction. The reduced instances still use the original set of sites. -/
theorem product_one (hf : Transverse e f) (v : V) (i : I)
    (hi : v ∈ e i) (h : ∀ a, v ∈ e a → a = i)
    (h₀ : ProductSpanned (skipSite e v i) (skipForms f i))
    (h₁ : ProductSpanned (eraseSite e v) f) :
    ProductSpanned e f ∧ 2 * prodDim e f =
      prodDim (skipSite e v i) (skipForms f i) + prodDim (eraseSite e v) f := by
  obtain ⟨u, a, b, hd⟩ := complete_dual (hf.1 i v hi)
  refine split_space hd (link_skip i hi hd.wa ?_) (link_erase (e := e) (f := f) ?_)
    (free_of_absent fun _ => notMem_erase _ _) (free_of_absent fun _ => notMem_erase _ _) h₀ h₁
  · exact fun j hji hv => (hji (h j hv)).elim
  · intro j hv
    rw [h j hv]

/-- At degree two use the two transverse local rows as coordinate tests. Each
extension column kills exactly the other incidence. -/
theorem product_two (hf : Transverse e f) (v : V) (i j : I) (hne : i ≠ j)
    (hi : v ∈ e i) (hj : v ∈ e j) (h : ∀ a, v ∈ e a → a = i ∨ a = j)
    (h₀ : ProductSpanned (skipSite e v i) (skipForms f i))
    (h₁ : ProductSpanned (skipSite e v j) (skipForms f j)) :
    ProductSpanned e f ∧ 2 * prodDim e f =
      prodDim (skipSite e v i) (skipForms f i) + prodDim (skipSite e v j) (skipForms f j) := by
  obtain ⟨a, b, hd⟩ := exists_dual (hf.2 j i hne.symm v (mem_inter.mpr ⟨hj, hi⟩))
  refine split_space hd (link_skip i hi hd.wa ?_) (link_skip j hj hd.ub ?_)
    (free_of_absent fun _ => notMem_erase _ _) (free_of_absent fun _ => notMem_erase _ _) h₀ h₁
  · intro k hki hv
    rw [(h k hv).resolve_left hki]
  · intro k hkj hv
    rw [(h k hv).resolve_right hkj]

end Quantum3SAT
