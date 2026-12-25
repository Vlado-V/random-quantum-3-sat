/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.HigherSiteBasic

/-! # One-site maps on incidence subspaces

A restriction at a flag is a kernel condition at its site. A one-site linear map therefore
acts on the incidence subspaces by checking only its local action. The same reduction
proves that the map fixes an entire incidence subspace pointwise.
-/
@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim
variable {I V : Type} {q : V → ℕ} [Fintype V]
    {f : I → Factors q} {S T : Finset (I × V)}

/-- Adding incidence restrictions can only shrink the allowed subspace. -/
theorem W_antitone (f : I → Factors q) : Antitone (W f) := by
  intro S T h
  apply Submodule.span_mono
  rintro ψ ⟨z, hz, hp⟩
  exact ⟨z, hz, fun t ht => hp t (h ht)⟩

variable [DecidableEq V]

/-- Off the active site, no new conditions are imposed. At the active site
the local map takes the prescribed kernel intersection into the new one. -/
theorem siteOp_mem_W (v : V) (A : Module.End ℂ (Fin (q v) → ℂ))
    (hoff : ∀ t ∈ T, t.2 ≠ v → t ∈ S)
    (hloc : ∀ z, (∀ i, (i,v) ∈ S → pair (f i v) z = 0) →
      ∀ j, (j,v) ∈ T → pair (f j v) (A z) = 0)
    (x : Vec q) (hx : x ∈ W f S) : siteOp q v A x ∈ W f T := by
  suffices W f S ≤ (W f T).comap (siteOp q v A) from this hx
  apply Submodule.span_le.mpr
  rintro ψ ⟨z, rfl, hp⟩
  change siteOp q v A (pureState z) ∈ W f T
  rw [siteOp_pure]
  refine Submodule.subset_span ⟨_, rfl, ?_⟩
  rintro ⟨j,w⟩ hj
  change pair (f j w) (Function.update z v (A (z v)) w) = 0
  by_cases hw : w = v
  · subst w
    rw [Function.update_self]
    exact hloc (z v) (fun i hi => hp (i,v) hi) j hj
  · rw [Function.update_of_ne hw]
    exact hp (j,w) (hoff _ hj hw)

/-- A map acting as the identity on all admissible local factors fixes their
global span pointwise. -/
theorem siteOp_fix_W (v : V) (A : Module.End ℂ (Fin (q v) → ℂ))
    (hloc : ∀ z, (∀ i, (i,v) ∈ S → pair (f i v) z = 0) → A z = z)
    (x : Vec q) (hx : x ∈ W f S) : siteOp q v A x = x := by
  have h : W f S ≤ LinearMap.ker (siteOp q v A - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro ψ ⟨z, rfl, hp⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply, LinearMap.id_apply, siteOp_pure,
      hloc (z v) (fun i hi => hp (i,v) hi), Function.update_eq_self, sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (h hx))

end Quantum3SAT.LocalDim
