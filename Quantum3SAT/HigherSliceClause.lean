/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherSliceMaps
public import Quantum3SAT.HigherSite
public import Quantum3SAT.HigherPureBasic

/-!
# Transporting one product constraint through a site map

Away from the selected site, every one-site kernel is preserved. At the
selected site we either apply a map that vanishes on the prescribed
kernel, or insert a vector annihilated by the omitted constraint.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Quantum3SAT.LocalDim.Slice

variable {V I : Type} [Fintype V] [DecidableEq V] {q : V → ℕ}
  {e : I → Finset V} {f : I → Factors q} {ψ : Vec q}

def rowKernel (E : Finset V) (g : Factors q) : Plane q :=
  solution (fun _ : Unit => E) (prodRows (fun _ : Unit => E) (fun _ => g))

theorem mem_iff_rows :
    ψ ∈ solution e (prodRows e f) ↔ ∀ i, ψ ∈ rowKernel (e i) (f i) := by
  constructor
  · intro h i
    exact mem_solution.mpr fun _ y => mem_solution.mp h i y
  · intro h
    exact mem_solution.mpr fun i y => mem_solution.mp (h i) () y

theorem pure_row_of_pair {E : Finset V} {g z : Factors q} {w : V}
    (hw : w ∈ E) (hz : pair (g w) (z w) = 0) : pureState z ∈ rowKernel E g :=
  pure_mem_prod_of_pair fun _ => ⟨w,hw,hz⟩

theorem siteOp_row_of_kernel (hq : Good q) (hf : GeneralPosition e f) (i : I)
    (v : V) (A : Module.End ℂ (Fin (q v) → ℂ)) {E : Finset V}
    (hoff : ∀ w ∈ e i, w ≠ v → w ∈ E)
    (hon : v ∈ e i → ∀ z, pair (f i v) z = 0 → A z = 0)
    (hψ : ψ ∈ solution e (prodRows e f)) :
    siteOp q v A ψ ∈ rowKernel E (f i) := by
  let K := (rowKernel E (f i)).comap (siteOp q v A)
  change ψ ∈ K
  obtain ⟨c,hc,hc'⟩ := singleton_solution hq hf i hψ
  rw [← hc']
  refine K.sum_mem fun w hw => ?_
  suffices h : W f {(i,w)} ≤ K from h (hc w)
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl,hz⟩
  have he : pair (f i w) (z w) = 0 := hz (i,w) (mem_singleton_self _)
  change siteOp q v A (pureState z) ∈ rowKernel E (f i)
  rw [siteOp_pure]
  by_cases h : w = v
  · subst w
    have hzero : pureState (update z v (A (z v))) = 0 := by
      funext x
      rw [pureState_update_factor, hon hw _ he]
      simp
    rw [hzero]
    exact Submodule.zero_mem _
  · apply pure_row_of_pair (hoff w hw h)
    rw [update_of_ne h]
    exact he

theorem siteOp_row_of_range {E : Finset V} {g : Factors q} {v : V}
    (A : Module.End ℂ (Fin (q v) → ℂ)) (hv : v ∈ E)
    (h : ∀ z, pair (g v) (A z) = 0) (ψ : Vec q) :
    siteOp q v A ψ ∈ rowKernel E g := by
  let K := (rowKernel E g).comap (siteOp q v A)
  change ψ ∈ K
  apply pureState_induction ψ
  · intro z
    change siteOp q v A (pureState z) ∈ rowKernel E g
    rw [siteOp_pure]
    apply pure_row_of_pair hv
    rw [update_self]
    exact h _
  · exact K.zero_mem
  · exact fun _ _ => K.add_mem
  · exact fun a _ => K.smul_mem a

end Quantum3SAT.LocalDim.Slice
end
