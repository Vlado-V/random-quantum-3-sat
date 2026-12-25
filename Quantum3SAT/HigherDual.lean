/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDualBasic
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# Clean factors for a capacitated assignment

Every assignment leaves at least one local degree of freedom. Inside the
kernel of the assigned forms we avoid the kernels of the other incidences,
along with one coordinate hyperplane to ensure a nonzero choice even at
sites without unassigned incidences.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {V I : Type} [DecidableEq V] [Fintype I]
    {q : V → ℕ} {e : I → Finset V} {f : I → Factors q} {a : I → V}

/-- A direction giving unit derivative on the assigned form and zero on all
other forms assigned to the same site. -/
theorem GeneralPosition.exists_direction (hg : GeneralPosition e f) (ha : Assignment q e a) (i : I) :
    ∃ u : Fin (q (a i)) → ℂ, pair (f i (a i)) u = 1 ∧
      ∀ j, a j = a i → j ≠ i → pair (f j (a i)) u = 0 := by
  have hS : ∀ j ∈ univ.filter (fun j => a j = a i), a i ∈ e j :=
    fun j hj => (mem_filter.mp hj).2 ▸ ha.1 j
  obtain ⟨u, hu, h⟩ := hg.exists_dual hS (ha.2 (a i)).le (i := i) (by simp)
  exact ⟨u, hu, fun j hj => h j (mem_filter.mpr ⟨mem_univ _, hj⟩)⟩

/-- A family of fewer than `d` equations has a nonzero common solution. If
each extra functional can be made nonzero on the kernel, all of them can be
made nonzero there simultaneously. -/
private theorem avoid_on_kernel {d : ℕ} {J K : Type} [Fintype J] [Finite K]
    (x : J → Fin d → ℂ) (y : K → Fin d → ℂ) (h : Fintype.card J < d)
    (hy : ∀ i, ∃ u, (∀ j, pair (x j) u = 0) ∧ pair (y i) u ≠ 0) :
    ∃ z, z ≠ 0 ∧ (∀ j, pair (x j) z = 0) ∧ ∀ i, pair (y i) z ≠ 0 := by
  let P := (Matrix.of x).mulVecLin.ker
  have hP : P ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨w, hw, hwne⟩ := (Submodule.ne_bot_iff P).mp hP
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! hzero
    exact hwne (funext hzero)
  let L (i : Option K) : Module.Dual ℂ (Fin d → ℂ) :=
    i.elim (LinearMap.proj k) (fun j => (LinearMap.proj j).comp (Matrix.of y).mulVecLin)
  have hL (i : Option K) : ∃ u ∈ P, L i u ≠ 0 := by
    cases i with
    | none => exact ⟨w, hw, hk⟩
    | some i =>
      obtain ⟨u, hu, hne⟩ := hy i
      exact ⟨u, LinearMap.mem_ker.mpr (funext hu), hne⟩
  obtain ⟨z, hz, hne⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists P L hL
  refine ⟨z, ?_, fun j => congrFun (LinearMap.mem_ker.mp hz) j, fun i => hne (some i)⟩
  intro he
  exact hne none (by rw [he, map_zero])

/-- A nonzero local vector annihilating exactly the assigned incident forms. -/
theorem GeneralPosition.exists_clean_at (hg : GeneralPosition e f) (ha : Assignment q e a) (v : V) :
    ∃ z : Fin (q v) → ℂ, z ≠ 0 ∧ ∀ i, v ∈ e i → (pair (f i v) z = 0 ↔ a i = v) := by
  classical
  let S := univ.filter fun i => a i = v
  let T := {i : I // v ∈ e i ∧ a i ≠ v}
  have hs (i : I) : i ∈ S ↔ a i = v := by simp [S]
  have hc : S.card < q v := ha.2 v
  have hsep (i : T) : ∃ u, (∀ j : S, pair (f j.val v) u = 0) ∧ pair (f i.val v) u ≠ 0 := by
    have hS : ∀ j ∈ insert i.val S, v ∈ e j := by
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · exact i.property.1
      · exact (hs j).mp h ▸ ha.1 j
    have hi : i.val ∉ S := fun h => i.property.2 ((hs _).mp h)
    have hcard : (insert i.val S).card ≤ q v := by
      rw [card_insert_of_notMem hi]
      exact hc
    obtain ⟨u, hu, h⟩ := hg.exists_dual hS hcard (mem_insert_self _ _)
    refine ⟨u, fun j => h j.val (mem_insert_of_mem j.property) ?_, hu ▸ one_ne_zero⟩
    exact fun he => hi (he ▸ j.property)
  obtain ⟨z, hz, h0, hne⟩ := avoid_on_kernel (fun j : S => f j.val v)
    (fun i : T => f i.val v) (by simpa using hc) hsep
  refine ⟨z, hz, fun i hi => ⟨fun h => ?_, fun h => h0 ⟨i, (hs i).mpr h⟩⟩⟩
  by_contra hn
  exact hne ⟨i, hi, hn⟩ h

/-- Every capacitated assignment has a clean realization in general position. -/
theorem GeneralPosition.exists_clean (hg : GeneralPosition e f) (ha : Assignment q e a) :
    ∃ z : Factors q, Clean e f a z := by
  choose z hz h using hg.exists_clean_at ha
  exact ⟨z, hz, ha.1, fun i v => h v i⟩

end Quantum3SAT.LocalDim
