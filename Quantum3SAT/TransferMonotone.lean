/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransferDefs
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Restriction of rows and first failure on a fixed list -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {n m : ℕ}
section
variable {V I J : Type} [Fintype V] [DecidableEq V]

/-- Extend a minimizing tuple from a subfamily and compare its two kernels. -/
private theorem row_min_le_comp {A : Type} [Zero A] (row : Finset V → A → Vec V)
    (e : J → Finset V) (u : I ↪ J) :
    sInf (Set.range fun f : J → A => dim e (fun j => row (e j) (f j))) ≤
    sInf (Set.range fun f : I → A => dim (e ∘ u) (fun i => row (e (u i)) (f i))) := by
  obtain ⟨f, hf⟩ := Nat.sInf_mem (Set.range_nonempty
    (fun f : I → A => dim (e ∘ u) (fun i => row (e (u i)) (f i))))
  let a := Function.extend u f 0
  refine (Nat.sInf_le (s := Set.range fun g : J → A => dim e (fun j => row (e j) (g j)))
    ⟨a, rfl⟩).trans (le_trans (Submodule.finrank_mono ?_) hf.le)
  intro ψ hψ
  refine mem_solution.mpr fun i y => ?_
  have h := mem_solution.mp hψ (u i) y
  unfold a at h
  rw [u.injective.extend_apply] at h
  exact h

theorem gDim_le_comp (e : J → Finset V) (u : I ↪ J) :
    gDim e ≤ gDim (e ∘ u) :=
  row_min_le_comp localize e u

theorem pDim_le_comp (e : J → Finset V) (u : I ↪ J) :
    pDim e ≤ pDim (e ∘ u) :=
  row_min_le_comp prodRow e u

theorem Test.holds.comp {d : Test} {e : J → Finset V} (h : d.holds e) (u : I ↪ J) :
    d.holds (e ∘ u) := by
  cases d with
  | general => exact lt_of_lt_of_le h (gDim_le_comp e u)
  | product => exact lt_of_lt_of_le h (pDim_le_comp e u)
  | matching =>
    obtain ⟨a, ha, he⟩ := h
    exact ⟨a ∘ u, ha.comp u.injective, fun i => he (u i)⟩

end

theorem firstFailure_le_succ (d : Test) (w : Fin m → Triple n) :
    firstFailure d w ≤ m + 1 :=
  Nat.sInf_le (by simp)

theorem lt_firstFailure_iff (d : Test) (w : Fin m → Triple n) (j : ℕ) :
    j < firstFailure d w ↔ ∃ h : j ≤ m, d.holds (supports (fun i => w (Fin.castLE h i))) := by
  constructor
  · intro h
    by_contra hn
    exact h.not_ge (Nat.sInf_le hn)
  · rintro ⟨hj, h⟩
    by_contra! hbad
    have he : firstFailure d w ≤ m := hbad.trans hj
    have h₀ := Nat.sInf_mem (s := {t : ℕ | ¬ ∃ h : t ≤ m,
      d.holds (supports (fun i => w (Fin.castLE h i)))}) ⟨m+1, by simp⟩
    exact h₀ ⟨he, h.comp (Fin.castLEEmb hbad)⟩

theorem firstFailure_matching_le (w : Fin m → Triple n) :
    firstFailure .matching w ≤ n+1 := by
  by_contra! h
  obtain ⟨_, a, ha, _⟩ := (lt_firstFailure_iff _ _ _).mp h
  simpa using Fintype.card_le_of_injective a ha

end Quantum3SAT
