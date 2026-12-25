/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherResonanceLoad

/-! # Resonance under deletion and links of flags

Deleting an isolated or overloaded flag does not change the possible
resonance degree whenever the resulting loads are admissible. Taking
the link of an overloaded flag lowers that degree by one if at least
two local dimensions were available.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {I V : Type} [Fintype V] [DecidableEq I] [DecidableEq V]
  {q : V → ℕ} {D L : Finset (I × V)} {t : I × V} {d : ℕ}

private theorem delete_weight {k r : ℕ} (hd : r-1 ≤ 1 ∨ k < r-1) :
    (if k < r then k-1 else 0) = (if k < r-1 then k-1 else 0) := by
  split_ifs <;> omega

/-- Deletion preserves nonresonance at a site with one flag or with
more flags than available dimensions. -/
theorem not_resonant_delete (h : ¬ Resonant q D L d) (ht : t ∈ L)
    (hload : load L t.2 ≤ 1 ∨ q t.2 - load D t.2 < load L t.2) :
    ¬ Resonant q D (L.erase t) d := by
  intro hr
  apply h
  constructor
  · intro v
    by_cases hv : t.2 = v
    · subst v
      exact hload
    · simpa [load_erase ht, hv] using hr.1 v
  · refine Eq.trans (sum_congr rfl ?_) hr.2
    intro v _
    by_cases hv : t.2 = v
    · subst v
      simp only [load_erase ht, ite_true]
      exact delete_weight (by simpa [load_erase ht] using hr.1 t.2)
    · simp [load_erase ht, hv]

private theorem link_weight {k m r : ℕ} (hr : k-m < r) (hk : 2 ≤ k-m) :
    (if k-m < r then k-m-1 else 0) =
      (if k-(m+1) < r-1 then k-(m+1)-1 else 0) + 1 := by
  split_ifs <;> omega

/-- At an overloaded site with at least two dimensions available, moving
one flag into the mandatory set preserves nonresonance one degree lower. -/
theorem not_resonant_link (h : ¬ Resonant q D L d) (ht : t ∈ L) (ht' : t ∉ D)
    (hload : q t.2 - load D t.2 < load L t.2) (hk : 2 ≤ q t.2 - load D t.2)
    (hd : 0 < d) :
    ¬ Resonant q (insert t D) (L.erase t) (d-1) := by
  intro hr
  apply h
  constructor
  · intro v
    by_cases hv : t.2 = v
    · subst v
      exact Or.inr hload
    · simpa [load_erase ht, load_insert ht', hv] using hr.1 v
  · have hw (v : V) :
        (if q v - load D v < load L v then q v - load D v - 1 else 0) =
          (if q v - load (insert t D) v < load (L.erase t) v then
            q v - load (insert t D) v - 1 else 0) + (if t.2 = v then 1 else 0) := by
      by_cases hv : t.2 = v
      · subst v
        simp only [load_erase ht, load_insert ht', ite_true]
        exact link_weight hload hk
      · simp [load_erase ht, load_insert ht', hv]
    rw [sum_congr rfl (fun v _ => hw v), sum_add_distrib, hr.2]
    simp [Nat.sub_add_cancel hd]

end Quantum3SAT.LocalDim
