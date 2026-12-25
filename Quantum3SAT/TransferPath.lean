/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.TransferLaws
public import Quantum3SAT.SlotsBasic

/-! # One exceptional event for an entire process

Only the first `horizon n` clauses need be sparse. A matching must already have
failed by this point, so all longer prefixes fail by restriction.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

variable {n m b : ℕ}

/-- Sparsity up to the horizon, or on the whole list if shorter. -/
def SparseInitial (w : Fin m → Triple n) : Prop :=
  Sparse (supports (fun i => w (Fin.castLE (min_le_left m (horizon n)) i)))

theorem SparseInitial.restrict {w : Fin m → Triple n} (hw : SparseInitial w) (h : b ≤ m) :
    SparseInitial (fun i => w (Fin.castLE h i)) :=
  Sparse.comp hw (Fin.castLEEmb (min_le_min_right (horizon n) h))

theorem SparseInitial.iff_of_le (w : Fin m → Triple n) (hm : m ≤ horizon n) :
    SparseInitial w ↔ Sparse (supports w) := by
  have h : m ≤ min m (horizon n) := le_min le_rfl hm
  exact ⟨fun hw => Sparse.comp hw (Fin.castLEEmb h),
    fun hw => hw.comp (Fin.castLEEmb (min_le_left _ _))⟩

theorem SparseCriterion.test (hc : SparseCriterion) (d : Test)
    {w : Fin m → Triple n} (hw : Sparse (supports w)) :
    d.holds (supports w) ↔ SDR (supports w) := by
  cases d with
  | general => exact (hc w hw).1
  | product => exact (hc w hw).2
  | matching => rfl

theorem SparseInitial.fails {w : Fin m → Triple n} (hw : SparseInitial w)
    (hc : SparseCriterion) (hn : 4 ≤ n) (hm : horizon n ≤ m) (d : Test) :
    ¬ d.holds (supports w) := by
  intro h
  have hl : horizon n ≤ min m (horizon n) := le_min hm le_rfl
  let v := fun i => w (Fin.castLE hm i)
  have hv : Sparse (supports v) := Sparse.comp hw (Fin.castLEEmb hl)
  obtain ⟨a, ha, _⟩ := (hc.test d hv).mp (h.comp (Fin.castLEEmb hm))
  have : horizon n ≤ n := by simpa using Fintype.card_le_of_injective a ha
  unfold horizon at this
  omega

theorem SparseInitial.test {w : Fin m → Triple n} (hw : SparseInitial w)
    (hc : SparseCriterion) (hn : 4 ≤ n) (d : Test) :
    d.holds (supports w) ↔ SDR (supports w) := by
  rcases le_total m (horizon n) with hm | hm
  · exact hc.test d ((iff_of_le w hm).mp hw)
  · exact iff_of_false (hw.fails hc hn hm d) (hw.fails hc hn hm .matching)

/-- All prefixes agree simultaneously, without summing the error over prefixes. -/
theorem SparseInitial.firstFailure_eq {w : Fin m → Triple n} (hw : SparseInitial w)
    (hc : SparseCriterion) (hn : 4 ≤ n) (d : Test) :
    firstFailure d w = firstFailure .matching w := by
  apply eq_of_forall_lt_iff
  intro j
  rw [lt_firstFailure_iff, lt_firstFailure_iff]
  exact exists_congr fun h => (hw.restrict h).test hc hn d

theorem SparseInitial.firstFailure_le {w : Fin m → Triple n} (hw : SparseInitial w)
    (hc : SparseCriterion) (hn : 4 ≤ n) (d : Test) :
    firstFailure d w ≤ n+1 :=
  (hw.firstFailure_eq hc hn d).le.trans (firstFailure_matching_le w)

end Quantum3SAT
