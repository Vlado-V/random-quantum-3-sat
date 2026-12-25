/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocMoment
public import Quantum3SAT.HallBounds

/-!
# Distinct representatives in a nearly balanced core

Condition on the numbers of rows and bins. The law is uniform on allocations
of three labelled slots per row with every bin receiving at least two slots.
A surplus of at least the fourth root of the number of rows suffices for a
uniform vanishing upper bound on failure of Hall's condition. Slot repetitions
within a row are allowed.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators
namespace Quantum3SAT

open Allocation in
/-- A uniform rate in the constrained allocation model. -/
theorem alloc_Hall_rate : ∀ᶠ M : ℕ in atTop, ∀ N : ℕ,
    9999*N ≤ 10000*M → M ≤ N → M ≤ (N-M)^4 →
    ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V],
      Fintype.card I = M → Fintype.card V = N →
      pr (fun w : {w : I → Fin 3 → V // coreAlloc w} => ¬ SDR (allocEnds w.val)) ≤
        (19:ℝ) * (60^60 / (N:ℝ)) + 1 / (M:ℝ) := by
  classical
  filter_upwards [eventually_ge_atTop 20, exists_alloc_tilt, hallTerm_sum_le_inv]
    with M hM htilt hsum
  intro N hnear hMN hgap I V _ _ _ _ hI hV
  obtain ⟨z, hz, hz', hmean⟩ := htilt N hnear hMN
  have hIV : Fintype.card I ≤ Fintype.card V := by omega
  refine (failure_le I V hIV).trans ?_
  rw [hI, ← sum_Ico_consecutive _ (show 1 ≤ 20 by decide) hM]
  apply add_le_add
  · simpa only [hV] using small_levels hIV (by omega)
  · refine le_trans (sum_le_sum ?_) (hsum N hnear hMN hgap z hz hz')
    intro l hl
    obtain ⟨hl, hl'⟩ := mem_Ico.mp hl
    apply level_le_hallTerm hI hV hMN hl hl' hz _ hmean
    split
    · exact lt_of_lt_of_le (by norm_num) hz
    · have hpos : (0:ℝ) < M := Nat.cast_pos.mpr (by omega)
      exact sub_pos.mpr ((div_lt_one hpos).mpr (Nat.cast_lt.mpr hl'))

/-- Uniform solvability of the row-to-bin matching problem below balance. -/
theorem alloc_Hall {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ∀ N : ℕ,
    9999*N ≤ 10000*M → M ≤ N → M ≤ (N-M)^4 →
    ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V],
      Fintype.card I = M → Fintype.card V = N →
      pr (fun w : {w : I → Fin 3 → V // coreAlloc w} => ¬ SDR (allocEnds w.val)) ≤ ε := by
  have hhalf := half_pos hε
  filter_upwards [alloc_Hall_rate, Allocation.small_sum_eventually hhalf,
    tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const hhalf] with M hr hs ht
  intro N hnear hMN hgap I V _ _ _ _ hI hV
  exact (hr N hnear hMN hgap I V hI hV).trans
    ((add_le_add (hs N hMN) ht).trans_eq (add_halves ε))

end Quantum3SAT
