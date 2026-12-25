/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocLevels
public import Quantum3SAT.AllocRatio
public import Quantum3SAT.AllocMean
public import Quantum3SAT.AllocTilt
public import Quantum3SAT.Coeff

/-! # First moment of a minimal Hall obstruction in the constrained allocation model -/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators Classical
namespace Quantum3SAT.Allocation

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
variable {M N l : ℕ} {z y : ℝ}

/-- The load tilt of a single bin makes the mean total load equal the slot count. -/
def AtMean (M N : ℕ) (z : ℝ) : Prop :=
  (N : ℝ) * (∑ j ∈ range (3*M+2+1), (j : ℝ) * coeffWeight (3*M+2) z j) =
    ((3*M : ℕ) : ℝ) * truncTwo (3*M+2) z

theorem core_count (hI : Fintype.card I = M) (hV : Fintype.card V = N)
    (hN : 1 ≤ N) (hz : 0 < z) (hmean : AtMean M N z) :
    truncTwo (3*M+2) z ^ N ≤ ((N : ℝ) * ((3*M+2 : ℕ) : ℝ) + 1)^2 *
      ((Fintype.card (Core I V) : ℝ) * z^(3*M) / (3*M).factorial) := by
  have hsize : Fintype.card (I × Fin 3) = 3*M := by
    rw [Fintype.card_prod, hI, Fintype.card_fin, Nat.mul_comm]
  have hcoef := alloc_card_eq_coeffPower (I × Fin 3) V
    (D := 3*M+2) (by omega) z
  rw [hsize, hV] at hcoef
  rw [Fintype.card_congr (coreEquiv I V), hcoef]
  have hle : 3*M ≤ N * (3*M+2) := by
    exact (show 3*M ≤ 3*M+2 by omega).trans (Nat.le_mul_of_pos_left _ hN)
  exact coeffPower_mean_lower hz hle hmean

theorem witness_le_pairBound (hI : Fintype.card I = M) (hV : Fintype.card V = N)
    (hMN : M ≤ N) (hl : 1 ≤ l) (hlM : l ≤ M)
    (hz : 0 < z) (hy : 0 < y) (hF : 0 < truncTwo (3*M+2) z)
    (hmean : AtMean M N z) (S : Finset I) (hS : S.card = l)
    (T : Finset V) (hT : T.card = l-1) :
    pr (fun w : Core I V => Witness (allocEnds w.val) S T) ≤ pairBound M N l z y := by
  have hslots : Fintype.card (S × Fin 3) = 3*l := by
    rw [Fintype.card_prod, Fintype.card_coe, hS, Fintype.card_fin, Nat.mul_comm]
  have hslots' : Fintype.card ((Sᶜ : Finset I) × Fin 3) = 3*(M-l) := by
    rw [Fintype.card_prod, Fintype.card_coe, card_compl, hI, hS, Fintype.card_fin,
      Nat.mul_comm]
  have hleft := alloc_card_all_le_truncTwo (S × Fin 3) T
    (D := 3*M+2) (by omega) hz.le
  rw [hslots, Fintype.card_coe, hT] at hleft
  have hright := alloc_card_le_truncTwo ((Sᶜ : Finset I) × Fin 3) V Tᶜ
    (D := 3*M+2) (by omega) hy.le
  rw [hslots', card_compl, hV, hT, show N - (l-1) = N-l+1 by omega,
    show N - (N-l+1) = l-1 by omega] at hright
  have hden := core_count hI hV (by omega) hz hmean
  rw [pr_eq_card]
  refine le_trans ?_ (ratio_le_pairBound hl hlM hMN (by positivity) hz hy hF hleft hright hden)
  exact div_le_div_of_nonneg_right (by exact_mod_cast witness_card_le S T) (by positivity)

/-- First moment after summing over all choices of the selected rows and bins. -/
theorem level_le_hallTerm (hI : Fintype.card I = M) (hV : Fintype.card V = N)
    (hMN : M ≤ N) (hl : 20 ≤ l) (hlM : l < M)
    (hz : 2.14 ≤ z) (hy : 0 < y) (hmean : AtMean M N z) :
    level I V l ≤ hallTerm M N l z y := by
  have hz' : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hF : 0 < truncTwo (3*M+2) z :=
    lt_of_lt_of_le (by norm_num) (truncTwo_five_le (by omega) hz)
  refine le_trans (level_le I V
    (witness_le_pairBound hI hV hMN (by omega) hlM.le hz' hy hF hmean)) ?_
  rw [hI, hV, pairBound_choose]

end Quantum3SAT.Allocation
