/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorMomentBasic
public import Quantum3SAT.XorBin
public import Quantum3SAT.XorCoeff

/-!
# The tilted first moment for binary row dependencies

Each selected row contributes three slots of weight `z θ`, and each other
row contributes three slots of weight `z (1 - θ)`. Evaluating the two-color
generating function gives a bound uniform in the split parameter, including
the endpoints. The normalizing probability is controlled by the single-color
coefficient at its mean.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators Classical
namespace Quantum3SAT

open Allocation
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
variable {M N l : ℕ} {z θ : ℝ}

namespace XorMoment

/-- Bound for one prescribed set of rows. -/
theorem fixed_rows (hI : Fintype.card I = M) (hV : Fintype.card V = N)
    (hM : 3 ≤ M) (hMN : M ≤ N) (hl : l ≤ M) (hz : 2.14 ≤ z)
    (hmean : balancedTilt M N z) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (S : Finset I) (hS : S.card = l) :
    pr (fun w : Core I V => evenRows w.val S) * θ^(3*l) * (1-θ)^(3*(M-l)) ≤
      ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2 / (3*M).choose (3*l) *
        evenTilt (3*M+2) z θ ^ N := by
  have hz' : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hF : 0 < truncTwo (3*M+2) z :=
    lt_of_lt_of_le (by norm_num) (truncTwo_five_le (by omega) hz)
  have hA : Fintype.card (S × Fin 3) = 3*l := by
    rw [Fintype.card_prod, Fintype.card_coe, hS, Fintype.card_fin, Nat.mul_comm]
  have hB : Fintype.card ((Sᶜ : Finset I) × Fin 3) = 3*(M-l) := by
    rw [Fintype.card_prod, Fintype.card_coe, card_compl, hI, hS, Fintype.card_fin,
      Nat.mul_comm]
  have hnum := xor_card_le (S × Fin 3) ((Sᶜ : Finset I) × Fin 3) V
    (D := 3*M+2) (by omega) hz'.le ht ht'
  rw [hA, hB, hV, xorBin_tilt hF θ, mul_pow (truncTwo (3*M+2) z)] at hnum
  have hden := core_count hI hV (by omega) hz' hmean
  have hfact :
      (((3*M).choose (3*l) : ℝ) * (3*l).factorial * (3*(M-l)).factorial) =
        (3*M).factorial := by
    rw [Nat.mul_sub]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show 3*l ≤ 3*M by omega)
  rw [pr_eq_card]
  refine ratio (by positivity) (by positivity) hz' ht ht' (pow_pos hF N)
    (Nat.cast_pos.mpr (Nat.factorial_pos (3*l)))
    (Nat.cast_pos.mpr (Nat.factorial_pos (3*(M-l)))) ?_ ?_
  · have hsub := sub_nonneg.mpr ht'
    refine le_trans ?_ hnum
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_evenRows_le S)) (by positivity)) (by positivity)
  · rw [hfact, show 3*l + 3*(M-l) = 3*M by omega]
    exact hden

end XorMoment

/-- Tilted first moment for even row sets of any prescribed size. -/
theorem xorLevel_le_evenRate (hI : Fintype.card I = M) (hV : Fintype.card V = N)
    (hM : 3 ≤ M) (hMN : M ≤ N) (hl : l ≤ M) (hz : 2.14 ≤ z)
    (hmean : balancedTilt M N z) (ht : 0 ≤ θ) (ht' : θ ≤ 1) :
    xorLevel (I := I) (V := V) l * θ^(3*l) * (1-θ)^(3*(M-l)) ≤ evenRate M N l z θ := by
  refine le_trans (XorMoment.weighted_level_le (pow_nonneg ht _)
    (pow_nonneg (sub_nonneg.mpr ht') _)
    (XorMoment.fixed_rows hI hV hM hMN hl hz hmean ht ht')) ?_
  rw [hI, evenRate]
  apply le_of_eq
  simp only [div_eq_mul_inv]
  ac_rfl

end Quantum3SAT
