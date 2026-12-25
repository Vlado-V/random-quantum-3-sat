/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FullChainStart

/-!
# The transition law during the initial throws

A permutation exchanges the next unrevealed slot with a fresh uniform
label. Previous occupancies are unchanged pointwise under this exchange.
A double-counting identity then gives the transition formula.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

variable {n m i : ℕ}

namespace Peeling

def writeSlot (a : Slot m) (w : Toss n m) (v : Fin n) : Toss n m :=
  fun j k => if (j,k) = a then v else w j k

@[simp] theorem writeSlot_eq (a : Slot m) (w : Toss n m) (v : Fin n) :
    writeSlot a w v a.1 a.2 = v := by simp [writeSlot]

theorem writeSlot_back (a : Slot m) (w : Toss n m) (v : Fin n) :
    writeSlot a (writeSlot a w v) (w a.1 a.2) = w := by
  funext j k
  by_cases h : (j,k) = a
  · subst a
    simp [writeSlot]
  · simp [writeSlot,h]

def slotSwitch (a : Slot m) : Equiv.Perm (Toss n m × Fin n) where
  toFun z := (writeSlot a z.1 z.2, z.1 a.1 a.2)
  invFun z := (writeSlot a z.1 z.2, z.1 a.1 a.2)
  left_inv _ := Prod.ext (writeSlot_back _ _ _) (writeSlot_eq _ _ _)
  right_inv _ := Prod.ext (writeSlot_back _ _ _) (writeSlot_eq _ _ _)

theorem counts_writeSlot {a : Slot m} {A : Finset (Slot m)} (ha : a ∉ A)
    (w : Toss n m) (v : Fin n) : counts (writeSlot a w v) A = counts w A := by
  funext u
  unfold counts
  refine congrArg Finset.card (filter_congr fun p hp => ?_)
  have hne : p ≠ a := fun he => ha (he ▸ hp)
  simp [writeSlot, hne]

theorem fullState_writeSlot (hi : i < 3*m) (w : Toss n m) (v : Fin n) :
    fullState i (writeSlot (slotAt hi) w v) = fullState i w := by
  rw [fullState_pre hi.le, fullState_pre hi.le]
  unfold preState
  rw [counts_writeSlot (slotAt_notMem hi)]

theorem fullState_slotSwitch (hi : i < 3*m) (w : Toss n m) (v : Fin n) :
    fullState (i+1) ((slotSwitch (slotAt hi)) (w,v)).1 = raiseLoad (fullState i w) v := by
  change fullState (i+1) (writeSlot (slotAt hi) w v) = _
  rw [fullState_succ hi, fullState_writeSlot hi, writeSlot_eq]

end Peeling

open Peeling

theorem throw_transition (hn : 0 < n) (hi : i < 3*m) (f : PeelState n → ℝ) :
    ∑ w : Toss n m, f (fullState (i+1) w) =
      ∑ w : Toss n m, ∑ v, (1 / (n:ℝ)) * f (raiseLoad (fullState i w) v) := by
  let g : Toss n m × Fin n → ℝ := fun z => 1 / (n:ℝ) * f (fullState (i+1) z.1)
  calc
    ∑ w : Toss n m, f (fullState (i+1) w) = ∑ z, g z := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun w _ => ?_
      simp [g, hn.ne']
    _ = ∑ z, g (slotSwitch (slotAt hi) z) := (Equiv.sum_comp (slotSwitch (slotAt hi)) g).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun w _ => sum_congr rfl fun v _ =>
        congrArg (fun s => 1 / (n:ℝ) * f s) (fullState_slotSwitch hi w v)

end
end Quantum3SAT
