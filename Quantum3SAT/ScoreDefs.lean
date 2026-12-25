/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.RadiusDefs
public import Quantum3SAT.PeelClock

/-! # Backwards observables for random allocation and peeling

The surplus observable is affine plus a probability of zero. Differentiation in
the thinning parameter gives the heavy-load observable. Both vanish on loads
zero and one after the initial throws.
-/
@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
noncomputable section

def gap (n : ℕ) : ℝ := (n:ℝ)^(-(1/3:ℝ))

def lam (a u : ℝ) : ℝ := 3 * a * radius a u ^ 2

def timeAt (n h : ℕ) : ℝ := (h:ℝ) / (2 * n)

def density (n m : ℕ) : ℝ := (m:ℝ) / n

def par (B : ℝ) (n m h : ℕ) : ℝ := B / lam (density n m) (timeAt n h)

def leftMean (B : ℝ) (n m i : ℕ) : ℝ := par B n m 0 * (↑(3*m-i:ℕ) / (n:ℝ))

def score (heavy : Bool) (b c : ℝ) (j : ℕ) : ℝ :=
  if heavy then b * j + c - Real.exp (-c) * (c * (1-b)^j + b * j * (1-b)^(j-1))
  else b * j + c - 1 + Real.exp (-c) * (1-b)^j

def target (heavy : Bool) (B : ℝ) : ℝ :=
  if heavy then B * (1 - Real.exp (-B)) else B - 1 + Real.exp (-B)

def preScore (heavy : Bool) (B : ℝ) (n m i : ℕ) (s : PeelState n) : ℝ :=
  ∑ v, score heavy (par B n m 0) (leftMean B n m i) (s.load v)

def postScore (heavy : Bool) (B : ℝ) (n m : ℕ) (s : PeelState n) : ℝ :=
  ∑ v, score heavy (par B n m s.clock) 0 (s.load v)

def Safe (n m h : ℕ) : Prop :=
  10 ≤ n ∧ 0.91 ≤ density n m ∧ density n m ≤ 0.93 ∧ timeAt n h ≤ 0.31

def Param (B : ℝ) : Prop := 1.8 ≤ B ∧ B ≤ 2.9

def raiseLoad {n : ℕ} (s : PeelState n) (v : Fin n) : PeelState n :=
  ⟨0, fun u => if u = v then s.load u + 1 else s.load u⟩

def fullProb (n m i : ℕ) (s : PeelState n) (v : Fin n) : ℝ :=
  if i < 3*m then 1 / n else s.prob v

def fullStep (n m i : ℕ) (s : PeelState n) (v : Fin n) : PeelState n :=
  if i < 3*m then raiseLoad s v else s.hit v

def fullScore (heavy : Bool) (B : ℝ) (n m i : ℕ) (s : PeelState n) : ℝ :=
  if i < 3*m then preScore heavy B n m i s else postScore heavy B n m s

end
end Quantum3SAT
