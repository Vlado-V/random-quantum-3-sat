/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.HigherDefs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Order.Extension.Linear

/-! # Augmented finite chains with subspace coefficients -/

@[expose] public section
open Finset
open scoped BigOperators Classical
namespace Quantum3SAT.LocalDim
noncomputable section

variable {J A : Type} [Fintype J] [LinearOrder J] [AddCommGroup A] [Module ℂ A]

def signAt (U : Finset J) (i : J) : ℂ := (-1:ℂ) ^ (U.filter (· < i)).card

def bd (c : Finset J → A) (U : Finset J) : A :=
  ∑ i ∈ Uᶜ, signAt U i • c (insert i U)

def cone (i : J) (c : Finset J → A) (U : Finset J) : A :=
  if i ∈ U then signAt U i • c (U.erase i) else 0

def linkAt (i : J) (c : Finset J → A) (U : Finset J) : A :=
  if i ∈ U then 0 else signAt U i • c (insert i U)

def faces (c : Finset J → A) (F : Finset J) : A :=
  ∑ i ∈ F, signAt F i • c (F.erase i)

structure OnFaces (W : Finset J → Submodule ℂ A) (D L : Finset J)
    (d : ℕ) (c : Finset J → A) : Prop where
  support : ∀ T, c T ≠ 0 → T ⊆ L ∧ T.card = d
  local_mem : ∀ T, c T ∈ W (D ∪ T)

def Fills (W : Finset J → Submodule ℂ A) (D L : Finset J) (d : ℕ) : Prop :=
  ∀ c : Finset J → A, OnFaces W D L d c → bd c = 0 →
    ∃ a : Finset J → A, OnFaces W D L (d+1) a ∧ bd a = c

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  {q : V → ℕ}

def Resonant (q : V → ℕ) (D L : Finset (I × V)) (d : ℕ) : Prop :=
  (∀ v, load L v ≤ 1 ∨ q v - load D v < load L v) ∧
    (∑ v, if q v - load D v < load L v then q v - load D v - 1 else 0) = d

end
end Quantum3SAT.LocalDim
