/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CoeffDefs
public import Mathlib.Data.ZMod.Basic

/-! # Binary dependences in the allocation model -/
@[expose] public section
open Finset
open scoped Classical
namespace Quantum3SAT
noncomputable section
variable {I V : Type} [Fintype I] [DecidableEq V]

/-- All multiplicities of the selected endpoints are even. -/
def evenRows (w : I → Fin 3 → V) (S : Finset I) : Prop :=
  ∀ v, Even (allocLoad (Function.uncurry (fun i : S => w i.val)) v)

/-- Some nonempty row set has zero sum modulo two. -/
def xorBad (w : I → Fin 3 → V) : Prop := ∃ S : Finset I, S.Nonempty ∧ evenRows w S

/-- A binary assignment realizing the right-hand side. -/
def xorSolvable (w : I → Fin 3 → V) (b : I → ZMod 2) : Prop :=
  ∃ x : V → ZMod 2, ∀ i, ∑ j, x (w i j) = b i

/-- Even-color probability under binomial splitting of a tilted load. -/
def evenTilt (D : ℕ) (z θ : ℝ) : ℝ :=
  (1 + truncTwo D (z*(1-2*θ)) / truncTwo D z) / 2

/-- First-moment bound before extracting the two color weights. -/
def evenRate (M N l : ℕ) (z θ : ℝ) : ℝ :=
  ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2 * M.choose l / (3*M).choose (3*l) *
    evenTilt (3*M+2) z θ ^ N

def balancedTilt (M N : ℕ) (z : ℝ) : Prop :=
  (N:ℝ) * (∑ j ∈ range (3*M+2+1), (j:ℝ) * coeffWeight (3*M+2) z j) =
    ((3*M:ℕ):ℝ) * truncTwo (3*M+2) z

def xorLevel {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] (l : ℕ) : ℝ :=
  pr (fun w : {w : I → Fin 3 → V // coreAlloc w} =>
    ∃ S : Finset I, S.card = l ∧ evenRows w.val S)

end
end Quantum3SAT
