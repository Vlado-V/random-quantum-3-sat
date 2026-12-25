/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherSpanProduct
public import Quantum3SAT.HigherPure

/-! # Clean product solutions span in the absence of an obstruction -/

@[expose] public section
open Finset
open scoped BigOperators Classical
namespace Quantum3SAT.LocalDim

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

/-- The joint kernel is spanned by products having exactly one vanishing
local pairing in each clause. -/
theorem NoObstruction.eq_cleanSpan (h : NoObstruction q e) (hq : Good q)
    (hf : GeneralPosition e f) :
    solution e (prodRows e f) = Submodule.span ℂ
      {ψ | ∃ (a : I → V) (z : Factors q), Clean e f a z ∧ pureState z = ψ} := by
  rw [← pure_span_eq_clean hf]
  exact h.prodSpanned hq hf

theorem NoObstruction.le_cleanSpan (h : NoObstruction q e) (hq : Good q)
    (hf : GeneralPosition e f) :
    solution e (prodRows e f) ≤ Submodule.span ℂ
      {ψ | ∃ (a : I → V) (z : Factors q), Clean e f a z ∧ pureState z = ψ} :=
  (h.eq_cleanSpan hq hf).le

end Quantum3SAT.LocalDim
