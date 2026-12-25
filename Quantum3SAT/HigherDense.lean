/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDenseFormula
public import Quantum3SAT.HigherGenericBasic
public import Quantum3SAT.HigherSpan

/-! # Dense product systems in local general position -/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {I V : Type} [Fintype V] [DecidableEq V] [Fintype I]
  {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

theorem NoObstruction.prodDim_pos_iff (ho : NoObstruction q e) (hq : Good q)
    (hf : GeneralPosition e f) : 0 < dim e (prodRows e f) ↔ CapSDR q e :=
  hf.pos_iff_capSDR (ho.prodSpanned hq hf)

/-- Dense base case of the dimension recurrence for product constraints. -/
theorem prodDim_eq_formula_of_dense [DecidableEq I] (hs : Strong q e) (hq : Good q)
    (hf : GeneralPosition e f) (hd : ∀ v, deg e univ v = 0 ∨ q v < deg e univ v) :
    (dim e (prodRows e f) : ℚ) = formula q e :=
  dim_eq_formula_of_dense hs hq (hs.noObstruction.prodDim_pos_iff hq hf).mp hd

end Quantum3SAT.LocalDim
