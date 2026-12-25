/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDenseBasic
public import Quantum3SAT.HigherWeightBasic
public import Quantum3SAT.HigherAlternate

/-!
# The dimension formula in the absence of low-degree sites

For a nonempty family all active sites are heavy, so the strong bound
precludes a capacitated assignment. Both the dimension of any kernel
whose nonvanishing requires such an assignment and the alternating sum
then vanish. An empty family gives the full tensor product.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {I V : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {q : V → ℕ} {e : I → Finset V} {c : I → Vec q}

theorem dim_eq_formula_of_dense (hs : Strong q e) (hq : Good q)
    (hp : 0 < dim e c → CapSDR q e)
    (hd : ∀ v, deg e univ v = 0 ∨ q v < deg e univ v) :
    (dim e c : ℚ) = formula q e := by
  rcases isEmpty_or_nonempty I with hI | hI
  · rw [dim_empty, formula_empty hq, Nat.cast_prod]
  · have hn := no_capSDR_of_dense hs hq hI hd
    have hz : dim e c = 0 := Nat.eq_zero_of_not_pos (fun h => hn (hp h))
    rw [formula_eq_zero_of_not_capSDR hq hn, hz, Nat.cast_zero]

end Quantum3SAT.LocalDim
