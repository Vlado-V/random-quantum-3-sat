/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanLinearDefs

/-! # Naturality of the determinant test -/

@[expose] public section
namespace Quantum3SAT.Flower

/-- In particular the extra test can be formed over a polynomial ring
and then evaluated at any tuple of coefficients. -/
theorem extra_map {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (c : Fin 3 → Word Site → R) (w : Word Site) :
    f (extra c w) = extra (fun i y => f (c i y)) w := by
  unfold extra
  rw [f.map_det]
  congr 1
  ext i j
  change f (stack c w i j) = stack (fun i y => f (c i y)) w i j
  cases i using Fin.lastCases with
  | last =>
    simp only [stack, Matrix.of_apply, Fin.snoc_last, apply_ite f, map_one, map_neg, map_zero]
  | cast i => simp only [stack, Matrix.of_apply, Fin.snoc_castSucc]

end Quantum3SAT.Flower
