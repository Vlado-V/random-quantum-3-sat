/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.Minors

/-! # A single polynomial certifying transversality for all supports -/
@[expose] public section
open Finset MvPolynomial
namespace Quantum3SAT

/-- Take the product, at each site, of the first coordinate of every local form
and the determinants of every pair of distinct forms. This also certifies
transversality for all choices of subfamilies on the same index sets. -/
theorem transverse_polynomial (I V : Type) [Fintype I] [Fintype V] [DecidableEq V] :
    ∃ p : MvPolynomial (I × V × Bit) ℂ, p ≠ 0 ∧
      ∀ f : I → V → LocalVec, eval (factorVars f) p ≠ 0 →
        ∀ e : I → Finset V, Transverse e f := by
  classical
  let d (i j : I) (v : V) : MvPolynomial (I × V × Bit) ℂ :=
    if i = j then X (i, v, 0)
    else X (i, v, 0) * X (j, v, 1) - X (i, v, 1) * X (j, v, 0)
  let p := ∏ i, ∏ j, ∏ v, d i j v
  have hp (f : I → V → LocalVec) :
      eval (factorVars f) p ≠ 0 ↔
        ∀ i j v, (if i = j then f i v 0
          else f i v 0 * f j v 1 - f i v 1 * f j v 0) ≠ 0 := by
    simp only [p, map_prod, prod_ne_zero_iff, mem_univ, forall_const]
    exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun v => by
      by_cases h : i = j <;> simp [d, h, factorVars]
  refine ⟨p, ?_, ?_⟩
  · let a := Fintype.equivFin I
    let g : I → V → LocalVec := fun i _ b => if b = 0 then 1 else ((a i).val : ℂ)
    have h : eval (factorVars g) p ≠ 0 := by
      apply (hp g).mpr
      intro i j v
      by_cases hij : i = j
      · simp [hij, g]
      · simp only [g, hij, one_ne_zero, ↓reduceIte, one_mul, mul_one]
        exact sub_ne_zero.mpr fun he =>
          hij (a.injective (Fin.ext (Nat.cast_injective (R := ℂ) he.symm)))
    exact fun he => h (by rw [he, map_zero])
  · intro f h e
    have hf := (hp f).mp h
    constructor
    · intro i v _ hz
      simpa [hz] using hf i i v
    · intro i j hij v _
      simpa [hij] using hf i j v

end Quantum3SAT
