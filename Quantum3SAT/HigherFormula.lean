/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherDense
public import Quantum3SAT.HigherResidual
public import Quantum3SAT.HigherSlice
public import Quantum3SAT.HigherWeight

/-!
# The kernel dimension for varying local dimensions

We induct on the total number of incidences. A site of degree between one
and its local dimension admits a basis dual to the incident covectors,
completed as necessary. Each branch has fewer incidences. Both the dimension
and the alternating sum count the erased site as a free factor, so both
recurrences have the same factor on the left. If every used site is heavy,
the capacitated matching obstruction settles the remaining case.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

private theorem combine_residuals {r d : ℕ} {a : ℚ} {D : Fin r → ℕ} {A : Fin r → ℚ}
    (hr : 0 < r) (hd : r * d = ∑ j, D j) (ha : (r : ℚ) * a = ∑ j, A j)
    (h : ∀ j, (D j : ℚ) = A j) : (d : ℚ) = a := by
  apply mul_left_cancel₀ (show (r : ℚ) ≠ 0 by exact_mod_cast hr.ne')
  rw [← Nat.cast_mul, hd, Nat.cast_sum, ha]
  exact sum_congr rfl fun j _ => h j

/-- Under the heavy-site bound restricted to admissible subfamilies, the
alternating binomial sum gives the exact kernel dimension for product tests
in local general position. -/
theorem Strong.prodDim_formula (hs : Strong q e) (hq : Good q) (hf : GeneralPosition e f) :
    (dim e (prodRows e f) : ℚ) = formula q e := by
  generalize hn : incidenceTotal e = n
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    subst n
    by_cases hd : ∀ v, deg e univ v = 0 ∨ q v < deg e univ v
    · exact prodDim_eq_formula_of_dense hs hq hf hd
    push Not at hd
    obtain ⟨v, hp, hl⟩ := hd
    obtain ⟨ℓ⟩ := exists_incident_embedding q e v hl
    refine combine_residuals (lt_of_lt_of_le (by decide : 0 < 2) (hq v))
      (prodDim_residual hq hf v ℓ) (formula_recurrence hq e v ℓ) ?_
    intro j
    have hlt := incidenceTotal_residual_lt q e v ℓ j (Nat.pos_of_ne_zero hp)
    exact ih _ hlt (hs.residual v ℓ j) (hf.residual v ℓ j) rfl

end Quantum3SAT.LocalDim
