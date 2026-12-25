/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.SlicesBasic
public import Mathlib.Tactic.Ring

/-! # Testing a product clause in local bases

The test covectors off the support may be chosen independently from any two
linearly independent covectors at each qubit.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.CubicChange

private theorem local_expansion {u : Bit → LocalVec}
    (hu : u 0 0 * u 1 1 - u 0 1 * u 1 0 ≠ 0) (g : LocalVec) :
    ∃ d : LocalVec, ∀ b, g b = ∑ a, d a * u a b := by
  let D := u 0 0 * u 1 1 - u 0 1 * u 1 0
  refine ⟨fun a => if a = 0 then (g 0 * u 1 1 - g 1 * u 1 0) / D
          else (g 1 * u 0 0 - g 0 * u 0 1) / D, ?_⟩
  rw [Fin.forall_fin_two]
  constructor <;> simp [Fin.sum_univ_two, D] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hu] <;> ring

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Keep the prescribed covectors on the support and use the given word
to select the remaining covectors in the local bases. -/
def test (E : Finset I) (g : I → LocalVec) (u : I → Bit → LocalVec)
    (a : Word I) (v : I) : LocalVec := if v ∈ E then g v else u v (a v)

theorem tests_iff {u : I → Bit → LocalVec}
    (hu : ∀ v, u v 0 0 * u v 1 1 - u v 0 1 * u v 1 0 ≠ 0)
    {E : Finset I} {g : I → LocalVec} {ψ : Vec I} :
    Slices.Tests E g ψ ↔ ∀ a : Word I, ∑ x, pureState (test E g u a) x * ψ x = 0 := by
  constructor
  · exact fun h a => h _ (fun v hv => ite_eq_left hv)
  intro h t ht
  let B (v : I) (a : Bit) := if v ∈ E then g v else u v a
  have hexp (v : I) : ∃ d : LocalVec, ∀ b, t v b = ∑ a, d a * B v a b := by
    by_cases hv : v ∈ E
    · exact ⟨fun a => if a = 0 then 1 else 0, by simp [B, hv, ht v hv]⟩
    · simpa only [B, ite_eq_right hv] using local_expansion (hu v) (t v)
  choose d hd using hexp
  have expand (x : Word I) :
      pureState t x = ∑ a, pureState d a * pureState (test E g u a) x := by
    calc
      _ = ∏ v, ∑ b, d v b * B v b (x v) := prod_congr rfl fun v _ => hd v (x v)
      _ = ∑ a : Word I, ∏ v, d v (a v) * B v (a v) (x v) :=
        Fintype.prod_sum (fun v b => d v b * B v b (x v))
      _ = _ := sum_congr rfl fun _ _ => prod_mul_distrib
  simp_rw [expand, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  simp only [mul_assoc, ← mul_sum, h a, mul_zero]

end Quantum3SAT.CubicChange
