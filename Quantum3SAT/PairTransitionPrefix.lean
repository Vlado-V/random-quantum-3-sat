/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairDrawDefs
public import Quantum3SAT.TransferMonotone

/-!
# Monotonicity of pair satisfiability

An ordered list of distinct supports of fixed size two is an embedding
into the set of pairs. Passing to a shorter prefix preserves uniformity
under both sampling conventions.
-/

@[expose] public section
open Finset
open scoped Classical
namespace Quantum3SAT

variable {n m : ℕ}

private def distinctPairEquiv (n m : ℕ) :
    {w : Mixture n (fun _ : Fin m => 2) // Function.Injective (mixSupports w)} ≃
      (Fin m ↪ SizedEdge n 2) where
  toFun w := ⟨w.val, fun _ _ h => w.property (congrArg Subtype.val h)⟩
  invFun w := ⟨fun i => w i, fun _ _ h => w.injective (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pairRate_distinct (d : Test) (n m : ℕ) :
    pairRate .distinct d n m =
      pr (fun w : Fin m ↪ SizedEdge n 2 => d.holds (fun i => (w i).val)) :=
  pr_equiv (distinctPairEquiv n m)
    (fun w : Fin m ↪ SizedEdge n 2 => d.holds (fun i => (w i).val))

theorem pairRate_nonneg (s : Sampling) (d : Test) (n m : ℕ) : 0 ≤ pairRate s d n m := by
  cases s <;> exact pr_nonneg _

theorem pairRate_le_one (s : Sampling) (d : Test) (n m : ℕ) : pairRate s d n m ≤ 1 := by
  cases s <;> exact pr_le_one _

/-- All three tests are monotone under extension of a uniform pair sample. -/
theorem pairRate_antitone (s : Sampling) (d : Test) (hn : 2 ≤ n) :
    Antitone (pairRate s d n) := by
  intro i j hij
  let P := fun w : Fin i → SizedEdge n 2 => d.holds (fun a => (w a).val)
  cases s with
  | iid =>
    have : Nonempty (SizedEdge n 2) := Fintype.card_pos_iff.mp (by
      rw [MixtureBound.sized_card]
      exact Nat.choose_pos hn)
    change pr (fun w : Fin j → SizedEdge n 2 => d.holds (fun a => (w a).val)) ≤ pr P
    rw [← pr_prefix hij P]
    exact pr_mono fun _ hw => hw.comp (Fin.castLEEmb hij)
  | distinct =>
    rw [pairRate_distinct, pairRate_distinct]
    by_cases hj : j ≤ Fintype.card (SizedEdge n 2)
    · refine le_trans ?_ (pr_embedding_prefix hij hj P).le
      exact pr_mono fun _ hw => hw.comp (Fin.castLEEmb hij)
    · rw [(pr_eq_zero_iff _).mpr (fun w _ => hj (by simpa using Fintype.card_le_of_embedding w))]
      exact pr_nonneg _

theorem pairRate_matching_zero (s : Sampling) (hm : n < m) :
    pairRate s .matching n m = 0 := by
  have h (e : Fin m → Finset (Fin n)) (he : Test.matching.holds e) : False := by
    obtain ⟨a, ha, _⟩ := he
    exact hm.not_ge (by simpa using Fintype.card_le_of_injective a ha)
  cases s <;> exact (pr_eq_zero_iff _).mpr (fun _ => h _)

end Quantum3SAT
