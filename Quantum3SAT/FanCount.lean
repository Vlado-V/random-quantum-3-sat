/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanCountBasic
public import Quantum3SAT.FanDefs
public import Quantum3SAT.ProbPrefix
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# First moment for a fan on three specified rows

The intersection of any two rows recovers the common pair uniquely. Thus
a labelled fan is in bijection with a choice of a pair and an injection
of the row labels into the triples containing that pair. Independent and
injective sampling have the same numerator.
-/

@[expose] public section
open Finset
open scoped BigOperators Classical
namespace Quantum3SAT

variable {n m : ℕ}

namespace FanCount

variable {I : Type}

def Good (w : I → Triple n) : Prop :=
  ∃ P : Finset (Fin n), P.card = 2 ∧ (∀ i, P ⊆ (w i).val) ∧ Function.Injective w

abbrev Code (I : Type) (n : ℕ) :=
  Σ P : {P : Finset (Fin n) // P.card = 2}, (I ↪ {w : Triple n // P.val ⊆ w.val})

/-- Decode a choice of common pair and three distinct triples through it. -/
def decode (c : Code I n) : {w : I → Triple n // Good w} :=
  ⟨fun i => (c.2 i).val, c.1.val, c.1.property, fun i => (c.2 i).property,
    fun _ _ h => c.2.injective (Subtype.ext h)⟩

theorem decode_surjective : Function.Surjective (decode (I := I) (n := n)) := by
  rintro ⟨w, P, hP, h, hi⟩
  refine ⟨⟨⟨P, hP⟩, ⟨fun i => ⟨w i, h i⟩, ?_⟩⟩, rfl⟩
  exact fun i j he => hi (congrArg Subtype.val he)

variable [Fintype I]

theorem decode_injective (hI : Fintype.card I = 3) :
    Function.Injective (decode (I := I) (n := n)) := by
  rintro ⟨P, u⟩ ⟨Q, v⟩ h
  have he (i : I) : (u i).val = (v i).val := congrFun (congrArg Subtype.val h) i
  obtain ⟨i, j, _, _, hne⟩ := one_lt_card_iff.mp
    (show 1 < (univ : Finset I).card by rw [card_univ, hI]; decide)
  have hu := triple_pair_eq_inter P.property (u i).property (u j).property
    (fun e => hne (u.injective (Subtype.ext e)))
  have hv := triple_pair_eq_inter Q.property (v i).property (v j).property
    (fun e => hne (v.injective (Subtype.ext e)))
  rw [he i, he j] at hu
  have heq : P = Q := Subtype.ext (hu.trans hv.symm)
  subst Q
  have : u = v := Function.Embedding.ext fun i => Subtype.ext (he i)
  rw [this]

theorem card_good [DecidableEq I] (hI : Fintype.card I = 3) :
    Fintype.card {w : I → Triple n // Good w} = n.choose 2 * (n-2).descFactorial 3 := by
  rw [← Fintype.card_congr (Equiv.ofBijective decode ⟨decode_injective hI, decode_surjective⟩)]
  unfold Code
  rw [Fintype.card_sigma]
  have h (P : {P : Finset (Fin n) // P.card = 2}) := card_triple_pair P.property
  simp only [Fintype.card_embedding_eq, h,
    hI, sum_const, card_univ, Fintype.card_finset_len, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

theorem card_good_embeddings (hI : Fintype.card I = 3) :
    Fintype.card {w : I ↪ Triple n // Good w} = n.choose 2 * (n-2).descFactorial 3 := by
  let f : {w : I ↪ Triple n // Good w} → {w : I → Triple n // Good w} :=
    fun w => ⟨w.val, w.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      exact Subtype.ext (Function.Embedding.ext fun i => congrFun (congrArg Subtype.val h) i)
    · rintro ⟨w, hw⟩
      have hi : Function.Injective w := by
        obtain ⟨_, _, _, hi⟩ := hw
        exact hi
      exact ⟨⟨⟨w, hi⟩, hw⟩, rfl⟩
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).trans (card_good hI)

theorem fanOn_iff (w : Fin m → Triple n) (S : Finset (Fin m)) :
    FanOn w S ↔ Good (fun i : S => w i.val) := by
  constructor
  · rintro ⟨P, hP, h, hi⟩
    exact ⟨P, hP, fun i => h i i.property,
      fun i j he => Subtype.ext (hi i.property j.property he)⟩
  · rintro ⟨P, hP, h, hi⟩
    exact ⟨P, hP, fun i hi => h ⟨i, hi⟩,
      fun i hi' j hj he => congrArg Subtype.val (hi (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj⟩) he)⟩

end FanCount

open FanCount

/-- Probability of a prescribed fan under independent sampling. -/
theorem pr_fanOn (hn : 3 ≤ n) (S : Finset (Fin m)) (hS : S.card = 3) :
    pr (fun w : Fin m → Triple n => FanOn w S) =
      (n.choose 2 : ℝ) * (n-2).descFactorial 3 / (n.choose 3 : ℝ)^3 := by
  have : Nonempty (Triple n) := triple_nonempty hn
  have hc : Fintype.card S = 3 := (Fintype.card_coe S).trans hS
  let e : S ↪ Fin m := Function.Embedding.subtype _
  refine (pr_congr (Q := fun w : Fin m → Triple n => Good (w ∘ e))
    (fun w => fanOn_iff w S)).trans ?_
  rw [pr_sublist e (Good (n := n)), pr_eq_card, card_good hc, Fintype.card_fun, hc,
    triple_card, Nat.cast_mul, Nat.cast_pow]

/-- Probability of a prescribed fan under sampling without replacement. -/
theorem pr_fanOn_distinct (hm : m ≤ Fintype.card (Triple n))
    (S : Finset (Fin m)) (hS : S.card = 3) :
    pr (fun w : Fin m ↪ Triple n => FanOn w S) =
      (n.choose 2 : ℝ) * (n-2).descFactorial 3 / ((n.choose 3).descFactorial 3 : ℝ) := by
  have hc : Fintype.card S = 3 := (Fintype.card_coe S).trans hS
  let e : S ↪ Fin m := Function.Embedding.subtype _
  refine (pr_congr (Q := fun w : Fin m ↪ Triple n => Good (e.trans w))
    (fun w => fanOn_iff w S)).trans ?_
  rw [pr_embedding_sublist e (by simpa only [Fintype.card_fin] using hm)
    (fun w : S ↪ Triple n => Good w), pr_eq_card, card_good_embeddings hc,
    Fintype.card_embedding_eq, hc, triple_card, Nat.cast_mul]

end Quantum3SAT
