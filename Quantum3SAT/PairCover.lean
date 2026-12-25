/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.PairDrawDefs
public import Quantum3SAT.AllocWitness
public import Quantum3SAT.ProbPrefix
public import Quantum3SAT.SlotsEncode

/-!
# Double coverage in a two-choice obstruction

For a fixed witness, each allowed vertex occurs in at least two distinct
rows. Mark two slots at every such vertex and use the remaining pair for
the unrestricted labels. The block permutation count even permits the
two remaining slots to exchange places, supplying an extra factor of two.
-/

@[expose] public section
open Finset
open scoped Classical
namespace Quantum3SAT

namespace PairCover

variable {I V : Type} [Fintype I] [DecidableEq V] {T : Finset V} {k : ℕ}

/-- The slots stay in the prescribed set and visit each of its vertices at
least twice. -/
def Covers (w : I → Fin 2 → V) (T : Finset V) : Prop :=
  (∀ i j, w i j ∈ T) ∧ ∀ v : T, 2 ≤ allocLoad (Function.uncurry w) v.val

omit [Fintype I] in
theorem of_witness [DecidableEq I] {S : Finset I} {w : I → Fin 2 → V}
    (h : Allocation.Witness (pairEnds w) S T) :
    Covers (fun i : S => w i.val) T := by
  constructor
  · intro i j
    rw [← h.1]
    exact mem_biUnion.mpr ⟨i.val, i.property, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩
  · rintro ⟨v, hv⟩
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp (h.1.symm ▸ hv : v ∈ S.biUnion (pairEnds w))
    obtain ⟨j, _, hj⟩ := mem_image.mp hvi
    obtain ⟨i', hi', hvi'⟩ := mem_biUnion.mp
      ((h.2 i hi).symm ▸ hv : v ∈ (S.erase i).biUnion (pairEnds w))
    obtain ⟨hne, hi'⟩ := mem_erase.mp hi'
    obtain ⟨j', _, hj'⟩ := mem_image.mp hvi'
    refine one_lt_card.mpr ⟨(⟨i', hi'⟩, j'), mem_filter.mpr ⟨mem_univ _, hj'⟩,
      (⟨i, hi⟩, j), mem_filter.mpr ⟨mem_univ _, hj⟩, ?_⟩
    exact fun he => hne (congrArg (fun p : S × Fin 2 => p.1.val) he)

/-- Count the covers before dividing by the size of the sample space. -/
theorem card_le [Fintype V] [DecidableEq I] (hI : Fintype.card I = k) (hT : T.card + 1 = k) :
    Fintype.card {w : I → Fin 2 → V // Covers w T} * 2^k ≤
      (2*k).factorial * (k-1)^2 := by
  let B := {w : I → Fin 2 → V // Covers w T}
  let y (w : B) (p : I × Fin 2) : T := ⟨w.val p.1 p.2, w.property.1 p.1 p.2⟩
  have hinj : Function.Injective y := by
    intro w w' h
    exact Subtype.ext (funext fun i => funext fun j => congrArg Subtype.val (congrFun h (i,j)))
  have hy (w : B) (v : ↥(univ : Finset T)) :
      ∃ u : Fin 2 ↪ I × Fin 2, ∀ l, y w (u l) = v.val := by
    let P (p : I × Fin 2) := Function.uncurry w.val p = v.val.val
    have hcard : Fintype.card (Fin 2) ≤ Fintype.card {p // P p} := by
      rw [Fintype.card_fin, Fintype.card_subtype]
      exact w.property.2 v.val
    obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hcard
    exact ⟨u.trans (Function.Embedding.subtype P), fun l => Subtype.ext (u l).property⟩
  have ht : (univ : Finset T).card + 1 = k := by simpa using hT
  have hc := card_marked_words_le_of_width hI ht y hinj hy
  simpa only [show Nat.factorial 2 = 2 by decide, Fintype.card_coe,
    show T.card = k-1 by omega] using hc

theorem pr_le {n : ℕ} [DecidableEq I] {T : Finset (Fin n)}
    (hI : Fintype.card I = k) (hT : T.card + 1 = k) :
    pr (fun w : I → Fin 2 → Fin n => Covers w T) ≤
      ((2*k).factorial : ℝ) * ((k-1:ℕ):ℝ)^2 / (2^(k-1) * (n:ℝ)^(2*k)) := by
  have hc : Fintype.card {w : I → Fin 2 → Fin n // Covers w T} * 2^(k-1) ≤
      (2*k).factorial * (k-1)^2 := by
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le k 1))).trans (card_le hI hT)
  rw [pr_eq_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hI,
    ← pow_mul, Nat.cast_pow, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hc))
    (by positivity)

end PairCover

/-- The probability bound for a prescribed set of rows and allowed sites. -/
theorem pr_pair_witness_le {n m k : ℕ} (hn : 0 < n)
    {S : Finset (Fin m)} {T : Finset (Fin n)} (hS : S.card = k) (hT : T.card + 1 = k) :
    pr (fun w : PairDraw n m => Allocation.Witness (pairEnds w) S T) ≤
      ((2*k).factorial : ℝ) * ((k-1:ℕ):ℝ)^2 / (2^(k-1) * (n:ℝ)^(2*k)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let u := Function.Embedding.subtype fun i => i ∈ S
  refine le_trans ?_ (PairCover.pr_le ((Fintype.card_coe S).trans hS) hT)
  rw [← pr_sublist u]
  exact pr_mono fun _ h => PairCover.of_witness h

end Quantum3SAT
