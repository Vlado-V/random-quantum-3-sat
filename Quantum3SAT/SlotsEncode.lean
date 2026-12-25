/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Counting words with repeated symbols

Represent each word by a permutation of its slots together with the final
block of letters left after marking a block of occurrences of each designated letter.
Permuting each marked group (including the residual group) freely supplies
the factor `(d!) ^ j` in the denominator of the bound.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {I V B : Type} [Fintype I] {T : Finset V} {j : ℕ}

/-- A prescribed number of occurrences of each marked letter can be arranged
in disjoint blocks. The remaining positions form the block indexed by `none`. -/
theorem exists_slot_equiv_of_width {d : ℕ} (hI : Fintype.card I = j) (hT : T.card + 1 = j)
    (y : I × Fin d → V)
    (hy : ∀ v : T, ∃ u : Fin d ↪ I × Fin d, ∀ l, y (u l) = v.val) :
    ∃ e : Option T × Fin d ≃ I × Fin d, ∀ (v : T) l, y (e (some v, l)) = v.val := by
  classical
  have hcard : Fintype.card (Option T × Fin d) = Fintype.card (I × Fin d) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_coe, hT, hI]
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice hy
  let f (x : Option T × Fin d) : I × Fin d :=
    x.1.elim (Fintype.equivOfCardEq hcard x) (fun v => u v x.2)
  let s : Set (Option T × Fin d) := {x | x.1 ≠ none}
  have hinj : Set.InjOn f s := by
    rintro ⟨_ | v, l⟩ hx ⟨_ | w, k⟩ hz h
    · exact (hx rfl).elim
    · exact (hx rfl).elim
    · exact (hz rfl).elim
    change u v l = u w k at h
    have hvw : v = w := Subtype.ext ((hu v l).symm.trans ((congrArg y h).trans (hu w k)))
    subst w
    rw [(u v).injective h]
  have hmaps : Set.MapsTo f s (↑(univ : Finset (I × Fin d)) : Set _) :=
    fun _ _ => mem_univ _
  rw [← card_univ] at hcard
  obtain ⟨e, he⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq hcard hmaps hinj
  refine ⟨e.trans (Equiv.subtypeUnivEquiv fun i => mem_univ i), fun v l => ?_⟩
  change y (e (some v, l)).val = _
  rw [he _ (show (some v, l) ∈ s from by simp [s])]
  exact hu v l

/-- The slot bound, before dividing by the number of possible words.
The hypothesis allows arbitrarily many occurrences beyond the chosen blocks. -/
theorem card_marked_words_le_of_width {d : ℕ} [Fintype V] [Fintype B]
    (hI : Fintype.card I = j) (hT : T.card + 1 = j)
    (y : B → I × Fin d → V) (hinj : Function.Injective y)
    (hy : ∀ b (v : T), ∃ u : Fin d ↪ I × Fin d, ∀ l, y b (u l) = v.val) :
    Fintype.card B * d.factorial ^ j ≤ (d*j).factorial * (Fintype.card V) ^ d := by
  classical
  obtain ⟨e, he⟩ := Classical.axiomOfChoice fun b => exists_slot_equiv_of_width hI hT (y b) (hy b)
  let perm (b : B) (τ : Option T → Equiv.Perm (Fin d)) :=
    (Equiv.prodCongrRight τ).trans (e b)
  let enc (p : B × (Option T → Equiv.Perm (Fin d))) :=
    (perm p.1 p.2, fun l : Fin d => y p.1 (perm p.1 p.2 (none, l)))
  have henc : Function.Injective enc := by
    rintro ⟨b, τ⟩ ⟨c, σ⟩ h
    have h₁ : perm b τ = perm c σ := congrArg Prod.fst h
    have h₂ : (fun l => y b (perm b τ (none,l))) = (fun l => y c (perm c σ (none,l))) :=
      congrArg Prod.snd h
    have hbc : b = c := by
      apply hinj
      funext z
      obtain ⟨⟨_ | v,l⟩, rfl⟩ := (perm b τ).surjective z
      · exact (congrFun h₂ l).trans (by rw [h₁])
      · exact (he b v (τ _ l)).trans ((he c v (σ _ l)).symm.trans (by
          change y c (perm c σ (some v,l)) = _
          rw [h₁]))
    subst c
    have hτσ : τ = σ := by
      funext v
      apply Equiv.ext
      intro l
      have heq : e b (v, τ v l) = e b (v, σ v l) :=
        congrArg (fun p : Option T × Fin d ≃ I × Fin d => p (v,l)) h₁
      exact congrArg Prod.snd ((e b).injective heq)
    rw [hτσ]
  have e₀ : Option T × Fin d ≃ I × Fin d := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, Fintype.card_coe, hT, hI])
  have hc := Fintype.card_le_of_injective enc henc
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_equiv e₀,
    Fintype.card_option, Fintype.card_coe, Fintype.card_fin, hT, Nat.mul_comm j d] using hc

/-- The case of triples. -/
theorem exists_slot_equiv (hI : Fintype.card I = j) (hT : T.card + 1 = j)
    (y : I × Fin 3 → V)
    (hy : ∀ v : T, ∃ u : Fin 3 ↪ I × Fin 3, ∀ l, y (u l) = v.val) :
    ∃ e : Option T × Fin 3 ≃ I × Fin 3, ∀ (v : T) l, y (e (some v, l)) = v.val :=
  exists_slot_equiv_of_width hI hT y hy

/-- In the case of triples, every block permits six permutations. -/
theorem card_marked_words_le [Fintype V] [Fintype B]
    (hI : Fintype.card I = j) (hT : T.card + 1 = j)
    (y : B → I × Fin 3 → V) (hinj : Function.Injective y)
    (hy : ∀ b (v : T), ∃ u : Fin 3 ↪ I × Fin 3, ∀ l, y b (u l) = v.val) :
    Fintype.card B * 6 ^ j ≤ (3*j).factorial * (Fintype.card V) ^ 3 := by
  simpa only [show Nat.factorial 3 = 6 by decide] using
    card_marked_words_le_of_width hI hT y hinj hy

end Quantum3SAT
