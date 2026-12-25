/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.SlotsEncode
public import Quantum3SAT.ProbBasic

/-!
# Counts for independent triples

Each unordered triple admits six orderings, even when different clauses
coincide as sets. Encode the resulting words using `card_marked_words_le`.
This counts incidences in a clause only once because each support has size
three and the three slots in that clause carry distinct labels.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {n j : ℕ} {I : Type}

namespace SlotOrder

/-- A slot of a triple ordered by a permutation. -/
noncomputable def entry (t : Triple n) (p : Equiv.Perm (Fin 3)) (l : Fin 3) : Fin n :=
  ((equivFinOfCardEq t.property).symm (p l)).val

theorem mem_iff (t : Triple n) (p : Equiv.Perm (Fin 3)) (v : Fin n) :
    v ∈ t.val ↔ ∃ l, entry t p l = v := by
  constructor
  · intro hv
    obtain ⟨l, hl⟩ := (p.trans (equivFinOfCardEq t.property).symm).surjective ⟨v, hv⟩
    exact ⟨l, congrArg Subtype.val hl⟩
  · rintro ⟨l, rfl⟩
    exact ((equivFinOfCardEq t.property).symm (p l)).property

theorem entry_injective (t : Triple n) : Function.Injective (entry t) := by
  intro p q h
  apply Equiv.ext
  intro l
  exact (equivFinOfCardEq t.property).symm.injective (Subtype.ext (congrFun h l))

variable [Fintype I] {T : Finset (Fin n)}

/-- The words whose unordered clauses realize all the requested high degrees. -/
abbrev Family (I : Type) [Fintype I] (T : Finset (Fin n)) :=
  {w : I → Triple n // T ⊆ heavy (fun i => (w i).val) univ}

noncomputable def word (b : Family I T × (I → Equiv.Perm (Fin 3))) (x : I × Fin 3) : Fin n :=
  entry (b.1.val x.1) (b.2 x.1) x.2

theorem word_injective : Function.Injective (word (I := I) (T := T)) := by
  rintro ⟨w, τ⟩ ⟨w', τ'⟩ h
  have he (i : I) : entry (w.val i) (τ i) = entry (w'.val i) (τ' i) := by
    funext l
    simpa only [word] using congrFun h (i,l)
  have hw : w = w' := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    ext v
    rw [mem_iff (w.val i) (τ i), mem_iff (w'.val i) (τ' i), he]
  subst w'
  have hp : τ = τ' := funext fun i => entry_injective (w.val i) (he i)
  rw [hp]

/-- For a requested vertex choose three different clauses containing it.
Choose one slot inside each of them. -/
theorem exists_occurrences (b : Family I T × (I → Equiv.Perm (Fin 3))) (v : T) :
    ∃ u : Fin 3 ↪ I × Fin 3, ∀ l, word b (u l) = v.val := by
  let A := univ.filter fun i => v.val ∈ (b.1.val i).val
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card A := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact (mem_filter.mp (b.1.property v.property)).2
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hpos (l : Fin 3) : ∃ p, word b ((idx l).val, p) = v.val :=
    by simpa only [word] using
      (mem_iff (b.1.val (idx l).val) (b.2 (idx l).val) v.val).mp (mem_filter.mp (idx l).property).2
  obtain ⟨pos, hpos⟩ := Classical.axiomOfChoice hpos
  exact ⟨⟨fun l => ((idx l).val, pos l),
    fun _ _ h => idx.injective (Subtype.ext (congrArg Prod.fst h))⟩, hpos⟩

end SlotOrder

variable [Fintype I] [DecidableEq I] {T : Finset (Fin n)}

/-- For fixed clause indices and fixed marked vertices, the two factors
`6^j` count orderings within clauses and within marking blocks respectively. -/
theorem card_heavy_fixed_le (hI : Fintype.card I = j) (hT : T.card + 1 = j) :
    Fintype.card (SlotOrder.Family I T) * 6 ^ j * 6 ^ j ≤ (3*j).factorial * n ^ 3 := by
  have hc := card_marked_words_le hI hT SlotOrder.word SlotOrder.word_injective
    SlotOrder.exists_occurrences
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, hI,
    show Nat.factorial 3 = 6 by decide] using hc

/-- Normalize the count by the size of the space of independent triples. -/
theorem pr_heavy_fixed_le (hn : 3 ≤ n) (hI : Fintype.card I = j) (hT : T.card + 1 = j) :
    pr (fun w : I → Triple n => T ⊆ heavy (fun i => (w i).val) univ) ≤
      ((3*j).factorial * (n:ℝ)^3) / (6^j * (n.descFactorial 3 : ℝ)^j) := by
  have hc := card_heavy_fixed_le hI hT
  rw [pr_eq_card, Fintype.card_fun, hI, triple_card,
    Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 3 = 6 by decide]
  have hpos := Nat.choose_pos hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  rw [mul_pow, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hc

end Quantum3SAT
