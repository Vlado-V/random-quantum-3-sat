/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.AllocDefs
public import Quantum3SAT.ProbBasic
public import Mathlib.Data.Fintype.Option

/-!
# A switching estimate for small Hall witnesses

We work directly with the uniform law conditioned on every bin having at
least two slots. To expose a new slot, prescribe its new bin arbitrarily.
When the old bin has load greater than two, move the slot. At load two,
exchange it with a slot in the prescribed bin. The inverse exchange takes
one of two slots in the old bin, so only three tags are needed in total.
Crucially, previous slots prescribed to land in a common set continue to do
so even when one of them is used in the exchange.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

variable {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]

namespace AllocSwitch

abbrev Core (A B : Type) [Fintype A] [DecidableEq B] :=
  {w : A → B // ∀ b, 2 ≤ allocLoad w b}

abbrev Hit (S : Finset A) (T : Finset B) :=
  {w : Core A B // ∀ i ∈ S, w.val i ∈ T}

theorem load_swap (w : A → B) (a y : A) (b : B) :
    allocLoad (w ∘ Equiv.swap a y) b = allocLoad w b := by
  unfold allocLoad
  conv_rhs => rw [← map_univ_equiv (Equiv.swap a y), filter_map, card_map]
  rfl

theorem load_update (w : Core A B) (a : A) (v : B)
    (h : 2 < allocLoad w.val (w.val a)) (b : B) :
    2 ≤ allocLoad (Function.update w.val a v) b := by
  have keep (i : A) (hi : i ≠ a) (he : w.val i = b) :
      i ∈ univ.filter fun j => Function.update w.val a v j = b := by
    rw [mem_filter, Function.update_of_ne hi]
    exact ⟨mem_univ _, he⟩
  by_cases he : w.val a = b
  · rw [he] at h
    let s := univ.filter fun i => w.val i = b
    have ha : a ∈ s := mem_filter.mpr ⟨mem_univ _, he⟩
    have hl : 2 ≤ (s.erase a).card := by
      rw [card_erase_of_mem ha]
      exact Nat.le_sub_one_of_lt h
    refine hl.trans (card_le_card ?_)
    intro i hi
    obtain ⟨hne, hmem⟩ := mem_erase.mp hi
    exact keep i hne (mem_filter.mp hmem).2
  · refine (w.property b).trans (card_le_card ?_)
    intro i hi
    have hi' := (mem_filter.mp hi).2
    exact keep i (fun e => he (e ▸ hi')) hi'

/-- The `none` tag denotes a move. A `some` tag records which of two
slots was exchanged. -/
noncomputable def undo (a : A) (u : B) (w : A → B) : Option (Fin 2) → A → B
  | none => Function.update w a u
  | some l =>
      if h : (univ.filter fun i => w i = u).card = 2 then
        w ∘ Equiv.swap a ((equivFinOfCardEq h).symm l).val
      else w

theorem undo_swap {w : A → B} {a : A} (y : A) (h : allocLoad w (w a) = 2) :
    ∃ l, undo a (w a) (w ∘ Equiv.swap a y) (some l) = w := by
  let w' := w ∘ Equiv.swap a y
  let s := univ.filter fun i => w' i = w a
  have hs : s.card = 2 := (load_swap w a y (w a)).trans h
  have hy : y ∈ s := by simp [s, w']
  refine ⟨equivFinOfCardEq hs ⟨y, hy⟩, ?_⟩
  change undo a (w a) w' _ = _
  rw [undo, dite_eq_left hs, Equiv.symm_apply_apply]
  funext i
  simp [w']

variable {S : Finset A} {T : Finset B} {a : A}

/-- The old bin, a tag and the new assignment recover the old assignment.
The new bin is read directly from the exposed slot. -/
theorem exists_code (ha : a ∉ S) (p : Hit (insert a S) T × B) :
    ∃ q : Hit S T × Option (Fin 2) × T,
      (undo a q.2.2.val q.1.val.val q.2.1, q.1.val.val a) = (p.1.val.val, p.2) := by
  obtain ⟨⟨w, hw⟩, v⟩ := p
  have hau := hw a (mem_insert_self _ _)
  have hS (i) (hi : i ∈ S) := hw i (mem_insert_of_mem hi)
  rcases (w.property (w.val a)).eq_or_lt with h | h
  · obtain ⟨y, hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (w.property v))
    have hyv : w.val y = v := (mem_filter.mp hy).2
    let w' : Core A B := ⟨w.val ∘ Equiv.swap a y, fun b => by
      rw [load_swap]
      exact w.property b⟩
    have h' (i) (hi : i ∈ S) : w'.val i ∈ T := by
      change w.val (Equiv.swap a y i) ∈ T
      by_cases e : i = y
      · rw [e, Equiv.swap_apply_right]
        exact hau
      rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hi ha) e]
      exact hS i hi
    obtain ⟨l, hl⟩ := undo_swap y h.symm
    refine ⟨(⟨w', h'⟩, some l, ⟨w.val a, hau⟩), Prod.ext hl ?_⟩
    change w.val (Equiv.swap a y a) = v
    rw [Equiv.swap_apply_left, hyv]
  · let w' : Core A B := ⟨Function.update w.val a v, load_update w a v h⟩
    have h' (i) (hi : i ∈ S) : w'.val i ∈ T := by
      change Function.update w.val a v i ∈ T
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      exact hS i hi
    refine ⟨(⟨w', h'⟩, none, ⟨w.val a, hau⟩), ?_⟩
    simp [undo, w']

variable [Fintype B]

theorem card_step (ha : a ∉ S) (T : Finset B) :
    Fintype.card (Hit (insert a S) T) * Fintype.card B ≤
      Fintype.card (Hit S T) * (3 * T.card) := by
  obtain ⟨code, hcode⟩ := Classical.axiomOfChoice (exists_code (T := T) ha)
  have hinj : Function.Injective code := by
    intro p r he
    have h := hcode p
    rw [he, hcode r] at h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h.symm
    exact Prod.ext (Subtype.ext (Subtype.ext h₁)) h₂
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe,
    show 2 + 1 = 3 by decide] using Fintype.card_le_of_injective code hinj

theorem pr_step (ha : a ∉ S) (T : Finset B) :
    pr (fun w : Core A B => ∀ i ∈ insert a S, w.val i ∈ T) ≤
      (3 * (T.card:ℝ) / Fintype.card B) * pr (fun w : Core A B => ∀ i ∈ S, w.val i ∈ T) := by
  rcases isEmpty_or_nonempty B with hB | hB
  · have hz : pr (fun w : Core A B => ∀ i ∈ insert a S, w.val i ∈ T) = 0 :=
      (pr_eq_zero_iff _).mpr (fun w _ => isEmptyElim (w.val a))
    rw [hz]
    exact mul_nonneg (by positivity) (pr_nonneg _)
  rw [pr_eq_card, pr_eq_card, ← mul_div_assoc, mul_comm (3 * _ / _), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card B : ℝ))]
  exact_mod_cast card_step ha T

end AllocSwitch

/-- In a uniform allocation with all loads at least two, the probability
that every slot of `S` lands in `T` is bounded by a product. -/
theorem alloc_switch [Fintype B] (S : Finset A) (T : Finset B) :
    pr (fun w : {w : A → B // ∀ b, 2 ≤ allocLoad w b} => ∀ i ∈ S, w.val i ∈ T) ≤
      (3 * (T.card:ℝ) / Fintype.card B)^S.card := by
  induction S using Finset.induction with
  | empty =>
    rw [card_empty, pow_zero]
    exact pr_le_one _
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha, pow_succ']
    exact (AllocSwitch.pr_step ha T).trans (mul_le_mul_of_nonneg_left ih (by positivity))

end Quantum3SAT
