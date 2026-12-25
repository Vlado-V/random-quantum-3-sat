/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CoeffSplit
public import Quantum3SAT.XorDefs

/-!
# Two-color allocations with even first load

Separate the selected slots from the remaining slots. For a fixed bin we may
choose its two fibers independently. Removing those slots and the bin leaves
the same problem, while the bin itself must have even first load and total
load at least two.
-/

@[expose] public section
open Finset
namespace Quantum3SAT

/-- Number of assignments of `m` selected and `n` other labelled slots to `r`
bins with the two local load conditions. -/
def xorEnum : ℕ → ℕ → ℕ → ℕ
  | 0, m, n => 0^m * 0^n
  | r+1, m, n => ∑ a ∈ range (m+1), ∑ b ∈ range (n+1),
      m.choose a * (n.choose b * if Even a ∧ 2 ≤ a+b then xorEnum r (m-a) (n-b) else 0)

namespace XorEnum

open AllocEnum

private abbrev Words (A B V : Type) [Fintype A] [Fintype B] [DecidableEq V] :=
  {w : (A → V) × (B → V) // ∀ v, Even (allocLoad w.1 v) ∧
    2 ≤ allocLoad w.1 v + allocLoad w.2 v}

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V]
    [DecidableEq A] [DecidableEq B] [DecidableEq V]

private def fibers (v : V) (w : Words A B V) : Finset A × Finset B :=
  (fiber w.val.1 v, fiber w.val.2 v)

private theorem card_fibers (v : V) (S : Finset A) (T : Finset B) :
    Fintype.card {w : Words A B V // fibers v w = (S, T)} =
      if Even S.card ∧ 2 ≤ S.card + T.card then
        Fintype.card (Words ↥(Sᶜ) ↥(Tᶜ) {u : V // u ≠ v}) else 0 := by
  split
  next hST =>
    let g (w : Words ↥(Sᶜ) ↥(Tᶜ) {u : V // u ≠ v}) : {w : Words A B V // fibers v w = (S, T)} :=
      ⟨⟨(extend S v w.val.1, extend T v w.val.2), by
        intro u
        by_cases hu : u = v
        · subst u
          change Even (fiber (extend S v w.val.1) v).card ∧
            2 ≤ (fiber (extend S v w.val.1) v).card + (fiber (extend T v w.val.2) v).card
          rwa [fiber_extend, fiber_extend]
        · have h := w.property ⟨u, hu⟩
          rw [← load_extend, ← load_extend] at h
          exact h⟩, Prod.ext (fiber_extend S v w.val.1) (fiber_extend T v w.val.2)⟩
    symm
    refine Fintype.card_of_bijective (f := g) ⟨?_, ?_⟩
    · intro w w' h
      have he : (extend S v w.val.1, extend T v w.val.2) =
          (extend S v w'.val.1, extend T v w'.val.2) :=
        congrArg (fun y : {w : Words A B V // fibers v w = (S, T)} => y.val.val) h
      obtain ⟨hA, hB⟩ := Prod.mk.inj he
      refine Subtype.ext (Prod.ext ?_ ?_)
      · funext a
        apply Subtype.ext
        rw [← extend_apply, ← extend_apply, hA]
      · funext b
        apply Subtype.ext
        rw [← extend_apply, ← extend_apply, hB]
    · intro w
      obtain ⟨x, hx⟩ := exists_extend S v w.val.val.1 (congrArg Prod.fst w.property)
      obtain ⟨y, hy⟩ := exists_extend T v w.val.val.2 (congrArg Prod.snd w.property)
      have h (u : {u : V // u ≠ v}) :
          Even (allocLoad x u) ∧ 2 ≤ allocLoad x u + allocLoad y u := by
        rw [← load_extend, ← load_extend, hx, hy]
        exact w.val.property _
      exact ⟨⟨(x, y), h⟩, Subtype.ext (Subtype.ext (Prod.ext hx hy))⟩
  next hST =>
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨?_⟩
    rintro ⟨w, hw⟩
    apply hST
    rw [← (show fiber w.val.1 v = S from congrArg Prod.fst hw),
      ← (show fiber w.val.2 v = T from congrArg Prod.snd hw)]
    exact w.property v

private theorem sum_by_loads (A B : Type) [Fintype A] [Fintype B] (f : ℕ → ℕ → ℕ) :
    (∑ p ∈ (univ : Finset A).powerset ×ˢ (univ : Finset B).powerset, f p.1.card p.2.card) =
    ∑ a ∈ range (Fintype.card A+1), ∑ b ∈ range (Fintype.card B+1),
      (Fintype.card A).choose a * ((Fintype.card B).choose b * f a b) := by
  rw [sum_product, sum_powerset, card_univ]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_powersetCard a _ (fun j => ∑ T ∈ (univ : Finset B).powerset, f j T.card),
    card_univ, smul_eq_mul, sum_powerset, card_univ, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_powersetCard b _ (f a), card_univ, smul_eq_mul]

/-- Count by independently choosing the two labelled fibers of a fixed bin. -/
theorem card_eq (A B V : Type) [Fintype A] [Fintype B] [Fintype V]
    [DecidableEq A] [DecidableEq B] [DecidableEq V] :
    Fintype.card {w : (A → V) × (B → V) //
      ∀ v, Even (allocLoad w.1 v) ∧ 2 ≤ allocLoad w.1 v + allocLoad w.2 v} =
      xorEnum (Fintype.card V) (Fintype.card A) (Fintype.card B) := by
  generalize hr : Fintype.card V = r
  induction r generalizing A B V with
  | zero =>
    let _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hr
    rw [Fintype.card_subtype]
    simp [xorEnum]
  | succ r ih =>
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    have hr' : Fintype.card {u : V // u ≠ v} = r := by
      rw [Fintype.card_subtype, filter_ne', card_erase_of_mem (mem_univ v), card_univ, hr,
        Nat.succ_sub_one]
    let f (a b : ℕ) := if Even a ∧ 2 ≤ a+b then
      xorEnum r (Fintype.card A-a) (Fintype.card B-b) else 0
    let sets := (univ : Finset A).powerset ×ˢ (univ : Finset B).powerset
    have hs (p : Finset A × Finset B) :
        Fintype.card {w : Words A B V // fibers v w = p} = f p.1.card p.2.card := by
      rcases p with ⟨S,T⟩
      rw [card_fibers, ih ↥(Sᶜ) ↥(Tᶜ) _ hr', Fintype.card_coe, Fintype.card_coe,
        card_compl, card_compl]
    calc
      Fintype.card (Words A B V) =
          ∑ p ∈ sets, Fintype.card {w : Words A B V // fibers v w = p} := by
        rw [← card_univ]
        simp_rw [Fintype.card_subtype (fun w : Words A B V => fibers v w = _)]
        exact card_eq_sum_card_fiberwise (f := fibers v)
          fun _ _ => mem_product.mpr ⟨mem_powerset.mpr (subset_univ _),
            mem_powerset.mpr (subset_univ _)⟩
      _ = ∑ p ∈ sets, f p.1.card p.2.card := sum_congr rfl fun p _ => hs p
      _ = _ := by rw [xorEnum]; exact sum_by_loads A B f

end XorEnum
end Quantum3SAT
