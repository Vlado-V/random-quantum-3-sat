/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProductProofAdmissible
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Boundary cases and the induction parameter for product constraints

The two kinds of deletion act on different index sets. Counting the clauses
plus the sites actually used gives a parameter that strictly decreases for
each deletion, even if the other sites are kept as free qubits.
-/

@[expose] public section
open Finset
namespace Quantum3SAT.ProductKernel

variable {I V : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {f : I → V → LocalVec} {c : I → Vec V}

/-- A state on qubits is a linear combination of products in the computational basis. -/
theorem spanned_of_top (h : solution e c = ⊤) : Spanned e c := by
  let b : Word V → V → LocalVec := fun x v a => if a = x v then 1 else 0
  have heq (ψ : Vec V) : ψ = ∑ x, ψ x • pureState (b x) := by
    funext y
    simp only [Vec, Finset.sum_apply]
    rw [sum_eq_single y]
    · simp [pureState, b]
    · intro x _ hxy
      obtain ⟨v, hv⟩ := Function.ne_iff.mp (Ne.symm hxy)
      have hz : pureState (b x) y = 0 :=
        prod_eq_zero (mem_univ v) (by simp [b, hv])
      simp [hz]
    · simp
  unfold Spanned
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ hψ => hψ.1)
  intro ψ _
  rw [heq ψ]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨by rw [h]; exact Submodule.mem_top, b x, rfl⟩)

theorem spanned_of_bot (h : solution e c = ⊥) : Spanned e c :=
  le_antisymm (h.trans_le bot_le) (Submodule.span_le.mpr fun _ hψ => hψ.1)

theorem unrestrained [IsEmpty I] (e : I → Finset V) (c : I → Vec V) :
    Spanned e c ∧ dim e c = 2 ^ Fintype.card V := by
  have ht : solution e c = ⊤ := by
    apply top_unique
    intro ψ _
    exact mem_solution.mpr (fun i => isEmptyElim i)
  refine ⟨spanned_of_top ht, ?_⟩
  rw [dim, ht, finrank_top, Module.finrank_pi, Fintype.card_fun, Fintype.card_fin]

/-- On an empty support, the tensor product row is the scalar one.
Each of its lifts therefore extracts one coordinate of the state. -/
theorem bot_of_empty_clause (i : I) (h : e i = ∅) :
    solution e (prodRows e f) = ⊥ := by
  apply bot_unique
  intro ψ hψ
  change ψ = 0
  funext y
  have heq := mem_solution.mp hψ i y
  rw [sum_eq_single y] at heq
  · simpa [lifted, prodRows, prodRow, h] using heq
  · intro x _ hxy
    have hne : ¬ ∀ v ∉ e i, x v = y v := by
      intro hx
      exact hxy (funext (fun v => hx v (by simp [h])))
    simp [lifted, hne]
  · simp

theorem bot_of_subfamily {J : Type} (a : J → I)
    (h : solution (e ∘ a) (c ∘ a) = ⊥) : solution e c = ⊥ := by
  apply bot_unique
  refine le_trans ?_ h.le
  intro ψ hψ
  exact mem_solution.mpr fun j => mem_solution.mp hψ (a j)

section
omit [Fintype V]
variable [Fintype I]

/-- Number of clauses plus number of distinct used sites. -/
def size (e : I → Finset V) : ℕ := Fintype.card I + (univ.biUnion e).card

theorem size_lt_of_drop [DecidableEq I] (i : I)
    {d : {j : I // j ≠ i} → Finset V} (hd : ∀ j, d j ⊆ e j.val) :
    size d < size e := by
  apply Nat.add_lt_add_of_lt_of_le (Fintype.card_subtype_lt (x := i) (by simp))
  apply card_le_card
  intro v hv
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨j.val, mem_univ _, hd j hj⟩

theorem size_erase_lt (v : V) (i : I) (hi : v ∈ e i) :
    size (eraseSite e v) < size e := by
  apply Nat.add_lt_add_left
  apply card_lt_card
  refine ssubset_def.mpr ⟨biUnion_mono (fun _ _ => erase_subset _ _), ?_⟩
  intro h
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp (h (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩))
  exact (mem_erase.mp hj).1 rfl

theorem one_clause (v : V) (h : deg e univ v = 1) :
    ∃ i, v ∈ e i ∧ ∀ j, v ∈ e j → j = i := by
  obtain ⟨i, hi⟩ := card_eq_one.mp h
  have hiff (j : I) : v ∈ e j ↔ j = i := by
    simpa using Finset.ext_iff.mp hi j
  exact ⟨i, (hiff i).mpr rfl, fun j => (hiff j).mp⟩

theorem two_clauses [DecidableEq I] (v : V) (h : deg e univ v = 2) :
    ∃ i j, i ≠ j ∧ v ∈ e i ∧ v ∈ e j ∧ ∀ k, v ∈ e k → k = i ∨ k = j := by
  obtain ⟨i, j, hij, hi⟩ := card_eq_two.mp h
  have hiff (k : I) : v ∈ e k ↔ k = i ∨ k = j := by
    simpa using Finset.ext_iff.mp hi k
  exact ⟨i, j, hij, (hiff i).mpr (.inl rfl), (hiff j).mpr (.inr rfl), fun k => (hiff k).mp⟩

end

omit [Fintype V] in
theorem three_le_card [Fintype I] (i : I) (hi : e i ≠ ∅)
    (h : ∀ v, deg e univ v ≠ 1 ∧ deg e univ v ≠ 2) :
    3 ≤ Fintype.card I := by
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hi
  have hp : 0 < deg e univ v :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hl : deg e univ v ≤ Fintype.card I := card_le_univ _
  obtain ⟨h₁, h₂⟩ := h v
  omega

/-- When low-degree sites are absent and there is at least one incidence,
any single clause can be dropped while keeping a Hall obstruction. -/
theorem obstruction [Fintype I] (hs : AdmissibleBound e) (i : I) (hi : e i ≠ ∅)
    (h : ∀ v, deg e univ v ≠ 1 ∧ deg e univ v ≠ 2) :
    ¬ SDR (fun j : {j : I // j ≠ i} => e j.val) := by
  have hc := three_le_card i hi h
  apply no_sdr_sub_of_heavy_bound _ h i
  simpa only [card_univ] using hs univ (by rw [card_univ]; omega) (fun w => (h w).2)

end Quantum3SAT.ProductKernel
