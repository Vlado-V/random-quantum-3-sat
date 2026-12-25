/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProductProofBasic
public import Quantum3SAT.Slices
public import Quantum3SAT.TransverseSDR

/-!
# Reducing the exact obstruction for triples to a cubic instance

For supports of size at most three, once all degree-one and degree-two sites
are eliminated, there are two possibilities. If at least two fewer sites than clauses
are used, removing one clause still leaves no SDR. Otherwise exclusion of the
exact obstruction forces at least as many heavy sites as clauses. Equality in
the incidence count then forces cubic regularity.
-/

@[expose] public section
namespace Quantum3SAT.ProductKernel
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V} {f : I → V → LocalVec}

/-- The remaining case of the induction before relabelling and removing
unused qubits. -/
def DenseTripleCase (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] {d : J → Finset V} {g : J → V → LocalVec},
    NoObstruction d → Transverse d g → (∀ j, (d j).card ≤ 3) →
    (∀ v, deg d univ v ≠ 1 ∧ deg d univ v ≠ 2) →
    Fintype.card J ≤ (heavy d univ).card → ProductSpanned d g

theorem spanned_of_dense_triples (hdense : DenseTripleCase V) (ho : NoObstruction e)
    (hf : Transverse e f) (har : ∀ i, (e i).card ≤ 3) : ProductSpanned e f := by
  generalize hn : size e = n
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    subst n
    rcases isEmpty_or_nonempty I with hI | hI
    · exact (unrestrained e (prodRows e f)).1
    obtain ⟨i⟩ := hI
    by_cases hi : e i = ∅
    · exact spanned_of_bot (bot_of_empty_clause i hi)
    have skip (v : V) (j k : I) (hu : ∀ t, v ∈ e t → t = j ∨ t = k) :
        ProductSpanned (skipSite e v j) (skipForms f j) := by
      let a := Function.Embedding.subtype (· ≠ j)
      have hd : ∀ t, skipSite e v j t ⊆ e (a t) := fun _ => erase_subset _ _
      exact ih _ (size_lt_of_drop j hd) (ho.skip v j k hu) (hf.subset_map a hd)
        (fun t => (card_le_card (hd t)).trans (har _)) rfl
    by_cases h₁ : ∃ v, deg e univ v = 1
    · obtain ⟨v, hv⟩ := h₁
      obtain ⟨j, hj, hu⟩ := one_clause v hv
      have hd : ∀ k, eraseSite e v k ⊆ e k := fun _ => erase_subset _ _
      have hp₀ := skip v j j (fun t ht => .inl (hu t ht))
      have he := ho.erase v (fun a b ha hb => (hu a ha).trans (hu b hb).symm)
      have hp₁ := ih _ (size_erase_lt v j hj) he (hf.shrink hd)
        (fun t => (card_le_card (hd t)).trans (har _)) rfl
      exact (product_one hf v j hj hu hp₀ hp₁).1
    by_cases h₂ : ∃ v, deg e univ v = 2
    · obtain ⟨v, hv⟩ := h₂
      obtain ⟨j, k, hjk, hj, hk, hu⟩ := two_clauses v hv
      exact (product_two hf v j k hjk hj hk hu (skip v j k hu)
        (skip v k j (fun t ht => (hu t ht).symm))).1
    have hd : ∀ v, deg e univ v ≠ 1 ∧ deg e univ v ≠ 2 :=
      fun v => ⟨fun h => h₁ ⟨v, h⟩, fun h => h₂ ⟨v, h⟩⟩
    by_cases hc : Fintype.card I ≤ (heavy e univ).card
    · exact hdense ho hf har hd hc
    have hcount : (heavy e univ).card + 2 ≤ Fintype.card I := by
      have hn := three_le_card i hi hd
      have hs := ho univ (by rw [card_univ]; omega) (fun w => (hd w).2)
      rw [card_univ] at hs
      omega
    let a := Function.Embedding.subtype (· ≠ i)
    have hn : ¬ SDR (e ∘ a) := no_sdr_sub_of_heavy_bound hcount hd i
    have hlt : size (e ∘ a) < size e := size_lt_of_drop i (fun _ => Subset.rfl)
    have hp := ih _ hlt (ho.comp a) (hf.comp a) (fun j => har (a j)) rfl
    have hz := Nat.eq_zero_of_not_pos fun h => hn (((hf.comp a).pos_iff_sdr hp).mp h)
    exact spanned_of_bot (bot_of_subfamily a (Submodule.finrank_eq_zero.mp hz))

end Quantum3SAT.ProductKernel
