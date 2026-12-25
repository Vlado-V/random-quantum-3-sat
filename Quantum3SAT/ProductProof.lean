/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProductProofBasic
public import Quantum3SAT.DimFormula
public import Quantum3SAT.Slices
public import Quantum3SAT.TransverseSDR

/-!
# The kernel of a transverse product instance

A degree-one or degree-two site gives complementary slices for the solution
space. The alternating formula satisfies the same recursion. When a nonempty
support is present but neither degree occurs, sparsity forces a Hall
obstruction that survives deletion of one clause. Induction shows that the
remaining clauses already have zero kernel.
-/

@[expose] public section
namespace Quantum3SAT
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {e : I → Finset V} {f : I → V → LocalVec}

namespace ProductKernel

private theorem combine {d d₀ d₁ : ℕ} {r r₀ r₁ : ℤ}
    (hd : 2 * d = d₀ + d₁) (hr : 2 * r = r₀ + r₁)
    (h₀ : (d₀ : ℤ) = r₀) (h₁ : (d₁ : ℤ) = r₁) : (d : ℤ) = r := by
  omega

private theorem zero_case (hf : Transverse e f) (h : solution e (prodRows e f) = ⊥) :
    ProductSpanned e f ∧ (prodDim e f : ℤ) = formula e := by
  have hp := spanned_of_bot h
  have hd : dim e (prodRows e f) = 0 := Submodule.finrank_eq_zero.mpr h
  have hn : ¬ SDR e := fun he => (Nat.ne_of_gt ((hf.pos_iff_sdr hp).mpr he)) hd
  exact ⟨hp, by rw [prodDim, hd, Nat.cast_zero, formula_zero_of_not_sdr hn]⟩

/-- Compute the dimension while propagating the product spanning property. -/
theorem spanned_formula (hs : AdmissibleBound e) (hf : Transverse e f) :
    ProductSpanned e f ∧ (prodDim e f : ℤ) = formula e := by
  generalize hn : size e = n
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    subst n
    rcases isEmpty_or_nonempty I with hI | hI
    · obtain ⟨hp, hd⟩ := unrestrained e (prodRows e f)
      exact ⟨hp, by rw [prodDim, hd, formula_empty]; norm_cast⟩
    obtain ⟨i⟩ := hI
    by_cases hi : e i = ∅
    · exact zero_case hf (bot_of_empty_clause i hi)
    have skip (v : V) (j k : I) (hu : ∀ t, v ∈ e t → t = j ∨ t = k) :
        ProductSpanned (skipSite e v j) (skipForms f j) ∧
        (prodDim (skipSite e v j) (skipForms f j) : ℤ) = formula (skipSite e v j) := by
      let a := Function.Embedding.subtype (· ≠ j)
      have hd : ∀ k, skipSite e v j k ⊆ e (a k) := fun _ => erase_subset _ _
      exact ih _ (size_lt_of_drop j hd) (hs.skip v j k hu) (hf.subset_map a hd) rfl
    by_cases h₁ : ∃ v, deg e univ v = 1
    · obtain ⟨v, hv⟩ := h₁
      obtain ⟨j, hj, hu⟩ := one_clause v hv
      have hd : ∀ k, eraseSite e v k ⊆ e k := fun _ => erase_subset _ _
      obtain ⟨hp₀, hr₀⟩ := skip v j j (fun t ht => .inl (hu t ht))
      have he := hs.erase v (fun a b ha hb => (hu a ha).trans (hu b hb).symm)
      obtain ⟨hp₁, hr₁⟩ := ih _ (size_erase_lt v j hj) he (hf.shrink hd) rfl
      obtain ⟨hp, hr⟩ := product_one hf v j hj hu hp₀ hp₁
      exact ⟨hp, combine hr (formula_one e v j hj hu) hr₀ hr₁⟩
    by_cases h₂ : ∃ v, deg e univ v = 2
    · obtain ⟨v, hv⟩ := h₂
      obtain ⟨j, k, hjk, hj, hk, hu⟩ := two_clauses v hv
      obtain ⟨hp₀, hr₀⟩ := skip v j k hu
      obtain ⟨hp₁, hr₁⟩ := skip v k j (fun t ht => (hu t ht).symm)
      obtain ⟨hp, hr⟩ := product_two hf v j k hjk hj hk hu hp₀ hp₁
      exact ⟨hp, combine hr (formula_two e v j k hjk hj hk hu) hr₀ hr₁⟩
    -- Deletion preserves a Hall obstruction when all used sites have degree at least three.
    let a := Function.Embedding.subtype (· ≠ i)
    have hn : ¬ SDR (e ∘ a) :=
      obstruction hs i hi (fun v => ⟨fun h => h₁ ⟨v, h⟩, fun h => h₂ ⟨v, h⟩⟩)
    have hlt : size (e ∘ a) < size e := size_lt_of_drop i (fun _ => Subset.rfl)
    obtain ⟨_, hd⟩ := ih _ hlt (hs.comp a) (hf.comp a) rfl
    rw [formula_zero_of_not_sdr hn] at hd
    have hz : dim (e ∘ a) (prodRows (e ∘ a) (f ∘ a)) = 0 := Int.ofNat_eq_zero.mp hd
    exact zero_case hf (bot_of_subfamily a (Submodule.finrank_eq_zero.mp hz))

end ProductKernel

/-- At qubit sites, subfamilies containing a degree-two vertex need no bound
on the number of heavy sites. -/
theorem product_kernel_of_admissible (hs : AdmissibleBound e) (hf : Transverse e f) :
    Spanned e (prodRows e f) ∧ (dim e (prodRows e f) : ℤ) = formula e ∧
      (0 < dim e (prodRows e f) ↔ SDR e) := by
  obtain ⟨hp, hd⟩ := ProductKernel.spanned_formula hs hf
  exact ⟨hp, hd, hf.pos_iff_sdr hp⟩

/-- For a sparse family, transverse product constraints have a kernel spanned
by products. Its dimension is the alternating sum, positive precisely when
the supports admit distinct representatives. -/
theorem product_kernel (hs : Sparse e) (hf : Transverse e f) :
    Spanned e (prodRows e f) ∧ (dim e (prodRows e f) : ℤ) = formula e ∧
      (0 < dim e (prodRows e f) ↔ SDR e) :=
  product_kernel_of_admissible hs.admissibleBound hf

end Quantum3SAT
