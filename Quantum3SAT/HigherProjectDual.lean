/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.HigherProjectBasic

/-! # Splitting a coefficient space along one flag

A vector dual to one active incidence separates the corresponding kernel from
a complementary line. Both summands respect every incidence condition already
present. The line satisfies all other incidence conditions at the same site.
-/
@[expose] public section
open Finset
namespace Quantum3SAT.LocalDim
variable {I V : Type} {q : V → ℕ} [Fintype V] [DecidableEq I] [DecidableEq V]
    {f : I → Factors q} {D L : Finset (I × V)}

private noncomputable def evaluateForm {d : ℕ} (g : Fin d → ℂ) :
    (Fin d → ℂ) →ₗ[ℂ] ℂ where
  toFun := pair g
  map_add' x y := by simp [pair, mul_add, sum_add_distrib]
  map_smul' c x := by simp [pair, mul_sum, mul_left_comm]

/-- Separate the flagged kernel using a local vector dual to the active form. -/
theorem project_of_dual {a : I} {v : V} (u : Fin (q v) → ℂ) (hu : pair (f a v) u = 1)
    (hd : ∀ b, (b,v) ∈ D ∪ L → b ≠ a → pair (f b v) u = 0) :
    ∃ P : Vec q →ₗ[ℂ] Vec q,
      (∀ T ⊆ L, ∀ x ∈ W f (D ∪ T), P x ∈ W f (insert (a,v) (D ∪ T))) ∧
      (∀ T ⊆ L, (a,v) ∈ T → ∀ x ∈ W f (D ∪ T), P x = x) ∧
      ∀ j ∈ L, j ≠ (a,v) → j.2 = v →
        ∀ T ⊆ L, ∀ x ∈ W f (D ∪ T), x - P x ∈ W f (insert j (D ∪ T)) := by
  let R := (evaluateForm (f a v)).smulRight u
  let A : Module.End ℂ (Fin (q v) → ℂ) := LinearMap.id - R
  have hR (b : I) (z : Fin (q v) → ℂ) :
      pair (f b v) (R z) = pair (f a v) z * pair (f b v) u :=
    map_smul (evaluateForm (f b v)) (pair (f a v) z) u
  have hA (b : I) (z : Fin (q v) → ℂ) :
      pair (f b v) (A z) = pair (f b v) z - pair (f b v) (R z) :=
    map_sub (evaluateForm (f b v)) z (R z)
  refine ⟨siteOp q v A, ?_, ?_, ?_⟩
  · intro T hT x hx
    refine siteOp_mem_W v A ?_ ?_ x hx
    · intro t ht htv
      exact (mem_insert.mp ht).resolve_left fun he => htv (congrArg Prod.snd he)
    · intro z hz b hb
      rw [hA, hR]
      by_cases hba : b = a
      · rw [hba, hu, mul_one, sub_self]
      have hb' := (mem_insert.mp hb).resolve_left fun h => hba (congrArg Prod.fst h)
      rw [hd b ((union_subset_union (Subset.refl _) hT) hb') hba, mul_zero, sub_zero, hz b hb']
  · intro T _ hi x hx
    refine siteOp_fix_W v A ?_ x hx
    intro z hz
    change z - pair (f a v) z • u = z
    rw [hz a (mem_union_right _ hi), zero_smul, sub_zero]
  · rintro ⟨b,w⟩ hb hne hv T hT x hx
    change w = v at hv
    subst w
    have hdiff : x - siteOp q v A x = siteOp q v R x := by
      rw [show A = LinearMap.id - R from rfl, siteOp_sub, siteOp_id, LinearMap.sub_apply,
        LinearMap.id_apply, sub_sub_cancel]
    rw [hdiff]
    refine siteOp_mem_W v R ?_ ?_ x hx
    · intro t ht htv
      exact (mem_insert.mp ht).resolve_left fun he => htv (congrArg Prod.snd he)
    · intro z hz c hc
      rw [hR]
      by_cases hca : c = a
      · subst c
        have ha := (mem_insert.mp hc).resolve_left (Ne.symm hne)
        rw [hz a ha, zero_mul]
      · have hc' : (c,v) ∈ D ∪ L := by
          rcases mem_insert.mp hc with h | h
          · rw [h]
            exact mem_union_right _ hb
          · exact (union_subset_union (Subset.refl _) hT) h
        rw [hd c hc' hca, mul_zero]

end Quantum3SAT.LocalDim
