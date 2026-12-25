/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.GenericFanWitness
public import Quantum3SAT.GenericProductTransfer
public import Quantum3SAT.FanGeneric
public import Quantum3SAT.FanFailureDefs
public import Quantum3SAT.SlicesSplit

/-!
# The precise defect on the five-site fan

There are twelve independent ordinary tests. A thirteenth linear equation
holds on all the pure solutions and separates them from the full kernel.
Nineteen independent products continue from a transverse specialization,
so the defect is exactly one in each coefficient model.
-/
@[expose] public section
open Finset Filter Topology Module MvPolynomial
namespace Quantum3SAT.Flower

private theorem dim_upper : pDim edge ≤ 20 := by
  obtain ⟨f, hf⟩ := specialization
  let c := prodRows edge f
  let A := Matrix.of (ordinary c)
  have hi : LinearIndependent ℂ A.row := (linearIndependent_option.mp hf).1
  have hl : solution edge c ≤ LinearMap.ker A.mulVecLin := by
    intro ψ hψ
    rw [LinearMap.mem_ker]
    exact funext fun t => (mem_solution.mp hψ) t.1 (padded t.2.1)
  have he : A.rank + finrank ℂ (LinearMap.ker A.mulVecLin) = finrank ℂ (Word Site → ℂ) :=
    A.mulVecLin.finrank_range_add_finrank_ker
  have hr : Fintype.card Test = 12 := by decide +kernel
  have hn : Fintype.card (Word Site) = 32 := by decide +kernel
  rw [hi.rank_matrix, hr, finrank_pi, hn] at he
  have hk : finrank ℂ (LinearMap.ker A.mulVecLin) ≤ 20 := by omega
  exact (pDim_le edge f).trans ((Submodule.finrank_mono hl).trans hk)

private theorem lower_near :
    ∃ f : Fin 3 → Site → LocalVec, ∀ᶠ c in 𝓝 (prodRows edge f),
      HasPureFamily Products.Label edge (rows edge c) := by
  obtain ⟨f, z, ht, hz, hi⟩ := Products.lower_witness
  exact ⟨f, HasPureFamily.nearby hi fun j => exists_solution_branch ht (hz j)⟩

private theorem pin_down {c : Fin 3 → Vec Site}
    (hl : HasPureFamily Products.Label edge c) (hn : ¬ Spanned edge c)
    (hu : dim edge c ≤ 20) :
    dim edge c = 20 ∧ finrank ℂ (Slices.pureSpan (solution edge c)) = 19 := by
  obtain ⟨z, hz, hi⟩ := hl
  have hle : Submodule.span ℂ (Set.range fun j => pureState (z j)) ≤
      Slices.pureSpan (solution edge c) := by
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨hz j, z j, rfl⟩
  have hlo := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hi, Products.card_label] at hlo
  have hlt : Slices.pureSpan (solution edge c) < solution edge c :=
    lt_of_le_of_ne (Submodule.span_le.mpr fun _ h => h.1) (fun he => hn he.symm)
  have hd : finrank ℂ (Slices.pureSpan (solution edge c)) < dim edge c :=
    Submodule.finrank_lt_finrank_of_lt hlt
  omega

private theorem combine {A : Type} (c : (A → ℂ) → Fin 3 → Vec Site)
    (hl : Generically (fun x => HasPureFamily Products.Label edge (c x)))
    (hn : Generically (fun x => ¬ Spanned edge (c x)))
    (hu : Generically (fun x => dim edge (c x) ≤ 20)) :
    Generically (fun x =>
      dim edge (c x) = 20 ∧ finrank ℂ (Slices.pureSpan (solution edge (c x))) = 19) :=
  (hl.and (hn.and hu)).mono fun _ h => pin_down h.1 h.2.1 h.2.2

/-- The generic dimensions of the kernel and the span of its pure states
on the five sites of a fan. -/
theorem generic_dimensions (M : ClauseModel) :
    Generically (fun x =>
      let c := M.constraints edge x
      dim edge c = 20 ∧ finrank ℂ (Slices.pureSpan (solution edge c)) = 19) := by
  obtain ⟨f, h⟩ := lower_near
  cases M with
  | general =>
    obtain ⟨P, hp, hl⟩ := HasPureFamily.polynomial h
    obtain ⟨Q, hq, hn⟩ := generic_failure
    obtain ⟨R, hr, hu⟩ := gDim_polynomial edge
    exact combine (ClauseModel.general.constraints edge)
      ⟨P, hp, fun x hx => hl (Function.curry x) hx⟩
      ⟨Q, hq, fun x hx => hn (Function.curry x) hx⟩
      ⟨R, hr, fun x hx => (hu (Function.curry x) hx).le.trans
        ((gDim_le_pDim edge).trans dim_upper)⟩
  | product =>
    obtain ⟨P, hp, hl⟩ := HasPureFamily.product_polynomial h
    obtain ⟨Q, hq, hn⟩ := product_failure
    obtain ⟨R, hr, hu⟩ := pDim_polynomial edge
    exact combine (ClauseModel.product.constraints edge)
      ⟨P, hp, fun x hx => hl (fun i v b => x (i, v, b)) hx⟩
      ⟨Q, hq, fun x hx => hn (fun i v b => x (i, v, b)) hx⟩
      ⟨R, hr, fun x hx => (hu (fun i v b => x (i, v, b)) hx).le.trans dim_upper⟩

/-- Both row models have the same twenty-dimensional minimum. -/
theorem edge_dims : gDim edge = 20 ∧ pDim edge = 20 := by
  obtain ⟨R, hr, hmin⟩ := gDim_polynomial edge
  have h : Generically (fun x =>
      dim edge (ClauseModel.general.constraints edge x) = gDim edge) :=
    ⟨R, hr, fun x hx => hmin (Function.curry x) hx⟩
  obtain ⟨_, he, hd, _⟩ := (h.and (generic_dimensions .general)).exists_point
  have hg := he.symm.trans hd
  exact ⟨hg, le_antisymm dim_upper (hg.ge.trans (gDim_le_pDim edge))⟩

end Quantum3SAT.Flower
