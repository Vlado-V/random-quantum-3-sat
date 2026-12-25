/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model

/-! # Padding a smaller qubit space and taking a coordinate slice -/
@[expose] public section
noncomputable section
open Finset Function
open scoped Classical BigOperators
namespace Quantum3SAT.FanLift

variable {I U V : Type}

/-- Pad a word with zeros away from the embedded sites. -/
def pad (b : U ↪ V) : Word U ↪ Word V where
  toFun x := extend b x (fun _ => 0)
  inj' := by
    intro x y h
    funext u
    have hu := congrFun h (b u)
    simpa only [b.injective.extend_apply] using hu

@[simp] theorem pad_on (b : U ↪ V) (x : Word U) (u : U) :
    pad b x (b u) = x u := b.injective.extend_apply x (fun _ => 0) u

theorem pad_off (b : U ↪ V) (x : Word U) {v : V} (hv : v ∉ Set.range b) :
    pad b x v = 0 := extend_apply' x (fun _ => 0) v hv

/-- Take the slice with all unused sites set to zero. -/
def restrict (b : U ↪ V) : Vec V →ₗ[ℂ] Vec U where
  toFun ψ x := ψ (pad b x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Place a vector on the zero slice, with zero amplitudes on all other slices. -/
def insertVec (b : U ↪ V) (ψ : Vec U) : Vec V := extend (pad b) ψ (fun _ => 0)

theorem insert_on (b : U ↪ V) (ψ : Vec U) (x : Word U) :
    insertVec b ψ (pad b x) = ψ x := (pad b).injective.extend_apply _ _ _

theorem insert_off (b : U ↪ V) (ψ : Vec U) {x : Word V} (hx : x ∉ Set.range (pad b)) :
    insertVec b ψ x = 0 := extend_apply' _ _ _ hx

theorem restrict_insert (b : U ↪ V) (ψ : Vec U) : restrict b (insertVec b ψ) = ψ :=
  funext (insert_on b ψ)

/-- The lifted row forces agreement away from its support and hence on unused sites. -/
theorem in_slice (b : U ↪ V) (E : Finset U) (x : Word U) (y : Word V)
    (h : ∀ v ∉ E.map b, y v = pad b x v) : y ∈ Set.range (pad b) := by
  refine ⟨y ∘ b, ?_⟩
  funext v
  by_cases hv : v ∈ Set.range b
  · obtain ⟨u, rfl⟩ := hv
    exact pad_on _ _ _
  · have hE : v ∉ E.map b := by
      intro hm
      obtain ⟨u, _, hu⟩ := mem_map.mp hm
      exact hv ⟨u, hu⟩
    rw [h v hE, pad_off _ _ hv, pad_off _ _ hv]

variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

theorem lifted_pad (b : U ↪ V) (E : Finset U) (c : Vec V) (q : Vec U)
    (hc : ∀ x, c (pad b x) = q x) (y x : Word U) :
    lifted (E.map b) c (pad b y) (pad b x) = lifted E q y x := by
  have h : (∀ v ∉ E.map b, pad b x v = pad b y v) ↔ (∀ u ∉ E, x u = y u) := by
    constructor
    · intro h u hu
      simpa only [pad_on] using h (b u) (by rwa [mem_map'])
    · intro h v hv
      by_cases hv' : v ∈ Set.range b
      · obtain ⟨u, rfl⟩ := hv'
        rw [mem_map'] at hv
        rw [pad_on, pad_on, h u hv]
      · rw [pad_off _ _ hv', pad_off _ _ hv']
  simp only [lifted, h, hc]


variable {e : I → Finset V} {d : I → Finset U} {c : I → Vec V} {q : I → Vec U}

/-- Restricting a solution to zero on the unused sites gives a solution of the
smaller system. No assumption is needed about coefficients off the zero slice. -/
theorem restrict_mem (b : U ↪ V) (he : ∀ i, e i = (d i).map b)
    (hc : ∀ i x, c i (pad b x) = q i x) {ψ : Vec V} (hψ : ψ ∈ solution e c) :
    restrict b ψ ∈ solution d q := by
  intro i y
  rw [← mem_solution.mp hψ i (pad b y), he i]
  apply Fintype.sum_of_injective (pad b) (pad b).injective
  · intro x hx
    rw [lifted, ite_eq_right (fun h => hx (in_slice b (d i) y x h)), zero_mul]
  · intro x
    rw [lifted_pad b (d i) _ _ (hc i)]
    rfl

/-- Every small solution extends to a large one supported on the zero slice. -/
theorem insert_mem (b : U ↪ V) (he : ∀ i, e i = (d i).map b)
    (hc : ∀ i x, c i (pad b x) = q i x) {ψ : Vec U} (hψ : ψ ∈ solution d q) :
    insertVec b ψ ∈ solution e c := by
  intro i y
  rw [he i]
  by_cases hy : y ∈ Set.range (pad b)
  · obtain ⟨z,rfl⟩ := hy
    rw [← mem_solution.mp hψ i z]
    symm
    apply Fintype.sum_of_injective (pad b) (pad b).injective
    · intro x hx
      rw [insert_off _ _ hx, mul_zero]
    · intro x
      rw [lifted_pad b (d i) _ _ (hc i), insert_on]
  · apply sum_eq_zero
    intro x _
    by_cases hx : x ∈ Set.range (pad b)
    · obtain ⟨z,rfl⟩ := hx
      rw [lifted, ite_eq_right (fun h => hy (in_slice b (d i) z y
        (fun v hv => (h v hv).symm))), zero_mul]
    · rw [insert_off _ _ hx, mul_zero]

omit [DecidableEq U] in
/-- When restricting a pure tensor, the omitted factors contribute a scalar. -/
theorem restrict_pure (b : U ↪ V) (z : V → LocalVec) :
    restrict b (pureState z) = (∏ v ∈ (univ.map b)ᶜ, z v 0) • pureState (z ∘ b) := by
  funext x
  change ∏ v, z v (pad b x v) =
    (∏ v ∈ (univ.map b)ᶜ, z v 0) * ∏ u, z (b u) (x u)
  rw [← prod_mul_prod_compl (univ.map b), prod_map, mul_comm]
  simp only [pad_on]
  congr 1
  apply prod_congr rfl
  intro v hv
  have h : v ∉ Set.range b := by
    rintro ⟨u,rfl⟩
    exact mem_compl.mp hv ((mem_map' b).mpr (mem_univ _))
  rw [pad_off b x h]

/-- Product spanning descends along the coordinate slice. Thus failure on a
subinstance supported on a few sites persists in the full ambient space. -/
theorem spanned (b : U ↪ V) (he : ∀ i, e i = (d i).map b)
    (hc : ∀ i x, c i (pad b x) = q i x) (hs : Spanned e c) : Spanned d q := by
  let P := Submodule.span ℂ {ψ | ψ ∈ solution d q ∧ ∃ z, pureState z = ψ}
  have hle : solution e c ≤ P.comap (restrict b) := by
    rw [show solution e c = _ from hs]
    apply Submodule.span_le.mpr
    rintro φ ⟨hφ, z, rfl⟩
    have hm := restrict_mem b he hc hφ
    change restrict b (pureState z) ∈ P
    rw [restrict_pure]
    rw [restrict_pure] at hm
    let t := ∏ v ∈ (univ.map b)ᶜ, z v 0
    by_cases ht : t = 0
    · rw [show (∏ v ∈ (univ.map b)ᶜ, z v 0) = 0 from ht, zero_smul]
      exact P.zero_mem
    · apply P.smul_mem
      exact Submodule.subset_span ⟨((solution d q).smul_mem_iff ht).mp hm, z ∘ b, rfl⟩
  change solution d q = P
  apply le_antisymm
  · intro ψ hψ
    have hm := hle (insert_mem b he hc hψ)
    rwa [Submodule.mem_comap, restrict_insert] at hm
  · exact Submodule.span_le.mpr fun _ h => h.1

omit [Fintype U] [Fintype V] in
/-- Setting sites outside the support to zero commutes with zero padding. -/
theorem localize_pad (b : U ↪ V) (E : Finset U) (c : Vec V) (x : Word U) :
    localize (E.map b) c (pad b x) = localize E (c ∘ pad b) x := by
  unfold localize
  rw [comp_apply]
  apply congrArg c
  funext v
  by_cases hv : v ∈ Set.range b
  · obtain ⟨u, rfl⟩ := hv
    simp only [pad_on, mem_map']
  · rw [pad_off _ _ hv, pad_off _ _ hv, ite_self]

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem prodRow_pad (b : U ↪ V) (E : Finset U) (f : V → LocalVec) (x : Word U) :
    prodRow (E.map b) f (pad b x) = prodRow E (f ∘ b) x := by
  simp only [prodRow, prod_map, pad_on, comp_apply]

end Quantum3SAT.FanLift
end
