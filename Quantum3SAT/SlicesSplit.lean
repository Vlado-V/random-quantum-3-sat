/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.SlicesCut
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Dual local frames and direct sums of solution spaces -/
@[expose] public section
noncomputable section
open Finset Function Module
open scoped Classical BigOperators
namespace Quantum3SAT.Slices
variable {V I : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {f : I → V → LocalVec}
  {E : Finset V} {g : V → LocalVec} {v : V} {ψ : Vec V}


variable {u w a b : LocalVec} {P S T : Plane V}

/-- Two local tests and their dual extension columns. -/
structure Dual (u w a b : LocalVec) : Prop where
  ua : pairing u a = 1
  ub : pairing u b = 0
  wa : pairing w a = 0
  wb : pairing w b = 1
  expand : ∀ (z : LocalVec) (c : Bit), a c * pairing u z + b c * pairing w z = z c

/-- Invert the local matrix, using the same determinant as in transversality. -/
theorem exists_dual (h : u 0 * w 1 - u 1 * w 0 ≠ 0) : ∃ a b, Dual u w a b := by
  let D := u 0 * w 1 - u 1 * w 0
  let a : LocalVec := fun c => if c = 0 then w 1 / D else -w 0 / D
  let b : LocalVec := fun c => if c = 0 then -u 1 / D else u 0 / D
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pairing, a, ↓reduceIte, one_ne_zero, ← mul_div_assoc, ← add_div,
      div_eq_iff h, D]
    ring
  · simp [pairing, b]
    ring
  · simp [pairing, a]
    ring
  · simp only [pairing, b, ↓reduceIte, one_ne_zero, ← mul_div_assoc, ← add_div,
      div_eq_iff h, D]
    ring
  · intro z c
    have hc := (show ∀ t : Bit, t = 0 ∨ t = 1 by decide) c
    rcases hc with rfl | rfl <;>
      simp only [pairing, a, b, ↓reduceIte, one_ne_zero, div_mul_eq_mul_div,
        ← add_div, D, div_eq_iff h] <;> ring

/-- For a single incidence, complete its nonzero row by a coordinate row. -/
theorem complete_dual (hw : w ≠ 0) : ∃ u a b, Dual u w a b := by
  by_cases h : w 1 = 0
  · have h₀ : w 0 ≠ 0 := by
      intro h'
      apply hw
      funext c
      have hc := (show ∀ t : Bit, t = 0 ∨ t = 1 by decide) c
      rcases hc with rfl | rfl
      · exact h'
      · exact h
    refine ⟨fun c => if c = 0 then 0 else 1, exists_dual ?_⟩
    simp [h₀]
  · exact ⟨coord, exists_dual (by simp [coord, h])⟩

omit [Fintype V] in
theorem Dual.reconstruct (hd : Dual u w a b) (v : V) (ψ : Vec V) :
    put v a (cut v u ψ) + put v b (cut v w ψ) = ψ := by
  funext x
  have hr := hd.expand (fun c => ψ (update x v c)) (x v)
  rw [update_eq_self] at hr
  simpa only [Pi.add_apply, put_apply, cut_apply, Fin.sum_univ_two, pairing] using hr

/-- Mutually compatible extraction and extension maps. The smaller problem still
lives on the same variables, so the extension map only uses its constant slices. -/
structure Link (P S : Plane V) (v : V) (u a : LocalVec) : Prop where
  cut_mem : ∀ ⦃ψ : Vec V⦄, ψ ∈ P → cut v u ψ ∈ S
  put_mem : ∀ ⦃ψ : Vec V⦄, ψ ∈ S → ψ ∈ flat v → put v a ψ ∈ P

/-- Solution spaces split as a direct sum of two reduced spaces. -/
def splitEquiv (hd : Dual u w a b) (hs : Link P S v u a) (ht : Link P T v w b) :
    P ≃ₗ[ℂ] (S ⊓ flat v : Plane V) × (T ⊓ flat v : Plane V) where
  toFun ψ := (⟨cut v u ψ, hs.cut_mem ψ.2, cut_flat _ _ _⟩,
    ⟨cut v w ψ, ht.cut_mem ψ.2, cut_flat _ _ _⟩)
  invFun p := ⟨put v a p.1 + put v b p.2, P.add_mem
    (hs.put_mem p.1.2.1 p.1.2.2) (ht.put_mem p.2.2.1 p.2.2.2)⟩
  left_inv ψ := Subtype.ext (hd.reconstruct v ψ)
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      change cut v u (put v a p.1 + put v b p.2) = p.1
      rw [map_add, cut_put _ _ p.1.2.2, cut_put _ _ p.2.2.2, hd.ua, hd.ub,
        one_smul, zero_smul, add_zero]
    · apply Subtype.ext
      change cut v w (put v a p.1 + put v b p.2) = p.2
      rw [map_add, cut_put _ _ p.1.2.2, cut_put _ _ p.2.2.2, hd.wa, hd.wb,
        zero_smul, one_smul, zero_add]
  map_add' ψ φ := Prod.ext (Subtype.ext (map_add (cut v u) ψ.val φ.val))
    (Subtype.ext (map_add (cut v w) ψ.val φ.val))
  map_smul' z ψ := Prod.ext (Subtype.ext (map_smul (cut v u) z ψ.val))
    (Subtype.ext (map_smul (cut v w) z ψ.val))

theorem split_rank (hd : Dual u w a b) (hs : Link P S v u a) (ht : Link P T v w b) :
    finrank ℂ P = finrank ℂ (S ⊓ flat v : Plane V) + finrank ℂ (T ⊓ flat v : Plane V) := by
  rw [(splitEquiv hd hs ht).finrank_eq, Module.finrank_prod]

/-- A site absent from all constraints allows arbitrary local maps. -/
def FreeSite (S : Plane V) (v : V) : Prop := ∀ u a, Link S S v u a

/-- Counting both coordinate slices accounts for the factor two caused by keeping
the original ambient space on each smaller problem. -/
theorem FreeSite.rank_double (hf : FreeSite S v) (hd : Dual u w a b) :
    finrank ℂ S = 2 * finrank ℂ (S ⊓ flat v : Plane V) := by
  rw [two_mul]
  exact split_rank hd (hf u a) (hf w b)

/-- Pure tensors belonging to a subspace generate a possibly smaller subspace. -/
def pureSpan (P : Plane V) : Plane V :=
  Submodule.span ℂ {ψ | ψ ∈ P ∧ ∃ z, pureState z = ψ}

/-- Apply the coordinate projection before adjoining the local factor. This lets
us use a spanning family on all of `S`, even when its members are not constant at `v`. -/
theorem Link.lift_span (hs : Link P S v u a) (hf : FreeSite S v) (he : S = pureSpan S)
    (hψ : ψ ∈ S) (hc : ψ ∈ flat v) : put v a ψ ∈ pureSpan P := by
  let L := (put v a).comp (cut v coord)
  have hle : pureSpan S ≤ (pureSpan P).comap L := by
    apply Submodule.span_le.mpr
    rintro φ ⟨hφ, z, rfl⟩
    change put v a (cut v coord (pureState z)) ∈ pureSpan P
    refine Submodule.subset_span ⟨?_, _, (put_sample_pure v a z).symm⟩
    exact hs.put_mem ((hf coord a).cut_mem hφ) (cut_flat _ _ _)
  have h := hle (show ψ ∈ pureSpan S from he ▸ hψ)
  change put v a (cut v coord ψ) ∈ pureSpan P at h
  rwa [sample_flat hc] at h

theorem split_space (hd : Dual u w a b) (hs : Link P S v u a) (ht : Link P T v w b)
    (hfs : FreeSite S v) (hft : FreeSite T v) (hes : S = pureSpan S) (het : T = pureSpan T) :
    P = pureSpan P ∧ 2 * finrank ℂ P = finrank ℂ S + finrank ℂ T := by
  constructor
  · apply le_antisymm
    · intro ψ hψ
      rw [← hd.reconstruct v ψ]
      exact (pureSpan P).add_mem
        (hs.lift_span hfs hes (hs.cut_mem hψ) (cut_flat _ _ _))
        (ht.lift_span hft het (ht.cut_mem hψ) (cut_flat _ _ _))
    · exact Submodule.span_le.mpr fun _ h => h.1
  · rw [split_rank hd hs ht, mul_add, ← hfs.rank_double hd, ← hft.rank_double hd]

end Quantum3SAT.Slices
end
