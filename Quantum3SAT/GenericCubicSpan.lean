/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.GenericCubicCycles
public import Mathlib.Data.Finset.Max

/-!
# Spanning the space of flip-invariant functions by products

The indicator of containing a specified collection of cycles is a product
across sites. Subtracting its multiple eliminates a minimal nonzero cycle
class. No term below that class can be introduced.
-/
@[expose] public section
open Finset
open scoped Classical BigOperators
namespace Quantum3SAT
namespace Cubic
variable {I : Type} [Fintype I] [DecidableEq I]
  {out : I → Bit → I} {a b : Word I} {ψ : Vec I}

noncomputable def indicator (out : I → Bit → I) (a : Word I) : Vec I :=
  fun b => if Extends out a b then 1 else 0

theorem indicator_pure (out : I → Bit → I) (a : Word I) :
    ∃ z, pureState z = indicator out a := by
  let z : I → LocalVec := fun i d => if i ∈ cycles out a → d = a i then 1 else 0
  refine ⟨z, ?_⟩
  funext b
  rw [indicator, pureState]
  by_cases h : Extends out a b
  · rw [ite_eq_left h]
    exact prod_eq_one fun i _ => ite_eq_left (h i)
  · rw [ite_eq_right h]
    unfold Extends at h
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    exact prod_eq_zero (mem_univ i) (ite_eq_right fun e => hn (e hi))

/-- A vertex on a prescribed cycle has an incoming edge, so a legal flip
can neither break nor create membership in the indicated family. -/
theorem indicator_invariant (hn : ∀ i d, out i d ≠ i) (a : Word I) :
    FlipInvariant out (indicator out a) := by
  intro b c v hv hbc
  have step {x y : Word I} (hx : Extends out a x) (hxy : ∀ i, i ≠ v → x i = y i)
      (hbx : ∀ i, i ≠ v → b i = x i) : Extends out a y := by
    intro i hi
    have hiv : i ≠ v := by
      rintro rfl
      obtain ⟨u, hu, e⟩ := mem_image.mp
        (show i ∈ (cycles out a).image _ from (cycles_image (out := out) (a := a)).symm ▸ hi)
      have hui : u ≠ i := by rintro rfl; exact hn u _ e
      exact hv u (by rw [hbx u hui, hx u hu]; exact e)
    exact (hxy i hiv).symm.trans (hx i hi)
  have he : Extends out a b ↔ Extends out a c :=
    ⟨fun h => step h hbc (fun _ _ => rfl), fun h => step h (fun i hi => (hbc i hi).symm) hbc⟩
  simp only [indicator, he]

/-- Upward closure of the nonzero cycle classes. -/
private noncomputable def remaining (out : I → Bit → I) (ψ : Vec I) : Finset (Word I) :=
  univ.filter fun b => ∃ a, ψ a ≠ 0 ∧ Extends out a b

private theorem mem_remaining :
    b ∈ remaining out ψ ↔ ∃ a, ψ a ≠ 0 ∧ Extends out a b := by
  simp [remaining]

/-- Eliminate one nonzero cycle class, taking a minimal one first. -/
private theorem eliminate (ht : NoTrap out) (hψ : FlipInvariant out ψ) (hn : ψ ≠ 0) :
    ∃ a, remaining out (ψ - ψ a • indicator out a) ⊂ remaining out ψ := by
  let T := univ.filter fun a => ψ a ≠ 0
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hn
  obtain ⟨a, ha, hmin⟩ := exists_min_image T (fun b => (cycles out b).card)
    ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  have hna := (mem_filter.mp ha).2
  let φ := ψ - ψ a • indicator out a
  have split (b : Word I) (hb : φ b ≠ 0) : ψ b ≠ 0 ∨ Extends out a b := by
    by_contra! h
    exact hb (by simp [φ, indicator, h.1, h.2])
  refine ⟨a, ?_, ?_⟩
  · intro c hc
    obtain ⟨b, hb, hbc⟩ := mem_remaining.mp hc
    apply mem_remaining.mpr
    rcases split b hb with hb' | hab
    · exact ⟨b, hb', hbc⟩
    · exact ⟨a, hna, hab.trans hbc⟩
  · intro h
    obtain ⟨b, hb, hba⟩ := mem_remaining.mp (h (mem_remaining.mpr ⟨a, hna, .refl out a⟩))
    have hab : Extends out a b :=
      (split b hb).elim
        (fun hb' => hba.reverse (hmin b (mem_filter.mpr ⟨mem_univ _, hb'⟩))) id
    exact hb (by simp [indicator, hab, hba.equal hab ht hψ])

/-- Every invariant function is a linear combination of invariant products. -/
theorem span_invariant (ht : NoTrap out) (hn : ∀ i d, out i d ≠ i)
    (hψ : FlipInvariant out ψ) :
    ψ ∈ Submodule.span ℂ {ξ | FlipInvariant out ξ ∧ ∃ z, pureState z = ξ} := by
  generalize he : remaining out ψ = S
  induction S using Finset.strongInductionOn generalizing ψ with
  | _ S ih =>
    subst S
    by_cases hz : ψ = 0
    · exact hz.symm ▸ Submodule.zero_mem _
    obtain ⟨a, ha⟩ := eliminate ht hψ hz
    have hi := indicator_invariant hn a
    have hφ : FlipInvariant out (ψ - ψ a • indicator out a) := by
      intro b c v hv hbc
      simp only [Pi.sub_apply, Pi.smul_apply, hψ b c v hv hbc, hi b c v hv hbc]
    have hm := ih _ ha hφ rfl
    rw [← sub_add_cancel ψ (ψ a • indicator out a)]
    exact Submodule.add_mem _ hm (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨hi, indicator_pure out a⟩))

end Cubic
end Quantum3SAT
