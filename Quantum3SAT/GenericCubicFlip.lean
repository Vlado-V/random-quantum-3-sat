/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.GenericCubicDefs

/-!
# Connectivity by flips at vertices of indegree zero

A set of vertices is left free to change. All other choices have been fixed
and stay within the fixed set. Each free vertex must eventually reach that
set. Under the no-trap condition, the value of any flip-invariant function
is determined by the fixed choices alone.
-/
@[expose] public section
open Finset
namespace Quantum3SAT
namespace Cubic
variable {I : Type} {out : I → Bit → I} {a b : Word I} {M : Finset I}

/-- No nonempty subset of the free vertices is closed under the chosen arrows. -/
def Drains (out : I → Bit → I) (a : Word I) (M : Finset I) : Prop :=
  ∀ T ⊆ M, T.Nonempty → ∃ i ∈ T, out i (a i) ∉ T

theorem Drains.mono {N : Finset I} (h : Drains out a M) (hN : N ⊆ M) :
    Drains out a N :=
  fun T hT => h T (hT.trans hN)

variable [DecidableEq I]

/-- Change an arrow so that it leaves the free set. -/
theorem Drains.redirect (h : Drains out a M) {w : I} {d : Bit} (hd : out w d ∉ M) :
    Drains out (Function.update a w d) M := by
  intro T hT hn
  by_cases hw : w ∈ T
  · exact ⟨w, hw, by rw [Function.update_self]; exact fun h => hd (hT h)⟩
  · obtain ⟨i, hi, he⟩ := h T hT hn
    exact ⟨i, hi, by rwa [Function.update_of_ne (ne_of_mem_of_not_mem hi hw)]⟩

/-- When both exits of `v` lead to the fixed set, route every other free
vertex to that set without passing through `v`. At each step an exit must
exist, or the remaining free vertices form a forbidden trap. -/
private theorem clear (h : NoTrap out) {v : I} (hv : v ∈ M)
    (he : ∀ d, out v d ∉ M) (ha : ∀ i ∉ M, out i (a i) ∉ M) :
    ∃ c : Word I, (∀ i ∉ M, c i = a i) ∧ Drains out c M ∧ ∀ i, out i (c i) ≠ v := by
  induction M using Finset.strongInductionOn generalizing a with
  | _ M ih =>
    by_cases hex : ∃ w ∈ M, w ≠ v ∧ ∃ d, out w d ∉ M
    · obtain ⟨w, hw, hwv, d, hd⟩ := hex
      let a' := Function.update a w d
      have ha' : ∀ i ∉ M.erase w, out i (a' i) ∉ M.erase w := by
        intro i hi ho
        by_cases hiw : i = w
        · subst i
          rw [show a' w = d from Function.update_self ..] at ho
          exact hd (mem_erase.mp ho).2
        · rw [show a' i = a i from Function.update_of_ne hiw ..] at ho
          exact ha i (fun h => hi (mem_erase.mpr ⟨hiw, h⟩)) (mem_erase.mp ho).2
      obtain ⟨c, hc, hdr, hcv⟩ := ih (M.erase w) (erase_ssubset hw)
        (mem_erase.mpr ⟨hwv.symm, hv⟩) (fun d ho => he d (mem_erase.mp ho).2) ha'
      refine ⟨c, ?_, ?_, hcv⟩
      · intro i hi
        rw [hc i (fun h => hi (mem_erase.mp h).2)]
        exact Function.update_of_ne (ne_of_mem_of_not_mem hw hi).symm ..
      · intro T hT hn
        by_cases hwt : w ∈ T
        · refine ⟨w, hwt, ?_⟩
          rw [hc w (notMem_erase _ _), show a' w = d from Function.update_self ..]
          exact fun ho => hd (hT ho)
        · exact hdr T (fun i hi => mem_erase.mpr ⟨ne_of_mem_of_not_mem hi hwt, hT hi⟩) hn
    · have only : ∀ u ∈ M, u = v := h M v hv
        (fun u hu huv d => by_contra fun hd => hex ⟨u, hu, huv, d, hd⟩)
        he (fun i hi => ⟨a i, ha i hi⟩)
      have exits : ∀ i, out i (a i) ∉ M := by
        intro i
        by_cases hi : i ∈ M
        · rw [only i hi]
          exact he _
        · exact ha i hi
      refine ⟨a, fun _ _ => rfl, ?_, fun i e => exits i (e.symm ▸ hv)⟩
      rintro T hT ⟨i, hi⟩
      exact ⟨i, hi, fun ho => exits i (hT ho)⟩

/-- Two choices draining to the same fixed part on which they agree give equal
values. If they exit at different vertices, combine the exits and freeze one
of them on each side. If they exit at a common vertex by different arrows,
clear its incoming edges and flip it. -/
theorem determined {ψ : Vec I} (h : NoTrap out) (hψ : FlipInvariant out ψ)
    (h₀ : ∀ i ∉ M, out i (a i) ∉ M) (hag : ∀ i ∉ M, a i = b i)
    (ha : Drains out a M) (hb : Drains out b M) : ψ a = ψ b := by
  induction M using Finset.strongInductionOn generalizing a b with
  | _ M ih =>
    by_cases hn : M.Nonempty
    swap
    · exact congrArg ψ (funext fun i => hag i (fun hi => hn ⟨i, hi⟩))
    have freeze {x y : Word I} {v : I} (hv : v ∈ M)
        (hx : ∀ i ∉ M, out i (x i) ∉ M) (hxy : ∀ i ∉ M, x i = y i)
        (hdx : Drains out x M) (hdy : Drains out y M)
        (he : out v (x v) ∉ M) (hxv : x v = y v) : ψ x = ψ y := by
      refine ih (M.erase v) (erase_ssubset hv) ?_ ?_
        (hdx.mono (erase_subset _ _)) (hdy.mono (erase_subset _ _))
      · intro i hi ho
        by_cases hiv : i = v
        · subst i
          exact he (mem_erase.mp ho).2
        · exact hx i (fun h => hi (mem_erase.mpr ⟨hiv, h⟩)) (mem_erase.mp ho).2
      · intro i hi
        by_cases hiv : i = v
        · exact hiv.symm ▸ hxv
        · exact hxy i (fun h => hi (mem_erase.mpr ⟨hiv, h⟩))
    have h₁ : ∀ i ∉ M, out i (b i) ∉ M := fun i hi => by rw [← hag i hi]; exact h₀ i hi
    obtain ⟨v, hv, hev⟩ := ha M Subset.rfl hn
    obtain ⟨w, hw, hew⟩ := hb M Subset.rfl hn
    by_cases hvw : v = w
    · subst w
      by_cases hab : a v = b v
      · exact freeze hv h₀ hag ha hb hev hab
      have hexit : ∀ d, out v d ∉ M := by
        intro d
        have : d = a v ∨ d = b v := by unfold Bit at *; omega
        rcases this with rfl | rfl
        · exact hev
        · exact hew
      obtain ⟨c, hc, hd, hclear⟩ := clear h hv hexit h₀
      have outside : ∀ d : Bit, ∀ i ∉ M, a i = (Function.update c v d) i := by
        intro d i hi
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hv hi).symm, hc i hi]
      refine (freeze hv h₀ (outside (a v)) ha (hd.redirect hev) hev
        (by symm; exact Function.update_self ..)).trans ?_
      refine Eq.trans ?_ (freeze hv h₁ (fun i hi => (hag i hi).symm.trans (outside (b v) i hi))
        hb (hd.redirect hew) hew (by symm; exact Function.update_self ..)).symm
      refine hψ _ _ v ?_ ?_
      · intro i
        by_cases hiv : i = v
        · subst i
          rw [Function.update_self]
          exact fun e => hev (e.symm ▸ hv)
        · rw [Function.update_of_ne hiv]
          exact hclear i
      · intro i hiv
        rw [Function.update_of_ne hiv, Function.update_of_ne hiv]
    · let c := Function.update a w (b w)
      have hac : ∀ i ∉ M, a i = c i := fun i hi =>
        (Function.update_of_ne (ne_of_mem_of_not_mem hw hi).symm ..).symm
      have hbc : ∀ i ∉ M, b i = c i := fun i hi => (hag i hi).symm.trans (hac i hi)
      have hc : Drains out c M := ha.redirect hew
      exact (freeze hv h₀ hac ha hc hev (Function.update_of_ne hvw ..).symm).trans
        (freeze hw h₁ hbc hb hc hew (by symm; exact Function.update_self ..)).symm

end Cubic
end Quantum3SAT
