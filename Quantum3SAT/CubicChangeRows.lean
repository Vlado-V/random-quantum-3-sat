/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.CubicChangeTests
public import Quantum3SAT.GenericCubicDefs

/-! # Cubic clauses as differences of two coefficients

At each vertex, the two new covectors have difference equal to the matched
clause factor. When no selected edge points into this vertex, the remaining
factors on its clause are fixed up to nonzero scalars.
-/

@[expose] public section
open Finset Function
namespace Quantum3SAT.CubicChange

variable {I : Type} [DecidableEq I] {e : I → Finset I} {out : I → Bit → I}
    {f : I → I → LocalVec} {u : I → Bit → LocalVec}

private theorem flip_iff (h : Compatible e out) (η : Vec I) :
    FlipInvariant out η ↔ ∀ (i : I) (a : Word I), (∀ v, out v (a v) ≠ i) →
      η (update a i 0) = η (update a i 1) := by
  constructor
  · intro hη i a ha
    apply hη _ _ i
    · intro v
      by_cases hv : v = i
      · subst v
        exact h.2.1 i _
      · rw [update_of_ne hv]
        exact ha v
    · intro v hv
      rw [update_of_ne hv, update_of_ne hv]
  · intro hη a b i ha hab
    have hk : ∀ k : Bit, η (update a i k) = η (update a i 1) := by
      rw [Fin.forall_fin_two]
      exact ⟨hη i a ha, rfl⟩
    have he := (hk (a i)).trans (hk (b i)).symm
    rwa [update_eq_self, update_eq_iff.mpr ⟨rfl, hab⟩] at he

/-- The exterior word can be prescribed arbitrarily. Alter the choices inside
the clause so that they avoid the matched vertex. -/
private theorem avoid (h : Compatible e out) (i : I) (a : Word I) :
    ∃ b : Word I, (∀ v, out v (b v) ≠ i) ∧ ∀ v ∉ e i, b v = a v := by
  have hex (v : I) : ∃ j, out v j ≠ i ∧ (v ∉ e i → j = a v) := by
    by_cases hv : out v (a v) = i
    · have hmem : v ∈ e i := (h.2.2 i v).mpr (.inr ⟨a v, hv⟩)
      by_cases h₀ : out v 0 = i
      · exact ⟨1, fun h₁ => one_ne_zero (h.1 v (h₁.trans h₀.symm)),
          fun hn => (hn hmem).elim⟩
      · exact ⟨0, h₀, fun hn => (hn hmem).elim⟩
    · exact ⟨a v, hv, fun _ => rfl⟩
  choose b hb using hex
  exact ⟨b, fun v => (hb v).1, fun v => (hb v).2⟩

private theorem scale (h : Compatible e out)
    (hs : ∀ v b, ∃ c : ℂ, c ≠ 0 ∧ u v b = c • f (out v (1 - b)) v)
    {i : I} {a : Word I} (ha : ∀ v, out v (a v) ≠ i) (v : I) :
    ∃ c : ℂ, c ≠ 0 ∧ (v ≠ i → u v (a v) = c • test (e i) (f i) u a v) := by
  by_cases hv : v ∈ e i
  · rcases (h.2.2 i v).mp hv with hi | ⟨b, hb⟩
    · exact ⟨1, one_ne_zero, fun hn => (hn hi.symm).elim⟩
    have hother : 1 - a v = b := by
      have hne : a v ≠ b := fun he => ha v ((congrArg (out v) he).trans hb)
      have : ∀ j k : Bit, j ≠ k → 1 - j = k := by decide
      exact this _ _ hne
    obtain ⟨c, hc, he⟩ := hs v (a v)
    rw [hother, hb] at he
    exact ⟨c, hc, fun _ => by rw [test, ite_eq_left hv, he]⟩
  · exact ⟨1, one_ne_zero, fun _ => by rw [test, ite_eq_right hv, one_smul]⟩

variable [Fintype I] {T : Vec I ≃ₗ[ℂ] Vec I}

private theorem extract (u : I → Bit → LocalVec) (a x : Word I) (i : I) (b : Bit) :
    (∏ v, u v (update a i b v) (x v)) =
      u i b (x i) * ∏ v ∈ univ.erase i, u v (a v) (x v) := by
  rw [← mul_prod_erase _ _ (mem_univ i), update_self]
  congr 1
  exact prod_congr rfl fun v hv => by rw [update_of_ne (mem_erase.mp hv).1]

private theorem factor (h : Compatible e out)
    (hd : ∀ v, u v 0 - u v 1 = f v v)
    (hs : ∀ v b, ∃ c : ℂ, c ≠ 0 ∧ u v b = c • f (out v (1 - b)) v)
    {i : I} {a : Word I} (ha : ∀ v, out v (a v) ≠ i) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ x : Word I,
      (∏ v, u v (update a i 0 v) (x v)) - (∏ v, u v (update a i 1 v) (x v)) =
        C * pureState (test (e i) (f i) u a) x := by
  choose c hc using scale h hs ha
  let g := test (e i) (f i) u a
  refine ⟨∏ v ∈ univ.erase i, c v, prod_ne_zero_iff.mpr fun v _ => (hc v).1, ?_⟩
  intro x
  have hprod : (∏ v ∈ univ.erase i, u v (a v) (x v)) =
      (∏ v ∈ univ.erase i, c v) * ∏ v ∈ univ.erase i, g v (x v) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro v hv
    exact congrFun ((hc v).2 (mem_erase.mp hv).1) (x v)
  have he : u i 0 (x i) - u i 1 (x i) = g i (x i) := by
    have hi : i ∈ e i := (h.2.2 i i).mpr (.inl rfl)
    rw [← Pi.sub_apply, hd, show g i = f i i from ite_eq_left hi]
  rw [extract, extract, ← sub_mul, he, hprod, mul_left_comm]
  exact congrArg ((∏ v ∈ univ.erase i, c v) * ·)
    (mul_prod_erase _ (fun v => g v (x v)) (mem_univ i))

private theorem flip_test (h : Compatible e out)
    (hd : ∀ v, u v 0 - u v 1 = f v v)
    (hs : ∀ v b, ∃ c : ℂ, c ≠ 0 ∧ u v b = c • f (out v (1 - b)) v)
    (ht : ∀ ψ a, T ψ a = ∑ x, (∏ v, u v (a v) (x v)) * ψ x)
    (ψ : Vec I) {i : I} {a : Word I} (ha : ∀ v, out v (a v) ≠ i) :
    T ψ (update a i 0) = T ψ (update a i 1) ↔
      ∑ x, pureState (test (e i) (f i) u a) x * ψ x = 0 := by
  obtain ⟨C, hc, hC⟩ := factor h hd hs ha
  rw [← sub_eq_zero, ht, ht, ← sum_sub_distrib]
  simp_rw [← sub_mul, hC, mul_assoc]
  rw [← mul_sum, mul_eq_zero_iff_left hc]

theorem mem_iff (h : Compatible e out)
    (hd : ∀ v, u v 0 - u v 1 = f v v)
    (hs : ∀ v b, ∃ c : ℂ, c ≠ 0 ∧ u v b = c • f (out v (1 - b)) v)
    (hu : ∀ v, u v 0 0 * u v 1 1 - u v 0 1 * u v 1 0 ≠ 0)
    (ht : ∀ ψ a, T ψ a = ∑ x, (∏ v, u v (a v) (x v)) * ψ x)
    (ψ : Vec I) : ψ ∈ solution e (prodRows e f) ↔ FlipInvariant out (T ψ) := by
  rw [Slices.mem_product, flip_iff h]
  constructor
  · intro hψ i a ha
    exact (flip_test h hd hs ht ψ ha).mpr ((tests_iff hu).mp (hψ i) a)
  · intro hψ i
    apply (tests_iff hu).mpr
    intro a
    obtain ⟨b, hb, he⟩ := avoid h i a
    have heq : test (e i) (f i) u a = test (e i) (f i) u b := by
      funext v
      by_cases hv : v ∈ e i
      · simp [test, hv]
      · simp [test, hv, he v hv]
    rw [heq]
    exact (flip_test h hd hs ht ψ hb).mp (hψ i b hb)

end Quantum3SAT.CubicChange
