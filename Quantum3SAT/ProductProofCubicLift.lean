/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Model

/-!
# Transport of product spanning along an embedding of sites

An injection of sites renames the active tensor factors and may add isolated
qubits. We split the computational basis into the active and complementary
coordinates, check the constraints separately on each slice, and tensor
back by the coordinate basis of the complementary factors.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Quantum3SAT
namespace ProductLift

variable {I J V : Type} (a : I ↪ V)

/-- Complement of the embedded set of sites. -/
abbrev Away := {v : V // v ∉ Set.range a}

def sites : I ⊕ Away a ≃ V :=
  ((Equiv.ofInjective a a.injective).sumCongr (Equiv.refl (Away a))).trans
    (Equiv.sumCompl (· ∈ Set.range a))

def words : Word V ≃ Word I × Word (Away a) :=
  ((sites a).symm.arrowCongr (Equiv.refl Bit)).trans
    (Equiv.sumArrowEquivProdArrow I (Away a) Bit)

theorem first (x : Word V) (i : I) : (words a x).1 i = x (a i) := rfl

theorem second (x : Word V) (j : Away a) : (words a x).2 j = x j.val := rfl

def cut (y : Word (Away a)) (ψ : Vec V) : Vec I := fun x => ψ ((words a).symm (x, y))

variable [Fintype V] [DecidableEq V] [Fintype I]

def put (y : Word (Away a)) : Vec I →ₗ[ℂ] Vec V where
  toFun ψ x := if (words a x).2 = y then ψ (words a x).1 else 0
  map_add' ψ φ := by
    funext x
    by_cases h : (words a x).2 = y <;> simp [h]
  map_smul' c ψ := by
    funext x
    by_cases h : (words a x).2 = y <;> simp [h]

theorem put_apply (y : Word (Away a)) (ψ : Vec I) (x : Word V) :
    put a y ψ x = if (words a x).2 = y then ψ (words a x).1 else 0 := rfl

theorem cut_put (y t : Word (Away a)) (ψ : Vec I) :
    cut a y (put a t ψ) = if y = t then ψ else 0 := by
  funext x
  by_cases h : y = t <;> simp [cut, put_apply, h]

theorem reassemble (ψ : Vec V) : ψ = ∑ y, put a y (cut a y ψ) := by
  funext x
  simp only [Vec, Finset.sum_apply, put_apply, Fintype.sum_ite_eq, cut, Prod.mk.eta,
    Equiv.symm_apply_apply]

theorem put_pure (y : Word (Away a)) (z : I → LocalVec) :
    ∃ w, pureState w = put a y (pureState z) := by
  let b : Away a → LocalVec := fun j u => if u = y j then 1 else 0
  refine ⟨fun v => Sum.elim z b ((sites a).symm v), ?_⟩
  funext x
  rw [pureState, ← (sites a).prod_comp, Fintype.prod_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  change pureState z (words a x).1 * pureState b (words a x).2 = _
  rw [put_apply]
  by_cases h : (words a x).2 = y
  · simp [h, b, pureState]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    have hz : pureState b (words a x).2 = 0 :=
      prod_eq_zero (mem_univ j) (by simp [b, hj])
    rw [ite_eq_right h, hz, mul_zero]

variable [DecidableEq I]

theorem lifted_map (D : Finset I) (g : V → LocalVec) (y x : Word V) :
    lifted (D.map a) (prodRow (D.map a) g) y x =
      if (words a x).2 = (words a y).2 then
        lifted D (prodRow D (fun i => g (a i))) (words a y).1 (words a x).1
      else 0 := by
  have he : (∀ v ∉ D.map a, x v = y v) ↔
      (words a x).2 = (words a y).2 ∧ ∀ i ∉ D, x (a i) = y (a i) := by
    constructor
    · intro h
      refine ⟨funext (fun j => h j.val ?_), fun i hi => h (a i) ?_⟩
      · intro hj
        obtain ⟨k, _, hk⟩ := mem_map.mp hj
        exact j.property ⟨k, hk⟩
      · simpa using hi
    · rintro ⟨h, h'⟩ v hv
      by_cases hmem : v ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hmem
        exact h' i (by simpa using hv)
      · exact congrFun h ⟨v, hmem⟩
  simp only [lifted, he, prodRow, prod_map, first, ite_and]
  rfl

variable {e : J → Finset V} {d : J → Finset I} {f : J → V → LocalVec}

/-- The original constraints act separately on every complementary slice. -/
theorem mem_iff (he : ∀ j, (d j).map a = e j) (ψ : Vec V) :
    ψ ∈ solution e (prodRows e f) ↔
      ∀ y, cut a y ψ ∈ solution d (prodRows d (fun j i => f j (a i))) := by
  have heq (j : J) (y : Word V) :
      ∑ x, lifted (e j) (prodRows e f j) y x * ψ x =
        ∑ u, lifted (d j) (prodRow (d j) (fun i => f j (a i))) (words a y).1 u *
          cut a (words a y).2 ψ u := by
    rw [← (words a).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl (fun u _ => ?_)
    simp only [prodRows, ← he j, lifted_map, Equiv.apply_symm_apply, ite_mul, zero_mul,
      Fintype.sum_ite_eq', cut]
  constructor
  · intro h y
    apply mem_solution.mpr
    intro j u
    have hz := mem_solution.mp h j ((words a).symm (u, y))
    rw [heq, Equiv.apply_symm_apply] at hz
    exact hz
  · intro h
    apply mem_solution.mpr
    intro j y
    rw [heq]
    exact mem_solution.mp (h _) j _

/-- Relabelling sites and adjoining free qubits preserves product spanning. -/
theorem spanned (he : ∀ j, (d j).map a = e j)
    (hd : Spanned d (prodRows d (fun j i => f j (a i)))) : Spanned e (prodRows e f) := by
  let K := solution e (prodRows e f)
  let P := Submodule.span ℂ {ψ | ψ ∈ K ∧ ∃ z, pureState z = ψ}
  let L := solution d (prodRows d (fun j i => f j (a i)))
  have hle (y : Word (Away a)) : L ≤ P.comap (put a y) := by
    unfold L
    rw [show solution d _ = _ from hd]
    apply Submodule.span_le.mpr
    rintro ψ ⟨hψ, z, rfl⟩
    apply Submodule.subset_span
    refine ⟨(mem_iff a he _).mpr ?_, put_pure a y z⟩
    intro t
    rw [cut_put]
    split
    · exact hψ
    · exact Submodule.zero_mem _
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ h => h.1)
  intro ψ hψ
  rw [reassemble a ψ]
  exact Submodule.sum_mem _ fun y _ => hle y ((mem_iff a he ψ).mp hψ y)

end ProductLift
end Quantum3SAT
end
