/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.DimFormulaLineCount

/-!
# Contraction at a prescribed product on a set of sites

We identify a word with its restrictions to a set of sites and the complement.
For a product on the first set, the lifted equation factors into its exterior
coordinates and a lifted equation on the complement. This also covers clauses
wholly contained in the first set.
-/

@[expose] public section
open Finset
open scoped Classical BigOperators

namespace Quantum3SAT
namespace SquareBlock

variable {I V : Type} [Fintype V] [DecidableEq V]
  {e : I → Finset V} {c : I → Vec V} {J : Finset I} {U : Finset V}

/-- Assemble two words on complementary sets of sites. -/
def joinWord (U : Finset V) (x : Word U) (y : Word ↥(Uᶜ)) : Word V :=
  fun v => if h : v ∈ U then x ⟨v, h⟩ else y ⟨v, mem_compl.mpr h⟩

theorem joinWord_left (U : Finset V) (x : Word U) (y : Word ↥(Uᶜ)) (v : U) :
    joinWord U x y v.val = x v :=
  dite_eq_left v.property

theorem joinWord_right (U : Finset V) (x : Word U) (y : Word ↥(Uᶜ)) (v : ↥(Uᶜ)) :
    joinWord U x y v.val = y v :=
  dite_eq_right (mem_compl.mp v.property)

private def words (U : Finset V) : Word V ≃ Word U × Word ↥(Uᶜ) where
  toFun w := (fun v => w v.val, fun v => w v.val)
  invFun p := joinWord U p.1 p.2
  left_inv := by
    intro w
    funext v
    simp [joinWord]
  right_inv := by
    rintro ⟨x, y⟩
    exact Prod.ext (funext (joinWord_left U x y)) (funext (joinWord_right U x y))

/-- Tensor the prescribed core vector with a residual vector, in the original
order of the sites. -/
noncomputable def tensor (U : Finset V) (x : Vec U) (y : Vec ↥(Uᶜ)) : Vec V :=
  fun w => x (fun v => w v.val) * y (fun v => w v.val)

theorem tensor_join (U : Finset V) (x : Vec U) (y : Vec ↥(Uᶜ))
    (a : Word U) (b : Word ↥(Uᶜ)) : tensor U x y (joinWord U a b) = x a * y b := by
  simp only [tensor, joinWord_left, joinWord_right]

/-- Contract just the core factors occurring in the support of one clause. -/
noncomputable def contract (U E : Finset V) (d : Vec V) (z : U → LocalVec) : Vec ↥(Uᶜ) :=
  fun y => localEval (E.subtype (· ∈ U)) (fun x => d (joinWord U x y)) z

/-- Read the original coefficient array on words padded by zeros off the core. -/
def coreData (J : Finset I) (U : Finset V) (c : I → Vec V) : J → Vec U :=
  fun i x => c i.val (joinWord U x 0)

/-- The coefficients for the residual instance obtained by fixing a core product. -/
noncomputable def residualData [Fintype I] [DecidableEq I]
    (e : I → Finset V) (J : Finset I) (U : Finset V) (c : I → Vec V) (z : U → LocalVec) :
    ↥(Jᶜ) → Vec ↥(Uᶜ) :=
  fun i => contract U (e i.val) (c i.val) z

private def mask (E : Finset V) (x : Word V) : Word V :=
  fun v => if v ∈ E then x v else 0

private theorem mask_join (U E : Finset V) (x : Word U) (y : Word ↥(Uᶜ)) :
    mask E (joinWord U x y) =
      joinWord U (mask (E.subtype (· ∈ U)) x) (mask (E.subtype (· ∈ Uᶜ)) y) := by
  funext v
  by_cases hv : v ∈ U
  · simp [mask, joinWord, hv]
  · simp [mask, joinWord, hv]

private theorem outside_iff (U E : Finset V) (w : Word V) (x : Word U) (y : Word ↥(Uᶜ)) :
    (∀ v ∉ E, joinWord U x y v = w v) ↔
      (∀ v : U, v ∉ E.subtype (· ∈ U) → x v = w v.val) ∧
        (∀ v : ↥(Uᶜ), v ∉ E.subtype (· ∈ Uᶜ) → y v = w v.val) := by
  constructor
  · intro h
    constructor
    · intro v hv
      simpa only [joinWord_left] using h v.val (mt mem_subtype.mpr hv)
    · intro v hv
      simpa only [joinWord_right] using h v.val (mt mem_subtype.mpr hv)
  · rintro ⟨h₁, h₂⟩ v hv
    by_cases h : v ∈ U
    · exact (joinWord_left U x y ⟨v, h⟩).trans (h₁ _ (mt mem_subtype.mp hv))
    · exact (joinWord_right U x y ⟨v, mem_compl.mpr h⟩).trans (h₂ _ (mt mem_subtype.mp hv))

theorem tensor_equation (U E : Finset V) (d : Vec V) (z : U → LocalVec)
    (ψ : Vec ↥(Uᶜ)) (w : Word V) :
    (∑ x, lifted E (localize E d) w x * tensor U (pureState z) ψ x) =
      (∏ v ∈ (E.subtype (· ∈ U))ᶜ, z v (w v.val)) *
      ∑ y, lifted (E.subtype (· ∈ Uᶜ))
        (localize (E.subtype (· ∈ Uᶜ)) (contract U E d z)) (fun v => w v.val) y * ψ y := by
  rw [← (words U).symm.sum_comp, Fintype.sum_prod_type, sum_comm, mul_sum]
  apply sum_congr rfl
  intro y _
  let E₁ := E.subtype (· ∈ U)
  let E₂ := E.subtype (· ∈ Uᶜ)
  let c₁ : Vec U := fun x => d (joinWord U x (mask E₂ y))
  change (∑ x : Word U, lifted E (localize E d) w (joinWord U x y) *
    tensor U (pureState z) ψ (joinWord U x y)) = _
  by_cases hy : ∀ v : ↥(Uᶜ), v ∉ E₂ → y v = w v.val
  · have hl (x : Word U) : lifted E (localize E d) w (joinWord U x y) =
        lifted E₁ (localize E₁ c₁) (fun v => w v.val) x := by
      have hiff : (∀ v ∉ E, joinWord U x y v = w v) ↔ ∀ v ∉ E₁, x v = w v.val :=
        (outside_iff U E w x y).trans ⟨And.left, fun h => ⟨h, hy⟩⟩
      simp only [lifted, hiff]
      change (if _ then d (mask E (joinWord U x y)) else 0) = _
      rw [mask_join]
      rfl
    simp only [hl, tensor_join, ← mul_assoc, ← sum_mul]
    rw [sum_lifted_localize_pure]
    change localEval E₁ c₁ z * _ * ψ y = _ *
      lifted E₂ (localize E₂ (contract U E d z)) (fun v => w v.val) y * ψ y
    rw [lifted, ite_eq_left hy]
    change _ = (∏ v ∈ E₁ᶜ, z v (w v.val)) * localEval E₁ c₁ z * ψ y
    ring
  · have hl (x : Word U) : lifted E (localize E d) w (joinWord U x y) = 0 :=
      ite_eq_right (fun h => hy ((outside_iff U E w x y).mp h).2)
    have hr : lifted E₂ (localize E₂ (contract U E d z)) (fun v => w v.val) y = 0 :=
      ite_eq_right hy
    simp only [hl, zero_mul, sum_const_zero]
    rw [hr, zero_mul, mul_zero]

variable [Fintype I] [DecidableEq I]

/-- After fixing a nonzero core product, the residual kernel is precisely the
space of vectors whose tensor with that product solves the full system. -/
theorem tensor_mem_iff (hs : ∀ i ∈ J, e i ⊆ U) {z : U → LocalVec}
    (hn : pureState z ≠ 0)
    (hz : pureState z ∈ solution (blockSupports e J U)
      (rows (blockSupports e J U) (coreData J U c))) (ψ : Vec ↥(Uᶜ)) :
    tensor U (pureState z) ψ ∈ solution e (rows e c) ↔
      ψ ∈ solution (blockSupports e Jᶜ Uᶜ)
        (rows (blockSupports e Jᶜ Uᶜ) (residualData e J U c z)) := by
  constructor
  · intro h
    choose x hx using fun v => Function.ne_iff.mp (pureState_ne_zero_iff.mp hn v)
    apply mem_solution.mpr
    intro i y
    have h' := mem_solution.mp h i.val (joinWord U x y)
    rw [rows, tensor_equation] at h'
    simp only [joinWord_left, joinWord_right] at h'
    exact (mul_eq_zero.mp h').resolve_left (prod_ne_zero_iff.mpr fun v _ => hx v)
  · intro h
    apply mem_solution.mpr
    intro i w
    rw [rows, tensor_equation]
    apply mul_eq_zero_of_right
    by_cases hi : i ∈ J
    · have hempty : (e i).subtype (· ∈ Uᶜ) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun v hv => mem_compl.mp v.property (hs i hi (mem_subtype.mp hv))
      have hzero : contract U (e i) (c i) z 0 = 0 :=
        ProductChart.local_eval_zero hn hz ⟨i, hi⟩
      rw [hempty]
      apply sum_eq_zero
      intro y _
      have hl : localize ∅ (contract U (e i) (c i) z) y = 0 := by
        simpa [localize, Pi.zero_def] using hzero
      simp [lifted, hl]
    · exact mem_solution.mp h ⟨i, mem_compl.mpr hi⟩ (fun v => w v.val)

end SquareBlock
end Quantum3SAT
