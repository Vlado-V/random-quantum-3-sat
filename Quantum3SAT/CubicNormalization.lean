/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module


public import Quantum3SAT.CubicNormalizationTransform
public import Quantum3SAT.GenericCubicDefs

/-! # Local normalization of a cubic constraint system

At a site matched to its own clause, choose the two other tests in reversed outgoing
order. Their scales are uniquely determined by requiring their difference to be the
matched test. All three pair determinants being nonzero ensures the scales are nonzero.
-/
@[expose] public section
open Finset
namespace Quantum3SAT

private theorem normalize_triple (x y z : LocalVec)
    (hxy : x 0 * y 1 - x 1 * y 0 ≠ 0)
    (hzx : z 0 * x 1 - z 1 * x 0 ≠ 0)
    (hzy : z 0 * y 1 - z 1 * y 0 ≠ 0) :
    ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a • x - b • y = z := by
  let d := x 0 * y 1 - x 1 * y 0
  refine ⟨(z 0 * y 1 - z 1 * y 0) / d, (z 0 * x 1 - z 1 * x 0) / d,
    div_ne_zero hzy hxy, div_ne_zero hzx hxy, ?_⟩
  apply funext
  rw [Fin.forall_fin_two]
  constructor <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hxy] <;> ring

/-- Each test at bit `b` is proportional to the row of the edge that `b` does
not select. The difference of the tests is the matched row. -/
theorem exists_normal_tests {I : Type} [DecidableEq I] {e : I → Finset I}
    {out : I → Bit → I} {f : I → I → LocalVec}
    (h : Compatible e out) (hf : Transverse e f) :
    ∃ u : I → Bit → LocalVec, (∀ v, u v 0 - u v 1 = f v v) ∧
      (∀ v b, ∃ c : ℂ, c ≠ 0 ∧ u v b = c • f (out v (1 - b)) v) ∧
      (∀ v, u v 0 0 * u v 1 1 - u v 0 1 * u v 1 0 ≠ 0) := by
  have hm (v : I) : v ∈ e v := (h.2.2 v v).mpr (Or.inl rfl)
  have ho (v : I) (b : Bit) : v ∈ e (out v b) := (h.2.2 _ v).mpr (Or.inr ⟨b, rfl⟩)
  have hd (v : I) := hf.2 (out v 1) (out v 0) ((h.1 v).ne one_ne_zero) v
    (mem_inter.mpr ⟨ho v 1, ho v 0⟩)
  have he (v : I) (b : Bit) := hf.2 v (out v b) (h.2.1 v b).symm v
    (mem_inter.mpr ⟨hm v, ho v b⟩)
  choose a b ha hb hab using fun v =>
    normalize_triple (f (out v 1) v) (f (out v 0) v) (f v v) (hd v) (he v 1) (he v 0)
  let u (v : I) (t : Bit) := if t = 0 then a v • f (out v 1) v else b v • f (out v 0) v
  refine ⟨u, fun v => hab v, ?_, ?_⟩
  · intro v
    rw [Fin.forall_fin_two]
    exact ⟨⟨a v, ha v, rfl⟩, ⟨b v, hb v, rfl⟩⟩
  · intro v
    have hdet := mul_ne_zero (mul_ne_zero (ha v) (hb v)) (hd v)
    convert hdet using 1
    simp only [u, one_ne_zero, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    ring

end Quantum3SAT
