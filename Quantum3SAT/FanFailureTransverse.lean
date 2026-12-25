/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanFailureUpper
public import Quantum3SAT.FanObstructionEmbedding
public import Quantum3SAT.FanLiftBasic

/-!
# A common pair forces failure for every transverse product instance

A product solution must annihilate at least one petal test, since the two
common qubits can annihilate only two of the three clauses. Contracting by
all three petal tests thus kills the entire product span. A nonzero vector
annihilated by the three tests on the common pair, tensored with a suitable
petal word, belongs to the kernel and survives that contraction.
-/

@[expose] public section
noncomputable section
open Finset
namespace Quantum3SAT
namespace Flower

variable {f : Fin 3 → Site → LocalVec}

private def petal (f : Fin 3 → Site → LocalVec) (i : Fin 3) : LocalVec :=
  f i (.inr i)

private theorem petal_zero (hf : Transverse edge f) {z : Site → LocalVec}
    (hz : pureState z ≠ 0) (hs : pureState z ∈ solution edge (prodRows edge f)) :
    ∃ i, pairing (petal f i) (z (.inr i)) = 0 := by
  obtain ⟨a, ha, hm, hp⟩ := hf.extract_sdr (pureState_ne_zero_iff.mp hz) hs
  by_contra! hn
  have h (i : Fin 3) : ∃ j : Fin 2, a i = .inl j := by
    have hi := hm i
    simp only [edge, mem_insert, mem_singleton] at hi
    rcases hi with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact (hn i (by simpa only [h, petal] using hp i)).elim
  choose b hb using h
  have hi : Function.Injective b := by
    intro i j hij
    apply ha
    rw [hb i, hb j, hij]
  have := Fintype.card_le_of_injective b hi
  simp at this

private def contract (f : Fin 3 → Site → LocalVec) (x : Word (Fin 2)) :
    Vec Site →ₗ[ℂ] ℂ :=
  ∑ y : Word (Fin 3), pureState (petal f) y • LinearMap.proj (Sum.elim x y)

private theorem contract_apply (x : Word (Fin 2)) (ψ : Vec Site) :
    contract f x ψ = ∑ y, pureState (petal f) y * ψ (Sum.elim x y) := by
  rw [contract, LinearMap.sum_apply]
  rfl

private theorem pure_split (z : Site → LocalVec) (x : Word (Fin 2)) (y : Word (Fin 3)) :
    pureState z (Sum.elim x y) =
      pureState (z ∘ Sum.inl) x * pureState (z ∘ Sum.inr) y := by
  rw [pureState, Fintype.prod_sum_type]
  rfl

private theorem contract_vanish (hf : Transverse edge f) {z : Site → LocalVec}
    (x : Word (Fin 2)) (hs : pureState z ∈ solution edge (prodRows edge f)) :
    contract f x (pureState z) = 0 := by
  by_cases hz : pureState z = 0
  · rw [hz, map_zero]
  obtain ⟨i, hi⟩ := petal_zero hf hz hs
  have hsum :
      (∑ y, pureState (petal f) y * pureState (z ∘ Sum.inr) y) =
        ∏ j, pairing (petal f j) (z (.inr j)) := by
    simp only [pureState, ← prod_mul_distrib, Function.comp_apply]
    rw [← Fintype.prod_sum (fun j (u : Bit) => petal f j u * z (.inr j) u)]
    simp only [Fin.sum_univ_two, pairing]
  rw [contract_apply]
  simp_rw [pure_split, mul_left_comm _ (pureState (z ∘ Sum.inl) x), ← mul_sum]
  rw [hsum, prod_eq_zero (mem_univ i) hi, mul_zero]

private def concentrated (q : Vec (Fin 2)) (t : Word (Fin 3)) : Vec Site :=
  fun w => if w ∘ Sum.inr = t then q (w ∘ Sum.inl) else 0

private theorem concentrated_value (q : Vec (Fin 2)) (t : Word (Fin 3))
    (x : Word (Fin 2)) (y : Word (Fin 3)) :
    concentrated q t (Sum.elim x y) = if y = t then q x else 0 := rfl

private theorem core_vector (f : Fin 3 → Site → LocalVec) :
    ∃ q : Vec (Fin 2), q ≠ 0 ∧ ∀ i,
      ∑ x, pureState (f i ∘ Sum.inl) x * q x = 0 := by
  let A := Matrix.of (fun i : Fin 3 => pureState (f i ∘ Sum.inl))
  have h : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fun]
    simp [Bit]
  obtain ⟨q, hq, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨q, hn, fun i => congrFun (LinearMap.mem_ker.mp hq) i⟩

private theorem concentrated_mem {q : Vec (Fin 2)} (t : Word (Fin 3))
    (hq : ∀ i, ∑ x, pureState (f i ∘ Sum.inl) x * q x = 0) :
    concentrated q t ∈ solution edge (prodRows edge f) := by
  apply Slices.mem_product.mpr
  intro i h hh
  have he : h ∘ Sum.inl = f i ∘ Sum.inl := by
    funext b
    apply hh
    fin_cases b <;> simp [edge]
  let E := (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin 3) Bit).symm
  rw [← E.sum_comp, Fintype.sum_prod_type]
  change (∑ x : Word (Fin 2), ∑ y : Word (Fin 3),
    pureState h (Sum.elim x y) * concentrated q t (Sum.elim x y)) = 0
  simp only [pure_split, concentrated_value, mul_ite, mul_zero, Fintype.sum_ite_eq', he]
  simp_rw [mul_right_comm _ (pureState (h ∘ Sum.inr) t), ← sum_mul]
  rw [hq, zero_mul]

/-- A fan fails product spanning for every transverse product family. -/
theorem transverse_failure (hf : Transverse edge f) : ¬ Spanned edge (prodRows edge f) := by
  obtain ⟨q, hn, hq⟩ := core_vector f
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  have h (i : Fin 3) : ∃ u, petal f i u ≠ 0 :=
    Function.ne_iff.mp (hf.1 i (.inr i) (by simp [edge]))
  choose t ht using h
  have hp : pureState (petal f) t ≠ 0 := prod_ne_zero_iff.mpr fun i _ => ht i
  intro hs
  have hle : solution edge (prodRows edge f) ≤ (contract f x).ker := by
    rw [show solution edge _ = _ from hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨hm, z, rfl⟩
    exact LinearMap.mem_ker.mpr (contract_vanish hf x hm)
  have hz := LinearMap.mem_ker.mp (hle (concentrated_mem t hq))
  rw [contract_apply] at hz
  simp only [concentrated_value, mul_ite, mul_zero, Fintype.sum_ite_eq'] at hz
  exact mul_ne_zero hp hx hz

end Flower

variable {n m : ℕ} {w : Fin m → Triple n} {f : Fin m → Fin n → LocalVec}

/-- Embedded fans remain nonspanning even with additional free qubits. -/
theorem Fan.transverse_failure (h : Fan w) (hf : Transverse (supports w) f) :
    SubfamilyFailure (supports w) (prodRows (supports w) f) := by
  obtain ⟨a, b, he⟩ := h.exists_embedding
  let g (i : Fin 3) := f (a i) ∘ b
  have hm (i : Fin 3) (v : Flower.Site) (hv : v ∈ Flower.edge i) :
      b v ∈ supports w (a i) := by
    rw [he]
    exact mem_map.mpr ⟨v, hv, rfl⟩
  have hg : Transverse Flower.edge g := by
    refine ⟨fun i v hv => hf.1 _ _ (hm i v hv), ?_⟩
    intro i j hij v hv
    obtain ⟨hi, hj⟩ := mem_inter.mp hv
    exact hf.2 (a i) (a j) (a.injective.ne hij) (b v)
      (mem_inter.mpr ⟨hm i v hi, hm j v hj⟩)
  apply SubfamilyFailure.of_embedding a
  intro hs
  apply Flower.transverse_failure hg
  refine FanLift.spanned b (e := supports w ∘ a) he ?_ hs
  intro i x
  change prodRow (supports w (a i)) (f (a i)) (FanLift.pad b x) =
    prodRow (Flower.edge i) (f (a i) ∘ b) x
  rw [he, FanLift.prodRow_pad]

/-- Away from larger obstructions the detection criterion is independent
of the choice of transverse factors. -/
theorem transverse_failure_iff_fan (hf : Transverse (supports w) f) (h : ¬ HeavyFour w) :
    SubfamilyFailure (supports w) (prodRows (supports w) f) ↔ Fan w := by
  refine ⟨?_, fun hw => hw.transverse_failure hf⟩
  rintro ⟨S, hS⟩
  suffices ¬ NoObstruction (supports w) from (fan_or_bad_of_obstruction this).resolve_right h
  intro ho
  let a := Function.Embedding.subtype (· ∈ S)
  exact hS (product_spanned_of_no_obstruction (ho.comp a)
    (fun j => (w (a j)).property.le) (hf.comp a))

end Quantum3SAT
end
