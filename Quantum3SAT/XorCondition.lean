/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.Prob
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Conditioning a comparison on distinct endpoints

List the vertices of each triple in all six orders. These orderings embed the
triple sample, including any independent label such as a right-hand side, into
the independent-endpoint sample. The image occupies a fixed positive fraction
up to the horizon. This transfers vanishing errors between the two laws.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT

section Counting

private theorem cancel_card {a : ℝ} (ha : 0 < a) (b c d e : ℝ) :
    e / (a*b) * (a*d/c) = e*d/(c*b) := by
  rw [div_mul_div_comm]
  calc
    _ = a*(e*d)/(a*(c*b)) := by congr 1 <;> ring
    _ = _ := mul_div_mul_left _ _ ha.ne'

/-- Count all the lifts of a good input, preserving the independent label. -/
private theorem pr_lift_mul_le {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (f : A × D → C) (hf : Function.Injective f) (P : C × B → Prop) (Q : A × B → Prop)
    (h : ∀ a d b, Q (a,b) → P (f (a,d),b)) :
    pr Q * ((Fintype.card A : ℝ) * Fintype.card D / Fintype.card C) ≤ pr P := by
  classical
  rcases isEmpty_or_nonempty A with hA | hA
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, zero_div, mul_zero]
    exact pr_nonneg _
  let g : {z // Q z} × D → {z // P z} := fun z =>
    ⟨(f (z.1.val.1, z.2), z.1.val.2), h _ _ _ z.1.property⟩
  have hg : Function.Injective g := by
    rintro ⟨⟨⟨a,b⟩, _⟩, d⟩ ⟨⟨⟨a',b'⟩, _⟩, d'⟩ hz
    have he : (f (a,d), b) = (f (a',d'), b') := congrArg Subtype.val hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hf (Prod.mk.inj he).1)
    obtain rfl := (Prod.mk.inj he).2
    rfl
  have hc := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod] at hc
  rw [pr_eq_card, pr_eq_card, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    cancel_card (Nat.cast_pos.mpr Fintype.card_pos)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end Counting

section Ordered

variable {n m : ℕ}

private abbrev Orders (m : ℕ) := Fin m → Equiv.Perm (Fin 3)

private noncomputable def listing (t : Triple n) : Fin 3 ≃ ↥t.val :=
  (Finset.equivFinOfCardEq t.property).symm

private noncomputable def ordered (z : (Fin m → Triple n) × Orders m) : Toss n m :=
  fun i j => (listing (z.1 i) (z.2 i j)).val

private theorem ends_ordered (t : Fin m → Triple n) (σ : Orders m) :
    ends (ordered (t,σ)) = supports t := by
  funext i
  ext v
  simp only [ends, supports, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact (listing (t i) (σ i j)).property
  · intro hv
    obtain ⟨j, hj⟩ := ((σ i).trans (listing (t i))).surjective ⟨v, hv⟩
    exact ⟨j, congrArg Subtype.val hj⟩

private theorem ordered_injective :
    Function.Injective (ordered (n := n) (m := m)) := by
  rintro ⟨t, σ⟩ ⟨u, τ⟩ h
  have hs := congrArg ends h
  rw [ends_ordered, ends_ordered] at hs
  have ht : t = u := funext fun i => Subtype.ext (congrFun hs i)
  subst u
  have he : σ = τ := by
    funext i
    apply Equiv.ext
    intro j
    exact (listing (t i)).injective (Subtype.ext (congrFun (congrFun h i) j))
  rw [he]

private theorem row_fraction (hn : 6 ≤ n) :
    Real.exp (-(6 / (n : ℝ))) ≤ (n.choose 3 : ℝ) * 6 / (n : ℝ)^3 := by
  have hn' : 6 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have h3 : 0 ≤ 1 - 3 / (n : ℝ) := sub_nonneg.mpr (by
    rw [div_le_iff₀ hn₀]
    linarith)
  calc
    _ ≤ 1 - 3 / (n : ℝ) := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) h3)
      field_simp
      linarith
    _ ≤ _ := by
      have h : (n - 2) * ((n - 1) * n) = 6 * n.choose 3 := by
        simpa [Nat.descFactorial_succ, Nat.factorial_succ] using
          Nat.descFactorial_eq_factorial_mul_choose n 3
      have he := congrArg (fun k : ℕ => (k : ℝ)) h
      simp only [Nat.cast_mul, Nat.cast_sub (show 2 ≤ n by omega),
        Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_ofNat, Nat.cast_one] at he
      rw [mul_comm (n.choose 3 : ℝ), ← he]
      field_simp
      linarith

private theorem ordered_fraction (hn : 6 ≤ n) (hm : m ≤ horizon n) :
    Real.exp (-8) ≤ (Fintype.card (Fin m → Triple n) : ℝ) * Fintype.card (Orders m) /
      Fintype.card (Toss n m) := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm' : 4 * (m : ℝ) ≤ 5 * n := by
    exact_mod_cast (show 4 * m ≤ 5 * n by unfold horizon at hm; omega)
  calc
    _ ≤ Real.exp ((m : ℝ) * (-(6 / (n : ℝ)))) := by
      apply Real.exp_le_exp.mpr
      field_simp
      linarith
    _ ≤ ((n.choose 3 : ℝ) * 6 / (n : ℝ)^3)^m := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (row_fraction hn) _
    _ = _ := by
      simp only [Orders, Toss, Fintype.card_fun, Fintype.card_fin, triple_card, Fintype.card_perm,
        show Nat.factorial 3 = 6 by decide, Nat.cast_pow, Nat.cast_ofNat, div_pow, mul_pow]

end Ordered

section Comparison

variable {n m : ℕ} {B : Type} [Fintype B]

/-- The cost of conditioning all rows to have distinct endpoints is bounded
by a constant even for linearly many rows. -/
theorem pr_triple_condition (hn : 6 ≤ n) (hm : m ≤ horizon n)
    (P : Toss n m × B → Prop) (Q : (Fin m → Triple n) × B → Prop)
    (h : ∀ w t b, ends w = supports t → Q (t,b) → P (w,b)) :
    pr Q ≤ pr P / Real.exp (-8) := by
  rw [le_div_iff₀ (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (ordered_fraction hn hm) (pr_nonneg Q)).trans
    (pr_lift_mul_le ordered ordered_injective P Q fun t σ b =>
      h _ _ _ (ends_ordered t σ))

private theorem pr_embedding_prod_mul (Q : (Fin m → Triple n) × B → Prop) :
    pr (fun z : (Fin m ↪ Triple n) × B => Q (z.1, z.2)) *
      pr (fun w : Fin m → Triple n => Function.Injective w) ≤ pr Q := by
  classical
  let f : (Fin m ↪ Triple n) × Unit → (Fin m → Triple n) := fun x => x.1
  have hf : Function.Injective f := by
    intro x y h
    exact Prod.ext (Function.Embedding.ext (congrFun h)) (Subsingleton.elim _ _)
  have hl := pr_lift_mul_le f hf Q
    (fun z : (Fin m ↪ Triple n) × B => Q (z.1, z.2)) (fun _ _ _ h => h)
  rw [pr_eq_card (fun w : Fin m → Triple n => Function.Injective w),
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin m) (Triple n))]
  simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hl

end Comparison

variable {m : ℕ → ℕ} {B : ℕ → Type} [∀ n, Fintype (B n)]

/-- Transfer a vanishing error from independent endpoint throws with a
uniform label to independent uniform triples with the same label. -/
theorem tendsto_triple_condition
    {P : (n : ℕ) → Toss n (m n) × B n → Prop}
    {Q : (n : ℕ) → (Fin (m n) → Triple n) × B n → Prop}
    (hm : ∀ᶠ n in atTop, m n ≤ horizon n)
    (hp : Tendsto (fun n => pr (P n)) atTop (𝓝 0))
    (h : ∀ n w t b, ends w = supports t → Q n (t,b) → P n (w,b)) :
    Tendsto (fun n => pr (Q n)) atTop (𝓝 0) := by
  have he := hp.div_const (Real.exp (-8))
  rw [zero_div] at he
  refine pr_tendsto_zero ?_ he
  filter_upwards [eventually_ge_atTop 6, hm] with n hn hmn
  exact pr_triple_condition hn hmn (P n) (Q n) (h n)

/-- Conditioning also on distinct triples preserves vanishing errors with
an independent uniform label. -/
theorem tendsto_embedding_prod_zero
    {Q : (n : ℕ) → (Fin (m n) → Triple n) × B n → Prop}
    (hm : ∀ᶠ n in atTop, m n ≤ horizon n)
    (hq : Tendsto (fun n => pr (Q n)) atTop (𝓝 0)) :
    Tendsto (fun n => pr (fun z : (Fin (m n) ↪ Triple n) × B n => Q n (z.1, z.2)))
      atTop (𝓝 0) := by
  have hi := pr_tendsto_injective hm
  have he := hq.div hi one_ne_zero
  rw [zero_div] at he
  refine pr_tendsto_zero ?_ he
  filter_upwards [hi.eventually (lt_mem_nhds zero_lt_one)] with n hn
  exact (le_div_iff₀ hn).mpr (pr_embedding_prod_mul (Q n))

end Quantum3SAT
