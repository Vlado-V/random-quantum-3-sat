/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.XorLarge
public import Quantum3SAT.XorSmall
public import Quantum3SAT.AllocTilt
public import Quantum3SAT.HallSmall
public import Quantum3SAT.ProbBasic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Summing the probabilities of even row sets

A small row set has a geometric bound with a factor tending to zero.
For all remaining sizes the surplus of vertices absorbs the polynomial
cost of conditioning on the total number of slots.
-/

@[expose] public section
open Finset Filter Topology
open scoped BigOperators Classical
namespace Quantum3SAT

namespace XorEstimate

/-- Keep one factor of the small-set bound and dominate the rest geometrically. -/
private theorem geometric {M l : ℕ} (hm : 0 < M) (hl : 1 ≤ l) (hs : 10^8*l ≤ M) :
    (1000 * Real.sqrt ((l:ℝ)/M))^l ≤
      4000 * Real.sqrt (1/(M:ℝ)) * (1/2:ℝ)^l := by
  have hm' : (0:ℝ) < M := Nat.cast_pos.mpr hm
  have hsmall : 1000 * Real.sqrt ((l:ℝ)/M) ≤ 1/4 := by
    have h : (10:ℝ)^8 * l ≤ M := by exact_mod_cast hs
    have hs' : Real.sqrt ((l:ℝ)/M) ≤ 1/10000 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by norm_num, (div_le_iff₀ hm').mpr ?_⟩
      linarith
    linarith
  have hfirst : Real.sqrt ((l:ℝ)/M) ≤ 2^l * Real.sqrt (1/(M:ℝ)) := by
    rw [← mul_one_div, Real.sqrt_mul (Nat.cast_nonneg l)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
    exact le_trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
      (show (l:ℝ) ≤ 2^l by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le)
  have heq : (1/4:ℝ)^(l-1) = 4 * (1/4:ℝ)^l := by
    linarith [pow_sub_one_mul (show l ≠ 0 by omega) (1/4:ℝ)]
  calc
    _ = (1000 * Real.sqrt ((l:ℝ)/M))^(l-1) *
        (1000 * Real.sqrt ((l:ℝ)/M)) := (pow_sub_one_mul (by omega) _).symm
    _ ≤ (1/4:ℝ)^(l-1) * (1000 * (2^l * Real.sqrt (1/(M:ℝ)))) := by gcongr
    _ = _ := by
      rw [heq, show (1/2:ℝ) = 1/4 * 2 by norm_num, mul_pow]
      ring

private theorem loss_le {M N : ℕ} (hm : 1 ≤ M) (hr : 9999*N ≤ 10000*M) :
    ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2 * ((M:ℝ)+1)^2 * (M:ℝ)^2 ≤
      484 * (M:ℝ)^8 := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  calc
    _ ≤ 121 * (M:ℝ)^4 * (2*M)^2 * (M:ℝ)^2 := by
      gcongr
      · exact hall_prefactor_le hm hr
      · linarith
    _ = _ := by ring

/-- The contribution from each large size is at most the reciprocal square of
the number of rows, uniformly when the bin surplus is at least its fourth root. -/
private theorem tail_le :
    ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, 9999*N ≤ 10000*M → M ≤ (N-M)^4 →
      ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2 * ((M:ℝ)+1)^2 * (1-0.000000001)^(N-M) ≤
        1 / (M:ℝ)^2 := by
  have ht : ∀ᶠ j : ℕ in atTop, 484 * ((j:ℝ)^32 * (1-0.000000001:ℝ)^j) ≤ 1 :=
    ((tendsto_pow_const_mul_const_pow_of_lt_one 32 (r := (1-0.000000001:ℝ))
      (by norm_num) (by norm_num)).const_mul 484).eventually_le_const (by norm_num)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ht
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (J^4)] with M hm hJ' N hr hgap
  have hj := hJ (N-M) (le_of_pow_le_pow_left₀ (by decide) (Nat.zero_le _) (hJ'.trans hgap))
  have hm' : (0:ℝ) < M := Nat.cast_pos.mpr hm
  have hpow : (M:ℝ)^8 ≤ (↑(N-M:ℕ):ℝ)^32 := by
    rw [show 32 = 4*8 by rfl, pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hgap 8
  have hpos : (0:ℝ) < 1-0.000000001 := by norm_num
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right ((loss_le hm hr).trans
    (mul_le_mul_of_nonneg_left hpow (by positivity))) (by positivity)).trans
      (by simpa only [mul_assoc] using hj)

private theorem sum_bound {M : ℕ} (hm : 0 < M) (f : ℕ → ℝ)
    (hf : ∀ l ∈ Icc 1 M, f l ≤ 4000 * Real.sqrt (1/(M:ℝ)) * (1/2:ℝ)^l + 1/(M:ℝ)^2) :
    (∑ l ∈ Icc 1 M, f l) ≤ 8000 * Real.sqrt (1/(M:ℝ)) + 1/(M:ℝ) := by
  have hm' : (0:ℝ) < M := Nat.cast_pos.mpr hm
  have hg : (∑ l ∈ Icc 1 M, (1/2:ℝ)^l) ≤ 2 := by
    have hs := summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    refine (hs.sum_le_tsum (Icc 1 M) (fun _ _ => by positivity)).trans ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  refine (sum_le_sum hf).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by ring)
  · rw [sq, ← mul_div_assoc, mul_div_mul_left _ _ hm'.ne']

private theorem union_le {I V : Type} [Fintype I] [Fintype V] [DecidableEq V] :
    pr (fun w : {w : I → Fin 3 → V // coreAlloc w} => xorBad w.val) ≤
      ∑ l ∈ Icc 1 (Fintype.card I), xorLevel (I := I) (V := V) l := by
  refine le_trans (pr_mono ?_) (pr_exists_mem_le _ fun l
    (w : {w : I → Fin 3 → V // coreAlloc w}) =>
      ∃ S : Finset I, S.card = l ∧ evenRows w.val S)
  rintro w ⟨S, hS, hev⟩
  exact ⟨S.card, mem_Icc.mpr ⟨card_pos.mpr hS, card_le_univ S⟩, S, rfl, hev⟩

private theorem near {M N : ℕ} (hr : 9999999*N ≤ 10000000*M) :
    9999*N ≤ 10000*M := by
  have h : 1000 * (9999*N) ≤ 1000 * (10000*M) := by
    rw [← mul_assoc, ← mul_assoc]
    exact (Nat.mul_le_mul_right N (show 1000 * 9999 ≤ 9999999 by decide)).trans hr
  exact le_of_mul_le_mul_left h (by decide)

private theorem level_le {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {M N l : ℕ} {z : ℝ} (hI : Fintype.card I = M) (hV : Fintype.card V = N)
    (hM : 10 ≤ M) (hMN : M ≤ N) (hr : 9999999*N ≤ 10000000*M) (hl : 1 ≤ l)
    (hl' : l ≤ M) (hz : 2.14 ≤ z) (hz' : z ≤ 2.16) (hmean : balancedTilt M N z)
    (htail : ((N:ℝ) * ((3*M+2:ℕ):ℝ) + 1)^2 * ((M:ℝ)+1)^2 * (1-0.000000001)^(N-M) ≤
      1 / (M:ℝ)^2) :
    xorLevel (I := I) (V := V) l ≤ 4000 * Real.sqrt (1/(M:ℝ)) * (1/2:ℝ)^l + 1/(M:ℝ)^2 := by
  have hm : 0 < M := lt_of_lt_of_le (by decide) hM
  by_cases hs : 10^8*l ≤ M
  · exact ((xorLevel_small hI hV hMN hl hs).trans (geometric hm hl hs)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hbig : M ≤ 100000000*l := (lt_of_not_ge hs).le
    exact ((xorLevel_large hI hV hM hMN hr hl' hbig hz hz' hmean).trans (htail)).trans
      (le_add_of_nonneg_left (by positivity))

end XorEstimate

open XorEstimate in
/-- A uniform probability estimate on a core with more bins than rows. -/
theorem alloc_xor_rate :
    ∀ᶠ M : ℕ in atTop, ∀ N : ℕ, 9999999*N ≤ 10000000*M → M ≤ N → M ≤ (N-M)^4 →
    ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V],
      Fintype.card I = M → Fintype.card V = N →
      pr (fun w : {w : I → Fin 3 → V // coreAlloc w} => xorBad w.val) ≤
        8000 * Real.sqrt (1/(M:ℝ)) + 1/(M:ℝ) := by
  filter_upwards [eventually_ge_atTop 10, exists_alloc_tilt, tail_le] with M hM htilt htail
  intro N hr hMN hgap I V _ _ dI _ hI hV
  have hnear := near hr
  obtain ⟨z, hz, hz', hmean⟩ := htilt N hnear hMN
  rw [Subsingleton.elim dI (Classical.typeDecidableEq I)]
  refine union_le.trans ?_
  rw [hI]
  have hm : 0 < M := lt_of_lt_of_le (by decide) hM
  apply sum_bound hm
  intro l h
  obtain ⟨hl, hl'⟩ := mem_Icc.mp h
  exact level_le hI hV hM hMN hr hl hl' hz hz' hmean (htail N hnear hgap)

/-- Uniform convergence to zero from the two estimates by row-set size. -/
theorem alloc_xor
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ M : ℕ in atTop, ∀ N : ℕ,
    9999999*N ≤ 10000000*M → M ≤ N → M ≤ (N-M)^4 →
    ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V],
      Fintype.card I = M → Fintype.card V = N →
      pr (fun w : {w : I → Fin 3 → V // coreAlloc w} => xorBad w.val) ≤ ε := by
  have ht : Tendsto (fun M : ℕ => 8000 * Real.sqrt (1/(M:ℝ)) + 1/(M:ℝ)) atTop (𝓝 0) := by
    have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [Real.sqrt_zero, mul_zero, zero_add] using (h.sqrt.const_mul 8000).add h
  filter_upwards [alloc_xor_rate, ht.eventually_le_const hε] with M h hM
  intro N hr hMN hgap I V _ _ dI _ hI hV
  exact (h N hr hMN hgap I V hI hV).trans hM

end Quantum3SAT
