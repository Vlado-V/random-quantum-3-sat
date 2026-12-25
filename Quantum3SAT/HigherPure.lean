/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherPureSDR
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Clean product solutions generate the full product span

Choose one vanishing incidence for each clause of a product solution. Move
the local vectors along a line directed by a clean realization of the same
assignment. All prescribed pairings remain zero. Each other incidence can
vanish at only one parameter on the line, so every sufficiently small
nonzero parameter produces a clean solution. The span of the clean
solutions is closed by finite dimensionality.
-/

@[expose] public section
open Finset Filter Topology
namespace Quantum3SAT.LocalDim

variable {V I : Type} {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}
    {z y : Factors q} {a : I → V}

private theorem affine_ne (x : ℂ) {u : ℂ} (hu : u ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), x + t*u ≠ 0 := by
  by_cases hx : x = 0
  · subst x
    simp only [zero_add]
    exact eventually_mem_nhdsWithin.mono fun _ ht => mul_ne_zero ht hu
  · have h : ContinuousAt (fun t : ℂ => x + t*u) 0 := by fun_prop
    exact (h.eventually_ne (by simpa using hx : x + 0*u ≠ 0)).filter_mono nhdsWithin_le_nhds

private theorem pair_line {d : ℕ} (f z y : Fin d → ℂ) (t : ℂ) :
    pair f (z + t • y) = pair f z + t * pair f y := by
  simp only [pair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem Clean.eventually_line [Finite V] [Finite I] (hy : Clean e f a y)
    (hz : ∀ i, pair (f i (a i)) (z (a i)) = 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), Clean e f a (z + t • y) := by
  have hn : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ v, (z + t • y) v ≠ 0 := by
    refine eventually_all.mpr fun v => ?_
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (hy.1 v)
    exact (affine_ne (z v j) hj).mono fun _ h he => h (congrFun he j)
  have hp : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i v, v ∈ e i →
      (pair (f i v) ((z + t • y) v) = 0 ↔ a i = v) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun v => ?_
    simp only [Pi.add_apply, Pi.smul_apply, pair_line]
    by_cases hv : v ∈ e i
    · by_cases ha : a i = v
      · subst v
        have he := (hy.2.2 i _ hv).mpr rfl
        exact Eventually.of_forall fun t _ => by simp [he, hz]
      · have he := (hy.2.2 i v hv).not.mpr ha
        exact (affine_ne (pair (f i v) (z v)) he).mono fun _ h _ => iff_of_false h ha
    · exact Eventually.of_forall fun _ h => (hv h).elim
  exact (hn.and hp).mono fun _ h => ⟨h.1, hy.2.1, h.2⟩

variable [Fintype V]

theorem tendsto_pure_line (z y : Factors q) :
    Tendsto (fun t : ℂ => pureState (z + t • y)) (𝓝[≠] 0) (𝓝 (pureState z)) := by
  have h : Continuous (fun t : ℂ => pureState (z + t • y)) := by
    refine continuous_pi fun x => ?_
    simp only [pureState, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_finsetProd _ fun _ _ => continuous_const.add (continuous_id.mul continuous_const)
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))

variable [Fintype I] [DecidableEq V]

/-- A product with prescribed vanishing incidences lies in the span of
clean products with that same assignment. -/
theorem Assignment.mem_clean_span (ha : Assignment q e a) (hf : GeneralPosition e f)
    (hz : ∀ i, pair (f i (a i)) (z (a i)) = 0) :
    pureState z ∈ Submodule.span ℂ {ψ | ∃ y : Factors q, Clean e f a y ∧ pureState y = ψ} := by
  obtain ⟨y, hy⟩ := hf.exists_clean ha
  let S := Submodule.span ℂ {ψ | ∃ u : Factors q, Clean e f a u ∧ pureState u = ψ}
  apply S.isClosed_of_finiteDimensional.mem_of_tendsto (tendsto_pure_line z y)
  exact (hy.eventually_line hz).mono fun t ht => Submodule.subset_span ⟨_, ht, rfl⟩

theorem pure_span_eq_clean (hf : GeneralPosition e f) :
    Submodule.span ℂ {ψ | ψ ∈ solution e (prodRows e f) ∧ ∃ z, pureState z = ψ} =
    Submodule.span ℂ {ψ | ∃ (a : I → V) (z : Factors q), Clean e f a z ∧ pureState z = ψ} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨hs, z, rfl⟩
    by_cases hz : pureState z = 0
    · rw [hz]
      exact Submodule.zero_mem _
    obtain ⟨a, ha, hp⟩ := hf.extract_assignment hz hs
    have hsub : {ψ | ∃ y : Factors q, Clean e f a y ∧ pureState y = ψ} ⊆
        {ψ | ∃ (b : I → V) (y : Factors q), Clean e f b y ∧ pureState y = ψ} :=
      fun _ hu => ⟨a, hu⟩
    exact Submodule.span_mono hsub (ha.mem_clean_span hf hp)
  · apply Submodule.span_mono
    rintro _ ⟨a, z, hc, rfl⟩
    exact ⟨hc.mem, z, rfl⟩

theorem W_le_clean [DecidableEq I] {T : Finset (I × V)} (hf : GeneralPosition e f)
    (hT : T ⊆ flags e univ) (hown : T.image Prod.fst = univ) :
    W f T ≤ Submodule.span ℂ {ψ | ∃ (a : I → V) (z : Factors q), Clean e f a z ∧ pureState z = ψ} :=
  (W_le_prod hT hown).trans_eq (pure_span_eq_clean hf)

end Quantum3SAT.LocalDim
