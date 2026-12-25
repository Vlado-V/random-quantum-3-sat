/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.HigherSpanChains
public import Quantum3SAT.HigherAggregate
public import Quantum3SAT.HigherSite
public import Quantum3SAT.HigherLocal
public import Quantum3SAT.HigherPureBasic

/-! # Product spanning by aggregation over clause owners

Choose orders for the finite clause and flag sets so that projection to
the owner is monotone. The order is used only for the chain computation.
The statement of product spanning is independent of both choices.
-/

@[expose] public section
open Finset
open scoped BigOperators Classical
namespace Quantum3SAT.LocalDim

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    {q : V → ℕ} {e : I → Finset V} {f : I → Factors q}

section Ordered

variable [LinearOrder I] [LinearOrder (I × V)]

omit [LinearOrder (I × V)] in
private theorem flags_mono (e : I → Finset V) : Monotone (flags e) := by
  intro F G h t ht
  obtain ⟨hu, hf, hm⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨hu, h hf, hm⟩

private theorem lift_solution (h : NoObstruction q e) (hq : Good q)
    (hf : GeneralPosition e f) {ψ : Vec q} (hψ : ψ ∈ solution e (prodRows e f)) :
    ∃ c : Finset I → Finset (I × V) → Vec q,
      c ∅ ∅ = ψ ∧ (∀ F, OnFaces (W f) ∅ (flags e F) F.card (c F)) ∧
        ∀ F, bd (c F) = faces c F := by
  refine Filling.coherent_chains (flags_mono e) ?_ (fun _ hF => h.fills hq hf hF) ?_
  · intro i
    obtain ⟨x, hx, hsum⟩ := singleton_solution hq hf i hψ
    rw [← hsum]
    refine Filling.singleton_lift (e i) (fun v => (i,v)) x ?_ (fun v _ => hx v)
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _, mem_singleton_self _, hv⟩
  · rw [W_empty]
    exact Submodule.mem_top

private theorem ordered_le_span (hp : Monotone (@Prod.fst I V)) (h : NoObstruction q e)
    (hq : Good q) (hf : GeneralPosition e f) :
    solution e (prodRows e f) ≤ Submodule.span ℂ
      {ψ | ψ ∈ solution e (prodRows e f) ∧ ∃ z, pureState z = ψ} := by
  intro ψ hψ
  obtain ⟨c, hzero, hon, hb⟩ := lift_solution h hq hf hψ
  have hs (F : Finset I) (T : Finset (I × V)) (ht : c F T ≠ 0) : T.image Prod.fst ⊆ F := by
    intro i hi
    obtain ⟨t, hT, rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp (((hon F).support T ht).1 hT)).2.1
  rw [← hzero, ← aggregate_recover hp hs hb univ]
  refine Submodule.sum_mem _ ?_
  intro T hT
  by_cases hz : c univ T = 0
  · rw [hz]
    exact Submodule.zero_mem _
  have hc : c univ T ∈ W f T := by
    simpa only [empty_union] using (hon univ).local_mem T
  exact W_le_prod ((hon univ).support T hz).1 (mem_filter.mp hT).2.1 hc

end Ordered

/-- If there is no admissible obstruction, product solutions span the whole
joint kernel of the product clauses. -/
theorem NoObstruction.prodSpanned (h : NoObstruction q e) (hq : Good q)
    (hf : GeneralPosition e f) :
    Spanned e (prodRows e f) := by
  obtain ⟨oI, oIV, hp⟩ := exists_flag_order I V
  exact le_antisymm (ordered_le_span hp h hq hf)
    (Submodule.span_le.mpr fun _ hψ => hψ.1)

end Quantum3SAT.LocalDim
