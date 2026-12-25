/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.FanDefs
public import Quantum3SAT.FanLinearDefs

/-!
# Embedding a five-site fan

Choose any order on the three clause indices and on their common pair of
sites. Their distinct supports give three distinct remaining sites, all
outside the pair.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {n m : ℕ} {w : Fin m → Triple n}

/-- Extract the canonical five-site configuration from an indexed fan. -/
theorem Fan.exists_embedding (h : Fan w) :
    ∃ a : Fin 3 ↪ Fin m, ∃ b : Flower.Site ↪ Fin n,
      ∀ i, supports w (a i) = (Flower.edge i).map b := by
  obtain ⟨S, hS, P, hP, hs, hinj⟩ := h
  have hcard : Fintype.card ↥S = 3 := (Fintype.card_coe S).trans (mem_powersetCard.mp hS).2
  let a₀ := (Fintype.equivFinOfCardEq hcard).symm
  let a : Fin 3 ↪ Fin m := a₀.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have ha (i : Fin 3) : a i ∈ S := (a₀ i).property
  have hsub (i : Fin 3) : P ⊆ supports w (a i) := hs _ (ha i)
  have hex (i : Fin 3) : ∃ v : Fin n, supports w (a i) \ P = {v} := by
    apply card_eq_one.mp
    rw [card_sdiff_of_subset (hsub i), hP,
      show (supports w (a i)).card = 3 from (w (a i)).property]
  choose c hc using hex
  have hm (i : Fin 3) : c i ∉ P := by
    have hmem : c i ∈ supports w (a i) \ P := by rw [hc]; exact mem_singleton_self _
    exact (mem_sdiff.mp hmem).2
  have heq (i : Fin 3) : supports w (a i) = P ∪ {c i} := by
    rw [← hc i, union_sdiff_of_subset (hsub i)]
  have hci : Function.Injective c := by
    intro i j hij
    apply a.injective
    apply hinj (ha i) (ha j)
    apply Subtype.ext
    change supports w (a i) = supports w (a j)
    rw [heq, heq, hij]
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hP
  let p : Fin 2 → Fin n := ![x, y]
  have hpi : Function.Injective p := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p, hxy, hxy.symm]
  have hdis (k : Fin 2) (i : Fin 3) : p k ≠ c i := by
    intro he
    apply hm i
    rw [← he]
    fin_cases k <;> simp [p]
  let b : Flower.Site ↪ Fin n := ⟨Sum.elim p c, hpi.sumElim hci hdis⟩
  refine ⟨a, b, fun i => ?_⟩
  rw [heq, Flower.edge, map_insert, map_insert, map_singleton]
  change ({x, y} : Finset _) ∪ {c i} = {x, y, c i}
  rw [insert_union, singleton_union]

end Quantum3SAT
