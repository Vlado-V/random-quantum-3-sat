/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ProductProofDefs
public import Quantum3SAT.ProductProofCubicDefs
public import Quantum3SAT.Incidence

/-!
# Checking the qubit bound only on admissible subfamilies

A subfamily is admissible when no site has degree two. The bound on heavy
sites need only be imposed on these subfamilies. For the deletion used in a
slice, the erased site occurs in at most one of the retained clauses, so an
admissible subfamily after erasure was already admissible before it.
-/

@[expose] public section
open Finset
namespace Quantum3SAT
variable {I J V : Type} [Fintype V] [DecidableEq V] {e : I → Finset V}

/-- Bound the number of sites of degree at least three on each admissible
subfamily of size at least two. -/
def AdmissibleBound (e : I → Finset V) : Prop :=
  ∀ S : Finset I, 2 ≤ S.card → (∀ v, deg e S v ≠ 2) → (heavy e S).card + 2 ≤ S.card

theorem Sparse.admissibleBound (hs : Sparse e) : AdmissibleBound e :=
  fun S hS _ => hs S hS

/-- A numerical condition on the number of heavy sites and clauses in each
admissible subfamily. Both the dimension bound and the spanning obstruction
are of this form. -/
def OnAdmissible (R : ℕ → ℕ → Prop) (e : I → Finset V) : Prop :=
  ∀ S : Finset I, 2 ≤ S.card → (∀ v, deg e S v ≠ 2) → R (heavy e S).card S.card

namespace OnAdmissible
variable {R : ℕ → ℕ → Prop}

theorem comp (hs : OnAdmissible R e) (a : J ↪ I) : OnAdmissible R (e ∘ a) := by
  intro S hS hd
  simp only [deg_comp] at hd
  rw [heavy_comp]
  simpa only [card_map] using hs (S.map a) (by simpa only [card_map] using hS) hd

/-- Erasure at a site belonging to at most one retained clause. -/
theorem erase (hs : OnAdmissible R e) (v : V)
    (hu : ∀ i j, v ∈ e i → v ∈ e j → i = j) : OnAdmissible R (eraseSite e v) := by
  intro S hS hd
  have hdeg : ∀ w, w ≠ v → deg (eraseSite e v) S w = deg e S w := by
    intro w hw
    simp [deg, eraseSite, hw]
  have hle : deg e S v ≤ 1 := card_le_one.mpr
    (fun i hi j hj => hu i j (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have he : ∀ w, deg e S w ≠ 2 := by
    intro w
    by_cases hw : w = v
    · subst w
      omega
    · rw [← hdeg w hw]
      exact hd w
  have heq : heavy (eraseSite e v) S = heavy e S := by
    ext w
    by_cases hw : w = v
    · subst w
      have hn : ¬ 3 ≤ deg e S v := by omega
      simp only [heavy, mem_filter, hn, and_false, iff_false]
      simp [deg, eraseSite]
    · simp only [heavy, mem_filter, hdeg w hw]
  rw [heq]
  exact hs S hS he

/-- At a site with at most two incident clauses, discarding one of them
leaves at most one incidence to erase. The case `i = j` is allowed. -/
theorem skip (hs : OnAdmissible R e) (v : V) (i j : I)
    (h : ∀ k, v ∈ e k → k = i ∨ k = j) : OnAdmissible R (skipSite e v i) := by
  let a := Function.Embedding.subtype (· ≠ i)
  apply (hs.comp a).erase v
  intro b c hb hc
  have hb' := (h b.val hb).resolve_left b.property
  have hc' := (h c.val hc).resolve_left c.property
  exact Subtype.ext (hb'.trans hc'.symm)

end OnAdmissible

namespace AdmissibleBound

theorem comp (hs : AdmissibleBound e) (a : J ↪ I) : AdmissibleBound (e ∘ a) :=
  OnAdmissible.comp (R := fun b m => b + 2 ≤ m) hs a

theorem erase (hs : AdmissibleBound e) (v : V)
    (hu : ∀ i j, v ∈ e i → v ∈ e j → i = j) : AdmissibleBound (eraseSite e v) :=
  OnAdmissible.erase (R := fun b m => b + 2 ≤ m) hs v hu

theorem skip (hs : AdmissibleBound e) (v : V) (i j : I)
    (h : ∀ k, v ∈ e k → k = i ∨ k = j) : AdmissibleBound (skipSite e v i) :=
  OnAdmissible.skip (R := fun b m => b + 2 ≤ m) hs v i j h

end AdmissibleBound

namespace NoObstruction

theorem comp (hs : NoObstruction e) (a : J ↪ I) : NoObstruction (e ∘ a) :=
  OnAdmissible.comp (R := fun b m => b + 1 ≠ m) hs a

theorem erase (hs : NoObstruction e) (v : V)
    (hu : ∀ i j, v ∈ e i → v ∈ e j → i = j) : NoObstruction (eraseSite e v) :=
  OnAdmissible.erase (R := fun b m => b + 1 ≠ m) hs v hu

theorem skip (hs : NoObstruction e) (v : V) (i j : I)
    (h : ∀ k, v ∈ e k → k = i ∨ k = j) : NoObstruction (skipSite e v i) :=
  OnAdmissible.skip (R := fun b m => b + 1 ≠ m) hs v i j h

end NoObstruction

end Quantum3SAT
