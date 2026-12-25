/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/
module

public import Quantum3SAT.ScoreTimeBounds

/-! # Length bounds for the safe exploration regime -/
@[expose] public section
open Filter
namespace Quantum3SAT
variable {n m H i : ℕ} {B : ℝ}

theorem Safe.m_pos (hs : Safe n m H) : 0 < m := by
  have := hs.n_pos
  obtain ⟨hl, _, _⟩ := hs.integer_bounds
  omega

theorem Safe.m_le_n (hs : Safe n m H) : m ≤ n := by
  obtain ⟨_, hu, _⟩ := hs.integer_bounds
  omega

theorem Safe.h_le_two_mul (hs : Safe n m H) : H ≤ 2 * m := by
  obtain ⟨hl, _, hh⟩ := hs.integer_bounds
  omega

theorem Safe.chain_le (hs : Safe n m H) : ((3*m+H : ℕ) : ℝ) ≤ 5 * n := by
  have h := hs.h_le_two_mul
  have h' := hs.m_le_n
  exact_mod_cast (show 3*m+H ≤ 5*n by omega)

end Quantum3SAT
