/- -------------------------------------------------------------------------
 *
 * problem.lean
 *   Formal statement for Putnam 2025 A1
 *
 * Portions Copyright (c) 2026 MathTensor.
 * Portions Copyright (c) 2025 Numina.
 *
 * The formal problem statement in this file is adapted from or compared
 * against public MIT-licensed Lean formalizations.
 * See THIRD_PARTY_LICENSES.md for copyright and license notices.
 *
 * IDENTIFICATION
 *   Putnam2025/A1/problem.lean
 *
 * -------------------------------------------------------------------------
-/

import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open Classical

theorem putnam_2025_a1 (m n : ℕ → ℕ)
  (h0 : m 0 > 0 ∧ n 0 > 0 ∧ m 0 ≠ n 0)
  (hm : ∀ k : ℕ, m (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).num)
  (hn : ∀ k : ℕ, n (k + 1) = ((2 * m k + 1) / (2 * n k + 1) : ℚ).den):
  {k | ¬ (2 * m k + 1).Coprime (2 * n k + 1)}.Finite := by
  sorry
