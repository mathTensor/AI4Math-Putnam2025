/- -------------------------------------------------------------------------
 *
 * problem.lean
 *   Formal statement for Putnam 2025 B3
 *
 * Portions Copyright (c) 2026 MathTensor.
 * Portions Copyright (c) 2025 Numina.
 *
 * The formal problem statement in this file is adapted from or compared
 * against public MIT-licensed Lean formalizations.
 * See THIRD_PARTY_LICENSES.md for copyright and license notices.
 *
 * IDENTIFICATION
 *   Putnam2025/B3/problem.lean
 *
 * -------------------------------------------------------------------------
-/

import Mathlib
set_option maxHeartbeats 0
open Classical

theorem putnam_2025_b3 (S : Set ℕ)
  (hS : S.Nonempty)
  (_h0 : ∀ n ∈ S, 0 < n)
  (h : ∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ 2025 ^ n - 15 ^ n → d ∈ S)
  (n : ℕ)
  (hn : 0 < n):
  n ∈ S := by
  sorry
