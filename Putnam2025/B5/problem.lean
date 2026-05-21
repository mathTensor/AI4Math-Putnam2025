/- -------------------------------------------------------------------------
 *
 * problem.lean
 *   Formal statement for Putnam 2025 B5
 *
 * Portions Copyright (c) 2026 MathTensor.
 * Portions Copyright (c) 2025 Numina.
 *
 * The formal problem statement in this file is adapted from or compared
 * against public MIT-licensed Lean formalizations.
 * See THIRD_PARTY_LICENSES.md for copyright and license notices.
 *
 * IDENTIFICATION
 *   Putnam2025/B5/problem.lean
 *
 * -------------------------------------------------------------------------
-/

import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open Finset ZMod Classical

theorem putnam_2025_b5 (p : ℕ)
  [hp : Fact p.Prime]
  (hp3 : 3 < p):
  (#{k : ZMod p | k ≠ 0 ∧ k ≠ -1 ∧ (k + 1)⁻¹.val < k⁻¹.val} : ℝ) > p / 4 - 1 := by
  sorry
