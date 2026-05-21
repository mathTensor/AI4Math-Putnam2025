import Mathlib
set_option maxHeartbeats 800000

/-! # Putnam 2025 A6 -/

/-- The canonical sequence defined by the recurrence -/
private noncomputable def bSeq : ℕ → ℤ
  | 0 => 0
  | n + 1 => 2 * (bSeq n) ^ 2 + bSeq n + 1

private lemma bSeq_zero : bSeq 0 = 0 := rfl
private lemma bSeq_succ (n : ℕ) : bSeq (n + 1) = 2 * (bSeq n) ^ 2 + bSeq n + 1 := rfl

/-- Any sequence satisfying the recurrence equals bSeq -/
private lemma b_eq_bSeq (b : ℕ → ℤ) (hb0 : b 0 = 0)
    (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1) :
    ∀ n, b n = bSeq n := by
  intro n; induction n with
  | zero => simp [bSeq, hb0]
  | succ n ih => rw [hb, ih, bSeq_succ]

/-- The transformed sequence y_n = 2 * bSeq n -/
private noncomputable def y (n : ℕ) : ℤ := 2 * bSeq n

/-- The polynomial map -/
private def F' (x : ℤ) : ℤ := x ^ 2 + x + 2

private lemma y_zero : y 0 = 0 := by simp [y, bSeq]
private lemma y_succ' (n : ℕ) : y (n + 1) = F' (y n) := by
  simp only [y, bSeq_succ, F']; ring

/-- Key factorization: F'(x) - F'(z) = (x - z)(x + z + 1) -/
private lemma F'_sub (x z : ℤ) : F' x - F' z = (x - z) * (x + z + 1) := by
  simp only [F']; ring

/-- y n is always even -/
private lemma y_even (n : ℕ) : Even (y n) := ⟨bSeq n, by simp [y]; ring⟩

/-- sum of two even numbers plus 1 is odd -/
private lemma odd_sum_add_one {a b : ℤ} (ha : Even a) (hb : Even b) :
    ¬ (2 : ℤ) ∣ (a + b + 1) := by
  obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb; omega

/-- The doubling error -/
private noncomputable def Δ (k : ℕ) : ℤ := y (2 ^ (k + 1)) - 2 * y (2 ^ k)

/-- Relation between Δ and the original b-expression -/
private lemma Δ_eq (k : ℕ) : Δ k = 2 * (bSeq (2 ^ (k + 1)) - 2 * bSeq (2 ^ k)) := by
  simp only [Δ, y]; ring

/-- Explicit small values -/
private lemma bSeq_1 : bSeq 1 = 1 := rfl
private lemma bSeq_2 : bSeq 2 = 4 := rfl
private lemma bSeq_3 : bSeq 3 = 37 := rfl
private lemma bSeq_4 : bSeq 4 = 2776 := rfl

private lemma y_1 : y 1 = 2 := by simp [y, bSeq_1]
private lemma y_2 : y 2 = 8 := by simp [y, bSeq_2]
private lemma y_4 : y 4 = 5552 := by simp [y, bSeq_4]

/-- y(n+1+m) - y(n+1) = (y(n+m) - y(n)) * (y(n+m) + y(n) + 1) -/
private lemma y_diff_step (n m : ℕ) :
    y (n + 1 + m) - y (n + 1) = (y (n + m) - y n) * (y (n + m) + y n + 1) := by
  rw [show n + 1 + m = (n + m) + 1 from by omega]
  rw [y_succ', y_succ', F'_sub]

/-- The shift lemma: v₂(y(n+1+m) - y(n+1)) = v₂(y(n+m) - y(n)) when the difference is nonzero -/
private lemma v2_y_diff_shift (n m : ℕ) (hne : y (n + m) - y n ≠ 0) :
    padicValInt 2 (y (n + 1 + m) - y (n + 1)) = padicValInt 2 (y (n + m) - y n) := by
  rw [y_diff_step]
  have hodd : ¬ (2 : ℤ) ∣ (y (n + m) + y n + 1) :=
    odd_sum_add_one (y_even (n + m)) (y_even n)
  have hne2 : y (n + m) + y n + 1 ≠ 0 := by
    intro h; exact hodd ⟨0, by omega⟩
  rw [padicValInt.mul hne hne2, padicValInt.eq_zero_of_not_dvd hodd, add_zero]

/-- The difference d(n) = y(n+m) - y(n) can be written as y(m) * u for some odd u -/
private lemma y_diff_eq_y_mul_odd (m n : ℕ) :
    ∃ u : ℤ, ¬ (2 : ℤ) ∣ u ∧ y (n + m) - y n = y m * u := by
  induction n with
  | zero => exact ⟨1, by omega, by simp [y_zero]⟩
  | succ n ih =>
    obtain ⟨u, hu_odd, hu_eq⟩ := ih
    rw [show n + 1 + m = (n + m) + 1 from by omega]
    rw [y_succ', y_succ', F'_sub]
    refine ⟨u * (y (n + m) + y n + 1), ?_, ?_⟩
    · exact (Int.prime_iff_natAbs_prime.mpr (by norm_num) |>.not_dvd_mul hu_odd
        (odd_sum_add_one (y_even (n + m)) (y_even n)))
    · rw [hu_eq]; ring

/-- The odd factor at step n: a(m, n) = y(n+m) + y(n) + 1 -/
private noncomputable def a (m n : ℕ) : ℤ := y (n + m) + y n + 1

private lemma a_odd (m n : ℕ) : ¬ (2 : ℤ) ∣ a m n :=
  odd_sum_add_one (y_even (n + m)) (y_even n)

/-- The cumulative odd multiplier: u(m, 0) = 1, u(m, n+1) = u(m, n) * a(m, n) -/
private noncomputable def u (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => u m n * a m n

private lemma u_zero (m : ℕ) : u m 0 = 1 := rfl
private lemma u_succ (m n : ℕ) : u m (n + 1) = u m n * a m n := rfl

/-- u is always odd -/
private lemma u_odd (m n : ℕ) : ¬ (2 : ℤ) ∣ u m n := by
  induction n with
  | zero => simp [u_zero]
  | succ n ih =>
    rw [u_succ]
    exact (Int.prime_iff_natAbs_prime.mpr (by norm_num)).not_dvd_mul ih (a_odd m n)


/-- y(n + m) - y(n) = y(m) * u(m, n) -/
private lemma y_diff_eq (m n : ℕ) : y (n + m) - y n = y m * u m n := by
  induction n with
  | zero => simp [y_zero, u_zero]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 from by omega]
    rw [y_succ', y_succ', F'_sub, u_succ]
    simp only [a]
    rw [ih]; ring

/-- Δ(k) = y(2^k) * (u(2^k, 2^k) - 1) -/
private lemma Δ_eq_y_mul (k : ℕ) : Δ k = y (2 ^ k) * (u (2 ^ k) (2 ^ k) - 1) := by
  simp only [Δ]
  rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k from by ring]
  have h := y_diff_eq (2 ^ k) (2 ^ k)
  linarith

/-- y(n) ≥ 0 for all n -/
private lemma y_nonneg (n : ℕ) : 0 ≤ y n := by
  induction n with
  | zero => simp [y_zero]
  | succ n ih => rw [y_succ']; simp only [F']; nlinarith

/-- y is strictly positive for n ≥ 1 -/
private lemma y_pos (n : ℕ) (hn : 1 ≤ n) : 0 < y n := by
  cases n with
  | zero => omega
  | succ n => rw [y_succ']; simp only [F']; have := y_nonneg n; nlinarith

/-- y(2^k) ≠ 0 for k ≥ 1 -/
private lemma y_pow_ne_zero (k : ℕ) (_hk : 1 ≤ k) : y (2 ^ k) ≠ 0 := by
  exact ne_of_gt (y_pos (2 ^ k) (Nat.one_le_two_pow))

private lemma a_pos (m n : ℕ) : 0 < a m n := by
  simp only [a]; have := y_nonneg (n + m); have := y_nonneg n; linarith

private lemma u_pos (m n : ℕ) : 0 < u m n := by
  induction n with
  | zero => simp [u_zero]
  | succ n ih => rw [u_succ]; exact mul_pos ih (a_pos m n)

/-- y(2^{k+1}) = y(2^k) * (1 + u(2^k, 2^k)) -/
private lemma y_pow_succ (k : ℕ) :
    y (2 ^ (k + 1)) = y (2 ^ k) * (1 + u (2 ^ k) (2 ^ k)) := by
  have h := y_diff_eq (2 ^ k) (2 ^ k)
  rw [show 2 ^ k + 2 ^ k = 2 ^ (k + 1) from by ring] at h
  have h0 := congr_arg (· + y (2 ^ k)) h
  simp at h0; linarith

/-- 2^(k+1) ∣ y(2^k) for k ≥ 1 -/
private lemma pow_dvd_y (k : ℕ) (hk : 1 ≤ k) : (2 ^ (k + 1) : ℤ) ∣ y (2 ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [y_pow_succ]
    by_cases hk' : k = 0
    · subst hk'; norm_num [y, bSeq, u, a]
    · have hk1 : 1 ≤ k := by omega
      have ih' := ih hk1
      obtain ⟨c, hc⟩ : (2 : ℤ) ∣ (1 + u (2 ^ k) (2 ^ k)) := by
        have := u_odd (2 ^ k) (2 ^ k); omega
      rw [hc]
      -- Goal: 2^(k+2) | y(2^k) * (2*c)
      -- y(2^k) * (2*c) = 2 * c * y(2^k) after ring, need 2^(k+1) * 2 | this
      obtain ⟨d, hd⟩ := ih'
      exact ⟨c * d, by rw [hd]; ring⟩

/-- 2^(k+2) ∣ y(2^k) for k ≥ 1 (i.e., v₂(y(2^k)) ≥ k+2) -/
private lemma pow_dvd_y_strong (k : ℕ) (hk : 1 ≤ k) : (2 ^ (k + 2) : ℤ) ∣ y (2 ^ k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [y_pow_succ]
    by_cases hk' : k = 0
    · subst hk'; norm_num [y, bSeq, u, a]
    · have hk1 : 1 ≤ k := by omega
      have ih' := ih hk1
      obtain ⟨c, hc⟩ : (2 : ℤ) ∣ (1 + u (2 ^ k) (2 ^ k)) := by
        have := u_odd (2 ^ k) (2 ^ k); omega
      rw [hc]
      obtain ⟨d, hd⟩ := ih'
      exact ⟨c * d, by rw [hd]; ring⟩

/-- y(n+m) - y(n) is divisible by y(m) -/
private lemma y_diff_dvd (m n : ℕ) : y m ∣ (y (n + m) - y n) :=
  ⟨u m n, (y_diff_eq m n)⟩

/-- a(2m, j) - a(m, j) = y(j + 2m) - y(j + m), divisible by y(m) -/
private lemma a_double_sub (k j : ℕ) :
    a (2 ^ (k + 1)) j - a (2 ^ k) j = y (j + 2 ^ (k + 1)) - y (j + 2 ^ k) := by
  simp only [a]; ring

/-- a(M, j+m) - a(M, j) = (y(j+M+m) - y(j+M)) + (y(j+m) - y(j)), where M = 2m -/
private lemma a_shift_sub (k j : ℕ) :
    a (2 ^ (k + 1)) (j + 2 ^ k) - a (2 ^ (k + 1)) j =
    (y (j + 2 ^ k + 2 ^ (k + 1)) - y (j + 2 ^ (k + 1))) +
    (y (j + 2 ^ k) - y j) := by
  simp only [a]; ring


/-- The key congruence: a(2m, j) ≡ a(m, j) mod 2^(k+2) -/
private lemma a_double_congr (k j : ℕ) (hk : 1 ≤ k) :
    a (2 ^ (k + 1)) j ≡ a (2 ^ k) j [ZMOD (2 ^ (k + 2) : ℤ)] := by
  have h := a_double_sub k j
  have hdvd : y (2 ^ k) ∣ (y (j + 2 ^ (k + 1)) - y (j + 2 ^ k)) := by
    rw [show j + 2 ^ (k + 1) = (j + 2 ^ k) + 2 ^ k from by ring]
    exact y_diff_dvd (2 ^ k) (j + 2 ^ k)
  have hpow := pow_dvd_y_strong k hk
  -- a(m,j) ≡ a(2m,j) because their difference is divisible by 2^(k+2)
  suffices h2 : (2 ^ (k + 2) : ℤ) ∣ (a (2 ^ (k + 1)) j - a (2 ^ k) j) by
    rw [Int.modEq_iff_dvd]
    have : a (2 ^ k) j - a (2 ^ (k + 1)) j = -(a (2 ^ (k + 1)) j - a (2 ^ k) j) := by ring
    rw [this]; exact dvd_neg.mpr h2
  rw [h]; exact dvd_trans hpow hdvd

/-- The key congruence: a(2m, j+m) ≡ a(2m, j) mod 2^(k+2) -/
private lemma a_shift_congr (k j : ℕ) (hk : 1 ≤ k) :
    a (2 ^ (k + 1)) (j + 2 ^ k) ≡
    a (2 ^ (k + 1)) j [ZMOD (2 ^ (k + 2) : ℤ)] := by
  have h := a_shift_sub k j
  have hpow := pow_dvd_y_strong k hk
  have h1 : y (2 ^ k) ∣ (y (j + 2 ^ k + 2 ^ (k + 1)) - y (j + 2 ^ (k + 1))) := by
    rw [show j + 2 ^ k + 2 ^ (k + 1) = (j + 2 ^ (k + 1)) + 2 ^ k from by ring]
    exact y_diff_dvd (2 ^ k) (j + 2 ^ (k + 1))
  have h2' : y (2 ^ k) ∣ (y (j + 2 ^ k) - y j) :=
    y_diff_dvd (2 ^ k) j
  suffices h3 : (2 ^ (k + 2) : ℤ) ∣
      (a (2 ^ (k + 1)) (j + 2 ^ k) - a (2 ^ (k + 1)) j) by
    rw [Int.modEq_iff_dvd]
    have : a (2 ^ (k + 1)) j - a (2 ^ (k + 1)) (j + 2 ^ k) =
        -(a (2 ^ (k + 1)) (j + 2 ^ k) - a (2 ^ (k + 1)) j) := by ring
    rw [this]; exact dvd_neg.mpr h3
  rw [h]; exact dvd_trans hpow (dvd_add h1 h2')

/-- Stronger shift congruence: a(2m, j+m) ≡ a(2m, j) mod 2^(k+3) -/
private lemma a_shift_congr_strong (k j : ℕ) (hk : 1 ≤ k) :
    a (2 ^ (k + 1)) (j + 2 ^ k) ≡
    a (2 ^ (k + 1)) j [ZMOD (2 ^ (k + 3) : ℤ)] := by
  have h := a_shift_sub k j
  -- a(M, j+m) - a(M, j) = (y(j+m+M) - y(j+M)) + (y(j+m) - y(j))
  -- = y(m) * u(m, j+M) + y(m) * u(m, j) = y(m) * (u(m, j+M) + u(m, j))
  have h1 : y (j + 2 ^ k + 2 ^ (k + 1)) - y (j + 2 ^ (k + 1)) =
      y (2 ^ k) * u (2 ^ k) (j + 2 ^ (k + 1)) := by
    rw [show j + 2 ^ k + 2 ^ (k + 1) = (j + 2 ^ (k + 1)) + 2 ^ k from by ring]
    exact y_diff_eq (2 ^ k) (j + 2 ^ (k + 1))
  have h2' : y (j + 2 ^ k) - y j = y (2 ^ k) * u (2 ^ k) j :=
    y_diff_eq (2 ^ k) j
  -- Sum is y(m) * (u(m, j+M) + u(m, j))
  have hsum : a (2 ^ (k + 1)) (j + 2 ^ k) - a (2 ^ (k + 1)) j =
      y (2 ^ k) * (u (2 ^ k) (j + 2 ^ (k + 1)) + u (2 ^ k) j) := by
    rw [h, h1, h2']; ring
  -- u(m, j+M) + u(m, j) is even (odd + odd)
  have heven : (2 : ℤ) ∣ (u (2 ^ k) (j + 2 ^ (k + 1)) + u (2 ^ k) j) := by
    have := u_odd (2 ^ k) (j + 2 ^ (k + 1))
    have := u_odd (2 ^ k) j
    omega
  -- 2^(k+3) = 2 * 2^(k+2) and 2^(k+2) | y(2^k)
  have hpow := pow_dvd_y_strong k hk  -- 2^(k+2) | y(2^k)
  suffices hdvd : (2 ^ (k + 3) : ℤ) ∣ (a (2 ^ (k + 1)) (j + 2 ^ k) - a (2 ^ (k + 1)) j) by
    rw [Int.modEq_iff_dvd]
    have : a (2 ^ (k + 1)) j - a (2 ^ (k + 1)) (j + 2 ^ k) =
        -(a (2 ^ (k + 1)) (j + 2 ^ k) - a (2 ^ (k + 1)) j) := by ring
    rw [this]; exact dvd_neg.mpr hdvd
  rw [hsum]
  obtain ⟨c, hc⟩ := heven
  obtain ⟨d, hd⟩ := hpow
  rw [hc, hd]
  exact ⟨d * c, by ring⟩

/-- Product congruence for shifted indices -/
private lemma u_second_half_congr (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    u (2 ^ (k + 1)) (2 ^ k + n) ≡
    u (2 ^ (k + 1)) (2 ^ k) * u (2 ^ (k + 1)) n [ZMOD (2 ^ (k + 2) : ℤ)] := by
  induction n with
  | zero => simp [u_zero, mul_one]
  | succ n ih =>
    rw [show 2 ^ k + (n + 1) = (2 ^ k + n) + 1 from by omega]
    rw [u_succ, u_succ]
    -- Goal: u M (m+n) * a M (m+n) ≡ u M m * (u M n * a M n)
    have ha : a (2 ^ (k + 1)) (2 ^ k + n) ≡
        a (2 ^ (k + 1)) n [ZMOD (2 ^ (k + 2) : ℤ)] := by
      rw [show 2 ^ k + n = n + 2 ^ k from by omega]; exact a_shift_congr k n hk
    calc u (2 ^ (k + 1)) (2 ^ k + n) * a (2 ^ (k + 1)) (2 ^ k + n)
        ≡ u (2 ^ (k + 1)) (2 ^ k) * u (2 ^ (k + 1)) n *
          a (2 ^ (k + 1)) (2 ^ k + n) [ZMOD (2 ^ (k + 2) : ℤ)] :=
          ih.mul_right _
      _ ≡ u (2 ^ (k + 1)) (2 ^ k) * u (2 ^ (k + 1)) n *
          a (2 ^ (k + 1)) n [ZMOD (2 ^ (k + 2) : ℤ)] :=
          ha.mul_left _
      _ = u (2 ^ (k + 1)) (2 ^ k) * (u (2 ^ (k + 1)) n * a (2 ^ (k + 1)) n) := by ring

/-- u(2m, n) ≡ u(m, n) mod 2^(k+2) -/
private lemma u_double_congr (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    u (2 ^ (k + 1)) n ≡ u (2 ^ k) n [ZMOD (2 ^ (k + 2) : ℤ)] := by
  induction n with
  | zero => simp [u_zero]
  | succ n ih =>
    rw [u_succ, u_succ]
    exact ih.mul (a_double_congr k n hk)

/-- u(2m, 2m) ≡ u(m, m)² mod 2^(k+2) for m = 2^k, k ≥ 1 -/
private lemma u_double_congr_square (k : ℕ) (hk : 1 ≤ k) :
    u (2 ^ (k + 1)) (2 ^ (k + 1)) ≡
    (u (2 ^ k) (2 ^ k)) ^ 2 [ZMOD (2 ^ (k + 2) : ℤ)] := by
  have h2 : u (2 ^ (k + 1)) (2 ^ (k + 1)) = u (2 ^ (k + 1)) (2 ^ k + 2 ^ k) := by
    congr 1; omega
  rw [h2]
  calc u (2 ^ (k + 1)) (2 ^ k + 2 ^ k)
      ≡ u (2 ^ (k + 1)) (2 ^ k) * u (2 ^ (k + 1)) (2 ^ k) [ZMOD (2 ^ (k + 2) : ℤ)] :=
        u_second_half_congr k hk (2 ^ k)
    _ ≡ u (2 ^ k) (2 ^ k) * u (2 ^ k) (2 ^ k) [ZMOD (2 ^ (k + 2) : ℤ)] :=
        (u_double_congr k hk (2 ^ k)).mul (u_double_congr k hk (2 ^ k))
    _ = (u (2 ^ k) (2 ^ k)) ^ 2 := by ring

/-- Product congruence for shifted indices, strong version mod 2^(k+3) -/
private lemma u_second_half_congr_strong (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    u (2 ^ (k + 1)) (2 ^ k + n) ≡
    u (2 ^ (k + 1)) (2 ^ k) * u (2 ^ (k + 1)) n [ZMOD (2 ^ (k + 3) : ℤ)] := by
  induction n with
  | zero => simp [u_zero, mul_one]
  | succ n ih =>
    rw [show 2 ^ k + (n + 1) = (2 ^ k + n) + 1 from by omega]
    rw [u_succ, u_succ]
    have ha : a (2 ^ (k + 1)) (2 ^ k + n) ≡
        a (2 ^ (k + 1)) n [ZMOD (2 ^ (k + 3) : ℤ)] := by
      rw [show 2 ^ k + n = n + 2 ^ k from by omega]; exact a_shift_congr_strong k n hk
    calc u (2 ^ (k + 1)) (2 ^ k + n) * a (2 ^ (k + 1)) (2 ^ k + n)
        ≡ u (2 ^ (k + 1)) (2 ^ k) * u (2 ^ (k + 1)) n *
          a (2 ^ (k + 1)) (2 ^ k + n) [ZMOD (2 ^ (k + 3) : ℤ)] :=
          ih.mul_right _
      _ ≡ u (2 ^ (k + 1)) (2 ^ k) * u (2 ^ (k + 1)) n *
          a (2 ^ (k + 1)) n [ZMOD (2 ^ (k + 3) : ℤ)] :=
          ha.mul_left _
      _ = u (2 ^ (k + 1)) (2 ^ k) * (u (2 ^ (k + 1)) n * a (2 ^ (k + 1)) n) := by ring

/-- u(2m, 2m) ≡ u(m, m)² mod 2^(k+3) for m = 2^k, k ≥ 1 -/
private lemma u_double_congr_square_strong (k : ℕ) (hk : 1 ≤ k) :
    u (2 ^ (k + 1)) (2 ^ (k + 1)) ≡
    (u (2 ^ k) (2 ^ k)) ^ 2 [ZMOD (2 ^ (k + 3) : ℤ)] := by
  have h2 : u (2 ^ (k + 1)) (2 ^ (k + 1)) = u (2 ^ (k + 1)) (2 ^ k + 2 ^ k) := by
    congr 1; omega
  rw [h2]
  -- u(M, m+m) ≡ u(M, m) * u(M, m) mod 2^(k+3) from strong shift
  -- u(M, m) ≡ u(m, m) mod 2^(k+2) from a_double_congr
  -- The product: u(M,m)*u(M,m) - u(m,m)^2 = u(M,m)*(u(M,m) - u(m,m)) + u(m,m)*(u(M,m) - u(m,m))
  --  = (u(M,m) + u(m,m)) * (u(M,m) - u(m,m))
  -- u(M,m) + u(m,m) is even (odd + odd), u(M,m) - u(m,m) divisible by 2^(k+2)
  -- So product divisible by 2 * 2^(k+2) = 2^(k+3)
  have hsplit := u_second_half_congr_strong k hk (2 ^ k)
  have hdouble := u_double_congr k hk (2 ^ k)
  -- u(M, m) ≡ u(m, m) mod 2^(k+2)
  -- Need: u(M,m)^2 ≡ u(m,m)^2 mod 2^(k+3)
  have hsq : u (2 ^ (k + 1)) (2 ^ k) * u (2 ^ (k + 1)) (2 ^ k) ≡
      (u (2 ^ k) (2 ^ k)) ^ 2 [ZMOD (2 ^ (k + 3) : ℤ)] := by
    -- u(M,m)^2 - u(m,m)^2 = (u(M,m) - u(m,m)) * (u(M,m) + u(m,m))
    rw [Int.modEq_iff_dvd]
    have hd : (2 ^ (k + 2) : ℤ) ∣ (u (2 ^ k) (2 ^ k) - u (2 ^ (k + 1)) (2 ^ k)) := by
      rw [← Int.modEq_iff_dvd]; exact hdouble
    have heven : (2 : ℤ) ∣ (u (2 ^ k) (2 ^ k) + u (2 ^ (k + 1)) (2 ^ k)) := by
      have := u_odd (2 ^ k) (2 ^ k)
      have := u_odd (2 ^ (k + 1)) (2 ^ k)
      omega
    obtain ⟨c, hc⟩ := hd
    obtain ⟨d, hd'⟩ := heven
    have : (u (2 ^ k) (2 ^ k)) ^ 2 - u (2 ^ (k + 1)) (2 ^ k) * u (2 ^ (k + 1)) (2 ^ k) =
        (u (2 ^ k) (2 ^ k) - u (2 ^ (k + 1)) (2 ^ k)) *
        (u (2 ^ k) (2 ^ k) + u (2 ^ (k + 1)) (2 ^ k)) := by ring
    rw [this, hc, hd']
    exact ⟨c * d, by ring⟩
  calc u (2 ^ (k + 1)) (2 ^ k + 2 ^ k)
      ≡ u (2 ^ (k + 1)) (2 ^ k) * u (2 ^ (k + 1)) (2 ^ k) [ZMOD (2 ^ (k + 3) : ℤ)] :=
        hsplit
    _ ≡ (u (2 ^ k) (2 ^ k)) ^ 2 [ZMOD (2 ^ (k + 3) : ℤ)] := hsq

/-- For U odd with U ≡ 1 mod 4 and U ≠ 1: v₂(U² - 1) = v₂(U - 1) + 1 -/
private lemma v2_sq_sub_one (U : ℤ) (_hodd : ¬ (2 : ℤ) ∣ U) (hmod4 : (4 : ℤ) ∣ (U - 1))
    (hne : U ≠ 1) :
    padicValInt 2 (U ^ 2 - 1) = padicValInt 2 (U - 1) + 1 := by
  have hfac : U ^ 2 - 1 = (U - 1) * (U + 1) := by ring
  obtain ⟨t, ht⟩ := hmod4
  have hU : U = 4 * t + 1 := by linarith
  have ht_ne : t ≠ 0 := by omega
  have hU1_ne : U - 1 ≠ 0 := by omega
  have hU2_ne : U + 1 ≠ 0 := by omega
  rw [hfac, padicValInt.mul hU1_ne hU2_ne]
  -- Now show padicValInt 2 (U + 1) = 1
  have hU1 : U + 1 = 2 * (2 * t + 1) := by linarith
  have hodd2 : ¬ (2 : ℤ) ∣ (2 * t + 1) := by omega
  have hne2 : (2 * t + 1 : ℤ) ≠ 0 := by omega
  rw [hU1, padicValInt.mul (by norm_num : (2 : ℤ) ≠ 0) hne2,
      padicValInt.eq_zero_of_not_dvd hodd2]
  norm_num [padicValInt]

/-- y(n) mod 4 alternates: 0, 2, 0, 2, ... -/
private lemma y_mod4 (n : ℕ) : (4 : ℤ) ∣ (y n - if Even n then 0 else 2) := by
  induction n with
  | zero => simp [y_zero]
  | succ n ih =>
    rw [y_succ']
    simp only [F']
    by_cases hn : Even n
    · -- n even, n+1 odd
      have hn1 : ¬ Even (n + 1) := Nat.even_add_one.not.mpr (not_not.mpr hn)
      simp only [hn, hn1, ite_true, ite_false] at ih ⊢
      obtain ⟨c, hc⟩ := ih
      have hy : y n = 4 * c := by linarith
      exact ⟨4 * c ^ 2 + c, by rw [hy]; ring⟩
    · -- n odd, n+1 even
      have hn1 : Even (n + 1) := Nat.even_add_one.mpr hn
      simp only [hn, hn1, ite_true, ite_false] at ih ⊢
      obtain ⟨c, hc⟩ := ih
      have hy : y n = 4 * c + 2 := by linarith
      exact ⟨4 * c ^ 2 + 5 * c + 2, by rw [hy]; ring⟩

/-- 4 ∣ (y(j+m) + y(j)) when m is even -/
private lemma four_dvd_y_sum (m j : ℕ) (hm : 2 ∣ m) :
    (4 : ℤ) ∣ (y (j + m) + y j) := by
  have h1 := y_mod4 (j + m)
  have h2 := y_mod4 j
  have hm_even : Even m := even_iff_two_dvd.mpr hm
  have hparity : Even (j + m) ↔ Even j := by
    constructor
    · intro h; rwa [Nat.even_add, iff_true_intro hm_even, iff_true] at h
    · intro h; rwa [Nat.even_add, iff_true_intro hm_even, iff_true]
  by_cases hj : Even j
  · have hjm : Even (j + m) := hparity.mpr hj
    simp only [hj, hjm, ite_true, sub_zero] at h1 h2
    exact dvd_add h1 h2
  · have hjm : ¬ Even (j + m) := fun h => hj (hparity.mp h)
    simp only [hj, hjm, ite_false] at h1 h2
    obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
    exact ⟨c1 + c2 + 1, by linarith⟩

/-- For even m: a(m, j) ≡ 1 mod 4 -/
private lemma a_mod4 (m j : ℕ) (hm : 2 ∣ m) :
    a m j ≡ 1 [ZMOD (4 : ℤ)] := by
  simp only [a]
  rw [Int.modEq_iff_dvd]
  have h := four_dvd_y_sum m j hm
  obtain ⟨c, hc⟩ := h
  exact ⟨-c, by linarith⟩

/-- u(m, n) ≡ 1 mod 4 for even m -/
private lemma u_mod4_general (m n : ℕ) (hm : 2 ∣ m) :
    u m n ≡ 1 [ZMOD (4 : ℤ)] := by
  induction n with
  | zero => simp [u_zero, Int.ModEq]
  | succ n ih =>
    rw [u_succ]
    exact ih.mul (a_mod4 m n hm)

/-- u(m, m) ≡ 1 mod 4 for m = 2^k, k ≥ 1 -/
private lemma u_mod4 (k : ℕ) (hk : 1 ≤ k) :
    (4 : ℤ) ∣ (u (2 ^ k) (2 ^ k) - 1) := by
  have hm : 2 ∣ 2 ^ k := ⟨2 ^ (k - 1), by
    cases k with | zero => omega | succ k => simp [pow_succ]; ring⟩
  have h := u_mod4_general (2 ^ k) (2 ^ k) hm
  rwa [Int.modEq_comm, Int.modEq_iff_dvd] at h

/-- v₂(1 + u(2^k, 2^k)) = 1 for k ≥ 1 -/
private lemma v2_one_plus_u (k : ℕ) (hk : 1 ≤ k) :
    padicValInt 2 (1 + u (2 ^ k) (2 ^ k)) = 1 := by
  have hmod := u_mod4 k hk
  obtain ⟨t, ht⟩ := hmod
  have h1u : 1 + u (2 ^ k) (2 ^ k) = 2 * (2 * t + 1) := by linarith
  have hodd2 : ¬ (2 : ℤ) ∣ (2 * t + 1) := by omega
  have hne : (2 * t + 1 : ℤ) ≠ 0 := by omega
  rw [h1u, padicValInt.mul (by norm_num : (2 : ℤ) ≠ 0) hne,
      padicValInt.eq_zero_of_not_dvd hodd2]
  norm_num [padicValInt]

/-- v₂(y(2^k)) = k + 2 for k ≥ 1 -/
private lemma v2_y_pow (k : ℕ) (hk : 1 ≤ k) :
    padicValInt 2 (y (2 ^ k)) = k + 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk' : k = 0
    · subst hk'; norm_num; show padicValInt 2 (y 2) = 3; rw [y_2]
      have : (8 : ℤ) = 2 * (2 * (2 * 1)) := by norm_num
      rw [this]
      have h2ne : (2 : ℤ) ≠ 0 := by norm_num
      rw [padicValInt.mul h2ne (by norm_num), padicValInt.mul h2ne (by norm_num),
          padicValInt.mul h2ne (by norm_num)]
      simp [padicValInt.eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℤ) ∣ 1)]
      norm_num [padicValInt]
    · have hk1 : 1 ≤ k := by omega
      have hu_ne : (1 + u (2 ^ k) (2 ^ k) : ℤ) ≠ 0 := by
        have := u_pos (2 ^ k) (2 ^ k); omega
      rw [y_pow_succ, padicValInt.mul (y_pow_ne_zero k hk1) (by omega)]
      rw [ih hk1, v2_one_plus_u k hk1]

/-- If v₂(y) = n and 2^(n+1) ∣ (x - y), then v₂(x) = n -/
private lemma v2_transfer {x y : ℤ} {n : ℕ} (hxy : (2 ^ (n + 1) : ℤ) ∣ (x - y))
    (hy : padicValInt 2 y = n) (hy_ne : y ≠ 0) : padicValInt 2 x = n := by
  -- x = y + 2^(n+1) * q
  obtain ⟨q, hq⟩ := hxy
  have hx : x = y + 2 ^ (n + 1) * q := by linarith
  -- v₂(y) = n means 2^n | y but ¬ 2^(n+1) | y
  have hyn : (2 ^ n : ℤ) ∣ y := by
    have h := padicValInt_dvd (p := 2) y
    rw [hy] at h; exact_mod_cast h
  -- y = 2^n * r with r odd
  obtain ⟨r, hr⟩ := hyn
  have hr_odd : ¬ (2 : ℤ) ∣ r := by
    intro ⟨s, hs⟩
    have hyeq : y = 2 ^ (n + 1) * s := by rw [hr, hs, pow_succ]; ring
    have hs_ne : s ≠ 0 := by intro h; rw [hyeq, h, mul_zero] at hy_ne; exact hy_ne rfl
    have : padicValInt 2 y ≥ n + 1 := by
      rw [hyeq, padicValInt.mul (pow_ne_zero (n + 1) (by norm_num)) hs_ne]
      rw [show (2 : ℤ) ^ (n + 1) = ((2 ^ (n + 1) : ℕ) : ℤ) from by push_cast; rfl]
      simp [padicValInt]
    omega
  -- x = 2^n * (r + 2*q)
  have hx2 : x = 2 ^ n * (r + 2 * q) := by rw [hx, hr, pow_succ]; ring
  have hx_ne : x ≠ 0 := by
    rw [hx2]; intro h
    have := mul_eq_zero.mp h
    rcases this with h1 | h1
    · exact (pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0)) h1
    · have : (2 : ℤ) ∣ r := ⟨-q, by linarith⟩; exact hr_odd this
  have hr2_odd : ¬ (2 : ℤ) ∣ (r + 2 * q) := by
    intro ⟨s, hs⟩; exact hr_odd ⟨s - q, by linarith⟩
  -- v₂(x) = v₂(2^n * (r + 2q)) = n + v₂(r + 2q) = n + 0 = n
  have hne2 : r + 2 * q ≠ 0 := by intro h; exact hr2_odd ⟨0, by omega⟩
  rw [hx2, padicValInt.mul (pow_ne_zero n (by norm_num)) hne2,
      padicValInt.eq_zero_of_not_dvd hr2_odd]
  rw [show (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) from by push_cast; rfl]
  simp [padicValInt]

/-- v₂(u(2^k, 2^k) - 1) = k + 1 for k ≥ 1 -/
private lemma v2_u_sub_one (k : ℕ) (hk : 1 ≤ k) :
    padicValInt 2 (u (2 ^ k) (2 ^ k) - 1) = k + 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk' : k = 0
    · subst hk'
      show padicValInt 2 (u 2 2 - 1) = 2
      norm_num [u, a, y, bSeq]
      show padicValInt 2 692 = 2
      rw [show (692 : ℤ) = 4 * 173 from by norm_num, show (4 : ℤ) = 2 * 2 from by norm_num]
      rw [padicValInt.mul (by norm_num) (by norm_num), padicValInt.mul (by norm_num) (by norm_num)]
      simp [padicValInt.eq_zero_of_not_dvd (by norm_num : ¬ (2 : ℤ) ∣ 173)]
      norm_num [padicValInt]
    · have hk1 : 1 ≤ k := by omega
      -- IH: v₂(u(2^k, 2^k) - 1) = k + 1
      have ih' := ih hk1
      -- v₂(u(2^k, 2^k)² - 1) = k + 2
      have hodd := u_odd (2 ^ k) (2 ^ k)
      have hmod := u_mod4 k hk1
      have hne1 : u (2 ^ k) (2 ^ k) ≠ 1 := by
        intro h; rw [h] at ih'; simp at ih'
      have hsq := v2_sq_sub_one (u (2 ^ k) (2 ^ k)) hodd hmod hne1
      rw [ih'] at hsq
      -- u(2^(k+1), 2^(k+1)) ≡ u(2^k, 2^k)² mod 2^(k+3)
      have hcongr := u_double_congr_square_strong k hk1
      -- Apply transfer
      have hdvd : (2 ^ (k + 3) : ℤ) ∣ (u (2 ^ (k + 1)) (2 ^ (k + 1)) -
          (u (2 ^ k) (2 ^ k)) ^ 2) := by
        rw [Int.modEq_iff_dvd] at hcongr
        have : u (2 ^ (k + 1)) (2 ^ (k + 1)) - (u (2 ^ k) (2 ^ k)) ^ 2 =
            -(((u (2 ^ k) (2 ^ k)) ^ 2) - u (2 ^ (k + 1)) (2 ^ (k + 1))) := by ring
        rw [this]; exact dvd_neg.mpr hcongr
      have hdvd' : (2 ^ (k + 3) : ℤ) ∣ ((u (2 ^ (k + 1)) (2 ^ (k + 1)) - 1) -
          ((u (2 ^ k) (2 ^ k)) ^ 2 - 1)) := by
        convert hdvd using 1; ring
      have hne : (u (2 ^ k) (2 ^ k)) ^ 2 - 1 ≠ 0 := by
        have hu := u_pos (2 ^ k) (2 ^ k)
        have : u (2 ^ k) (2 ^ k) ≥ 2 := by omega
        nlinarith [sq_nonneg (u (2 ^ k) (2 ^ k) - 2)]
      -- hsq : padicValInt 2 (u(2^k,2^k)^2 - 1) = k + 1 + 1 = k + 2
      -- v2_transfer needs 2^(n+1) | (x - y) where n = k+2, i.e. 2^(k+3)
      have hsq' : padicValInt 2 ((u (2 ^ k) (2 ^ k)) ^ 2 - 1) = k + 2 := by omega
      exact v2_transfer (show (2 ^ (k + 2 + 1) : ℤ) ∣ _ from by convert hdvd' using 2) hsq' hne

/-- Main internal goal: v₂(Δ k) = 2k + 3 for k ≥ 1 -/
private lemma v2_Δ (k : ℕ) (hk : 1 ≤ k) :
    padicValInt 2 (Δ k) = 2 * ↑k + 3 := by
  rw [Δ_eq_y_mul]
  have hy_ne : y (2 ^ k) ≠ 0 := y_pow_ne_zero k hk
  have hu_ne : u (2 ^ k) (2 ^ k) - 1 ≠ 0 := by
    intro h; have := v2_u_sub_one k hk; simp [h] at this
  rw [padicValInt.mul hy_ne hu_ne, v2_y_pow k hk, v2_u_sub_one k hk]
  omega

theorem putnam_2025_a6 (b : ℕ → ℤ)
  (hb0 : b 0 = 0)
  (hb : ∀ n, b (n + 1) = 2 * b n ^ 2 + b n + 1)
  (k : ℕ)
  (hk : k ≥ 1) :
  padicValInt 2 (b (2 ^ (k + 1)) - 2 * b (2 ^ k)) = 2 * k + 2 := by
  have hbEq := b_eq_bSeq b hb0 hb
  simp_rw [hbEq]
  -- Goal: padicValInt 2 (bSeq(2^(k+1)) - 2 * bSeq(2^k)) = 2*k + 2
  -- We know Δ k = 2 * (bSeq(2^(k+1)) - 2*bSeq(2^k))
  -- and v₂(Δ k) = 2k + 3
  have hΔ := Δ_eq k
  have hv := v2_Δ k hk
  -- bSeq(2^(k+1)) - 2*bSeq(2^k) is nonzero
  have hz : bSeq (2 ^ (k + 1)) - 2 * bSeq (2 ^ k) ≠ 0 := by
    intro h; rw [show Δ k = 2 * (bSeq (2 ^ (k + 1)) - 2 * bSeq (2 ^ k)) from hΔ, h] at hv
    simp at hv
  -- Δ k = 2 * z, v₂(2 * z) = v₂(z) + 1 = 2k+3
  -- so v₂(z) = 2k+2
  rw [show Δ k = 2 * (bSeq (2 ^ (k + 1)) - 2 * bSeq (2 ^ k)) from hΔ,
      padicValInt.mul (by norm_num : (2 : ℤ) ≠ 0) hz] at hv
  have h2 : padicValInt 2 2 = 1 := by norm_num [padicValInt]
  omega
