import Mathlib

set_option linter.style.setOption false
set_option linter.style.nativeDecide false
set_option maxHeartbeats 3200000

/-- 1 is in S because 1 divides anything. -/
private lemma one_mem_of_putnam (S : Set ℕ) (hS : S.Nonempty)
    (h : ∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ 2025 ^ n - 15 ^ n → d ∈ S) :
    1 ∈ S := by
  obtain ⟨m, hm⟩ := hS
  exact h m hm 1 one_pos (one_dvd _)

/-- For p ≥ 3 prime and a ≥ 1: a ≤ (p-1) * p^(a-1). -/
private lemma le_mul_pow_of_ge_three {p a : ℕ}
    (_hp : Nat.Prime p) (_ha : 1 ≤ a) (hp3 : 3 ≤ p) :
    a ≤ (p - 1) * p ^ (a - 1) := by
  induction a with
  | zero => omega
  | succ n ih =>
    simp only [Nat.succ_sub_one]; cases n with
    | zero => simp; omega
    | succ m =>
      have ihm : m + 1 ≤ (p - 1) * p ^ m := by
        simpa using ih (by omega)
      have : p * ((p - 1) * p ^ m) = (p - 1) * p ^ (m + 1) := by
        cases p with | zero => omega | succ q => ring
      linarith [show 3 * (m + 1) ≤ p * (m + 1) from by nlinarith,
                show p * (m + 1) ≤ p * ((p - 1) * p ^ m)
                  from by nlinarith]

/-- v_p(n) ≤ φ(n) for n > 1, p ≥ 3 prime with p ∣ n. -/
private lemma factorization_le_totient {n p : ℕ}
    (hn : 1 < n) (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hpn : p ∣ n) :
    n.factorization p ≤ n.totient := by
  have hn0 : n ≠ 0 := by omega
  have hpa : 0 < n.factorization p := by
    rw [Nat.pos_iff_ne_zero]; intro h
    rw [Nat.factorization_eq_zero_iff] at h
    exact h.elim (· hp) fun h =>
      h.elim (· hpn) fun h3 => absurd h3 hn0
  have htd : (p ^ (n.factorization p)).totient ∣ n.totient :=
    Nat.totient_dvd_of_dvd (Nat.ordProj_dvd n p)
  rw [Nat.totient_prime_pow hp hpa] at htd
  calc n.factorization p
      ≤ (p - 1) * p ^ (n.factorization p - 1) :=
        le_mul_pow_of_ge_three hp hpa hp3
    _ = p ^ (n.factorization p - 1) * (p - 1) := by ring
    _ ≤ n.totient :=
        Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) htd

/-- Prime p ∉ {3, 5} is coprime to 135. -/
private lemma coprime_135_of_prime {p : ℕ}
    (hp : Nat.Prime p) (hp3 : p ≠ 3) (hp5 : p ≠ 5) :
    Nat.Coprime p 135 := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]; intro h
  have h135 : (135 : ℕ) = 3 ^ 3 * 5 := by norm_num
  rw [h135] at h
  rcases hp.dvd_mul.mp h with h3 | h5
  · exact hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p
      (hp.dvd_of_dvd_pow h3)).resolve_left hp.one_lt.ne')
  · exact hp5 ((Nat.prime_five.eq_one_or_self_of_dvd p
      h5).resolve_left hp.one_lt.ne')

/-- Euler: p^e coprime to 135, φ(p^e) ∣ k ⟹ p^e ∣ 135^k - 1. -/
private lemma pow_dvd_135_pow_sub_one {p e k : ℕ}
    (hcop : Nat.Coprime (p ^ e) 135)
    (htd : (p ^ e).totient ∣ k) :
    p ^ e ∣ 135 ^ k - 1 := by
  obtain ⟨t, ht⟩ := htd
  have hmod : 135 ^ (p ^ e).totient ≡ 1 [MOD p ^ e] :=
    Nat.ModEq.pow_totient hcop.symm
  have hk : 135 ^ k ≡ 1 [MOD p ^ e] := by
    rw [ht, pow_mul]
    have := Nat.ModEq.pow t hmod
    rwa [one_pow] at this
  exact (Nat.modEq_iff_dvd'
    (Nat.one_le_pow _ _ (by norm_num))).mp hk.symm

/-- From p^e ∣ X (p prime, X ≠ 0), deduce e ≤ X.factorization p. -/
private lemma dvd_imp_factorization_le {p e X : ℕ}
    (hp : Nat.Prime p) (hX : X ≠ 0) (h : p ^ e ∣ X) :
    e ≤ X.factorization p := by
  rw [← Nat.factorization_le_iff_dvd
    (pow_ne_zero _ hp.ne_zero) hX] at h
  have : (p ^ e).factorization p = e := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.Prime.factorization_self hp, mul_one]
  linarith [h p]

/-- Key: for n > 1, n ∣ 2025^(n.totient) - 15^(n.totient). -/
private lemma dvd_diff_totient {n : ℕ} (hn : 1 < n) :
    n ∣ 2025 ^ n.totient - 15 ^ n.totient := by
  set k := n.totient with hk_def
  have hk_pos : 0 < k := Nat.totient_pos.mpr (by omega)
  have hfact : 2025 ^ k - 15 ^ k = 15 ^ k * (135 ^ k - 1) := by
    have h1 : 2025 ^ k = 15 ^ k * 135 ^ k := by
      rw [show (2025 : ℕ) = 15 * 135 from by norm_num, mul_pow]
    have h2 : 1 ≤ 135 ^ k := Nat.one_le_pow k 135 (by norm_num)
    rw [h1, Nat.mul_sub_one, Nat.mul_comm]
  rw [hfact]
  have hn0 : n ≠ 0 := by omega
  have h135k_sub_pos : 0 < 135 ^ k - 1 := by
    have : 1 < 135 ^ k := by
      calc 135 ^ k ≥ 135 ^ 1 :=
            Nat.pow_le_pow_right (by norm_num) hk_pos
        _ > 1 := by norm_num
    omega
  have hprod_ne : 15 ^ k * (135 ^ k - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by omega)
  rw [← Nat.factorization_prime_le_iff_dvd hn0 hprod_ne]
  intro p hp
  by_cases hpn : p ∣ n
  · by_cases hp35 : p = 3 ∨ p = 5
    · -- p ∈ {3, 5}: use factorization_le_totient
      have hp3 : 3 ≤ p := by rcases hp35 with rfl | rfl <;> omega
      have hle_k : n.factorization p ≤ k :=
        factorization_le_totient hn hp hp3 hpn
      have h15kp : (15 ^ k).factorization p = k := by
        rw [Nat.factorization_pow, Finsupp.smul_apply,
            smul_eq_mul]
        rcases hp35 with rfl | rfl
        · simp [show (15 : ℕ).factorization 3 = 1
            from by native_decide]
        · simp [show (15 : ℕ).factorization 5 = 1
            from by native_decide]
      exact calc n.factorization p
            ≤ k := hle_k
          _ = (15 ^ k).factorization p := h15kp.symm
          _ ≤ (15 ^ k * (135 ^ k - 1)).factorization p :=
              Nat.factorization_le_factorization_mul_left
                (by omega) p
    · -- p ∉ {3, 5}: use Euler's theorem
      push_neg at hp35
      have hp3 : p ≠ 3 := hp35.1
      have hp5 : p ≠ 5 := hp35.2
      have hcop : Nat.Coprime (p ^ n.factorization p) 135 :=
        (coprime_135_of_prime hp hp3 hp5).pow_left _
      have htd : (p ^ n.factorization p).totient ∣ k :=
        hk_def ▸ Nat.totient_dvd_of_dvd (Nat.ordProj_dvd n p)
      have hpe_dvd : p ^ n.factorization p ∣ 135 ^ k - 1 :=
        pow_dvd_135_pow_sub_one hcop htd
      exact calc n.factorization p
            ≤ (135 ^ k - 1).factorization p :=
              dvd_imp_factorization_le hp (by omega) hpe_dvd
          _ ≤ (15 ^ k * (135 ^ k - 1)).factorization p :=
              Nat.factorization_le_factorization_mul_right
                (pow_ne_zero _ (by norm_num)) p
  · simp [Nat.factorization_eq_zero_of_not_dvd hpn]

theorem putnam_2025_b3 (S : Set ℕ)
  (hS : S.Nonempty)
  (_h0 : ∀ n ∈ S, 0 < n)
  (h : ∀ n ∈ S, ∀ d : ℕ, 0 < d → d ∣ 2025 ^ n - 15 ^ n → d ∈ S)
  (n : ℕ)
  (hn : 0 < n):
  n ∈ S := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  by_cases hn1 : n = 1
  · subst hn1; exact one_mem_of_putnam S hS h
  have hn2 : 1 < n := by omega
  have htot_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have htot_lt : n.totient < n := Nat.totient_lt n hn2
  have htot_mem : n.totient ∈ S := ih n.totient htot_lt htot_pos
  exact h n.totient htot_mem n hn (dvd_diff_totient hn2)
