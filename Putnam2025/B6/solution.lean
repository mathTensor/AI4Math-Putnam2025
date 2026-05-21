import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open BigOperators Real Nat Topology Rat

theorem putnam_2025_b6 :
  IsGreatest {r : ℝ | ∃ g : ℕ+ → ℕ+, ∀ n : ℕ+, (g (n + 1) : ℝ) - (g n : ℝ) ≥ (g (g n) : ℝ) ^ r} (1/4 : ℝ) := by
  constructor
  · -- Existence: witness g(n) = n^2
    refine ⟨fun n => n ^ 2, ?_⟩
    intro n; dsimp only
    simp only [PNat.pow_coe, PNat.add_coe, PNat.val_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    have hn : (0 : ℝ) ≤ ↑↑n := by positivity
    have hrhs : ((↑↑n ^ (2 : ℕ)) ^ (2 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = ↑↑n := by
      rw [← pow_mul, show 2 * 2 = 4 from rfl]
      rw [show (1 : ℝ) / 4 = (↑(4 : ℕ))⁻¹ from by norm_num]
      exact Real.pow_rpow_inv_natCast hn (by norm_num)
    rw [hrhs]; nlinarith [hn]
  · -- Upper bound: for any r in the set, r ≤ 1/4
    intro r hr
    simp only [Set.mem_setOf_eq] at hr
    obtain ⟨g, hg⟩ := hr
    by_contra hc; push_neg at hc
    have hr0 : (0 : ℝ) < r := by linarith
    -- g is strictly increasing on successors
    have hgap : ∀ n : ℕ+, (g n : ℕ) < (g (n + 1) : ℕ) := by
      intro n
      have hpos : (0 : ℝ) < ↑↑(g (g n)) := by exact_mod_cast (g (g n)).pos
      have h1 := hg n
      have h2 := Real.rpow_pos_of_pos hpos r
      have h3 : ((g n : ℕ) : ℝ) < ((g (n + 1) : ℕ) : ℝ) := by linarith
      exact_mod_cast h3
    -- g(n) ≥ n for all n
    have hge : ∀ n : ℕ+, (n : ℕ) ≤ (g n : ℕ) := by
      intro n
      induction n using PNat.recOn with
      | one => exact (g 1).pos
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hgap n))
    have hgeR : ∀ n : ℕ+, (n : ℝ) ≤ (g n : ℝ) := by intro n; exact_mod_cast hge n
    have hgR : ∀ n : ℕ+, (g (n + 1) : ℝ) - (g n : ℝ) ≥ ((g (g n) : ℝ)) ^ r := hg
    have hgg_ge : ∀ n : ℕ+, (g n : ℝ) ≤ (g (g n) : ℝ) := fun n => hgeR (g n)
    -- Upper bound on g(g(n)): from recurrence, g(g(n))^r ≤ g(n+1)
    have hupper : ∀ n : ℕ+, ((g (g n) : ℝ)) ^ r ≤ (g (n + 1) : ℝ) := by
      intro n
      have h1 := hgR n
      have h2 : (0 : ℝ) ≤ (g n : ℝ) := by positivity
      linarith
    -- g dominates every polynomial eventually (via iterated bootstrapping)
    have hdom : ∀ D : ℝ, ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n →
        (g n : ℝ) ≥ (n : ℝ) ^ D := by
      -- Quadratic gain from r > 1/4: a + 2η ≤ 1 + r*a²
      set η := (1 - 1 / (4 * r)) / 2 with hη_def
      have hη : 0 < η := by
        simp only [hη_def]; have : 1 / (4 * r) < 1 := by
          rw [div_lt_one (by linarith : (0:ℝ) < 4 * r)]; linarith
        linarith
      have hgain : ∀ a : ℝ, a + 2 * η ≤ 1 + r * a ^ 2 := by
        intro a; simp only [hη_def]
        have : 0 ≤ r * (a - 1 / (2 * r)) ^ 2 := mul_nonneg hr0.le (sq_nonneg _)
        have : r * (a - 1 / (2 * r)) ^ 2 = r * a ^ 2 - a + 1 / (4 * r) := by
          field_simp; ring
        linarith
      -- Sufficient: P(1 + k*η) for all k
      suffices hPk : ∀ k : ℕ, ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n →
          (g n : ℝ) ≥ (n : ℝ) ^ (1 + k * η) by
        intro D
        obtain ⟨k, hk⟩ := exists_nat_gt ((D - 1) / η)
        obtain ⟨N₀, hN₀⟩ := hPk k
        refine ⟨max N₀ 1, fun n hn => ?_⟩
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
        have hDle : D ≤ 1 + ↑k * η := by
          rw [div_lt_iff₀ hη] at hk; linarith
        exact le_trans (rpow_le_rpow_of_exponent_le hn1 hDle)
          (hN₀ n (le_of_max_le_left hn))
      intro k; induction k with
      | zero => exact ⟨1, fun n _ => by simp only [Nat.cast_zero, zero_mul, add_zero, rpow_one]; exact hgeR n⟩
      | succ k ih =>
        obtain ⟨N₀, hN₀⟩ := ih
        set a := 1 + (k : ℝ) * η with ha_def
        set β := a ^ 2 * r with hβ_def
        have ha : 0 < a := by positivity
        have hβ0 : 0 ≤ β := by positivity
        have hβ1 : a + η < β + 1 := by have := hgain a; linarith
        -- Increment: g(n+1) - g(n) ≥ n^β for n ≥ N₀
        have hincr : ∀ n : ℕ+, N₀ ≤ n →
            (g (n + 1) : ℝ) - (g n : ℝ) ≥ (n : ℝ) ^ β := by
          intro n hn
          have h1 := hN₀ n hn
          have h2 := hN₀ (g n) (le_trans hn (hge n))
          have h3 : ((n : ℝ) ^ a) ^ a = (n : ℝ) ^ (a ^ 2) := by
            rw [← rpow_mul (by positivity : (0:ℝ) ≤ ↑↑n)]; ring_nf
          have h4 : (g (g n) : ℝ) ≥ (n : ℝ) ^ (a ^ 2) :=
            le_trans (le_trans (le_of_eq h3.symm)
              (rpow_le_rpow (by positivity) h1 ha.le)) h2
          have h5 : ((n : ℝ) ^ (a ^ 2)) ^ r = (n : ℝ) ^ β := by
            rw [← rpow_mul (by positivity : (0:ℝ) ≤ ↑↑n)]
          linarith [hgR n, rpow_le_rpow (by positivity : (0:ℝ) ≤ ↑↑n ^ (a^2))
            h4 hr0.le, h5]
        -- Telescope on ℕ: define G for convenience
        let G : ℕ → ℝ := fun n => if h : 0 < n then (g ⟨n, h⟩ : ℝ) else 0
        have hG_eq : ∀ (m : ℕ+), G (m : ℕ) = (g m : ℝ) := by
          intro m; simp only [G, m.pos, dite_true]; exact rfl
        -- Telescope: G(m+s) ≥ G(m) + s * m^β for m ≥ N₀, m > 0
        have hG_tel : ∀ (m s : ℕ), (N₀ : ℕ) ≤ m → 0 < m →
            G (m + s) ≥ G m + ↑s * (m : ℝ) ^ β := by
          intro m s hm hpos; induction s with
          | zero => simp
          | succ s ih =>
            have hms_pos : 0 < m + s := Nat.add_pos_left hpos s
            have hms_ge : (N₀ : ℕ) ≤ m + s := le_trans hm (Nat.le_add_right m s)
            have hpnat_eq : (⟨m + s, hms_pos⟩ : ℕ+) + 1 = ⟨m + s + 1, by omega⟩ :=
              Subtype.ext rfl
            have hinc : G (m + s + 1) - G (m + s) ≥ ((m + s : ℕ) : ℝ) ^ β := by
              simp only [G, hms_pos, Nat.succ_pos, dite_true]
              have := hincr ⟨m + s, hms_pos⟩ hms_ge
              rwa [hpnat_eq] at this
            have hle : (m : ℝ) ^ β ≤ ((m + s : ℕ) : ℝ) ^ β :=
              rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_add_right m s) hβ0
            have hs : (↑(s + 1) : ℝ) = ↑s + 1 := by push_cast; ring
            have hGconv : G (m + (s + 1)) = G (m + s + 1) := by congr 1
            have hexp : (↑s + (1 : ℝ)) * (m : ℝ) ^ β = ↑s * (m : ℝ) ^ β + (m : ℝ) ^ β := by ring
            rw [hGconv, hs, hexp]; linarith [ih]
        -- Half-sum: G(n) ≥ (n/3)^{β+1} for large n
        have hhalfsum : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
            G n ≥ ((n : ℝ) / 3) ^ (β + 1) := by
          refine ⟨max (2 * (N₀ : ℕ)) 6, fun n hn => ?_⟩
          have hn6 : 6 ≤ n := le_of_max_le_right hn
          have hN₀n : (N₀ : ℕ) ≤ n / 2 := by omega
          have hdiv_pos : 0 < n / 2 := by omega
          have hms : n / 2 + (n - n / 2) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
          have htel := hG_tel (n / 2) (n - n / 2) hN₀n hdiv_pos
          rw [hms] at htel
          have hG_nn : 0 ≤ G (n / 2) := by simp only [G, hdiv_pos, dite_true]; positivity
          have hdiff : (n : ℝ) / 3 ≤ ↑(n - n / 2) := by
            rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
            exact_mod_cast (show n ≤ (n - n / 2) * 3 from by omega)
          have hdiv3 : (n : ℝ) / 3 ≤ (↑(n / 2) : ℝ) := by
            rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
            exact_mod_cast (show n ≤ (n / 2) * 3 from by omega)
          have hndiv3_pos : (0 : ℝ) < (n : ℝ) / 3 := by positivity
          calc G n ≥ G (n / 2) + ↑(n - n / 2) * (↑(n / 2) : ℝ) ^ β := htel
            _ ≥ ↑(n - n / 2) * (↑(n / 2) : ℝ) ^ β := by linarith
            _ ≥ ((n : ℝ) / 3) * ((n : ℝ) / 3) ^ β :=
                mul_le_mul hdiff (rpow_le_rpow hndiv3_pos.le hdiv3 hβ0)
                  (rpow_nonneg hndiv3_pos.le _) (by exact_mod_cast Nat.zero_le _)
            _ = ((n : ℝ) / 3) ^ (β + 1) := by
                rw [rpow_add (by positivity : (0:ℝ) < (n:ℝ) / 3), rpow_one, mul_comm]
        -- Absorption: for large n, (n/3)^{β+1} ≥ n^{a+η}
        set ε := β + 1 - (a + η) with hε_def
        have hε : 0 < ε := by linarith
        obtain ⟨N_abs, hN_abs⟩ : ∃ N_abs : ℕ, ∀ n : ℕ, N_abs ≤ n →
            (3 : ℝ) ^ (β + 1) ≤ (n : ℝ) ^ ε := by
          obtain ⟨m, hm⟩ := exists_nat_gt ((3 : ℝ) ^ ((β + 1) / ε))
          refine ⟨m, fun n hn => ?_⟩
          have hbase : (3 : ℝ) ^ ((β + 1) / ε) < (n : ℝ) :=
            lt_of_lt_of_le hm (by exact_mod_cast hn)
          calc (3:ℝ) ^ (β + 1) = ((3:ℝ) ^ ((β + 1) / ε)) ^ ε := by
                  rw [← rpow_mul (by norm_num : (0:ℝ) ≤ 3), div_mul_cancel₀ _ hε.ne']
            _ ≤ (n : ℝ) ^ ε :=
                  rpow_le_rpow (rpow_nonneg (by norm_num) _) hbase.le hε.le
        obtain ⟨N₁, hN₁⟩ := hhalfsum
        refine ⟨⟨max (max N₁ N_abs) 1, by omega⟩, fun n hn => ?_⟩
        have hn_max : max (max N₁ N_abs) 1 ≤ (n : ℕ) := hn
        have hn1 : N₁ ≤ (n : ℕ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_max
        have hn2 : N_abs ≤ (n : ℕ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_max
        have hn_real_pos : (0:ℝ) < (n:ℝ) := by exact_mod_cast n.pos
        have hGn : G (n : ℕ) = (g n : ℝ) := hG_eq n
        have h_absorb : ((n:ℝ) / 3) ^ (β + 1) ≥ (n:ℝ) ^ (a + η) := by
          rw [Real.div_rpow (by positivity : (0:ℝ) ≤ (n:ℝ)) (by norm_num : (0:ℝ) ≤ (3:ℝ)) (β + 1)]
          rw [ge_iff_le, le_div_iff₀ (rpow_pos_of_pos (by norm_num : (0:ℝ) < 3) _)]
          have hsplit : (n:ℝ) ^ (β + 1) = (n:ℝ) ^ (a + η) * (n:ℝ) ^ ε := by
            rw [← rpow_add hn_real_pos]; congr 1; simp only [hε_def]; ring
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (hN_abs (n:ℕ) hn2) (rpow_nonneg hn_real_pos.le _)
        have hgoal : (g n : ℝ) ≥ (n : ℝ) ^ (a + η) :=
          calc (g n : ℝ) = G (n : ℕ) := hGn.symm
            _ ≥ ((n:ℝ) / 3) ^ (β + 1) := hN₁ (n:ℕ) hn1
            _ ≥ (n:ℝ) ^ (a + η) := h_absorb
        have hexp_eq : a + η = 1 + ↑(k + 1) * η := by rw [ha_def]; push_cast; ring
        rwa [hexp_eq] at hgoal
    -- Eventually g(n+1) ≥ g(n)^2
    have hpow2 : ∃ N₂ : ℕ+, ∀ n : ℕ+, N₂ ≤ n →
        (g (n + 1) : ℝ) ≥ (g n : ℝ) ^ (2 : ℝ) := by
      obtain ⟨M₁, hM₁⟩ := hdom (2 / r)
      refine ⟨M₁, fun n hn => ?_⟩
      have hgn_pos : (0 : ℝ) < (g n : ℝ) := by exact_mod_cast (g n).pos
      have hgn_ge : (g n : ℝ) ≥ (n : ℝ) ^ (2 / r) := hM₁ n hn
      have hggn_ge : (g (g n) : ℝ) ≥ (g n : ℝ) ^ (2 / r) := by
        have hgn_le : (M₁ : ℕ+) ≤ g n := by
          exact_mod_cast le_trans (show (M₁ : ℕ) ≤ (n : ℕ) from by exact_mod_cast hn) (hge n)
        exact hM₁ (g n) hgn_le
      calc (g (n + 1) : ℝ) ≥ (g n : ℝ) + ((g (g n) : ℝ)) ^ r := by linarith [hgR n]
        _ ≥ ((g (g n) : ℝ)) ^ r := le_add_of_nonneg_left (by positivity)
        _ ≥ ((g n : ℝ) ^ (2 / r)) ^ r := by
            apply Real.rpow_le_rpow (by positivity) hggn_ge (le_of_lt hr0)
        _ = (g n : ℝ) ^ (2 : ℝ) := by
            rw [← Real.rpow_mul (le_of_lt hgn_pos)]
            congr 1; field_simp
    obtain ⟨N₂, hN₂⟩ := hpow2
    obtain ⟨N₃, hN₃'⟩ := hdom 2
    have hiterate : ∀ (m : ℕ+), N₂ ≤ m → ∀ (k : ℕ),
        (g ⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩ : ℝ) ≥ (g m : ℝ) ^ ((2 : ℝ) ^ (k : ℕ)) := by
      intro m hm k
      induction k with
      | zero =>
        have : (⟨(m : ℕ) + 0, Nat.add_pos_left m.pos 0⟩ : ℕ+) = m :=
          Subtype.ext (Nat.add_zero _)
        rw [this, pow_zero, rpow_one]
      | succ k ih =>
        have hm' : N₂ ≤ (⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩ : ℕ+) := by
          show (N₂ : ℕ) ≤ (m : ℕ) + k
          exact le_trans hm (Nat.le_add_right _ _)
        have hstep := hN₂ ⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩ hm'
        have heq1 : (⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩ : ℕ+) + 1 =
            ⟨(m : ℕ) + k + 1, Nat.add_pos_left m.pos (k + 1)⟩ :=
          Subtype.ext rfl
        rw [heq1] at hstep
        calc (g ⟨(m : ℕ) + (k + 1), Nat.add_pos_left m.pos (k + 1)⟩ : ℝ)
            ≥ (g ⟨(m : ℕ) + k, Nat.add_pos_left m.pos k⟩ : ℝ) ^ (2 : ℝ) := hstep
          _ ≥ ((g m : ℝ) ^ ((2 : ℝ) ^ k)) ^ (2 : ℝ) :=
              rpow_le_rpow (by positivity) ih (by norm_num)
          _ = (g m : ℝ) ^ ((2 : ℝ) ^ (k + 1)) := by
              rw [← rpow_mul (by positivity : (0 : ℝ) ≤ ↑↑(g m))]
              congr 1
    obtain ⟨N, hN_N₂, hN_N₃, hN3⟩ : ∃ N : ℕ+, N₂ ≤ N ∧ N₃ ≤ N ∧ 3 ≤ (N : ℕ) := by
      refine ⟨⟨(N₂ : ℕ) + (N₃ : ℕ) + 3, by have := N₂.pos; omega⟩, ?_, ?_, ?_⟩
      · show (N₂ : ℕ) ≤ (N₂ : ℕ) + (N₃ : ℕ) + 3; omega
      · show (N₃ : ℕ) ≤ (N₂ : ℕ) + (N₃ : ℕ) + 3; omega
      · show 3 ≤ (N₂ : ℕ) + (N₃ : ℕ) + 3; omega
    have hgN_sq := hN₃' N hN_N₃
    have hgN_nat : (N : ℕ) ^ 2 ≤ (g N : ℕ) := by
      rw [show (2 : ℝ) = ↑(2 : ℕ) from by norm_num, rpow_natCast] at hgN_sq
      exact_mod_cast hgN_sq
    have h_3N : 3 * (N : ℕ) ≤ (g N : ℕ) := by
      calc 3 * (N : ℕ) ≤ (N : ℕ) * (N : ℕ) := Nat.mul_le_mul_right _ hN3
        _ = (N : ℕ) ^ 2 := (sq _).symm
        _ ≤ (g N : ℕ) := hgN_nat
    have hgN_gt : (N : ℕ) + 1 < (g N : ℕ) := by omega
    set L : ℕ := (g N : ℕ) - ((N : ℕ) + 1)
    have hNL : ((N + 1 : ℕ+) : ℕ) + L = (g N : ℕ) := by
      simp only [PNat.add_coe, PNat.val_ofNat]; omega
    have hN1_N₂ : N₂ ≤ (N + 1 : ℕ+) := by
      show (N₂ : ℕ) ≤ (N : ℕ) + 1
      have : (N₂ : ℕ) ≤ (N : ℕ) := hN_N₂
      omega
    have hiter := hiterate (N + 1) hN1_N₂ L
    have heq_gN : (⟨((N + 1 : ℕ+) : ℕ) + L, by omega⟩ : ℕ+) = g N :=
      Subtype.ext hNL
    rw [heq_gN] at hiter
    set x : ℝ := (g (N + 1) : ℝ) with hx_def
    have hx_pos : (0 : ℝ) < x := by rw [hx_def]; exact_mod_cast (g (N + 1)).pos
    have hggr : (g (g N) : ℝ) ^ r ≥ x ^ ((2 : ℝ) ^ L * r) :=
      calc (g (g N) : ℝ) ^ r
          ≥ (x ^ ((2 : ℝ) ^ L)) ^ r :=
            rpow_le_rpow (by positivity) hiter (le_of_lt hr0)
        _ = x ^ ((2 : ℝ) ^ L * r) := by
            rw [← rpow_mul (le_of_lt hx_pos)]
    have hmain : x ^ ((2 : ℝ) ^ L * r) ≤ x := by linarith [hupper N]
    have hx_gt1 : (1 : ℝ) < x := by
      rw [hx_def]
      have h1 : ((N + 1 : ℕ+) : ℕ) ≤ (g (N + 1) : ℕ) := hge (N + 1)
      simp only [PNat.add_coe, PNat.val_ofNat] at h1
      exact_mod_cast (show 1 < (g (N + 1) : ℕ) from by omega)
    have hL3 : 3 ≤ L := by omega
    have h2L_nat : (8 : ℕ) ≤ (2 : ℕ) ^ L := by
      calc (8 : ℕ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL3
    have hexp : (1 : ℝ) < (2 : ℝ) ^ L * r := by
      have : (8 : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast h2L_nat
      nlinarith
    have hcontra : x < x ^ ((2 : ℝ) ^ L * r) := by
      have h1 := rpow_lt_rpow_of_exponent_lt hx_gt1 hexp
      rwa [rpow_one] at h1
    linarith
