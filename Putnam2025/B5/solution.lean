import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option linter.style.setOption false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option linter.style.nativeDecide false
set_option maxHeartbeats 1600000
open Finset ZMod Classical Polynomial

private abbrev descentPred (p : ℕ) (k : ZMod p) : Prop :=
  k ≠ 0 ∧ k ≠ -1 ∧ (k + 1)⁻¹.val < k⁻¹.val

-- Quadratic root bound: for each s, at most 2 elements k satisfy k + k⁻¹ = s
private lemma card_add_inv_eq_le_two (p : ℕ) [hp : Fact p.Prime] (s : ZMod p) :
    (Finset.univ.filter (fun k : ZMod p => k ≠ 0 ∧ k + k⁻¹ = s)).card ≤ 2 := by
  let q : (ZMod p)[X] := X ^ 2 - C s * X + 1
  have hq_ne : q ≠ 0 := by
    intro h; have : q.coeff 2 = 0 := by rw [h]; simp
    simp [q, coeff_add, coeff_X_pow, coeff_one] at this
  have hq_deg : q.natDegree ≤ 2 := by
    apply le_trans (natDegree_add_le (X ^ 2 - C s * X : (ZMod p)[X]) 1)
    apply max_le
    · apply le_trans (natDegree_sub_le (X ^ 2 : (ZMod p)[X]) (C s * X))
      apply max_le
      · exact natDegree_pow_le.trans (by simp [natDegree_X])
      · exact natDegree_mul_le.trans (by simp [natDegree_C, natDegree_X])
    · simp
  have hroot : ∀ k : ZMod p, k ≠ 0 → k + k⁻¹ = s → q.IsRoot k := by
    intro k hk hks
    simp only [q, IsRoot, eval_sub, eval_add, eval_pow, eval_mul, eval_X, eval_C, eval_one]
    have : k ^ 2 - s * k + 1 = k * (k + k⁻¹ - s) := by
      ring_nf; rw [mul_inv_cancel₀ hk]; ring
    rw [hks, sub_self] at this; simp only [mul_zero] at this; exact this
  calc (Finset.univ.filter (fun k : ZMod p => k ≠ 0 ∧ k + k⁻¹ = s)).card
      ≤ q.roots.toFinset.card := by
        apply Finset.card_le_card; intro k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Multiset.mem_toFinset]
        exact fun ⟨hk0, hks⟩ => (mem_roots hq_ne).mpr (hroot k hk0 hks)
    _ ≤ q.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := by
        have h := Polynomial.card_roots hq_ne
        rw [Polynomial.degree_eq_natDegree hq_ne] at h; exact_mod_cast h
    _ ≤ 2 := hq_deg

-- Middle set: k ≠ 0 and k + k⁻¹ ∈ {-2,-1,0,1,2} has at most 10 elements
private lemma card_middle_le_ten (p : ℕ) [hp : Fact p.Prime] :
    (Finset.univ.filter (fun k : ZMod p =>
      k ≠ 0 ∧ (k + k⁻¹ = -2 ∨ k + k⁻¹ = -1 ∨ k + k⁻¹ = 0 ∨ k + k⁻¹ = 1 ∨ k + k⁻¹ = 2))).card ≤ 10 := by
  have h1 := card_add_inv_eq_le_two p (-2 : ZMod p)
  have h2 := card_add_inv_eq_le_two p (-1 : ZMod p)
  have h3 := card_add_inv_eq_le_two p (0 : ZMod p)
  have h4 := card_add_inv_eq_le_two p (1 : ZMod p)
  have h5 := card_add_inv_eq_le_two p (2 : ZMod p)
  have hunion : Finset.univ.filter (fun k : ZMod p =>
      k ≠ 0 ∧ (k + k⁻¹ = -2 ∨ k + k⁻¹ = -1 ∨ k + k⁻¹ = 0 ∨ k + k⁻¹ = 1 ∨ k + k⁻¹ = 2)) ⊆
    (Finset.univ.filter (fun k : ZMod p => k ≠ 0 ∧ k + k⁻¹ = -2)) ∪
    (Finset.univ.filter (fun k : ZMod p => k ≠ 0 ∧ k + k⁻¹ = -1)) ∪
    (Finset.univ.filter (fun k : ZMod p => k ≠ 0 ∧ k + k⁻¹ = 0)) ∪
    (Finset.univ.filter (fun k : ZMod p => k ≠ 0 ∧ k + k⁻¹ = 1)) ∪
    (Finset.univ.filter (fun k : ZMod p => k ≠ 0 ∧ k + k⁻¹ = 2)) := by
    intro k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    intro ⟨hk0, hor⟩
    rcases hor with h | h | h | h | h
    · left; left; left; left; exact ⟨hk0, h⟩
    · left; left; left; right; exact ⟨hk0, h⟩
    · left; left; right; exact ⟨hk0, h⟩
    · left; right; exact ⟨hk0, h⟩
    · right; exact ⟨hk0, h⟩
  calc _ ≤ _ := Finset.card_le_card hunion
    _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ (_ + _) + _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ ((_ + _) + _) + _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ (((_ + _) + _) + _) + _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
    _ ≤ (((2 + 2) + 2) + 2) + 2 := by linarith
    _ = 10 := by norm_num

-- Helper: 2 ≠ 0 in ZMod p for p > 3
private lemma two_ne_zero_zmod (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 < p) :
    (2 : ZMod p) ≠ 0 := by
  intro h; have hdvd : p ∣ 2 := (natCast_eq_zero_iff 2 p).mp h
  have := Nat.le_of_dvd (by norm_num) hdvd; omega

-- Special element k₀ = -(2⁻¹) is a descent for p > 3
private lemma special_descent (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 < p) :
    descentPred p (-(2 : ZMod p)⁻¹) := by
  have h2ne0 := two_ne_zero_zmod p hp3
  have hp1 : 1 < p := hp.out.one_lt
  haveI : Fact (1 < p) := ⟨hp1⟩
  have h2ne1 : (2 : ZMod p) ≠ 1 := by
    intro h
    have h1 : (2 : ZMod p).val = 2 := ZMod.val_natCast_of_lt (show 2 < p by omega)
    have h2 : (1 : ZMod p).val = 1 := val_one p
    rw [h] at h1; rw [h2] at h1; omega
  refine ⟨neg_ne_zero.mpr (by rwa [ne_eq, inv_eq_zero]), ?_, ?_⟩
  · intro h
    apply h2ne1
    have h2 : (2 : ZMod p)⁻¹ = (1 : ZMod p) := neg_injective h
    exact absurd (inv_eq_one.mp h2) h2ne1
  · have hstep : -(2 : ZMod p)⁻¹ + 1 = (2 : ZMod p)⁻¹ := by
      have h2inv : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 := by
        rw [← two_mul, mul_inv_cancel₀ h2ne0]
      have : -(2 : ZMod p)⁻¹ + 1 = -(2 : ZMod p)⁻¹ + ((2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹) := by
        rw [h2inv]
      rw [this, ← add_assoc, neg_add_cancel, zero_add]
    rw [hstep, inv_inv, inv_neg, inv_inv]
    have hval2 : (2 : ZMod p).val = 2 := ZMod.val_natCast_of_lt (show 2 < p by omega)
    haveI : NeZero (2 : ZMod p) := ⟨h2ne0⟩
    have hvalneg2 : (-(2 : ZMod p)).val = p - 2 := by
      rw [ZMod.val_neg_of_ne_zero, hval2]
    rw [hval2, hvalneg2]
    have : p ≥ 5 := by
      have hprime := hp.out
      have hodd := hprime.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hodd; omega
    omega

-- Non-descent characterization: for u ≠ 0, u ≠ 1,
-- ¬((1 - u⁻¹).val < (u - 1).val) ↔ u.val + u⁻¹.val ≤ p + 2
private lemma nondescent_iff_val_sum (p : ℕ) [hp : Fact p.Prime] (u : ZMod p)
    (hu0 : u ≠ 0) (hu1 : u ≠ (1 : ZMod p)) :
    ¬((1 - u⁻¹).val < (u - 1).val) ↔ u.val + u⁻¹.val ≤ p + 2 := by
  have hp1 : 1 < p := hp.out.one_lt
  haveI : Fact (1 < p) := ⟨hp1⟩
  have huinv0 : u⁻¹ ≠ 0 := by rwa [ne_eq, inv_eq_zero]
  have huinv1 : u⁻¹ ≠ 1 := fun h => hu1 (by rwa [inv_eq_one] at h)
  have hvu : u.val ≥ 2 := by
    have : u.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
    have : u.val ≠ 1 := fun h => hu1 (by rwa [ZMod.val_eq_one hp1] at h)
    omega
  have hvui : u⁻¹.val ≥ 2 := by
    have : u⁻¹.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
    have : u⁻¹.val ≠ 1 := fun h => huinv1 (by rwa [ZMod.val_eq_one hp1] at h)
    omega
  have hsub_u : (u - 1).val = u.val - 1 := by
    have h := ZMod.val_sub (a := u) (b := 1) (by rw [val_one p]; omega)
    rw [val_one p] at h; exact h
  have hsub_inv : (1 - u⁻¹).val = p + 1 - u⁻¹.val := by
    rw [show (1 : ZMod p) - u⁻¹ = -(u⁻¹ - 1) from by ring]
    haveI : NeZero (u⁻¹ - 1) := ⟨sub_ne_zero.mpr huinv1⟩
    have hsub := ZMod.val_sub (a := u⁻¹) (b := 1) (by rw [val_one p]; omega)
    rw [val_one p] at hsub
    rw [ZMod.val_neg_of_ne_zero, hsub]
    have := ZMod.val_lt u⁻¹; omega
  rw [hsub_inv, hsub_u]
  have hlt_u := ZMod.val_lt u
  have hlt_ui := ZMod.val_lt u⁻¹
  constructor <;> intro h <;> omega

-- Both non-descent implies middle (val sum in narrow range)
private lemma both_nondescent_val_range (p : ℕ) [hp : Fact p.Prime]
    (hp3 : 3 < p) (u : ZMod p)
    (hu0 : u ≠ 0) (h1 : u.val + u⁻¹.val ≤ p + 2)
    (h2 : (-u).val + (-u)⁻¹.val ≤ p + 2) :
    u + u⁻¹ = -2 ∨ u + u⁻¹ = -1 ∨ u + u⁻¹ = 0 ∨
    u + u⁻¹ = 1 ∨ u + u⁻¹ = 2 := by
  have hp1 : 1 < p := hp.out.one_lt
  haveI : NeZero u := ⟨hu0⟩
  have huinv0 : u⁻¹ ≠ 0 := by rwa [ne_eq, inv_eq_zero]
  haveI : NeZero (u⁻¹) := ⟨huinv0⟩
  rw [ZMod.val_neg_of_ne_zero, inv_neg, ZMod.val_neg_of_ne_zero] at h2
  have hlt_u := ZMod.val_lt u
  have hlt_ui := ZMod.val_lt u⁻¹
  have hlb : u.val + u⁻¹.val ≥ p - 2 := by omega
  have hmod : (u + u⁻¹).val = (u.val + u⁻¹.val) % p :=
    ZMod.val_add u u⁻¹
  have hp5 : p ≥ 5 := by
    have := hp.out.odd_of_ne_two (by omega); obtain ⟨k, hk⟩ := this; omega
  have hsum_bound :
    u.val + u⁻¹.val = p - 2 ∨ u.val + u⁻¹.val = p - 1 ∨
    u.val + u⁻¹.val = p ∨ u.val + u⁻¹.val = p + 1 ∨
    u.val + u⁻¹.val = p + 2 := by omega
  rcases hsum_bound with heq | heq | heq | heq | heq
  · left; apply ZMod.val_injective p
    rw [hmod, heq, Nat.mod_eq_of_lt (by omega)]
    rw [show (-2 : ZMod p) = -(2 : ZMod p) from by push_cast; ring]
    haveI : NeZero (2 : ZMod p) := by
      constructor; intro h
      have : p ∣ 2 := (natCast_eq_zero_iff 2 p).mp h
      have := Nat.le_of_dvd (by norm_num) this; omega
    rw [ZMod.val_neg_of_ne_zero,
        show (2 : ZMod p).val = 2 from
          ZMod.val_natCast_of_lt (show 2 < p by omega)]
  · right; left; apply ZMod.val_injective p
    rw [hmod, heq, Nat.mod_eq_of_lt (by omega)]
    rw [show (-1 : ZMod p) = -(1 : ZMod p) from by push_cast; ring]
    haveI : NeZero (1 : ZMod p) := ⟨one_ne_zero⟩
    rw [ZMod.val_neg_of_ne_zero, val_one p]
  · right; right; left
    have hval : (u + u⁻¹).val = 0 := by
      rw [hmod, heq, Nat.mod_self]
    rwa [ZMod.val_eq_zero] at hval
  · right; right; right; left; apply ZMod.val_injective p
    rw [hmod, heq]
    conv_lhs => rw [show p + 1 = 1 * p + 1 from by ring]
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega), val_one p]
  · right; right; right; right; apply ZMod.val_injective p
    rw [hmod, heq]
    conv_lhs => rw [show p + 2 = 1 * p + 2 from by ring]
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega),
        show (2 : ZMod p).val = 2 from
          ZMod.val_natCast_of_lt (show 2 < p by omega)]

-- Key algebraic identity for the substitution
private lemma inv_add_one_inv_eq (p : ℕ) [hp : Fact p.Prime]
    (u : ZMod p) (hu0 : u ≠ 0) (hu1 : u ≠ (1 : ZMod p)) :
    ((u - 1)⁻¹ + 1)⁻¹ = 1 - u⁻¹ := by
  have hu1sub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  -- (u-1)⁻¹ + 1 = u * (u-1)⁻¹
  have hstep : (u - 1)⁻¹ + 1 = u * (u - 1)⁻¹ := by
    have : (u - 1) * (u - 1)⁻¹ = 1 := mul_inv_cancel₀ hu1sub
    have h1 : 1 = (u - 1) * (u - 1)⁻¹ := this.symm
    calc (u - 1)⁻¹ + 1
        = (u - 1)⁻¹ + (u - 1) * (u - 1)⁻¹ := by rw [mul_inv_cancel₀ hu1sub]
      _ = (1 + (u - 1)) * (u - 1)⁻¹ := by ring
      _ = u * (u - 1)⁻¹ := by ring
  -- (u * (u-1)⁻¹)⁻¹ = (u-1) * u⁻¹
  rw [hstep, mul_inv_rev, inv_inv]
  -- (u-1) * u⁻¹ = 1 - u⁻¹
  have : (u - 1) * u⁻¹ = 1 - u⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hu0, one_mul]
  exact this

-- The map u ↦ (u-1)⁻¹ sends descent-u to descentPred-k
private lemma descent_u_to_k (p : ℕ) [hp : Fact p.Prime]
    (u : ZMod p) (hu0 : u ≠ 0) (hu1 : u ≠ (1 : ZMod p))
    (hdesc : (1 - u⁻¹).val < (u - 1).val) :
    descentPred p ((u - 1)⁻¹) := by
  have hu1sub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  refine ⟨by rwa [ne_eq, inv_eq_zero], ?_, ?_⟩
  · intro h
    exfalso; apply hu0
    have h1 : (u - 1)⁻¹ = -1 := h
    have h2 : u - 1 = (-1 : ZMod p) := by
      calc u - 1 = ((u - 1)⁻¹)⁻¹ := (inv_inv _).symm
        _ = (-1 : ZMod p)⁻¹ := by rw [h1]
        _ = -1 := by simp
    calc u = (u - 1) + 1 := by ring
      _ = -1 + 1 := by rw [h2]
      _ = 0 := by ring
  · rw [show ((u - 1)⁻¹ + 1)⁻¹ = 1 - u⁻¹ from
      inv_add_one_inv_eq p u hu0 hu1,
      show ((u - 1)⁻¹)⁻¹ = u - 1 from inv_inv (u - 1)]
    exact hdesc

-- Injectivity of u ↦ (u-1)⁻¹ on {u ≠ 0 ∧ u ≠ 1}
private lemma inv_sub_one_injective (p : ℕ) [hp : Fact p.Prime] :
    ∀ u v : ZMod p, u ≠ 0 → u ≠ 1 → v ≠ 0 → v ≠ 1 →
    (u - 1)⁻¹ = (v - 1)⁻¹ → u = v := by
  intro u v _ hu1 _ hv1 h
  have hsub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hsub' : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  have hinv : u - 1 = v - 1 := inv_injective h
  have : u = v := by
    have := congr_arg (· + 1) hinv; simp at this; exact this
  exact this

-- Counting: number of u ∈ {u ≠ 0, u ≠ 1} with descent ≥ (p-12)/2
-- For p ≥ 23, descent count ≥ (p-12)/2
private lemma descent_count_large (p : ℕ) [hp : Fact p.Prime]
    (hp3 : 3 < p) (hp23 : 23 ≤ p) :
    (p - 12) / 2 ≤
      (Finset.univ.filter (fun k : ZMod p => descentPred p k)).card := by
  -- Define the descent-u set
  let descentU := Finset.univ.filter (fun u : ZMod p =>
    u ≠ 0 ∧ u ≠ 1 ∧ (1 - u⁻¹).val < (u - 1).val)
  -- Map each descent-u to a descent-k via u ↦ (u-1)⁻¹
  suffices h : (p - 12) / 2 ≤ descentU.card by
    calc (p - 12) / 2 ≤ descentU.card := h
      _ ≤ (Finset.univ.filter (fun k : ZMod p =>
          descentPred p k)).card := by
        apply Finset.card_le_card_of_injOn
          (fun u => (u - 1)⁻¹)
        · intro u hu
          have hu' := (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,
             descent_u_to_k p u hu'.1 hu'.2.1 hu'.2.2⟩
        · intro u hu v hv huv
          have hu' := (Finset.mem_filter.mp hu).2
          have hv' := (Finset.mem_filter.mp hv).2
          exact inv_sub_one_injective p u v
            hu'.1 hu'.2.1 hv'.1 hv'.2.1 huv
  -- Now show descentU.card ≥ (p-12)/2
  -- descentU is filtered by: u ≠ 0 ∧ u ≠ 1 ∧ descent condition
  -- nondescent set: u ≠ 0 ∧ u ≠ 1 ∧ ¬descent
  -- For u nondescent with u ≠ -1, either u is "middle" or -u is descent
  -- Step: show nondescent non-middle u maps to descent -u
  have hp5 : p ≥ 5 := by
    have := hp.out.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := this; omega
  -- The nondescent set
  set nondescentU := Finset.univ.filter (fun u : ZMod p =>
    u ≠ 0 ∧ u ≠ 1 ∧ ¬((1 - u⁻¹).val < (u - 1).val)) with hndef_ndu
  -- middleSet
  set middleU := Finset.univ.filter (fun u : ZMod p =>
    u ≠ 0 ∧ (u + u⁻¹ = -2 ∨ u + u⁻¹ = -1 ∨ u + u⁻¹ = 0 ∨
      u + u⁻¹ = 1 ∨ u + u⁻¹ = 2)) with hndef_mu
  -- U = descentU ∪ nondescentU, disjoint
  -- |U| = p - 2
  have hUcard : (Finset.univ.filter (fun u : ZMod p =>
      u ≠ 0 ∧ u ≠ 1)).card = p - 2 := by
    rw [show (Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ 1)) =
      Finset.univ \ {0, 1} from by
        ext x; simp [Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton]]
    have h01 : (0 : ZMod p) ≠ 1 := by
      intro h; have := ZMod.val_zero (n := p)
      rw [h, val_one p] at this; omega
    rw [Finset.card_sdiff]; simp [ZMod.card, Finset.card_pair h01]
  -- nondescentU ⊆ {u | u ≠ 0 ∧ u ≠ 1}
  -- for u nondescent not middle, -u is descent
  -- u = -1 is a descent (not nondescent)
  have hNeg1_descent : ∀ (u : ZMod p), u = -1 →
      (1 - u⁻¹).val < (u - 1).val := by
    intro u hu; rw [hu]
    simp only [inv_neg, inv_one]
    rw [show (1 : ZMod p) - (-1) = (2 : ZMod p) from by ring,
        show (-1 : ZMod p) - 1 = -(2 : ZMod p) from by ring]
    haveI : NeZero (2 : ZMod p) := by
      constructor; intro h
      have : p ∣ 2 := (natCast_eq_zero_iff 2 p).mp h
      have := Nat.le_of_dvd (by norm_num) this; omega
    rw [ZMod.val_neg_of_ne_zero,
        show (2 : ZMod p).val = 2 from
          ZMod.val_natCast_of_lt (show 2 < p by omega)]
    omega
  -- Injection: nondescent non-middle → descent via u ↦ -u
  have hInjOn : Set.InjOn (fun u : ZMod p => -u)
      (nondescentU \ middleU : Finset (ZMod p)) := by
    intro u _ v _ huv; exact neg_injective huv
  have hMaps : ∀ u ∈ nondescentU \ middleU,
      -u ∈ descentU := by
    intro u hu
    have hsdiff := Finset.mem_sdiff.mp hu
    have hnd := Finset.mem_filter.mp hsdiff.1
    have hu0 : u ≠ 0 := hnd.2.1
    have hu1 : u ≠ 1 := hnd.2.2.1
    have hndesc : ¬((1 - u⁻¹).val < (u - 1).val) := hnd.2.2.2
    -- -u ≠ 0
    have hnu0 : -u ≠ (0 : ZMod p) := neg_ne_zero.mpr hu0
    -- -u ≠ 1 (i.e., u ≠ -1)
    have hnu1 : -u ≠ (1 : ZMod p) := by
      intro heq
      have : u = -1 := by rw [← neg_neg u, heq]
      exact hndesc (hNeg1_descent u this)
    -- If -u were also nondescent, both nondescent → middle
    by_contra h_not
    have : -u ∉ descentU := h_not
    have hnd_nu : ¬((1 - (-u)⁻¹).val < ((-u) - 1).val) := by
      intro hdesc_nu
      exact this (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hnu0, hnu1, hdesc_nu⟩)
    have hval_u := (nondescent_iff_val_sum p u hu0 hu1).mp hndesc
    have hval_nu := (nondescent_iff_val_sum p (-u) hnu0 hnu1).mp hnd_nu
    have hmid := both_nondescent_val_range p hp3 u hu0 hval_u hval_nu
    -- u is middle, contradiction
    exact hsdiff.2 (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hu0, hmid⟩)
  -- Card bound: |nondescentU \ middleU| ≤ |descentU|
  have hCard1 : (nondescentU \ middleU).card ≤ descentU.card :=
    Finset.card_le_card_of_injOn _ hMaps hInjOn
  -- |middleU| ≤ 10
  have hCard2 : middleU.card ≤ 10 := card_middle_le_ten p
  -- |nondescentU| = |nondescentU ∩ middleU| + |nondescentU \ middleU|
  -- ≤ |middleU| + |descentU|
  have hCard3 : nondescentU.card ≤ middleU.card + descentU.card := by
    have := Finset.card_sdiff_add_card_inter nondescentU middleU
    have hinter : (nondescentU ∩ middleU).card ≤ middleU.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  -- |U| = |descentU| + |nondescentU|
  have hCard4 :
    (Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ 1)).card =
      descentU.card + nondescentU.card := by
    rw [show (Finset.univ.filter (fun u : ZMod p => u ≠ 0 ∧ u ≠ 1)) =
      descentU ∪ nondescentU from by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hdesc : (1 - x⁻¹).val < (x - 1).val
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hdesc⟩
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hdesc⟩
        · intro hx; rcases hx with hx | hx <;> {
            have := (Finset.mem_filter.mp hx).2; exact ⟨this.1, this.2.1⟩ }]
    apply Finset.card_union_of_disjoint
    apply Finset.disjoint_filter.mpr
    intro u _ ⟨_, _, h1⟩ ⟨_, _, h2⟩; exact h2 h1
  -- Conclusion: descentU.card ≥ (p - 12) / 2
  rw [hUcard] at hCard4
  -- p - 2 = descentU.card + nondescentU.card
  -- nondescentU.card ≤ 10 + descentU.card
  -- So p - 2 ≤ 2 * descentU.card + 10
  -- descentU.card ≥ (p - 12) / 2
  omega

instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
instance : Fact (Nat.Prime 11) := ⟨by decide⟩
instance : Fact (Nat.Prime 13) := ⟨by decide⟩
instance : Fact (Nat.Prime 17) := ⟨by decide⟩
instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private lemma descent_count_5 :
    1 ≤ (Finset.univ.filter (fun k : ZMod 5 => descentPred 5 k)).card := by native_decide

private lemma descent_count_7 :
    1 ≤ (Finset.univ.filter (fun k : ZMod 7 => descentPred 7 k)).card := by native_decide

private lemma descent_count_11 :
    2 ≤ (Finset.univ.filter (fun k : ZMod 11 => descentPred 11 k)).card := by native_decide

private lemma descent_count_13 :
    3 ≤ (Finset.univ.filter (fun k : ZMod 13 => descentPred 13 k)).card := by native_decide

private lemma descent_count_17 :
    4 ≤ (Finset.univ.filter (fun k : ZMod 17 => descentPred 17 k)).card := by native_decide

private lemma descent_count_19 :
    4 ≤ (Finset.univ.filter (fun k : ZMod 19 => descentPred 19 k)).card := by native_decide

-- Main theorem
theorem putnam_2025_b5 (p : ℕ)
  [hp : Fact p.Prime]
  (hp3 : 3 < p) :
  (#{k : ZMod p | k ≠ 0 ∧ k ≠ -1 ∧ (k + 1)⁻¹.val < k⁻¹.val} : ℝ) > p / 4 - 1 := by
  have hprime := hp.out
  have hp5 : 5 ≤ p := by
    by_contra h; push_neg at h
    have : p = 4 := by omega
    subst this; exact absurd hprime (by decide)
  suffices h : p < 4 * (Finset.univ.filter (fun k : ZMod p => descentPred p k)).card + 4 by
    have hR : (p : ℝ) <
        4 * ((Finset.univ.filter (fun k : ZMod p => descentPred p k)).card : ℝ) + 4 := by
      exact_mod_cast h
    change (↑(Finset.univ.filter (fun k : ZMod p => descentPred p k)).card : ℝ) > ↑p / 4 - 1
    linarith
  by_cases hp23 : 23 ≤ p
  · have hbound := descent_count_large p hp3 hp23
    have hodd := hprime.odd_of_ne_two (by omega)
    obtain ⟨m, hm⟩ := hodd
    have hm11 : m ≥ 11 := by omega
    have hdiv : (p - 12) / 2 = m - 6 := by omega
    rw [hdiv] at hbound
    omega
  · push_neg at hp23
    have hp22 : p ≤ 22 := by omega
    have : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
      interval_cases p <;> simp_all (config := { decide := true })
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · linarith [descent_count_5]
    · linarith [descent_count_7]
    · linarith [descent_count_11]
    · linarith [descent_count_13]
    · linarith [descent_count_17]
    · linarith [descent_count_19]
