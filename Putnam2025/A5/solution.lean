import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
open Finset

def f (n : ℕ) (s : Fin n → ℤˣ) : ℕ :=
  Finset.card {σ : Equiv.Perm (Fin (n + 1)) |
    ∀ i : Fin n, 0 < (s i : ℤ) * ((σ i.succ : ℤ) - (σ i.castSucc : ℤ))}

lemma f_neg_eq (n : ℕ) (w : Fin n → ℤˣ) : f n (fun i => -w i) = f n w := by
  unfold f
  apply Finset.card_nbij (fun σ => σ.trans Fin.revPerm)
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro i; have := hσ i
    simp only [Units.val_neg, neg_mul, neg_pos] at this
    simp only [Equiv.trans_apply, Fin.revPerm_apply]
    have hrev : ((σ i.succ).rev : ℤ) - ((σ i.castSucc).rev : ℤ) = -(((σ i.succ : ℤ)) - ((σ i.castSucc : ℤ))) := by
      simp [Fin.val_rev]; omega
    rw [hrev]; linarith
  · intro σ₁ hσ₁ σ₂ hσ₂ h
    exact Equiv.ext fun i => Fin.rev_injective (by
      have := Equiv.ext_iff.mp h i
      simp only [Equiv.trans_apply, Fin.revPerm_apply] at this; exact this)
  · intro σ hσ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨σ.trans Fin.revPerm, ?_, ?_⟩
    · intro i; have := hσ i
      simp only [Equiv.trans_apply, Fin.revPerm_apply]
      simp only [Units.val_neg, neg_mul, neg_pos]
      have hrev : ((Fin.rev (σ i.succ)) : ℤ) - ((Fin.rev (σ i.castSucc)) : ℤ) = -(((σ i.succ : ℤ)) - ((σ i.castSucc : ℤ))) := by
        simp [Fin.val_rev]; omega
      rw [hrev]; linarith
    · ext i; simp [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]

private lemma adj_eq_pow_neg_one (m : ℕ) (h : (-1 : ℤˣ) ^ m = (-1 : ℤˣ) ^ (m + 1)) : False := by
  rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ m) with hm | hm <;> simp [hm, pow_succ] at h

lemma not_alt_of_adj_eq (n : ℕ) (s : Fin n → ℤˣ) (k : Fin n)
    (hk : k.val + 1 < n) (heq : s k = s ⟨k.val + 1, hk⟩) :
    ¬ ((∀ i : Fin n, s i = (-1) ^ (i.val + 1)) ∨ (∀ i : Fin n, s i = (-1) ^ i.val)) := by
  intro halt
  rcases halt with halt | halt
  · have h1 := halt k
    have h2 := halt ⟨k.val + 1, hk⟩
    rw [h1, h2] at heq
    exact adj_eq_pow_neg_one (k.val + 1) heq
  · have h1 := halt k
    have h2 := halt ⟨k.val + 1, hk⟩
    rw [h1, h2] at heq
    exact adj_eq_pow_neg_one k.val heq

-- DP infrastructure: count permutations by ending rank
noncomputable def upStep (m : ℕ) (v : Fin (m + 1) → ℕ) : Fin (m + 2) → ℕ :=
  fun j => ∑ i : Fin (m + 1), if i.val < j.val then v i else 0

noncomputable def downStep (m : ℕ) (v : Fin (m + 1) → ℕ) : Fin (m + 2) → ℕ :=
  fun j => ∑ i : Fin (m + 1), if j.val ≤ i.val then v i else 0

noncomputable def rankDP : (n : ℕ) → (Fin n → ℤˣ) → (Fin (n + 1) → ℕ)
  | 0, _ => fun _ => 1
  | n + 1, s =>
    let prev := rankDP n (fun i => s i.castSucc)
    if s ⟨n, by omega⟩ = 1
    then upStep n prev
    else downStep n prev

-- upStep always produces a nondecreasing function
lemma upStep_mono (m : ℕ) (v : Fin (m + 1) → ℕ) :
    Monotone (upStep m v) := by
  intro a b hab
  simp only [upStep]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hab) h2
  · exact Nat.zero_le _
  · exact le_rfl

-- downStep always produces a nonincreasing function
lemma downStep_anti (m : ℕ) (v : Fin (m + 1) → ℕ) :
    Antitone (downStep m v) := by
  intro a b hab
  simp only [downStep]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (le_trans (show (a : ℕ) ≤ b from hab) h1) h2
  · exact Nat.zero_le _
  · exact le_rfl

-- rankDP always produces sorted vectors: monotone after upStep, antitone after downStep
lemma rankDP_mono_of_last_up {n : ℕ} {s : Fin (n + 1) → ℤˣ} (hs : s ⟨n, by omega⟩ = 1) :
    Monotone (rankDP (n + 1) s) := by
  simp only [rankDP, hs, ite_true]
  exact upStep_mono n _

lemma rankDP_anti_of_last_down {n : ℕ} {s : Fin (n + 1) → ℤˣ} (hs : s ⟨n, by omega⟩ ≠ 1) :
    Antitone (rankDP (n + 1) s) := by
  simp only [rankDP, show (s ⟨n, by omega⟩ = 1) = False from propext ⟨hs, False.elim⟩, ite_false]
  exact downStep_anti n _

-- Pointwise complement: upStep(j) + downStep(j) = total(v) for each j
lemma upStep_add_downStep (m : ℕ) (v : Fin (m + 1) → ℕ) (j : Fin (m + 2)) :
    upStep m v j + downStep m v j = ∑ i : Fin (m + 1), v i := by
  simp only [upStep, downStep, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  by_cases h : i.val < j.val
  · simp [h, show ¬(j.val ≤ i.val) from by omega]
  · simp [h, show j.val ≤ i.val from by omega]

-- Total complement: ∑ upStep + ∑ downStep = (m+2) * ∑ v
lemma sum_upStep_add_sum_downStep (m : ℕ) (v : Fin (m + 1) → ℕ) :
    ∑ j : Fin (m + 2), upStep m v j + ∑ j : Fin (m + 2), downStep m v j =
    (m + 2) * ∑ i : Fin (m + 1), v i := by
  rw [← Finset.sum_add_distrib]
  simp only [upStep_add_downStep]
  rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]

-- Chebyshev-type: rewrite downStep as upStep of v∘rev reindexed
private lemma downStep_eq_upStep_rev (m : ℕ) (v : Fin (m + 1) → ℕ) (j : Fin (m + 2)) :
    downStep m v j = upStep m (v ∘ Fin.rev) (Fin.rev j) := by
  simp only [downStep, upStep, Function.comp]
  rw [show (∑ i : Fin (m + 1), if (j : ℕ) ≤ (i : ℕ) then v i else 0) =
    (∑ k : Fin (m + 1), if (j : ℕ) ≤ (Fin.rev k : ℕ) then v (Fin.rev k) else 0) from
    (Equiv.sum_comp Fin.revPerm (fun i => if (j : ℕ) ≤ (i : ℕ) then v i else 0)).symm]
  congr 1; ext k
  simp only [Fin.val_rev]
  split_ifs with h1 h2 <;> [rfl; exfalso; exfalso; rfl] <;> omega

private lemma sum_downStep_eq_sum_upStep_rev (m : ℕ) (v : Fin (m + 1) → ℕ) :
    ∑ j : Fin (m + 2), downStep m v j = ∑ j : Fin (m + 2), upStep m (v ∘ Fin.rev) j := by
  conv_lhs => arg 2; ext j; rw [downStep_eq_upStep_rev]
  have := Equiv.sum_comp Fin.revPerm (fun j => upStep m (v ∘ Fin.rev) j)
  simp only [Fin.revPerm_apply] at this
  exact this

-- Chebyshev-type lemma: for antitone v, upStep sum ≥ downStep sum
private lemma sum_downStep_le_upStep_of_antitone (m : ℕ) (v : Fin (m + 1) → ℕ)
    (hv : Antitone v) :
    ∑ j : Fin (m + 2), downStep m v j ≤ ∑ j : Fin (m + 2), upStep m v j := by
  rw [sum_downStep_eq_sum_upStep_rev]
  simp only [upStep]
  rw [show (∑ x : Fin (m + 2), ∑ i : Fin (m + 1), if (i : ℕ) < (x : ℕ) then (v ∘ Fin.rev) i else 0) =
    (∑ i : Fin (m + 1), ∑ x : Fin (m + 2), if (i : ℕ) < (x : ℕ) then (v ∘ Fin.rev) i else 0) from Finset.sum_comm,
    show (∑ x : Fin (m + 2), ∑ i : Fin (m + 1), if (i : ℕ) < (x : ℕ) then v i else 0) =
    (∑ i : Fin (m + 1), ∑ x : Fin (m + 2), if (i : ℕ) < (x : ℕ) then v i else 0) from Finset.sum_comm]
  simp_rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  let w : Fin (m + 1) → ℕ := fun i => (Finset.univ.filter (fun x : Fin (m + 2) => (i : ℕ) < (x : ℕ))).card
  show ∑ i : Fin (m + 1), w i * (v ∘ Fin.rev) i ≤ ∑ i : Fin (m + 1), w i * v i
  simp_rw [show ∀ i : Fin (m + 1), w i * (v ∘ Fin.rev) i = v (Fin.revPerm i) * w i from
    fun i => by rw [mul_comm]; rfl,
    show ∀ i : Fin (m + 1), w i * v i = v i * w i from fun i => mul_comm _ _]
  exact Monovary.sum_comp_perm_mul_le_sum_mul (hv.monovary (fun a b hab => by
    simp only [w]
    exact Finset.card_le_card (Finset.monotone_filter_right _ (fun x => by simp; omega))))

-- Symmetric: for monotone v, downStep sum ≥ upStep sum
private lemma sum_upStep_le_downStep_of_monotone (m : ℕ) (v : Fin (m + 1) → ℕ)
    (hv : Monotone v) :
    ∑ j : Fin (m + 2), upStep m v j ≤ ∑ j : Fin (m + 2), downStep m v j := by
  rw [sum_downStep_eq_sum_upStep_rev]
  simp only [upStep]
  rw [show (∑ x : Fin (m + 2), ∑ i : Fin (m + 1), if (i : ℕ) < (x : ℕ) then (v ∘ Fin.rev) i else 0) =
    (∑ i : Fin (m + 1), ∑ x : Fin (m + 2), if (i : ℕ) < (x : ℕ) then (v ∘ Fin.rev) i else 0) from Finset.sum_comm,
    show (∑ x : Fin (m + 2), ∑ i : Fin (m + 1), if (i : ℕ) < (x : ℕ) then v i else 0) =
    (∑ i : Fin (m + 1), ∑ x : Fin (m + 2), if (i : ℕ) < (x : ℕ) then v i else 0) from Finset.sum_comm]
  simp_rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  let w : Fin (m + 1) → ℕ := fun i => (Finset.univ.filter (fun x : Fin (m + 2) => (i : ℕ) < (x : ℕ))).card
  show ∑ i : Fin (m + 1), w i * v i ≤ ∑ i : Fin (m + 1), w i * (v ∘ Fin.rev) i
  simp_rw [show ∀ i : Fin (m + 1), w i * v i = v (Equiv.refl _ i) * w i from
    fun i => by rw [mul_comm]; rfl,
    show ∀ i : Fin (m + 1), w i * (v ∘ Fin.rev) i = (v ∘ Fin.rev) i * w i from
    fun i => mul_comm _ _]
  have hw : Antitone w := fun a b hab => by
    simp only [w]
    exact Finset.card_le_card (Finset.monotone_filter_right _ (fun x => by simp; omega))
  have hvr : Antitone (v ∘ Fin.rev) := hv.comp_antitone (fun _ _ h => by rwa [Fin.rev_le_rev])
  rw [show (Equiv.refl (Fin (m + 1))) = (Fin.revPerm * Fin.revPerm) from by ext; simp [Fin.revPerm]]
  simp_rw [Equiv.Perm.coe_mul, Function.comp]
  exact Monovary.sum_comp_perm_mul_le_sum_mul (hvr.monovary hw)

-- Two-sided alternating DP vectors: altP always monotone, altN always antitone
-- Recurrence: altP(n+1) = upStep(altN(n)), altN(n+1) = downStep(altP(n))
noncomputable def altPN : (n : ℕ) → (Fin (n + 1) → ℕ) × (Fin (n + 1) → ℕ)
  | 0 => (fun _ => 1, fun _ => 1)
  | n + 1 => (upStep n (altPN n).2, downStep n (altPN n).1)

private noncomputable abbrev altP (n : ℕ) : Fin (n + 1) → ℕ := (altPN n).1
private noncomputable abbrev altN (n : ℕ) : Fin (n + 1) → ℕ := (altPN n).2

private lemma altP_succ (n : ℕ) : altP (n + 1) = upStep n (altN n) := rfl
private lemma altN_succ (n : ℕ) : altN (n + 1) = downStep n (altP n) := rfl

private lemma altP_monotone : ∀ n, Monotone (altP n)
  | 0 => monotone_const
  | n + 1 => by rw [show altP (n + 1) = upStep n (altN n) from rfl]; exact upStep_mono n _

private lemma altN_antitone : ∀ n, Antitone (altN n)
  | 0 => fun _ _ _ => le_refl _
  | n + 1 => by rw [show altN (n + 1) = downStep n (altP n) from rfl]; exact downStep_anti n _

private lemma altN_eq_altP_rev : ∀ n, ∀ j : Fin (n + 1), altN n j = altP n (Fin.rev j)
  | 0, _ => rfl
  | n + 1, j => by
    show downStep n (altP n) j = upStep n (altN n) (Fin.rev j)
    rw [downStep_eq_upStep_rev]
    congr 1
    exact funext (fun i => (altN_eq_altP_rev n i).symm)

-- Adjoint identity: ∑ upStep(v) * w = ∑ v * (suffix sums of w)
private lemma sum_upStep_weighted (m : ℕ) (v : Fin (m + 1) → ℕ) (w : Fin (m + 2) → ℕ) :
    ∑ j : Fin (m + 2), upStep m v j * w j =
    ∑ i : Fin (m + 1), v i * ∑ j : Fin (m + 2), if (i : ℕ) < (j : ℕ) then w j else 0 := by
  simp only [upStep]
  simp_rw [Finset.sum_mul, show ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
    (if (i : ℕ) < (j : ℕ) then v i else 0) * w j =
    if (i : ℕ) < (j : ℕ) then v i * w j else 0 from fun i j => by split_ifs <;> simp]
  rw [Finset.sum_comm]
  congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; split_ifs <;> simp

-- Adjoint identity: ∑ downStep(v) * w = ∑ v * (prefix sums of w)
private lemma sum_downStep_weighted (m : ℕ) (v : Fin (m + 1) → ℕ) (w : Fin (m + 2) → ℕ) :
    ∑ j : Fin (m + 2), downStep m v j * w j =
    ∑ i : Fin (m + 1), v i * ∑ j : Fin (m + 2), if (j : ℕ) ≤ (i : ℕ) then w j else 0 := by
  simp only [downStep]
  simp_rw [Finset.sum_mul, show ∀ (i : Fin (m + 1)) (j : Fin (m + 2)),
    (if (j : ℕ) ≤ (i : ℕ) then v i else 0) * w j =
    if (j : ℕ) ≤ (i : ℕ) then v i * w j else 0 from fun i j => by split_ifs <;> simp]
  rw [Finset.sum_comm]
  congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; split_ifs <;> simp

-- Suffix sums are antitone
private lemma adjoint_up_antitone (m : ℕ) (w : Fin (m + 2) → ℕ) :
    Antitone (fun i : Fin (m + 1) => ∑ j : Fin (m + 2), if (i : ℕ) < (j : ℕ) then w j else 0) := by
  intro a b hab
  apply Finset.sum_le_sum; intro j _
  split_ifs with h1 h2
  · exact le_refl _
  · omega
  · exact Nat.zero_le _
  · exact le_refl _

-- Prefix sums are monotone
private lemma adjoint_down_monotone (m : ℕ) (w : Fin (m + 2) → ℕ) :
    Monotone (fun i : Fin (m + 1) => ∑ j : Fin (m + 2), if (j : ℕ) ≤ (i : ℕ) then w j else 0) := by
  intro a b hab
  apply Finset.sum_le_sum; intro j _
  split_ifs with h1 h2
  · exact le_refl _
  · exact absurd (le_trans h1 hab) h2
  · exact Nat.zero_le _
  · exact le_refl _

-- Rearrangement: for monotone w, ∑ altN * w ≤ ∑ altP * w
private lemma altN_le_altP_of_mono (n : ℕ) (w : Fin (n + 1) → ℕ) (hw : Monotone w) :
    ∑ i, altN n i * w i ≤ ∑ i, altP n i * w i := by
  simp_rw [show ∀ i, altN n i * w i = altP n (Fin.revPerm i) * w i from
    fun i => by rw [Fin.revPerm_apply, ← altN_eq_altP_rev]]
  exact ((altP_monotone n).monovary hw).sum_comp_perm_mul_le_sum_mul

-- Rearrangement: for antitone w, ∑ altP * w ≤ ∑ altN * w
private lemma altP_le_altN_of_anti (n : ℕ) (w : Fin (n + 1) → ℕ) (hw : Antitone w) :
    ∑ i, altP n i * w i ≤ ∑ i, altN n i * w i := by
  simp_rw [show ∀ i, altP n i * w i = altN n (Fin.revPerm i) * w i from
    fun i => by
      rw [Fin.revPerm_apply]
      have := (altN_eq_altP_rev n (Fin.rev i)).symm
      simp [Fin.rev_rev] at this; rw [this]]
  exact ((altN_antitone n).monovary hw).sum_comp_perm_mul_le_sum_mul

-- Main induction: two-sided weighted domination
private lemma rankDP_weighted_bound (n : ℕ) (s : Fin n → ℤˣ) :
    (∀ w : Fin (n + 1) → ℕ, Monotone w →
      ∑ i, rankDP n s i * w i ≤ ∑ i, altP n i * w i) ∧
    (∀ w : Fin (n + 1) → ℕ, Antitone w →
      ∑ i, rankDP n s i * w i ≤ ∑ i, altN n i * w i) := by
  induction n with
  | zero => exact ⟨fun _ _ => le_refl _, fun _ _ => le_refl _⟩
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih (fun i => s i.castSucc)
    constructor
    · intro w hw
      simp only [rankDP]
      split_ifs with hs
      · -- s(n) = 1 → upStep. Use adjoint + ihB (antitone part)
        rw [sum_upStep_weighted, altP_succ, sum_upStep_weighted]
        exact ihB _ (adjoint_up_antitone n w)
      · -- s(n) ≠ 1 → downStep. Use adjoint + ihA + rearrangement
        calc ∑ j, downStep n (rankDP n fun i => s (Fin.castSucc i)) j * w j
            = ∑ i, (rankDP n fun i => s (Fin.castSucc i)) i *
              (∑ j : Fin (n + 2), if (j : ℕ) ≤ (i : ℕ) then w j else 0) :=
                sum_downStep_weighted n _ w
          _ ≤ ∑ i, altP n i * (∑ j : Fin (n + 2), if (j : ℕ) ≤ (i : ℕ) then w j else 0) :=
                ihA _ (adjoint_down_monotone n w)
          _ = ∑ j, downStep n (altP n) j * w j := (sum_downStep_weighted n _ w).symm
          _ = ∑ j, altN (n + 1) j * w j := by rw [← altN_succ]
          _ ≤ ∑ j, altP (n + 1) j * w j := altN_le_altP_of_mono (n + 1) w hw
    · intro w hw
      simp only [rankDP]
      split_ifs with hs
      · -- s(n) = 1 → upStep. Use adjoint + ihB + rearrangement
        calc ∑ j, upStep n (rankDP n fun i => s (Fin.castSucc i)) j * w j
            = ∑ i, (rankDP n fun i => s (Fin.castSucc i)) i *
              (∑ j : Fin (n + 2), if (i : ℕ) < (j : ℕ) then w j else 0) :=
                sum_upStep_weighted n _ w
          _ ≤ ∑ i, altN n i * (∑ j : Fin (n + 2), if (i : ℕ) < (j : ℕ) then w j else 0) :=
                ihB _ (adjoint_up_antitone n w)
          _ = ∑ j, upStep n (altN n) j * w j := (sum_upStep_weighted n _ w).symm
          _ = ∑ j, altP (n + 1) j * w j := by rw [← altP_succ]
          _ ≤ ∑ j, altN (n + 1) j * w j := altP_le_altN_of_anti (n + 1) w hw
      · -- s(n) ≠ 1 → downStep. Use adjoint + ihA (monotone part)
        rw [sum_downStep_weighted, altN_succ, sum_downStep_weighted]
        exact ihA _ (adjoint_down_monotone n w)

-- ∑ altP = ∑ altN (by reversal symmetry)
private lemma sum_altP_eq_sum_altN (n : ℕ) :
    ∑ j : Fin (n + 1), altP n j = ∑ j : Fin (n + 1), altN n j := by
  conv_rhs => arg 2; ext j; rw [altN_eq_altP_rev]
  have := (Equiv.sum_comp Fin.revPerm (altP n)).symm
  simp only [Fin.revPerm_apply] at this
  exact this

-- altP/altN match the actual alternating rankDP (parity-indexed)
private lemma altPN_matches_rankDP_alt_parity : ∀ n : ℕ,
    (Even n → altN n = rankDP n (fun i => (-1 : ℤˣ) ^ i.val)) ∧
    (Odd n → altP n = rankDP n (fun i => (-1 : ℤˣ) ^ i.val))
  | 0 => ⟨fun _ => rfl, fun ⟨k, hk⟩ => by omega⟩
  | n + 1 => by
    have hcast : (fun i : Fin n => (fun j : Fin (n + 1) => (-1 : ℤˣ) ^ j.val) i.castSucc) =
        fun i => (-1 : ℤˣ) ^ i.val := by ext; simp [Fin.val_castSucc]
    obtain ⟨ihE, ihO⟩ := altPN_matches_rankDP_alt_parity n
    constructor
    · intro heven
      have hodd_n : Odd n := by obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
      show downStep n (altP n) = _
      rw [ihO hodd_n]; simp only [rankDP, hcast]
      have hne : (-1 : ℤˣ) ^ n ≠ 1 := by rw [hodd_n.neg_one_pow]; decide
      simp only [show ((-1 : ℤˣ) ^ n = 1) = False from propext ⟨fun h => absurd h hne, False.elim⟩, ite_false]
    · intro hodd
      have heven_n : Even n := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
      show upStep n (altN n) = _
      rw [ihE heven_n]; simp only [rankDP, hcast]
      simp [heven_n.neg_one_pow]
  termination_by n => n

private lemma altPN_matches_rankDP_shift_parity : ∀ n : ℕ,
    (Even n → altP n = rankDP n (fun i => (-1 : ℤˣ) ^ (i.val + 1))) ∧
    (Odd n → altN n = rankDP n (fun i => (-1 : ℤˣ) ^ (i.val + 1)))
  | 0 => ⟨fun _ => rfl, fun ⟨k, hk⟩ => by omega⟩
  | n + 1 => by
    have hcast : (fun i : Fin n => (fun j : Fin (n + 1) => (-1 : ℤˣ) ^ (j.val + 1)) i.castSucc) =
        fun i => (-1 : ℤˣ) ^ (i.val + 1) := by ext; simp [Fin.val_castSucc]
    obtain ⟨ihE, ihO⟩ := altPN_matches_rankDP_shift_parity n
    constructor
    · intro heven
      have hodd_n : Odd n := by obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
      show upStep n (altN n) = _
      rw [ihO hodd_n]; simp only [rankDP, hcast]
      simp [heven.neg_one_pow]
    · intro hodd
      have heven_n : Even n := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
      show downStep n (altP n) = _
      rw [ihE heven_n]; simp only [rankDP, hcast]
      have hne : (-1 : ℤˣ) ^ (n + 1) ≠ 1 := by rw [hodd.neg_one_pow]; decide
      simp only [show ((-1 : ℤˣ) ^ (n + 1) = 1) = False from propext ⟨fun h => absurd h hne, False.elim⟩, ite_false]
  termination_by n => n

private lemma sum_altP_eq_rankDP_alt (n : ℕ) :
    ∑ j : Fin (n + 1), altP n j = ∑ j : Fin (n + 1), rankDP n (fun i => (-1 : ℤˣ) ^ i.val) j := by
  rcases Nat.even_or_odd n with he | ho
  · rw [sum_altP_eq_sum_altN, (altPN_matches_rankDP_alt_parity n).1 he]
  · rw [(altPN_matches_rankDP_alt_parity n).2 ho]

lemma rankDP_sum_le_alt (n : ℕ) (s : Fin n → ℤˣ) :
    ∑ j : Fin (n + 1), rankDP n s j ≤
    ∑ j : Fin (n + 1), rankDP n (fun i => (-1 : ℤˣ) ^ i.val) j := by
  rw [← sum_altP_eq_rankDP_alt]
  have := (rankDP_weighted_bound n s).1 (fun _ => 1) monotone_const
  simp at this
  exact this

-- Insertion permutation: embed Perm(Fin(m+1)) into Perm(Fin(m+2)) by placing j at last position
private noncomputable def insPerm (m : ℕ) (j : Fin (m + 2)) (σ' : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective
    (fun k : Fin (m + 2) => if h : k = Fin.last (m + 1) then j
      else j.succAbove (σ' (k.castPred h)))
    ((Finite.injective_iff_bijective).mp (fun a b hab => by
      by_cases ha : a = Fin.last (m + 1) <;> by_cases hb : b = Fin.last (m + 1)
      · exact ha.trans hb.symm
      · simp [ha, hb] at hab
      · simp [ha, hb] at hab
      · simp [ha, hb] at hab; exact hab))

@[simp] private lemma insPerm_last (m : ℕ) (j : Fin (m + 2)) (σ' : Equiv.Perm (Fin (m + 1))) :
    insPerm m j σ' (Fin.last (m + 1)) = j := by
  simp [insPerm, Equiv.ofBijective_apply]

private lemma insPerm_castSucc (m : ℕ) (j : Fin (m + 2)) (σ' : Equiv.Perm (Fin (m + 1)))
    (k : Fin (m + 1)) :
    insPerm m j σ' k.castSucc = j.succAbove (σ' k) := by
  simp only [insPerm, Equiv.ofBijective_apply, Fin.castSucc_ne_last, dite_false,
    Fin.castPred_castSucc]

private lemma insPerm_injective (m : ℕ) (j : Fin (m + 2)) :
    Function.Injective (insPerm m j) := by
  intro σ₁' σ₂' h
  have key : ∀ k : Fin (m + 1), σ₁' k = σ₂' k := by
    intro k
    have h1 : insPerm m j σ₁' k.castSucc = insPerm m j σ₂' k.castSucc := by rw [h]
    rw [insPerm_castSucc, insPerm_castSucc] at h1
    exact Fin.succAbove_right_injective h1
  exact Equiv.ext key

private lemma succAbove_sign_mul_sub (m : ℕ) (j : Fin (m + 2)) (c : ℤˣ) (a b : Fin (m + 1)) :
    0 < (c : ℤ) * (((j.succAbove a : ℕ) : ℤ) - ((j.succAbove b : ℕ) : ℤ)) ↔
    0 < (c : ℤ) * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) := by
  have hlt : ∀ x y : Fin (m + 1), ((j.succAbove x : ℕ) : ℤ) < ((j.succAbove y : ℕ) : ℤ) ↔
      ((x : ℕ) : ℤ) < ((y : ℕ) : ℤ) := by
    intro x y; simp only [Nat.cast_lt]; exact Fin.succAbove_lt_succAbove_iff
  rcases Int.units_eq_one_or c with hc | hc <;>
    simp only [hc, Units.val_one, Units.val_neg, one_mul, neg_mul, neg_pos, sub_pos, sub_neg, hlt]

private noncomputable def delPerm (m : ℕ) (j : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : σ (Fin.last (m + 1)) = j) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective
    (fun k : Fin (m + 1) =>
      let v := σ k.castSucc
      if h : (v : ℕ) < (j : ℕ) then ⟨v.val, by omega⟩
      else ⟨v.val - 1, by
        have hne : v ≠ j := fun heq => absurd (σ.injective (hσ ▸ heq)) (Fin.castSucc_ne_last k)
        have hgt : (j : ℕ) < v.val := by omega
        omega⟩)
    ((Finite.injective_iff_bijective).mp (fun a b hab => by
      simp only at hab
      have hva : σ a.castSucc ≠ j :=
        fun heq => absurd (σ.injective (hσ ▸ heq)) (Fin.castSucc_ne_last a)
      have hvb : σ b.castSucc ≠ j :=
        fun heq => absurd (σ.injective (hσ ▸ heq)) (Fin.castSucc_ne_last b)
      have : (σ a.castSucc : ℕ) = (σ b.castSucc : ℕ) := by
        by_cases ha : (σ a.castSucc : ℕ) < (j : ℕ) <;> by_cases hb : (σ b.castSucc : ℕ) < (j : ℕ)
        · simp [ha, hb] at hab; exact hab
        · simp [ha, hb] at hab; omega
        · simp [ha, hb] at hab; omega
        · simp [ha, hb] at hab; omega
      exact Fin.castSucc_injective _ (σ.injective (Fin.ext this))))

private lemma delPerm_val (m : ℕ) (j : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : σ (Fin.last (m + 1)) = j) (k : Fin (m + 1)) :
    (delPerm m j σ hσ k : ℕ) =
    if (σ k.castSucc : ℕ) < (j : ℕ) then (σ k.castSucc : ℕ) else (σ k.castSucc : ℕ) - 1 := by
  simp only [delPerm, Equiv.ofBijective_apply]
  split_ifs <;> rfl

private lemma insPerm_delPerm (m : ℕ) (j : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 2)))
    (hσ : σ (Fin.last (m + 1)) = j) :
    insPerm m j (delPerm m j σ hσ) = σ := by
  apply Equiv.ext; intro ⟨k, hk⟩
  by_cases hkl : k = m + 1
  · subst hkl; exact (insPerm_last m j _).trans hσ.symm
  · have hk' : (⟨k, hk⟩ : Fin (m + 2)) = (⟨k, by omega⟩ : Fin (m + 1)).castSucc := rfl
    rw [hk', insPerm_castSucc]
    have hne : σ (⟨k, by omega⟩ : Fin (m + 1)).castSucc ≠ j :=
      fun heq => absurd (σ.injective (hσ ▸ heq)) (Fin.castSucc_ne_last _)
    have hne_val : (σ (⟨k, by omega⟩ : Fin (m + 1)).castSucc : ℕ) ≠ (j : ℕ) :=
      fun h => hne (Fin.ext h)
    apply Fin.ext
    simp only [Fin.succAbove, apply_ite Fin.val, Fin.val_castSucc, Fin.val_succ,
      Fin.lt_iff_val_lt_val, delPerm_val]
    split_ifs <;> omega

private lemma rankDP_eq_card_fiber (n : ℕ) (s : Fin n → ℤˣ) (j : Fin (n + 1)) :
    rankDP n s j =
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) =>
      ∀ i : Fin n, 0 < (s i : ℤ) * ((σ i.succ : ℤ) - (σ i.castSucc : ℤ)))).filter
      (fun σ => σ (Fin.last n) = j)).card := by
  induction n with
  | zero =>
    have hj : j = 0 := by ext; omega
    subst hj; simp only [rankDP]
    have : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) =>
      ∀ i : Fin 0, 0 < (s i : ℤ) * ((σ i.succ : ℤ) - (σ i.castSucc : ℤ)))).filter
      (fun σ => σ (Fin.last 0) = 0) = Finset.univ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun _ => trivial, fun _ => ⟨fun i => Fin.elim0 i, ?_⟩⟩
      show σ (Fin.last 0) = 0
      have h1 := Fin.le_last (σ (Fin.last 0))
      have h2 := Fin.zero_le (σ (Fin.last 0))
      ext; omega
    rw [this]; simp [Fintype.card_perm, Fintype.card_fin]
  | succ m ih =>
    simp only [rankDP]
    split_ifs with hs
    · simp only [upStep]
      simp_rw [ih (fun i => s i.castSucc)]
      simp only [← Finset.sum_filter, ← Finset.card_sigma]
      have hs' : s (Fin.last m) = 1 := hs
      apply Finset.card_bij (fun ⟨i, τ⟩ _ => insPerm m j τ)
      · intro ⟨i, τ⟩ hmem
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        obtain ⟨hi, hτcond, hτlast⟩ := hmem
        refine ⟨fun k => Fin.lastCases ?_ (fun k' => ?_) k, insPerm_last m j τ⟩
        · rw [Fin.succ_last, insPerm_last, insPerm_castSucc, hτlast]
          simp only [hs', Units.val_one, one_mul, sub_pos, Nat.cast_lt]
          exact (Fin.succAbove_lt_iff_castSucc_lt j i).mpr (by exact_mod_cast hi)
        · rw [Fin.succ_castSucc, insPerm_castSucc, insPerm_castSucc]
          exact (succAbove_sign_mul_sub m j (s k'.castSucc) (τ k'.succ) (τ k'.castSucc)).mpr (hτcond k')
      · intro ⟨_, τ₁⟩ hmem₁ ⟨_, τ₂⟩ hmem₂ heq
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₁ hmem₂
        have hτeq := insPerm_injective m j heq; subst hτeq
        exact Sigma.ext (hmem₁.2.2.symm.trans hmem₂.2.2) (heq_of_eq rfl)
      · intro σ hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨hσcond, hσlast⟩ := hmem
        have hlast := hσcond (Fin.last m)
        rw [Fin.succ_last, hσlast] at hlast
        simp only [hs', Units.val_one, one_mul, sub_pos] at hlast
        have hlt : (σ (Fin.last m).castSucc : ℕ) < (j : ℕ) := by exact_mod_cast hlast
        have hfun := Equiv.ext_iff.mp (insPerm_delPerm m j σ hσlast)
        refine ⟨⟨delPerm m j σ hσlast (Fin.last m), delPerm m j σ hσlast⟩, ?_, insPerm_delPerm m j σ hσlast⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun k => ?_, trivial⟩
        · simp [delPerm_val, hlt]
        · have e1 : j.succAbove (delPerm m j σ hσlast k.succ) = σ (k.castSucc : Fin (m + 1)).succ := by
            rw [← insPerm_castSucc m j (delPerm m j σ hσlast) k.succ, ← Fin.succ_castSucc k]; exact hfun _
          have e2 : j.succAbove (delPerm m j σ hσlast k.castSucc) = σ (k.castSucc : Fin (m + 1)).castSucc := by
            rw [← insPerm_castSucc m j (delPerm m j σ hσlast) k.castSucc]; exact hfun _
          exact (succAbove_sign_mul_sub m j (s k.castSucc) (delPerm m j σ hσlast k.succ) (delPerm m j σ hσlast k.castSucc)).mp
            (by rw [show (j.succAbove (delPerm m j σ hσlast k.succ) : ℕ) = (σ (k.castSucc : Fin (m + 1)).succ : ℕ) from congr_arg Fin.val e1,
                    show (j.succAbove (delPerm m j σ hσlast k.castSucc) : ℕ) = (σ (k.castSucc : Fin (m + 1)).castSucc : ℕ) from congr_arg Fin.val e2]
                exact_mod_cast hσcond k.castSucc)
    · simp only [downStep]
      simp_rw [ih (fun i => s i.castSucc)]
      simp only [← Finset.sum_filter, ← Finset.card_sigma]
      have hsneg : s (Fin.last m) = -1 := by
        rcases Int.units_eq_one_or (s (Fin.last m)) with h | h
        · exact absurd h hs
        · exact h
      apply Finset.card_bij (fun ⟨i, τ⟩ _ => insPerm m j τ)
      · intro ⟨i, τ⟩ hmem
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        obtain ⟨hi, hτcond, hτlast⟩ := hmem
        refine ⟨fun k => Fin.lastCases ?_ (fun k' => ?_) k, insPerm_last m j τ⟩
        · rw [Fin.succ_last, insPerm_last, insPerm_castSucc, hτlast, hsneg,
            show ((-1 : ℤˣ) : ℤ) = -1 from rfl]
          have hfin : (j : Fin (m + 2)) < j.succAbove i :=
            (Fin.lt_succAbove_iff_le_castSucc j i).mpr (by exact_mod_cast hi)
          have : ((j : ℕ) : ℤ) < ((j.succAbove i : ℕ) : ℤ) := by exact_mod_cast hfin
          linarith
        · rw [Fin.succ_castSucc, insPerm_castSucc, insPerm_castSucc]
          exact (succAbove_sign_mul_sub m j (s k'.castSucc) (τ k'.succ) (τ k'.castSucc)).mpr (hτcond k')
      · intro ⟨_, τ₁⟩ hmem₁ ⟨_, τ₂⟩ hmem₂ heq
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hmem₁ hmem₂
        have hτeq := insPerm_injective m j heq; subst hτeq
        exact Sigma.ext (hmem₁.2.2.symm.trans hmem₂.2.2) (heq_of_eq rfl)
      · intro σ hmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        obtain ⟨hσcond, hσlast⟩ := hmem
        have hlast := hσcond (Fin.last m)
        rw [Fin.succ_last, hσlast, hsneg, show ((-1 : ℤˣ) : ℤ) = -1 from rfl] at hlast
        have hgt : (j : ℕ) < (σ (Fin.last m).castSucc : ℕ) := by
          by_contra h; push_neg at h
          have : ((σ (Fin.last m).castSucc : ℕ) : ℤ) ≤ ((j : ℕ) : ℤ) := by exact_mod_cast h
          linarith
        have hfun := Equiv.ext_iff.mp (insPerm_delPerm m j σ hσlast)
        refine ⟨⟨delPerm m j σ hσlast (Fin.last m), delPerm m j σ hσlast⟩, ?_, insPerm_delPerm m j σ hσlast⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun k => ?_, trivial⟩
        · simp only [delPerm_val, show ¬((σ (Fin.last m).castSucc : ℕ) < (j : ℕ)) from by omega, ite_false]
          omega
        · have e1 : j.succAbove (delPerm m j σ hσlast k.succ) = σ (k.castSucc : Fin (m + 1)).succ := by
            rw [← insPerm_castSucc m j (delPerm m j σ hσlast) k.succ, ← Fin.succ_castSucc k]; exact hfun _
          have e2 : j.succAbove (delPerm m j σ hσlast k.castSucc) = σ (k.castSucc : Fin (m + 1)).castSucc := by
            rw [← insPerm_castSucc m j (delPerm m j σ hσlast) k.castSucc]; exact hfun _
          exact (succAbove_sign_mul_sub m j (s k.castSucc) (delPerm m j σ hσlast k.succ) (delPerm m j σ hσlast k.castSucc)).mp
            (by rw [show (j.succAbove (delPerm m j σ hσlast k.succ) : ℕ) = (σ (k.castSucc : Fin (m + 1)).succ : ℕ) from congr_arg Fin.val e1,
                    show (j.succAbove (delPerm m j σ hσlast k.castSucc) : ℕ) = (σ (k.castSucc : Fin (m + 1)).castSucc : ℕ) from congr_arg Fin.val e2]
                exact_mod_cast hσcond k.castSucc)

lemma f_eq_sum_rankDP (n : ℕ) (s : Fin n → ℤˣ) :
    f n s = ∑ j : Fin (n + 1), rankDP n s j := by
  simp_rw [rankDP_eq_card_fiber]
  rw [show f n s = (Finset.univ.filter (fun σ : Equiv.Perm (Fin (n + 1)) =>
      ∀ i : Fin n, 0 < (s i : ℤ) * ((σ i.succ : ℤ) - (σ i.castSucc : ℤ)))).card from rfl]
  exact Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin (n + 1)) => σ (Fin.last n)) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))

private lemma prefix_sum_split (m : ℕ) (v : Fin (m + 1) → ℕ) (j : ℕ) (hj : j + 1 < m + 1) :
    (∑ i : Fin (m + 1), if (i : ℕ) ≤ j + 1 then v i else 0) =
    (∑ i : Fin (m + 1), if (i : ℕ) ≤ j then v i else 0) + v ⟨j + 1, by omega⟩ := by
  have : (∑ i : Fin (m + 1), if (i : ℕ) ≤ j + 1 then v i else 0) =
    (∑ i : Fin (m + 1), if (i : ℕ) ≤ j then v i else 0) +
    (∑ i : Fin (m + 1), if i = ⟨j + 1, by omega⟩ then v i else 0) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro ⟨i, hi⟩ _
    simp only [Fin.ext_iff]
    by_cases h1 : i ≤ j
    · have : i ≠ j + 1 := by omega
      simp [show i ≤ j + 1 from by omega, h1, this]
    · by_cases h2 : i = j + 1
      · simp [h2, show ¬(j + 1 ≤ j) from by omega]
      · have : ¬(i ≤ j + 1) := by omega
        simp [this, h1, h2]
  rw [this, Finset.sum_ite_eq']; simp

private lemma eq_of_prefix_dom_and_sum_eq (m : ℕ) (f g : Fin (m + 1) → ℕ)
    (hdom : ∀ k : Fin (m + 1),
      ∑ i : Fin (m + 1), (if (i : ℕ) ≤ (k : ℕ) then f i else 0) ≤
      ∑ i : Fin (m + 1), (if (i : ℕ) ≤ (k : ℕ) then g i else 0))
    (hsum : ∑ k : Fin (m + 1), ∑ i : Fin (m + 1), (if (i : ℕ) ≤ (k : ℕ) then f i else 0) =
            ∑ k : Fin (m + 1), ∑ i : Fin (m + 1), (if (i : ℕ) ≤ (k : ℕ) then g i else 0)) :
    f = g := by
  have hpref_eq : ∀ k : Fin (m + 1),
      ∑ i : Fin (m + 1), (if (i : ℕ) ≤ (k : ℕ) then f i else 0) =
      ∑ i : Fin (m + 1), (if (i : ℕ) ≤ (k : ℕ) then g i else 0) := by
    by_contra hne; push_neg at hne; obtain ⟨k, hk⟩ := hne
    exact absurd hsum (ne_of_lt (Finset.sum_lt_sum (fun j _ => hdom j)
      ⟨k, Finset.mem_univ _, lt_of_le_of_ne (hdom k) hk⟩))
  funext ⟨j, hj⟩
  induction j with
  | zero =>
    have h := hpref_eq ⟨0, by omega⟩; simp only [Fin.val_mk] at h
    have hsimp : ∀ v : Fin (m + 1) → ℕ,
        (∑ i : Fin (m + 1), if (i : ℕ) ≤ 0 then v i else 0) = v ⟨0, by omega⟩ := by
      intro v; rw [show (∑ i : Fin (m + 1), if (i : ℕ) ≤ 0 then v i else 0) =
        ∑ i : Fin (m + 1), if i = ⟨0, by omega⟩ then v i else 0 from by
        apply Finset.sum_congr rfl; intro ⟨i, _⟩ _; simp [Fin.ext_iff]]
      simp [Finset.sum_ite_eq']
    rw [hsimp, hsimp] at h; exact h
  | succ j ih =>
    have h1 := hpref_eq ⟨j + 1, hj⟩
    have h0 := hpref_eq ⟨j, by omega⟩
    simp only [Fin.val_mk] at h1 h0
    rw [prefix_sum_split m f j (by omega), prefix_sum_split m g j (by omega)] at h1
    linarith [ih (by omega)]

private lemma eq_of_antitone_dom_upStep_eq (m : ℕ) (f g : Fin (m + 1) → ℕ)
    (hdom : ∀ w : Fin (m + 1) → ℕ, Antitone w → ∑ i, f i * w i ≤ ∑ i, g i * w i)
    (hstep : ∑ j : Fin (m + 2), upStep m f j = ∑ j : Fin (m + 2), upStep m g j) :
    f = g := by
  apply eq_of_prefix_dom_and_sum_eq
  · intro k
    have := hdom (fun i => if (i : ℕ) ≤ (k : ℕ) then 1 else 0)
      (fun a b hab => by simp only; split_ifs with h1 h2 <;> omega)
    simp only [mul_ite, mul_one, mul_zero] at this; exact this
  · have hkey : ∀ (v : Fin (m + 1) → ℕ),
        ∑ j : Fin (m + 2), upStep m v j =
        ∑ k : Fin (m + 1), ∑ i : Fin (m + 1), (if (i : ℕ) ≤ (k : ℕ) then v i else 0) := by
      intro v; rw [Fin.sum_univ_succ]
      have h0 : upStep m v 0 = 0 := by
        simp only [upStep]; exact Finset.sum_eq_zero (fun i _ => by split_ifs with h <;> simp_all)
      rw [h0, zero_add]; congr 1; ext ⟨k, hk⟩
      simp only [upStep]; apply Finset.sum_congr rfl; intro ⟨i, hi⟩ _
      simp only [Fin.val_mk]; split_ifs with h1 h2 <;> simp_all [Fin.val_mk] <;> omega
    rw [hkey, hkey] at hstep; exact hstep

private lemma eq_of_monotone_dom_downStep_eq (m : ℕ) (f g : Fin (m + 1) → ℕ)
    (hdom : ∀ w : Fin (m + 1) → ℕ, Monotone w → ∑ i, f i * w i ≤ ∑ i, g i * w i)
    (hstep : ∑ j : Fin (m + 2), downStep m f j = ∑ j : Fin (m + 2), downStep m g j) :
    f = g := by
  suffices hrev : f ∘ Fin.rev = g ∘ Fin.rev by
    ext i; have := congr_fun hrev (Fin.rev i)
    simp only [Function.comp, Fin.rev_rev] at this; exact this
  exact eq_of_antitone_dom_upStep_eq m (f ∘ Fin.rev) (g ∘ Fin.rev)
    (fun w hw => by
      have e : ∀ (h : Fin (m + 1) → ℕ),
          ∑ i, (h ∘ Fin.rev) i * w i = ∑ i, h i * (w ∘ Fin.rev) i := fun h => by
        show ∑ i, h (Fin.rev i) * w i = ∑ i, h i * w (Fin.rev i)
        have := Equiv.sum_comp Fin.revPerm (fun i => h (Fin.rev i) * w i)
        simp only [Fin.revPerm_apply, Fin.rev_rev] at this
        exact this.symm
      rw [e f, e g]
      exact hdom (w ∘ Fin.rev) (fun a b hab => hw (Fin.rev_le_rev.mpr hab)))
    (by rw [← sum_downStep_eq_sum_upStep_rev, ← sum_downStep_eq_sum_upStep_rev]; exact hstep)

private lemma altP_sum_pos : ∀ k, 0 < ∑ i : Fin (k + 1), altP k i
  | 0 => by simp [altP, altPN]
  | k + 1 => by
    suffices h : 0 < altP (k + 1) (Fin.last (k + 1)) from
      lt_of_lt_of_le h (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    show 0 < upStep k (altN k) (Fin.last (k + 1))
    simp only [upStep]
    rw [show (∑ i : Fin (k + 1), if (i : ℕ) < (Fin.last (k + 1) : ℕ) then altN k i else 0) =
      ∑ i : Fin (k + 1), altN k i from by
      apply Finset.sum_congr rfl; intro ⟨i, hi⟩ _
      split_ifs with h
      · rfl
      · exfalso; simp [Fin.val_last] at h; omega]
    rw [show (∑ i : Fin (k + 1), altN k i) = ∑ i : Fin (k + 1), altP k i from by
      conv_lhs => arg 2; ext i; rw [altN_eq_altP_rev k i]
      exact Equiv.sum_comp Fin.revPerm (fun i => altP k i)]
    exact altP_sum_pos k

private lemma altP_ne_altN (n : ℕ) (hn : 1 ≤ n) : altP n ≠ altN n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  intro h
  have hP0 : altP (k + 1) ⟨0, by omega⟩ = 0 := by
    show upStep k (altN k) ⟨0, by omega⟩ = 0
    simp only [upStep]; exact Finset.sum_eq_zero (fun i _ => by split_ifs with h; omega; rfl)
  have hN0 : 0 < altN (k + 1) ⟨0, by omega⟩ := by
    show 0 < downStep k (altP k) ⟨0, by omega⟩
    simp only [downStep]
    rw [show (∑ i : Fin (k + 1), if (⟨0, by omega⟩ : Fin (k + 2)).val ≤ (i : ℕ) then altP k i else 0) =
      ∑ i : Fin (k + 1), altP k i from by
      apply Finset.sum_congr rfl; intro i _; simp]
    exact altP_sum_pos k
  have h0 := congr_fun h ⟨0, by omega⟩; rw [hP0] at h0; omega

lemma rankDP_sum_eq_alt_iff (n : ℕ) (hn : 1 ≤ n) (s : Fin n → ℤˣ)
    (heq : ∑ j : Fin (n + 1), rankDP n s j =
           ∑ j : Fin (n + 1), rankDP n (fun i => (-1 : ℤˣ) ^ i.val) j) :
    (∀ i : Fin n, s i = (-1) ^ (i.val + 1)) ∨ (∀ i : Fin n, s i = (-1) ^ i.val) := by
  induction n with
  | zero => omega
  | succ m ih =>
    obtain rfl | hm := Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
    · rcases Int.units_eq_one_or (s ⟨0, by omega⟩) with h | h
      · right; intro ⟨i, hi⟩; simp only [Fin.val_mk] at *; interval_cases i <;> simpa using h
      · left; intro ⟨i, hi⟩; simp only [Fin.val_mk] at *; interval_cases i <;> simpa using h
    · set s' : Fin m → ℤˣ := fun i => s i.castSucc
      obtain ⟨hdom_mono, hdom_anti⟩ := rankDP_weighted_bound m s'
      rcases Int.units_eq_one_or (s ⟨m, by omega⟩) with hs_last | hs_last
      · -- upStep case: s(m) = 1
        have hrdp : ∀ j, rankDP (m + 1) s j = upStep m (rankDP m s') j := fun j => by
          simp only [rankDP]; rw [if_pos hs_last]
        have hpw : rankDP m s' = altN m := by
          apply eq_of_antitone_dom_upStep_eq m _ _ hdom_anti
          have lhs_eq : ∑ j, upStep m (rankDP m s') j = ∑ j, rankDP (m + 1) s j := by
            apply Finset.sum_congr rfl; intro j _; exact (hrdp j).symm
          have rhs_eq : ∑ j, upStep m (altN m) j = ∑ j, altP (m + 1) j := by
            congr 1
          linarith [sum_altP_eq_rankDP_alt (m + 1)]
        have hsum_ih : ∑ j, rankDP m s' j = ∑ j, rankDP m (fun i => (-1 : ℤˣ) ^ i.val) j := by
          have h1 : ∑ j, rankDP m s' j = ∑ j, altN m j := by congr 1
          rw [h1, ← sum_altP_eq_sum_altN, sum_altP_eq_rankDP_alt]
        rcases ih (by omega : 1 ≤ m) s' hsum_ih with hsub | hsub
        · have hm_odd : Odd m := by
            rcases Nat.even_or_odd m with he | ho
            · exfalso
              rw [funext hsub, ← (altPN_matches_rankDP_shift_parity m).1 he] at hpw
              exact altP_ne_altN m (by omega) hpw
            · exact ho
          left; intro ⟨i, hi⟩
          by_cases hlt : i < m
          · exact hsub ⟨i, hlt⟩
          · have him : m = i := by omega
            subst him
            have heven_m1 : Even (m + 1) := by obtain ⟨k, hk⟩ := hm_odd; exact ⟨k + 1, by omega⟩
            exact hs_last.trans heven_m1.neg_one_pow.symm
        · have hm_even : Even m := by
            rcases Nat.even_or_odd m with he | ho
            · exact he
            · exfalso
              rw [funext hsub, ← (altPN_matches_rankDP_alt_parity m).2 ho] at hpw
              exact altP_ne_altN m (by omega) hpw
          right; intro ⟨i, hi⟩
          by_cases hlt : i < m
          · exact hsub ⟨i, hlt⟩
          · have him : m = i := by omega
            subst him
            exact hs_last.trans hm_even.neg_one_pow.symm
      · -- downStep case: s(m) = -1
        have hrdp : ∀ j, rankDP (m + 1) s j = downStep m (rankDP m s') j := fun j => by
          simp only [rankDP]; rw [if_neg (by rw [hs_last]; decide)]
        have hpw : rankDP m s' = altP m := by
          apply eq_of_monotone_dom_downStep_eq m _ _ hdom_mono
          have lhs_eq : ∑ j, downStep m (rankDP m s') j = ∑ j, rankDP (m + 1) s j := by
            apply Finset.sum_congr rfl; intro j _; exact (hrdp j).symm
          have rhs_eq : ∑ j, downStep m (altP m) j = ∑ j, altN (m + 1) j := by
            congr 1
          linarith [sum_altP_eq_rankDP_alt (m + 1), sum_altP_eq_sum_altN (m + 1)]
        have hsum_ih : ∑ j, rankDP m s' j = ∑ j, rankDP m (fun i => (-1 : ℤˣ) ^ i.val) j := by
          have h1 : ∑ j, rankDP m s' j = ∑ j, altP m j := by congr 1
          rw [h1, sum_altP_eq_rankDP_alt]
        rcases ih (by omega : 1 ≤ m) s' hsum_ih with hsub | hsub
        · have hm_even : Even m := by
            rcases Nat.even_or_odd m with he | ho
            · exact he
            · exfalso
              rw [funext hsub, ← (altPN_matches_rankDP_shift_parity m).2 ho] at hpw
              exact altP_ne_altN m (by omega) hpw.symm
          left; intro ⟨i, hi⟩
          by_cases hlt : i < m
          · exact hsub ⟨i, hlt⟩
          · have him : m = i := by omega
            subst him
            have hodd_m1 : Odd (m + 1) := by obtain ⟨k, hk⟩ := hm_even; exact ⟨k, by omega⟩
            exact hs_last.trans hodd_m1.neg_one_pow.symm
        · have hm_odd : Odd m := by
            rcases Nat.even_or_odd m with he | ho
            · exfalso
              rw [funext hsub, ← (altPN_matches_rankDP_alt_parity m).1 he] at hpw
              exact altP_ne_altN m (by omega) hpw.symm
            · exact ho
          right; intro ⟨i, hi⟩
          by_cases hlt : i < m
          · exact hsub ⟨i, hlt⟩
          · have him : m = i := by omega
            subst him
            exact hs_last.trans hm_odd.neg_one_pow.symm

private lemma f_le_alternating (n : ℕ) (s : Fin n → ℤˣ) :
    f n s ≤ f n (fun i => (-1 : ℤˣ) ^ i.val) := by
  rw [f_eq_sum_rankDP n s, f_eq_sum_rankDP n (fun i => (-1 : ℤˣ) ^ i.val)]
  exact rankDP_sum_le_alt n s

private lemma f_eq_alternating_iff (n : ℕ) (hn : 1 ≤ n) (s : Fin n → ℤˣ)
    (heq : f n s = f n (fun i => (-1 : ℤˣ) ^ i.val)) :
    (∀ i : Fin n, s i = (-1) ^ (i.val + 1)) ∨ (∀ i : Fin n, s i = (-1) ^ i.val) := by
  rw [f_eq_sum_rankDP n s, f_eq_sum_rankDP n (fun i => (-1 : ℤˣ) ^ i.val)] at heq
  exact rankDP_sum_eq_alt_iff n hn s heq

lemma f_lt_alternating (n : ℕ) (hn : 1 ≤ n) (s : Fin n → ℤˣ)
    (hs : ¬ ((∀ i : Fin n, s i = (-1) ^ (i.val + 1)) ∨ (∀ i : Fin n, s i = (-1) ^ i.val))) :
    f n s < f n (fun i => (-1 : ℤˣ) ^ i.val) :=
  lt_of_le_of_ne (f_le_alternating n s) (fun heq => hs (f_eq_alternating_iff n hn s heq))

lemma local_improvement (n : ℕ) (s : Fin n → ℤˣ) (k : Fin n)
    (hk : k.val + 1 < n) (heq : s k = s ⟨k.val + 1, hk⟩) :
    ∃ t : Fin n → ℤˣ, f n s < f n t :=
  ⟨_, f_lt_alternating n (by omega) s (not_alt_of_adj_eq n s k hk heq)⟩

lemma maximizer_implies_alternating_or_shifted (n : ℕ) (hn : 1 ≤ n) (s : Fin n → ℤˣ)
    (hs : ∀ t : Fin n → ℤˣ, f n t ≤ f n s) :
    (∀ i : Fin n, s i = (-1) ^ (i.val + 1)) ∨ (∀ i : Fin n, s i = (-1) ^ i.val) :=
  f_eq_alternating_iff n hn s (le_antisymm (f_le_alternating n s) (hs _))

-- Helper lemma derived from the confirmed NL sketch.
-- Source NL sketch step 5: For the “if” direction, fix one alternating pattern $a$ and prove by induction on $n$ the Entringer-type endpoint recurrence for alternating orientations: removing the location of the maximum element $n$ from a valid permutation splits the remaining entries into an independent left alternating block and right alternating block, and summing over the possible positions of $n$ gives the standard recurrence for alternating permutation numbers. This identifies $f(n,a)$ with the alternating Euler number.
-- Source NL sketch step 6: Establish a comparison recurrence for arbitrary $s$: choose a local extremum position where the value $n$ may sit in a valid permutation, delete that position, and obtain a sum of products of counts from the left and right subproblems; show term-by-term that each left and right subproblem has count at most the corresponding alternating subproblem of the same size, with strict inequality somewhere unless the original signs were already alternating throughout.
lemma alternating_maximizes_f (n : ℕ) (hn : 1 ≤ n) (s : Fin n → ℤˣ) :
    ((∀ i : Fin n, s i = (-1) ^ (i.val + 1)) ∨ (∀ i : Fin n, s i = (-1) ^ i.val)) →
    (∀ t : Fin n → ℤˣ, f n t ≤ f n s) := by
  intro hs t
  have hle := f_le_alternating n t
  rcases hs with hs | hs
  · suffices f n (fun i => (-1 : ℤˣ) ^ i.val) = f n s by linarith
    symm
    calc f n s
        = f n (fun i => -(fun j : Fin n => (-1 : ℤˣ) ^ j.val) i) := by
            congr 1; funext i; simp [hs i, pow_succ']
      _ = f n (fun j => (-1 : ℤˣ) ^ j.val) := f_neg_eq n _
  · suffices f n (fun i => (-1 : ℤˣ) ^ i.val) = f n s by linarith
    congr 1; funext i; exact (hs i).symm

theorem putnam_2025_a5
    (n : ℕ)
    (hn : 1 ≤ n)
    (s : Fin n → ℤˣ) :
    (∀ t : Fin n → ℤˣ, f n t ≤ f n s) ↔
    (∀ i : Fin n, s i = (-1) ^ (i.val + 1)) ∨ (∀ i : Fin n, s i = (-1) ^ i.val) := by
  exact ⟨maximizer_implies_alternating_or_shifted n hn s, alternating_maximizes_f n hn s⟩
