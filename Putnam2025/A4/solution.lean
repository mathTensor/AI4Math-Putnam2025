import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 400000
open Classical

private def Good (k : ℕ) : Prop :=
  k > 0 ∧
  ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
    ∀ i j : Fin 2025,
      A i * A j = A j * A i ↔
        |(i : ℤ) - (j : ℤ)| ∈ ({0, 1, 2024} : Set ℤ)

private lemma not_good_1 : ¬ Good 1 := by
  intro ⟨_, A, hA⟩
  have h02 := (hA ⟨0, by omega⟩ ⟨2, by omega⟩).mp (by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm])
  simp at h02

set_option maxHeartbeats 400000 in
private lemma commute_of_commute_nonscalar_fin2
    (M X Y : Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ¬ ∃ c : ℝ, M = Matrix.scalar (Fin 2) c)
    (hXM : X * M = M * X) (hYM : Y * M = M * Y) :
    X * Y = Y * X := by
  have hXM' := fun i j => congr_fun (congr_fun hXM i) j
  have hYM' := fun i j => congr_fun (congr_fun hYM i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hXM' hYM'
  have xm00 := hXM' 0 0; have xm01 := hXM' 0 1
  have xm10 := hXM' 1 0; have xm11 := hXM' 1 1
  have ym00 := hYM' 0 0; have ym01 := hYM' 0 1
  have ym10 := hYM' 1 0; have ym11 := hYM' 1 1
  push_neg at hM
  have h1 : X 0 1 * M 1 0 = M 0 1 * X 1 0 := by linarith
  have h2 : M 0 1 * (X 0 0 - X 1 1) = (M 0 0 - M 1 1) * X 0 1 := by linarith
  have h3 : M 1 0 * (X 0 0 - X 1 1) = (M 0 0 - M 1 1) * X 1 0 := by linarith
  have h4 : Y 0 1 * M 1 0 = M 0 1 * Y 1 0 := by linarith
  have h5 : M 0 1 * (Y 0 0 - Y 1 1) = (M 0 0 - M 1 1) * Y 0 1 := by linarith
  have h6 : M 1 0 * (Y 0 0 - Y 1 1) = (M 0 0 - M 1 1) * Y 1 0 := by linarith
  have hM' : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1 := by
    by_contra h; push_neg at h
    apply hM (M 0 0)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.scalar_apply] <;> linarith [h.1, h.2.1, h.2.2]
  clear hXM' hYM' xm00 xm01 xm10 xm11 ym00 ym01 ym10 ym11 hXM hYM hM
  have key1 : X 0 1 * Y 1 0 = Y 0 1 * X 1 0 := by
    rcases hM' with hb | hc | hd
    · apply mul_left_cancel₀ hb
      calc M 0 1 * (X 0 1 * Y 1 0) = X 0 1 * (M 0 1 * Y 1 0) := by ring
        _ = X 0 1 * (Y 0 1 * M 1 0) := by rw [h4]
        _ = Y 0 1 * (X 0 1 * M 1 0) := by ring
        _ = Y 0 1 * (M 0 1 * X 1 0) := by rw [h1]
        _ = M 0 1 * (Y 0 1 * X 1 0) := by ring
    · apply mul_left_cancel₀ hc
      calc M 1 0 * (X 0 1 * Y 1 0) = X 0 1 * M 1 0 * Y 1 0 := by ring
        _ = M 0 1 * X 1 0 * Y 1 0 := by rw [h1]
        _ = M 0 1 * Y 1 0 * X 1 0 := by ring
        _ = Y 0 1 * M 1 0 * X 1 0 := by rw [h4]
        _ = M 1 0 * (Y 0 1 * X 1 0) := by ring
    · apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
      calc (M 0 0 - M 1 1) * (X 0 1 * Y 1 0)
            = X 0 1 * ((M 0 0 - M 1 1) * Y 1 0) := by ring
        _ = X 0 1 * (M 1 0 * (Y 0 0 - Y 1 1)) := by rw [h6]
        _ = (X 0 1 * M 1 0) * (Y 0 0 - Y 1 1) := by ring
        _ = (M 0 1 * X 1 0) * (Y 0 0 - Y 1 1) := by rw [h1]
        _ = (M 0 1 * (Y 0 0 - Y 1 1)) * X 1 0 := by ring
        _ = ((M 0 0 - M 1 1) * Y 0 1) * X 1 0 := by rw [h5]
        _ = (M 0 0 - M 1 1) * (Y 0 1 * X 1 0) := by ring
  have key2 : (X 0 0 - X 1 1) * Y 0 1 = (Y 0 0 - Y 1 1) * X 0 1 := by
    rcases hM' with hb | hc | hd
    · apply mul_left_cancel₀ hb
      calc M 0 1 * ((X 0 0 - X 1 1) * Y 0 1)
            = (M 0 1 * (X 0 0 - X 1 1)) * Y 0 1 := by ring
        _ = ((M 0 0 - M 1 1) * X 0 1) * Y 0 1 := by rw [h2]
        _ = ((M 0 0 - M 1 1) * Y 0 1) * X 0 1 := by ring
        _ = (M 0 1 * (Y 0 0 - Y 1 1)) * X 0 1 := by rw [h5]
        _ = M 0 1 * ((Y 0 0 - Y 1 1) * X 0 1) := by ring
    · apply mul_left_cancel₀ hc
      calc M 1 0 * ((X 0 0 - X 1 1) * Y 0 1)
            = (M 1 0 * (X 0 0 - X 1 1)) * Y 0 1 := by ring
        _ = ((M 0 0 - M 1 1) * X 1 0) * Y 0 1 := by rw [h3]
        _ = X 1 0 * ((M 0 0 - M 1 1) * Y 0 1) := by ring
        _ = X 1 0 * (M 0 1 * (Y 0 0 - Y 1 1)) := by rw [h5]
        _ = (X 0 1 * M 1 0) * (Y 0 0 - Y 1 1) := by rw [h1]; ring
        _ = X 0 1 * (M 1 0 * (Y 0 0 - Y 1 1)) := by ring
        _ = X 0 1 * ((M 0 0 - M 1 1) * Y 1 0) := by rw [h6]
        _ = ((M 0 0 - M 1 1) * Y 1 0) * X 0 1 := by ring
        _ = (M 1 0 * (Y 0 0 - Y 1 1)) * X 0 1 := by rw [h6]
        _ = M 1 0 * ((Y 0 0 - Y 1 1) * X 0 1) := by ring
    · apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
      calc (M 0 0 - M 1 1) * ((X 0 0 - X 1 1) * Y 0 1)
            = (X 0 0 - X 1 1) * ((M 0 0 - M 1 1) * Y 0 1) := by ring
        _ = (X 0 0 - X 1 1) * (M 0 1 * (Y 0 0 - Y 1 1)) := by rw [h5]
        _ = (Y 0 0 - Y 1 1) * (M 0 1 * (X 0 0 - X 1 1)) := by ring
        _ = (Y 0 0 - Y 1 1) * ((M 0 0 - M 1 1) * X 0 1) := by rw [h2]
        _ = (M 0 0 - M 1 1) * ((Y 0 0 - Y 1 1) * X 0 1) := by ring
  have key3 : (X 0 0 - X 1 1) * Y 1 0 = (Y 0 0 - Y 1 1) * X 1 0 := by
    rcases hM' with hb | hc | hd
    · apply mul_left_cancel₀ hb
      calc M 0 1 * ((X 0 0 - X 1 1) * Y 1 0)
            = (M 0 1 * (X 0 0 - X 1 1)) * Y 1 0 := by ring
        _ = ((M 0 0 - M 1 1) * X 0 1) * Y 1 0 := by rw [h2]
        _ = X 0 1 * ((M 0 0 - M 1 1) * Y 1 0) := by ring
        _ = X 0 1 * (M 1 0 * (Y 0 0 - Y 1 1)) := by rw [h6]
        _ = (X 0 1 * M 1 0) * (Y 0 0 - Y 1 1) := by ring
        _ = (M 0 1 * X 1 0) * (Y 0 0 - Y 1 1) := by rw [h1]
        _ = X 1 0 * (M 0 1 * (Y 0 0 - Y 1 1)) := by ring
        _ = X 1 0 * ((M 0 0 - M 1 1) * Y 0 1) := by rw [h5]
        _ = ((M 0 0 - M 1 1) * Y 0 1) * X 1 0 := by ring
        _ = (M 0 1 * (Y 0 0 - Y 1 1)) * X 1 0 := by rw [h5]
        _ = M 0 1 * ((Y 0 0 - Y 1 1) * X 1 0) := by ring
    · apply mul_left_cancel₀ hc
      calc M 1 0 * ((X 0 0 - X 1 1) * Y 1 0)
            = (M 1 0 * (X 0 0 - X 1 1)) * Y 1 0 := by ring
        _ = ((M 0 0 - M 1 1) * X 1 0) * Y 1 0 := by rw [h3]
        _ = ((M 0 0 - M 1 1) * Y 1 0) * X 1 0 := by ring
        _ = (M 1 0 * (Y 0 0 - Y 1 1)) * X 1 0 := by rw [h6]
        _ = M 1 0 * ((Y 0 0 - Y 1 1) * X 1 0) := by ring
    · apply mul_left_cancel₀ (sub_ne_zero.mpr hd)
      calc (M 0 0 - M 1 1) * ((X 0 0 - X 1 1) * Y 1 0)
            = (X 0 0 - X 1 1) * ((M 0 0 - M 1 1) * Y 1 0) := by ring
        _ = (X 0 0 - X 1 1) * (M 1 0 * (Y 0 0 - Y 1 1)) := by rw [h6]
        _ = (Y 0 0 - Y 1 1) * (M 1 0 * (X 0 0 - X 1 1)) := by ring
        _ = (Y 0 0 - Y 1 1) * ((M 0 0 - M 1 1) * X 1 0) := by rw [h3]
        _ = (M 0 0 - M 1 1) * ((Y 0 0 - Y 1 1) * X 1 0) := by ring
  clear hM' h1 h2 h3 h4 h5 h6
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · change X 0 0 * Y 0 0 + X 0 1 * Y 1 0 = Y 0 0 * X 0 0 + Y 0 1 * X 1 0; linarith
  · change X 0 0 * Y 0 1 + X 0 1 * Y 1 1 = Y 0 0 * X 0 1 + Y 0 1 * X 1 1; nlinarith
  · change X 1 0 * Y 0 0 + X 1 1 * Y 1 0 = Y 1 0 * X 0 0 + Y 1 1 * X 1 0; nlinarith
  · change X 1 0 * Y 0 1 + X 1 1 * Y 1 1 = Y 1 0 * X 0 1 + Y 1 1 * X 1 1; linarith

private lemma not_good_2 : ¬ Good 2 := by
  intro ⟨_, A, hA⟩
  have h01 : A 0 * A 1 = A 1 * A 0 := (hA 0 1).mpr (by simp [Set.mem_insert_iff])
  have h12 : A 1 * A 2 = A 2 * A 1 := (hA 1 2).mpr (by simp [Set.mem_insert_iff])
  have h02 : ¬ (A 0 * A 2 = A 2 * A 0) := by
    intro h; have := (hA 0 2).mp h; simp at this
  by_cases hsc : ∃ c : ℝ, A 1 = Matrix.scalar (Fin 2) c
  · obtain ⟨c, hc⟩ := hsc
    have h13 : ¬ (|(1 : ℤ) - (3 : ℤ)| ∈ ({0, 1, 2024} : Set ℤ)) := by simp
    have : A 1 * A 3 = A 3 * A 1 := by
      rw [hc]; ext i j; simp [Matrix.mul_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply]; ring
    exact h13 ((hA 1 3).mp this)
  · exact h02 (commute_of_commute_nonscalar_fin2 (A 1) (A 0) (A 2) hsc h01 h12.symm)

private def uvec3 (n : ℕ) : Fin 3 → ℝ := ![1, (n : ℝ), (n : ℝ) ^ 2]
private def vvec3 (p s : ℕ) : Fin 3 → ℝ := ![(p : ℝ) * s, -((p : ℝ) + s), 1]
private lemma uvec3_zero (n : ℕ) : uvec3 n 0 = 1 := by unfold uvec3; simp
private lemma uvec3_one (n : ℕ) : uvec3 n 1 = (n : ℝ) := by unfold uvec3; simp

private def Amat (i : Fin 2025) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.vecMulVec (uvec3 i.val) (vvec3 ((i.val + 2024) % 2025) ((i.val + 1) % 2025))

private lemma Amat_mul_eq (i j : Fin 2025) :
    Amat i * Amat j =
      (vvec3 ((i.val + 2024) % 2025) ((i.val + 1) % 2025) ⬝ᵥ uvec3 j.val) •
        Matrix.vecMulVec (uvec3 i.val)
          (vvec3 ((j.val + 2024) % 2025) ((j.val + 1) % 2025)) := by
  unfold Amat
  rw [Matrix.vecMulVec_mul_vecMulVec]
  ext r c
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma dot_vvec3_uvec3 (p s n : ℕ) :
    vvec3 p s ⬝ᵥ uvec3 n = ((n : ℝ) - p) * ((n : ℝ) - s) := by
  unfold dotProduct uvec3 vvec3; simp [Fin.sum_univ_three]; ring

private lemma vvec3_two (p s : ℕ) : vvec3 p s 2 = 1 := by unfold vvec3; simp

private lemma abs_sub_mem_set_iff' (i j : Fin 2025) :
    |(i.val : ℤ) - (j.val : ℤ)| ∈ ({0, 1, 2024} : Set ℤ) ↔
      (i = j ∨ j.val = (i.val + 1) % 2025 ∨ j.val = (i.val + 2024) % 2025) := by
  have hi := i.isLt; have hj := j.isLt
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases h with h | h | h
    · left; ext; have := abs_eq_zero.mp h; linarith
    · rcases abs_cases ((i.val : ℤ) - (j.val : ℤ)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · right; right
        have : i.val = j.val + 1 := by
          exact_mod_cast show (i.val : ℤ) = j.val + 1 by linarith
        omega
      · right; left
        have : j.val = i.val + 1 := by
          exact_mod_cast show (j.val : ℤ) = i.val + 1 by linarith
        omega
    · rcases abs_cases ((i.val : ℤ) - (j.val : ℤ)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · right; left
        have : i.val = j.val + 2024 := by
          exact_mod_cast show (i.val : ℤ) = j.val + 2024 by linarith
        omega
      · right; right
        have : j.val = i.val + 2024 := by
          exact_mod_cast show (j.val : ℤ) = i.val + 2024 by linarith
        omega
  · rintro (rfl | h | h)
    · left; simp
    · rcases Nat.lt_or_ge i.val 2024 with hi' | hi'
      · right; left
        have : j.val = i.val + 1 := by omega
        have : (i.val : ℤ) - (j.val : ℤ) = -1 := by push_cast [this]; omega
        rw [this]; norm_num
      · right; right
        have hiv : i.val = 2024 := by omega
        have hjv : j.val = 0 := by omega
        rw [show (i.val : ℤ) = 2024 from by exact_mod_cast hiv,
            show (j.val : ℤ) = 0 from by exact_mod_cast hjv]
        norm_num
    · rcases Nat.lt_or_ge i.val 1 with hi' | hi'
      · right; right
        have hiv : i.val = 0 := by omega
        have hjv : j.val = 2024 := by omega
        rw [show (i.val : ℤ) = 0 from by exact_mod_cast hiv,
            show (j.val : ℤ) = 2024 from by exact_mod_cast hjv]
        norm_num
      · right; left
        have : j.val = i.val - 1 := by omega
        have : (i.val : ℤ) - (j.val : ℤ) = 1 := by push_cast [‹j.val = i.val - 1›]; omega
        rw [this]; norm_num

set_option maxHeartbeats 800000 in
private lemma good_3 : Good 3 := by
  refine ⟨by omega, Amat, ?_⟩
  intro i j
  rw [abs_sub_mem_set_iff']
  constructor
  · intro hcomm
    by_contra hnadj; push_neg at hnadj
    obtain ⟨hij, hns, hnp⟩ := hnadj
    rw [Amat_mul_eq, Amat_mul_eq] at hcomm
    have hs1 : vvec3 ((i.val + 2024) % 2025) ((i.val + 1) % 2025) ⬝ᵥ uvec3 j.val ≠ 0 := by
      rw [dot_vvec3_uvec3]
      apply mul_ne_zero
      · intro h; exact hnp (by exact_mod_cast sub_eq_zero.mp h)
      · intro h; exact hns (by exact_mod_cast sub_eq_zero.mp h)
    have hcol : ∀ r,
        (vvec3 ((i.val + 2024) % 2025) ((i.val + 1) % 2025) ⬝ᵥ uvec3 j.val) *
          uvec3 i.val r =
        (vvec3 ((j.val + 2024) % 2025) ((j.val + 1) % 2025) ⬝ᵥ uvec3 i.val) *
          uvec3 j.val r := by
      intro r
      have := congr_fun (congr_fun hcomm r) 2
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        vvec3_two, mul_one] at this
      linarith
    have h0 := hcol 0
    have h1 := hcol 1
    simp only [uvec3_zero, uvec3_one, mul_one] at h0 h1
    have : (i.val : ℝ) = (j.val : ℝ) := by
      have h1' : _ * (i.val : ℝ) = _ * (j.val : ℝ) := h1
      rw [h0] at h1'
      exact mul_left_cancel₀ (h0 ▸ hs1) h1'
    exact hij (by ext; exact_mod_cast this)
  · rintro (rfl | hsucc | hpred)
    · rfl
    · rw [Amat_mul_eq, Amat_mul_eq]
      have h1 : vvec3 ((i.val + 2024) % 2025) ((i.val + 1) % 2025) ⬝ᵥ
          uvec3 j.val = 0 := by
        rw [dot_vvec3_uvec3, hsucc, sub_self, mul_zero]
      have h2 : vvec3 ((j.val + 2024) % 2025) ((j.val + 1) % 2025) ⬝ᵥ
          uvec3 i.val = 0 := by
        rw [dot_vvec3_uvec3]
        have hi := i.isLt
        conv_lhs =>
          rw [show (i.val : ℝ) = ((j.val + 2024) % 2025 : ℕ) from by
            exact_mod_cast show i.val = (j.val + 2024) % 2025 by omega]
        rw [sub_self, zero_mul]
      simp [h1, h2]
    · rw [Amat_mul_eq, Amat_mul_eq]
      have h1 : vvec3 ((i.val + 2024) % 2025) ((i.val + 1) % 2025) ⬝ᵥ
          uvec3 j.val = 0 := by
        rw [dot_vvec3_uvec3, hpred, sub_self, zero_mul]
      have h2 : vvec3 ((j.val + 2024) % 2025) ((j.val + 1) % 2025) ⬝ᵥ
          uvec3 i.val = 0 := by
        rw [dot_vvec3_uvec3]
        have hi := i.isLt
        conv_lhs =>
          rw [show (i.val : ℝ) = ((j.val + 1) % 2025 : ℕ) from by
            exact_mod_cast show i.val = (j.val + 1) % 2025 by omega]
        rw [sub_self, mul_zero]
      simp [h1, h2]

private lemma three_le_of_good {k : ℕ} (hk : Good k) : 3 ≤ k := by
  by_contra h; push_neg at h; interval_cases k
  · exact absurd hk.1 (by omega)
  · exact not_good_1 hk
  · exact not_good_2 hk

theorem putnam_2025_a4 :
  IsLeast {k : ℕ | k > 0 ∧ ∃ A : Fin 2025 → Matrix (Fin k) (Fin k) ℝ,
    ∀ i j, A i * A j = A j * A i ↔
      |(i : ℤ) - (j : ℤ)| ∈ ({0, 1, 2024} : Set ℤ)} 3 := by
  refine ⟨?mem, ?least⟩
  case mem => exact good_3
  case least =>
    intro k hk
    exact three_le_of_good ⟨hk.1, hk.2⟩
