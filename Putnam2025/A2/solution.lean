import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 800000
open Classical Set Real

noncomputable section

private def Sa : Set ℝ :=
  {a : ℝ | ∀ x ∈ Icc (0 : ℝ) π, a * x * (π - x) ≤ sin x}

private def Sb : Set ℝ :=
  {b : ℝ | ∀ x ∈ Icc (0 : ℝ) π, b * x * (π - x) ≥ sin x}

private lemma sin_ge_parabola_half (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ π / 2) :
    (1 / π) * x * (π - x) ≤ sin x := by
  have hpi : (0 : ℝ) < π := pi_pos
  have h_sin : ∫ t in (0 : ℝ)..x, cos t = sin x := by
    simp [integral_cos, sin_zero]
  have h_bound : ∀ t ∈ Icc (0 : ℝ) x, (1 : ℝ) - 2 / π * t ≤ cos t := by
    intro t ht
    exact one_sub_mul_le_cos ht.1 (le_trans ht.2 hx)
  have h_int_le : ∫ t in (0 : ℝ)..x, ((1 : ℝ) - 2 / π * t) ≤ sin x := by
    rw [← h_sin]
    exact intervalIntegral.integral_mono_on hx0
      (IntervalIntegrable.sub intervalIntegrable_const
        ((continuous_const.mul continuous_id).intervalIntegrable _ _))
      (continuous_cos.intervalIntegrable _ _)
      h_bound
  suffices h : (1 / π) * x * (π - x) ≤ ∫ t in (0 : ℝ)..x, ((1 : ℝ) - 2 / π * t) by
    linarith
  have h_val : ∫ t in (0 : ℝ)..x, ((1 : ℝ) - 2 / π * t) = x - x ^ 2 / π := by
    have hf : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 x :=
      intervalIntegrable_const
    have hg : IntervalIntegrable (fun t : ℝ => 2 / π * t) MeasureTheory.volume 0 x :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have := intervalIntegral.integral_sub hf hg
    simp only [] at this
    rw [this]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [intervalIntegral.integral_const_mul, integral_id]
    field_simp
    ring
  rw [h_val]
  have : (1 / π) * x * (π - x) = x - x ^ 2 / π := by field_simp
  linarith

private lemma sin_ge_parabola (x : ℝ) (hx : x ∈ Icc (0 : ℝ) π) :
    (1 / π) * x * (π - x) ≤ sin x := by
  have hpi : (0 : ℝ) < π := pi_pos
  by_cases h : x ≤ π / 2
  · exact sin_ge_parabola_half x hx.1 h
  · push_neg at h
    have hx' : π - x ∈ Icc (0 : ℝ) (π / 2) := by constructor <;> linarith [hx.2]
    have key := sin_ge_parabola_half (π - x) hx'.1 hx'.2
    rw [sin_pi_sub] at key
    have : (1 / π) * (π - x) * (π - (π - x)) = (1 / π) * x * (π - x) := by ring
    linarith

private lemma sin_le_sqrt2_mul (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ π / 4) :
    2 * Real.sqrt 2 / π * t ≤ sin t := by
  have hpi : (0 : ℝ) < π := pi_pos
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) π := ⟨le_refl _, le_of_lt hpi⟩
  have hpi4_mem : π / 4 ∈ Icc (0 : ℝ) π := by constructor <;> linarith
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  have ht_bound : 4 * t / π ≤ 1 := by rw [div_le_one hpi]; linarith
  have ha : (0 : ℝ) ≤ 1 - 4 * t / π := by linarith
  have hb : (0 : ℝ) ≤ 4 * t / π := by positivity
  have hab : (1 - 4 * t / π) + 4 * t / π = 1 := by ring
  have hpt : (1 - 4 * t / π) • (0 : ℝ) + (4 * t / π) • (π / 4) = t := by
    simp [smul_eq_mul]; field_simp
  have key := hconc.2 h0_mem hpi4_mem ha hb hab
  rw [hpt] at key
  simp only [sin_zero, smul_eq_mul, mul_zero, zero_add] at key
  rw [sin_pi_div_four] at key
  calc 2 * Real.sqrt 2 / π * t = 4 * t / π * (Real.sqrt 2 / 2) := by ring
    _ ≤ sin t := key

private lemma cos_le_quadratic (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ π / 2) :
    cos u ≤ 1 - 4 / π ^ 2 * u ^ 2 := by
  have hpi : (0 : ℝ) < π := pi_pos
  have huh : u / 2 ∈ Icc (0 : ℝ) (π / 4) := by constructor <;> linarith
  have h_sin_bound : Real.sqrt 2 * (u / π) ≤ sin (u / 2) := by
    have := sin_le_sqrt2_mul (u / 2) (by linarith) huh.2
    linarith [show 2 * Real.sqrt 2 / π * (u / 2) = Real.sqrt 2 * (u / π) from by ring]
  have h_sq : sin (u / 2) ^ 2 ≥ 2 * u ^ 2 / π ^ 2 := by
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num : (2 : ℝ) ≥ 0)
    have h_sin_nn : 0 ≤ sin (u / 2) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h_rhs_nn : 0 ≤ Real.sqrt 2 * (u / π) := by positivity
    calc sin (u / 2) ^ 2 ≥ (Real.sqrt 2 * (u / π)) ^ 2 :=
            sq_le_sq' (by linarith) h_sin_bound
      _ = 2 * u ^ 2 / π ^ 2 := by rw [mul_pow, hsq2]; ring
  have h_cos : cos u = 1 - 2 * sin (u / 2) ^ 2 := by
    have hid : cos (2 * (u / 2)) = 2 * cos (u / 2) ^ 2 - 1 := cos_two_mul (u / 2)
    have hid2 : (2 : ℝ) * (u / 2) = u := by ring
    rw [hid2] at hid
    have hcs : cos (u / 2) ^ 2 = 1 - sin (u / 2) ^ 2 := cos_sq' (u / 2)
    linarith
  rw [h_cos]
  have h2 : 2 * (2 * u ^ 2 / π ^ 2) = 4 * u ^ 2 / π ^ 2 := by ring
  have h4 : 4 * u ^ 2 / π ^ 2 = 4 / π ^ 2 * u ^ 2 := by ring
  linarith [mul_le_mul_of_nonneg_left h_sq (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma sin_le_parabola_half (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ π / 2) :
    sin x ≤ (4 / π ^ 2) * x * (π - x) := by
  have hpi : (0 : ℝ) < π := pi_pos
  set u := π / 2 - x with hu_def
  have hu_nn : 0 ≤ u := by linarith
  have hu_le : u ≤ π / 2 := by linarith
  have h_sin : sin x = cos u := by
    rw [hu_def, cos_sub, cos_pi_div_two, sin_pi_div_two]
    ring
  have h_parab : (4 / π ^ 2) * x * (π - x) = 1 - 4 / π ^ 2 * u ^ 2 := by
    rw [hu_def]; field_simp; ring
  rw [h_sin, h_parab]
  exact cos_le_quadratic u hu_nn hu_le

private lemma sin_le_parabola (x : ℝ) (hx : x ∈ Icc (0 : ℝ) π) :
    sin x ≤ (4 / π ^ 2) * x * (π - x) := by
  have hpi : (0 : ℝ) < π := pi_pos
  by_cases h : x ≤ π / 2
  · exact sin_le_parabola_half x hx.1 h
  · push_neg at h
    have hx' : π - x ∈ Icc (0 : ℝ) (π / 2) := by constructor <;> linarith [hx.2]
    have key := sin_le_parabola_half (π - x) hx'.1 hx'.2
    rw [sin_pi_sub] at key
    have : (4 / π ^ 2) * (π - x) * (π - (π - x)) = (4 / π ^ 2) * x * (π - x) := by ring
    linarith

private lemma one_div_pi_mem_Sa : (1 / π : ℝ) ∈ Sa := by
  intro x hx
  exact sin_ge_parabola x hx

private lemma four_div_pi_sq_mem_Sb : (4 / π ^ 2 : ℝ) ∈ Sb := by
  intro x hx
  exact sin_le_parabola x hx

private lemma four_div_pi_sq_is_bot (b : ℝ) (hb : b ∈ Sb) : (4 / π ^ 2 : ℝ) ≤ b := by
  have hpi : (0 : ℝ) < π := pi_pos
  have hpi2 : π / 2 ∈ Icc (0 : ℝ) π := by
    constructor <;> linarith
  have hb2 := hb (π / 2) hpi2
  rw [sin_pi_div_two] at hb2
  have hsimp : π - π / 2 = π / 2 := by ring
  rw [hsimp] at hb2
  have hpi_sq : (0 : ℝ) < π ^ 2 := by positivity
  have key : b * (π / 2) * (π / 2) ≥ 1 := by linarith
  have hpih : (0 : ℝ) < π / 2 := by linarith
  have h1 : 4 ≤ b * π ^ 2 := by nlinarith
  rwa [div_le_iff₀ (by positivity : (0 : ℝ) < π ^ 2)]

private lemma one_div_pi_is_top (a : ℝ) (ha : a ∈ Sa) : a ≤ (1 / π : ℝ) := by
  by_contra h
  push_neg at h
  have hpi : (0 : ℝ) < π := pi_pos
  have ha_pos : 0 < a := by linarith [div_pos one_pos hpi]
  have haπ : 1 < a * π := by rwa [div_lt_iff₀ hpi] at h
  set ε := (a * π - 1) / (2 * a) with hε_def
  have hε_pos : 0 < ε := by rw [hε_def]; apply div_pos <;> linarith
  have hε_lt_pi : ε < π := by
    rw [hε_def, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * a)]
    nlinarith [sq_nonneg a, sq_nonneg π]
  have hε_mem : ε ∈ Icc (0 : ℝ) π := ⟨le_of_lt hε_pos, le_of_lt hε_lt_pi⟩
  have ha_ε := ha ε hε_mem
  have hsin_lt : sin ε < ε := sin_lt hε_pos
  have h_key : a * (π - ε) > 1 := by
    rw [hε_def]
    field_simp
    nlinarith
  have : a * ε * (π - ε) > ε := by nlinarith
  linarith

theorem putnam_2025_a2 :
    IsGreatest {a : ℝ | ∀ x ∈ Icc (0 : ℝ) π, a * x * (π - x) ≤ sin x} (1 / π) ∧
    IsLeast {b : ℝ | ∀ x ∈ Icc (0 : ℝ) π, b * x * (π - x) ≥ sin x} (4 / π ^ 2) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact one_div_pi_mem_Sa
  · exact one_div_pi_is_top
  · exact four_div_pi_sq_mem_Sb
  · exact four_div_pi_sq_is_bot

end
