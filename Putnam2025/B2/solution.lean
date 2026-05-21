import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 1600000
open BigOperators Real Nat Topology Rat MeasureTheory Set Real

noncomputable section

/-! ## Helper lemmas for Putnam 2025 B2 -/

/-- For strictly increasing continuous f ≥ 0 on [0,1], ∫ f > 0 -/
lemma integral_f_pos {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hfm : StrictMono f) (hfc : Continuous f) :
    0 < ∫ x in (0 : ℝ)..1, f x := by
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
  · exact hfc.continuousOn
  · intro x hx
    have : 0 ≤ f 0 := hf 0 (left_mem_Icc.mpr (by norm_num))
    exact le_of_lt (lt_of_le_of_lt this (hfm (Set.mem_Ioc.mp hx).1))
  · exact ⟨1/2, ⟨by norm_num, by norm_num⟩,
      lt_of_le_of_lt (hf 0 (left_mem_Icc.mpr (by norm_num))) (hfm (by norm_num : (0 : ℝ) < 1/2))⟩

/-- For strictly increasing continuous f ≥ 0 on [0,1], ∫ f² > 0 -/
lemma integral_f_sq_pos {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hfm : StrictMono f) (hfc : Continuous f) :
    0 < ∫ x in (0 : ℝ)..1, f x ^ 2 := by
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
  · exact (hfc.pow 2).continuousOn
  · intro x hx
    have : 0 ≤ f 0 := hf 0 (left_mem_Icc.mpr (by norm_num))
    have hfx : 0 < f x := lt_of_le_of_lt this (hfm (Set.mem_Ioc.mp hx).1)
    exact le_of_lt (sq_pos_of_pos hfx)
  · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have : 0 < f (1/2) :=
      lt_of_le_of_lt (hf 0 (left_mem_Icc.mpr (by norm_num))) (hfm (by norm_num : (0 : ℝ) < 1/2))
    positivity

/-- The difference (∫xf²)(∫f) - (∫xf)(∫f²) as a single integral -/
lemma cross_product_diff_eq {f : ℝ → ℝ} (hfc : Continuous f) :
    (∫ x in (0 : ℝ)..1, x * f x ^ 2) * (∫ x in (0 : ℝ)..1, f x) -
    (∫ x in (0 : ℝ)..1, x * f x) * (∫ x in (0 : ℝ)..1, f x ^ 2) =
    ∫ x in (0 : ℝ)..1, x * f x * (f x * (∫ y in (0 : ℝ)..1, f y) -
      (∫ y in (0 : ℝ)..1, f y ^ 2)) := by
  set M := ∫ x in (0 : ℝ)..1, f x
  set N := ∫ x in (0 : ℝ)..1, f x ^ 2
  have hfi : IntervalIntegrable f volume 0 1 := hfc.intervalIntegrable 0 1
  have hfi2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 :=
    (hfc.pow 2).intervalIntegrable 0 1
  have hxf : IntervalIntegrable (fun x => x * f x) volume 0 1 :=
    (continuous_id.mul hfc).intervalIntegrable 0 1
  have hxf2 : IntervalIntegrable (fun x => x * f x ^ 2) volume 0 1 :=
    (continuous_id.mul (hfc.pow 2)).intervalIntegrable 0 1
  -- The RHS integral: ∫ x·f(x)·(f(x)·M - N) = ∫ x·f²·M - ∫ x·f·N = M·∫xf² - N·∫xf
  have hrhs : ∫ x in (0 : ℝ)..1, x * f x * (f x * M - N) =
      M * (∫ x in (0 : ℝ)..1, x * f x ^ 2) - N * (∫ x in (0 : ℝ)..1, x * f x) := by
    have : ∫ x in (0 : ℝ)..1, x * f x * (f x * M - N) =
        ∫ x in (0 : ℝ)..1, (x * f x ^ 2 * M - x * f x * N) := by
      congr 1; ext x; ring
    rw [this, intervalIntegral.integral_sub (hxf2.mul_const M) (hxf.mul_const N)]
    simp only [intervalIntegral.integral_mul_const, mul_comm]
  rw [hrhs]; ring

/-- Key identity: ∫ f(x)·(f(x)·∫f - ∫f²) dx = 0 -/
lemma weighted_integral_zero {f : ℝ → ℝ} (hfc : Continuous f) :
    ∫ x in (0 : ℝ)..1, f x * (f x * (∫ y in (0 : ℝ)..1, f y) -
      (∫ y in (0 : ℝ)..1, f y ^ 2)) = 0 := by
  set M := ∫ x in (0 : ℝ)..1, f x
  set N := ∫ x in (0 : ℝ)..1, f x ^ 2
  have hfi : IntervalIntegrable f volume 0 1 := hfc.intervalIntegrable 0 1
  have hfi2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 :=
    (hfc.pow 2).intervalIntegrable 0 1
  have : ∫ x in (0 : ℝ)..1, f x * (f x * M - N) =
      ∫ x in (0 : ℝ)..1, (f x ^ 2 * M - f x * N) := by
    congr 1; ext x; ring
  rw [this, intervalIntegral.integral_sub (hfi2.mul_const M) (hfi.mul_const N)]
  simp only [intervalIntegral.integral_mul_const]
  ring

/-- Core 1D inequality: (∫ x·f(x))(∫ f²(x)) < (∫ x·f²(x))(∫ f(x))
    Proof: express the difference as ∫₀¹ x·f(x)·(f(x)·M - N) dx
    where M = ∫f, N = ∫f². Since ∫f(x)·(f(x)·M-N) dx = 0, we can
    shift x by any constant c. Choosing c so that f(c)·M = N yields
    a nonneg integrand (x-c)·f(x)·M·(f(x)-f(c)) which is strictly
    positive on a set of positive measure. -/
lemma cross_product_ineq {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hfm : StrictMono f) (hfc : Continuous f) :
    (∫ x in (0 : ℝ)..1, x * f x) * (∫ x in (0 : ℝ)..1, f x ^ 2) <
    (∫ x in (0 : ℝ)..1, x * f x ^ 2) * (∫ x in (0 : ℝ)..1, f x) := by
  -- Suffices to show the difference is positive
  suffices h : 0 < (∫ x in (0 : ℝ)..1, x * f x ^ 2) * (∫ x in (0 : ℝ)..1, f x) -
    (∫ x in (0 : ℝ)..1, x * f x) * (∫ x in (0 : ℝ)..1, f x ^ 2) by linarith
  -- Rewrite as a single integral
  rw [cross_product_diff_eq hfc]
  set M := ∫ x in (0 : ℝ)..1, f x with hM_def
  set N := ∫ x in (0 : ℝ)..1, f x ^ 2 with hN_def
  have hM_pos : 0 < M := integral_f_pos hf hfm hfc
  -- Find c ∈ [0,1] with f(c) = N/M via IVT
  have hfc_on : ContinuousOn f (Icc 0 1) := hfc.continuousOn
  -- f(0)·M ≤ N: since f(x) ≥ f(0), f(x)² ≥ f(0)·f(x), so ∫f² ≥ f(0)·∫f
  have hf0 : 0 ≤ f 0 := hf 0 (left_mem_Icc.mpr (by norm_num))
  have hf0M_le_N : f 0 * M ≤ N := by
    have h01 : (0 : ℝ) ≤ 1 := by norm_num
    calc f 0 * M = ∫ x in (0 : ℝ)..1, f 0 * f x := by
            simp only [hM_def, ← smul_eq_mul]; rw [intervalIntegral.integral_smul]
        _ ≤ N := by
            apply intervalIntegral.integral_mono_on h01
              ((continuous_const.mul hfc).intervalIntegrable 0 1)
              ((hfc.pow 2).intervalIntegrable 0 1)
            intro x hx
            have hfx_ge : f 0 ≤ f x := hfm.monotone hx.1
            nlinarith
  -- f(1)·M ≥ N: since f(x) ≤ f(1), f(x)² ≤ f(1)·f(x), so ∫f² ≤ f(1)·∫f
  have hf1M_ge_N : N ≤ f 1 * M := by
    have h01 : (0 : ℝ) ≤ 1 := by norm_num
    calc N = ∫ x in (0 : ℝ)..1, f x ^ 2 := rfl
        _ ≤ ∫ x in (0 : ℝ)..1, f 1 * f x := by
            apply intervalIntegral.integral_mono_on h01
              ((hfc.pow 2).intervalIntegrable 0 1)
              ((continuous_const.mul hfc).intervalIntegrable 0 1)
            intro x hx
            have hfx_le : f x ≤ f 1 := hfm.monotone hx.2
            have hfx_nn : 0 ≤ f x := hf x hx
            nlinarith
        _ = f 1 * M := by simp only [hM_def, ← smul_eq_mul]; rw [intervalIntegral.integral_smul]
  -- By IVT, ∃ c ∈ [0,1] with f(c)·M = N, i.e., f(c) = N/M
  have hNM : N / M ∈ Icc (f 0) (f 1) := by
    constructor
    · rwa [le_div_iff₀ hM_pos]
    · rwa [div_le_iff₀ hM_pos]
  obtain ⟨c, hc_mem, hfc_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hfc_on hNM
  -- So f(c) = N/M, i.e., f(c) · M = N
  have hfcM : f c * M = N := by
    rw [hfc_eq]; field_simp
  have hc01 : c ∈ Icc (0 : ℝ) 1 := hc_mem
  -- Now rewrite the integral using the shift by c
  -- ∫₀¹ x·f(x)·(f(x)·M - N) = ∫₀¹ (x-c)·f(x)·(f(x)·M - N) + c·∫₀¹ f(x)·(f(x)·M-N)
  -- The second term is 0 by weighted_integral_zero
  have hfh_zero := weighted_integral_zero hfc
  -- So ∫₀¹ x·f·h = ∫₀¹ (x-c)·f·h
  -- And h(x) = f(x)·M - N = M·(f(x) - f(c))
  -- So integrand = (x-c)·f(x)·M·(f(x) - f(c)) ≥ 0
  -- Rewrite integral:
  have hshift : ∫ x in (0 : ℝ)..1, x * f x * (f x * M - N) =
      ∫ x in (0 : ℝ)..1, (x - c) * f x * (f x * M - N) := by
    let g : ℝ → ℝ := fun x => (x - c) * f x * (f x * M - N)
    let h₀ : ℝ → ℝ := fun x => c * (f x * (f x * M - N))
    have hg_ii : IntervalIntegrable g volume 0 1 :=
      (((continuous_id.sub continuous_const).mul hfc).mul
        ((hfc.mul continuous_const).sub continuous_const)).intervalIntegrable 0 1
    have hh_ii : IntervalIntegrable h₀ volume 0 1 :=
      (continuous_const.mul (hfc.mul ((hfc.mul continuous_const).sub
        continuous_const))).intervalIntegrable 0 1
    have hrewrite : (fun x => x * f x * (f x * M - N)) =
        fun x => g x + h₀ x := by
      ext x; simp only [g, h₀]; ring
    rw [hrewrite, intervalIntegral.integral_add hg_ii hh_ii]
    have hh_eq : ∫ x in (0 : ℝ)..1, h₀ x =
        c * ∫ x in (0 : ℝ)..1, f x * (f x * M - N) := by
      change ∫ x in (0 : ℝ)..1, c * (f x * (f x * M - N)) = _
      simp only [← smul_eq_mul (a := c)]
      rw [intervalIntegral.integral_smul]
    rw [hh_eq, hfh_zero, mul_zero, add_zero]
  rw [hshift]
  -- Now show ∫₀¹ (x-c)·f(x)·(f(x)·M - N) dx > 0
  -- Use integral_pos: nonneg on Ioc, strictly positive somewhere, continuous
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
  · -- Continuity
    exact ((((continuous_id.sub continuous_const).mul hfc).mul
      ((hfc.mul continuous_const).sub continuous_const))).continuousOn
  · -- Nonneg on Ioc 0 1
    intro x hx
    -- (x-c)·f(x)·(f(x)·M - N) = M·(x-c)·f(x)·(f(x)-f(c)) ≥ 0
    have hfx_nn : 0 ≤ f x := hf x ⟨le_of_lt hx.1, hx.2⟩
    -- f(x)·M - N = M·(f(x) - f(c))
    have hfxM_sub : f x * M - N = M * (f x - f c) := by rw [← hfcM]; ring
    rw [show (x - c) * f x * (f x * M - N) = (x - c) * f x * (f x * M - N) from rfl]
    -- Need (x-c)·f(x)·(f(x)·M - N) ≥ 0
    -- = (x-c) · f(x) · M · (f(x) - f(c))
    rw [show (x - c) * f x * (f x * M - N) = M * ((x - c) * (f x - f c)) * f x
        from by rw [hfxM_sub]; ring]
    apply mul_nonneg
    · apply mul_nonneg (le_of_lt hM_pos)
      -- (x-c)·(f(x)-f(c)) ≥ 0 since f is strictly increasing
      rcases le_or_gt x c with hxc | hxc
      · -- x ≤ c: both factors ≤ 0
        apply mul_nonneg_of_nonpos_of_nonpos
        · linarith
        · exact sub_nonpos.mpr (hfm.monotone hxc)
      · -- x > c: both factors ≥ 0
        apply mul_nonneg
        · linarith
        · exact sub_nonneg.mpr (le_of_lt (hfm hxc))
    · exact hfx_nn
  · -- Strictly positive at some point
    -- We need to pick a point where the integrand is > 0
    -- Take x = (1 + c)/2 if c < 1, or x = c/2 if c > 0
    -- Since f is strictly increasing, c can't be both 0 and 1 (that would make f constant)
    -- Actually, let's just use x = 1/2 and handle cases
    -- Better: use x = (c + 1) / 2 ∈ Icc 0 1 (since c ∈ [0,1])
    -- But we need to be more careful. Let's use two points.
    -- If c < 1, use x = (c+1)/2 > c, so (x-c) > 0 and f(x) > f(c)
    -- If c = 1, then f(c)·M = N = ∫f², i.e., f(1)·∫f = ∫f²
    -- But f(x) ≤ f(1) with strict inequality for x < 1, so ∫f² < f(1)·∫f unless f is constant
    -- So c = 1 is impossible. Similarly c = 0 needs f(0)·∫f = ∫f² but f(x) ≥ f(0) strictly.
    -- So 0 < c < 1.
    -- Step 1: c < 1
    have hc_lt_1 : c < 1 := by
      by_contra h
      push_neg at h
      have hc1 : c = 1 := le_antisymm hc01.2 h
      -- Then f(1)·M = N, i.e., f(1)·∫f = ∫f²
      rw [hc1] at hfcM
      -- But f(x) < f(1) for x < 1, so f(x)² < f(1)·f(x), so ∫f² < f(1)·∫f
      have hlt_int : ∫ x in (0 : ℝ)..1, f x ^ 2 <
          ∫ x in (0 : ℝ)..1, f 1 * f x :=
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
          (by norm_num : (0 : ℝ) < 1)
          ((hfc.pow 2).continuousOn) ((continuous_const.mul hfc).continuousOn)
          (fun x hx => by
            have hfx_le : f x ≤ f 1 := hfm.monotone hx.2
            have hfx_nn : 0 ≤ f x := hf x (Ioc_subset_Icc_self hx)
            nlinarith)
          ⟨1/2, ⟨by norm_num, by norm_num⟩, by
            have hf12_lt : f (1/2) < f 1 := hfm (by norm_num : (1:ℝ)/2 < 1)
            have hf12_pos : 0 < f (1/2) :=
              lt_of_le_of_lt hf0 (hfm (by norm_num : (0:ℝ) < 1/2))
            have : f (1/2) ^ 2 = f (1/2) * f (1/2) := sq (f (1/2))
            nlinarith [mul_lt_mul_of_pos_right hf12_lt hf12_pos]⟩
      have hsmul : ∫ x in (0 : ℝ)..1, f 1 * f x =
          f 1 * ∫ x in (0 : ℝ)..1, f x := by
        rw [← smul_eq_mul]; exact intervalIntegral.integral_smul (f 1) f
      rw [hsmul] at hlt_int
      -- Now hlt_int : N < f(1) * M, contradicting hfcM : f(1)*M = N
      linarith
    -- Step 2: Use x₀ = (c + 1)/2
    refine ⟨(c + 1) / 2, ⟨by linarith [hc01.1], by linarith⟩, ?_⟩
    have hx₀_gt_c : c < (c + 1) / 2 := by linarith
    have hfx₀_gt_fc : f c < f ((c + 1) / 2) := hfm hx₀_gt_c
    have hfx₀_nn : 0 < f ((c + 1) / 2) :=
      lt_of_le_of_lt hf0 (hfm (by linarith [hc01.1] : (0 : ℝ) < (c + 1) / 2))
    have hfxM_sub : f ((c + 1) / 2) * M - N = M * (f ((c + 1) / 2) - f c) := by
      rw [← hfcM]; ring
    rw [show ((c + 1) / 2 - c) * f ((c + 1) / 2) * (f ((c + 1) / 2) * M - N) =
        M * (((c + 1) / 2 - c) * (f ((c + 1) / 2) - f c)) * f ((c + 1) / 2)
        from by rw [hfxM_sub]; ring]
    apply mul_pos
    · apply mul_pos hM_pos
      apply mul_pos
      · linarith
      · linarith
    · exact hfx₀_nn

/-- Volume of the subgraph region R -/
lemma volume_R_eq {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (_hfm : StrictMono f) (hfc : Continuous f) :
    let R : Set (ℝ × ℝ) :=
      { x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ f x.1 }
    volume R = ENNReal.ofReal (∫ x in (0 : ℝ)..1, f x) := by
  intro R
  set RB := regionBetween (fun _ => (0 : ℝ)) f (Icc 0 1)
  -- Step 1: volume of regionBetween via Mathlib
  have hvol_RB : (volume.prod (volume : Measure ℝ)) RB =
      ENNReal.ofReal (∫ x in Icc (0 : ℝ) 1, f x) := by
    have h := @volume_regionBetween_eq_integral ℝ _ (volume : Measure ℝ) (fun _ => 0) f
      (Icc 0 1) _ integrableOn_zero hfc.integrableOn_Icc measurableSet_Icc
      (fun x hx => hf x hx)
    simp only [Pi.sub_apply, sub_zero] at h
    exact h
  rw [Measure.volume_eq_prod]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_Icc_eq_integral_Ioc] at hvol_RB
  -- Step 2: show R and RB have the same volume via fiber comparison
  suffices h : (volume.prod (volume : Measure ℝ)) R =
      (volume.prod (volume : Measure ℝ)) RB by
    rw [h, hvol_RB]
  have hR_meas : MeasurableSet R := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_fst
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_fst measurable_const
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_snd
    · exact measurableSet_le measurable_snd (hfc.measurable.comp measurable_fst)
  have hRB_meas : MeasurableSet RB :=
    measurableSet_regionBetween measurable_const hfc.measurable measurableSet_Icc
  rw [Measure.prod_apply hR_meas, Measure.prod_apply hRB_meas]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · -- Fiber of R at x is Icc 0 (f x), fiber of RB is Ioo 0 (f x)
    have hR_fiber : Prod.mk x ⁻¹' R = Icc 0 (f x) := by
      ext y; simp only [R, mem_preimage, mem_setOf_eq, mem_Icc]
      exact ⟨fun ⟨_, _, h3, h4⟩ => ⟨h3, h4⟩, fun ⟨h3, h4⟩ => ⟨hx.1, hx.2, h3, h4⟩⟩
    have hRB_fiber : Prod.mk x ⁻¹' RB = Ioo 0 (f x) := by
      ext y; simp only [mem_preimage, mem_Ioo]
      exact ⟨fun ⟨hm, hy⟩ => hy, fun hy => ⟨hx, hy⟩⟩
    rw [hR_fiber, hRB_fiber, Real.volume_Icc, Real.volume_Ioo]
  · -- Both fibers are empty
    have hR_fiber : Prod.mk x ⁻¹' R = ∅ := by
      ext y; simp only [R, mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, _, _⟩; exact hx ⟨h1, h2⟩
    have hRB_fiber : Prod.mk x ⁻¹' RB = ∅ := by
      ext y; simp only [mem_preimage, mem_empty_iff_false, iff_false]
      intro ⟨hm, _⟩; exact hx hm
    rw [hR_fiber, hRB_fiber]

/-- First moment of x₁ over R -/
lemma integral_x1_R_eq {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hfm : StrictMono f) (hfc : Continuous f) :
    let R : Set (ℝ × ℝ) :=
      { x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ f x.1 }
    ∫ x in R, (x.1 : ℝ) = ∫ x in (0 : ℝ)..1, x * f x := by
  intro R
  have hR_meas : MeasurableSet R := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_fst
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_fst measurable_const
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_snd
    · exact measurableSet_le measurable_snd (hfc.measurable.comp measurable_fst)
  have hR_sub : R ⊆ Icc 0 1 ×ˢ Icc 0 (f 1) := by
    intro ⟨x, y⟩ ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h2⟩, ⟨h3, le_trans h4 (hfm.monotone h2)⟩⟩
  rw [Measure.volume_eq_prod]
  have hintR : IntegrableOn (fun (p : ℝ × ℝ) => p.1)
      R (Measure.prod volume volume) := by
    apply IntegrableOn.mono_set _ hR_sub
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact continuous_fst.continuousOn
  rw [← integral_indicator hR_meas]
  have hintInd : Integrable (R.indicator (fun p : ℝ × ℝ => p.1))
      (Measure.prod volume volume) := by
    rwa [integrable_indicator_iff hR_meas]
  rw [integral_prod _ hintInd]
  have hinner : ∀ x : ℝ, ∫ y, R.indicator (fun p : ℝ × ℝ => p.1) (x, y) =
      (Icc (0 : ℝ) 1).indicator (fun x => x * f x) x := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      have hind_eq : (fun y => R.indicator (fun p : ℝ × ℝ => p.1) (x, y)) =
          (Icc 0 (f x)).indicator (fun _ => x) := by
        ext y; simp only [indicator]
        split_ifs with hR hy hy
        · rfl
        · exact absurd ⟨hR.2.2.1, hR.2.2.2⟩ hy
        · exact absurd ⟨hx.1, hx.2, hy.1, hy.2⟩ hR
        · rfl
      rw [hind_eq, integral_indicator measurableSet_Icc, setIntegral_const]
      simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (hf x hx),
        smul_eq_mul, mul_comm]
    · rw [indicator_of_notMem hx]
      have : (fun y => R.indicator (fun p : ℝ × ℝ => p.1) (x, y)) =
          fun _ => (0 : ℝ) := by
        ext y; simp only [indicator]
        split_ifs with hR
        · exact absurd ⟨hR.1, hR.2.1⟩ hx
        · rfl
      rw [this]; simp
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact integral_Icc_eq_integral_Ioc

/-- The centroid x₁ of R equals (∫₀¹ x·f(x) dx) / (∫₀¹ f(x) dx) -/
lemma centroid_R_eq {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hfm : StrictMono f) (hfc : Continuous f) :
    let R : Set (ℝ × ℝ) :=
      { x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ f x.1 }
    (⨍ x in R, x.1 : ℝ) =
      (∫ x in (0 : ℝ)..1, x * f x) / (∫ x in (0 : ℝ)..1, f x) := by
  intro R
  have hvol : volume R = ENNReal.ofReal (∫ x in (0 : ℝ)..1, f x) :=
    volume_R_eq hf hfm hfc
  have hmom : ∫ x in R, (x.1 : ℝ) = ∫ x in (0 : ℝ)..1, x * f x :=
    integral_x1_R_eq hf hfm hfc
  have hM_pos := integral_f_pos hf hfm hfc
  rw [average_eq, hmom]
  have hrestr : (volume.restrict R) univ = volume R := by
    rw [Measure.restrict_apply MeasurableSet.univ]; simp
  simp only [Measure.real, hrestr]
  rw [hvol, ENNReal.toReal_ofReal (le_of_lt hM_pos)]
  rw [smul_eq_mul, div_eq_inv_mul]

private lemma nnreal_pi_eq_ofReal : (NNReal.pi : ENNReal) = ENNReal.ofReal π := by
  rw [ENNReal.ofReal]; congr 1; ext
  simp [NNReal.pi, Real.toNNReal, pi_pos.le]

private lemma volume_disk_eq (r : ℝ) (hr : 0 ≤ r) :
    volume { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2 } =
    ENNReal.ofReal (π * r ^ 2) := by
  have hvp := Complex.volume_preserving_equiv_real_prod
  have hpre : Complex.measurableEquivRealProd ⁻¹'
      { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2 } =
      Metric.closedBall (0 : ℂ) r := by
    ext w
    simp only [mem_preimage, mem_setOf_eq, Metric.mem_closedBall,
      show Complex.measurableEquivRealProd w = (w.re, w.im) from rfl]
    constructor
    · intro h
      have : ‖w‖ ^ 2 ≤ r ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq w.re, sq w.im]
      have : ‖w‖ ≤ r := by
        nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - r)]
      rwa [Complex.dist_eq, sub_zero]
    · intro h
      rw [Complex.dist_eq, sub_zero] at h
      have h1 : ‖w‖ ^ 2 ≤ r ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg w]) h
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      nlinarith [sq w.re, sq w.im]
  have hmeas : MeasurableSet
      { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ r ^ 2 } :=
    measurableSet_le
      ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
      measurable_const
  rw [← hvp.measure_preimage hmeas.nullMeasurableSet, hpre,
    Complex.volume_closedBall, nnreal_pi_eq_ofReal,
    ← ENNReal.ofReal_pow hr, mul_comm,
    ENNReal.ofReal_mul (by positivity)]

/-- The set R' equals a disk-fibered solid -/
private lemma R'_eq_solid {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) :
    let R : Set (ℝ × ℝ) :=
      { x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ f x.1 }
    let R' : Set (ℝ × ℝ × ℝ) :=
      { x' | ∃ x ∈ R, ∃ θ : ℝ,
        x'.1 = x.1 ∧ x'.2.1 = x.2 * cos θ ∧ x'.2.2 = x.2 * sin θ }
    R' = { p : ℝ × ℝ × ℝ |
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (f p.1) ^ 2 } := by
  intro R R'
  ext ⟨a, b, c⟩
  simp only [R', R, mem_setOf_eq]
  constructor
  · rintro ⟨⟨x₁, x₂⟩, ⟨hx1, hx2, hx3, hx4⟩, θ, rfl, rfl, rfl⟩
    refine ⟨hx1, hx2, ?_⟩
    have h1 : (x₂ * cos θ) ^ 2 + (x₂ * sin θ) ^ 2 = x₂ ^ 2 := by
      have := sin_sq_add_cos_sq θ; nlinarith
    rw [h1]; exact sq_le_sq' (by linarith) hx4
  · rintro ⟨ha1, ha2, hbc⟩
    have hfa : 0 ≤ f a := hf a ⟨ha1, ha2⟩
    let w : ℂ := ⟨b, c⟩
    have hw_le : ‖w‖ ≤ f a := by
      have : ‖w‖ ^ 2 ≤ (f a) ^ 2 := by
        rw [Complex.sq_norm w, Complex.normSq_apply]
        nlinarith [sq b, sq c]
      nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - f a)]
    by_cases hw0 : w = 0
    · have hb : b = 0 := by
        have := congr_arg Complex.re hw0; simpa using this
      have hc : c = 0 := by
        have := congr_arg Complex.im hw0; simpa using this
      exact ⟨(a, 0), ⟨ha1, ha2, le_refl _, hfa⟩, 0,
        rfl, by simp [hb], by simp [hc]⟩
    · exact ⟨(a, ‖w‖), ⟨ha1, ha2, norm_nonneg w, hw_le⟩,
        w.arg, rfl,
        by have h := Complex.cos_arg hw0; rw [h]; field_simp; rfl,
        by have h := Complex.sin_arg w; rw [h]; field_simp; rfl⟩

private lemma solid_measurableSet {f : ℝ → ℝ} (hfc : Continuous f) :
    MeasurableSet { p : ℝ × ℝ × ℝ |
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧
      p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (f p.1) ^ 2 } := by
  apply MeasurableSet.inter
      (measurableSet_le measurable_const measurable_fst)
  apply MeasurableSet.inter
      (measurableSet_le measurable_fst measurable_const)
  exact measurableSet_le
    (((measurable_fst.comp measurable_snd).pow_const 2).add
      ((measurable_snd.comp measurable_snd).pow_const 2))
    ((hfc.measurable.comp measurable_fst).pow_const 2)

/-- Volume of the solid of revolution R' -/
lemma volume_R'_eq {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hfm : StrictMono f) (hfc : Continuous f) :
    let R : Set (ℝ × ℝ) :=
      { x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ f x.1 }
    let R' : Set (ℝ × ℝ × ℝ) :=
      { x' | ∃ x ∈ R, ∃ θ : ℝ,
        x'.1 = x.1 ∧ x'.2.1 = x.2 * cos θ ∧ x'.2.2 = x.2 * sin θ }
    volume R' = ENNReal.ofReal (π * ∫ x in (0 : ℝ)..1, f x ^ 2) := by
  intro R R'
  -- Step 1: R' = Solid
  have hRS : R' = { p : ℝ × ℝ × ℝ |
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (f p.1) ^ 2 } :=
    R'_eq_solid hf
  rw [hRS]
  set S := { p : ℝ × ℝ × ℝ |
    0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (f p.1) ^ 2 }
  -- Step 2: volume S = ∫⁻ x, volume(fiber x) via Fubini
  have hS_meas := solid_measurableSet hfc
  rw [Measure.volume_eq_prod]
  rw [Measure.prod_apply hS_meas]
  -- Step 3: compute fibers
  have hfiber : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) =
      if x ∈ Icc (0 : ℝ) 1
      then ENNReal.ofReal (π * (f x) ^ 2)
      else 0 := by
    intro x
    split_ifs with hx
    · have hfx : 0 ≤ f x := hf x hx
      have hfib_eq : Prod.mk x ⁻¹' S =
          { q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ (f x) ^ 2 } := by
        ext ⟨y, z⟩
        simp only [S, mem_preimage, mem_setOf_eq]
        exact ⟨fun ⟨_, _, h3⟩ => h3, fun h3 => ⟨hx.1, hx.2, h3⟩⟩
      rw [hfib_eq]; exact volume_disk_eq (f x) hfx
    · have hfib_eq : Prod.mk x ⁻¹' S = ∅ := by
        ext ⟨y, z⟩
        simp only [S, mem_preimage, mem_setOf_eq, mem_empty_iff_false,
          iff_false]
        intro ⟨h1, h2, _⟩; exact hx ⟨h1, h2⟩
      rw [hfib_eq]; simp
  -- Step 4: rewrite using hfiber
  -- The set in the lintegral is definitionally equal to S
  change ∫⁻ (x : ℝ), volume (Prod.mk x ⁻¹' S) ∂volume =
    ENNReal.ofReal (π * ∫ x in (0 : ℝ)..1, f x ^ 2)
  have hlint_eq : ∫⁻ (x : ℝ), volume (Prod.mk x ⁻¹' S) ∂volume =
      ∫⁻ (x : ℝ), (Icc (0 : ℝ) 1).indicator
        (fun x => ENNReal.ofReal (π * (f x) ^ 2)) x ∂volume := by
    apply lintegral_congr; intro x
    rw [hfiber]; simp only [indicator]
  -- Now: ∫⁻ x, volume(fiber x) = ∫⁻ x, indicator ... = ofReal(π * ∫₀¹ f²)
  -- Directly prove the equality from hlint_eq
  rw [hlint_eq]
  set g := fun (x : ℝ) => π * (f x) ^ 2 with hg_def
  have hg_int : IntegrableOn g (Icc 0 1) := by
    exact (continuous_const.mul (hfc.pow 2)).integrableOn_Icc
  have hg_nn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x := fun x hx => by
    simp [hg_def]; positivity
  -- ∫⁻ indicator = ∫⁻ on Icc = ofReal(∫ on Icc) = ofReal(π * ∫₀¹ f²)
  trans ENNReal.ofReal (∫ x in Icc (0 : ℝ) 1, g x)
  · -- ∫⁻ indicator = ofReal(∫ on Icc g)
    trans ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (g x) ∂volume
    · exact lintegral_indicator measurableSet_Icc
        (fun x => ENNReal.ofReal (g x))
    · exact (ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_of_all _ (fun x => by simp [hg_def]; positivity))).symm
  · congr 1
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_Icc_eq_integral_Ioc]
    congr 1
    simp only [hg_def]
    rw [MeasureTheory.integral_const_mul]

/-- First moment of x₁ over R' -/
lemma integral_x1_R'_eq {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hfm : StrictMono f) (hfc : Continuous f) :
    let R : Set (ℝ × ℝ) :=
      { x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ f x.1 }
    let R' : Set (ℝ × ℝ × ℝ) :=
      { x' | ∃ x ∈ R, ∃ θ : ℝ,
        x'.1 = x.1 ∧ x'.2.1 = x.2 * cos θ ∧ x'.2.2 = x.2 * sin θ }
    ∫ x' in R', (x'.1 : ℝ) = π * ∫ x in (0 : ℝ)..1, x * f x ^ 2 := by
  intro R R'
  -- Step 1: R' = Solid
  have hRS : R' = { p : ℝ × ℝ × ℝ |
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (f p.1) ^ 2 } :=
    R'_eq_solid hf
  rw [hRS]
  set S := { p : ℝ × ℝ × ℝ |
    0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2.1 ^ 2 + p.2.2 ^ 2 ≤ (f p.1) ^ 2 }
  have hS_meas := solid_measurableSet hfc
  -- Step 2: S ⊆ compact set (for integrability)
  have hS_sub : S ⊆ Icc 0 1 ×ˢ (Icc (-(f 1)) (f 1) ×ˢ Icc (-(f 1)) (f 1)) := by
    intro ⟨x, y, z⟩ ⟨h1, h2, h3⟩
    have hfx_le : f x ≤ f 1 := hfm.monotone h2
    have hfx_nn : 0 ≤ f x := hf x ⟨h1, h2⟩
    have hy_sq : y ^ 2 ≤ (f 1) ^ 2 := by nlinarith [sq_nonneg z]
    have hz_sq : z ^ 2 ≤ (f 1) ^ 2 := by nlinarith [sq_nonneg y]
    have hy_le : |y| ≤ f 1 := by nlinarith [sq_abs y, sq_abs (f 1)]
    have hz_le : |z| ≤ f 1 := by nlinarith [sq_abs z, sq_abs (f 1)]
    exact ⟨⟨h1, h2⟩, ⟨by linarith [abs_le.mp hy_le], by linarith [abs_le.mp hy_le]⟩,
      ⟨by linarith [abs_le.mp hz_le], by linarith [abs_le.mp hz_le]⟩⟩
  -- Step 3: integrability
  have hintS : IntegrableOn (fun (p : ℝ × ℝ × ℝ) => p.1) S volume := by
    apply IntegrableOn.mono_set _ hS_sub
    apply ContinuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    exact continuous_fst.continuousOn
  rw [Measure.volume_eq_prod]
  rw [← integral_indicator hS_meas]
  have hintInd : Integrable (S.indicator (fun p : ℝ × ℝ × ℝ => p.1))
      (Measure.prod volume volume) := by
    rwa [integrable_indicator_iff hS_meas]
  rw [integral_prod _ hintInd]
  -- Step 4: compute inner integral for each x
  have hinner : ∀ x : ℝ,
      ∫ q, S.indicator (fun p : ℝ × ℝ × ℝ => p.1) (x, q) =
      (Icc (0 : ℝ) 1).indicator (fun x => x * (π * (f x) ^ 2)) x := by
    intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      -- Inner integral: ∫ q, indicator_S (x, q) . x
      -- If (x,q) ∈ S ↔ q ∈ disk(f x) (since x ∈ [0,1])
      have hfib : (fun q => S.indicator (fun p : ℝ × ℝ × ℝ => p.1) (x, q)) =
          (fun q : ℝ × ℝ =>
            ({ q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ (f x) ^ 2 }.indicator
              (fun _ => x)) q) := by
        ext ⟨y, z⟩
        simp only [indicator]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 h1.2.2
        · exfalso; exact h1 ⟨hx.1, hx.2, h2⟩
        · rfl
      rw [hfib, integral_indicator
        (measurableSet_le ((measurable_fst.pow_const 2).add
          (measurable_snd.pow_const 2)) measurable_const)]
      rw [setIntegral_const]
      simp only [Measure.real, smul_eq_mul, mul_comm]
      rw [volume_disk_eq (f x) (hf x hx)]
      simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ π * (f x) ^ 2)]
    · rw [show (Icc (0 : ℝ) 1).indicator
            (fun x => x * (π * (f x) ^ 2)) x = 0
          from by simp [indicator, hx]]
      have : (fun q => S.indicator (fun p : ℝ × ℝ × ℝ => p.1) (x, q)) =
          (fun _ => (0 : ℝ)) := by
        ext ⟨y, z⟩; simp only [indicator]
        split_ifs with hh
        · exact absurd ⟨hh.1, hh.2.1⟩ hx
        · rfl
      rw [this]; simp
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Icc]
  -- Goal: ∫ x in Icc 0 1, x * (π * (f x)^2) = π * ∫ in 0..1, x * f^2
  rw [show (fun (x : ℝ) => x * (π * f x ^ 2)) =
      (fun x => π * (x * f x ^ 2)) from by ext x; ring]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [integral_Icc_eq_integral_Ioc]
  rw [MeasureTheory.integral_const_mul]

/-- The centroid x₂ of R' equals (∫₀¹ x·f²(x) dx) / (∫₀¹ f²(x) dx) -/
lemma centroid_R'_eq {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hfm : StrictMono f) (hfc : Continuous f) :
    let R : Set (ℝ × ℝ) :=
      { x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ f x.1 }
    let R' : Set (ℝ × ℝ × ℝ) :=
      { x' | ∃ x ∈ R, ∃ θ : ℝ,
        x'.1 = x.1 ∧ x'.2.1 = x.2 * cos θ ∧ x'.2.2 = x.2 * sin θ }
    (⨍ x' in R', x'.1 : ℝ) =
      (∫ x in (0 : ℝ)..1, x * f x ^ 2) /
        (∫ x in (0 : ℝ)..1, f x ^ 2) := by
  intro R R'
  have hvol : volume R' = ENNReal.ofReal (π * ∫ x in (0 : ℝ)..1, f x ^ 2) :=
    volume_R'_eq hf hfm hfc
  have hmom : ∫ x' in R', (x'.1 : ℝ) = π * ∫ x in (0 : ℝ)..1, x * f x ^ 2 :=
    integral_x1_R'_eq hf hfm hfc
  have hfsq_pos := integral_f_sq_pos hf hfm hfc
  have hpi_pos : (0 : ℝ) < π := pi_pos
  rw [average_eq, hmom]
  have hrestr : (volume.restrict R') univ = volume R' := by
    rw [Measure.restrict_apply MeasurableSet.univ]; simp
  simp only [Measure.real, hrestr]
  rw [hvol, ENNReal.toReal_ofReal (le_of_lt (mul_pos hpi_pos hfsq_pos))]
  rw [smul_eq_mul]
  field_simp

/-- The main 1D inequality in ratio form -/
lemma ratio_ineq {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (hfm : StrictMono f) (hfc : Continuous f) :
    (∫ x in (0 : ℝ)..1, x * f x) / (∫ x in (0 : ℝ)..1, f x) <
    (∫ x in (0 : ℝ)..1, x * f x ^ 2) /
      (∫ x in (0 : ℝ)..1, f x ^ 2) := by
  have hf_pos := integral_f_pos hf hfm hfc
  have hfsq_pos := integral_f_sq_pos hf hfm hfc
  have := cross_product_ineq hf hfm hfc
  exact (div_lt_div_iff₀ hf_pos hfsq_pos).mpr this

theorem putnam_2025_b2 (f : ℝ → ℝ)
  (hf : ∀ x ∈ Icc 0 1, 0 ≤ f x)
  (hfm : StrictMono f)
  (hfc : Continuous f) :
  let R : Set (ℝ × ℝ) :=
    { x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ f x.1 }
  let x₁ : ℝ := ⨍ x in R, x.1
  let R' : Set (ℝ × ℝ × ℝ) :=
    { x' | ∃ x ∈ R, ∃ θ : ℝ,
      x'.1 = x.1 ∧ x'.2.1 = x.2 * cos θ ∧ x'.2.2 = x.2 * sin θ }
  let x₂ : ℝ := ⨍ x' in R', x'.1
  x₁ < x₂ := by
  intro R x₁ R' x₂
  have h1 : x₁ = (∫ x in (0 : ℝ)..1, x * f x) /
    (∫ x in (0 : ℝ)..1, f x) := centroid_R_eq hf hfm hfc
  have h2 : x₂ = (∫ x in (0 : ℝ)..1, x * f x ^ 2) /
    (∫ x in (0 : ℝ)..1, f x ^ 2) := centroid_R'_eq hf hfm hfc
  rw [h1, h2]
  exact ratio_ineq hf hfm hfc

end
