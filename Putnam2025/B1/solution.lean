import Mathlib

open Affine EuclideanGeometry

noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)

-- Helper: build a Simplex from 3 affinely independent points
def mkSimplex (A B C : E) (hai : AffineIndependent ℝ ![A, B, C]) :
    Simplex ℝ E 2 :=
  ⟨![A, B, C], hai⟩

-- Apply the circumcenter hypothesis to a constructed triangle
lemma color_circumcenter_eq (color : E → Bool)
    (h : ∀ (s : Simplex ℝ E 2),
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0))
    (A B C : E) (hai : AffineIndependent ℝ ![A, B, C])
    (hAB : color A = color B) (hBC : color B = color C) :
    color (mkSimplex A B C hai).circumcenter = color A := by
  have hAC : color A = color C := hAB.trans hBC
  have hmono : ∀ i j : Fin 3,
      color ((mkSimplex A B C hai).points i) = color ((mkSimplex A B C hai).points j) := by
    intro i j
    simp only [mkSimplex]
    fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hAB
    · exact hAC
    · exact hAB.symm
    · exact hBC
    · exact hAC.symm
    · exact hBC.symm
  exact h (mkSimplex A B C hai) hmono

-- Helper: b k can be recovered from b i and midpoint(b i, b k) via the affineSpan
-- Since midpoint = (b i + b k)/2, we have b k = 2 * midpoint - b i
private lemma mem_affineSpan_of_midpoint {V P : Type*}
    [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {p q : P} {S : AffineSubspace ℝ P} (hp : p ∈ S) (hm : midpoint ℝ p q ∈ S) : q ∈ S := by
  have h := S.smul_vsub_vadd_mem 2 hm hp hp
  convert h using 1
  rw [midpoint_vsub_left, smul_smul]
  norm_num [vsub_vadd]

-- Non-collinearity of {b i, b j, midpoint(b i, b k)} from affine independence of b
lemma not_collinear_with_midpoint {b : Fin 3 → E}
    (hb : AffineIndependent ℝ b) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({b i, b j, midpoint ℝ (b i) (b k)} : Set E) := by
  intro hcol
  set S := ({b i, b j, midpoint ℝ (b i) (b k)} : Set E)
  have hbi : b i ∈ affineSpan ℝ S := subset_affineSpan ℝ S (Set.mem_insert _ _)
  have hmid : midpoint ℝ (b i) (b k) ∈ affineSpan ℝ S :=
    subset_affineSpan ℝ S (by simp [S, Set.mem_insert_iff])
  have hbk : b k ∈ affineSpan ℝ S := mem_affineSpan_of_midpoint hbi hmid
  have hcol3 : Collinear ℝ ({b i, b j, b k} : Set E) :=
    ((collinear_insert_iff_of_mem_affineSpan hbk).mpr hcol).subset
      (by intro x; simp [S, Set.mem_insert_iff]; tauto)
  exact ((affineIndependent_iff_not_collinear_of_ne hij hik hjk).mp hb) hcol3

-- Non-collinearity of {b k, midpoint(b i, b k), midpoint(b j, b k)}
lemma not_collinear_midpoints {b : Fin 3 → E}
    (hb : AffineIndependent ℝ b) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({b k, midpoint ℝ (b i) (b k), midpoint ℝ (b j) (b k)} : Set E) := by
  intro hcol
  set S := ({b k, midpoint ℝ (b i) (b k), midpoint ℝ (b j) (b k)} : Set E)
  have hbk : b k ∈ affineSpan ℝ S := subset_affineSpan ℝ S (Set.mem_insert _ _)
  have hmid_i : midpoint ℝ (b i) (b k) ∈ affineSpan ℝ S :=
    subset_affineSpan ℝ S (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hmid_j : midpoint ℝ (b j) (b k) ∈ affineSpan ℝ S :=
    subset_affineSpan ℝ S (by simp [S, Set.mem_insert_iff])
  -- Recover b i from b k and midpoint(b i, b k)
  have hbi : b i ∈ affineSpan ℝ S := by
    have hmid' : midpoint ℝ (b k) (b i) ∈ affineSpan ℝ S := by
      rw [midpoint_comm]; exact hmid_i
    exact mem_affineSpan_of_midpoint hbk hmid'
  -- Recover b j from b k and midpoint(b j, b k)
  have hbj : b j ∈ affineSpan ℝ S := by
    have hmid' : midpoint ℝ (b k) (b j) ∈ affineSpan ℝ S := by
      rw [midpoint_comm]; exact hmid_j
    exact mem_affineSpan_of_midpoint hbk hmid'
  -- Build up: S collinear, insert b j, then insert b i
  have hcol_j : Collinear ℝ (insert (b j) S) :=
    (collinear_insert_iff_of_mem_affineSpan hbj).mpr hcol
  have hbi' : b i ∈ affineSpan ℝ (insert (b j) S) :=
    affineSpan_mono ℝ (Set.subset_insert _ _) hbi
  have hcol_ij : Collinear ℝ (insert (b i) (insert (b j) S)) :=
    (collinear_insert_iff_of_mem_affineSpan hbi').mpr hcol_j
  have hcol3 : Collinear ℝ ({b i, b j, b k} : Set E) :=
    hcol_ij.subset (by intro x; simp [S, Set.mem_insert_iff]; tauto)
  exact ((affineIndependent_iff_not_collinear_of_ne hij hik hjk).mp hb) hcol3

-- Bool helper: if a ≠ b and c ≠ a then c = b
lemma Bool.eq_of_ne_of_ne {a b c : Bool} (hab : a ≠ b) (hca : c ≠ a) : c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

-- Core contradiction: same-colored pair + differently-colored point among affinely independent triple
lemma contradiction_from_pair {b : Fin 3 → E} (hb : AffineIndependent ℝ b)
    (color : E → Bool)
    (hcol : ∀ (c : Bool) (A B C : E),
      color A = c → color B = c → color C = c → Collinear ℝ ({A, B, C} : Set E))
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hc : color (b i) = color (b j)) (hck : color (b i) ≠ color (b k)) : False := by
  set M := midpoint ℝ (b i) (b k)
  by_cases hM : color M = color (b i)
  · -- {b i, b j, M} monochromatic and non-collinear → contradiction
    exact not_collinear_with_midpoint hb i j k hij hik hjk
      (hcol (color (b i)) (b i) (b j) M rfl hc.symm hM)
  · -- color(M) = color(b k)
    have hMk : color M = color (b k) := Bool.eq_of_ne_of_ne hck hM
    set N := midpoint ℝ (b j) (b k)
    by_cases hN : color N = color (b k)
    · -- {b k, M, N} monochromatic and non-collinear → contradiction
      exact not_collinear_midpoints hb i j k hij hik hjk
        (hcol (color (b k)) (b k) M N rfl hMk hN)
    · -- color(N) = color(b i)
      have hNi : color N = color (b i) := Bool.eq_of_ne_of_ne (Ne.symm hck) hN
      -- {b j, b i, N} = {b i, b j, N} non-collinear via not_collinear_with_midpoint on (j, i, k)
      have hncol : ¬ Collinear ℝ ({b j, b i, midpoint ℝ (b j) (b k)} : Set E) :=
        not_collinear_with_midpoint hb j i k hij.symm hjk hik
      -- Rewrite {b j, b i, N} to {b i, b j, N}
      have hset : ({b j, b i, N} : Set E) = {b i, b j, N} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset] at hncol
      exact hncol (hcol (color (b i)) (b i) (b j) N rfl hc.symm hNi)

-- Key lemma: the plane cannot be partitioned into two collinear sets
lemma exists_noncollinear_mono (color : E → Bool)
    (hcol : ∀ (c : Bool) (A B C : E),
      color A = c → color B = c → color C = c → Collinear ℝ ({A, B, C} : Set E)) :
    False := by
  -- Get 3 affinely independent points (affine basis of ℝ²)
  have hdim : Fintype.card (Fin 3) = Module.finrank ℝ E + 1 := by
    simp [finrank_euclideanSpace]
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional (ι := Fin 3) (k := ℝ)
    (P := E) hdim
  -- From affine independence: not collinear
  have hncol : ¬ Collinear ℝ (Set.range (b : Fin 3 → E)) :=
    affineIndependent_iff_not_collinear.mp b.ind
  have hrange : Set.range (b : Fin 3 → E) = {b 0, b 1, b 2} := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  -- Not all 3 same color
  have hall_ne : ¬ (color (b 0) = color (b 1) ∧ color (b 1) = color (b 2)) := by
    intro ⟨h01, h12⟩
    apply hncol; rw [hrange]
    exact hcol (color (b 0)) (b 0) (b 1) (b 2) rfl h01.symm (h01.trans h12).symm
  -- Case split on which pair shares a color
  by_cases h01 : color (b 0) = color (b 1)
  · -- b 0, b 1 same; b 2 different (since not all same)
    have h02 : color (b 0) ≠ color (b 2) := fun h02 => hall_ne ⟨h01, h01.symm.trans h02⟩
    exact contradiction_from_pair b.ind color hcol 0 1 2 (by decide) (by decide) (by decide) h01 h02
  · by_cases h02 : color (b 0) = color (b 2)
    · -- b 0, b 2 same; b 1 different
      have h01' : color (b 0) ≠ color (b 1) := h01
      exact contradiction_from_pair b.ind color hcol 0 2 1
        (by decide) (by decide) (by decide) h02 h01'
    · -- b 1, b 2 must share a color
      have h12 : color (b 1) = color (b 2) := by
        cases hc0 : color (b 0) <;> cases hc1 : color (b 1) <;> cases hc2 : color (b 2) <;>
          simp_all
      have h10 : color (b 1) ≠ color (b 0) := fun h => h01 h.symm
      exact contradiction_from_pair b.ind color hcol 1 2 0
        (by decide) (by decide) (by decide) h12 h10

-- Three distinct points equidistant from a center in ℝ² are not collinear
-- (a line meets a circle in at most 2 points)
private lemma not_collinear_of_dist_eq {O : E} {r : ℝ} {X Y Z : E}
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hX : dist X O = r) (hY : dist Y O = r) (hZ : dist Z O = r) :
    ¬ Collinear ℝ ({X, Y, Z} : Set E) := by
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_insert X _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨tY, htY⟩ := hv Y (Set.mem_insert_of_mem _ (Set.mem_insert Y _))
  obtain ⟨tZ, htZ⟩ := hv Z (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hv0 : v ≠ 0 := by
    intro heq; rw [heq, smul_zero, zero_vadd] at htY; exact hXY htY.symm
  have htY0 : tY ≠ 0 := by
    intro heq; rw [heq, zero_smul, zero_vadd] at htY; exact hXY htY.symm
  have hdY : dist (tY • v +ᵥ X) O = dist X O := by rw [← htY, hY, hX]
  rw [dist_smul_vadd_eq_dist X O hv0 tY] at hdY
  have hdZ : dist (tZ • v +ᵥ X) O = dist X O := by rw [← htZ, hZ, hX]
  rw [dist_smul_vadd_eq_dist X O hv0 tZ] at hdZ
  rcases hdZ with htZ0 | htZval
  · rw [htZ0, zero_smul, zero_vadd] at htZ; exact hXZ htZ.symm
  · rcases hdY with htY0' | htYval
    · exact absurd htY0' htY0
    · have hteq : tZ = tY := htZval.trans htYval.symm
      rw [hteq] at htZ
      exact hYZ (htZ.trans htY.symm).symm

-- Three distinct equidistant points are affinely independent
private lemma affineIndependent_of_dist_eq {O : E} {r : ℝ} {X Y Z : E}
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hX : dist X O = r) (hY : dist Y O = r) (hZ : dist Z O = r) :
    AffineIndependent ℝ ![X, Y, Z] := by
  by_contra hna
  exact not_collinear_of_dist_eq hXY hXZ hYZ hX hY hZ
    (collinear_iff_not_affineIndependent_set.mpr hna)

-- Circumcenter of triangle inscribed in a circle = center of that circle
private lemma circumcenter_eq_center {O : E} {r : ℝ} {X Y Z : E}
    (hai : AffineIndependent ℝ ![X, Y, Z])
    (hX : dist X O = r) (hY : dist Y O = r) (hZ : dist Z O = r) :
    (mkSimplex X Y Z hai).circumcenter = O := by
  symm
  have hspan : affineSpan ℝ (Set.range (mkSimplex X Y Z hai).points) = ⊤ :=
    (mkSimplex X Y Z hai).span_eq_top (by simp [E, finrank_euclideanSpace])
  refine Simplex.eq_circumcenter_of_dist_eq (mkSimplex X Y Z hai) ?_ (r := r) ?_
  · rw [hspan]; exact AffineSubspace.mem_top ℝ E O
  · intro i; simp only [mkSimplex]
    fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hX
    · exact hY
    · exact hZ

-- In EuclideanSpace ℝ (Fin 2), any nonzero vector has a nonzero perpendicular vector
private lemma exists_perp_ne_zero {u : E} (hu : u ≠ 0) :
    ∃ w : E, w ≠ 0 ∧ @inner ℝ E _ w u = 0 := by
  have : (ℝ ∙ u : Submodule ℝ E)ᗮ ≠ ⊥ := by
    intro heq
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u : Submodule ℝ E)
    rw [finrank_span_singleton hu, heq, finrank_bot] at h1
    simp [E, finrank_euclideanSpace] at h1
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  exact ⟨w, hw_ne, Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw_mem⟩

-- secondInter preserves distance to a point when direction is perpendicular to the line
-- between the sphere center and that point
private lemma secondInter_dist_eq {c₁ c₂ : E} {r : ℝ} {p : E} {w : E}
    (hp : dist p c₁ = r) (hw : @inner ℝ E _ w (c₂ -ᵥ c₁) = 0) :
    dist ((⟨c₁, r⟩ : EuclideanGeometry.Sphere E).secondInter p w) c₂ = dist p c₂ := by
  set s : EuclideanGeometry.Sphere E := ⟨c₁, r⟩
  set t := -2 * @inner ℝ E _ w (p -ᵥ c₁) / @inner ℝ E _ w w
  have hdef : s.secondInter p w = t • w +ᵥ p := by
    simp [EuclideanGeometry.Sphere.secondInter, t, s]
  rw [hdef]
  have hperp : @inner ℝ E _ w (p -ᵥ c₂) = @inner ℝ E _ w (p -ᵥ c₁) := by
    rw [show p -ᵥ c₂ = (p -ᵥ c₁) - (c₂ -ᵥ c₁) from (vsub_sub_vsub_cancel_right p c₂ c₁).symm,
      inner_sub_right, hw, sub_zero]
  have ht : t * @inner ℝ E _ w w = -2 * @inner ℝ E _ w (p -ᵥ c₁) := by
    by_cases hw0 : @inner ℝ E _ w w = 0
    · have : w = 0 := by rwa [inner_self_eq_zero] at hw0
      simp [this, t]
    · exact div_mul_cancel₀ _ hw0
  have key : dist (t • w +ᵥ p) c₂ * dist (t • w +ᵥ p) c₂ =
             dist p c₂ * dist p c₂ := by
    rw [dist_smul_vadd_sq, hperp]
    have hrhs : dist p c₂ * dist p c₂ = @inner ℝ E _ (p -ᵥ c₂) (p -ᵥ c₂) := by
      rw [dist_eq_norm_vsub E p c₂, ← real_inner_self_eq_norm_mul_norm]
    rw [hrhs]
    suffices hsuff : @inner ℝ E _ w w * t * t + 2 * @inner ℝ E _ w (p -ᵥ c₁) * t = 0 by linarith
    have h1 : @inner ℝ E _ w w * t = -2 * @inner ℝ E _ w (p -ᵥ c₁) := by rw [mul_comm]; exact ht
    calc @inner ℝ E _ w w * t * t + 2 * @inner ℝ E _ w (p -ᵥ c₁) * t
        = (@inner ℝ E _ w w * t) * t + 2 * @inner ℝ E _ w (p -ᵥ c₁) * t := by ring
      _ = (-2 * @inner ℝ E _ w (p -ᵥ c₁)) * t + 2 * @inner ℝ E _ w (p -ᵥ c₁) * t := by rw [h1]
      _ = 0 := by ring
  exact (mul_self_inj_of_nonneg dist_nonneg dist_nonneg).mp key

-- If a set has no 3 distinct elements, it is finite
private lemma finite_of_no_triple {α : Type*} {S : Set α}
    (h : ∀ a b c, a ∈ S → b ∈ S → c ∈ S → a ≠ b → a ≠ c → b ≠ c → False) :
    S.Finite := by
  by_contra hinf
  change S.Infinite at hinf
  obtain ⟨a, ha⟩ := hinf.nonempty
  have h1 : (S \ {a}).Infinite := hinf.diff (Set.finite_singleton a)
  obtain ⟨b, hb⟩ := h1.nonempty
  have hb_mem : b ∈ S := Set.diff_subset hb
  have hab : a ≠ b := fun heq => by simp [heq] at hb
  have h2 : (S \ {a, b}).Infinite := hinf.diff (Set.toFinite {a, b})
  obtain ⟨c, hc⟩ := h2.nonempty
  have hc_mem : c ∈ S := Set.diff_subset hc
  have hac : a ≠ c := fun heq => by simp [heq] at hc
  have hbc : b ≠ c := fun heq => by simp [heq] at hc
  exact h a b c ha hb_mem hc_mem hab hac hbc

-- There are at most 2 points of color c' on a circle centered at a point of color c ≠ c'
-- (if there were 3, they'd be aff. independent, circumcenter = center, color contradiction)
private lemma at_most_two_opp_color_on_circle (color : E → Bool)
    (h : ∀ (s : Simplex ℝ E 2),
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0))
    (O : E) (r : ℝ) (X₁ X₂ X₃ : E)
    (hd₁ : dist X₁ O = r) (hd₂ : dist X₂ O = r) (hd₃ : dist X₃ O = r)
    (h₁₂ : X₁ ≠ X₂) (h₁₃ : X₁ ≠ X₃) (h₂₃ : X₂ ≠ X₃)
    (hc₁ : color X₁ = color X₂) (hc₂ : color X₂ = color X₃) :
    color O = color X₁ := by
  have hai := affineIndependent_of_dist_eq h₁₂ h₁₃ h₂₃ hd₁ hd₂ hd₃
  have hcirc := circumcenter_eq_center hai hd₁ hd₂ hd₃
  have hmono : ∀ i j : Fin 3,
      color ((mkSimplex X₁ X₂ X₃ hai).points i) =
        color ((mkSimplex X₁ X₂ X₃ hai).points j) := by
    intro i j; simp only [mkSimplex]
    fin_cases i <;> fin_cases j <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact hc₁
    · exact hc₁.trans hc₂
    · exact hc₁.symm
    · exact hc₂
    · exact (hc₁.trans hc₂).symm
    · exact hc₂.symm
  have := h (mkSimplex X₁ X₂ X₃ hai) hmono
  rw [hcirc] at this
  simp only [mkSimplex, Matrix.cons_val_zero] at this
  exact this

-- Key lemma: from a monochromatic noncollinear triple, every point has that color.
-- Proof via the "two-circle counting argument":
--   If some P has color ≠ A, then on any circle centered at A, at most 2 points
--   can have P's color. But using two circles centered at P with different radii,
--   we construct 4 points of P's color on a single circle centered at A, contradiction.
lemma all_color_of_mono_triangle (color : E → Bool)
    (h : ∀ (s : Simplex ℝ E 2),
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0))
    (A B C : E) (hai : AffineIndependent ℝ ![A, B, C])
    (hA : color A = color B) (hB : color B = color C)
    (P : E) : color P = color A := by
  by_contra hP
  have hAP : A ≠ P := fun heq => hP (by rw [heq])
  set δ := dist A P with hδ_def
  have hδ : 0 < δ := dist_pos.mpr hAP
  -- Rank > 1 for sphere connectivity
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank (R := ℝ) (M := E)]
    simp [E, finrank_euclideanSpace]
  -- Distance formula for points on line AP: Q(c) = c • (A -ᵥ P) +ᵥ P
  have dist_line : ∀ c : ℝ,
      dist (c • (A -ᵥ P) +ᵥ P) P = |c| * δ ∧
      dist (c • (A -ᵥ P) +ᵥ P) A = |1 - c| * δ := by
    intro c; refine ⟨?_, ?_⟩
    · rw [dist_eq_norm_vsub E _ P, vadd_vsub, norm_smul, Real.norm_eq_abs,
          ← dist_eq_norm_vsub E A P]
    · rw [dist_eq_norm_vsub E _ A, vadd_vsub_assoc,
          show P -ᵥ A = -(A -ᵥ P) from (neg_vsub_eq_vsub_rev A P).symm,
          show c • (A -ᵥ P) + -(A -ᵥ P) = (c - 1) • (A -ᵥ P) from by module,
          norm_smul, Real.norm_eq_abs, abs_sub_comm, ← dist_eq_norm_vsub E A P]
  -- Color-A points on any circle centered at P form a finite set
  have hfin : ∀ r : ℝ, {X : E | dist X P = r ∧ color X = color A}.Finite := by
    intro r; apply finite_of_no_triple
    intro a b c ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ⟨hc1, hc2⟩ hab hac hbc
    exact hP ((at_most_two_opp_color_on_circle color h P r a b c ha1 hb1 hc1
      hab hac hbc (ha2.trans hb2.symm) (hb2.trans hc2.symm)).trans ha2)
  -- Bad distance sets: distances from A to color-A points on 3 circles
  set Bad := (fun X => dist X A) '' {X | dist X P = δ ∧ color X = color A} ∪
    ((fun X => dist X A) '' {X | dist X P = δ / 2 ∧ color X = color A} ∪
     (fun X => dist X A) '' {X | dist X P = 2 * δ ∧ color X = color A})
  have hBad_fin : Bad.Finite :=
    ((hfin δ).image _).union (((hfin (δ / 2)).image _).union ((hfin (2 * δ)).image _))
  -- Choose d' ∈ (δ, 3δ/2) avoiding bad distances
  obtain ⟨d', hd'⟩ := ((Set.Ioo_infinite (by linarith : δ < 3 * δ / 2)).diff hBad_fin).nonempty
  rw [Set.mem_diff, Set.mem_Ioo] at hd'
  obtain ⟨⟨hd'_lo, hd'_hi⟩, hd'_avoid⟩ := hd'
  -- Any point on C(P,r) at distance d' from A doesn't have color A
  have not_colorA : ∀ X, (dist X P = δ ∨ dist X P = δ / 2 ∨ dist X P = 2 * δ) →
      dist X A = d' → color X ≠ color A := by
    intro X hr hXA hcol; apply hd'_avoid; rcases hr with hr | hr | hr
    · exact Set.mem_union_left _ ⟨X, ⟨hr, hcol⟩, hXA⟩
    · exact Set.mem_union_right _ (Set.mem_union_left _ ⟨X, ⟨hr, hcol⟩, hXA⟩)
    · exact Set.mem_union_right _ (Set.mem_union_right _ ⟨X, ⟨hr, hcol⟩, hXA⟩)
  -- IVT on 3 circles: get points at distance d' from A
  -- Circle 1: C(P, δ). Close c=1 (dist_A=0), Far c=-1 (dist_A=2δ)
  obtain ⟨X₁, hX₁_mem, hX₁_eq⟩ := IsPreconnected.intermediate_value₂
    (f := fun x : E => dist x A) (g := fun _ : E => d')
    (isPreconnected_sphere hrank P δ)
    (Metric.mem_sphere.mpr (by rw [(dist_line 1).1]; norm_num))
    (Metric.mem_sphere.mpr (by rw [(dist_line (-1)).1]; norm_num))
    (by fun_prop) continuousOn_const
    (by dsimp only; rw [(dist_line 1).2]; norm_num; linarith)
    (by dsimp only; rw [(dist_line (-1)).2]; norm_num; linarith)
  -- Circle 2: C(P, δ/2). Close c=1/2 (dist_A=δ/2), Far c=-1/2 (dist_A=3δ/2)
  obtain ⟨X₂, hX₂_mem, hX₂_eq⟩ := IsPreconnected.intermediate_value₂
    (f := fun x : E => dist x A) (g := fun _ : E => d')
    (isPreconnected_sphere hrank P (δ / 2))
    (Metric.mem_sphere.mpr (by rw [(dist_line (1/2 : ℝ)).1]; norm_num; linarith))
    (Metric.mem_sphere.mpr (by rw [(dist_line (-1/2 : ℝ)).1]; norm_num; linarith))
    (by fun_prop) continuousOn_const
    (by dsimp only; rw [(dist_line (1/2 : ℝ)).2]; norm_num; linarith)
    (by dsimp only; rw [(dist_line (-1/2 : ℝ)).2]; norm_num; linarith)
  -- Circle 3: C(P, 2δ). Close c=2 (dist_A=δ), Far c=-2 (dist_A=3δ)
  obtain ⟨X₃, hX₃_mem, hX₃_eq⟩ := IsPreconnected.intermediate_value₂
    (f := fun x : E => dist x A) (g := fun _ : E => d')
    (isPreconnected_sphere hrank P (2 * δ))
    (Metric.mem_sphere.mpr (by rw [(dist_line 2).1]; norm_num))
    (Metric.mem_sphere.mpr (by rw [(dist_line (-2 : ℝ)).1]; norm_num))
    (by fun_prop) continuousOn_const
    (by dsimp only; rw [(dist_line 2).2]; norm_num; linarith)
    (by dsimp only; rw [(dist_line (-2 : ℝ)).2]; norm_num; linarith)
  -- All three have color ≠ color A
  have hc1 : color X₁ ≠ color A :=
    not_colorA X₁ (Or.inl (Metric.mem_sphere.mp hX₁_mem)) hX₁_eq
  have hc2 : color X₂ ≠ color A :=
    not_colorA X₂ (Or.inr (Or.inl (Metric.mem_sphere.mp hX₂_mem))) hX₂_eq
  have hc3 : color X₃ ≠ color A :=
    not_colorA X₃ (Or.inr (Or.inr (Metric.mem_sphere.mp hX₃_mem))) hX₃_eq
  -- All three have the same color (the other Bool value)
  have hc12 : color X₁ = color X₂ := Bool.eq_of_ne_of_ne hc2.symm hc1
  have hc23 : color X₂ = color X₃ := Bool.eq_of_ne_of_ne hc3.symm hc2
  -- All three are distinct (different distances to P: δ, δ/2, 2δ)
  have h12 : X₁ ≠ X₂ := by
    intro heq; have h := Metric.mem_sphere.mp hX₁_mem; rw [heq] at h
    linarith [Metric.mem_sphere.mp hX₂_mem]
  have h13 : X₁ ≠ X₃ := by
    intro heq; have h := Metric.mem_sphere.mp hX₁_mem; rw [heq] at h
    linarith [Metric.mem_sphere.mp hX₃_mem]
  have h23 : X₂ ≠ X₃ := by
    intro heq; have h := Metric.mem_sphere.mp hX₂_mem; rw [heq] at h
    linarith [Metric.mem_sphere.mp hX₃_mem]
  -- Three same-colored distinct points on C(A, d') → color A = their color → contradiction
  exact hc1 (at_most_two_opp_color_on_circle color h A d' X₁ X₂ X₃
    hX₁_eq hX₂_eq hX₃_eq h12 h13 h23 hc12 hc23).symm

theorem putnam_2025_b1
    (color : EuclideanSpace ℝ (Fin 2) → Bool)
    (h : ∀ (s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2),
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0)) :
    ∃ c : Bool, ∀ P : EuclideanSpace ℝ (Fin 2), color P = c := by
  by_contra hne
  push_neg at hne
  by_cases hex : ∃ (c : Bool) (A B C : E), AffineIndependent ℝ ![A, B, C] ∧
      color A = c ∧ color B = c ∧ color C = c
  · obtain ⟨c, A, B, C, hai, hcA, hcB, hcC⟩ := hex
    have hAB : color A = color B := hcA.trans hcB.symm
    have hBC : color B = color C := hcB.trans hcC.symm
    obtain ⟨P, hP⟩ := hne c
    exact hP (by rw [all_color_of_mono_triangle color h A B C hai hAB hBC P, hcA])
  · push_neg at hex
    exfalso
    apply exists_noncollinear_mono color
    intro c A B C hcA hcB hcC
    by_contra hncol
    rw [collinear_iff_not_affineIndependent_set] at hncol
    push_neg at hncol
    exact hex c A B C hncol hcA hcB hcC

end
