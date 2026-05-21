import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
set_option linter.unusedVariables false

def MatrixProp (n : ℕ) (A : ℕ → ℕ → ℕ) : Prop :=
  (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i + j ≤ n → A i j = 0) ∧
  (∀ i j : ℕ, 1 ≤ i → i ≤ n - 1 → 1 ≤ j → j ≤ n →
    A (i + 1) j = A i j ∨ A (i + 1) j = A i j + 1) ∧
  (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n - 1 →
    A i (j + 1) = A i j ∨ A i (j + 1) = A i j + 1)

def colSum (n : ℕ) (A : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  Finset.sum (Finset.range n) (fun i => A (i + 1) j)

def colNonzeros (n : ℕ) (A : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => A (i + 1) j ≠ 0)).card

def totalSum (n : ℕ) (A : ℕ → ℕ → ℕ) : ℕ :=
  Finset.sum (Finset.range n) (fun j => colSum n A (j + 1))

def nonzeroCount (n : ℕ) (A : ℕ → ℕ → ℕ) : ℕ :=
  Finset.sum (Finset.range n) (fun j => colNonzeros n A (j + 1))

-- Monotonicity: A is nondecreasing downward
lemma mono_down (n : ℕ) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A)
    (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    A i j ≤ A (i + 1) j := by
  obtain ⟨_, hdown, _⟩ := h
  have := hdown i j hi1 hi2 hj1 hj2
  omega

-- Monotonicity: A is nondecreasing rightward
lemma mono_right (n : ℕ) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A)
    (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n - 1) :
    A i j ≤ A i (j + 1) := by
  obtain ⟨_, _, hright⟩ := h
  have := hright i j hi1 hi2 hj1 hj2
  omega

-- Upper bound: A(i,j) ≤ i + j - n when i+j > n (and 0 otherwise)
lemma entry_le_dist (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A)
    (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    A i j ≤ i + j - n := by
  obtain ⟨hzero, hdown, hright⟩ := h
  -- Strong induction on i + j
  suffices key : ∀ s : ℕ, ∀ i j : ℕ, i + j ≤ s → 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
      A i j ≤ i + j - n by
    exact key (i + j) i j le_rfl hi1 hi2 hj1 hj2
  intro s
  induction s with
  | zero => intro i j hij; omega
  | succ s ih =>
    intro i' j' hij' hi1' hi2' hj1' hj2'
    by_cases hle : i' + j' ≤ n
    · have := hzero i' j' hi1' hi2' hj1' hj2' hle
      omega
    · push_neg at hle
      by_cases hi_gt : 2 ≤ i'
      · -- i' ≥ 2, use A(i') j' ≤ A(i'-1) j' + 1
        have hi'pos : i' - 1 + 1 = i' := by omega
        have hdown' := hdown (i' - 1) j' (by omega) (by omega) hj1' hj2'
        rw [hi'pos] at hdown'
        have ih' := ih (i' - 1) j' (by omega) (by omega) (by omega) hj1' hj2'
        omega
      · -- i' = 1, use A 1 j' ≤ A 1 (j'-1) + 1
        have hi_eq : i' = 1 := by omega
        subst hi_eq
        have hj_gt : 2 ≤ j' := by omega
        have hj'pos : j' - 1 + 1 = j' := by omega
        have hright' := hright 1 (j' - 1) hi1' (by omega) (by omega) (by omega)
        rw [hj'pos] at hright'
        have ih' := ih 1 (j' - 1) (by omega) hi1' (by omega) (by omega) (by omega)
        omega

-- First nonzero entry in a column has value exactly 1
lemma first_nonzero_eq_one (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A)
    (k j : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n)
    (hpos : A k j ≥ 1)
    (hprev : ∀ i, 1 ≤ i → i < k → A i j = 0) :
    A k j = 1 := by
  by_cases hk : k = 1
  · subst hk
    have h1 := entry_le_dist n hn A h 1 j (by omega) (by omega) hj1 hj2
    omega
  · obtain ⟨_, hdown, _⟩ := h
    have hprev_k : A (k - 1) j = 0 := hprev (k - 1) (by omega) (by omega)
    have hk_eq : k - 1 + 1 = k := by omega
    have hstep := hdown (k - 1) j (by omega) (by omega) hj1 hj2
    rw [hk_eq] at hstep
    rw [hprev_k] at hstep
    omega

-- Iterated mono_down: going down r steps is nondecreasing
lemma mono_down_iter (n : ℕ) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A)
    (i j r : ℕ) (hi1 : 1 ≤ i) (hir : i + r ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    A i j ≤ A (i + r) j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ih' := ih (by omega)
    calc A i j ≤ A (i + r) j := ih'
      _ ≤ A (i + r + 1) j := mono_down n A h (i + r) j (by omega) (by omega) hj1 hj2

-- Iterated +1 step: A(k+r, j) ≤ A(k, j) + r
lemma step_bound (n : ℕ) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A)
    (k j r : ℕ) (hk1 : 1 ≤ k) (hkr : k + r ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    A (k + r) j ≤ A k j + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ih' := ih (by omega)
    obtain ⟨_, hdown, _⟩ := h
    have hstep := hdown (k + r) j (by omega) (by omega) hj1 hj2
    show A (k + (r + 1)) j ≤ A k j + (r + 1)
    rw [show k + (r + 1) = k + r + 1 from by omega]
    omega

-- Bound (A): totalSum ≤ Σ_{nonzero (i,j)} (i+1 + j+1 - n)
-- This follows directly from entry_le_dist
lemma totalSum_le_dist_sum (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A) :
    totalSum n A ≤ Finset.sum (Finset.range n) fun j =>
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum fun i =>
        ((i + 1) + (j + 1) - n) := by
  unfold totalSum colSum
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.mem_range] at hj
  -- Split sum into nonzero and zero parts
  have hsplit : (Finset.range n).sum (fun i => A (i + 1) (j + 1)) =
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum (fun i => A (i + 1) (j + 1)) := by
    symm
    apply Finset.sum_filter_of_ne
    intro i _ hA; exact hA
  rw [hsplit]
  apply Finset.sum_le_sum
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  exact entry_le_dist n hn A h (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega)

-- Nonzero entries in a column form a contiguous tail
lemma nonzero_of_later (n : ℕ) (A : ℕ → ℕ → ℕ) (hA : MatrixProp n A)
    (k i j : ℕ) (hk1 : 1 ≤ k) (hi : k ≤ i) (hin : i ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n)
    (hpos : 0 < A k j) : 0 < A i j := by
  have hmono := mono_down_iter n A hA k j (i - k) hk1 (by omega) hj1 hj2
  rw [show k + (i - k) = i from by omega] at hmono
  omega

-- Column nonzero set equals Finset.Ico k n
lemma col_filter_eq_Ico (n : ℕ) (A : ℕ → ℕ → ℕ) (hA : MatrixProp n A)
    (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ n) (k : ℕ) (hk : k < n)
    (hfirst_pos : 0 < A (k + 1) j)
    (hfirst_zero : ∀ i, i < k → A (i + 1) j = 0) :
    (Finset.range n).filter (fun i => A (i + 1) j ≠ 0) = Finset.Ico k n := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · intro ⟨hi_lt, hi_ne⟩
    refine ⟨?_, hi_lt⟩
    by_contra h_lt
    push_neg at h_lt
    exact hi_ne (hfirst_zero i (by omega))
  · intro ⟨hki, hin⟩
    refine ⟨hin, ?_⟩
    have := nonzero_of_later n A hA (k + 1) (i + 1) j (by omega) (by omega)
      (by omega) hj1 hj2 hfirst_pos
    omega

-- Reversed Gauss sum identity
lemma sum_reverse_eq (f : ℕ) :
    (Finset.range f).sum (fun t => f - t) = (Finset.range f).sum (fun t => t + 1) := by
  rw [← Finset.sum_range_reflect (fun j => j + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi; omega

-- First nonzero entry in a column equals 1
lemma first_nonzero_val_eq_one (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ)
    (hA : MatrixProp n A)
    (k j : ℕ) (hk_lt : k < n) (hj1 : 1 ≤ j) (hj2 : j ≤ n)
    (hpos : 0 < A (k + 1) j)
    (hzeros : ∀ i, i < k → A (i + 1) j = 0) :
    A (k + 1) j = 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp only [Nat.zero_add] at hpos ⊢
    have hle := entry_le_dist n hn A hA 1 j (by omega) (by omega) hj1 hj2
    omega
  · obtain ⟨_, hdown, _⟩ := hA
    have hprev : A k j = 0 := by
      have := hzeros (k - 1) (by omega)
      rw [show k - 1 + 1 = k from by omega] at this
      exact this
    have hstep := hdown k j (by omega) (by omega) hj1 hj2
    rw [hprev] at hstep
    omega

-- Per-column bound: column sum ≤ weighted sum over nonzero entries
lemma col_sum_le_weight (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ) (hA : MatrixProp n A)
    (j : ℕ) (hj : j < n) :
    (Finset.range n).sum (fun i => A (i + 1) (j + 1)) ≤
    ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum
      (fun i => n - i) := by
  have hsplit : (Finset.range n).sum (fun i => A (i + 1) (j + 1)) =
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum
        (fun i => A (i + 1) (j + 1)) := by
    symm; apply Finset.sum_filter_of_ne; intro i _ hAi; exact hAi
  rw [hsplit]
  set S := (Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)
  by_cases hS_empty : S = ∅
  · simp [hS_empty]
  · have hS_ne : S.Nonempty := Finset.nonempty_of_ne_empty hS_empty
    set k := S.min' hS_ne
    have hk_mem : k ∈ S := Finset.min'_mem S hS_ne
    have hk_lt_n : k < n :=
      Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    have hk_pos : 0 < A (k + 1) (j + 1) := by
      have := (Finset.mem_filter.mp hk_mem).2; omega
    have hk_zero : ∀ i, i < k → A (i + 1) (j + 1) = 0 := by
      intro i hi
      by_contra h_ne
      have hi_mem : i ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h_ne⟩
      have := Finset.min'_le S i hi_mem; omega
    have hS_eq : S = Finset.Ico k n :=
      col_filter_eq_Ico n A hA (j + 1) (by omega) (by omega) k hk_lt_n hk_pos hk_zero
    set f := n - k
    have hA1 : A (k + 1) (j + 1) = 1 :=
      first_nonzero_val_eq_one n hn A hA k (j + 1) hk_lt_n (by omega) (by omega)
        hk_pos hk_zero
    rw [hS_eq, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have hval_bound : ∀ t, t ∈ Finset.range f →
        A (k + t + 1) (j + 1) ≤ t + 1 := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hstep := step_bound n A hA (k + 1) (j + 1) t (by omega)
        (by omega) (by omega) (by omega)
      rw [show k + 1 + t = k + t + 1 from by omega] at hstep
      rw [hA1] at hstep; linarith
    calc (Finset.range f).sum (fun t => A (k + t + 1) (j + 1))
        ≤ (Finset.range f).sum (fun t => t + 1) := Finset.sum_le_sum hval_bound
      _ = (Finset.range f).sum (fun t => f - t) := (sum_reverse_eq f).symm
      _ = (Finset.range f).sum (fun t => n - (k + t)) := by
          apply Finset.sum_congr rfl
          intro t ht; rw [Finset.mem_range] at ht; omega

-- Bound (B): totalSum ≤ Σ_{nonzero (i,j)} (n - i)
lemma totalSum_le_Umap_sum (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A) :
    totalSum n A ≤ Finset.sum (Finset.range n) fun j =>
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum fun i =>
        (n - i) := by
  unfold totalSum colSum
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.mem_range] at hj
  exact col_sum_le_weight n hn A h j hj

-- Analogous per-row bound for columns (for Bound C)
lemma mono_right_iter (n : ℕ) (A : ℕ → ℕ → ℕ) (hA : MatrixProp n A)
    (i j r : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j) (hjr : j + r ≤ n) :
    A i j ≤ A i (j + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc A i j ≤ A i (j + r) := ih (by omega)
      _ ≤ A i (j + r + 1) := mono_right n A hA i (j + r) hi1 hi2 (by omega) (by omega)

lemma step_bound_right (n : ℕ) (A : ℕ → ℕ → ℕ) (hA : MatrixProp n A)
    (i k r : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hk1 : 1 ≤ k) (hkr : k + r ≤ n) :
    A i (k + r) ≤ A i k + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨_, _, hright⟩ := hA
    have hstep := hright i (k + r) hi1 hi2 (by omega) (by omega)
    show A i (k + (r + 1)) ≤ A i k + (r + 1)
    rw [show k + (r + 1) = k + r + 1 from by omega]
    have := ih (by omega)
    omega

lemma nonzero_of_later_right (n : ℕ) (A : ℕ → ℕ → ℕ) (hA : MatrixProp n A)
    (i k j : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hk1 : 1 ≤ k) (hkj : k ≤ j) (hjn : j ≤ n)
    (hpos : 0 < A i k) : 0 < A i j := by
  have hmono := mono_right_iter n A hA i k (j - k) hi1 hi2 hk1 (by omega)
  rw [show k + (j - k) = j from by omega] at hmono
  omega

lemma row_filter_eq_Ico (n : ℕ) (A : ℕ → ℕ → ℕ) (hA : MatrixProp n A)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n) (k : ℕ) (hk : k < n)
    (hfirst_pos : 0 < A i (k + 1))
    (hfirst_zero : ∀ j, j < k → A i (j + 1) = 0) :
    (Finset.range n).filter (fun j => A i (j + 1) ≠ 0) = Finset.Ico k n := by
  ext j'
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · intro ⟨hj_lt, hj_ne⟩
    refine ⟨?_, hj_lt⟩
    by_contra h_lt
    push_neg at h_lt
    exact hj_ne (hfirst_zero j' (by omega))
  · intro ⟨hkj, hjn⟩
    refine ⟨hjn, ?_⟩
    have := nonzero_of_later_right n A hA i (k + 1) (j' + 1) hi1 hi2
      (by omega) (by omega) (by omega) hfirst_pos
    omega

lemma first_nonzero_val_eq_one_right (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ)
    (hA : MatrixProp n A)
    (i k : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hk_lt : k < n)
    (hpos : 0 < A i (k + 1))
    (hzeros : ∀ j, j < k → A i (j + 1) = 0) :
    A i (k + 1) = 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp only [Nat.zero_add] at hpos ⊢
    have hle := entry_le_dist n hn A hA i 1 hi1 hi2 (by omega) (by omega)
    omega
  · obtain ⟨_, _, hright⟩ := hA
    have hprev : A i k = 0 := by
      have := hzeros (k - 1) (by omega)
      rw [show k - 1 + 1 = k from by omega] at this
      exact this
    have hstep := hright i k hi1 hi2 (by omega) (by omega)
    rw [hprev] at hstep
    omega

lemma row_sum_le_weight (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ) (hA : MatrixProp n A)
    (i : ℕ) (hi : i < n) :
    (Finset.range n).sum (fun j => A (i + 1) (j + 1)) ≤
    ((Finset.range n).filter (fun j => A (i + 1) (j + 1) ≠ 0)).sum
      (fun j => n - j) := by
  have hsplit : (Finset.range n).sum (fun j => A (i + 1) (j + 1)) =
      ((Finset.range n).filter (fun j => A (i + 1) (j + 1) ≠ 0)).sum
        (fun j => A (i + 1) (j + 1)) := by
    symm; apply Finset.sum_filter_of_ne; intro j _ hAj; exact hAj
  rw [hsplit]
  set S := (Finset.range n).filter (fun j => A (i + 1) (j + 1) ≠ 0)
  by_cases hS_empty : S = ∅
  · simp [hS_empty]
  · have hS_ne : S.Nonempty := Finset.nonempty_of_ne_empty hS_empty
    set k := S.min' hS_ne
    have hk_mem : k ∈ S := Finset.min'_mem S hS_ne
    have hk_lt_n : k < n :=
      Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
    have hk_pos : 0 < A (i + 1) (k + 1) := by
      have := (Finset.mem_filter.mp hk_mem).2; omega
    have hk_zero : ∀ j, j < k → A (i + 1) (j + 1) = 0 := by
      intro j hj
      by_contra h_ne
      have hj_mem : j ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h_ne⟩
      have := Finset.min'_le S j hj_mem; omega
    have hS_eq : S = Finset.Ico k n :=
      row_filter_eq_Ico n A hA (i + 1) (by omega) (by omega) k hk_lt_n hk_pos hk_zero
    set f := n - k
    have hA1 : A (i + 1) (k + 1) = 1 :=
      first_nonzero_val_eq_one_right n hn A hA (i + 1) k (by omega) (by omega)
        hk_lt_n hk_pos hk_zero
    rw [hS_eq, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have hval_bound : ∀ t, t ∈ Finset.range f →
        A (i + 1) (k + t + 1) ≤ t + 1 := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hstep := step_bound_right n A hA (i + 1) (k + 1) t (by omega)
        (by omega) (by omega) (by omega)
      rw [show k + 1 + t = k + t + 1 from by omega] at hstep
      rw [hA1] at hstep; linarith
    calc (Finset.range f).sum (fun t => A (i + 1) (k + t + 1))
        ≤ (Finset.range f).sum (fun t => t + 1) := Finset.sum_le_sum hval_bound
      _ = (Finset.range f).sum (fun t => f - t) := (sum_reverse_eq f).symm
      _ = (Finset.range f).sum (fun t => n - (k + t)) := by
          apply Finset.sum_congr rfl
          intro t ht; rw [Finset.mem_range] at ht; omega

-- Bound (C): totalSum ≤ Σ_{nonzero (i,j)} (n - j)
lemma totalSum_le_Lmap_sum (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A) :
    totalSum n A ≤ Finset.sum (Finset.range n) fun i =>
      ((Finset.range n).filter (fun j => A (i + 1) (j + 1) ≠ 0)).sum fun j =>
        (n - j) := by
  unfold totalSum colSum
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mem_range] at hi
  exact row_sum_le_weight n hn A h i hi

-- For nonzero entries, the three weights sum to n + 2
lemma weight_sum_eq (n : ℕ) (A : ℕ → ℕ → ℕ) (hA : MatrixProp n A)
    (i j : ℕ) (hi : i < n) (hj : j < n) (hne : A (i + 1) (j + 1) ≠ 0) :
    (i + 1 + (j + 1) - n) + (n - i) + (n - j) = n + 2 := by
  obtain ⟨hzero, _, _⟩ := hA
  have hij : ¬ (i + 1 + (j + 1) ≤ n) := by
    intro h_le
    exact hne (hzero (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) h_le)
  omega

-- Swap Bound C to column-major order using Finset.sum_comm'
lemma totalSum_le_Lmap_sum_col (n : ℕ) (hn : 2 ≤ n) (A : ℕ → ℕ → ℕ) (h : MatrixProp n A) :
    totalSum n A ≤ Finset.sum (Finset.range n) fun j =>
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum fun i =>
        (n - j) := by
  have hC := totalSum_le_Lmap_sum n hn A h
  suffices hsw : (Finset.range n).sum (fun i =>
      ((Finset.range n).filter (fun j => A (i + 1) (j + 1) ≠ 0)).sum (fun j =>
        n - j)) =
    (Finset.range n).sum (fun j =>
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum (fun i =>
        n - j)) by
    linarith
  exact Finset.sum_comm' (fun i j => by
    simp only [Finset.mem_filter, Finset.mem_range]
    tauto)

-- Combined three-weight double sum equals (n+2) * nonzeroCount
lemma combined_weight_eq (n : ℕ) (A : ℕ → ℕ → ℕ) (hA : MatrixProp n A) :
    (Finset.range n).sum (fun j =>
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum (fun i =>
        (i + 1 + (j + 1) - n) + (n - i) + (n - j))) =
    (n + 2) * nonzeroCount n A := by
  unfold nonzeroCount colNonzeros
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  conv_rhs => rw [show (n + 2) * ((Finset.range n).filter fun i => A (i + 1) (j + 1) ≠ 0).card =
    ((Finset.range n).filter fun i => A (i + 1) (j + 1) ≠ 0).sum (fun _ => n + 2) by
      simp [Finset.sum_const, smul_eq_mul, mul_comm]]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi
  exact weight_sum_eq n A hA i j hi.1 hj hi.2

theorem putnam_2025_b4 (n : ℕ)
  (hn : 2 ≤ n)
  (A : ℕ → ℕ → ℕ)
  (h : MatrixProp n A) :
  3 * totalSum n A ≤ (n + 2) * nonzeroCount n A := by
  have hA' := totalSum_le_dist_sum n hn A h
  have hB' := totalSum_le_Umap_sum n hn A h
  have hC' := totalSum_le_Lmap_sum_col n hn A h
  -- All three bounds are now column-major: Σ_j Σ_{i ∈ filter_j} weight(i,j)
  -- Adding the three bounds:
  have h3 : 3 * totalSum n A ≤
    (Finset.range n).sum (fun j =>
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum (fun i =>
        (i + 1 + (j + 1) - n))) +
    (Finset.range n).sum (fun j =>
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum (fun i =>
        (n - i))) +
    (Finset.range n).sum (fun j =>
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum (fun i =>
        (n - j))) := by linarith
  -- Combine the three outer sums, then inner sums
  have hcomb :
    (Finset.range n).sum (fun j =>
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum (fun i =>
        (i + 1 + (j + 1) - n))) +
    (Finset.range n).sum (fun j =>
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum (fun i =>
        (n - i))) +
    (Finset.range n).sum (fun j =>
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum (fun i =>
        (n - j))) =
    (Finset.range n).sum (fun j =>
      ((Finset.range n).filter (fun i => A (i + 1) (j + 1) ≠ 0)).sum (fun i =>
        (i + 1 + (j + 1) - n) + (n - i) + (n - j))) := by
    simp only [← Finset.sum_add_distrib]
  linarith [combined_weight_eq n A h]
