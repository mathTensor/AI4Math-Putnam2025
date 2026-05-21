import Mathlib

open Finset Function

abbrev putnam_2025_a3_solution : ℕ → Bool := fun _ => false

abbrev GameString (n : ℕ) := Fin n → Fin 3

abbrev initialState (n : ℕ) : GameString n := fun _ => 0

abbrev isValidMove {n : ℕ} (s1 s2 : GameString n) : Prop :=
  (∃! i : Fin n, s1 i ≠ s2 i) ∧
  ∀ i : Fin n, s1 i ≠ s2 i →
    ((s1 i).val + 1 = (s2 i).val ∨ (s2 i).val + 1 = (s1 i).val)

abbrev IsValidGamePlay {n : ℕ} (play : List (GameString n)) : Prop :=
  play.Chain isValidMove (initialState n) ∧
  (initialState n :: play).Nodup

inductive HasWinningStrategy (n : ℕ) : List (GameString n) → Prop where
  | win (play : List (GameString n)) (s : GameString n) :
      IsValidGamePlay (play ++ [s]) →
      (∀ s', IsValidGamePlay (play ++ [s, s']) → HasWinningStrategy n (play ++ [s, s'])) →
      HasWinningStrategy n play

abbrev AliceHasWinningStrategy (n : ℕ) : Prop := HasWinningStrategy n []

-- Bob's matching strategy: pair non-start vertices so matched partners are adjacent.
-- For last coord = 1 or 2: swap last coord (1↔2).
-- For last coord = 0: recursively match on first n coords.
-- Start vertex maps to itself (unused in the strategy).
def matching : (n : ℕ) → GameString n → GameString n
  | 0, x => x
  | n + 1, x =>
    if x (Fin.last n) = 1 then Function.update x (Fin.last n) 2
    else if x (Fin.last n) = 2 then Function.update x (Fin.last n) 1
    else if Fin.init x = initialState n then x
    else Fin.snoc (matching n (Fin.init x)) 0

-- When last coord ≠ 1, ≠ 2, and init = start, then x = start
private lemma matching_vacuous {n : ℕ} {x : GameString (n + 1)}
    (h1 : ¬ x (Fin.last n) = 1) (h2 : ¬ x (Fin.last n) = 2)
    (h3 : Fin.init x = initialState n) : x = initialState (n + 1) := by
  have hlast : x (Fin.last n) = 0 := by
    have hvlt := (x (Fin.last n)).isLt
    have hne1 : (x (Fin.last n)).val ≠ 1 := fun h => h1 (Fin.ext h)
    have hne2 : (x (Fin.last n)).val ≠ 2 := fun h => h2 (Fin.ext h)
    exact Fin.ext (by omega)
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simpa [initialState] using hlast
  · intro j
    have := congr_fun h3 j
    simp only [Fin.init, initialState] at this ⊢
    exact this

-- Unique elem of GameString 0
private lemma gameString_zero_unique (x y : GameString 0) : x = y := by
  ext i; exact Fin.elim0 i

private lemma fin3_last_eq_zero {v : Fin 3} (h1 : ¬ v = 1) (h2 : ¬ v = 2) : v = 0 := by
  have := v.isLt; have hne1 : v.val ≠ 1 := fun h => h1 (Fin.ext h)
  have hne2 : v.val ≠ 2 := fun h => h2 (Fin.ext h); exact Fin.ext (by omega)

lemma matching_ne_start : ∀ {n : ℕ}, 1 ≤ n → ∀ {x : GameString n},
    x ≠ initialState n → matching n x ≠ initialState n := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn x hx
    unfold matching
    split_ifs with h1 h2 h3
    · intro h; have := congr_fun h (Fin.last n)
      simp [Function.update_self, initialState] at this
    · intro h; have := congr_fun h (Fin.last n)
      simp [Function.update_self, initialState] at this
    · exact absurd (matching_vacuous h1 h2 h3) hx
    · intro h
      have hinit : matching n (Fin.init x) = initialState n := by
        funext j; have := congr_fun h (Fin.castSucc j)
        simp only [Fin.snoc_castSucc, initialState] at this ⊢; exact this
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · exact h3 (gameString_zero_unique _ _)
      · exact ih hn' (fun h => h3 h) hinit

lemma matching_ne_self : ∀ {n : ℕ}, 1 ≤ n → ∀ {x : GameString n},
    x ≠ initialState n → matching n x ≠ x := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn x hx
    unfold matching
    split_ifs with h1 h2 h3
    · intro h; have := congr_fun h (Fin.last n)
      simp [Function.update_self] at this; rw [h1] at this
      exact absurd this (by decide)
    · intro h; have := congr_fun h (Fin.last n)
      simp [Function.update_self] at this; rw [h2] at this
      exact absurd this (by decide)
    · exact absurd (matching_vacuous h1 h2 h3) hx
    · intro h
      have hinit : matching n (Fin.init x) = Fin.init x := by
        funext j; have := congr_fun h (Fin.castSucc j)
        simp only [Fin.snoc_castSucc] at this; exact this
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · exact h3 (gameString_zero_unique _ _)
      · exact ih hn' (fun h => h3 h) hinit

lemma matching_involutive : ∀ {n : ℕ}, 1 ≤ n → ∀ {x : GameString n},
    x ≠ initialState n → matching n (matching n x) = x := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn x hx
    by_cases h1 : x (Fin.last n) = 1
    · -- x last = 1, matching = update x last 2
      have hm : matching (n + 1) x = Function.update x (Fin.last n) 2 := by
        unfold matching; simp [h1]
      rw [hm]
      have hm2 : matching (n + 1) (Function.update x (Fin.last n) 2) =
          Function.update (Function.update x (Fin.last n) 2) (Fin.last n) 1 := by
        unfold matching
        have h_eq : Function.update x (Fin.last n) (2 : Fin 3) (Fin.last n) = 2 :=
          Function.update_self ..
        split_ifs with ha
        · simp at ha
        · rfl
      rw [hm2, Function.update_idem, ← h1, Function.update_eq_self]
    · by_cases h2 : x (Fin.last n) = 2
      · -- x last = 2, matching = update x last 1
        have hm : matching (n + 1) x = Function.update x (Fin.last n) 1 := by
          unfold matching; simp [h2]
        rw [hm]
        have hm2 : matching (n + 1) (Function.update x (Fin.last n) 1) =
            Function.update (Function.update x (Fin.last n) 1) (Fin.last n) 2 := by
          unfold matching
          have h_eq : Function.update x (Fin.last n) (1 : Fin 3) (Fin.last n) = 1 :=
            Function.update_self ..
          split_ifs with ha
          · rfl
          · exact absurd h_eq ha
        rw [hm2, Function.update_idem, ← h2, Function.update_eq_self]
      · by_cases h3 : Fin.init x = initialState n
        · exact absurd (matching_vacuous h1 h2 h3) hx
        · -- x last = 0, init ≠ start
          have hm : matching (n + 1) x = Fin.snoc (matching n (Fin.init x)) 0 := by
            conv_lhs => unfold matching
            simp [h1, h2, h3]
          rw [hm]
          have hm_ne : matching n (Fin.init x) ≠ initialState n := by
            rcases Nat.eq_zero_or_pos n with rfl | hn'
            · exact absurd (gameString_zero_unique _ _) h3
            · exact matching_ne_start hn' (fun h => h3 h)
          have hm2 : matching (n + 1) (Fin.snoc (matching n (Fin.init x)) (0 : Fin 3)) =
              Fin.snoc (matching n (matching n (Fin.init x))) 0 := by
            conv_lhs => unfold matching
            simp only [Fin.snoc_last, Fin.init_snoc]
            split_ifs with ha hb
            · exact absurd ha (by decide)
            · exact absurd hb (by decide)
            · rfl
          rw [hm2]
          rcases Nat.eq_zero_or_pos n with rfl | hn'
          · exact absurd (gameString_zero_unique _ _) h3
          · have hlast : x (Fin.last n) = 0 := fin3_last_eq_zero h1 h2
            rw [ih hn' (fun h => h3 h)]
            have := Fin.snoc_init_self x; rw [hlast] at this; exact this

lemma matching_adjacent : ∀ {n : ℕ}, 1 ≤ n → ∀ {x : GameString n},
    x ≠ initialState n → isValidMove x (matching n x) := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn x hx
    unfold matching
    split_ifs with h1 h2 h3
    · -- last = 1 → 2
      constructor
      · refine ⟨Fin.last n, ?_, ?_⟩
        · simp [Function.update_self, h1]
        · intro j hj
          by_contra hne
          exact hj (by simp [hne])
      · intro i hi
        have : i = Fin.last n := by
          by_contra hne; exact hi (by simp [hne])
        subst this; simp [Function.update_self, h1]
    · -- last = 2 → 1
      constructor
      · refine ⟨Fin.last n, ?_, ?_⟩
        · simp [Function.update_self, h2]
        · intro j hj
          by_contra hne
          exact hj (by simp [hne])
      · intro i hi
        have : i = Fin.last n := by
          by_contra hne; exact hi (by simp [hne])
        subst this; simp [Function.update_self, h2]
    · exact absurd (matching_vacuous h1 h2 h3) hx
    · -- last = 0, recurse
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · exact absurd (gameString_zero_unique _ _) h3
      · have hadj := ih hn' (fun h => h3 h)
        have hlast : x (Fin.last n) = 0 := fin3_last_eq_zero h1 h2
        rw [show x = Fin.snoc (Fin.init x) 0 from by
          rw [← hlast]; exact (Fin.snoc_init_self x).symm]
        simp only [Fin.init_snoc]
        obtain ⟨⟨i, hne_i, huniq⟩, hdiff⟩ := hadj
        constructor
        · refine ⟨Fin.castSucc i, ?_, ?_⟩
          · simp only [Fin.snoc_castSucc]; exact hne_i
          · intro j hj
            revert hj
            refine Fin.lastCases ?_ (fun k => ?_) j
            · intro hj; simp [Fin.snoc_last] at hj
            · intro hj
              simp only [Fin.snoc_castSucc] at hj
              exact congr_arg Fin.castSucc (huniq k hj)
        · intro j hj
          revert hj
          refine Fin.lastCases ?_ (fun k => ?_) j
          · intro hj; simp [Fin.snoc_last] at hj
          · intro hj
            simp only [Fin.snoc_castSucc] at hj ⊢
            exact hdiff k hj

private lemma chain_extend {α : Type*} {R : α → α → Prop} {a b : α} :
    ∀ {l : List α}, l.Chain R a → R ((a :: l).getLast (by simp)) b →
    (l ++ [b]).Chain R a
  | [], _, hr => .cons hr .nil
  | c :: l, hc, hr => by
    have hac : R a c := by cases hc; assumption
    have hcl : l.Chain R c := by cases hc; assumption
    exact .cons hac (chain_extend hcl (by simp [List.getLast_cons] at hr ⊢; exact hr))

-- If the invariant holds (visited non-start vertices are closed under matching),
-- then Alice has no winning strategy.
lemma no_alice_win_aux {n : ℕ} (hn : 1 ≤ n) :
    ∀ (play : List (GameString n)),
    HasWinningStrategy n play →
    IsValidGamePlay play →
    (∀ x ∈ play, matching n x ∈ play) →
    False := by
  intro play h
  induction h with
  | win play s hvalid hresp ih =>
    intro hplay hInv
    -- Alice moves to s. Bob responds with matching n s.
    -- We need: (1) Bob's move is valid, (2) invariant preserved.
    -- Then ih gives the contradiction.
    have hs_ne_init : s ≠ initialState n := by
      intro heq; subst heq
      exact (List.nodup_cons.mp hvalid.2).1 (by simp)
    have hs_notin : s ∉ play := by
      have hdisj := List.disjoint_of_nodup_append (List.nodup_cons.mp hvalid.2).2
      exact fun hmem => hdisj hmem (by simp)
    have hms_notin : matching n s ∉ play := by
      intro hmem
      have := hInv _ hmem
      rw [matching_involutive hn hs_ne_init] at this
      exact hs_notin this
    have hms_ne_s : matching n s ≠ s := matching_ne_self hn hs_ne_init
    have hms_adj : isValidMove s (matching n s) := matching_adjacent hn hs_ne_init
    -- Show IsValidGamePlay (play ++ [s, matching n s])
    have hms_ne_init : matching n s ≠ initialState n := matching_ne_start hn hs_ne_init
    have hvalid' : IsValidGamePlay (play ++ [s, matching n s]) := by
      rw [show play ++ [s, matching n s] = (play ++ [s]) ++ [matching n s] from by
        simp [List.append_assoc]]
      refine ⟨?_, ?_⟩
      · -- Chain: extend by one step
        apply chain_extend hvalid.1
        simp
        exact hms_adj
      · -- Nodup: matching n s is fresh
        have hfresh : matching n s ∉ initialState n :: (play ++ [s]) := by
          intro h; simp only [List.mem_cons, List.mem_append] at h
          rcases h with heq | h | h
          · exact hms_ne_init heq
          · exact hms_notin h
          · simp at h; exact hms_ne_s h
        rw [show initialState n :: (play ++ [s] ++ [matching n s]) =
            (initialState n :: (play ++ [s])) ++ [matching n s] from by simp]
        exact List.nodup_append.mpr ⟨hvalid.2, List.nodup_singleton _,
          fun a ha b hb => by simp at hb; subst hb; exact fun heq => hfresh (heq ▸ ha)⟩
    -- Show invariant preserved
    have hInv' : ∀ x ∈ play ++ [s, matching n s], matching n x ∈ play ++ [s, matching n s] := by
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx ⊢
      rcases hx with hmem | rfl | rfl
      · left; exact hInv x hmem
      · right; right; rfl
      · right; left; rw [matching_involutive hn hs_ne_init]
    exact ih (matching n s) hvalid' hvalid' hInv'

lemma no_alice_win (n : ℕ) (hn : 1 ≤ n) : ¬ AliceHasWinningStrategy n := by
  intro h
  exact no_alice_win_aux hn [] h ⟨List.Chain.nil, by simp⟩ (by simp)

theorem putnam_2025_a3 (n : ℕ) (hn : 1 ≤ n) :
    putnam_2025_a3_solution n ↔ AliceHasWinningStrategy n := by
  simp only [putnam_2025_a3_solution, Bool.false_eq_true, false_iff]
  exact no_alice_win n hn
