import OMAStatements.S_mo_91959

open OMA.S_mo_91959

private lemma mono_of_three {s : Fin 5 → Fin 5} {a b c : Fin 5} (hab : a < b) (hbc : b < c)
    (h : (s a < s b ∧ s b < s c) ∨ (s c < s b ∧ s b < s a)) :
    (∀ i j : Fin 3, i < j → ![a, b, c] i < ![a, b, c] j) ∧
      ((∀ i j : Fin 3, i < j → s (![a, b, c] i) < s (![a, b, c] j)) ∨
       (∀ i j : Fin 3, i < j → s (![a, b, c] j) < s (![a, b, c] i))) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    (fin_cases i <;> fin_cases j <;> simp_all); exact lt_trans hab hbc
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      intro i j hij
      (fin_cases i <;> fin_cases j <;> simp_all); exact lt_trans h1 h2
    · right
      intro i j hij
      (fin_cases i <;> fin_cases j <;> simp_all); exact lt_trans h1 h2

private lemma exists_other_mono {s : Fin 5 → Fin 5} (hs : Function.Injective s)
    {f : Fin 3 → Fin 5} (hf_inc : ∀ a b, a < b → f a < f b)
    (hsf : ∀ a b, a < b → s (f a) < s (f b))
    (hf0 : f 0 = 0) (hf1 : ∀ i, f i ≠ 1) :
    ∃ g : Fin 3 → Fin 5, g ≠ f ∧ (∀ a b, a < b → g a < g b) ∧
      ((∀ a b, a < b → s (g a) < s (g b)) ∨ (∀ a b, a < b → s (g b) < s (g a))) := by
  have h01 : f 0 < f 1 := hf_inc 0 1 (by decide)
  have h12 : f 1 < f 2 := hf_inc 1 2 (by decide)
  have hne1 : f 1 ≠ 1 := hf1 1
  have hs01 : s 0 < s (f 1) := by simpa [hf0] using hsf 0 1 (by decide)
  have hs12 : s (f 1) < s (f 2) := hsf 1 2 (by decide)
  have h_try (a b c : Fin 5) (hab : a < b) (hbc : b < c)
      (h : (s a < s b ∧ s b < s c) ∨ (s c < s b ∧ s b < s a))
      (hne : ![a, b, c] ≠ f) :
      ∃ g : Fin 3 → Fin 5, g ≠ f ∧ (∀ i j, i < j → g i < g j) ∧
        ((∀ i j, i < j → s (g i) < s (g j)) ∨ (∀ i j, i < j → s (g j) < s (g i))) :=
    ⟨![a, b, c], hne, mono_of_three hab hbc h⟩
  by_cases hs_1_f1 : s 1 < s (f 1)
  · exact h_try 1 (f 1) (f 2) (by omega) h12 (Or.inl ⟨hs_1_f1, hs12⟩)
      (fun h => absurd (congrFun h 0) (by simp [hf0]))
  · have hs_f1_1 : s (f 1) < s 1 :=
      lt_of_le_of_ne (not_lt.1 hs_1_f1) (fun h => hne1 (hs h))
    by_cases hs_1_f2 : s 1 < s (f 2)
    · exact h_try 0 1 (f 2) (by decide) (by omega)
        (Or.inl ⟨lt_trans hs01 hs_f1_1, hs_1_f2⟩)
        (fun h => absurd (congrFun h 1) (by simp [hne1.symm]))
    · have hs_f2_1 : s (f 2) < s 1 :=
        lt_of_le_of_ne (not_lt.1 hs_1_f2) (fun h => (hf1 2) (hs h))
      have h_cases : (f 1 = 2 ∧ f 2 = 3) ∨ (f 1 = 2 ∧ f 2 = 4) ∨ (f 1 = 3 ∧ f 2 = 4) := by
        have : f 0 = 0 := hf0
        omega
      rcases h_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hs01 hs12 hs_f1_1
        rw [h2] at hs12 hs_f2_1
        by_cases h34 : s 3 < s 4
        · exact h_try 0 2 4 (by decide) (by decide)
            (Or.inl ⟨hs01, lt_trans hs12 h34⟩)
            (fun h => absurd (congrFun h 2) (by simp [h2]))
        · have h43 : s 4 < s 3 := lt_of_le_of_ne (not_lt.1 h34) (fun h => by
            have := hs h; omega)
          exact h_try 1 3 4 (by decide) (by decide)
            (Or.inr ⟨h43, hs_f2_1⟩)
            (fun h => absurd (congrFun h 0) (by simp [hf0]))
      · rw [h1] at hs01 hs12 hs_f1_1
        rw [h2] at hs12 hs_f2_1
        by_cases h23 : s 2 < s 3
        · exact h_try 0 2 3 (by decide) (by decide)
            (Or.inl ⟨hs01, h23⟩)
            (fun h => absurd (congrFun h 2) (by simp [h2]))
        · have h32 : s 3 < s 2 := lt_of_le_of_ne (not_lt.1 h23) (fun h => by
            have := hs h; omega)
          exact h_try 1 2 3 (by decide) (by decide)
            (Or.inr ⟨h32, hs_f1_1⟩)
            (fun h => absurd (congrFun h 0) (by simp [hf0]))
      · rw [h1] at hs01 hs12 hs_f1_1
        rw [h2] at hs12 hs_f2_1
        by_cases h23 : s 2 < s 3
        · exact h_try 2 3 4 (by decide) (by decide)
            (Or.inl ⟨h23, hs12⟩)
            (fun h => absurd (congrFun h 0) (by simp [hf0]))
        · have h32 : s 3 < s 2 := lt_of_le_of_ne (not_lt.1 h23) (fun h => by
            have := hs h; omega)
          by_cases h24 : s 2 < s 4
          · exact h_try 0 2 4 (by decide) (by decide)
              (Or.inl ⟨lt_trans hs01 h32, h24⟩)
              (fun h => absurd (congrFun h 1) (by simp [h1]))
          · have h42 : s 4 < s 2 := lt_of_le_of_ne (not_lt.1 h24) (fun h => by
              have := hs h; omega)
            by_cases h12' : s 1 < s 2
            · exact h_try 0 1 2 (by decide) (by decide)
                (Or.inl ⟨lt_trans hs01 (lt_trans hs12 hs_f2_1), h12'⟩)
                (fun h => absurd (congrFun h 1) (by simp [h1]))
            · have h21 : s 2 < s 1 := lt_of_le_of_ne (not_lt.1 h12') (fun h => by
                have := hs h; omega)
              exact h_try 1 2 4 (by decide) (by decide)
                (Or.inr ⟨h42, h21⟩)
                (fun h => absurd (congrFun h 0) (by simp [hf0]))

theorem OMA.solution : type_of% @OMA.S_mo_91959.main := by
  intro s f hf huniq ⟨i₀, hi₀⟩
  by_contra hno1
  push Not at hno1
  have hf0 : f 0 = 0 := by
    by_contra h0
    have hlt : (0 : Fin 3) < i₀ := Nat.pos_of_ne_zero fun h => by
      have hi0 : i₀ = 0 := Fin.ext h
      rw [hi0] at hi₀
      exact h0 hi₀
    have := hf.1 0 i₀ hlt
    omega
  rcases hf.2 with hinc | hdec
  · obtain ⟨g, hne, hg1, hg2⟩ := exists_other_mono s.injective hf.1 hinc hf0 hno1
    exact hne (huniq g ⟨hg1, hg2⟩)
  · let s' : Fin 5 → Fin 5 := fun x => Fin.rev (s x)
    have hs'_inj : Function.Injective s' := Fin.rev_injective.comp s.injective
    have hs'_inc : ∀ a b, a < b → s' (f a) < s' (f b) := fun a b hab =>
      Fin.rev_lt_rev.2 (hdec a b hab)
    obtain ⟨g, hne, hg1, hg2⟩ := exists_other_mono hs'_inj hf.1 hs'_inc hf0 hno1
    refine hne (huniq g ⟨hg1, ?_⟩)
    rcases hg2 with h2 | h2
    · right; intro a b hab; exact Fin.rev_lt_rev.1 (h2 a b hab)
    · left; intro a b hab; exact Fin.rev_lt_rev.1 (h2 a b hab)
