import OMAStatements.S_mo_79322

open OMA.S_mo_79322

theorem OMA.solution : type_of% @OMA.S_mo_79322.main := by
  intro n m hn
  have hmem : ∀ d, d ∈ pairedDivisors n ↔ d ∣ n := by
    intro d
    unfold pairedDivisors
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro (⟨_, hd⟩ | ⟨a, ⟨_, ha⟩, rfl⟩)
      · exact hd
      · exact Nat.div_dvd_of_dvd ha
    · intro hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
      by_cases hle : d ≤ n.sqrt
      · exact Or.inl ⟨⟨hd_pos, hle⟩, hd⟩
      · right
        refine ⟨n / d, ⟨⟨?_, ?_⟩, Nat.div_dvd_of_dvd hd⟩, Nat.div_div_self hd (Nat.ne_of_gt hn)⟩
        · exact Nat.div_pos (Nat.le_of_dvd hn hd) hd_pos
        · have hlt : n < d * d := by
            have h1 : n.sqrt + 1 ≤ d := Nat.lt_of_not_ge hle
            calc n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
              _ ≤ d * d := Nat.mul_le_mul h1 h1
          have hdiv_lt : n / d < d := by
            have hmul : d * (n / d) < d * d := by
              rwa [Nat.mul_div_cancel' hd]
            exact Nat.lt_of_mul_lt_mul_left hmul
          exact Nat.le_sqrt.mpr (by
            calc n / d * (n / d) ≤ d * (n / d) := Nat.mul_le_mul_right _ (Nat.le_of_lt hdiv_lt)
              _ = n := Nat.mul_div_cancel' hd)
  refine ⟨hmem, ?_, ?_⟩
  · intro h
    refine ⟨?_, ?_⟩
    · have hmax := Finset.max'_mem _ h
      rw [Finset.mem_filter] at hmax
      exact ⟨(hmem _).mp hmax.1, hmax.2⟩
    · intro x hx
      apply Finset.le_max'
      rw [Finset.mem_filter]
      exact ⟨(hmem x).mpr hx.1, hx.2⟩
  · intro h
    refine ⟨?_, ?_⟩
    · have hmin := Finset.min'_mem _ h
      rw [Finset.mem_filter] at hmin
      exact ⟨(hmem _).mp hmin.1, hmin.2⟩
    · intro x hx
      apply Finset.min'_le
      rw [Finset.mem_filter]
      exact ⟨(hmem x).mpr hx.1, hx.2⟩
