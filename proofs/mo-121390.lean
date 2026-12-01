import OMAStatements.S_mo_121390

theorem OMA.solution : type_of% @OMA.S_mo_121390.main := by
  intro m n C b
  constructor
  · rintro ⟨x, hx⟩ i hi
    obtain ⟨j, hC, hxj⟩ := (hx i).mpr hi
    refine ⟨j, hC, fun k hk => ?_⟩
    by_contra hCk
    have hCk' : C k j = true := by cases h : C k j <;> simp_all
    have hbk : b k = true := (hx k).mp ⟨j, hCk', hxj⟩
    simp [hk] at hbk
  · intro h
    refine ⟨fun j => decide (∀ k, b k = false → C k j = false), fun i => ?_⟩
    constructor
    · rintro ⟨j, hC, hxj⟩
      rw [decide_eq_true_iff] at hxj
      by_contra hbi
      have hbi' : b i = false := by cases hb : b i <;> simp_all
      have := hxj i hbi'
      simp [hC] at this
    · intro hi
      obtain ⟨j, hC, hj⟩ := h i hi
      exact ⟨j, hC, decide_eq_true hj⟩
