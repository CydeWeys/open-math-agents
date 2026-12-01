import OMAStatements.S_mo_75039

theorem OMA.solution : type_of% @OMA.S_mo_75039.main := by
  refine ⟨?_, 4, 5, by decide⟩
  intro i k hi1 hi7 hk1 hk7 hmod
  have h : ∀ a b : Fin 7, 1 ≤ a.1 → 1 ≤ b.1 → (7 - a.1) * b.1 % 7 = 1 → a.1 + b.1 ≤ 9 := by
    decide
  exact h ⟨i, hi7⟩ ⟨k, hk7⟩ hi1 hk1 hmod
