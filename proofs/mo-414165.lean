import OMAStatements.S_mo_414165

open OMA.S_mo_414165

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414165.main) := by
  intro h
  have hp : IsPartition [1] := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp at hx
      omega
    · simp
  have heq := h [1] hp 3
  have hval : leftCoeff [1] 3 ≠ rightCoeff [1] 3 := by
    decide
  exact hval heq
