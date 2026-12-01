import OMAStatements.S_mo_150688

theorem OMA.solution : type_of% @OMA.S_mo_150688.main := by
  intro n c
  exact ⟨0, fun _ _ => rfl, by simp⟩
