import OMAStatements.S_mo_168474

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨fun j => if j.1 = 0 then 1 else if j.1 = 1 then -1 else 0, ?_, ?_, ?_⟩
  · intro hv
    have h0 := congr_fun hv 0
    simp at h0
  · intro i
    rcases eq_or_ne i.1 0 with h0 | h0
    · simp [h0]
    · rcases eq_or_ne i.1 1 with h1 | h1
      · simp [h1]
      · simp [h0, h1]
  · intro _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp
