import OMAStatements.S_mo_147431

theorem OMA.solution : type_of% @OMA.S_mo_147431.main := by
  rintro Q ⟨k, hk⟩ N
  refine ⟨(k : ℚ), 1, Finset.Icc 1 (N + 1), by simp, fun n hn => ?_⟩
  rw [Finset.mem_Icc] at hn
  exact ⟨hn.1, k, hk, by simp⟩
