import OMAStatements.S_mo_378415

theorem OMA.solution : type_of% @OMA.S_mo_378415.main := by
  refine ⟨by norm_num, fun n hn hlt => ?_⟩
  interval_cases n <;> decide
