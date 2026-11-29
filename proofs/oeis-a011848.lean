import OMAStatements.S_oeis_a011848

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a011848.main) := fun h =>
  absurd h.1.1 (by decide)
