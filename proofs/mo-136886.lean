import OMAStatements.S_mo_136886

theorem OMA.solution : type_of% @OMA.S_mo_136886.main := by
  intro z a b
  refine ⟨fun h => ⟨fun p hp hpa => h p hp (dvd_mul_of_dvd_left hpa b),
    fun p hp hpb => h p hp (dvd_mul_of_dvd_right hpb a)⟩,
    fun ⟨ha, hb⟩ p hp hpab => (hp.dvd_mul.1 hpab).elim (ha p hp) (hb p hp)⟩
