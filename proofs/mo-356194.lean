import OMAStatements.S_mo_356194

open OMA.S_mo_356194

theorem OMA.solution : type_of% @OMA.S_mo_356194.main := by
  intro R _
  constructor
  · rintro ⟨m⟩
    let : Module R ℤ := m
    refine ⟨{
      toFun := fun r => r • (1 : ℤ)
      map_one' := one_smul R (1 : ℤ)
      map_mul' := fun r s => by
        rw [mul_smul]
        let hhom : ℤ →+ ℤ :=
          { toFun := fun z => r • z
            map_zero' := smul_zero r
            map_add' := fun a b => smul_add r a b }
        calc
          r • (s • (1 : ℤ)) = hhom ((s • (1 : ℤ)) • (1 : ℤ)) := by
            change r • (s • (1 : ℤ)) = r • ((s • (1 : ℤ)) • (1 : ℤ))
            simp
          _ = (s • (1 : ℤ)) • hhom (1 : ℤ) := hhom.map_zsmul (s • (1 : ℤ)) (1 : ℤ)
          _ = (r • (1 : ℤ)) * (s • (1 : ℤ)) := by
            change (s • (1 : ℤ)) • (r • (1 : ℤ)) = (r • (1 : ℤ)) * (s • (1 : ℤ))
            simp [mul_comm]
      map_zero' := zero_smul R (1 : ℤ)
      map_add' := fun r s => add_smul r s (1 : ℤ)
    }⟩
  · rintro ⟨f⟩
    exact ⟨Module.compHom ℤ f⟩
