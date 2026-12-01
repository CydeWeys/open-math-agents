import OMAStatements.S_mo_351734

theorem OMA.solution : type_of% @OMA.S_mo_351734.main := by
  intro F E _ _ _ _ α
  have hint : IsIntegral F α := IsIntegral.of_finite F α
  let K := IntermediateField.adjoin F ({α} : Set E)
  have hfin : (minpoly F α).natDegree = Module.finrank F K :=
    (IntermediateField.adjoin.finrank hint).symm
  have hmul : Module.finrank F K * Module.finrank K E = Module.finrank F E :=
    Module.finrank_mul_finrank F K E
  have hdvd : (minpoly F α).natDegree ∣ Module.finrank F E :=
    ⟨Module.finrank K E, by rw [hfin, hmul]⟩
  exact ⟨Nat.le_of_dvd Module.finrank_pos hdvd, hdvd⟩
