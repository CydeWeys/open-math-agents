import OMAStatements.S_mo_411906

theorem OMA.solution : type_of% @OMA.S_mo_411906.main := by
  let B : Matrix (Fin 2) (Fin 3) ℂ :=
    Matrix.vecMulVec (Pi.single (0 : Fin 2) (1 : ℂ)) (Pi.single (0 : Fin 3) (1 : ℂ))
  have hrank_le : B.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  let L : Matrix (Fin 1) (Fin 2) ℂ := Matrix.replicateRow (Fin 1) (Pi.single (0 : Fin 2) (1 : ℂ))
  let R : Matrix (Fin 3) (Fin 1) ℂ := Matrix.replicateCol (Fin 1) (Pi.single (0 : Fin 3) (1 : ℂ))
  have hLBR : L * B * R = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [L, B, R, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  have hrank_ge : 1 ≤ B.rank := by
    calc 1 = Fintype.card (Fin 1) := (Fintype.card_fin 1).symm
      _ = (1 : Matrix (Fin 1) (Fin 1) ℂ).rank := Matrix.rank_one.symm
      _ = (L * B * R).rank := by rw [hLBR]
      _ ≤ (L * B).rank := Matrix.rank_mul_le_left _ _
      _ ≤ B.rank := Matrix.rank_mul_le_right _ _
  have hrank : B.rank = 1 := Nat.le_antisymm hrank_le hrank_ge
  have hcone : B ∈ OMA.S_mo_411906.cone := ⟨B, 1, hrank, (one_smul ℂ B).symm⟩
  have hnprop : B ∉ OMA.S_mo_411906.proposed := by
    simp [OMA.S_mo_411906.proposed, B, Matrix.vecMulVec_apply]
  intro heq
  rw [heq] at hnprop
  exact hnprop hcone
