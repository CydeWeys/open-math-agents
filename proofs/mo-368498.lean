import OMAStatements.S_mo_368498

theorem OMA.solution : type_of% @OMA.S_mo_368498.main := by
  refine ⟨by decide, fun htu => ?_⟩
  have hmem := htu 3 ![3, 4, 5] id (by decide) Function.injective_id
  have hdet : (OMA.S_mo_368498.inc.submatrix ![3, 4, 5] id).det = -2 := by
    rw [Matrix.det_fin_three]
    decide
  rw [hdet] at hmem
  rcases hmem with ⟨s, hs⟩
  cases s <;> simp at hs
