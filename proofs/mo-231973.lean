import OMAStatements.S_mo_231973

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_231973.main := by
  intro k l Q B hQTQ hQdet
  let M : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℝ :=
    fromBlocks ((Q.transpose.submatrix Sum.inl id) * B) 0
      ((Q.transpose.submatrix Sum.inr id) * B) 1
  have hprod : Q.transpose * fromCols B (Q.submatrix id Sum.inr) = M := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [M, mul_apply, fromCols_apply_inl, fromBlocks_apply₁₁]
    · have h := congr_fun (congr_fun hQTQ (Sum.inl i)) (Sum.inr j)
      simpa [M, mul_apply, fromCols_apply_inr, fromBlocks_apply₁₂] using h
    · simp [M, mul_apply, fromCols_apply_inl, fromBlocks_apply₂₁]
    · have h := congr_fun (congr_fun hQTQ (Sum.inr i)) (Sum.inr j)
      simpa [M, mul_apply, fromCols_apply_inr, fromBlocks_apply₂₂, one_apply] using h
  have hdet := congrArg det hprod
  rw [det_mul, det_transpose, hQdet, one_mul] at hdet
  rw [hdet]
  simp [M, det_fromBlocks_zero₁₂, det_one]
