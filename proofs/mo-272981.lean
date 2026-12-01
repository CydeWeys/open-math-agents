import OMAStatements.S_mo_272981

open OMA.S_mo_272981

theorem OMA.solution : type_of% @OMA.S_mo_272981.main := by
  intro n r a
  rw [Matrix.diagonal_mul_diagonal, Matrix.exp_diagonal]
  congr 1
  ext i
  change NormedSpace.exp (fun i => r i * a i) i = Real.exp (a i) ^ r i
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm (a i) (r i)]
  have hexp : NormedSpace.exp (fun i => r i * a i) i = NormedSpace.exp (r i * a i) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    have hsum : Summable (fun k : ℕ => (↑k.factorial : ℝ)⁻¹ • (fun i => r i * a i) ^ k) :=
      NormedSpace.expSeries_summable' (fun i => r i * a i)
    dsimp only
    rw [tsum_apply hsum]
    simp [NormedSpace.exp_eq_tsum ℝ]
  rw [hexp, Real.exp_eq_exp_ℝ]
