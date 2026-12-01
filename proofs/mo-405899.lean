import OMAStatements.S_mo_405899

theorem OMA.solution : type_of% @OMA.S_mo_405899.main := by
  have h4 : Complex.Gamma ((3 : ℂ) + 1) = 6 := by
    simpa [Nat.factorial] using Complex.Gamma_nat_eq_factorial 3
  rw [h4, Complex.Gamma_one, div_one]
  norm_num
