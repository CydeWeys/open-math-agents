import OMAStatements.S_mo_124923

theorem OMA.solution : type_of% @OMA.S_mo_124923.main := by
  intro x hx
  have he0_x : OMA.S_mo_124923.e0 x = (1 - x)⁻¹ :=
    tsum_geometric_of_abs_lt_one hx
  have he0_zero : OMA.S_mo_124923.e0 0 = 1 := by
    simpa [OMA.S_mo_124923.e0] using tsum_geometric_of_abs_lt_one (by norm_num : |(0 : ℝ)| < 1)
  have hfun : (fun i : ℕ => OMA.S_mo_124923.e0 (x * (0 : ℝ) ^ i)) =
      fun i : ℕ => if i = 0 then (1 - x)⁻¹ else 1 := by
    ext i
    cases i with
    | zero => simp [he0_x]
    | succ k => simp [he0_zero]
  rw [hfun]
  exact hasProd_ite_eq 0 ((1 - x)⁻¹)
