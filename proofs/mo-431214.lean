import OMAStatements.S_mo_431214

theorem OMA.solution : type_of% @OMA.S_mo_431214.main := by
  intro a b c l u
  let F : ℝ → ℝ := fun x => a * x ^ 3 / 3 + b * x ^ 2 / 2 + c * x
  have hderiv : ∀ x ∈ Set.uIcc l u, HasDerivAt F (a * x ^ 2 + b * x + c) x := by
    intro x _
    have h1 := ((hasDerivAt_pow 3 x).const_mul a).div_const 3
    have h2 := ((hasDerivAt_pow 2 x).const_mul b).div_const 2
    have h3 := (hasDerivAt_id x).const_mul c
    exact ((h1.add h2).add h3).congr_deriv (by simp; ring)
  have hint : IntervalIntegrable (fun x : ℝ => a * x ^ 2 + b * x + c) MeasureTheory.volume l u :=
    (Continuous.intervalIntegrable (by fun_prop) l u)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  ring
