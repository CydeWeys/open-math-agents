import OMAStatements.S_mo_254235

open OMA.S_mo_254235

theorem OMA.solution : type_of% @OMA.S_mo_254235.main := by
  let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
    !![Real.cos t, Real.sin t; Real.sin t, -Real.cos t]
  let Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
    !![-Real.sin t, Real.cos t; Real.cos t, Real.sin t]
  refine ⟨X, Y, 2 * Real.pi, Real.two_pi_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y]
  · refine ⟨0, Real.pi, ?_⟩
    intro h
    have h00 := congrArg (fun p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ => p.1 0 0) h
    simp [X] at h00
    linarith
  · intro t i j
    have hX3 : X t ^ 3 - X t = 0 := by
      have hX2 : X t * X t = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [X, Matrix.mul_apply, Fin.sum_univ_two]
        · nlinarith [Real.cos_sq_add_sin_sq t]
        · ring
        · ring
        · nlinarith [Real.sin_sq_add_cos_sq t]
      calc X t ^ 3 - X t = (X t * X t) * X t - X t := by simp [pow_succ, mul_assoc]
        _ = 1 * X t - X t := by rw [hX2]
        _ = 0 := by simp
    rw [hX3, sub_zero]
    fin_cases i <;> fin_cases j <;> simp [X, Y]
    · exact ⟨Real.hasDerivAt_cos t, (Real.hasDerivAt_sin t).neg⟩
    · exact ⟨Real.hasDerivAt_sin t, Real.hasDerivAt_cos t⟩
    · exact ⟨Real.hasDerivAt_sin t, Real.hasDerivAt_cos t⟩
    · exact ⟨((Real.hasDerivAt_cos t).neg.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (neg_neg _),
        Real.hasDerivAt_sin t⟩
  · intro t ⟨hXd, hYd⟩
    have hs : Real.sin t = 0 := by
      have h := hXd (i := 0) (j := 1) (by decide)
      simpa [X] using h
    have hc : Real.cos t = 0 := by
      have h := hYd (i := 0) (j := 1) (by decide)
      simpa [Y] using h
    have h1 := Real.sin_sq_add_cos_sq t
    rw [hs, hc] at h1
    norm_num at h1
