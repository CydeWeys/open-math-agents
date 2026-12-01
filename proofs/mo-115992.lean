import OMAStatements.S_mo_115992

open OMA.S_mo_115992

theorem OMA.solution : type_of% @OMA.S_mo_115992.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun s : ℝ => s ^ 2 - s) (2 * t - 1) t := by
      intro t _
      have hd : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact hd.sub (hasDerivAt_id t)
    have hint : IntervalIntegrable (fun t : ℝ => 2 * t - 1) MeasureTheory.volume 0 x :=
      Continuous.intervalIntegrable (by fun_prop) 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  · intro x hx0 hx1
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x - 1 / 2)]
