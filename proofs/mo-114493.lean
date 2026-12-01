import OMAStatements.S_mo_114493

open OMA.S_mo_114493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114493.main) := by
  intro hmain
  let f : Fin 1 → (Fin 2 → ℂ) → ℂ := fun _ z => z 0 - 1
  have hBdd : ∀ i : Fin 1, BddHol (f i) := by
    intro _
    refine ⟨?_, 2, fun z hz => ?_⟩
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).differentiable.sub
        (differentiable_const 1)).differentiableOn
    · rw [Metric.mem_ball, dist_zero_right] at hz
      have hz0 : ‖z 0‖ < 1 := (norm_le_pi_norm z 0).trans_lt hz
      calc ‖z 0 - 1‖ ≤ ‖z 0‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 := by norm_num; linarith
  have hNoZero : ∀ z ∈ Metric.ball (0 : Fin 2 → ℂ) 1, ∃ i : Fin 1, f i z ≠ 0 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz0 : ‖z 0‖ < 1 := (norm_le_pi_norm z 0).trans_lt hz
    refine ⟨0, ?_⟩
    intro h0
    have heq : z 0 = 1 := sub_eq_zero.1 h0
    rw [heq, norm_one] at hz0
    linarith
  obtain ⟨g, hgBdd, hgSum⟩ := hmain 2 (le_refl 2) 1 f hBdd hNoZero
  obtain ⟨_, M, hM⟩ := hgBdd 0
  let ε : ℝ := 1 / (max M 1 + 2)
  have hεpos : 0 < ε := by positivity
  have hεlt : ε < 1 := by
    dsimp [ε]
    rw [div_lt_one (by positivity)]
    linarith [le_max_right M 1]
  let r : ℝ := 1 - ε
  let z : Fin 2 → ℂ := fun _ => (r : ℂ)
  have hzball : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖z‖ ≤ r := by
      rw [pi_norm_le_iff_of_nonneg (by dsimp [r]; linarith)]
      intro i
      dsimp [z]
      rw [Complex.norm_real, Real.norm_of_nonneg (by dsimp [r]; linarith)]
    dsimp [r] at hle ⊢
    linarith
  have hsum := hgSum z hzball
  simp only [Fin.sum_univ_one, f] at hsum
  have hnorm := congrArg norm hsum
  rw [norm_mul, norm_one] at hnorm
  have hzr : ‖z 0 - 1‖ = ε := by
    dsimp [z, r]
    have : ((1 - ε : ℝ) : ℂ) - 1 = ((-ε : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, norm_neg, Real.norm_of_nonneg hεpos.le]
  rw [hzr] at hnorm
  have hgnorm : ‖g 0 z‖ = max M 1 + 2 := by
    have hmul : ε * ‖g 0 z‖ = 1 := hnorm
    have heps : ε = (max M 1 + 2)⁻¹ := by simp [ε]
    rw [heps] at hmul
    have hpos : (0 : ℝ) < max M 1 + 2 := by positivity
    calc ‖g 0 z‖ = (max M 1 + 2) * ((max M 1 + 2)⁻¹ * ‖g 0 z‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ = max M 1 + 2 := by rw [hmul, mul_one]
  have hle := hM z hzball
  linarith [le_max_left M 1]
