import OMAStatements.S_mo_447614

private lemma normSq_mobius_le {a w : ℂ} {α : ℝ} (ha : 0 ≤ a.re) (hw : ‖w‖ ≤ 1) (hα : 0 ≤ α) :
    Complex.normSq (a * w + (α : ℂ) * (1 - w)) ≤
      Complex.normSq (a + (α : ℂ) * (1 - w)) := by
  have hw2 : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hid : Complex.normSq (a + (α : ℂ) * (1 - w)) -
      Complex.normSq (a * w + (α : ℂ) * (1 - w)) =
      Complex.normSq a * (1 - Complex.normSq w) + 2 * α * Complex.normSq (1 - w) * a.re := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h1 : 0 ≤ Complex.normSq a * (1 - Complex.normSq w) :=
    mul_nonneg (Complex.normSq_nonneg a) (sub_nonneg.mpr hw2)
  have h2 : 0 ≤ 2 * α * Complex.normSq (1 - w) * a.re :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hα) (Complex.normSq_nonneg _)) ha
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_447614.main := by
  intro n f hf hfb K hK hK_sub ε hε
  have hr_ex : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ K ⊆ Metric.closedBall 0 r := by
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀, hz₀_max⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
      have hz₀_lt : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hK_sub hz₀
      refine ⟨max (1 / 2) ‖z₀‖, by positivity, max_lt (by norm_num) hz₀_lt, fun z hz => ?_⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using le_max_of_le_right (hz₀_max hz)
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨1 / 2, by norm_num, by norm_num, Set.empty_subset _⟩
  obtain ⟨r, hr_pos, hr_lt, hKr⟩ := hr_ex
  have hBall_sub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) r ⊆ Metric.ball 0 1 := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hf_uc : UniformContinuousOn f (Metric.closedBall 0 r) :=
    (isCompact_closedBall 0 r).uniformContinuousOn_of_continuous (hf.continuousOn.mono hBall_sub)
  rw [Metric.uniformContinuousOn_iff] at hf_uc
  obtain ⟨η, hη_pos, hη⟩ := hf_uc (ε / 3) (by positivity)
  set t : ℝ := 1 - min (1 / 2) (η / 2)
  have ht_pos : 0 < t := by
    have : min (1 / 2) (η / 2) ≤ 1 / 2 := min_le_left _ _
    linarith
  have ht_lt : t < 1 := by
    have : 0 < min (1 / 2) (η / 2) := lt_min (by norm_num) (by positivity)
    linarith
  have ht_sub : 1 - t < η := by
    have : min (1 / 2) (η / 2) ≤ η / 2 := min_le_right _ _
    linarith
  set δ : ℝ := min (1 / 2) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt_eps : δ < ε / 3 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set α : ℝ := min ((1 - r) / 4) (ε * (1 - r) / 30)
  have hα_pos : 0 < α := lt_min (by linarith) (by positivity)
  have hα_le1 : 2 * α ≤ (1 - r) / 2 := by
    have : α ≤ (1 - r) / 4 := min_le_left _ _
    linarith
  have hα_lt_eps : 4 * α / ((1 - r) / 2) < ε / 3 := by
    have h1 : α ≤ ε * (1 - r) / 30 := min_le_right _ _
    have h1r : 0 < 1 - r := by linarith
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  let coord0 : EuclideanSpace ℂ (Fin (n + 2)) →L[ℂ] ℂ := PiLp.proj 2 (fun _ => ℂ) 0
  let u : EuclideanSpace ℂ (Fin (n + 2)) → ℂ :=
    fun z => ((1 - δ : ℝ) : ℂ) * f ((t : ℂ) • z)
  let N : EuclideanSpace ℂ (Fin (n + 2)) → ℂ :=
    fun z => (1 - coord0 z) * u z + (α : ℂ) * (1 - u z)
  let D : EuclideanSpace ℂ (Fin (n + 2)) → ℂ :=
    fun z => (1 - coord0 z) + (α : ℂ) * (1 - u z)
  let g : EuclideanSpace ℂ (Fin (n + 2)) → ℂ := fun z => N z / D z
  have htz_ball : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1,
      (t : ℂ) • z ∈ Metric.ball 0 1 := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    simp only [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le]
    nlinarith
  have hft_le : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1,
      ‖f ((t : ℂ) • z)‖ ≤ 1 := fun z hz => hfb _ (htz_ball z hz)
  have hu_le : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1,
      ‖u z‖ ≤ 1 - δ := by
    intro z hz
    simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - δ)]
    nlinarith [hft_le z hz]
  have hcoord0_le : ∀ z : EuclideanSpace ℂ (Fin (n + 2)), ‖coord0 z‖ ≤ ‖z‖ :=
    fun z => PiLp.norm_apply_le z 0
  have hD_re : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1,
      α * δ ≤ (D z).re := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hre1 : (coord0 z).re ≤ 1 :=
      le_trans (Complex.re_le_norm _) (le_trans (hcoord0_le z) hz1)
    have hre2 : (u z).re ≤ 1 - δ :=
      le_trans (Complex.re_le_norm _) (hu_le z hz)
    simp only [D, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hD_ne : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1, D z ≠ 0 := by
    intro z hz h0
    have hre := hD_re z hz
    rw [h0, Complex.zero_re] at hre
    linarith [mul_pos hα_pos hδ_pos]
  have h_scale_an : AnalyticOnNhd ℂ (fun z : EuclideanSpace ℂ (Fin (n + 2)) => (t : ℂ) • z)
      Set.univ := fun z _ => ((t : ℂ) • ContinuousLinearMap.id ℂ _).analyticAt z
  have hu_an : AnalyticOnNhd ℂ u (Metric.closedBall 0 1) := by
    intro z hz
    exact analyticAt_const.mul ((hf _ (htz_ball z hz)).comp (h_scale_an z (Set.mem_univ z)))
  have hcoord0_an : AnalyticOnNhd ℂ coord0 Set.univ :=
    fun z _ => coord0.analyticAt z
  have hN_an : AnalyticOnNhd ℂ N (Metric.closedBall 0 1) := by
    intro z hz
    exact ((analyticAt_const.sub (hcoord0_an z (Set.mem_univ z))).mul (hu_an z hz)).add
      (analyticAt_const.mul (analyticAt_const.sub (hu_an z hz)))
  have hD_an : AnalyticOnNhd ℂ D (Metric.closedBall 0 1) := by
    intro z hz
    exact (analyticAt_const.sub (hcoord0_an z (Set.mem_univ z))).add
      (analyticAt_const.mul (analyticAt_const.sub (hu_an z hz)))
  have hg_an_closed : AnalyticOnNhd ℂ g (Metric.closedBall 0 1) :=
    fun z hz => (hN_an z hz).div (hD_an z hz) (hD_ne z hz)
  have hg_an_ball : AnalyticOnNhd ℂ g (Metric.ball 0 1) :=
    hg_an_closed.mono Metric.ball_subset_closedBall
  have hg_fderiv_cont : ContinuousOn (fun z => ‖fderiv ℂ g z‖₊) (Metric.closedBall 0 1) :=
    (hg_an_closed.fderiv.continuousOn).nnnorm
  obtain ⟨z_max, _, hz_max⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hg_fderiv_cont
  let L : NNReal := ‖fderiv ℂ g z_max‖₊
  have hg_lip : LipschitzOnWith L g (Metric.closedBall 0 1) :=
    (convex_closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hg_an_closed z hz).differentiableAt)
      (fun z hz => hz_max hz)
  have hg_bound : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1, ‖g z‖ ≤ 1 := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have ha : 0 ≤ (1 - coord0 z).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith [Complex.re_le_norm (coord0 z), hcoord0_le z]
    have hw : ‖u z‖ ≤ 1 := le_trans (hu_le z hz) (by linarith)
    have hns := normSq_mobius_le ha hw hα_pos.le
    change Complex.normSq (N z) ≤ Complex.normSq (D z) at hns
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hns
    have hND : ‖N z‖ ≤ ‖D z‖ := by
      nlinarith [norm_nonneg (N z), norm_nonneg (D z)]
    have hD_pos : 0 < ‖D z‖ := norm_pos_iff.mpr (hD_ne z hz)
    rw [show g z = N z / D z from rfl, norm_div]
    exact (div_le_one hD_pos).mpr hND
  have hg_one : g (PiLp.single 2 0 1) = 1 := by
    have he1_norm : ‖(PiLp.single 2 0 (1 : ℂ) : EuclideanSpace ℂ (Fin (n + 2)))‖ = 1 := by
      simp [PiLp.norm_single]
    have he1_mem : (PiLp.single 2 0 (1 : ℂ) : EuclideanSpace ℂ (Fin (n + 2))) ∈
        Metric.closedBall 0 1 := by
      simp [Metric.mem_closedBall, dist_zero_right, he1_norm]
    have hc0 : coord0 (PiLp.single 2 0 (1 : ℂ) : EuclideanSpace ℂ (Fin (n + 2))) = 1 := by
      change (PiLp.single 2 0 (1 : ℂ) : EuclideanSpace ℂ (Fin (n + 2))).ofLp 0 = 1
      simp
    have hND_eq : N (PiLp.single 2 0 1) = D (PiLp.single 2 0 1) := by
      simp only [N, D, hc0, sub_self, zero_mul, zero_add]
    exact show N (PiLp.single 2 0 1) / D (PiLp.single 2 0 1) = 1 by
      rw [hND_eq, div_self (hD_ne _ he1_mem)]
  have hg_close : ∀ z ∈ K, ‖g z - f z‖ < ε := by
    intro z hz
    have hzr : z ∈ Metric.closedBall 0 r := hKr hz
    have hzr_norm : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hzr
    have hz1 : z ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n + 2))) 1 := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      linarith
    have htz_mem : (t : ℂ) • z ∈ Metric.closedBall 0 r := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le]
      nlinarith
    have htz_dist : dist ((t : ℂ) • z) z < η := by
      rw [dist_eq_norm]
      have hsub : (t : ℂ) • z - z = ((t - 1 : ℝ) : ℂ) • z := by
        simp only [Complex.ofReal_sub, Complex.ofReal_one]
        module
      rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonpos (by linarith)]
      nlinarith
    have hft_close : ‖f ((t : ℂ) • z) - f z‖ < ε / 3 := by
      simpa [dist_eq_norm] using hη ((t : ℂ) • z) htz_mem z hzr htz_dist
    have hu_close : ‖u z - f z‖ < 2 * ε / 3 := by
      have h1 : u z - f ((t : ℂ) • z) = (-(δ : ℂ)) * f ((t : ℂ) • z) := by
        simp only [u, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      have h2 : ‖u z - f ((t : ℂ) • z)‖ ≤ δ := by
        rw [h1, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        nlinarith [hft_le z hz1]
      calc ‖u z - f z‖
          = ‖(u z - f ((t : ℂ) • z)) + (f ((t : ℂ) • z) - f z)‖ := by ring_nf
        _ ≤ ‖u z - f ((t : ℂ) • z)‖ + ‖f ((t : ℂ) • z) - f z‖ := norm_add_le _ _
        _ < δ + ε / 3 := add_lt_add_of_le_of_lt h2 hft_close
        _ < 2 * ε / 3 := by linarith
    have h1u_le : ‖1 - u z‖ ≤ 2 := by
      calc ‖1 - u z‖ ≤ ‖(1 : ℂ)‖ + ‖u z‖ := norm_sub_le _ _
        _ ≤ 1 + (1 - δ) := by simpa using hu_le z hz1
        _ ≤ 2 := by linarith
    have hD_lower : (1 - r) / 2 ≤ ‖D z‖ := by
      have h1c : 1 - r ≤ ‖1 - coord0 z‖ := by
        have htri : 1 - ‖coord0 z‖ ≤ ‖1 - coord0 z‖ := by
          simpa using norm_sub_norm_le (1 : ℂ) (coord0 z)
        linarith [hcoord0_le z]
      have h2c : ‖(α : ℂ) * (1 - u z)‖ ≤ 2 * α := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
        nlinarith
      have htri2 : ‖1 - coord0 z‖ - ‖(α : ℂ) * (1 - u z)‖ ≤ ‖D z‖ := by
        have := norm_add_le (D z) (-((α : ℂ) * (1 - u z)))
        simp only [D, add_neg_cancel_right, norm_neg] at this
        linarith
      linarith
    have hgu_diff : g z - u z = (α : ℂ) * (1 - u z) ^ 2 / D z := by
      have hD0 := hD_ne z hz1
      calc g z - u z
          = N z / D z - u z * D z / D z := by rw [mul_div_cancel_right₀ _ hD0]
        _ = (N z - u z * D z) / D z := (sub_div _ _ _).symm
        _ = (α : ℂ) * (1 - u z) ^ 2 / D z := by
          rw [show N z - u z * D z = (α : ℂ) * (1 - u z) ^ 2 by simp only [N, D]; ring]
    have hgu_close : ‖g z - u z‖ < ε / 3 := by
      rw [hgu_diff, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
      have hsq : ‖1 - u z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - u z)]
      have hnum : α * ‖1 - u z‖ ^ 2 ≤ 4 * α := by nlinarith
      have hD_pos : 0 < (1 - r) / 2 := by linarith
      calc α * ‖1 - u z‖ ^ 2 / ‖D z‖
          ≤ 4 * α / ‖D z‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
        _ ≤ 4 * α / ((1 - r) / 2) := div_le_div_of_nonneg_left (by positivity) hD_pos hD_lower
        _ < ε / 3 := hα_lt_eps
    calc ‖g z - f z‖
        = ‖(g z - u z) + (u z - f z)‖ := by ring_nf
      _ ≤ ‖g z - u z‖ + ‖u z - f z‖ := norm_add_le _ _
      _ < ε / 3 + 2 * ε / 3 := add_lt_add hgu_close hu_close
      _ = ε := by ring
  exact ⟨g, L, hg_an_ball, hg_lip, hg_bound, hg_one, hg_close⟩
