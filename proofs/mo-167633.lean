import OMAStatements.S_mo_167633

namespace OMA.Proof_mo_167633

open MeasureTheory Metric Real
open OMA.S_mo_167633

abbrev Plane := EuclideanSpace ℝ (Fin 3)

private lemma sin_ge_half_of_Icc {t : ℝ} (ht1 : Real.pi / 4 ≤ t) (ht2 : t ≤ 3 * Real.pi / 4) :
    1 / 2 ≤ Real.sin t := by
  have hpi4 : √2 / 2 ≤ Real.sin t := by
    by_cases h : t ≤ Real.pi / 2
    · rw [← Real.sin_pi_div_four]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], h⟩ ht1
    · push Not at h
      rw [← Real.sin_pi_sub, ← Real.sin_pi_div_four]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  have hsqrt2 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma sin_shift_ge_half {t : ℝ} {k : ℕ}
    (h1 : 2 * (k : ℝ) * Real.pi + 9 / 10 ≤ t)
    (h2 : t ≤ 2 * (k : ℝ) * Real.pi + 21 / 10) :
    1 / 2 ≤ Real.sin t := by
  have hper : Real.sin t = Real.sin (t + ((-k : ℤ) : ℝ) * (2 * Real.pi)) := by
    rw [Real.sin_add_int_mul_two_pi]
  rw [hper]
  apply sin_ge_half_of_Icc
  · have := Real.pi_lt_d2
    push_cast
    linarith
  · have := Real.pi_gt_d2
    push_cast
    linarith

private lemma volume_ball_three (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ 3 * (√Real.pi ^ 3 / Real.Gamma (3 / 2 + 1))) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hr 3, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  norm_num

private lemma volume_closedBall_three (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (r ^ 3 * (√Real.pi ^ 3 / Real.Gamma (3 / 2 + 1))) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin]
  rw [← ENNReal.ofReal_pow hr 3, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  norm_num

private lemma shell_vol_ge {r1 r2 lam c3 : ℝ}
    (hc3_eq : c3 = √Real.pi ^ 3 / Real.Gamma (3 / 2 + 1)) (hc3 : 0 < c3) (hlam : 0 < lam)
    (hr1 : 1 / 4 ≤ r1) (hr12 : r1 < r2) (hdiff_eq : r2 - r1 = 1 / lam) :
    ENNReal.ofReal (c3 * (3 / (16 * lam))) ≤
      volume (Metric.closedBall (0 : Plane) r2 \ Metric.ball 0 r1) := by
  have hr1_nonneg : 0 ≤ r1 := by linarith
  have hr2_nonneg : 0 ≤ r2 := by linarith
  have hsub_ball : Metric.ball (0 : Plane) r1 ⊆ Metric.closedBall 0 r2 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr12.le)
  have hdiff : volume (Metric.closedBall (0 : Plane) r2 \ Metric.ball 0 r1) =
      volume (Metric.closedBall (0 : Plane) r2) - volume (Metric.ball (0 : Plane) r1) :=
    measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne
  rw [hdiff, volume_closedBall_three 0 hr2_nonneg, volume_ball_three 0 hr1_nonneg, ← hc3_eq,
    ← ENNReal.ofReal_sub _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hdiff_pow : r2 ^ 3 - r1 ^ 3 = (r2 - r1) * (r2 ^ 2 + r2 * r1 + r1 ^ 2) := by ring
  have hpoly : 3 / 16 ≤ r2 ^ 2 + r2 * r1 + r1 ^ 2 := by nlinarith
  have hprod : 3 / (16 * lam) ≤ r2 ^ 3 - r1 ^ 3 := by
    rw [hdiff_pow, hdiff_eq]
    calc
      3 / (16 * lam) = (1 / lam) * (3 / 16) := by ring
      _ ≤ (1 / lam) * (r2 ^ 2 + r2 * r1 + r1 ^ 2) := mul_le_mul_of_nonneg_left hpoly (by positivity)
  calc
    c3 * (3 / (16 * lam)) ≤ c3 * (r2 ^ 3 - r1 ^ 3) := mul_le_mul_of_nonneg_left hprod hc3.le
    _ = r2 ^ 3 * c3 - r1 ^ 3 * c3 := by ring

private lemma T_point_lower
    (φ : Plane → ℂ) (hφ_one : ∀ x, ‖x‖ < 1 → φ x = 1)
    (N : ℕ) (lam v0 rBall : ℝ) (hlam_pos : 0 < lam)
    (a b : ℕ → ℝ) (ha_ge : ∀ k ∈ Finset.Ico N (2 * N), 1 / 4 ≤ a k)
    (hb_lt : ∀ k ∈ Finset.Ico N (2 * N), b k < 1 / 2)
    (ha_def : ∀ k, lam * a k = 2 * (k : ℝ) * Real.pi + 1)
    (hb_def : ∀ k, lam * b k = 2 * (k : ℝ) * Real.pi + 2)
    (S : Set Plane)
    (hS_def : S = ⋃ k ∈ Finset.Ico N (2 * N), Metric.closedBall 0 (b k) \ Metric.ball 0 (a k))
    (hS_meas : MeasurableSet S) (hS_lt_top : volume S ≠ ⊤)
    (hv0_le : v0 ≤ volume.real S)
    (hrBall_le : rBall ≤ 1 / 100) (hrBall_mul : lam * rBall = 1 / 10)
    (x : Plane) (hx : ‖x‖ < rBall) :
    (1 / 2) * v0 ≤ ‖T φ lam (S.indicator (fun _ => 1)) x‖ := by
  let Kx : Plane → ℝ := S.indicator (fun y => Real.sin (lam * ‖x - y‖) / ‖x - y‖)
  have hKx_eq : ∀ y, ((Real.sin (lam * ‖x - y‖) / ‖x - y‖ : ℝ) : ℂ) * φ (x - y) *
      S.indicator (fun _ => (1 : ℂ)) y = (Kx y : ℂ) := by
    intro y
    by_cases hy : y ∈ S
    · have hy' : y ∈ ⋃ k ∈ Finset.Ico N (2 * N), Metric.closedBall 0 (b k) \ Metric.ball 0 (a k) :=
        hS_def ▸ hy
      simp only [Set.mem_iUnion, exists_prop] at hy'
      rcases hy' with ⟨k, hk, hyk⟩
      have hyb : ‖y‖ ≤ b k := by simpa [Metric.mem_closedBall, dist_zero_right] using hyk.1
      have hxy_lt1 : ‖x - y‖ < 1 := by
        calc
          ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
          _ < rBall + b k := add_lt_add_of_lt_of_le hx hyb
          _ ≤ 1 / 100 + 1 / 2 := add_le_add hrBall_le (hb_lt k hk).le
          _ < 1 := by norm_num
      rw [Set.indicator_of_mem hy, hφ_one (x - y) hxy_lt1]
      simp [Kx, hy]
    · rw [Set.indicator_of_notMem hy]
      simp [Kx, hy]
  have hT_eq : T φ lam (S.indicator (fun _ => 1)) x = ((∫ y, Kx y : ℝ) : ℂ) := by
    simp only [T]
    conv_lhs =>
      arg 2; ext y
      rw [hKx_eq y]
    exact integral_ofReal
  have hKx_ge : ∀ y ∈ S, (1 / 2 : ℝ) ≤ Kx y := by
    intro y hy
    dsimp [Kx]
    rw [Set.indicator_of_mem hy]
    have hy' : y ∈ ⋃ k ∈ Finset.Ico N (2 * N), Metric.closedBall 0 (b k) \ Metric.ball 0 (a k) :=
      hS_def ▸ hy
    simp only [Set.mem_iUnion, exists_prop] at hy'
    rcases hy' with ⟨k, hk, hyk⟩
    have hya : a k ≤ ‖y‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hyk.2)
    have hyb : ‖y‖ ≤ b k := by simpa [Metric.mem_closedBall, dist_zero_right] using hyk.1
    have hnorm_diff : |‖x - y‖ - ‖y‖| ≤ ‖x‖ := by
      rw [abs_sub_le_iff]
      constructor
      · linarith [norm_sub_le x y]
      · have h_add : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - x) x
        rw [norm_sub_rev x y]
        linarith
    have hlam_diff : |lam * ‖x - y‖ - lam * ‖y‖| ≤ 1 / 10 := by
      calc
        |lam * ‖x - y‖ - lam * ‖y‖| = lam * |‖x - y‖ - ‖y‖| := by
          rw [← mul_sub, abs_mul, abs_of_pos hlam_pos]
        _ ≤ lam * ‖x‖ := mul_le_mul_of_nonneg_left hnorm_diff hlam_pos.le
        _ ≤ lam * rBall := mul_le_mul_of_nonneg_left hx.le hlam_pos.le
        _ = 1 / 10 := hrBall_mul
    have hya_lam : 2 * (k : ℝ) * Real.pi + 1 ≤ lam * ‖y‖ := by
      linarith [mul_le_mul_of_nonneg_left hya hlam_pos.le, ha_def k]
    have hyb_lam : lam * ‖y‖ ≤ 2 * (k : ℝ) * Real.pi + 2 := by
      linarith [mul_le_mul_of_nonneg_left hyb hlam_pos.le, hb_def k]
    have hsin : 1 / 2 ≤ Real.sin (lam * ‖x - y‖) := by
      apply sin_shift_ge_half (k := k)
      · linarith [(abs_sub_le_iff.mp hlam_diff).2]
      · linarith [(abs_sub_le_iff.mp hlam_diff).1]
    have hxy_pos : 0 < ‖x - y‖ := by
      have h14 : 1 / 4 ≤ ‖y‖ := (ha_ge k hk).trans hya
      linarith [(abs_sub_le_iff.mp hnorm_diff).2]
    have hxy_le1 : ‖x - y‖ ≤ 1 := by
      have h12 : ‖y‖ ≤ 1 / 2 := hyb.trans (hb_lt k hk).le
      linarith [(abs_sub_le_iff.mp hnorm_diff).1]
    rw [le_div_iff₀ hxy_pos]
    nlinarith
  have hKx_meas : AEStronglyMeasurable Kx volume := by
    refine Measurable.aestronglyMeasurable ?_
    dsimp [Kx]
    refine Measurable.indicator ?_ hS_meas
    refine Measurable.div ?_ (continuous_norm.comp (continuous_const.sub continuous_id)).measurable
    exact Real.continuous_sin.measurable.comp
      (measurable_const.mul (continuous_norm.comp (continuous_const.sub continuous_id)).measurable)
  have hKx_intOn : IntegrableOn Kx S volume := by
    refine IntegrableOn.of_bound hS_lt_top.lt_top hKx_meas.restrict 10 ?_
    filter_upwards [ae_restrict_mem hS_meas] with y hy
    have hy' : y ∈ ⋃ k ∈ Finset.Ico N (2 * N), Metric.closedBall 0 (b k) \ Metric.ball 0 (a k) :=
      hS_def ▸ hy
    simp only [Set.mem_iUnion, exists_prop] at hy'
    rcases hy' with ⟨k, hk, hyk⟩
    have hya : 1 / 4 ≤ ‖y‖ :=
      (ha_ge k hk).trans (not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hyk.2))
    have hxy_ge : 1 / 10 ≤ ‖x - y‖ := by
      have h_add : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
        simpa [sub_add_cancel] using norm_add_le (y - x) x
      rw [norm_sub_rev x y]
      linarith
    dsimp [Kx]
    rw [Set.indicator_of_mem hy, abs_div, abs_of_pos (by linarith : 0 < ‖x - y‖)]
    calc
      |Real.sin (lam * ‖x - y‖)| / ‖x - y‖ ≤ 1 / (1 / 10) :=
        div_le_div₀ (by positivity) (Real.abs_sin_le_one _) (by norm_num) hxy_ge
      _ = 10 := by norm_num
  have hS_int : (1 / 2) * volume.real S ≤ ∫ y, Kx y := by
    have h_eq : ∫ y, Kx y = ∫ y in S, Kx y := by
      rw [← integral_indicator hS_meas]
      congr 1; ext y
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy]; dsimp [Kx]; rw [Set.indicator_of_notMem hy]
    rw [h_eq]
    have hconst_int : IntegrableOn (fun _ : Plane => (1 / 2 : ℝ)) S volume :=
      integrableOn_const (hs := hS_lt_top)
    have hmono := setIntegral_mono_on hconst_int hKx_intOn hS_meas hKx_ge
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
  rw [hT_eq, Complex.norm_real, Real.norm_eq_abs]
  calc
    (1 / 2) * v0 ≤ (1 / 2) * volume.real S := by linarith
    _ ≤ ∫ y, Kx y := hS_int
    _ ≤ |∫ y, Kx y| := le_abs_self _

private lemma eLpNorm_lower (φ : Plane → ℂ) (f : Plane → ℂ)
    (lam v0 rBall c3 cLHS : ℝ)
    (hlam_pos : 0 < lam) (hv0_pos : 0 < v0) (hc3_pos : 0 < c3)
    (hrBall_pos : 0 < rBall) (hrBall_eq : rBall = 1 / (10 * lam))
    (hc3_eq : c3 = √Real.pi ^ 3 / Real.Gamma (3 / 2 + 1))
    (hcLHS_eq : cLHS = (1 / 4) * v0 ^ 2 * √(c3 * (1 / 10) ^ 3))
    (hT_point : ∀ x ∈ Metric.ball (0 : Plane) rBall, (1 / 2) * v0 ≤ ‖T φ lam f x‖) :
    ENNReal.ofReal (cLHS * lam ^ (-3 / 2 : ℝ)) ≤
      eLpNorm (fun x => T φ lam f x * T φ lam f x) 2 volume := by
  let ind : Plane → ℝ := (Metric.ball 0 rBall).indicator (fun _ => (1 / 4) * v0 ^ 2)
  have hmono_pt : ∀ x, ‖ind x‖ ≤ ‖T φ lam f x * T φ lam f x‖ := by
    intro x
    by_cases hx : x ∈ Metric.ball (0 : Plane) rBall
    · have hTx := hT_point x hx
      have hc_nonneg : 0 ≤ (1 / 4) * v0 ^ 2 := by positivity
      rw [show ind x = (1 / 4) * v0 ^ 2 from Set.indicator_of_mem hx _,
        Real.norm_eq_abs, abs_of_nonneg hc_nonneg, norm_mul]
      have h1 : (1 / 4) * v0 ^ 2 = ((1 / 2) * v0) * ((1 / 2) * v0) := by ring
      rw [h1]
      exact mul_le_mul hTx hTx (by positivity) (norm_nonneg _)
    · simp only [ind, Set.indicator_of_notMem hx, norm_zero]
      positivity
  have hle : eLpNorm ind 2 volume ≤ eLpNorm (fun x => T φ lam f x * T φ lam f x) 2 volume := by
    calc
      eLpNorm ind 2 volume
          ≤ eLpNorm (fun x => ‖T φ lam f x * T φ lam f x‖) 2 volume :=
        eLpNorm_mono_real hmono_pt
      _ = eLpNorm (fun x => T φ lam f x * T φ lam f x) 2 volume := eLpNorm_norm _
  rw [eLpNorm_indicator_const measurableSet_ball (by norm_num) (by norm_num)] at hle
  simp only [ENNReal.toReal_ofNat, one_div, Real.enorm_eq_ofReal_abs] at hle
  rw [abs_of_nonneg (by positivity)] at hle
  rw [volume_ball_three 0 hrBall_pos.le, ← hc3_eq] at hle
  have hvol_nonneg : 0 ≤ rBall ^ 3 * c3 := by positivity
  have hpow_eq : ENNReal.ofReal (rBall ^ 3 * c3) ^ (2 : ℝ)⁻¹ =
      ENNReal.ofReal ((rBall ^ 3 * c3) ^ (2 : ℝ)⁻¹) :=
    ENNReal.ofReal_rpow_of_nonneg hvol_nonneg (by norm_num)
  have hmul_eq : ENNReal.ofReal (4⁻¹ * v0 ^ 2) * ENNReal.ofReal ((rBall ^ 3 * c3) ^ (2 : ℝ)⁻¹) =
      ENNReal.ofReal (4⁻¹ * v0 ^ 2 * (rBall ^ 3 * c3) ^ (2 : ℝ)⁻¹) :=
    (ENNReal.ofReal_mul (by positivity)).symm
  rw [hpow_eq, hmul_eq] at hle
  refine le_trans ?_ hle
  apply ENNReal.ofReal_le_ofReal
  have heq : rBall ^ 3 * c3 = (c3 * (1 / 10) ^ 3) * lam ^ (-3 : ℝ) := by
    rw [hrBall_eq, Real.rpow_neg hlam_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hpow_split : ((c3 * (1 / 10) ^ 3) * lam ^ (-3 : ℝ)) ^ (1 / 2 : ℝ) =
      √(c3 * (1 / 10) ^ 3) * lam ^ (-3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlam_pos.le,
      show (-3 : ℝ) * (1 / 2 : ℝ) = -3 / 2 by norm_num, Real.sqrt_eq_rpow]
  have heq2 : cLHS * lam ^ (-3 / 2 : ℝ) = 4⁻¹ * v0 ^ 2 * (rBall ^ 3 * c3) ^ (2 : ℝ)⁻¹ := by
    rw [heq, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, hpow_split, hcLHS_eq]
    ring
  exact heq2.le

private lemma final_contra {cLHS cRHS lam : ℝ} (hcLHS_pos : 0 < cLHS) (hlam_pos : 0 < lam)
    (hreal : cLHS * lam ^ (-3 / 2 : ℝ) ≤ cRHS * lam ^ (-2 : ℝ))
    (hcontra : (cRHS / cLHS) ^ 2 < lam) : False := by
  have hmul : cLHS * lam ^ (1 / 2 : ℝ) ≤ cRHS := by
    have hpos : 0 < lam ^ (2 : ℝ) := Real.rpow_pos_of_pos hlam_pos 2
    have h1 := mul_le_mul_of_nonneg_right hreal hpos.le
    calc
      cLHS * lam ^ (1 / 2 : ℝ) = cLHS * (lam ^ (-3 / 2 : ℝ) * lam ^ (2 : ℝ)) := by
        rw [← Real.rpow_add hlam_pos]; norm_num
      _ = cLHS * lam ^ (-3 / 2 : ℝ) * lam ^ (2 : ℝ) := by ring
      _ ≤ cRHS * lam ^ (-2 : ℝ) * lam ^ (2 : ℝ) := h1
      _ = cRHS := by
        rw [mul_assoc, ← Real.rpow_add hlam_pos]; norm_num
  have hsq : (cLHS * lam ^ (1 / 2 : ℝ)) ^ 2 ≤ cRHS ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmul 2
  have hlam_sq : (lam ^ (1 / 2 : ℝ)) ^ 2 = lam := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hlam_pos.le]
  rw [mul_pow, hlam_sq] at hsq
  have hcontra2 : cRHS ^ 2 < cLHS ^ 2 * lam := by
    rw [div_pow] at hcontra
    rw [mul_comm (cLHS ^ 2) lam]
    exact (div_lt_iff₀ (pow_pos hcLHS_pos 2)).mp hcontra
  exact absurd hcontra2 (not_lt.mpr hsq)

end OMA.Proof_mo_167633

section
open MeasureTheory Metric Real
open OMA.S_mo_167633

theorem OMA.solution : type_of% @OMA.S_mo_167633.main := by
  intro hall
  let bump : ContDiffBump (0 : OMA.Proof_mo_167633.Plane) :=
    ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : OMA.Proof_mo_167633.Plane → ℂ := fun x => (bump x : ℂ)
  have hφ_smooth : ∀ n : ℕ, ContDiff ℝ n φ :=
    fun n => Complex.ofRealCLM.contDiff.comp (bump.contDiff (n := n))
  have hφ_supp : HasCompactSupport φ :=
    bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφ_one : ∀ x, ‖x‖ < 1 → φ x = 1 := by
    intro x hx
    have hx1 : x ∈ Metric.closedBall (0 : OMA.Proof_mo_167633.Plane) bump.rIn :=
      mem_closedBall_zero_iff.mpr hx.le
    simp [φ, bump.one_of_mem_closedBall hx1]
  obtain ⟨C, hCpos, hbound⟩ := hall φ hφ_smooth hφ_supp hφ_one
  obtain ⟨c3, hc3_eq, hc3_pos⟩ : ∃ c3 : ℝ, c3 = √Real.pi ^ 3 / Real.Gamma (3 / 2 + 1) ∧ 0 < c3 := by
    have hg : 0 < Real.Gamma (3 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hp : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    exact ⟨_, rfl, div_pos (pow_pos hp 3) hg⟩
  obtain ⟨v0, hv0_eq, hv0_pos⟩ : ∃ v0 : ℝ, v0 = c3 * (3 / (128 * Real.pi)) ∧ 0 < v0 :=
    ⟨_, rfl, by positivity [Real.pi_pos]⟩
  obtain ⟨M0, hM0_eq, hM0_pos⟩ : ∃ M0 : ℝ, M0 = √(c3 * (1 / 8)) ∧ 0 < M0 :=
    ⟨_, rfl, Real.sqrt_pos.mpr (by positivity)⟩
  obtain ⟨cLHS, hcLHS_eq, hcLHS_pos⟩ : ∃ cLHS : ℝ, cLHS = (1 / 4) * v0 ^ 2 * √(c3 * (1 / 10) ^ 3) ∧ 0 < cLHS :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨cRHS, hcRHS_eq⟩ : ∃ cRHS : ℝ, cRHS = C * M0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((cRHS / cLHS) ^ 2)
  let N : ℕ := max 10 N0
  have hN10 : 10 ≤ N := le_max_left 10 N0
  have hNgt : (cRHS / cLHS) ^ 2 < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 10 N0)
  obtain ⟨lam, hlam_eq, hlam_ge, hlam_pos⟩ : ∃ lam : ℝ, lam = 8 * Real.pi * N ∧ 1 ≤ lam ∧ 0 < lam := by
    have := Real.pi_gt_d2
    have hN_ge : (10 : ℝ) ≤ N := by exact_mod_cast hN10
    refine ⟨8 * Real.pi * N, rfl, ?_, ?_⟩ <;> nlinarith
  let a : ℕ → ℝ := fun k => (2 * k * Real.pi + 1) / lam
  let b : ℕ → ℝ := fun k => (2 * k * Real.pi + 2) / lam
  let shell : ℕ → Set OMA.Proof_mo_167633.Plane :=
    fun k => Metric.closedBall 0 (b k) \ Metric.ball 0 (a k)
  let S : Set OMA.Proof_mo_167633.Plane := ⋃ k ∈ Finset.Ico N (2 * N), shell k
  have hshell_meas : ∀ k, MeasurableSet (shell k) :=
    fun k => measurableSet_closedBall.diff measurableSet_ball
  have hS_meas : MeasurableSet S :=
    Finset.measurableSet_biUnion _ fun k _ => hshell_meas k
  have ha_ge : ∀ k ∈ Finset.Ico N (2 * N), 1 / 4 ≤ a k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk.1
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp [a]
    rw [hlam_eq, le_div_iff₀ (by positivity)]
    nlinarith
  have hb_lt : ∀ k ∈ Finset.Ico N (2 * N), b k < 1 / 2 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk2N : (k : ℝ) + 1 ≤ 2 * N := by exact_mod_cast hk.2
    have hpi : 3.14 < Real.pi := Real.pi_gt_d2
    dsimp [b]
    rw [hlam_eq, div_lt_iff₀ (by positivity)]
    nlinarith
  have hab_lt : ∀ k, a k < b k := by
    intro k
    dsimp [a, b]
    exact div_lt_div_of_pos_right (by linarith) hlam_pos
  have hdisj : Set.PairwiseDisjoint (Finset.Ico N (2 * N) : Set ℕ) shell := by
    intro k1 _ k2 _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy1 hy2
    rcases hy1 with ⟨hy1b, hy1a⟩
    rcases hy2 with ⟨hy2b, hy2a⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hy1b hy2b
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hy1a hy2a
    have hpi : 3.14 < Real.pi := Real.pi_gt_d2
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hk : (k1 : ℝ) + 1 ≤ k2 := by exact_mod_cast h12
      have hba : b k1 < a k2 := by
        dsimp [a, b]
        apply div_lt_div_of_pos_right _ hlam_pos
        nlinarith
      linarith
    · have hk : (k2 : ℝ) + 1 ≤ k1 := by exact_mod_cast h21
      have hba : b k2 < a k1 := by
        dsimp [a, b]
        apply div_lt_div_of_pos_right _ hlam_pos
        nlinarith
      linarith
  have hS_sub : S ⊆ Metric.closedBall 0 (1 / 2) := by
    intro y hy
    simp only [S, Set.mem_iUnion, exists_prop] at hy
    rcases hy with ⟨k, hk, hyk⟩
    have hyb := (Metric.mem_closedBall.mp hyk.1)
    exact Metric.mem_closedBall.mpr (hyb.trans (hb_lt k hk).le)
  have hS_vol_le : MeasureTheory.volume S ≤ ENNReal.ofReal (c3 * (1 / 8)) := by
    calc
      MeasureTheory.volume S ≤ MeasureTheory.volume (Metric.closedBall (0 : OMA.Proof_mo_167633.Plane) (1 / 2)) :=
        MeasureTheory.measure_mono hS_sub
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ 3 * c3) := by
        rw [OMA.Proof_mo_167633.volume_closedBall_three 0 (by norm_num), ← hc3_eq]
      _ = ENNReal.ofReal (c3 * (1 / 8)) := by ring_nf
  have hS_lt_top : MeasureTheory.volume S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS_vol_le
  have hS_vol_ge : ENNReal.ofReal v0 ≤ MeasureTheory.volume S := by
    have hsum : MeasureTheory.volume S = ∑ k ∈ Finset.Ico N (2 * N), MeasureTheory.volume (shell k) := by
      dsimp [S]
      exact MeasureTheory.measure_biUnion_finset hdisj fun k _ => hshell_meas k
    rw [hsum]
    have hterm : ∀ k ∈ Finset.Ico N (2 * N),
        ENNReal.ofReal (c3 * (3 / (16 * lam))) ≤ MeasureTheory.volume (shell k) := by
      intro k hk
      exact OMA.Proof_mo_167633.shell_vol_ge hc3_eq hc3_pos hlam_pos (ha_ge k hk) (hab_lt k)
        (by dsimp [a, b]; ring)
    calc
      ENNReal.ofReal v0 = ENNReal.ofReal ((N : ℝ) * (c3 * (3 / (16 * lam)))) := by
        congr 1
        have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        rw [hv0_eq, hlam_eq]
        field_simp
        ring
      _ = (N : ENNReal) * ENNReal.ofReal (c3 * (3 / (16 * lam))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
      _ = ∑ _k ∈ Finset.Ico N (2 * N), ENNReal.ofReal (c3 * (3 / (16 * lam))) := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 * N - N = N by omega, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico N (2 * N), MeasureTheory.volume (shell k) := Finset.sum_le_sum hterm
  have hv0_le_real : v0 ≤ MeasureTheory.volume.real S := by
    rw [MeasureTheory.measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hS_lt_top).mp hS_vol_ge
  let f : OMA.Proof_mo_167633.Plane → ℂ := S.indicator (fun _ => 1)
  have hf_memLp : MeasureTheory.MemLp f 2 MeasureTheory.volume :=
    MeasureTheory.memLp_indicator_const 2 hS_meas 1 (Or.inr hS_lt_top)
  have hf_norm : MeasureTheory.eLpNorm f 2 MeasureTheory.volume ≤ ENNReal.ofReal M0 := by
    rw [MeasureTheory.eLpNorm_indicator_const hS_meas (by norm_num) (by norm_num)]
    simp only [enorm_one, one_mul, ENNReal.toReal_ofNat, one_div]
    calc
      MeasureTheory.volume S ^ (2 : ℝ)⁻¹ ≤ ENNReal.ofReal (c3 * (1 / 8)) ^ (2 : ℝ)⁻¹ :=
        ENNReal.rpow_le_rpow hS_vol_le (by norm_num)
      _ = ENNReal.ofReal M0 := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← hM0_eq]
  have hineq := hbound lam lam hlam_ge le_rfl f f hf_memLp hf_memLp
  obtain ⟨rBall, hrBall_eq, hrBall_pos⟩ : ∃ rBall : ℝ, rBall = 1 / (10 * lam) ∧ 0 < rBall :=
    ⟨_, rfl, by positivity⟩
  have hrBall_le : rBall ≤ 1 / 100 := by
    have hpi : 3.14 < Real.pi := Real.pi_gt_d2
    have hN_ge : (10 : ℝ) ≤ N := by exact_mod_cast hN10
    rw [hrBall_eq, hlam_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hrBall_mul : lam * rBall = 1 / 10 := by
    rw [hrBall_eq]; field_simp
  have ha_def : ∀ k, lam * a k = 2 * (k : ℝ) * Real.pi + 1 := by
    intro k; dsimp [a]; field_simp
  have hb_def : ∀ k, lam * b k = 2 * (k : ℝ) * Real.pi + 2 := by
    intro k; dsimp [b]; field_simp
  have hT_point : ∀ x ∈ Metric.ball (0 : OMA.Proof_mo_167633.Plane) rBall,
      (1 / 2) * v0 ≤ ‖T φ lam f x‖ := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact OMA.Proof_mo_167633.T_point_lower φ hφ_one N lam v0 rBall hlam_pos a b ha_ge hb_lt
      ha_def hb_def S rfl hS_meas hS_lt_top hv0_le_real hrBall_le hrBall_mul x hx
  have hLHS_ge : ENNReal.ofReal (cLHS * lam ^ (-3 / 2 : ℝ)) ≤
      MeasureTheory.eLpNorm (fun x => T φ lam f x * T φ lam f x) 2 MeasureTheory.volume :=
    OMA.Proof_mo_167633.eLpNorm_lower φ f lam v0 rBall c3 cLHS hlam_pos hv0_pos hc3_pos
      hrBall_pos hrBall_eq hc3_eq hcLHS_eq hT_point
  have hRHS_le : ENNReal.ofReal (C / (lam ^ (1 / 2 : ℝ) * lam ^ (3 / 2 : ℝ))) *
      MeasureTheory.eLpNorm f 2 MeasureTheory.volume * MeasureTheory.eLpNorm f 2 MeasureTheory.volume ≤
      ENNReal.ofReal (cRHS * lam ^ (-2 : ℝ)) := by
    have h1 : ENNReal.ofReal (C / (lam ^ (1 / 2 : ℝ) * lam ^ (3 / 2 : ℝ))) *
        MeasureTheory.eLpNorm f 2 MeasureTheory.volume * MeasureTheory.eLpNorm f 2 MeasureTheory.volume ≤
        ENNReal.ofReal (C / (lam ^ (1 / 2 : ℝ) * lam ^ (3 / 2 : ℝ))) *
          ENNReal.ofReal M0 * ENNReal.ofReal M0 :=
      mul_le_mul' (mul_le_mul' le_rfl hf_norm) hf_norm
    have hpow2 : 0 ≤ C / (lam ^ (1 / 2 : ℝ) * lam ^ (3 / 2 : ℝ)) := by positivity
    have hmul1 : ENNReal.ofReal (C / (lam ^ (1 / 2 : ℝ) * lam ^ (3 / 2 : ℝ))) * ENNReal.ofReal M0 =
        ENNReal.ofReal (C / (lam ^ (1 / 2 : ℝ) * lam ^ (3 / 2 : ℝ)) * M0) :=
      (ENNReal.ofReal_mul hpow2).symm
    have hmul2 : ENNReal.ofReal (C / (lam ^ (1 / 2 : ℝ) * lam ^ (3 / 2 : ℝ)) * M0) * ENNReal.ofReal M0 =
        ENNReal.ofReal (C / (lam ^ (1 / 2 : ℝ) * lam ^ (3 / 2 : ℝ)) * M0 * M0) :=
      (ENNReal.ofReal_mul (mul_nonneg hpow2 hM0_pos.le)).symm
    have hRHS_real : C / (lam ^ (1 / 2 : ℝ) * lam ^ (3 / 2 : ℝ)) * M0 * M0 = cRHS * lam ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hlam_pos, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num,
        div_eq_mul_inv, ← Real.rpow_neg hlam_pos.le, hcRHS_eq]
      ring
    refine h1.trans_eq ?_
    rw [hmul1, hmul2, hRHS_real]
  have hcomb : ENNReal.ofReal (cLHS * lam ^ (-3 / 2 : ℝ)) ≤ ENNReal.ofReal (cRHS * lam ^ (-2 : ℝ)) :=
    hLHS_ge.trans (hineq.trans hRHS_le)
  have hcRHS_nonneg : 0 ≤ cRHS := by
    rw [hcRHS_eq]
    positivity
  have hreal : cLHS * lam ^ (-3 / 2 : ℝ) ≤ cRHS * lam ^ (-2 : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hcRHS_nonneg (by positivity))).mp hcomb
  have hcontra : (cRHS / cLHS) ^ 2 < lam := by
    have h8pi : (1 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_d2]
    have hN_lam : (N : ℝ) ≤ lam := by
      rw [hlam_eq]
      calc
        (N : ℝ) = 1 * (N : ℝ) := (one_mul _).symm
        _ ≤ (8 * Real.pi) * (N : ℝ) := mul_le_mul_of_nonneg_right h8pi (Nat.cast_nonneg N)
    exact hNgt.trans_le hN_lam
  exact OMA.Proof_mo_167633.final_contra hcLHS_pos hlam_pos hreal hcontra

end
