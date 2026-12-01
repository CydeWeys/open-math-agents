import OMAStatements.S_mo_480883

open MeasureTheory Filter Topology Set
open scoped Real BigOperators

namespace OMA.P_mo_480883

private noncomputable def e1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 => t)
  left_inv x := by ext i; rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
    rfl

private lemma e1_symm_apply (t : ℝ) (i : Fin 1) : (e1.symm t) i = t := rfl

private noncomputable def hat1 (g : ℝ → ℝ) (ξ : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) * (g x : ℂ)

private lemma norm_exp_two_pi_I (t : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  have h : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma fourierHat_eq_hat1 {g : ℝ → ℝ} (hsupp : ∀ x, x ∉ Icc (0 : ℝ) 1 → g x = 0)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    OMA.S_mo_480883.fourierHat (fun x : EuclideanSpace ℝ (Fin 1) => (g (e1 x) : ℂ)) ξ =
      hat1 g (e1 ξ) := by
  unfold OMA.S_mo_480883.fourierHat hat1
  let eM : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := e1.symm.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eM volume volume := e1.symm.measurePreserving
  rw [← hmp.integral_comp']
  have hsimp : (fun t : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * (∑ i : Fin 1, (eM t) i * ξ i : ℝ)) *
        (g (e1 (eM t)) : ℂ)) =
      (fun t : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((t * e1 ξ : ℝ) : ℂ)) * (g t : ℂ)) := by
    ext t
    have h1 : (eM t) 0 = t := e1_symm_apply t 0
    have h2 : e1 (eM t) = t := e1.apply_symm_apply t
    have h3 : e1 ξ = ξ 0 := rfl
    simp [h1, h2, h3]
  rw [hsimp, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  rw [hsupp t ht, Complex.ofReal_zero, mul_zero]

private lemma fourierSeriesCoeff_eq_hat1 {g : ℝ → ℝ} (τ : Fin 1 → ℤ) :
    OMA.S_mo_480883.fourierSeriesCoeff
      (fun x : EuclideanSpace ℝ (Fin 1) => (g (e1 x) : ℂ)) τ =
      hat1 g (τ 0 : ℝ) := by
  unfold OMA.S_mo_480883.fourierSeriesCoeff hat1
  have hmp : MeasurePreserving e1.symm volume volume := e1.symm.measurePreserving
  have hpre : e1.symm ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, x i ∈ Icc (0 : ℝ) 1} =
      Icc (0 : ℝ) 1 := by
    ext t
    simp [e1_symm_apply]
  rw [← hmp.setIntegral_preimage_emb e1.symm.toHomeomorph.measurableEmbedding, hpre,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  congr 1
  ext t
  have h1 : (e1.symm t) 0 = t := e1_symm_apply t 0
  have h2 : e1 (e1.symm t) = t := e1.apply_symm_apply t
  simp [h1, h2, mul_comm]

private lemma sobolevRnSq_eq {g : ℝ → ℝ} (hsupp : ∀ x, x ∉ Icc (0 : ℝ) 1 → g x = 0) :
    OMA.S_mo_480883.sobolevRnSq (1 / 2) (fun x : EuclideanSpace ℝ (Fin 1) => (g (e1 x) : ℂ)) =
      ∫ ξ : ℝ, (1 + |ξ|) * ‖hat1 g ξ‖ ^ 2 := by
  unfold OMA.S_mo_480883.sobolevRnSq
  let eM : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) := e1.symm.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eM volume volume := e1.symm.measurePreserving
  rw [← hmp.integral_comp']
  congr 1
  ext ξ
  have hnorm : ‖eM ξ‖ = |ξ| := by
    change ‖e1.symm ξ‖ = |ξ|
    rw [e1.symm.norm_map, Real.norm_eq_abs]
  have hhat : OMA.S_mo_480883.fourierHat (fun x => (g (e1 x) : ℂ)) (eM ξ) = hat1 g ξ := by
    have := fourierHat_eq_hat1 hsupp (eM ξ)
    simpa [eM] using this
  rw [hhat, hnorm]
  norm_num

private lemma sobolevTnSq_eq {g : ℝ → ℝ} :
    OMA.S_mo_480883.sobolevTnSq (1 / 2) (fun x : EuclideanSpace ℝ (Fin 1) => (g (e1 x) : ℂ)) =
      ∑' k : ℤ, (1 + |(k : ℝ)|) * ‖hat1 g (k : ℝ)‖ ^ 2 := by
  unfold OMA.S_mo_480883.sobolevTnSq
  let eqv : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  rw [← eqv.symm.tsum_eq]
  congr 1
  ext k
  have hnorm : ‖WithLp.toLp 2 (fun i : Fin 1 => ((eqv.symm k i : ℤ) : ℝ))‖ = |(k : ℝ)| := by
    rw [EuclideanSpace.norm_eq]
    simp [eqv, Real.sqrt_sq_eq_abs]
  rw [fourierSeriesCoeff_eq_hat1, hnorm]
  simp [eqv]

private lemma ibp_one {a b : ℝ} {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (ha0 : h a = 0) (hb0 : h b = 0) {ω : ℝ} (hω : ω ≠ 0) :
    ∫ t in a..b, Complex.exp (2 * Real.pi * Complex.I * ((ω * t : ℝ) : ℂ)) * (h t : ℂ) =
      -(1 / (2 * Real.pi * Complex.I * (ω : ℂ))) *
        ∫ t in a..b, Complex.exp (2 * Real.pi * Complex.I * ((ω * t : ℝ) : ℂ)) *
          ((deriv h t : ℝ) : ℂ) := by
  let c : ℂ := 2 * Real.pi * Complex.I * (ω : ℂ)
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Complex.I_ne_zero, hω, or_self, not_false_eq_true]
  have hu : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => (h t : ℂ)) ((deriv h x : ℝ) : ℂ) x :=
    fun x _ => by
      simpa [Function.comp_def, Complex.real_smul] using
        (Complex.ofRealCLM.hasDerivAt (x := h x)).scomp x
          ((hh.differentiable (by decide) x).hasDerivAt)
  have hv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)))
        (Complex.exp (c * (x : ℂ)) * c) x := h1.cexp
    simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
  have hu' : IntervalIntegrable (fun t : ℝ => ((deriv h t : ℝ) : ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp (hh.continuous_deriv (by decide))).intervalIntegrable a b
  have hv' : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) volume a b := by
    have : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact this.intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hrew1 : (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((ω * t : ℝ) : ℂ)) * (h t : ℂ)) =
      (fun t : ℝ => (h t : ℂ) * Complex.exp (c * (t : ℂ))) := by
    ext t; simp only [c, Complex.ofReal_mul]; ring_nf
  have hrew2 : (fun t : ℝ => ((deriv h t : ℝ) : ℂ) * (Complex.exp (c * (t : ℂ)) / c)) =
      (fun t : ℝ => (1 / c) * (Complex.exp (2 * Real.pi * Complex.I * ((ω * t : ℝ) : ℂ)) *
        ((deriv h t : ℝ) : ℂ))) := by
    ext t; simp only [c, Complex.ofReal_mul]; ring_nf
  rw [hrew1, hibp, hb0, ha0]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, zero_sub]
  rw [hrew2, intervalIntegral.integral_const_mul]
  ring

private lemma ibp_two {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h)
    (ha0 : h a = 0) (hb0 : h b = 0) (ha1 : deriv h a = 0) (hb1 : deriv h b = 0)
    {ω : ℝ} (hω : ω ≠ 0) :
    ‖∫ t in a..b, Complex.exp (2 * Real.pi * Complex.I * ((ω * t : ℝ) : ℂ)) * (h t : ℂ)‖ ≤
      (∫ t in a..b, ‖deriv (deriv h) t‖) / (4 * Real.pi ^ 2 * ω ^ 2) := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le (by decide)
  have hh'1 : ContDiff ℝ 1 (deriv h) := by
    have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) h := by
      convert hh using 1; norm_num
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  rw [ibp_one hh1 ha0 hb0 hω, ibp_one hh'1 ha1 hb1 hω]
  have hnorm_c : ‖-(1 / (2 * Real.pi * Complex.I * (ω : ℂ)))‖ = (2 * Real.pi * |ω|)⁻¹ := by
    rw [norm_neg, norm_div, norm_one, norm_mul, norm_mul, norm_mul]
    simp [abs_of_pos Real.pi_pos]
  rw [norm_mul, norm_mul, hnorm_c]
  have hle : ‖∫ t in a..b, Complex.exp (2 * Real.pi * Complex.I * ((ω * t : ℝ) : ℂ)) *
      ((deriv (deriv h) t : ℝ) : ℂ)‖ ≤ ∫ t in a..b, ‖deriv (deriv h) t‖ := by
    calc ‖∫ t in a..b, Complex.exp (2 * Real.pi * Complex.I * ((ω * t : ℝ) : ℂ)) *
            ((deriv (deriv h) t : ℝ) : ℂ)‖
        ≤ ∫ t in a..b, ‖Complex.exp (2 * Real.pi * Complex.I * ((ω * t : ℝ) : ℂ)) *
            ((deriv (deriv h) t : ℝ) : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ t in a..b, ‖deriv (deriv h) t‖ := by
          congr 1; ext t
          rw [norm_mul, norm_exp_two_pi_I, one_mul, Complex.norm_real]
  have hsq : (2 * Real.pi * |ω|)⁻¹ * ((2 * Real.pi * |ω|)⁻¹ * (∫ t in a..b, ‖deriv (deriv h) t‖)) =
      (∫ t in a..b, ‖deriv (deriv h) t‖) / (4 * Real.pi ^ 2 * ω ^ 2) := by
    have : (2 * Real.pi * |ω|) * (2 * Real.pi * |ω|) = 4 * Real.pi ^ 2 * ω ^ 2 := by
      nlinarith [sq_abs ω]
    rw [← mul_assoc, ← mul_inv, this, div_eq_inv_mul]
  calc (2 * Real.pi * |ω|)⁻¹ *
        ((2 * Real.pi * |ω|)⁻¹ *
          ‖∫ t in a..b, Complex.exp (2 * Real.pi * Complex.I * ((ω * t : ℝ) : ℂ)) *
            ((deriv (deriv h) t : ℝ) : ℂ)‖)
      ≤ (2 * Real.pi * |ω|)⁻¹ *
          ((2 * Real.pi * |ω|)⁻¹ * ∫ t in a..b, ‖deriv (deriv h) t‖) := by
        gcongr
    _ = (∫ t in a..b, ‖deriv (deriv h) t‖) / (4 * Real.pi ^ 2 * ω ^ 2) := hsq

private noncomputable def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private lemma bump_eq_one {t : ℝ} (ht : |t| ≤ 1 / 2) : bump t = 1 := by
  apply bump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, bump] using ht

private lemma bump_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : bump t = 0 := by
  apply bump.zero_of_le_dist
  simpa [Real.dist_eq, bump] using ht

private noncomputable def M2 : ℝ :=
  ∫ t in (-2 : ℝ)..2, ‖deriv (deriv bump) t‖

private lemma M2_nonneg : 0 ≤ M2 :=
  intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)

private lemma bump_hat_bound_one (u : ℝ) :
    ‖∫ t in (-2 : ℝ)..2, Complex.exp (2 * Real.pi * Complex.I * ((u * t : ℝ) : ℂ)) *
      (bump t : ℂ)‖ ≤ 4 := by
  calc ‖∫ t in (-2 : ℝ)..2, Complex.exp (2 * Real.pi * Complex.I * ((u * t : ℝ) : ℂ)) *
          (bump t : ℂ)‖
      ≤ ∫ t in (-2 : ℝ)..2, ‖Complex.exp (2 * Real.pi * Complex.I * ((u * t : ℝ) : ℂ)) *
          (bump t : ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ _t in (-2 : ℝ)..2, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const ?_
        · exact ((Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.mul continuous_id)))).mul
            (Complex.continuous_ofReal.comp bump.continuous)).norm.intervalIntegrable _ _
        · intro t _
          rw [norm_mul, norm_exp_two_pi_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg bump.nonneg]
          exact bump.le_one
    _ = 4 := by norm_num

private lemma bump_hat_bound_two {u : ℝ} (hu : u ≠ 0) :
    ‖∫ t in (-2 : ℝ)..2, Complex.exp (2 * Real.pi * Complex.I * ((u * t : ℝ) : ℂ)) *
      (bump t : ℂ)‖ ≤ M2 / (4 * Real.pi ^ 2 * u ^ 2) := by
  have hcd : ContDiff ℝ 2 (bump : ℝ → ℝ) := (bump.contDiff (n := (⊤ : ℕ∞))).of_le (by decide)
  have hneg2 : bump (-2) = 0 := bump_eq_zero (by norm_num)
  have hpos2 : bump 2 = 0 := bump_eq_zero (by norm_num)
  have hdneg2 : deriv bump (-2) = 0 := by
    have hev : (bump : ℝ → ℝ) =ᶠ[𝓝 (-2 : ℝ)] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (by norm_num : (-2 : ℝ) < -1)] with t ht
      rw [Set.mem_Iio] at ht
      exact bump_eq_zero (by rw [abs_of_neg (by linarith)]; linarith)
    rw [hev.deriv_eq, deriv_const]
  have hdpos2 : deriv bump 2 = 0 := by
    have hev : (bump : ℝ → ℝ) =ᶠ[𝓝 (2 : ℝ)] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with t ht
      rw [Set.mem_Ioi] at ht
      exact bump_eq_zero (by rw [abs_of_pos (by linarith)]; linarith)
    rw [hev.deriv_eq, deriv_const]
  exact ibp_two (by norm_num) hcd hneg2 hpos2 hdneg2 hdpos2 hu

private noncomputable def gN (N : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x ≤ 1 then 1 - bump (4 * (N : ℝ) * x) - bump (4 * (N : ℝ) * (x - 1)) else 0

private lemma gN_zero_left {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : x ≤ 1 / (8 * (N : ℝ))) :
    gN N x = 0 := by
  unfold gN
  split_ifs with h
  · have hx0 : 0 ≤ x := h.1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : |4 * (N : ℝ) * x| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity)]
      have hmul : 4 * (N : ℝ) * x ≤ 4 * (N : ℝ) * (1 / (8 * (N : ℝ))) := by gcongr
      have heq : 4 * (N : ℝ) * (1 / (8 * (N : ℝ))) = 1 / 2 := by field_simp; ring
      linarith
    have h2 : 1 ≤ |4 * (N : ℝ) * (x - 1)| := by
      have hle : 4 * (N : ℝ) * (x - 1) ≤ -1 := by
        have hx' : x ≤ 1 / 16 := by
          have : 1 / (8 * (N : ℝ)) ≤ 1 / 16 := by
            rw [one_div_le_one_div (by positivity) (by norm_num)]
            linarith
          linarith
        nlinarith
      rw [abs_of_nonpos (by linarith)]
      linarith
    rw [bump_eq_one h1, bump_eq_zero h2]
    ring
  · rfl

private lemma gN_zero_right {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 1 - 1 / (8 * (N : ℝ)) ≤ x) :
    gN N x = 0 := by
  unfold gN
  split_ifs with h
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : 1 ≤ |4 * (N : ℝ) * x| := by
      have hge : 1 ≤ 4 * (N : ℝ) * x := by
        have hx' : 15 / 16 ≤ x := by
          have : 1 / (8 * (N : ℝ)) ≤ 1 / 16 := by
            rw [one_div_le_one_div (by positivity) (by norm_num)]
            linarith
          linarith
        nlinarith
      rw [abs_of_nonneg (by linarith)]
      exact hge
    have h2 : |4 * (N : ℝ) * (x - 1)| ≤ 1 / 2 := by
      have hle0 : 4 * (N : ℝ) * (x - 1) ≤ 0 := by nlinarith [h.2]
      rw [abs_of_nonpos hle0]
      have hneg : 1 - x ≤ 1 / (8 * (N : ℝ)) := by linarith
      have hmul : 4 * (N : ℝ) * (1 - x) ≤ 4 * (N : ℝ) * (1 / (8 * (N : ℝ))) := by gcongr
      have heq : 4 * (N : ℝ) * (1 / (8 * (N : ℝ))) = 1 / 2 := by field_simp; ring
      linarith
    rw [bump_eq_zero h1, bump_eq_one h2]
    ring
  · rfl

private lemma gN_bounds {N : ℕ} (hN : 2 ≤ N) (x : ℝ) : 0 ≤ gN N x ∧ gN N x ≤ 1 := by
  unfold gN
  split_ifs with h
  · have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    by_cases hx : x ≤ 1 / 2
    · have h2 : 1 ≤ |4 * (N : ℝ) * (x - 1)| := by
        have : 4 * (N : ℝ) * (x - 1) ≤ -4 := by nlinarith
        rw [abs_of_nonpos (by linarith)]; linarith
      rw [bump_eq_zero h2]
      exact ⟨by linarith [bump.le_one (x := 4 * (N : ℝ) * x)],
        by linarith [bump.nonneg (x := 4 * (N : ℝ) * x)]⟩
    · have h1 : 1 ≤ |4 * (N : ℝ) * x| := by
        have : 4 ≤ 4 * (N : ℝ) * x := by nlinarith
        rw [abs_of_nonneg (by linarith)]; linarith
      rw [bump_eq_zero h1]
      exact ⟨by linarith [bump.le_one (x := 4 * (N : ℝ) * (x - 1))],
        by linarith [bump.nonneg (x := 4 * (N : ℝ) * (x - 1))]⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma gN_contDiff {N : ℕ} (hN : 2 ≤ N) : ContDiff ℝ (⊤ : ℕ∞) (gN N) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases h1 : x < 1 / (8 * (N : ℝ))
  · have hev : gN N =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h1] with t ht
      exact gN_zero_left hN (le_of_lt ht)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  · by_cases h2 : 1 - 1 / (8 * (N : ℝ)) < x
    · have hev : gN N =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds h2] with t ht
        exact gN_zero_right hN (le_of_lt ht)
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
    · have hx0 : 0 < x := by
        have : 0 < 1 / (8 * (N : ℝ)) := by positivity
        linarith
      have hx1 : x < 1 := by
        have : 0 < 1 / (8 * (N : ℝ)) := by positivity
        linarith
      have hev : gN N =ᶠ[𝓝 x]
          fun t => 1 - bump (4 * (N : ℝ) * t) - bump (4 * (N : ℝ) * (t - 1)) := by
        filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
        simp [gN, le_of_lt ht.1, le_of_lt ht.2]
      have hsm : ContDiff ℝ (⊤ : ℕ∞)
          (fun t : ℝ => 1 - bump (4 * (N : ℝ) * t) - bump (4 * (N : ℝ) * (t - 1))) := by
        have hb := bump.contDiff (n := (⊤ : ℕ∞))
        have hA : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => bump (4 * (N : ℝ) * t)) :=
          hb.comp (contDiff_const.mul contDiff_id)
        have hB : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => bump (4 * (N : ℝ) * (t - 1))) :=
          hb.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
        exact (contDiff_const.sub hA).sub hB
      exact hsm.contDiffAt.congr_of_eventuallyEq hev

private noncomputable def FN (N : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  (gN N (e1 x) : ℂ)

private lemma FN_smooth_compact {N : ℕ} (hN : 2 ≤ N) :
    OMA.S_mo_480883.IsSmoothCompactSupportUnitCube (FN N) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 1) => gN N (e1 x)) :=
      (gN_contDiff hN).comp e1.toContinuousLinearMap.contDiff
    exact Complex.ofRealCLM.contDiff.comp h1
  · have hsub : Function.support (FN N) ⊆
        e1 ⁻¹' Icc (1 / (8 * (N : ℝ))) (1 - 1 / (8 * (N : ℝ))) := by
      intro x hx
      rw [Function.mem_support] at hx
      refine ⟨?_, ?_⟩
      · by_contra hlt
        exact hx (by simp [FN, gN_zero_left hN (le_of_not_ge hlt)])
      · by_contra hgt
        exact hx (by simp [FN, gN_zero_right hN (le_of_not_ge hgt)])
    have hcomp : IsCompact (e1 ⁻¹' Icc (1 / (8 * (N : ℝ))) (1 - 1 / (8 * (N : ℝ)))) :=
      e1.toHomeomorph.isClosedEmbedding.isCompact_preimage isCompact_Icc
    exact HasCompactSupport.of_support_subset_isCompact hcomp hsub
  · have hsub : Function.support (FN N) ⊆
        e1 ⁻¹' Icc (1 / (8 * (N : ℝ))) (1 - 1 / (8 * (N : ℝ))) := by
      intro x hx
      rw [Function.mem_support] at hx
      refine ⟨?_, ?_⟩
      · by_contra hlt
        exact hx (by simp [FN, gN_zero_left hN (le_of_not_ge hlt)])
      · by_contra hgt
        exact hx (by simp [FN, gN_zero_right hN (le_of_not_ge hgt)])
    have hcl : IsClosed (e1 ⁻¹' Icc (1 / (8 * (N : ℝ))) (1 - 1 / (8 * (N : ℝ)))) :=
      isClosed_Icc.preimage e1.continuous
    refine (closure_minimal hsub hcl).trans ?_
    intro x hx i
    rw [Fin.eq_zero i]
    have hpos : 0 < 1 / (8 * (N : ℝ)) := by positivity
    exact ⟨lt_of_lt_of_le hpos hx.1, lt_of_le_of_lt hx.2 (by linarith)⟩

private lemma hat1_gN_int_eq {N : ℕ} (hN : 2 ≤ N) {k : ℤ} (hk : k ≠ 0) :
    hat1 (gN N) (k : ℝ) =
      -((1 / (4 * (N : ℝ)) : ℂ)) *
        ∫ t in (-2 : ℝ)..2,
          Complex.exp (2 * Real.pi * Complex.I * ((((k : ℝ) / (4 * (N : ℝ))) * t : ℝ) : ℂ)) *
            (bump t : ℂ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h4Npos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have h4Nne : (4 * (N : ℝ)) ≠ 0 := ne_of_gt h4Npos
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold hat1
  have hcongr : ∫ x in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) * (gN N x : ℂ) =
      ∫ x in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) *
          (1 - (bump (4 * (N : ℝ) * x) : ℂ) - (bump (4 * (N : ℝ) * (x - 1)) : ℂ)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    simp [gN, hx.1, hx.2]
  rw [hcongr]
  have hint_exp : IntervalIntegrable
      (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)))
      volume 0 1 := by
    have : Continuous (fun x : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ))) := by fun_prop
    exact this.intervalIntegrable 0 1
  have hint_b1 : IntervalIntegrable
      (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) *
        (bump (4 * (N : ℝ) * x) : ℂ)) volume 0 1 := by
    have hcont : Continuous (fun x : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) *
          (bump (4 * (N : ℝ) * x) : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))).mul
        (Complex.continuous_ofReal.comp (bump.continuous.comp (continuous_const.mul continuous_id)))
    exact hcont.intervalIntegrable 0 1
  have hint_b2 : IntervalIntegrable
      (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) *
        (bump (4 * (N : ℝ) * (x - 1)) : ℂ)) volume 0 1 := by
    have hcont : Continuous (fun x : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) *
          (bump (4 * (N : ℝ) * (x - 1)) : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))).mul
        (Complex.continuous_ofReal.comp (bump.continuous.comp
          (continuous_const.mul (continuous_id.sub continuous_const))))
    exact hcont.intervalIntegrable 0 1
  have hsplit : (fun x : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) *
        (1 - (bump (4 * (N : ℝ) * x) : ℂ) - (bump (4 * (N : ℝ) * (x - 1)) : ℂ))) =
      fun x =>
        (Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) *
            (bump (4 * (N : ℝ) * x) : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) *
            (bump (4 * (N : ℝ) * (x - 1)) : ℂ) := by
    ext x; ring
  rw [hsplit, intervalIntegral.integral_sub (hint_exp.sub hint_b1) hint_b2,
    intervalIntegral.integral_sub hint_exp hint_b1]
  have hzero : ∫ x in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) = 0 := by
    let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := (h1.cexp).div_const c
      rw [mul_div_cancel_right₀ _ hc] at h2
      convert h2 using 1
      congr 1; simp only [c]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hexp1 : Complex.exp c = 1 := by
      have : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by simp only [c]; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp1, sub_self]
  have hI1 : ∫ x in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) *
        (bump (4 * (N : ℝ) * x) : ℂ) =
      (1 / (4 * (N : ℝ)) : ℂ) *
        ∫ t in (0 : ℝ)..2,
          Complex.exp (2 * Real.pi * Complex.I * ((((k : ℝ) / (4 * (N : ℝ))) * t : ℝ) : ℂ)) *
            (bump t : ℂ) := by
    let F : ℝ → ℂ := fun t =>
      Complex.exp (2 * Real.pi * Complex.I * ((((k : ℝ) / (4 * (N : ℝ))) * t : ℝ) : ℂ)) *
        (bump t : ℂ)
    have harg : (fun x : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) *
          (bump (4 * (N : ℝ) * x) : ℂ)) = fun x => F (4 * (N : ℝ) * x) := by
      ext x
      simp only [F]
      congr 2; congr 1
      field_simp
    rw [harg, intervalIntegral.integral_comp_mul_left F h4Nne]
    simp only [mul_zero, mul_one, Complex.real_smul]
    have hFcont : Continuous F :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))).mul
        (Complex.continuous_ofReal.comp bump.continuous)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hFcont.intervalIntegrable (μ := volume) 0 2)
      (hFcont.intervalIntegrable (μ := volume) 2 (4 * (N : ℝ)))
    have htail : ∫ t in (2 : ℝ)..(4 * (N : ℝ)), F t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun t ht => ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le (by linarith)] at ht
      have hb0 : bump t = 0 :=
        bump_eq_zero (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
      simp [F, hb0]
    rw [← hsplit2, htail, add_zero]
    congr 1
    push_cast
    rw [one_div]
  have hI2 : ∫ x in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) *
        (bump (4 * (N : ℝ) * (x - 1)) : ℂ) =
      (1 / (4 * (N : ℝ)) : ℂ) *
        ∫ t in (-2 : ℝ)..0,
          Complex.exp (2 * Real.pi * Complex.I * ((((k : ℝ) / (4 * (N : ℝ))) * t : ℝ) : ℂ)) *
            (bump t : ℂ) := by
    have hper : ∀ x : ℝ,
        Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (((x - 1) * (k : ℝ) : ℝ) : ℂ)) := by
      intro x
      have hadd : (2 : ℂ) * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (((x - 1) * (k : ℝ) : ℝ) : ℂ) +
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hrew : (fun x : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((x * (k : ℝ) : ℝ) : ℂ)) *
          (bump (4 * (N : ℝ) * (x - 1)) : ℂ)) =
        fun x =>
          Complex.exp (2 * Real.pi * Complex.I * (((x - 1) * (k : ℝ) : ℝ) : ℂ)) *
            (bump (4 * (N : ℝ) * (x - 1)) : ℂ) := by
      ext x; rw [hper x]
    rw [hrew, intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((u * (k : ℝ) : ℝ) : ℂ)) *
        (bump (4 * (N : ℝ) * u) : ℂ)) 1,
      show (0 : ℝ) - 1 = -1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num]
    let F : ℝ → ℂ := fun t =>
      Complex.exp (2 * Real.pi * Complex.I * ((((k : ℝ) / (4 * (N : ℝ))) * t : ℝ) : ℂ)) *
        (bump t : ℂ)
    have harg : (fun u : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((u * (k : ℝ) : ℝ) : ℂ)) *
          (bump (4 * (N : ℝ) * u) : ℂ)) = fun u => F (4 * (N : ℝ) * u) := by
      ext u
      simp only [F]
      congr 2; congr 1
      field_simp
    rw [harg, intervalIntegral.integral_comp_mul_left F h4Nne]
    simp only [mul_neg, mul_one, mul_zero, Complex.real_smul]
    have hFcont : Continuous F :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)))).mul
        (Complex.continuous_ofReal.comp bump.continuous)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hFcont.intervalIntegrable (μ := volume) (-(4 * (N : ℝ))) (-2))
      (hFcont.intervalIntegrable (μ := volume) (-2) 0)
    have hhead : ∫ t in (-(4 * (N : ℝ)))..(-2 : ℝ), F t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun t ht => ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le (by linarith)] at ht
      have hb0 : bump t = 0 :=
        bump_eq_zero (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
      simp [F, hb0]
    rw [← hsplit2, hhead, zero_add]
    congr 1
    push_cast
    rw [one_div]
  rw [hzero, zero_sub, hI1, hI2]
  have hFcont : Continuous (fun t : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((((k : ℝ) / (4 * (N : ℝ))) * t : ℝ) : ℂ)) *
        (bump t : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)))).mul
      (Complex.continuous_ofReal.comp bump.continuous)
  have hcomb := intervalIntegral.integral_add_adjacent_intervals
    (hFcont.intervalIntegrable (μ := volume) (-2) 0)
    (hFcont.intervalIntegrable (μ := volume) 0 2)
  have hmul_sub : ∀ a x y : ℂ, -(a * x) - a * y = -a * (y + x) := fun a x y => by ring
  rw [hmul_sub, hcomb]

private lemma inv_cube_tail_le (K : ℕ) (hK : 1 ≤ K) :
    Summable (fun n : ℕ => (1 : ℝ) / ((n + K + 1 : ℕ) : ℝ) ^ 3) ∧
      ∑' n : ℕ, (1 : ℝ) / ((n + K + 1 : ℕ) : ℝ) ^ 3 ≤ 1 / (K : ℝ) ^ 2 := by
  let g : ℕ → ℝ := fun n => (1 : ℝ) / ((n + K : ℕ) : ℝ) ^ 2
  have htele : ∀ m : ℕ,
      ∑ n ∈ Finset.range m, (g n - g (n + 1)) = g 0 - g m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n + K : ℕ) : ℝ) ^ 2) atTop atTop := by
      have : Tendsto (fun n : ℕ => ((n + K : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp this
    exact (tendsto_inv_atTop_zero.comp h1).congr fun n => by simp [g]
  have hsum_tele : HasSum (fun n : ℕ => g n - g (n + 1)) (g 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · simp only [htele]
      simpa using tendsto_const_nhds.sub hlim
    · intro n
      have hpos : (0 : ℝ) < (n + K : ℕ) := by exact_mod_cast (by omega : 0 < n + K)
      have hle : ((n + K : ℕ) : ℝ) ^ 2 ≤ ((n + 1 + K : ℕ) : ℝ) ^ 2 := by
        have : ((n + K : ℕ) : ℝ) ≤ ((n + 1 + K : ℕ) : ℝ) := by exact_mod_cast (by omega)
        nlinarith
      simp only [g, sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) hle
  have hle_term : ∀ n : ℕ, (1 : ℝ) / ((n + K + 1 : ℕ) : ℝ) ^ 3 ≤ g n - g (n + 1) := by
    intro n
    have ha : (1 : ℝ) ≤ (n + K : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + K)
    have hb : ((n + 1 + K : ℕ) : ℝ) = ((n + K : ℕ) : ℝ) + 1 := by push_cast; ring
    have hc : ((n + K + 1 : ℕ) : ℝ) = ((n + K : ℕ) : ℝ) + 1 := by push_cast; ring
    simp only [g, hb, hc]
    set x : ℝ := ((n + K : ℕ) : ℝ)
    have hx : 0 < x := by linarith
    have hx1 : 0 < x + 1 := by linarith
    rw [div_sub_div 1 1 (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / ((n + K + 1 : ℕ) : ℝ) ^ 3) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle_term hsum_tele.summable
  refine ⟨hsumm, ?_⟩
  calc ∑' n : ℕ, (1 : ℝ) / ((n + K + 1 : ℕ) : ℝ) ^ 3
      ≤ ∑' n : ℕ, (g n - g (n + 1)) := hsumm.tsum_le_tsum hle_term hsum_tele.summable
    _ = g 0 := hsum_tele.tsum_eq
    _ = 1 / (K : ℝ) ^ 2 := by simp [g]

private noncomputable def B0 : ℝ :=
  1 + 2 * (32 + 2 * (M2 / (4 * Real.pi ^ 2)) ^ 2)

private lemma sobolevTnSq_half_le {N : ℕ} (hN : 2 ≤ N) (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1) :
    let F := fun n : ℕ =>
      (1 + |(((sgn * ((n : ℤ) + 1) : ℤ) : ℝ))|) * ‖hat1 (gN N) ((sgn * ((n : ℤ) + 1) : ℤ) : ℝ)‖ ^ 2
    Summable F ∧ ∑' n : ℕ, F n ≤ 32 + 2 * (M2 / (4 * Real.pi ^ 2)) ^ 2 := by
  intro F
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h4Npos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have habs_sgn : |(sgn : ℝ)| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hk_ne : ∀ n : ℕ, sgn * ((n : ℤ) + 1) ≠ 0 := fun n => by
    rcases hsgn with rfl | rfl <;> omega
  have hbd_small : ∀ n : ℕ, n < 4 * N → F n ≤ 8 / (N : ℝ) := by
    intro n hn
    simp only [F]
    have hk_abs : |(((sgn * ((n : ℤ) + 1) : ℤ) : ℝ))| = (n : ℝ) + 1 := by
      push_cast; rw [abs_mul, habs_sgn, one_mul, abs_of_pos (by positivity)]
    rw [hk_abs, hat1_gN_int_eq hN (hk_ne n), norm_mul, norm_neg]
    have hinv : ‖(1 / (4 * (N : ℝ)) : ℂ)‖ = 1 / (4 * (N : ℝ)) := by
      rw [show (1 / (4 * (N : ℝ)) : ℂ) = ((1 / (4 * (N : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hinv]
    have hhat := bump_hat_bound_one (((sgn * ((n : ℤ) + 1) : ℤ) : ℝ) / (4 * (N : ℝ)))
    have hnorm_le : (1 / (4 * (N : ℝ))) *
        ‖∫ t in (-2 : ℝ)..2,
          Complex.exp (2 * Real.pi * Complex.I *
            (((((sgn * ((n : ℤ) + 1) : ℤ) : ℝ) / (4 * (N : ℝ))) * t : ℝ) : ℂ)) *
            (bump t : ℂ)‖ ≤ 1 / (N : ℝ) := by
      calc _ ≤ (1 / (4 * (N : ℝ))) * 4 := by gcongr
        _ = 1 / (N : ℝ) := by field_simp
    have h1n : 1 + ((n : ℝ) + 1) ≤ 8 * (N : ℝ) := by
      have : (n : ℝ) + 1 ≤ 4 * (N : ℝ) := by exact_mod_cast hn
      linarith
    calc (1 + ((n : ℝ) + 1)) * ((1 / (4 * (N : ℝ))) * _) ^ 2
        ≤ (8 * (N : ℝ)) * (1 / (N : ℝ)) ^ 2 := by
          gcongr
      _ = 8 / (N : ℝ) := by field_simp
  have hbd_tail : ∀ m : ℕ,
      F (m + 4 * N) ≤
        2 * (4 * (N : ℝ)) ^ 2 * (M2 / (4 * Real.pi ^ 2)) ^ 2 *
          ((1 : ℝ) / ((m + 4 * N + 1 : ℕ) : ℝ) ^ 3) := by
    intro m
    simp only [F]
    have hk_abs : |(((sgn * (((m + 4 * N : ℕ) : ℤ) + 1) : ℤ) : ℝ))| =
        ((m + 4 * N + 1 : ℕ) : ℝ) := by
      push_cast; rw [abs_mul, habs_sgn, one_mul, abs_of_pos (by positivity)]
    rw [hk_abs, hat1_gN_int_eq hN (hk_ne (m + 4 * N)), norm_mul, norm_neg]
    have hinv : ‖(1 / (4 * (N : ℝ)) : ℂ)‖ = 1 / (4 * (N : ℝ)) := by
      rw [show (1 / (4 * (N : ℝ)) : ℂ) = ((1 / (4 * (N : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hinv]
    set u : ℝ := (((sgn * (((m + 4 * N : ℕ) : ℤ) + 1) : ℤ) : ℝ)) / (4 * (N : ℝ))
    have hu_ne : u ≠ 0 := by
      apply div_ne_zero _ (ne_of_gt h4Npos)
      exact_mod_cast hk_ne (m + 4 * N)
    have hu_sq : u ^ 2 = (((m + 4 * N + 1 : ℕ) : ℝ) / (4 * (N : ℝ))) ^ 2 := by
      have : |u| = ((m + 4 * N + 1 : ℕ) : ℝ) / (4 * (N : ℝ)) := by
        simp only [u, abs_div, hk_abs, abs_of_pos h4Npos]
      rw [← sq_abs u, this]
    have hhat := bump_hat_bound_two hu_ne
    set K : ℝ := ((m + 4 * N + 1 : ℕ) : ℝ)
    have hKpos : 0 < K := by positivity
    have hK1 : 1 ≤ K := by simp only [K]; exact_mod_cast (by omega : 1 ≤ m + 4 * N + 1)
    have hnorm_le : (1 / (4 * (N : ℝ))) *
        ‖∫ t in (-2 : ℝ)..2,
          Complex.exp (2 * Real.pi * Complex.I * ((u * t : ℝ) : ℂ)) * (bump t : ℂ)‖ ≤
        (4 * (N : ℝ)) * (M2 / (4 * Real.pi ^ 2)) / K ^ 2 := by
      calc _ ≤ (1 / (4 * (N : ℝ))) * (M2 / (4 * Real.pi ^ 2 * u ^ 2)) := by gcongr
        _ = (4 * (N : ℝ)) * (M2 / (4 * Real.pi ^ 2)) / K ^ 2 := by
            rw [hu_sq]; field_simp
    have h1K : 1 + K ≤ 2 * K := by linarith
    calc (1 + K) * ((1 / (4 * (N : ℝ))) * _) ^ 2
        ≤ (2 * K) * ((4 * (N : ℝ)) * (M2 / (4 * Real.pi ^ 2)) / K ^ 2) ^ 2 := by
          gcongr
      _ = 2 * (4 * (N : ℝ)) ^ 2 * (M2 / (4 * Real.pi ^ 2)) ^ 2 * (1 / K ^ 3) := by
          field_simp
  obtain ⟨hsumm_c, hsum_c⟩ := inv_cube_tail_le (4 * N) (by omega)
  have hsumm_shift : Summable (fun m => F (m + 4 * N)) :=
    Summable.of_nonneg_of_le (fun m => by positivity) hbd_tail (hsumm_c.mul_left _)
  have hsumm : Summable F := (summable_nat_add_iff (4 * N)).mp hsumm_shift
  refine ⟨hsumm, ?_⟩
  rw [← hsumm.sum_add_tsum_nat_add (4 * N)]
  have hhead : ∑ n ∈ Finset.range (4 * N), F n ≤ 32 := by
    calc ∑ n ∈ Finset.range (4 * N), F n
        ≤ ∑ _n ∈ Finset.range (4 * N), (8 / (N : ℝ)) :=
          Finset.sum_le_sum fun n hn => hbd_small n (Finset.mem_range.mp hn)
      _ = (4 * (N : ℝ)) * (8 / (N : ℝ)) := by simp
      _ = 32 := by field_simp; ring
  have htail : ∑' m : ℕ, F (m + 4 * N) ≤ 2 * (M2 / (4 * Real.pi ^ 2)) ^ 2 := by
    calc ∑' m : ℕ, F (m + 4 * N)
        ≤ ∑' m : ℕ,
            (2 * (4 * (N : ℝ)) ^ 2 * (M2 / (4 * Real.pi ^ 2)) ^ 2) *
              ((1 : ℝ) / ((m + 4 * N + 1 : ℕ) : ℝ) ^ 3) :=
          hsumm_shift.tsum_le_tsum hbd_tail (hsumm_c.mul_left _)
      _ = (2 * (4 * (N : ℝ)) ^ 2 * (M2 / (4 * Real.pi ^ 2)) ^ 2) *
            ∑' m : ℕ, (1 : ℝ) / ((m + 4 * N + 1 : ℕ) : ℝ) ^ 3 := tsum_mul_left
      _ ≤ (2 * (4 * (N : ℝ)) ^ 2 * (M2 / (4 * Real.pi ^ 2)) ^ 2) *
            (1 / ((4 * N : ℕ) : ℝ) ^ 2) := by
          gcongr
      _ = 2 * (M2 / (4 * Real.pi ^ 2)) ^ 2 := by
          push_cast; field_simp
  linarith

private lemma sobolevTnSq_le_B0 {N : ℕ} (hN : 2 ≤ N) :
    OMA.S_mo_480883.sobolevTnSq (1 / 2) (FN N) ≤ B0 := by
  change OMA.S_mo_480883.sobolevTnSq (1 / 2) (fun x => (gN N (e1 x) : ℂ)) ≤ B0
  rw [sobolevTnSq_eq]
  have hterm0 : (1 + |(0 : ℝ)|) * ‖hat1 (gN N) 0‖ ^ 2 ≤ 1 := by
    simp only [abs_zero, add_zero, one_mul]
    have hle : ‖hat1 (gN N) 0‖ ≤ 1 := by
      unfold hat1
      have hsimp0 : (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((x * 0 : ℝ) : ℂ)) *
          (gN N x : ℂ)) = fun x => (gN N x : ℂ) := by
        ext x; simp
      rw [hsimp0]
      calc ‖∫ x in (0 : ℝ)..1, (gN N x : ℂ)‖
          ≤ ∫ x in (0 : ℝ)..1, ‖(gN N x : ℂ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num)
        _ ≤ ∫ _x in (0 : ℝ)..1, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num)
              ((Complex.continuous_ofReal.comp (gN_contDiff hN).continuous).norm.intervalIntegrable
                (μ := volume) 0 1)
              intervalIntegrable_const ?_
            intro x _
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gN_bounds hN x).1]
            exact (gN_bounds hN x).2
        _ = 1 := by norm_num
    nlinarith [norm_nonneg (hat1 (gN N) 0)]
  obtain ⟨hs_pos, hle_pos⟩ := sobolevTnSq_half_le hN 1 (Or.inl rfl)
  obtain ⟨hs_neg, hle_neg⟩ := sobolevTnSq_half_le hN (-1) (Or.inr rfl)
  have hEqP : (fun n : ℕ =>
      (1 + |(((1 * ((n : ℤ) + 1) : ℤ) : ℝ))|) * ‖hat1 (gN N) ((1 * ((n : ℤ) + 1) : ℤ) : ℝ)‖ ^ 2) =
      (fun n : ℕ =>
      (1 + |(((n : ℤ) + 1 : ℤ) : ℝ)|) * ‖hat1 (gN N) (((n : ℤ) + 1 : ℤ) : ℝ)‖ ^ 2) := by
    ext n; simp only [one_mul]
  have hEqN : (fun n : ℕ =>
      (1 + |((((-1 : ℤ) * ((n : ℤ) + 1) : ℤ) : ℝ))|) *
        ‖hat1 (gN N) (((-1 : ℤ) * ((n : ℤ) + 1) : ℤ) : ℝ)‖ ^ 2) =
      (fun n : ℕ =>
      (1 + |((-((n : ℤ) + 1) : ℤ) : ℝ)|) * ‖hat1 (gN N) ((-((n : ℤ) + 1) : ℤ) : ℝ)‖ ^ 2) := by
    ext n; simp only [neg_one_mul]
  rw [hEqP] at hs_pos hle_pos
  rw [hEqN] at hs_neg hle_neg
  have hsplit := tsum_of_add_one_of_neg_add_one
    (f := fun k : ℤ => (1 + |(k : ℝ)|) * ‖hat1 (gN N) (k : ℝ)‖ ^ 2) hs_pos hs_neg
  calc ∑' k : ℤ, (1 + |(k : ℝ)|) * ‖hat1 (gN N) (k : ℝ)‖ ^ 2
      = (∑' n : ℕ, (1 + |(((n : ℤ) + 1 : ℤ) : ℝ)|) *
          ‖hat1 (gN N) (((n : ℤ) + 1 : ℤ) : ℝ)‖ ^ 2) +
        (1 + |(0 : ℝ)|) * ‖hat1 (gN N) (0 : ℝ)‖ ^ 2 +
        (∑' n : ℕ, (1 + |((-((n : ℤ) + 1) : ℤ) : ℝ)|) *
          ‖hat1 (gN N) ((-((n : ℤ) + 1) : ℤ) : ℝ)‖ ^ 2) := by
        simpa only [Int.cast_zero] using hsplit
    _ ≤ (32 + 2 * (M2 / (4 * Real.pi ^ 2)) ^ 2) + 1 +
        (32 + 2 * (M2 / (4 * Real.pi ^ 2)) ^ 2) :=
        add_le_add (add_le_add hle_pos hterm0) hle_neg
    _ = B0 := by unfold B0; ring

private lemma hat1_gN_integrable {N : ℕ} (hN : 2 ≤ N) :
    Integrable (fun ξ : ℝ => (1 + |ξ|) * ‖hat1 (gN N) ξ‖ ^ 2) volume := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcd2 : ContDiff ℝ 2 (gN N) := (gN_contDiff hN).of_le (by decide)
  have h0 : gN N 0 = 0 := gN_zero_left hN (by positivity)
  have h1 : gN N 1 = 0 := gN_zero_right hN (by
    have : 0 ≤ 1 / (8 * (N : ℝ)) := by positivity
    linarith)
  have hd0 : deriv (gN N) 0 = 0 := by
    have hev : gN N =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (8 * (N : ℝ)))] with t ht
      exact gN_zero_left hN (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  have hd1 : deriv (gN N) 1 = 0 := by
    have hlt1 : 1 - 1 / (8 * (N : ℝ)) < 1 := by
      have : 0 < 1 / (8 * (N : ℝ)) := by positivity
      linarith
    have hev : gN N =ᶠ[𝓝 (1 : ℝ)] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hlt1] with t ht
      exact gN_zero_right hN (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  let C2 : ℝ := ∫ t in (0 : ℝ)..1, ‖deriv (deriv (gN N)) t‖
  have hC2_nn : 0 ≤ C2 := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  have hhat_bd1 : ∀ ξ : ℝ, ‖hat1 (gN N) ξ‖ ≤ 1 := by
    intro ξ
    unfold hat1
    calc ‖∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
            (gN N x : ℂ)‖
        ≤ ∫ x in (0 : ℝ)..1, ‖Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
            (gN N x : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ _x in (0 : ℝ)..1, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const ?_
          · exact ((Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).mul
              (Complex.continuous_ofReal.comp (gN_contDiff hN).continuous)).norm.intervalIntegrable _ _
          · intro x _
            rw [norm_mul, norm_exp_two_pi_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (gN_bounds hN x).1]
            exact (gN_bounds hN x).2
      _ = 1 := by norm_num
  have hhat_bd2 : ∀ ξ : ℝ, ξ ≠ 0 → ‖hat1 (gN N) ξ‖ ≤ C2 / (4 * Real.pi ^ 2 * ξ ^ 2) := by
    intro ξ hξ
    have heq : hat1 (gN N) ξ =
        ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((ξ * t : ℝ) : ℂ)) *
          (gN N t : ℂ) := by
      unfold hat1; congr 1; ext t; ring_nf
    rw [heq]
    exact ibp_two (by norm_num) hcd2 h0 h1 hd0 hd1 hξ
  have hcont_hat : Continuous (hat1 (gN N)) := by
    have hcont2 : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((p.2 * p.1 : ℝ) : ℂ)) * (gN N p.2 : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_snd.mul continuous_fst)))).mul
        (Complex.continuous_ofReal.comp ((gN_contDiff hN).continuous.comp continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 1
  let K : ℝ := max 4 (4 * (C2 / (4 * Real.pi ^ 2)) ^ 2)
  refine (integrable_inv_one_add_sq.const_mul K).mono' ?_ ?_
  · exact ((continuous_const.add continuous_abs).mul
      (hcont_hat.norm.pow 2)).aestronglyMeasurable
  · filter_upwards with ξ
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases h1ξ : |ξ| ≤ 1
    · have hsq : ξ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ξ]
      have hK4 : 4 ≤ K := le_max_left _ _
      have hhat := hhat_bd1 ξ
      calc (1 + |ξ|) * ‖hat1 (gN N) ξ‖ ^ 2
          ≤ 2 * 1 ^ 2 := by gcongr; linarith
        _ = 4 * (1 + 1)⁻¹ := by norm_num
        _ ≤ K * (1 + ξ ^ 2)⁻¹ := by
            gcongr
    · have hgt : 1 < |ξ| := lt_of_not_ge h1ξ
      have hξ0 : ξ ≠ 0 := fun h0' => by simp [h0'] at hgt; linarith
      have hhat := hhat_bd2 ξ hξ0
      have hsq : 1 < ξ ^ 2 := by rw [← sq_abs]; nlinarith
      have h12 : 1 + ξ ^ 2 ≤ 2 * ξ ^ 2 := by linarith
      have h1abs : 1 + |ξ| ≤ 2 * ξ ^ 2 := by
        have : |ξ| ≤ ξ ^ 2 := by rw [← sq_abs]; nlinarith
        linarith
      have hK2 : 4 * (C2 / (4 * Real.pi ^ 2)) ^ 2 ≤ K := le_max_right _ _
      calc (1 + |ξ|) * ‖hat1 (gN N) ξ‖ ^ 2
          ≤ (2 * ξ ^ 2) * (C2 / (4 * Real.pi ^ 2 * ξ ^ 2)) ^ 2 := by gcongr
        _ = 2 * (C2 / (4 * Real.pi ^ 2)) ^ 2 * (ξ ^ 2)⁻¹ := by field_simp
        _ ≤ 4 * (C2 / (4 * Real.pi ^ 2)) ^ 2 * (1 + ξ ^ 2)⁻¹ := by
            have : (ξ ^ 2)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
              rw [inv_le_comm₀ (by positivity) (by positivity)]
              have : (2 * (1 + ξ ^ 2)⁻¹)⁻¹ = (1 + ξ ^ 2) / 2 := by field_simp
              linarith
            have hnn : 0 ≤ (C2 / (4 * Real.pi ^ 2)) ^ 2 := by positivity
            nlinarith
        _ ≤ K * (1 + ξ ^ 2)⁻¹ := by gcongr

private lemma hat1_gN_lower {N : ℕ} (hN : 60 ≤ N) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ N / 20)
    {ξ : ℝ} (hξ1 : (m : ℝ) + 1 / 4 ≤ ξ) (hξ2 : ξ ≤ (m : ℝ) + 3 / 4) :
    1 / (4 * Real.pi * ξ) ≤ ‖hat1 (gN N) ξ‖ := by
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h4Npos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hξ_pos : 0 < ξ := by linarith
  have hξ_ne : ξ ≠ 0 := ne_of_gt hξ_pos
  unfold hat1
  have hcongr : ∫ x in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) * (gN N x : ℂ) =
      ∫ x in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
          (1 - (bump (4 * (N : ℝ) * x) : ℂ) - (bump (4 * (N : ℝ) * (x - 1)) : ℂ)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    simp [gN, hx.1, hx.2]
  rw [hcongr]
  have hint_exp : IntervalIntegrable
      (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ))) volume 0 1 := by
    have : Continuous (fun x : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ))) := by fun_prop
    exact this.intervalIntegrable 0 1
  have hint_b1 : IntervalIntegrable
      (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
        (bump (4 * (N : ℝ) * x) : ℂ)) volume 0 1 := by
    have : Continuous (fun x : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
          (bump (4 * (N : ℝ) * x) : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))).mul
        (Complex.continuous_ofReal.comp (bump.continuous.comp (continuous_const.mul continuous_id)))
    exact this.intervalIntegrable 0 1
  have hint_b2 : IntervalIntegrable
      (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
        (bump (4 * (N : ℝ) * (x - 1)) : ℂ)) volume 0 1 := by
    have : Continuous (fun x : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
          (bump (4 * (N : ℝ) * (x - 1)) : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))).mul
        (Complex.continuous_ofReal.comp (bump.continuous.comp
          (continuous_const.mul (continuous_id.sub continuous_const))))
    exact this.intervalIntegrable 0 1
  have hsplit : (fun x : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
        (1 - (bump (4 * (N : ℝ) * x) : ℂ) - (bump (4 * (N : ℝ) * (x - 1)) : ℂ))) =
      fun x =>
        (Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
            (bump (4 * (N : ℝ) * x) : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
            (bump (4 * (N : ℝ) * (x - 1)) : ℂ) := by
    ext x; ring
  rw [hsplit, intervalIntegral.integral_sub (hint_exp.sub hint_b1) hint_b2,
    intervalIntegral.integral_sub hint_exp hint_b1]
  let A := ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ))
  let E1 := ∫ x in (0 : ℝ)..1,
    Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) * (bump (4 * (N : ℝ) * x) : ℂ)
  let E2 := ∫ x in (0 : ℝ)..1,
    Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
      (bump (4 * (N : ℝ) * (x - 1)) : ℂ)
  have hA_val : A = (Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ)) - 1) /
      (2 * Real.pi * Complex.I * (ξ : ℂ)) := by
    let c : ℂ := 2 * Real.pi * Complex.I * (ξ : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, hξ_ne, or_self, not_false_eq_true]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := (h1.cexp).div_const c
      rw [mul_div_cancel_right₀ _ hc] at h2
      convert h2 using 1
      congr 1; simp only [c, Complex.ofReal_mul]; ring
    simpa [A, c, sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp
  have hA_norm : 1 / (2 * Real.pi * ξ) ≤ ‖A‖ := by
    rw [hA_val, norm_div]
    have hden : ‖(2 : ℂ) * Real.pi * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * ξ := by
      rw [norm_mul, norm_mul, norm_mul]
      simp [abs_of_pos Real.pi_pos, abs_of_pos hξ_pos]
    rw [hden]
    apply div_le_div_of_nonneg_right _ (by positivity)
    set θ : ℝ := 2 * Real.pi * (ξ - (m : ℝ))
    have hθ1 : Real.pi / 2 ≤ θ := by
      simp only [θ]; nlinarith [Real.pi_pos]
    have hθ2 : θ ≤ Real.pi + Real.pi / 2 := by
      simp only [θ]; nlinarith [Real.pi_pos]
    have hcos : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ1 hθ2
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ)) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      have hadd : (2 : ℂ) * Real.pi * Complex.I * (ξ : ℂ) =
          (θ : ℂ) * Complex.I + ((m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [θ]; push_cast; ring
      rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp]
    have hre : (Complex.exp ((θ : ℂ) * Complex.I) - 1).re = Real.cos θ - 1 := by
      simp [Complex.exp_ofReal_mul_I_re]
    have habs := Complex.abs_re_le_norm (Complex.exp ((θ : ℂ) * Complex.I) - 1)
    rw [hre, abs_of_nonpos (by linarith)] at habs
    linarith
  have hE1_norm : ‖E1‖ ≤ 1 / (4 * (N : ℝ)) := by
    let ε : ℝ := 1 / (4 * (N : ℝ))
    have hε0 : 0 ≤ ε := by positivity
    have hε1 : ε ≤ 1 := by
      simp only [ε]; rw [div_le_one h4Npos]; linarith [show (60 : ℝ) ≤ N by exact_mod_cast hN]
    have hcont : Continuous (fun x : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
          (bump (4 * (N : ℝ) * x) : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))).mul
        (Complex.continuous_ofReal.comp (bump.continuous.comp (continuous_const.mul continuous_id)))
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 ε)
      (hcont.intervalIntegrable (μ := volume) ε 1)
    have hzero_tail : ∫ x in ε..1,
        Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
          (bump (4 * (N : ℝ) * x) : ℂ) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun x hx => ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le hε1] at hx
      have hge1 : 1 ≤ |4 * (N : ℝ) * x| := by
        have hmul : 4 * (N : ℝ) * ε ≤ 4 * (N : ℝ) * x := by gcongr; exact hx.1
        have heq : 4 * (N : ℝ) * ε = 1 := by simp only [ε]; field_simp
        rw [abs_of_nonneg (by linarith)]; linarith
      simp [bump_eq_zero hge1]
    show ‖∫ x in (0 : ℝ)..1, _‖ ≤ ε
    rw [← hsp, hzero_tail, add_zero]
    calc ‖∫ x in (0 : ℝ)..ε, _‖
        ≤ ∫ x in (0 : ℝ)..ε, ‖Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
            (bump (4 * (N : ℝ) * x) : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hε0
      _ ≤ ∫ _x in (0 : ℝ)..ε, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on hε0 (hcont.norm.intervalIntegrable _ _)
            intervalIntegrable_const fun x _ => ?_
          rw [norm_mul, norm_exp_two_pi_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg bump.nonneg]
          exact bump.le_one
      _ = ε := by simp
  have hE2_norm : ‖E2‖ ≤ 1 / (4 * (N : ℝ)) := by
    let ε : ℝ := 1 / (4 * (N : ℝ))
    have hε0 : 0 ≤ ε := by positivity
    have hε1 : 0 ≤ 1 - ε := by
      have : ε ≤ 1 := by
        simp only [ε]; rw [div_le_one h4Npos]; linarith [show (60 : ℝ) ≤ N by exact_mod_cast hN]
      linarith
    have hcont : Continuous (fun x : ℝ =>
        Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
          (bump (4 * (N : ℝ) * (x - 1)) : ℂ)) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)))).mul
        (Complex.continuous_ofReal.comp (bump.continuous.comp
          (continuous_const.mul (continuous_id.sub continuous_const))))
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (1 - ε))
      (hcont.intervalIntegrable (μ := volume) (1 - ε) 1)
    have hzero_head : ∫ x in (0 : ℝ)..(1 - ε),
        Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
          (bump (4 * (N : ℝ) * (x - 1)) : ℂ) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun x hx => ?_,
        intervalIntegral.integral_zero]
      rw [Set.uIcc_of_le hε1] at hx
      have hge1 : 1 ≤ |4 * (N : ℝ) * (x - 1)| := by
        have hmul : 4 * (N : ℝ) * (x - 1) ≤ -(4 * (N : ℝ) * ε) := by
          have : x - 1 ≤ -ε := by linarith [hx.2]
          nlinarith
        have heq : 4 * (N : ℝ) * ε = 1 := by simp only [ε]; field_simp
        rw [abs_of_nonpos (by linarith)]; linarith
      simp [bump_eq_zero hge1]
    show ‖∫ x in (0 : ℝ)..1, _‖ ≤ ε
    rw [← hsp, hzero_head, zero_add]
    calc ‖∫ x in (1 - ε)..1, _‖
        ≤ ∫ x in (1 - ε)..1, ‖Complex.exp (2 * Real.pi * Complex.I * ((x * ξ : ℝ) : ℂ)) *
            (bump (4 * (N : ℝ) * (x - 1)) : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ _x in (1 - ε)..1, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on (by linarith) (hcont.norm.intervalIntegrable _ _)
            intervalIntegrable_const fun x _ => ?_
          rw [norm_mul, norm_exp_two_pi_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg bump.nonneg]
          exact bump.le_one
      _ = ε := by simp
  have hrev : ‖A‖ - ‖E1‖ - ‖E2‖ ≤ ‖A - E1 - E2‖ := by
    have h1 : ‖A‖ - ‖E1‖ ≤ ‖A - E1‖ := norm_sub_norm_le A E1
    have h2 : ‖A - E1‖ - ‖E2‖ ≤ ‖(A - E1) - E2‖ := norm_sub_norm_le (A - E1) E2
    linarith
  have hξ_up : ξ ≤ (N : ℝ) / 16 := by
    have hm_le : (m : ℝ) ≤ (N : ℝ) / 20 := by
      have : 20 * m ≤ N := by omega
      have : (20 : ℝ) * m ≤ N := by exact_mod_cast this
      linarith
    have hN60 : (60 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have h14 : 1 / (2 * (N : ℝ)) ≤ 1 / (4 * Real.pi * ξ) := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  calc 1 / (4 * Real.pi * ξ)
      = 1 / (2 * Real.pi * ξ) - 1 / (4 * Real.pi * ξ) := by field_simp; ring
    _ ≤ 1 / (2 * Real.pi * ξ) - 1 / (2 * (N : ℝ)) := by linarith
    _ = 1 / (2 * Real.pi * ξ) - 1 / (4 * (N : ℝ)) - 1 / (4 * (N : ℝ)) := by ring
    _ ≤ ‖A‖ - ‖E1‖ - ‖E2‖ := by linarith
    _ ≤ ‖A - E1 - E2‖ := hrev

private lemma sobolevRnSq_lower {N : ℕ} (hN : 60 ≤ N) :
    (1 / (32 * Real.pi ^ 2)) * ∑ m ∈ Finset.Icc 1 (N / 20), (1 / ((m : ℝ) + 1)) ≤
      OMA.S_mo_480883.sobolevRnSq (1 / 2) (FN N) := by
  have hN2 : 2 ≤ N := by omega
  have hsupp : ∀ x, x ∉ Icc (0 : ℝ) 1 → gN N x = 0 := fun x hx => by
    rw [Set.mem_Icc] at hx
    unfold gN; rw [if_neg hx]
  change (1 / (32 * Real.pi ^ 2)) * ∑ m ∈ Finset.Icc 1 (N / 20), (1 / ((m : ℝ) + 1)) ≤
    OMA.S_mo_480883.sobolevRnSq (1 / 2) (fun x => (gN N (e1 x) : ℂ))
  rw [sobolevRnSq_eq hsupp]
  let F : ℝ → ℝ := fun ξ => (1 + |ξ|) * ‖hat1 (gN N) ξ‖ ^ 2
  have hF_int : Integrable F volume := hat1_gN_integrable hN2
  have hF_nn : ∀ ξ, 0 ≤ F ξ := fun ξ => by positivity
  let S : Finset ℕ := Finset.Icc 1 (N / 20)
  let I : ℕ → Set ℝ := fun m => Icc ((m : ℝ) + 1 / 4) ((m : ℝ) + 3 / 4)
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) I := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro x hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
      linarith [hxa.2, hxb.1]
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hgt
      linarith [hxb.2, hxa.1]
  have hmeas : ∀ m ∈ S, MeasurableSet (I m) := fun _ _ => measurableSet_Icc
  have hU_le : ∫ ξ in (⋃ m ∈ S, I m), F ξ ≤ ∫ ξ, F ξ :=
    setIntegral_le_integral hF_int (Eventually.of_forall hF_nn)
  rw [integral_biUnion_finset S hmeas hdisj (fun m _ => hF_int.integrableOn)] at hU_le
  refine le_trans ?_ hU_le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  have hm1 : 1 ≤ m := hm.1
  have hm2 : m ≤ N / 20 := hm.2
  have hstep : ∀ ξ ∈ I m, (1 / (16 * Real.pi ^ 2)) * (1 / ((m : ℝ) + 1)) ≤ F ξ := by
    intro ξ hξ
    have hlo := hat1_gN_lower hN hm1 hm2 hξ.1 hξ.2
    have hξ_pos : 0 < ξ := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith [hξ.1]
    have hξ_le : ξ ≤ (m : ℝ) + 1 := by linarith [hξ.2]
    have h1 : ξ ≤ 1 + |ξ| := by rw [abs_of_pos hξ_pos]; linarith
    calc (1 / (16 * Real.pi ^ 2)) * (1 / ((m : ℝ) + 1))
        ≤ (1 / (16 * Real.pi ^ 2)) * (1 / ξ) := by gcongr
      _ = ξ * (1 / (4 * Real.pi * ξ)) ^ 2 := by field_simp; ring
      _ ≤ (1 + |ξ|) * ‖hat1 (gN N) ξ‖ ^ 2 := by gcongr
  have hint_const : IntegrableOn (fun _ : ℝ => (1 / (16 * Real.pi ^ 2)) * (1 / ((m : ℝ) + 1)))
      (I m) volume :=
    integrableOn_const (by simp [I, Real.volume_Icc])
  have hmono := setIntegral_mono_on hint_const hF_int.integrableOn measurableSet_Icc hstep
  have hvol : volume.real (I m) = 1 / 2 := by
    simp only [Measure.real, I, Real.volume_Icc,
      show ((m : ℝ) + 3 / 4) - ((m : ℝ) + 1 / 4) = 1 / 2 by ring,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [setIntegral_const, smul_eq_mul, hvol] at hmono
  calc (1 / (32 * Real.pi ^ 2)) * (1 / ((m : ℝ) + 1))
      = (1 / 2) * ((1 / (16 * Real.pi ^ 2)) * (1 / ((m : ℝ) + 1))) := by ring
    _ ≤ ∫ ξ in I m, F ξ := hmono

end OMA.P_mo_480883

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480883.main) := by
  intro h
  obtain ⟨c, C, _, hC, hbound⟩ := h 1 Nat.one_pos (1 / 2) (by norm_num)
  have hdiv : Tendsto (fun K : ℕ => ∑ i ∈ Finset.range K, (1 / ((i : ℝ) + 1))) atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨K, hK⟩ := (hdiv.eventually_gt_atTop (32 * Real.pi ^ 2 * (C * OMA.P_mo_480883.B0) + 1)).exists
  let N : ℕ := max 60 (20 * (K + 1))
  have hN60 : 60 ≤ N := le_max_left _ _
  have hN2 : 2 ≤ N := by omega
  have hNdiv : K + 1 ≤ N / 20 := by
    have : 20 * (K + 1) ≤ N := le_max_right _ _
    omega
  have hupper := (hbound (OMA.P_mo_480883.FN N) (OMA.P_mo_480883.FN_smooth_compact hN2)).2
  have hTn := OMA.P_mo_480883.sobolevTnSq_le_B0 hN2
  have hRn := OMA.P_mo_480883.sobolevRnSq_lower hN60
  have hsum_le : ∑ i ∈ Finset.range K, (1 / ((i : ℝ) + 1)) ≤
      1 + ∑ m ∈ Finset.Icc 1 (N / 20), (1 / ((m : ℝ) + 1)) := by
    have hsplit : ∑ i ∈ Finset.range (N / 20 + 1), (1 / ((i : ℝ) + 1)) =
        1 + ∑ m ∈ Finset.Icc 1 (N / 20), (1 / ((m : ℝ) + 1)) := by
      have hset : Finset.range (N / 20 + 1) = insert 0 (Finset.Icc 1 (N / 20)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp)]
      norm_num
    rw [← hsplit]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun i _ _ => by positivity)
  have hgt : C * OMA.P_mo_480883.B0 <
      (1 / (32 * Real.pi ^ 2)) * ∑ m ∈ Finset.Icc 1 (N / 20), (1 / ((m : ℝ) + 1)) := by
    have hpos : (0 : ℝ) < 32 * Real.pi ^ 2 := by positivity
    rw [one_div_mul_eq_div, lt_div_iff₀ hpos]
    linarith
  have hCB : OMA.S_mo_480883.sobolevRnSq (1 / 2) (OMA.P_mo_480883.FN N) ≤
      C * OMA.P_mo_480883.B0 :=
    hupper.trans (mul_le_mul_of_nonneg_left hTn (le_of_lt hC))
  linarith
