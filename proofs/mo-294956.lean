import OMAStatements.S_mo_294956

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace Real Matrix Pointwise

namespace MO294956

abbrev Space (n : ℕ) := OMA.S_mo_294956.Space n

private noncomputable abbrev γ₁ : Measure ℝ := gaussianReal 0 1

private noncomputable abbrev piGauss (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => γ₁

private instance (n : ℕ) : IsProbabilityMeasure (piGauss n) := by
  dsimp [piGauss, γ₁]
  infer_instance


/-! ### Section 1: 1D Gaussian integration by parts and Poincaré inequality -/

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq]
  exact (integral_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ hg)).symm

private lemma integral_fst_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [IsProbabilityMeasure ν]
    {g : α → ℝ} (hg : AEStronglyMeasurable g μ) :
    ∫ p : α × β, g p.1 ∂(μ.prod ν) = ∫ x, g x ∂μ :=
  integral_comp_mp MeasureTheory.measurePreserving_fst hg

private lemma integral_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [SFinite ν]
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ p : α × β, g p.2 ∂(μ.prod ν) = ∫ y, g y ∂ν :=
  integral_comp_mp MeasureTheory.measurePreserving_snd hg

private lemma continuous_gaussianPDFReal_std : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal
  fun_prop

private lemma γ₁_ac_volume : γ₁ ≪ volume := by
  change gaussianReal 0 1 ≪ volume
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact withDensity_absolutelyContinuous _ _

private lemma lipschitzWith_linear_bound {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) (x : ℝ) :
    |φ x| ≤ |φ 0| + (K : ℝ) * |x| := by
  have h1 := hφ.dist_le_mul x 0
  simp only [Real.dist_eq, sub_zero] at h1
  have h2 : |φ x| - |φ 0| ≤ |φ x - φ 0| := abs_sub_abs_le_abs_sub (φ x) (φ 0)
  linarith

private lemma deriv_norm_le_of_lipschitzWith {K : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith K φ) (x : ℝ) : |deriv φ x| ≤ (K : ℝ) := by
  by_cases hd : DifferentiableAt ℝ φ x
  · have h := norm_deriv_le_of_lipschitz hφ (x₀ := x)
    simpa [Real.norm_eq_abs] using h
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
    exact K.coe_nonneg

private lemma integrable_abs_pow_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Integrable (fun y : ℝ => |y| ^ j * Real.exp (-c * y ^ 2)) volume := by
  have hs : (-1 : ℝ) < (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h1 := (integrable_rpow_mul_exp_neg_mul_sq hc hs).norm
  refine h1.congr (ae_of_all _ fun y => ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_natCast, abs_pow]

private lemma integrable_abs_pow_γ₁ (m : ℕ) :
    Integrable (fun x : ℝ => |x| ^ m) γ₁ := by
  simpa [Real.norm_eq_abs] using (memLp_id_gaussianReal m).integrable_norm_pow'

private lemma integrable_of_lipschitz_mul_pow {K : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith K φ) (k : ℕ) :
    Integrable (fun x : ℝ => |φ x| * |x| ^ k) γ₁ := by
  have hφc : Continuous φ := hφ.continuous
  have hdom : Integrable (fun x : ℝ => |φ 0| * |x| ^ k + (K : ℝ) * |x| ^ (k + 1)) γ₁ :=
    ((integrable_abs_pow_γ₁ k).const_mul _).add ((integrable_abs_pow_γ₁ (k + 1)).const_mul _)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hb := lipschitzWith_linear_bound hφ x
  have h1 : |φ x| * |x| ^ k ≤ (|φ 0| + (K : ℝ) * |x|) * |x| ^ k :=
    mul_le_mul_of_nonneg_right hb (by positivity)
  have h2 : (|φ 0| + (K : ℝ) * |x|) * |x| ^ k = |φ 0| * |x| ^ k + (K : ℝ) * |x| ^ (k + 1) := by
    ring
  linarith

private lemma integrable_lipschitz_γ₁ {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    Integrable φ γ₁ := by
  have h := integrable_of_lipschitz_mul_pow hφ 0
  refine h.mono' hφ.continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp [Real.norm_eq_abs]

private lemma integrable_lipschitz_sq_γ₁ {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    Integrable (fun x => (φ x) ^ 2) γ₁ := by
  have hdom : Integrable (fun x : ℝ => 2 * (|φ 0| ^ 2) + 2 * ((K : ℝ) ^ 2) * |x| ^ 2) γ₁ :=
    (integrable_const _).add ((integrable_abs_pow_γ₁ 2).const_mul _)
  refine hdom.mono' (hφ.continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hb := lipschitzWith_linear_bound hφ x
  have hsq : (φ x) ^ 2 ≤ (|φ 0| + (K : ℝ) * |x|) ^ 2 := by
    rw [← sq_abs (φ x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  nlinarith [sq_nonneg (|φ 0| - (K : ℝ) * |x|)]

private lemma hasDerivAt_gaussianPDFReal_std (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -(t - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) (-x) x := by
    have ha : HasDerivAt (fun t : ℝ => t - 0) 1 x := (hasDerivAt_id x).sub_const 0
    have hb := ((ha.pow 2).neg).div_const (2 * ((1 : ℝ≥0) : ℝ))
    have hval : -(2 * (x - 0) ^ (2 - 1) * 1) / (2 * ((1 : ℝ≥0) : ℝ)) = -x := by
      simp only [NNReal.coe_one]; ring
    exact hval ▸ hb
  have h2 := h1.exp.const_mul (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹
  have hval2 : (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ *
      (Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) * -x) =
      -x * gaussianPDFReal 0 1 x := by
    simp only [gaussianPDFReal]; ring
  exact hval2 ▸ h2

private lemma tendsto_poly_mul_gaussianPDFReal_zero (a b : ℝ) :
    Tendsto (fun M : ℝ => (a + b * M) * gaussianPDFReal 0 1 M) atTop (𝓝 0) := by
  have hsq : Tendsto (fun M : ℝ => M ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  have h1 : Tendsto (fun M : ℝ => M * Real.exp (-(M ^ 2) / 2)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    refine squeeze_zero_norm' (a := fun M : ℝ => M ^ 2 / 2 * Real.exp (-(M ^ 2 / 2))) ?_
      (hexp.comp hsq)
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with M hM
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle : M ≤ M ^ 2 / 2 := by nlinarith
    have heq : -(M ^ 2) / 2 = -(M ^ 2 / 2) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
  have h0 : Tendsto (fun M : ℝ => Real.exp (-(M ^ 2) / 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun M : ℝ => -(M ^ 2) / 2) atTop atBot := by
      have h' := tendsto_neg_atTop_atBot.comp hsq
      refine h'.congr fun M => by simp [neg_div]
    exact Real.tendsto_exp_atBot.comp hneg
  have hcomb : Tendsto (fun M : ℝ => (√(2 * π * (1 : ℝ≥0)))⁻¹ *
      (a * Real.exp (-(M ^ 2) / 2) + b * (M * Real.exp (-(M ^ 2) / 2)))) atTop (𝓝 0) := by
    simpa using ((h0.const_mul a).add (h1.const_mul b)).const_mul (√(2 * π * (1 : ℝ≥0)))⁻¹
  refine hcomb.congr fun M => ?_
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  ring

private lemma gaussianReal_ibp_lipschitz {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    ∫ x, φ x * x ∂γ₁ = ∫ x, deriv φ x ∂γ₁ := by
  have hφc : Continuous φ := hφ.continuous
  have hγ : γ₁ = volume.withDensity (gaussianPDF 0 1) := gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hL : ∫ x, φ x * x ∂γ₁ = ∫ x, φ x * x * gaussianPDFReal 0 1 x := by
    rw [hγ, integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    congr 1; ext x; simp [smul_eq_mul]; ring
  have hR : ∫ x, deriv φ x ∂γ₁ = ∫ x, deriv φ x * gaussianPDFReal 0 1 x := by
    rw [hγ, integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    congr 1; ext x; simp [smul_eq_mul, mul_comm]
  rw [hL, hR]
  have hintL : Integrable (fun x => φ x * x * gaussianPDFReal 0 1 x) volume := by
    let c0 := (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹
    have hdom : Integrable (fun x : ℝ =>
        (c0 * |φ 0|) * (|x| ^ 1 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) +
        (c0 * (K : ℝ)) * (|x| ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2))) volume :=
      ((integrable_abs_pow_exp_neg_mul_sq (by norm_num) 1).const_mul _).add
        ((integrable_abs_pow_exp_neg_mul_sq (by norm_num) 2).const_mul _)
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    have hpdf : gaussianPDFReal 0 1 x = c0 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      simp only [gaussianPDFReal, c0, sub_zero, NNReal.coe_one, mul_one]; congr 2; ring
    rw [hpdf]
    have hb := lipschitzWith_linear_bound hφ x
    have hc0 : 0 ≤ c0 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by positivity
    have h1 : |φ x| * |x| ≤ (|φ 0| + (K : ℝ) * |x|) * |x| :=
      mul_le_mul_of_nonneg_right hb (abs_nonneg x)
    have h2 : |φ x| * |x| * (c0 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) ≤
        (|φ 0| + (K : ℝ) * |x|) * |x| * (c0 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
      mul_le_mul_of_nonneg_right h1 hc0
    linarith [show (|φ 0| + (K : ℝ) * |x|) * |x| * (c0 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
        c0 * |φ 0| * (|x| ^ 1 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) +
        c0 * (K : ℝ) * (|x| ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) by ring]
  have hintR : Integrable (fun x => deriv φ x * gaussianPDFReal 0 1 x) volume := by
    have hpdf := (integrable_gaussianPDFReal 0 1).const_mul (K : ℝ)
    refine hpdf.mono' ((measurable_deriv φ).mul (measurable_gaussianPDFReal 0 1)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    exact mul_le_mul_of_nonneg_right (deriv_norm_le_of_lipschitzWith hφ x)
      (gaussianPDFReal_nonneg 0 1 x)
  have hTendL : Tendsto (fun M : ℝ => ∫ x in (-M)..M, φ x * x * gaussianPDFReal 0 1 x) atTop
      (𝓝 (∫ x, φ x * x * gaussianPDFReal 0 1 x)) :=
    intervalIntegral_tendsto_integral hintL tendsto_neg_atTop_atBot tendsto_id
  have hTendR : Tendsto (fun M : ℝ => ∫ x in (-M)..M, deriv φ x * gaussianPDFReal 0 1 x) atTop
      (𝓝 (∫ x, deriv φ x * gaussianPDFReal 0 1 x)) :=
    intervalIntegral_tendsto_integral hintR tendsto_neg_atTop_atBot tendsto_id
  have hEq : ∀ M : ℝ, (∫ x in (-M)..M, deriv φ x * gaussianPDFReal 0 1 x) -
      (∫ x in (-M)..M, φ x * x * gaussianPDFReal 0 1 x) =
      φ M * gaussianPDFReal 0 1 M - φ (-M) * gaussianPDFReal 0 1 (-M) := by
    intro M
    have hac_φ : AbsolutelyContinuousOnInterval φ (-M) M :=
      (hφ.lipschitzOnWith (s := uIcc (-M) M)).absolutelyContinuousOnInterval
    have hpdf_lip : ∃ L : ℝ≥0, LipschitzOnWith L (gaussianPDFReal 0 1) (uIcc (-M) M) := by
      have hd : ∀ x ∈ uIcc (-M) M, HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x :=
        fun x _ => hasDerivAt_gaussianPDFReal_std x
      have hpdf_c : Continuous (gaussianPDFReal 0 1) := continuous_gaussianPDFReal_std
      have hcont : ContinuousOn (fun x => ‖-x * gaussianPDFReal 0 1 x‖) (uIcc (-M) M) :=
        ((continuous_neg.mul hpdf_c).norm).continuousOn
      obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont
      refine ⟨Real.toNNReal (max C 0), (convex_uIcc (-M) M).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (fun x hx => (hd x hx).hasDerivWithinAt) fun x hx => ?_⟩
      have h1 : ‖-x * gaussianPDFReal 0 1 x‖ ≤ C := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC x hx
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (le_max_right C 0)]
      exact h1.trans (le_max_left C 0)
    obtain ⟨L, hLlip⟩ := hpdf_lip
    have hac_pdf : AbsolutelyContinuousOnInterval (gaussianPDFReal 0 1) (-M) M :=
      hLlip.absolutelyContinuousOnInterval
    have hibp := hac_φ.integral_mul_deriv_eq_deriv_mul hac_pdf
    have hderiv_pdf : ∀ x, deriv (gaussianPDFReal 0 1) x = -x * gaussianPDFReal 0 1 x :=
      fun x => (hasDerivAt_gaussianPDFReal_std x).deriv
    simp_rw [hderiv_pdf] at hibp
    have hneg : ∫ x in (-M)..M, φ x * (-x * gaussianPDFReal 0 1 x) =
        -(∫ x in (-M)..M, φ x * x * gaussianPDFReal 0 1 x) := by
      rw [← intervalIntegral.integral_neg]
      congr 1; ext x; ring
    rw [hneg] at hibp
    linarith
  have hBdry : Tendsto (fun M : ℝ =>
      φ M * gaussianPDFReal 0 1 M - φ (-M) * gaussianPDFReal 0 1 (-M)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun M : ℝ => (|φ 0| + (K : ℝ) * M) * gaussianPDFReal 0 1 M) atTop (𝓝 0) :=
      tendsto_poly_mul_gaussianPDFReal_zero |φ 0| K
    have hp : Tendsto (fun M : ℝ => φ M * gaussianPDFReal 0 1 M) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 M)]
      have hb := lipschitzWith_linear_bound hφ M
      rw [abs_of_nonneg hM] at hb
      exact mul_le_mul_of_nonneg_right hb (gaussianPDFReal_nonneg 0 1 M)
    have hm : Tendsto (fun M : ℝ => φ (-M) * gaussianPDFReal 0 1 (-M)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (-M))]
      have hb := lipschitzWith_linear_bound hφ (-M)
      rw [abs_neg, abs_of_nonneg hM] at hb
      have heven : gaussianPDFReal 0 1 (-M) = gaussianPDFReal 0 1 M := by
        simp [gaussianPDFReal]
      rw [heven]
      exact mul_le_mul_of_nonneg_right hb (gaussianPDFReal_nonneg 0 1 M)
    simpa using hp.sub hm
  have hDiff : Tendsto (fun M : ℝ =>
      (∫ x in (-M)..M, deriv φ x * gaussianPDFReal 0 1 x) -
      (∫ x in (-M)..M, φ x * x * gaussianPDFReal 0 1 x)) atTop
      (𝓝 ((∫ x, deriv φ x * gaussianPDFReal 0 1 x) -
           (∫ x, φ x * x * gaussianPDFReal 0 1 x))) := hTendR.sub hTendL
  simp_rw [hEq] at hDiff
  have hzero := tendsto_nhds_unique hDiff hBdry
  linarith

private lemma measurePreserving_rot_gaussianReal (θ : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ =>
        (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2))
      (γ₁.prod γ₁) (γ₁.prod γ₁) := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.prod
      ((Real.cos θ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (Real.sin θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((-Real.sin θ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (Real.cos θ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hLfun : (L : ℝ × ℝ → ℝ × ℝ) = fun p : ℝ × ℝ =>
      (Real.cos θ * p.1 + Real.sin θ * p.2, -Real.sin θ * p.1 + Real.cos θ * p.2) := by
    funext p; exact Prod.ext (by simp [L]) (by simp [L])
  rw [← hLfun]
  refine ⟨L.measurable, ?_⟩
  apply Measure.ext_of_charFunDual
  ext f
  rw [charFunDual_map L f, IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq]
  have hdual_repr : ∀ (g : StrongDual ℝ (ℝ × ℝ)) (p : ℝ × ℝ),
      g p = g (1, 0) * p.1 + g (0, 1) * p.2 := fun g p => by
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) :=
      Prod.ext (by simp) (by simp)
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hmean1 : ∫ x : ℝ, x ∂γ₁ = 0 := by simp [γ₁]
  have hdual_mean : ∀ g : StrongDual ℝ (ℝ × ℝ), (γ₁.prod γ₁)[g] = 0 := fun g => by
    have hfun : (g : ℝ × ℝ → ℝ) = fun p => g (1, 0) * p.1 + g (0, 1) * p.2 := funext (hdual_repr g)
    rw [hfun]
    have h1 : Integrable (fun p : ℝ × ℝ => g (1, 0) * p.1) (γ₁.prod γ₁) :=
      ((IsGaussian.integrable_id (μ := γ₁)).comp_fst γ₁).const_mul _
    have h2 : Integrable (fun p : ℝ × ℝ => g (0, 1) * p.2) (γ₁.prod γ₁) :=
      ((IsGaussian.integrable_id (μ := γ₁)).comp_snd γ₁).const_mul _
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
      integral_fst_prod (g := fun x : ℝ => x) aestronglyMeasurable_id,
      integral_snd_prod (g := fun y : ℝ => y) aestronglyMeasurable_id]
    change g (1, 0) * (∫ x : ℝ, x ∂γ₁) + g (0, 1) * (∫ x : ℝ, x ∂γ₁) = 0
    rw [hmean1]; ring
  have hdual_var : ∀ g : StrongDual ℝ (ℝ × ℝ),
      Var[g; γ₁.prod γ₁] = (g (1, 0)) ^ 2 + (g (0, 1)) ^ 2 := fun g => by
    rw [variance_eq_integral g.continuous.aemeasurable]
    have hfun : (fun p : ℝ × ℝ => (g p - (γ₁.prod γ₁)[g]) ^ 2) =
        fun p => (g (1, 0) * p.1 + g (0, 1) * p.2) ^ 2 := by
      ext p; rw [hdual_mean g, sub_zero, hdual_repr g]
    rw [hfun]
    have hsq : ∀ p : ℝ × ℝ, (g (1, 0) * p.1 + g (0, 1) * p.2) ^ 2 =
        g (1, 0) ^ 2 * p.1 ^ 2 + 2 * g (1, 0) * g (0, 1) * (p.1 * p.2) +
        g (0, 1) ^ 2 * p.2 ^ 2 := fun p => by ring
    simp_rw [hsq]
    have hx2 : Integrable (fun x : ℝ => x ^ 2) γ₁ := by
      simpa [sq_abs] using integrable_abs_pow_γ₁ 2
    have hx1 : Integrable (fun x : ℝ => x) γ₁ := IsGaussian.integrable_id
    have i1 : Integrable (fun p : ℝ × ℝ => g (1, 0) ^ 2 * p.1 ^ 2) (γ₁.prod γ₁) :=
      (hx2.comp_fst γ₁).const_mul _
    have i2 : Integrable (fun p : ℝ × ℝ => 2 * g (1, 0) * g (0, 1) * (p.1 * p.2)) (γ₁.prod γ₁) :=
      (hx1.mul_prod hx1).const_mul _
    have i3 : Integrable (fun p : ℝ × ℝ => g (0, 1) ^ 2 * p.2 ^ 2) (γ₁.prod γ₁) :=
      (hx2.comp_snd γ₁).const_mul _
    have i12 : Integrable (fun p : ℝ × ℝ =>
        g (1, 0) ^ 2 * p.1 ^ 2 + 2 * g (1, 0) * g (0, 1) * (p.1 * p.2)) (γ₁.prod γ₁) := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hv1 : ∫ x : ℝ, x ^ 2 ∂γ₁ = 1 := by
      have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
      rw [variance_eq_integral aemeasurable_id] at hv
      simpa [γ₁] using hv
    rw [integral_fst_prod (g := fun x : ℝ => x ^ 2) (by fun_prop),
      integral_snd_prod (g := fun x : ℝ => x ^ 2) (by fun_prop),
      integral_prod_mul (f := fun x : ℝ => x) (g := fun y : ℝ => y), hv1, hmean1]
    ring
  have hmL : (∫ x : ℝ × ℝ, ((f.comp L) x : ℂ) ∂(γ₁.prod γ₁)) = 0 := by
    rw [integral_complex_ofReal, hdual_mean (f.comp L)]; simp
  have hmf : (∫ x : ℝ × ℝ, (f x : ℂ) ∂(γ₁.prod γ₁)) = 0 := by
    rw [integral_complex_ofReal, hdual_mean f]; simp
  rw [hmL, hmf, hdual_var, hdual_var]
  congr 2
  have h10 : (f.comp L) (1, 0) = Real.cos θ * f (1, 0) - Real.sin θ * f (0, 1) := by
    have : L (1, 0) = (Real.cos θ) • ((1 : ℝ), (0 : ℝ)) + (-Real.sin θ) • ((0 : ℝ), (1 : ℝ)) :=
      Prod.ext (by simp [L]) (by simp [L])
    simp only [ContinuousLinearMap.comp_apply, this, map_add, map_smul, smul_eq_mul]
    ring
  have h01 : (f.comp L) (0, 1) = Real.sin θ * f (1, 0) + Real.cos θ * f (0, 1) := by
    have : L (0, 1) = (Real.sin θ) • ((1 : ℝ), (0 : ℝ)) + (Real.cos θ) • ((0 : ℝ), (1 : ℝ)) :=
      Prod.ext (by simp [L]) (by simp [L])
    simp only [ContinuousLinearMap.comp_apply, this, map_add, map_smul, smul_eq_mul]
  rw [h10, h01]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hcalc : (Real.cos θ * f (1, 0) - Real.sin θ * f (0, 1)) ^ 2 +
      (Real.sin θ * f (1, 0) + Real.cos θ * f (0, 1)) ^ 2 =
      (f (1, 0) ^ 2 + f (0, 1) ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
  rw [hcalc, hsc, mul_one]

private lemma measurePreserving_rot_fst (θ : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => Real.cos θ * p.1 + Real.sin θ * p.2) (γ₁.prod γ₁) γ₁ := by
  have h1 := measurePreserving_rot_gaussianReal θ
  have h2 : MeasurePreserving Prod.fst (γ₁.prod γ₁) γ₁ := MeasureTheory.measurePreserving_fst
  exact h2.comp h1

private lemma gaussianReal_poincare_C1 {K : ℝ≥0} {φ φ' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt φ (φ' x) x) (hcont : Continuous φ')
    (hbound : ∀ x, |φ' x| ≤ (K : ℝ)) :
    ∫ x, (φ x - ∫ y, φ y ∂γ₁) ^ 2 ∂γ₁ ≤ ∫ x, (φ' x) ^ 2 ∂γ₁ := by
  have hlip : LipschitzWith K φ := lipschitzWith_of_nnnorm_deriv_le
    (fun x => (hd x).differentiableAt) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, (hd x).deriv]
      exact hbound x
  have hφc : Continuous φ := hlip.continuous
  let Φ : ℝ → ℝ := fun θ => ∫ p : ℝ × ℝ, φ p.1 * φ (Real.cos θ * p.1 + Real.sin θ * p.2) ∂(γ₁.prod γ₁)
  let Φ' : ℝ → ℝ := fun θ => ∫ p : ℝ × ℝ, φ p.1 *
    (φ' (Real.cos θ * p.1 + Real.sin θ * p.2) * (-Real.sin θ * p.1 + Real.cos θ * p.2)) ∂(γ₁.prod γ₁)
  have hbound_prod : Integrable (fun p : ℝ × ℝ =>
      |φ p.1| * ((K : ℝ) * (|p.1| + |p.2|))) (γ₁.prod γ₁) := by
    have h1_1d : Integrable (fun x : ℝ => |φ x| * |x|) γ₁ := by
      simpa [pow_one] using integrable_of_lipschitz_mul_pow hlip 1
    have h1 : Integrable (fun p : ℝ × ℝ => (K : ℝ) * (|φ p.1| * |p.1|)) (γ₁.prod γ₁) :=
      (h1_1d.comp_fst γ₁).const_mul _
    have h2 : Integrable (fun p : ℝ × ℝ => (K : ℝ) * (|φ p.1| * |p.2|)) (γ₁.prod γ₁) := by
      have ha : Integrable (fun x : ℝ => |φ x|) γ₁ := by
        simpa [Real.norm_eq_abs] using (integrable_lipschitz_γ₁ hlip).norm
      have hb : Integrable (fun x : ℝ => |x|) γ₁ := by
        simpa [pow_one] using integrable_abs_pow_γ₁ 1
      exact Integrable.const_mul (ha.mul_prod hb) _
    refine (h1.add h2).congr (ae_of_all _ fun p => ?_)
    show (K : ℝ) * (|φ p.1| * |p.1|) + (K : ℝ) * (|φ p.1| * |p.2|) =
      |φ p.1| * ((K : ℝ) * (|p.1| + |p.2|))
    ring
  have hΦ_deriv : ∀ θ : ℝ, HasDerivAt Φ (Φ' θ) θ := fun θ => by
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := γ₁.prod γ₁) (s := Set.univ) (x₀ := θ)
      (F := fun t p => φ p.1 * φ (Real.cos t * p.1 + Real.sin t * p.2))
      (F' := fun t p => φ p.1 * (φ' (Real.cos t * p.1 + Real.sin t * p.2) *
        (-Real.sin t * p.1 + Real.cos t * p.2)))
      (bound := fun p => |φ p.1| * ((K : ℝ) * (|p.1| + |p.2|)))
      Filter.univ_mem
      (Eventually.of_forall fun t => (by fun_prop : Continuous fun p : ℝ × ℝ =>
        φ p.1 * φ (Real.cos t * p.1 + Real.sin t * p.2)).aestronglyMeasurable)
      (by
        have ha_1d : Integrable (fun x : ℝ => |φ x|) γ₁ := by
          simpa [Real.norm_eq_abs] using (integrable_lipschitz_γ₁ hlip).norm
        have ha : Integrable (fun p : ℝ × ℝ => |φ 0| * |φ p.1|) (γ₁.prod γ₁) :=
          (ha_1d.comp_fst γ₁).const_mul _
        have hdom : Integrable (fun p : ℝ × ℝ =>
            |φ p.1| * (|φ 0| + (K : ℝ) * (|p.1| + |p.2|))) (γ₁.prod γ₁) := by
          refine (ha.add hbound_prod).congr (ae_of_all _ fun p => ?_)
          show |φ 0| * |φ p.1| + |φ p.1| * ((K : ℝ) * (|p.1| + |p.2|)) =
            |φ p.1| * (|φ 0| + (K : ℝ) * (|p.1| + |p.2|))
          ring
        refine hdom.mono' (by fun_prop) (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hb := lipschitzWith_linear_bound hlip (Real.cos θ * p.1 + Real.sin θ * p.2)
        have hcs : |Real.cos θ * p.1 + Real.sin θ * p.2| ≤ |p.1| + |p.2| := by
          calc |Real.cos θ * p.1 + Real.sin θ * p.2|
              ≤ |Real.cos θ * p.1| + |Real.sin θ * p.2| := abs_add_le _ _
            _ = |Real.cos θ| * |p.1| + |Real.sin θ| * |p.2| := by rw [abs_mul, abs_mul]
            _ ≤ 1 * |p.1| + 1 * |p.2| := by
                gcongr
                · exact Real.abs_cos_le_one θ
                · exact Real.abs_sin_le_one θ
            _ = |p.1| + |p.2| := by ring
        have hK : (0 : ℝ) ≤ K := K.coe_nonneg
        nlinarith)
      (by fun_prop)
      (ae_of_all _ fun p t _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine mul_le_mul (hbound _) ?_ (abs_nonneg _) K.coe_nonneg
        calc |-Real.sin t * p.1 + Real.cos t * p.2|
            ≤ |-Real.sin t * p.1| + |Real.cos t * p.2| := abs_add_le _ _
          _ = |Real.sin t| * |p.1| + |Real.cos t| * |p.2| := by rw [abs_mul, abs_neg, abs_mul]
          _ ≤ 1 * |p.1| + 1 * |p.2| := by
              gcongr
              · exact Real.abs_sin_le_one t
              · exact Real.abs_cos_le_one t
          _ = |p.1| + |p.2| := by ring)
      hbound_prod
      (ae_of_all _ fun p t _ => by
        have harg : HasDerivAt (fun s => Real.cos s * p.1 + Real.sin s * p.2)
            (-Real.sin t * p.1 + Real.cos t * p.2) t :=
          ((Real.hasDerivAt_cos t).mul_const p.1).add ((Real.hasDerivAt_sin t).mul_const p.2)
        exact ((hd _).comp t harg).const_mul (φ p.1))
    exact hres.2
  have hΦ'_bound : ∀ θ ∈ uIcc (0 : ℝ) (π / 2),
      -Φ' θ ≤ Real.sin θ * ∫ x, (φ' x) ^ 2 ∂γ₁ := by
    intro θ hθ
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at hθ
    have hsin_nonneg : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    have hmp := measurePreserving_rot_gaussianReal (-θ)
    have hrot_eq : Φ' θ = ∫ q : ℝ × ℝ,
        φ (Real.cos θ * q.1 - Real.sin θ * q.2) * (φ' q.1 * q.2) ∂(γ₁.prod γ₁) := by
      have hcomp := integral_comp_mp hmp (g := fun p : ℝ × ℝ =>
        φ p.1 * (φ' (Real.cos θ * p.1 + Real.sin θ * p.2) *
          (-Real.sin θ * p.1 + Real.cos θ * p.2))) (by fun_prop)
      dsimp only [Φ']
      rw [← hcomp]
      congr 1; ext q
      simp only [Real.cos_neg, Real.sin_neg, neg_mul, neg_neg]
      have h1 : Real.cos θ * (Real.cos θ * q.1 + -(Real.sin θ * q.2)) +
          Real.sin θ * (Real.sin θ * q.1 + Real.cos θ * q.2) = q.1 := by
        linear_combination q.1 * Real.sin_sq_add_cos_sq θ
      have h2 : -(Real.sin θ * (Real.cos θ * q.1 + -(Real.sin θ * q.2))) +
          Real.cos θ * (Real.sin θ * q.1 + Real.cos θ * q.2) = q.2 := by
        linear_combination q.2 * Real.sin_sq_add_cos_sq θ
      have h3 : Real.cos θ * q.1 + -(Real.sin θ * q.2) = Real.cos θ * q.1 - Real.sin θ * q.2 := by
        ring
      rw [h1, h2, h3]
    have hint_ibp : Integrable (fun q : ℝ × ℝ =>
        φ (Real.cos θ * q.1 - Real.sin θ * q.2) * (φ' q.1 * q.2)) (γ₁.prod γ₁) := by
      have hx1 : Integrable (fun x : ℝ => |x|) γ₁ := by
        simpa [pow_one] using integrable_abs_pow_γ₁ 1
      have i1 : Integrable (fun q : ℝ × ℝ => (|φ 0| * (K : ℝ)) * |q.2|) (γ₁.prod γ₁) :=
        (hx1.comp_snd γ₁).const_mul _
      have i2 : Integrable (fun q : ℝ × ℝ => ((K : ℝ) ^ 2) * (|q.1| * |q.2|)) (γ₁.prod γ₁) :=
        (hx1.mul_prod hx1).const_mul _
      have i3 : Integrable (fun q : ℝ × ℝ => ((K : ℝ) ^ 2) * |q.2| ^ 2) (γ₁.prod γ₁) :=
        ((integrable_abs_pow_γ₁ 2).comp_snd γ₁).const_mul _
      have hdom : Integrable (fun q : ℝ × ℝ =>
          (|φ 0| + (K : ℝ) * (|q.1| + |q.2|)) * ((K : ℝ) * |q.2|)) (γ₁.prod γ₁) := by
        refine ((i1.add i2).add i3).congr (ae_of_all _ fun q => ?_)
        show (|φ 0| * (K : ℝ)) * |q.2| + ((K : ℝ) ^ 2) * (|q.1| * |q.2|) +
            ((K : ℝ) ^ 2) * |q.2| ^ 2 = (|φ 0| + (K : ℝ) * (|q.1| + |q.2|)) * ((K : ℝ) * |q.2|)
        ring
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right (hbound _) (abs_nonneg _))
        (by positivity) (by positivity)
      have hb := lipschitzWith_linear_bound hlip (Real.cos θ * q.1 - Real.sin θ * q.2)
      have hcs : |Real.cos θ * q.1 - Real.sin θ * q.2| ≤ |q.1| + |q.2| := by
        calc |Real.cos θ * q.1 - Real.sin θ * q.2|
            ≤ |Real.cos θ * q.1| + |Real.sin θ * q.2| := abs_sub _ _
          _ = |Real.cos θ| * |q.1| + |Real.sin θ| * |q.2| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * |q.1| + 1 * |q.2| := by
              gcongr
              · exact Real.abs_cos_le_one θ
              · exact Real.abs_sin_le_one θ
          _ = |q.1| + |q.2| := by ring
      have hK : (0 : ℝ) ≤ K := K.coe_nonneg
      nlinarith
    have hint_prod : Integrable (fun q : ℝ × ℝ =>
        φ' (Real.cos θ * q.1 - Real.sin θ * q.2) * φ' q.1) (γ₁.prod γ₁) := by
      refine (integrable_const ((K : ℝ) ^ 2)).mono' (by fun_prop) (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul (hbound _) (hbound _) (abs_nonneg _) K.coe_nonneg
    have hΦ'_eq : Φ' θ = -Real.sin θ * ∫ q : ℝ × ℝ,
        φ' (Real.cos θ * q.1 - Real.sin θ * q.2) * φ' q.1 ∂(γ₁.prod γ₁) := by
      rw [hrot_eq, integral_prod _ hint_ibp]
      have hinner : ∀ u : ℝ,
          ∫ v : ℝ, φ (Real.cos θ * u - Real.sin θ * v) * (φ' u * v) ∂γ₁ =
          -Real.sin θ * ∫ v : ℝ, φ' (Real.cos θ * u - Real.sin θ * v) * φ' u ∂γ₁ := by
        intro u
        have hpull : (fun v : ℝ => φ (Real.cos θ * u - Real.sin θ * v) * (φ' u * v)) =
            fun v => φ' u * (φ (Real.cos θ * u - Real.sin θ * v) * v) := by ext v; ring
        rw [hpull, integral_const_mul]
        have hlip_u : LipschitzWith K (fun v => φ (Real.cos θ * u - Real.sin θ * v)) := by
          refine LipschitzWith.of_dist_le_mul fun v₁ v₂ => ?_
          have h1 := hlip.dist_le_mul (Real.cos θ * u - Real.sin θ * v₁)
            (Real.cos θ * u - Real.sin θ * v₂)
          simp only [Real.dist_eq] at h1 ⊢
          have hsub : Real.cos θ * u - Real.sin θ * v₁ - (Real.cos θ * u - Real.sin θ * v₂) =
              -Real.sin θ * (v₁ - v₂) := by ring
          rw [hsub, abs_mul, abs_neg] at h1
          have hle : |Real.sin θ| * |v₁ - v₂| ≤ |v₁ - v₂| :=
            mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)
          exact h1.trans (mul_le_mul_of_nonneg_left hle K.coe_nonneg)
        rw [gaussianReal_ibp_lipschitz hlip_u]
        have hderiv_u : ∀ v : ℝ, deriv (fun s => φ (Real.cos θ * u - Real.sin θ * s)) v =
            φ' (Real.cos θ * u - Real.sin θ * v) * (-Real.sin θ) := fun v => by
          have ha : HasDerivAt (fun s => Real.cos θ * u - Real.sin θ * s) (-Real.sin θ) v := by
            have h1 : HasDerivAt (fun s : ℝ => Real.cos θ * u - Real.sin θ * s)
                (0 - Real.sin θ * 1) v :=
              (hasDerivAt_const v (Real.cos θ * u)).sub ((hasDerivAt_id v).const_mul (Real.sin θ))
            simpa using h1
          exact ((hd _).comp v ha).deriv
        simp_rw [hderiv_u]
        have hre : (fun v : ℝ => φ' (Real.cos θ * u - Real.sin θ * v) * -Real.sin θ) =
            fun v => -Real.sin θ * φ' (Real.cos θ * u - Real.sin θ * v) := by ext v; ring
        rw [hre, integral_const_mul, ← mul_assoc, mul_comm (φ' u) (-Real.sin θ), mul_assoc,
          ← integral_const_mul]
        congr 2; ext v; ring
      simp_rw [hinner, integral_const_mul]
      rw [integral_prod _ hint_prod]
    rw [hΦ'_eq, neg_mul, neg_neg]
    refine mul_le_mul_of_nonneg_left ?_ hsin_nonneg
    have h1 : Integrable (fun q : ℝ × ℝ => (φ' (Real.cos θ * q.1 - Real.sin θ * q.2)) ^ 2)
        (γ₁.prod γ₁) := by
      refine (integrable_const ((K : ℝ) ^ 2)).mono' (by fun_prop) (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound _) 2
    have h2 : Integrable (fun q : ℝ × ℝ => (φ' q.1) ^ 2) (γ₁.prod γ₁) := by
      refine (integrable_const ((K : ℝ) ^ 2)).mono' (by fun_prop) (ae_of_all _ fun q => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbound _) 2
    have hle : ∫ q : ℝ × ℝ, φ' (Real.cos θ * q.1 - Real.sin θ * q.2) * φ' q.1 ∂(γ₁.prod γ₁) ≤
        ∫ q : ℝ × ℝ, ((φ' (Real.cos θ * q.1 - Real.sin θ * q.2)) ^ 2 + (φ' q.1) ^ 2) / 2
          ∂(γ₁.prod γ₁) := by
      refine integral_mono hint_prod ((h1.add h2).div_const 2) fun q => ?_
      nlinarith [sq_nonneg (φ' (Real.cos θ * q.1 - Real.sin θ * q.2) - φ' q.1)]
    have heq1 : ∫ q : ℝ × ℝ, (φ' (Real.cos θ * q.1 - Real.sin θ * q.2)) ^ 2 ∂(γ₁.prod γ₁) =
        ∫ x, (φ' x) ^ 2 ∂γ₁ := by
      have hmp' := measurePreserving_rot_fst (-θ)
      have hcomp := integral_comp_mp hmp' (g := fun x => (φ' x) ^ 2) (by fun_prop)
      refine Eq.trans ?_ hcomp
      congr 1; ext q; simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
    have heq2 : ∫ q : ℝ × ℝ, (φ' q.1) ^ 2 ∂(γ₁.prod γ₁) = ∫ x, (φ' x) ^ 2 ∂γ₁ :=
      integral_fst_prod (g := fun x => (φ' x) ^ 2) (by fun_prop)
    rw [integral_div, integral_add h1 h2, heq1, heq2] at hle
    linarith
  have hΦ'_cont : Continuous Φ' := by
    refine continuous_of_dominated
      (bound := fun p : ℝ × ℝ => |φ p.1| * ((K : ℝ) * (|p.1| + |p.2|)))
      (fun θ => (by fun_prop : Continuous fun p : ℝ × ℝ => φ p.1 *
        (φ' (Real.cos θ * p.1 + Real.sin θ * p.2) *
          (-Real.sin θ * p.1 + Real.cos θ * p.2))).aestronglyMeasurable)
      (fun θ => ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine mul_le_mul (hbound _) ?_ (abs_nonneg _) K.coe_nonneg
        calc |-Real.sin θ * p.1 + Real.cos θ * p.2|
            ≤ |-Real.sin θ * p.1| + |Real.cos θ * p.2| := abs_add_le _ _
          _ = |Real.sin θ| * |p.1| + |Real.cos θ| * |p.2| := by rw [abs_mul, abs_neg, abs_mul]
          _ ≤ 1 * |p.1| + 1 * |p.2| := by
              gcongr
              · exact Real.abs_sin_le_one θ
              · exact Real.abs_cos_le_one θ
          _ = |p.1| + |p.2| := by ring)
      hbound_prod
      (ae_of_all _ fun p => by fun_prop)
  have hftc : ∫ θ in (0 : ℝ)..(π / 2), (-Φ' θ) = Φ 0 - Φ (π / 2) := by
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hΦ_deriv θ)
        (hΦ'_cont.intervalIntegrable 0 (π / 2))]
    ring
  have hsin_int : ∫ θ in (0 : ℝ)..(π / 2), Real.sin θ = 1 := by
    simp [integral_sin]
  have hineq : Φ 0 - Φ (π / 2) ≤ ∫ x, (φ' x) ^ 2 ∂γ₁ := by
    rw [← hftc]
    calc ∫ θ in (0 : ℝ)..(π / 2), (-Φ' θ)
        ≤ ∫ θ in (0 : ℝ)..(π / 2), (Real.sin θ * ∫ x, (φ' x) ^ 2 ∂γ₁) := by
          refine intervalIntegral.integral_mono_on (by positivity)
            (hΦ'_cont.neg.intervalIntegrable 0 (π / 2))
            ((Real.continuous_sin.mul continuous_const).intervalIntegrable 0 (π / 2))
            fun θ hθ => hΦ'_bound θ (by rwa [uIcc_of_le (by positivity)])
      _ = (∫ θ in (0 : ℝ)..(π / 2), Real.sin θ) * ∫ x, (φ' x) ^ 2 ∂γ₁ :=
          intervalIntegral.integral_mul_const _ _
      _ = ∫ x, (φ' x) ^ 2 ∂γ₁ := by rw [hsin_int, one_mul]
  have hΦ0 : Φ 0 = ∫ x, (φ x) ^ 2 ∂γ₁ := by
    simp only [Φ, Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero, ← sq]
    exact integral_fst_prod (g := fun x => (φ x) ^ 2) (by fun_prop)
  have hΦpi : Φ (π / 2) = (∫ x, φ x ∂γ₁) ^ 2 := by
    simp only [Φ, Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_mul, sq]
  have hvar : ∫ x, (φ x - ∫ y, φ y ∂γ₁) ^ 2 ∂γ₁ = Φ 0 - Φ (π / 2) := by
    rw [hΦ0, hΦpi]
    set m := ∫ y, φ y ∂γ₁
    have hsq : ∀ x, (φ x - m) ^ 2 = (φ x) ^ 2 - 2 * m * φ x + m ^ 2 := fun x => by ring
    simp_rw [hsq]
    have i1 := integrable_lipschitz_sq_γ₁ hlip
    have i2 := (integrable_lipschitz_γ₁ hlip).const_mul (2 * m)
    have i12 : Integrable (fun x => (φ x) ^ 2 - 2 * m * φ x) γ₁ := i1.sub i2
    have i3 : Integrable (fun _ : ℝ => m ^ 2) γ₁ := integrable_const _
    rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul, m]
    ring
  linarith

private lemma ou_smooth_hasDerivAt {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ)
    {a b : ℝ} (ha_pos : 0 < a) (hb_pos : 0 < b) :
    (∀ x, HasDerivAt (fun x => ∫ z, φ (a * x + b * z) ∂γ₁)
      ((a / b) * ∫ z, φ (a * x + b * z) * z ∂γ₁) x) ∧
    Continuous (fun x => (a / b) * ∫ z, φ (a * x + b * z) * z ∂γ₁) ∧
    (∀ x, (a / b) * ∫ z, φ (a * x + b * z) * z ∂γ₁ =
      a * ∫ z, deriv φ (a * x + b * z) ∂γ₁) := by
  have hφc : Continuous φ := hφ.continuous
  have hpdf_c : Continuous (gaussianPDFReal 0 1) := continuous_gaussianPDFReal_std
  let φab : ℝ → ℝ := fun x => ∫ z, φ (a * x + b * z) ∂γ₁
  let ψ : ℝ → ℝ := fun x => (a / b) * ∫ z, φ (a * x + b * z) * z ∂γ₁
  have hcov : ∀ x : ℝ, φab x =
      ∫ y, φ y * (b⁻¹ * gaussianPDFReal 0 1 ((y - a * x) / b)) := by
    intro x
    dsimp only [φab]
    have hγ : γ₁ = volume.withDensity (gaussianPDF 0 1) :=
      gaussianReal_of_var_ne_zero 0 one_ne_zero
    rw [hγ, integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [smul_eq_mul, toReal_gaussianPDF]
    have hsub := integral_sub_right_eq_self (μ := volume)
      (fun y => φ y * (b⁻¹ * gaussianPDFReal 0 1 ((y - a * x) / b))) (-a * x)
    have hmul := Measure.integral_comp_mul_left
      (fun y => φ (y + a * x) * (b⁻¹ * gaussianPDFReal 0 1 (y / b))) b
    have h1 : ∫ y, φ y * (b⁻¹ * gaussianPDFReal 0 1 ((y - a * x) / b)) =
        ∫ y, φ (y + a * x) * (b⁻¹ * gaussianPDFReal 0 1 (y / b)) := by
      simpa [sub_neg_eq_add, add_sub_cancel_right] using hsub.symm
    rw [h1]
    simp only [abs_of_pos (inv_pos.mpr hb_pos), smul_eq_mul] at hmul
    have h2 : ∫ y, φ (y + a * x) * (b⁻¹ * gaussianPDFReal 0 1 (y / b)) =
        b * ∫ z, φ (b * z + a * x) * (b⁻¹ * gaussianPDFReal 0 1 (b * z / b)) := by
      rw [hmul, ← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul]
    rw [h2, ← integral_const_mul]
    congr 1; ext z
    have hbz : b * z / b = z := mul_div_cancel_left₀ z hb_pos.ne'
    rw [hbz, add_comm (b * z) (a * x)]
    field_simp [hb_pos.ne']
  have hψ_eq : ∀ x : ℝ, ψ x = a * ∫ z, deriv φ (a * x + b * z) ∂γ₁ := by
    intro x
    have hlip_x : LipschitzWith (⟨b, hb_pos.le⟩ * K) (fun z => φ (a * x + b * z)) := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
      have h1 := hφ.dist_le_mul (a * x + b * z₁) (a * x + b * z₂)
      simp only [Real.dist_eq] at h1 ⊢
      have hsub : a * x + b * z₁ - (a * x + b * z₂) = b * (z₁ - z₂) := by ring
      rw [hsub, abs_mul, abs_of_pos hb_pos] at h1
      change |φ (a * x + b * z₁) - φ (a * x + b * z₂)| ≤ (b * (K : ℝ)) * |z₁ - z₂|
      linarith
    have hibp := gaussianReal_ibp_lipschitz hlip_x
    have hderiv_ae : ∀ᵐ z ∂γ₁, deriv (fun s => φ (a * x + b * s)) z =
        deriv φ (a * x + b * z) * b := by
      have hvol_ae : ∀ᵐ y ∂volume, DifferentiableAt ℝ φ y := by
        have hN : ∀ N : ℕ, ∀ᵐ y ∂volume, y ∈ uIcc (-(N : ℝ)) N → DifferentiableAt ℝ φ y :=
          fun N => (hφ.lipschitzOnWith (s := uIcc (-(N : ℝ)) N)).absolutelyContinuousOnInterval.ae_differentiableAt
        filter_upwards [ae_all_iff.mpr hN] with y hy
        obtain ⟨N, hN⟩ := exists_nat_gt |y|
        exact hy N (by rw [uIcc_of_le (by linarith)]; exact abs_le.mp (by linarith))
      have hshift : ∀ᵐ z ∂volume, DifferentiableAt ℝ φ (a * x + b * z) := by
        have h1 : MeasurePreserving (fun z : ℝ => a * x + b * z) volume
            (ENNReal.ofReal b⁻¹ • volume) := by
          refine ⟨by fun_prop, ?_⟩
          have hmap : Measure.map (fun z : ℝ => a * x + b * z) volume =
              Measure.map (fun y : ℝ => a * x + y) (Measure.map (fun z : ℝ => b * z) volume) := by
            rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
          rw [hmap, Real.map_volume_mul_left hb_pos.ne', abs_of_pos (inv_pos.mpr hb_pos),
            Measure.map_smul, (MeasureTheory.measurePreserving_add_left volume (a * x)).map_eq]
        have h0 : volume {y : ℝ | ¬DifferentiableAt ℝ φ y} = 0 := by rwa [ae_iff] at hvol_ae
        set S := toMeasurable volume {y : ℝ | ¬DifferentiableAt ℝ φ y}
        have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
        have hS0 : volume S = 0 := by rwa [measure_toMeasurable]
        have hnull : volume {z : ℝ | ¬DifferentiableAt ℝ φ (a * x + b * z)} = 0 := by
          refine measure_mono_null (t := (fun z : ℝ => a * x + b * z) ⁻¹' S)
            (fun z hz => subset_toMeasurable volume _ hz) ?_
          have hmp := h1.measure_preimage hSm.nullMeasurableSet
          rw [hmp, Measure.smul_apply, hS0, smul_zero]
        rwa [ae_iff]
      filter_upwards [γ₁_ac_volume hshift] with z hz
      have ha' : HasDerivAt (fun s => a * x + b * s) b z := by
        have h : HasDerivAt (fun s : ℝ => a * x + b * s) (0 + b * 1) z :=
          (hasDerivAt_const z (a * x)).add ((hasDerivAt_id z).const_mul b)
        simpa using h
      exact (hz.hasDerivAt.comp z ha').deriv
    dsimp only [ψ]
    rw [hibp, integral_congr_ae hderiv_ae, integral_mul_const]
    field_simp [hb_pos.ne']
  have hderiv : ∀ x : ℝ, HasDerivAt φab (ψ x) x := by
    intro x₀
    have hball : Metric.ball x₀ 1 ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ one_pos
    let F : ℝ → ℝ → ℝ := fun x y => φ y * (b⁻¹ * gaussianPDFReal 0 1 ((y - a * x) / b))
    let F' : ℝ → ℝ → ℝ := fun x y =>
      φ y * ((a / b ^ 2) * ((y - a * x) / b) * gaussianPDFReal 0 1 ((y - a * x) / b))
    set R := a * (|x₀| + 1)
    let C₁ := (a / b ^ 2) * (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (R ^ 2 / (2 * b ^ 2))
    let B : ℝ → ℝ := fun y =>
      (|φ 0| + (K : ℝ) * |y|) * C₁ * ((|y| + R) / b) * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2)
    have hpow : ∀ j : ℕ, Integrable (fun y : ℝ => |y| ^ j * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2))
        volume := fun j => integrable_abs_pow_exp_neg_mul_sq (by positivity) j
    have hB_int : Integrable B volume := by
      have hB_eq : B = fun y =>
          (|φ 0| * C₁ * (R / b)) * (|y| ^ 0 * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2)) +
          ((|φ 0| * C₁ / b + (K : ℝ) * C₁ * (R / b)) *
            (|y| ^ 1 * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2))) +
          ((K : ℝ) * C₁ / b) * (|y| ^ 2 * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2)) := by
        ext y; dsimp [B]; ring
      rw [hB_eq]
      exact (((hpow 0).const_mul _).add ((hpow 1).const_mul _)).add ((hpow 2).const_mul _)
    have hF_int : Integrable (F x₀) volume := by
      let C₀ := b⁻¹ * (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (R ^ 2 / (2 * b ^ 2))
      have hdom : Integrable (fun y =>
          (|φ 0| * C₀) * (|y| ^ 0 * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2)) +
          ((K : ℝ) * C₀) * (|y| ^ 1 * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2))) volume :=
        ((hpow 0).const_mul _).add ((hpow 1).const_mul _)
      refine hdom.mono' (by dsimp [F]; fun_prop) (ae_of_all _ fun y => ?_)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hb_pos),
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
      have hax : |a * x₀| ≤ R := by rw [abs_mul, abs_of_pos ha_pos]; dsimp [R]; nlinarith
      have hsq : y ^ 2 / 2 - R ^ 2 ≤ (y - a * x₀) ^ 2 := by
        have : (a * x₀) ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs (a * x₀)]; exact pow_le_pow_left₀ (abs_nonneg _) hax 2
        nlinarith [sq_nonneg (y - 2 * (a * x₀))]
      have hexp : Real.exp (-((y - a * x₀) / b) ^ 2 / 2) ≤
          Real.exp (R ^ 2 / (2 * b ^ 2)) * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [div_pow]
        have h1 : (y ^ 2 / 2 - R ^ 2) / (2 * b ^ 2) ≤ (y - a * x₀) ^ 2 / (2 * b ^ 2) :=
          div_le_div_of_nonneg_right hsq (by positivity)
        have hbne : (b : ℝ) ≠ 0 := hb_pos.ne'
        have heq1 : -((y - a * x₀) ^ 2 / b ^ 2) / 2 = -((y - a * x₀) ^ 2 / (2 * b ^ 2)) := by ring
        have heq2 : R ^ 2 / (2 * b ^ 2) + -((4 * b ^ 2)⁻¹) * y ^ 2 =
            -((y ^ 2 / 2 - R ^ 2) / (2 * b ^ 2)) := by field_simp [hbne]; ring
        linarith
      have hpdf_eq : gaussianPDFReal 0 1 ((y - a * x₀) / b) =
          (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-((y - a * x₀) / b) ^ 2 / 2) := by
        simp [gaussianPDFReal]
      rw [hpdf_eq]
      have hφy := lipschitzWith_linear_bound hφ y
      calc |φ y| * (b⁻¹ * ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-((y - a * x₀) / b) ^ 2 / 2)))
          ≤ (|φ 0| + (K : ℝ) * |y|) * (b⁻¹ * ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ *
              (Real.exp (R ^ 2 / (2 * b ^ 2)) * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2)))) := by
            gcongr
        _ = (|φ 0| * C₀) * (|y| ^ 0 * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2)) +
            ((K : ℝ) * C₀) * (|y| ^ 1 * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2)) := by
            dsimp [C₀]; ring
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (s := Metric.ball x₀ 1) (x₀ := x₀) (F := F) (F' := F') (bound := B)
      hball
      (Eventually.of_forall fun x => (by dsimp [F]; fun_prop : Continuous (F x)).aestronglyMeasurable)
      hF_int
      (by dsimp [F']; fun_prop)
      (ae_of_all _ fun y x hx => by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have hax : |a * x| ≤ R := by
          rw [abs_mul, abs_of_pos ha_pos]
          have : |x| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub x x₀]
          dsimp [R]; nlinarith
        have hsq : y ^ 2 / 2 - R ^ 2 ≤ (y - a * x) ^ 2 := by
          have : (a * x) ^ 2 ≤ R ^ 2 := by
            rw [← sq_abs (a * x)]; exact pow_le_pow_left₀ (abs_nonneg _) hax 2
          nlinarith [sq_nonneg (y - 2 * (a * x))]
        have hexp : Real.exp (-((y - a * x) / b) ^ 2 / 2) ≤
            Real.exp (R ^ 2 / (2 * b ^ 2)) * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          rw [div_pow]
          have h1 : (y ^ 2 / 2 - R ^ 2) / (2 * b ^ 2) ≤ (y - a * x) ^ 2 / (2 * b ^ 2) :=
            div_le_div_of_nonneg_right hsq (by positivity)
          have hbne : (b : ℝ) ≠ 0 := hb_pos.ne'
          have heq1 : -((y - a * x) ^ 2 / b ^ 2) / 2 = -((y - a * x) ^ 2 / (2 * b ^ 2)) := by ring
          have heq2 : R ^ 2 / (2 * b ^ 2) + -((4 * b ^ 2)⁻¹) * y ^ 2 =
              -((y ^ 2 / 2 - R ^ 2) / (2 * b ^ 2)) := by field_simp [hbne]; ring
          linarith
        have hyx : |(y - a * x) / b| ≤ (|y| + R) / b := by
          rw [abs_div, abs_of_pos hb_pos]
          refine div_le_div_of_nonneg_right ?_ hb_pos.le
          exact (abs_sub y (a * x)).trans (by linarith)
        dsimp only [F', B, C₁]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ a / b ^ 2),
          abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
        have hpdf_eq : gaussianPDFReal 0 1 ((y - a * x) / b) =
            (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-((y - a * x) / b) ^ 2 / 2) := by
          simp [gaussianPDFReal]
        rw [hpdf_eq]
        have hφy := lipschitzWith_linear_bound hφ y
        calc |φ y| * (a / b ^ 2 * |(y - a * x) / b| *
              ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * Real.exp (-((y - a * x) / b) ^ 2 / 2)))
            ≤ (|φ 0| + (K : ℝ) * |y|) * (a / b ^ 2 * ((|y| + R) / b) *
              ((√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ *
                (Real.exp (R ^ 2 / (2 * b ^ 2)) * Real.exp (-((4 * b ^ 2)⁻¹) * y ^ 2)))) := by
              gcongr
          _ = _ := by ring)
      hB_int
      (ae_of_all _ fun y x _ => by
        have harg : HasDerivAt (fun t => (y - a * t) / b) (-a / b) x := by
          have h1 : HasDerivAt (fun t : ℝ => y - a * t) (0 - a * 1) x :=
            (hasDerivAt_const x y).sub ((hasDerivAt_id x).const_mul a)
          have h1' : HasDerivAt (fun t : ℝ => y - a * t) (-a) x := by simpa using h1
          exact h1'.div_const b
        have hk := ((hasDerivAt_gaussianPDFReal_std _).comp x harg).const_mul b⁻¹
        have hF' := hk.const_mul (φ y)
        have hval : φ y * (b⁻¹ * (-((y - a * x) / b) * gaussianPDFReal 0 1 ((y - a * x) / b) *
            (-a / b))) = F' x y := by
          dsimp only [F']; ring
        exact hval ▸ hF')
    have hval : ∫ y, F' x₀ y = ψ x₀ := by
      dsimp only [ψ]
      have hγ : γ₁ = volume.withDensity (gaussianPDF 0 1) :=
        gaussianReal_of_var_ne_zero 0 one_ne_zero
      rw [hγ, integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
      simp only [smul_eq_mul, toReal_gaussianPDF]
      have hsub := integral_sub_right_eq_self (μ := volume) (F' x₀) (-a * x₀)
      have hmul := Measure.integral_comp_mul_left (fun y => F' x₀ (y + a * x₀)) b
      have h1 : ∫ y, F' x₀ y = ∫ y, F' x₀ (y + a * x₀) := by
        simpa [sub_neg_eq_add] using hsub.symm
      rw [h1]
      simp only [abs_of_pos (inv_pos.mpr hb_pos), smul_eq_mul] at hmul
      have h2 : ∫ y, F' x₀ (y + a * x₀) = b * ∫ z, F' x₀ (b * z + a * x₀) := by
        rw [hmul, ← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul]
      rw [h2, ← integral_const_mul, ← integral_const_mul]
      congr 1; ext z
      dsimp only [F']
      have hbz : (b * z + a * x₀ - a * x₀) / b = z := by
        rw [add_sub_cancel_right]; exact mul_div_cancel_left₀ z hb_pos.ne'
      rw [hbz, add_comm (b * z) (a * x₀)]
      field_simp [hb_pos.ne']
    rw [hval] at hres
    have hfun : (fun x => ∫ y, F x y) = φab := by ext x; exact (hcov x).symm
    rw [hfun] at hres
    exact hres.2
  have hψ_cont : Continuous ψ := by
    have hcont_int : Continuous (fun x => ∫ z, φ (a * x + b * z) * z ∂γ₁) := by
      refine continuous_iff_continuousAt.mpr fun x₀ => ?_
      refine continuousAt_of_dominated
        (bound := fun z => (|φ 0| + (K : ℝ) * a * (|x₀| + 1)) * |z| ^ 1 + ((K : ℝ) * b) * |z| ^ 2)
        (Eventually.of_forall fun x => (by fun_prop : Continuous fun z => φ (a * x + b * z) * z).aestronglyMeasurable)
        (by
          filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
          refine ae_of_all _ fun z => ?_
          rw [Metric.mem_ball, Real.dist_eq] at hx
          rw [Real.norm_eq_abs, abs_mul]
          have hb := lipschitzWith_linear_bound hφ (a * x + b * z)
          have h1 : |a * x + b * z| ≤ a * (|x₀| + 1) + b * |z| := by
            have hx1 : |x| ≤ |x₀| + 1 := by linarith [abs_sub_abs_le_abs_sub x x₀]
            calc |a * x + b * z| ≤ |a * x| + |b * z| := abs_add_le _ _
              _ = a * |x| + b * |z| := by rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hb_pos]
              _ ≤ a * (|x₀| + 1) + b * |z| := by gcongr
          have hK : (0 : ℝ) ≤ K := K.coe_nonneg
          have h2 : |φ (a * x + b * z)| ≤ |φ 0| + (K : ℝ) * (a * (|x₀| + 1) + b * |z|) := by nlinarith
          have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg z)
          linarith [show (|φ 0| + (K : ℝ) * (a * (|x₀| + 1) + b * |z|)) * |z| =
              (|φ 0| + (K : ℝ) * a * (|x₀| + 1)) * |z| ^ 1 + ((K : ℝ) * b) * |z| ^ 2 by ring])
        (((integrable_abs_pow_γ₁ 1).const_mul _).add ((integrable_abs_pow_γ₁ 2).const_mul _))
        (ae_of_all _ fun z => by fun_prop)
    exact continuous_const.mul hcont_int
  exact ⟨hderiv, hψ_cont, hψ_eq⟩

private lemma ou_smooth_poincare {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ)
    {a b : ℝ} (ha_pos : 0 < a) (ha_lt : a < 1) (hb_pos : 0 < b) (hab : a ^ 2 + b ^ 2 = 1) :
    ∫ x, ((∫ z, φ (a * x + b * z) ∂γ₁) - ∫ y, (∫ z, φ (a * y + b * z) ∂γ₁) ∂γ₁) ^ 2 ∂γ₁ ≤
    ∫ x, (deriv φ x) ^ 2 ∂γ₁ := by
  let φab : ℝ → ℝ := fun x => ∫ z, φ (a * x + b * z) ∂γ₁
  let ψ : ℝ → ℝ := fun x => (a / b) * ∫ z, φ (a * x + b * z) * z ∂γ₁
  obtain ⟨hderiv, hψ_cont, hψ_eq⟩ := ou_smooth_hasDerivAt hφ ha_pos hb_pos
  have hψ_bound : ∀ x : ℝ, |ψ x| ≤ (K : ℝ) := fun x => by
    dsimp only [ψ]
    rw [hψ_eq x, abs_mul, abs_of_pos ha_pos]
    have h1 : |∫ z, deriv φ (a * x + b * z) ∂γ₁| ≤ ∫ z, (K : ℝ) ∂γ₁ := by
      calc |∫ z, deriv φ (a * x + b * z) ∂γ₁|
          ≤ ∫ z, |deriv φ (a * x + b * z)| ∂γ₁ := abs_integral_le_integral_abs
        _ ≤ ∫ z, (K : ℝ) ∂γ₁ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
              (integrable_const _) (ae_of_all _ fun z => deriv_norm_le_of_lipschitzWith hφ _)
    simp only [integral_const, probReal_univ, one_smul] at h1
    nlinarith [K.coe_nonneg]
  have hc1 := gaussianReal_poincare_C1 hderiv hψ_cont hψ_bound
  have hψ_sq : ∫ x, (ψ x) ^ 2 ∂γ₁ ≤ ∫ x, (deriv φ x) ^ 2 ∂γ₁ := by
    have hj : ∀ x : ℝ, (ψ x) ^ 2 ≤ ∫ z, (deriv φ (a * x + b * z)) ^ 2 ∂γ₁ := fun x => by
      dsimp only [ψ]
      rw [hψ_eq x, mul_pow]
      have ha2 : a ^ 2 ≤ 1 := by nlinarith
      have hjen : (∫ z, deriv φ (a * x + b * z) ∂γ₁) ^ 2 ≤
          ∫ z, (deriv φ (a * x + b * z)) ^ 2 ∂γ₁ := by
        set g : ℝ → ℝ := fun z => deriv φ (a * x + b * z)
        set c := ∫ z, g z ∂γ₁
        have hg1 : Integrable g γ₁ :=
          (integrable_const (K : ℝ)).mono'
            ((measurable_deriv φ).comp (by fun_prop)).aestronglyMeasurable
            (ae_of_all _ fun z => by
              rw [Real.norm_eq_abs]; exact deriv_norm_le_of_lipschitzWith hφ _)
        have hg2 : Integrable (fun z => (g z) ^ 2) γ₁ :=
          (integrable_const ((K : ℝ) ^ 2)).mono'
            (((measurable_deriv φ).comp (by fun_prop)).pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun z => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (deriv_norm_le_of_lipschitzWith hφ _) 2)
        have hnn : 0 ≤ ∫ z, (g z - c) ^ 2 ∂γ₁ := integral_nonneg fun _ => sq_nonneg _
        have hexp : ∀ z, (g z - c) ^ 2 = (g z) ^ 2 - 2 * c * g z + c ^ 2 := fun z => by ring
        simp_rw [hexp] at hnn
        have hg12 : Integrable (fun z => (g z) ^ 2 - 2 * c * g z) γ₁ := hg2.sub (hg1.const_mul _)
        rw [integral_add hg12 (integrable_const _), integral_sub hg2 (hg1.const_mul _),
          integral_const_mul, integral_const] at hnn
        simp only [probReal_univ, one_smul, c] at hnn
        linarith
      have hnn2 : 0 ≤ ∫ z, (deriv φ (a * x + b * z)) ^ 2 ∂γ₁ :=
        integral_nonneg fun _ => sq_nonneg _
      nlinarith [sq_nonneg (∫ z, deriv φ (a * x + b * z) ∂γ₁)]
    have hint_prod : Integrable (fun p : ℝ × ℝ => (deriv φ (a * p.1 + b * p.2)) ^ 2)
        (γ₁.prod γ₁) := by
      refine (integrable_const ((K : ℝ) ^ 2)).mono'
        (((measurable_deriv φ).comp (by fun_prop)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (deriv_norm_le_of_lipschitzWith hφ _) 2
    have hψ2_int : Integrable (fun x => (ψ x) ^ 2) γ₁ := by
      refine (integrable_const ((K : ℝ) ^ 2)).mono' (hψ_cont.pow 2).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bound x) 2
    calc ∫ x, (ψ x) ^ 2 ∂γ₁
        ≤ ∫ x, (∫ z, (deriv φ (a * x + b * z)) ^ 2 ∂γ₁) ∂γ₁ :=
          integral_mono hψ2_int hint_prod.integral_prod_left hj
      _ = ∫ p : ℝ × ℝ, (deriv φ (a * p.1 + b * p.2)) ^ 2 ∂(γ₁.prod γ₁) :=
          (integral_prod _ hint_prod).symm
      _ = ∫ x, (deriv φ x) ^ 2 ∂γ₁ := by
          let θ := Real.arccos a
          have hcos : Real.cos θ = a := Real.cos_arccos (by linarith) (by linarith)
          have hsin : Real.sin θ = b := by
            rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb_pos.le]
          have hmp := measurePreserving_rot_fst θ
          have hcomp := integral_comp_mp hmp (g := fun x => (deriv φ x) ^ 2)
            ((measurable_deriv φ).pow_const 2).aestronglyMeasurable
          refine Eq.trans ?_ hcomp
          congr 1; ext p; simp [hcos, hsin]
  exact hc1.trans hψ_sq

private lemma gaussianReal_poincare {K : ℝ≥0} {φ : ℝ → ℝ} (hφ : LipschitzWith K φ) :
    ∫ x, (φ x - ∫ y, φ y ∂γ₁) ^ 2 ∂γ₁ ≤ ∫ x, (deriv φ x) ^ 2 ∂γ₁ := by
  let α : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
  let β : ℕ → ℝ := fun m => √(1 - (α m) ^ 2)
  have hα_pos : ∀ m, 0 < α m := fun m => by
    dsimp [α]; have : (1 : ℝ) < (m : ℝ) + 2 := by linarith
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hα_lt : ∀ m, α m < 1 := fun m => by
    dsimp [α]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
  have hβ_pos : ∀ m, 0 < β m := fun m =>
    Real.sqrt_pos.mpr (by nlinarith [hα_pos m, hα_lt m])
  have hβ_le : ∀ m, β m ≤ 1 := fun m => by
    dsimp [β]; rw [Real.sqrt_le_one]; nlinarith [hα_pos m]
  have hαβ : ∀ m, (α m) ^ 2 + (β m) ^ 2 = 1 := fun m => by
    dsimp [β]; rw [Real.sq_sqrt (by nlinarith [hα_pos m, hα_lt m])]; ring
  let φs : ℕ → ℝ → ℝ := fun m x => ∫ z, φ (α m * x + β m * z) ∂γ₁
  have hα_lim : Tendsto α atTop (𝓝 1) := by
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
      have hnat := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
      have hcomp := hnat.comp (tendsto_add_atTop_nat 2)
      refine hcomp.congr fun m => by simp [Nat.cast_add]
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h0
    simpa [α] using hsub
  have hβ_lim : Tendsto β atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 1 - (α m) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub (hα_lim.pow 2)
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [β, Function.comp_def] using h2
  have hlip_slice : ∀ m x, LipschitzWith K (fun z => φ (α m * x + β m * z)) := fun m x => by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    have h1 := hφ.dist_le_mul (α m * x + β m * z₁) (α m * x + β m * z₂)
    simp only [Real.dist_eq] at h1 ⊢
    have hs : α m * x + β m * z₁ - (α m * x + β m * z₂) = β m * (z₁ - z₂) := by ring
    rw [hs, abs_mul, abs_of_pos (hβ_pos m)] at h1
    have hle : β m * |z₁ - z₂| ≤ |z₁ - z₂| := mul_le_of_le_one_left (abs_nonneg _) (hβ_le m)
    exact h1.trans (mul_le_mul_of_nonneg_left hle K.coe_nonneg)
  have hpt : ∀ x : ℝ, Tendsto (fun m => φs m x) atTop (𝓝 (φ x)) := fun x => by
    have hbound : ∀ m : ℕ, |φs m x - φ x| ≤
        (K : ℝ) * ((1 - α m) * |x| + β m * ∫ z, |z| ∂γ₁) := fun m => by
      have hsub : φs m x - φ x = ∫ z, (φ (α m * x + β m * z) - φ x) ∂γ₁ := by
        dsimp only [φs]
        rw [integral_sub (integrable_lipschitz_γ₁ (hlip_slice m x)) (integrable_const _)]
        simp [integral_const]
      rw [hsub]
      have hz1 : Integrable (fun z : ℝ => |z|) γ₁ := by
        simpa [pow_one] using integrable_abs_pow_γ₁ 1
      have hdom : Integrable (fun z : ℝ => (K : ℝ) * ((1 - α m) * |x| + β m * |z|)) γ₁ :=
        ((integrable_const _).add (hz1.const_mul _)).const_mul _
      calc |∫ z, (φ (α m * x + β m * z) - φ x) ∂γ₁|
          ≤ ∫ z, |φ (α m * x + β m * z) - φ x| ∂γ₁ := abs_integral_le_integral_abs
        _ ≤ ∫ z, (K : ℝ) * ((1 - α m) * |x| + β m * |z|) ∂γ₁ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom
              (ae_of_all _ fun z => ?_)
            have h1 := hφ.dist_le_mul (α m * x + β m * z) x
            simp only [Real.dist_eq] at h1
            refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
            have hs : α m * x + β m * z - x = -(1 - α m) * x + β m * z := by ring
            rw [hs]
            calc |-(1 - α m) * x + β m * z|
                ≤ |-(1 - α m) * x| + |β m * z| := abs_add_le _ _
              _ = (1 - α m) * |x| + β m * |z| := by
                  rw [abs_mul, abs_neg, abs_of_pos (by linarith [hα_lt m]),
                    abs_mul, abs_of_pos (hβ_pos m)]
        _ = (K : ℝ) * ((1 - α m) * |x| + β m * ∫ z, |z| ∂γ₁) := by
            rw [integral_const_mul, integral_add (integrable_const _) (hz1.const_mul _),
              integral_const, integral_const_mul]
            simp
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => by simpa [Real.norm_eq_abs] using hbound m) ?_
    have h0 : Tendsto (fun m => (K : ℝ) * ((1 - α m) * |x| + β m * ∫ z, |z| ∂γ₁)) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub hα_lim).mul_const |x|
      have h2 := hβ_lim.mul_const (∫ z, |z| ∂γ₁)
      simpa using (h1.add h2).const_mul (K : ℝ)
    exact h0
  have hφs_bound : ∀ m x, |φs m x| ≤ |φ 0| + (K : ℝ) * (|x| + ∫ z, |z| ∂γ₁) := fun m x => by
    have hz1 : Integrable (fun z : ℝ => |z|) γ₁ := by
      simpa [pow_one] using integrable_abs_pow_γ₁ 1
    have hdom : Integrable (fun z : ℝ => |φ 0| + (K : ℝ) * (|x| + |z|)) γ₁ :=
      (integrable_const _).add (((integrable_const _).add hz1).const_mul _)
    have h1 : |φs m x| ≤ ∫ z, |φ (α m * x + β m * z)| ∂γ₁ := abs_integral_le_integral_abs
    refine h1.trans ?_
    have h2 : ∫ z, |φ (α m * x + β m * z)| ∂γ₁ ≤ ∫ z, (|φ 0| + (K : ℝ) * (|x| + |z|)) ∂γ₁ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom
        (ae_of_all _ fun z => ?_)
      have hb := lipschitzWith_linear_bound hφ (α m * x + β m * z)
      have hcs : |α m * x + β m * z| ≤ |x| + |z| := by
        calc |α m * x + β m * z| ≤ |α m * x| + |β m * z| := abs_add_le _ _
          _ = α m * |x| + β m * |z| := by
              rw [abs_mul, abs_mul, abs_of_pos (hα_pos m), abs_of_pos (hβ_pos m)]
          _ ≤ 1 * |x| + 1 * |z| := by gcongr; exact (hα_lt m).le; exact hβ_le m
          _ = |x| + |z| := by ring
      have hK : (0 : ℝ) ≤ K := K.coe_nonneg
      nlinarith
    refine h2.trans_eq ?_
    have hinner : Integrable (fun z : ℝ => (K : ℝ) * (|x| + |z|)) γ₁ :=
      ((integrable_const _).add hz1).const_mul _
    rw [integral_add (integrable_const _) hinner, integral_const, integral_const_mul,
      integral_add (integrable_const _) hz1, integral_const]
    simp
  have hmean_eq : ∀ m, ∫ y, φs m y ∂γ₁ = ∫ y, φ y ∂γ₁ := fun m => by
    dsimp only [φs]
    let θ := Real.arccos (α m)
    have hcos : Real.cos θ = α m := Real.cos_arccos (by linarith [hα_pos m]) (by linarith [hα_lt m])
    have hsin : Real.sin θ = β m := by rw [Real.sin_arccos]
    have hmp := measurePreserving_rot_fst θ
    have hint_p : Integrable (fun p : ℝ × ℝ => φ (α m * p.1 + β m * p.2)) (γ₁.prod γ₁) := by
      have hrew : (fun p : ℝ × ℝ => φ (α m * p.1 + β m * p.2)) =
          φ ∘ (fun p : ℝ × ℝ => Real.cos θ * p.1 + Real.sin θ * p.2) := by
        ext p; simp [hcos, hsin]
      rw [hrew]
      exact hmp.integrable_comp_of_integrable (integrable_lipschitz_γ₁ hφ)
    rw [← integral_prod _ hint_p]
    have hcomp := integral_comp_mp hmp (g := φ) hφ.continuous.aestronglyMeasurable
    refine Eq.trans ?_ hcomp
    congr 1; ext p; simp [hcos, hsin]
  have hφs_lip : ∀ m, LipschitzWith K (φs m) := fun m => by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    simp only [Real.dist_eq, φs]
    have hsub : (∫ z, φ (α m * x₁ + β m * z) ∂γ₁) - (∫ z, φ (α m * x₂ + β m * z) ∂γ₁) =
        ∫ z, (φ (α m * x₁ + β m * z) - φ (α m * x₂ + β m * z)) ∂γ₁ :=
      (integral_sub (integrable_lipschitz_γ₁ (hlip_slice m x₁))
        (integrable_lipschitz_γ₁ (hlip_slice m x₂))).symm
    rw [hsub]
    calc |∫ z, (φ (α m * x₁ + β m * z) - φ (α m * x₂ + β m * z)) ∂γ₁|
        ≤ ∫ z, |φ (α m * x₁ + β m * z) - φ (α m * x₂ + β m * z)| ∂γ₁ := abs_integral_le_integral_abs
      _ ≤ ∫ _z, (K : ℝ) * |x₁ - x₂| ∂γ₁ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun z => ?_)
          have h1 := hφ.dist_le_mul (α m * x₁ + β m * z) (α m * x₂ + β m * z)
          simp only [Real.dist_eq] at h1
          have hs : α m * x₁ + β m * z - (α m * x₂ + β m * z) = α m * (x₁ - x₂) := by ring
          rw [hs, abs_mul, abs_of_pos (hα_pos m)] at h1
          have hle : α m * |x₁ - x₂| ≤ |x₁ - x₂| :=
            mul_le_of_le_one_left (abs_nonneg _) (hα_lt m).le
          exact h1.trans (mul_le_mul_of_nonneg_left hle K.coe_nonneg)
      _ = (K : ℝ) * |x₁ - x₂| := by simp [integral_const]
  set μφ := ∫ y, φ y ∂γ₁
  have hvar_lim : Tendsto (fun m => ∫ x, (φs m x - μφ) ^ 2 ∂γ₁) atTop
      (𝓝 (∫ x, (φ x - μφ) ^ 2 ∂γ₁)) := by
    let C₀ := |φ 0| + (K : ℝ) * (∫ z, |z| ∂γ₁) + |μφ|
    refine tendsto_integral_of_dominated_convergence
      (bound := fun x => 2 * C₀ ^ 2 + 2 * (K : ℝ) ^ 2 * |x| ^ 2)
      (fun m => (((hφs_lip m).continuous.sub continuous_const).pow 2).aestronglyMeasurable)
      ((integrable_const _).add ((integrable_abs_pow_γ₁ 2).const_mul _))
      (fun m => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |φs m x - μφ| ≤ C₀ + (K : ℝ) * |x| := by
          have hb := hφs_bound m x
          have htri := abs_sub (φs m x) μφ
          dsimp [C₀]; linarith
        have hsq : (φs m x - μφ) ^ 2 ≤ (C₀ + (K : ℝ) * |x|) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        nlinarith [sq_nonneg (C₀ - (K : ℝ) * |x|)])
      (ae_of_all _ fun x => ((hpt x).sub_const μφ).pow 2)
  refine le_of_tendsto hvar_lim (Eventually.of_forall fun m => ?_)
  have := ou_smooth_poincare hφ (hα_pos m) (hα_lt m) (hβ_pos m) (hαβ m)
  rwa [hmean_eq m] at this

/-! ### Section 2: Product Gaussian Poincaré inequality by tensorization -/

private lemma piFinSuccAbove_symm_self {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, y) i = t :=
  Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => ℝ) i t y

private lemma piFinSuccAbove_symm_succAbove {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ)
    (j : Fin n) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, y) (i.succAbove j) = y j :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => ℝ) i t y j

private lemma piFinSuccAbove_symm_update {n : ℕ} (i : Fin (n + 1)) (t u : ℝ) (y : Fin n → ℝ) :
    Function.update ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (t, y)) i u =
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm (u, y) := by
  ext k
  refine Fin.succAboveCases i ?_ ?_ k
  · rw [Function.update_self, piFinSuccAbove_symm_self]
  · intro j
    rw [Function.update_of_ne (Fin.succAbove_ne i j),
      piFinSuccAbove_symm_succAbove, piFinSuccAbove_symm_succAbove]

private lemma update_eq_piFinSuccAbove_symm {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) (u : ℝ) :
    Function.update x i u =
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
      (u, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i x).2) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hx : x = e.symm ((e x).1, (e x).2) := (e.symm_apply_apply x).symm
  conv_lhs => rw [hx]
  exact piFinSuccAbove_symm_update i (e x).1 u (e x).2

private lemma cons_update_zero {n : ℕ} (t s : ℝ) (x : Fin n → ℝ) :
    Function.update (Fin.cons (α := fun _ => ℝ) t x) 0 s = Fin.cons (α := fun _ => ℝ) s x := by
  ext k; refine Fin.cases ?_ ?_ k
  · simp
  · intro j; rw [Function.update_of_ne (Fin.succ_ne_zero j), Fin.cons_succ, Fin.cons_succ]

private lemma cons_update_succ {n : ℕ} (t : ℝ) (x : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    Function.update (Fin.cons (α := fun _ => ℝ) t x) i.succ s =
      Fin.cons (α := fun _ => ℝ) t (Function.update x i s) := by
  ext k; refine Fin.cases ?_ ?_ k
  · rw [Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.cons_zero, Fin.cons_zero]
  · intro j
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne (fun h => hji (Fin.succ_injective _ h)), Fin.cons_succ,
        Fin.cons_succ, Function.update_of_ne hji]

private lemma coord_lip_total_bound {n : ℕ} {K : ℝ≥0} {G : (Fin n → ℝ) → ℝ}
    (hG : ∀ i z, LipschitzWith K (fun t => G (Function.update z i t))) (z w : Fin n → ℝ) :
    |G z - G w| ≤ (K : ℝ) * ∑ i : Fin n, |z i - w i| := by
  induction n with
  | zero =>
    have hzw : z = w := Subsingleton.elim z w
    simp [hzw]
  | succ n ih =>
    let z' : Fin (n + 1) → ℝ := Function.update z 0 (w 0)
    have h0 : |G z - G z'| ≤ (K : ℝ) * |z 0 - w 0| := by
      have h := (hG 0 z).dist_le_mul (z 0) (w 0)
      simpa [Real.dist_eq, z', Function.update_eq_self] using h
    let G' : (Fin n → ℝ) → ℝ := fun u => G (Fin.cons (w 0) u)
    have hG' : ∀ i u, LipschitzWith K (fun t => G' (Function.update u i t)) := fun i u => by
      have h := hG i.succ (Fin.cons (w 0) u)
      have heq : (fun t => G' (Function.update u i t)) =
          fun t => G (Function.update (Fin.cons (w 0) u) i.succ t) := by
        ext t; dsimp [G']; rw [cons_update_succ]
      rwa [heq]
    have hz' : z' = Fin.cons (w 0) (Fin.tail z) := by
      ext k; refine Fin.cases ?_ ?_ k
      · simp [z']
      · intro j; dsimp only [z']; rw [Function.update_of_ne (Fin.succ_ne_zero j), Fin.cons_succ]; rfl
    have hw : w = Fin.cons (w 0) (Fin.tail w) := by
      ext k; refine Fin.cases ?_ ?_ k
      · simp
      · intro j; rw [Fin.cons_succ]; rfl
    have hrest := ih hG' (Fin.tail z) (Fin.tail w)
    rw [Fin.sum_univ_succ]
    have htri : |G z - G w| ≤ |G z - G z'| + |G z' - G w| := by
      have := abs_add_le (G z - G z') (G z' - G w)
      simpa [sub_add_sub_cancel] using this
    have hrest' : |G z' - G w| ≤ (K : ℝ) * ∑ i : Fin n, |z i.succ - w i.succ| := by
      rw [hz', hw]
      exact hrest
    nlinarith

private lemma coord_lip_continuous {n : ℕ} {K : ℝ≥0} {G : (Fin n → ℝ) → ℝ}
    (hG : ∀ i z, LipschitzWith K (fun t => G (Function.update z i t))) : Continuous G := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε / ((K : ℝ) * n + 1), by positivity, fun w hw => ?_⟩
  rw [Real.dist_eq]
  have h1 := coord_lip_total_bound hG w z
  have hsum : ∑ i : Fin n, |w i - z i| ≤ (n : ℝ) * dist w z := by
    calc ∑ i : Fin n, |w i - z i|
        ≤ ∑ _i : Fin n, dist w z := Finset.sum_le_sum fun i _ => by
          simpa [Real.dist_eq] using dist_le_pi_dist w z i
      _ = (n : ℝ) * dist w z := by simp
  have h2 : (K : ℝ) * ∑ i : Fin n, |w i - z i| ≤ (K : ℝ) * n * dist w z := by
    calc (K : ℝ) * ∑ i : Fin n, |w i - z i|
        ≤ (K : ℝ) * ((n : ℝ) * dist w z) := mul_le_mul_of_nonneg_left hsum K.coe_nonneg
      _ = (K : ℝ) * n * dist w z := by ring
  have h3 : (K : ℝ) * n * dist w z < ((K : ℝ) * n + 1) * (ε / ((K : ℝ) * n + 1)) := by
    have hpos : 0 < (K : ℝ) * n + 1 := by positivity
    nlinarith [dist_nonneg (x := w) (y := z)]
  have h4 : ((K : ℝ) * n + 1) * (ε / ((K : ℝ) * n + 1)) = ε :=
    mul_div_cancel₀ ε (by positivity)
  linarith

private lemma coord_lip_memLp_two {n : ℕ} {K : ℝ≥0} {G : (Fin n → ℝ) → ℝ}
    (hG : ∀ i z, LipschitzWith K (fun t => G (Function.update z i t))) :
    MemLp G 2 (piGauss n) := by
  have hcoord : ∀ i : Fin n, MemLp (fun z : Fin n → ℝ => |z i|) 2 (piGauss n) := fun i => by
    have hmp : MeasurePreserving (Function.eval i) (piGauss n) γ₁ :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin n => γ₁) i
    have h2 : MemLp (fun t : ℝ => |t|) 2 γ₁ := (memLp_id_gaussianReal 2).norm
    exact h2.comp_measurePreserving hmp
  have hsum : MemLp (fun z : Fin n → ℝ => |G 0| + (K : ℝ) * ∑ i : Fin n, |z i|) 2 (piGauss n) := by
    have hs : MemLp (fun z : Fin n → ℝ => ∑ i : Fin n, |z i|) 2 (piGauss n) :=
      memLp_finsetSum Finset.univ fun i _ => hcoord i
    exact (memLp_const |G 0|).add (hs.const_mul (K : ℝ))
  refine hsum.mono' (coord_lip_continuous hG).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  have hb := coord_lip_total_bound hG z 0
  simp only [Pi.zero_apply, sub_zero] at hb
  linarith [abs_sub_abs_le_abs_sub (G z) (G 0)]

private lemma coord_lip_measurable_deriv {n : ℕ} {K : ℝ≥0} {G : (Fin n → ℝ) → ℝ}
    (hG : ∀ i z, LipschitzWith K (fun t => G (Function.update z i t))) (i : Fin n) :
    Measurable (fun z : Fin n → ℝ => deriv (fun t => G (Function.update z i t)) (z i)) := by
  have hcont : Continuous (Function.uncurry fun (z : Fin n → ℝ) (t : ℝ) => G (Function.update z i t)) := by
    refine (coord_lip_continuous hG).comp ?_
    rw [continuous_pi_iff]
    intro j
    by_cases hji : j = i
    · subst hji; simpa [Function.update] using continuous_snd
    · have : (fun p : (Fin n → ℝ) × ℝ => Function.update p.1 i p.2 j) = fun p => p.1 j := by
        ext p; simp [Function.update_of_ne hji]
      rw [this]; exact (continuous_apply j).comp continuous_fst
  have hm := measurable_deriv_with_param hcont
  exact hm.comp (measurable_id.prodMk (measurable_pi_apply i))

private lemma coord_lip_integrable_deriv_sq {n : ℕ} {K : ℝ≥0} {G : (Fin n → ℝ) → ℝ}
    (hG : ∀ i z, LipschitzWith K (fun t => G (Function.update z i t))) (i : Fin n) :
    Integrable (fun z => (deriv (fun t => G (Function.update z i t)) (z i)) ^ 2) (piGauss n) := by
  refine (integrable_const ((K : ℝ) ^ 2)).mono'
    ((coord_lip_measurable_deriv hG i).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (deriv_norm_le_of_lipschitzWith (hG i z) (z i)) 2

private lemma tensor_coord_bound {m : ℕ} {K : ℝ≥0} {G : (Fin (m + 2) → ℝ) → ℝ}
    (hG : ∀ i z, LipschitzWith K (fun t => G (Function.update z i t)))
    (j : Fin (m + 1)) :
    let H : (Fin (m + 1) → ℝ) → ℝ := fun x => ∫ t, G (Fin.cons t x) ∂γ₁
    ∫ x, (deriv (fun s => H (Function.update x j s)) (x j)) ^ 2 ∂piGauss (m + 1) ≤
    ∫ z, (deriv (fun s => G (Function.update z j.succ s)) (z j.succ)) ^ 2 ∂piGauss (m + 2) := by
  dsimp only
  let H : (Fin (m + 1) → ℝ) → ℝ := fun x => ∫ t, G (Fin.cons t x) ∂γ₁
  have hH_lip : ∀ r x, LipschitzWith K (fun s => H (Function.update x r s)) := by
    intro r x
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ => ?_
    simp only [Real.dist_eq, H]
    have hint_s : ∀ s, Integrable (fun t => G (Fin.cons t (Function.update x r s))) γ₁ := fun s => by
      refine integrable_lipschitz_γ₁ (K := K) ?_
      have h := hG 0 (Fin.cons 0 (Function.update x r s))
      have heq : (fun t => G (Fin.cons t (Function.update x r s))) =
          fun t => G (Function.update (Fin.cons 0 (Function.update x r s)) 0 t) := by
        ext t; rw [cons_update_zero]
      rwa [heq]
    rw [← integral_sub (hint_s s₁) (hint_s s₂)]
    calc |∫ t, (G (Fin.cons t (Function.update x r s₁)) -
            G (Fin.cons t (Function.update x r s₂))) ∂γ₁|
        ≤ ∫ t, |G (Fin.cons t (Function.update x r s₁)) -
            G (Fin.cons t (Function.update x r s₂))| ∂γ₁ := abs_integral_le_integral_abs
      _ ≤ ∫ _t, (K : ℝ) * |s₁ - s₂| ∂γ₁ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (integrable_const _) (ae_of_all _ fun t => ?_)
          have h := (hG r.succ (Fin.cons t x)).dist_le_mul s₁ s₂
          rw [Real.dist_eq, Real.dist_eq, cons_update_succ, cons_update_succ] at h
          exact h
      _ = (K : ℝ) * |s₁ - s₂| := by simp [integral_const]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) 0
  have hmp : MeasurePreserving e (piGauss (m + 2)) (γ₁.prod (piGauss (m + 1))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => γ₁) 0
  have he_symm : ∀ (t : ℝ) (x : Fin (m + 1) → ℝ), e.symm (t, x) = Fin.cons t x := fun t x => by
    ext k; refine Fin.cases ?_ ?_ k
    · exact piFinSuccAbove_symm_self 0 t x
    · intro r; exact piFinSuccAbove_symm_succAbove 0 t x r
  let ej := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have hmpj : MeasurePreserving ej (piGauss (m + 1)) (γ₁.prod (piGauss m)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => γ₁) j
  -- Slice inequality for fixed y : Fin m → ℝ
  have hslice : ∀ y : Fin m → ℝ,
      ∫ s, (deriv (fun u => H (ej.symm (u, y))) s) ^ 2 ∂γ₁ ≤
      ∫ s, (∫ t, (deriv (fun u => G (Fin.cons t (ej.symm (u, y)))) s) ^ 2 ∂γ₁) ∂γ₁ := by
    intro y
    let φ : ℝ → ℝ := fun u => H (ej.symm (u, y))
    let g : ℝ → ℝ → ℝ := fun t u => deriv (fun v => G (Fin.cons t (ej.symm (v, y)))) u
    let ψ : ℝ → ℝ := fun u => ∫ t, g t u ∂γ₁
    have hcont_Gty : Continuous (Function.uncurry fun (t : ℝ) (u : ℝ) =>
        G (Fin.cons t (ej.symm (u, y)))) := by
      refine (coord_lip_continuous hG).comp ?_
      rw [continuous_pi_iff]
      intro k
      refine Fin.cases ?_ ?_ k
      · simpa using continuous_fst
      · intro r
        refine Fin.succAboveCases j ?_ ?_ r
        · have : (fun p : ℝ × ℝ => Fin.cons (α := fun _ => ℝ) p.1 (ej.symm (p.2, y)) j.succ) =
              fun p => p.2 := by
            ext p; rw [Fin.cons_succ]; exact piFinSuccAbove_symm_self j p.2 y
          rw [this]; exact continuous_snd
        · intro r'
          have : (fun p : ℝ × ℝ =>
              Fin.cons (α := fun _ => ℝ) p.1 (ej.symm (p.2, y)) (j.succAbove r').succ) =
              fun _ => y r' := by
            ext p; rw [Fin.cons_succ]; exact piFinSuccAbove_symm_succAbove j p.2 y r'
          rw [this]; exact continuous_const
    have hg_meas : Measurable (Function.uncurry g) := measurable_deriv_with_param hcont_Gty
    have hlip_Gty : ∀ t, LipschitzWith K (fun v => G (Fin.cons t (ej.symm (v, y)))) := fun t => by
      have h := hG j.succ (Fin.cons t (ej.symm (0, y)))
      have heq : (fun v => G (Fin.cons t (ej.symm (v, y)))) =
          fun v => G (Function.update (Fin.cons t (ej.symm (0, y))) j.succ v) := by
        ext v; rw [cons_update_succ, piFinSuccAbove_symm_update]
      rwa [heq]
    have hg_bound : ∀ t u, |g t u| ≤ (K : ℝ) := fun t u =>
      deriv_norm_le_of_lipschitzWith (hlip_Gty t) u
    have hφ_eq_int : ∀ s : ℝ, φ s - φ 0 = ∫ u in (0 : ℝ)..s, ψ u := by
      intro s
      have hint_t : ∀ u, Integrable (fun t => G (Fin.cons t (ej.symm (u, y)))) γ₁ := fun u => by
        refine integrable_lipschitz_γ₁ (K := K) ?_
        have h := hG 0 (Fin.cons 0 (ej.symm (u, y)))
        have heq : (fun t => G (Fin.cons t (ej.symm (u, y)))) =
            fun t => G (Function.update (Fin.cons 0 (ej.symm (u, y))) 0 t) := by
          ext t; rw [cons_update_zero]
        rwa [heq]
      dsimp only [φ, H]
      rw [← integral_sub (hint_t s) (hint_t 0)]
      have hftc_t : ∀ t : ℝ, G (Fin.cons t (ej.symm (s, y))) -
          G (Fin.cons t (ej.symm (0, y))) = ∫ u in (0 : ℝ)..s, g t u := fun t =>
        (((hlip_Gty t).lipschitzOnWith (s := uIcc 0 s)).absolutelyContinuousOnInterval.integral_deriv_eq_sub).symm
      simp_rw [hftc_t]
      have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) s)) := ⟨by simp⟩
      have hint_prod : Integrable (Function.uncurry g)
          (γ₁.prod (volume.restrict (uIoc (0 : ℝ) s))) := by
        refine (integrable_const (K : ℝ)).mono' hg_meas.aestronglyMeasurable
          (ae_of_all _ fun p => ?_)
        rw [Real.norm_eq_abs]; exact hg_bound p.1 p.2
      rcases le_total (0 : ℝ) s with hs | hs
      · rw [intervalIntegral.integral_of_le hs]
        simp_rw [intervalIntegral.integral_of_le hs]
        rw [uIoc_of_le hs] at hint_prod
        exact MeasureTheory.integral_integral_swap hint_prod
      · rw [intervalIntegral.integral_of_ge hs]
        simp_rw [intervalIntegral.integral_of_ge hs, integral_neg]
        rw [uIoc_of_ge hs] at hint_prod
        rw [MeasureTheory.integral_integral_swap hint_prod]
    have hψ_meas : Measurable ψ := hg_meas.stronglyMeasurable.integral_prod_left'.measurable
    have hψ_bound : ∀ u, |ψ u| ≤ (K : ℝ) := fun u => by
      calc |∫ t, g t u ∂γ₁| ≤ ∫ t, |g t u| ∂γ₁ := abs_integral_le_integral_abs
        _ ≤ ∫ _t, (K : ℝ) ∂γ₁ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
              (integrable_const _) (ae_of_all _ fun t => hg_bound t u)
        _ = (K : ℝ) := by simp [integral_const]
    have hψ_loc : LocallyIntegrable ψ volume := by
      intro x
      refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
      refine (integrableOn_const (C := (K : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
        hψ_meas.aestronglyMeasurable (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hψ_bound u)
    have hae_vol : ∀ᵐ s ∂volume, deriv φ s = ψ s := by
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hψ_loc] with s hs
      have h1 : HasDerivAt (fun u => φ 0 + ∫ v in (0 : ℝ)..u, ψ v) (ψ s) s :=
        (hs 0).const_add (φ 0)
      have heq : (fun u => φ 0 + ∫ v in (0 : ℝ)..u, ψ v) = φ := by
        ext u; linarith [hφ_eq_int u]
      rw [heq] at h1
      exact h1.deriv
    have hae_γ : ∀ᵐ s ∂γ₁, (deriv φ s) ^ 2 = (ψ s) ^ 2 := by
      filter_upwards [γ₁_ac_volume hae_vol] with s hs; rw [hs]
    rw [integral_congr_ae hae_γ]
    have hψ_jen : ∀ s : ℝ, (ψ s) ^ 2 ≤ ∫ t, (g t s) ^ 2 ∂γ₁ := fun s => by
      dsimp only [ψ]
      set c := ∫ t, g t s ∂γ₁
      have hg1 : Integrable (fun t => g t s) γ₁ :=
        (integrable_const (K : ℝ)).mono'
          (hg_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
          (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hg_bound t s)
      have hg2 : Integrable (fun t => (g t s) ^ 2) γ₁ :=
        (integrable_const ((K : ℝ) ^ 2)).mono'
          ((hg_meas.comp (measurable_id.prodMk measurable_const)).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun t => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hg_bound t s) 2)
      have hnn : 0 ≤ ∫ t, (g t s - c) ^ 2 ∂γ₁ := integral_nonneg fun _ => sq_nonneg _
      have hexp : ∀ t, (g t s - c) ^ 2 = (g t s) ^ 2 - 2 * c * g t s + c ^ 2 := fun t => by ring
      simp_rw [hexp] at hnn
      have hg12 : Integrable (fun t => (g t s) ^ 2 - 2 * c * g t s) γ₁ := hg2.sub (hg1.const_mul _)
      rw [integral_add hg12 (integrable_const _), integral_sub hg2 (hg1.const_mul _),
        integral_const_mul, integral_const] at hnn
      simp only [probReal_univ, one_smul, c] at hnn
      linarith
    have hψ2_int : Integrable (fun s => (ψ s) ^ 2) γ₁ :=
      (integrable_const ((K : ℝ) ^ 2)).mono' (hψ_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun s => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hψ_bound s) 2)
    have hg2_prod : Integrable (fun p : ℝ × ℝ => (g p.1 p.2) ^ 2) (γ₁.prod γ₁) :=
      (integrable_const ((K : ℝ) ^ 2)).mono' (hg_meas.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_bound p.1 p.2) 2)
    exact integral_mono hψ2_int hg2_prod.integral_prod_right hψ_jen
  -- Rewrite LHS and RHS via measure-preserving splits
  have hintH := coord_lip_integrable_deriv_sq hH_lip j
  have hintH_p : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      (deriv (fun u => H (ej.symm (u, p.2))) p.1) ^ 2) (γ₁.prod (piGauss m)) := by
    have h2 : (fun p : ℝ × (Fin m → ℝ) => (deriv (fun u => H (ej.symm (u, p.2))) p.1) ^ 2) =
        (fun x => (deriv (fun s => H (Function.update x j s)) (x j)) ^ 2) ∘ ej.symm := by
      ext ⟨t, y⟩
      simp only [Function.comp_apply, ej, piFinSuccAbove_symm_self, piFinSuccAbove_symm_update]
    rw [h2]; exact (hmpj.symm ej).integrable_comp_of_integrable hintH
  have hLHS : ∫ x, (deriv (fun s => H (Function.update x j s)) (x j)) ^ 2 ∂piGauss (m + 1) =
      ∫ y, (∫ s, (deriv (fun u => H (ej.symm (u, y))) s) ^ 2 ∂γ₁) ∂piGauss m := by
    have hcomp := integral_comp_mp hmpj hintH_p.aestronglyMeasurable
    rw [← integral_prod_symm _ hintH_p, ← hcomp]
    congr 1; ext x
    have h1 : ∀ u, Function.update x j u = ej.symm (u, (ej x).2) := fun u =>
      update_eq_piFinSuccAbove_symm j x u
    simp_rw [h1]; rfl
  have hintG := coord_lip_integrable_deriv_sq hG j.succ
  have hintG_p1 : Integrable (fun p : ℝ × (Fin (m + 1) → ℝ) =>
      (deriv (fun s => G (Fin.cons p.1 (Function.update p.2 j s))) (p.2 j)) ^ 2)
      (γ₁.prod (piGauss (m + 1))) := by
    have h2 : (fun p : ℝ × (Fin (m + 1) → ℝ) =>
        (deriv (fun s => G (Fin.cons p.1 (Function.update p.2 j s))) (p.2 j)) ^ 2) =
        (fun z => (deriv (fun s => G (Function.update z j.succ s)) (z j.succ)) ^ 2) ∘ e.symm := by
      ext ⟨t, x⟩
      simp only [Function.comp_apply, he_symm, cons_update_succ, Fin.cons_succ]
    rw [h2]; exact (hmp.symm e).integrable_comp_of_integrable hintG
  have hintG_x : Integrable (fun x : Fin (m + 1) → ℝ =>
      ∫ t, (deriv (fun s => G (Fin.cons t (Function.update x j s))) (x j)) ^ 2 ∂γ₁)
      (piGauss (m + 1)) := hintG_p1.integral_prod_right
  have hintG_p2 : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      ∫ t, (deriv (fun u => G (Fin.cons t (ej.symm (u, p.2)))) p.1) ^ 2 ∂γ₁)
      (γ₁.prod (piGauss m)) := by
    have h2 : (fun p : ℝ × (Fin m → ℝ) =>
        ∫ t, (deriv (fun u => G (Fin.cons t (ej.symm (u, p.2)))) p.1) ^ 2 ∂γ₁) =
        (fun x => ∫ t, (deriv (fun s => G (Fin.cons t (Function.update x j s))) (x j)) ^ 2 ∂γ₁) ∘
          ej.symm := by
      ext ⟨s, y⟩
      simp only [Function.comp_apply, ej, piFinSuccAbove_symm_self, piFinSuccAbove_symm_update]
    rw [h2]; exact (hmpj.symm ej).integrable_comp_of_integrable hintG_x
  have hRHS : ∫ z, (deriv (fun s => G (Function.update z j.succ s)) (z j.succ)) ^ 2
        ∂piGauss (m + 2) =
      ∫ y, (∫ s, (∫ t, (deriv (fun u => G (Fin.cons t (ej.symm (u, y)))) s) ^ 2 ∂γ₁) ∂γ₁)
        ∂piGauss m := by
    have hcomp1 := integral_comp_mp hmp hintG_p1.aestronglyMeasurable
    have hstep1 : ∫ z, (deriv (fun s => G (Function.update z j.succ s)) (z j.succ)) ^ 2
          ∂piGauss (m + 2) =
        ∫ x, (∫ t, (deriv (fun s => G (Fin.cons t (Function.update x j s))) (x j)) ^ 2 ∂γ₁)
          ∂piGauss (m + 1) := by
      rw [← integral_prod_symm _ hintG_p1, ← hcomp1]
      congr 1; ext z
      have hz : z = Fin.cons (e z).1 (e z).2 := by
        rw [← he_symm, e.symm_apply_apply]
      conv_lhs => rw [hz]
      simp only [cons_update_succ, Fin.cons_succ]
    rw [hstep1]
    have hcomp2 := integral_comp_mp hmpj hintG_p2.aestronglyMeasurable
    rw [← integral_prod_symm _ hintG_p2, ← hcomp2]
    congr 1; ext x
    have h1 : ∀ u, Function.update x j u = ej.symm (u, (ej x).2) := fun u =>
      update_eq_piFinSuccAbove_symm j x u
    simp_rw [h1]; rfl
  rw [hLHS, hRHS]
  exact integral_mono hintH_p.integral_prod_right hintG_p2.integral_prod_right hslice

private lemma pi_gaussian_poincare :
    ∀ {n : ℕ} {K : ℝ≥0} {G : (Fin n → ℝ) → ℝ},
      (∀ i z, LipschitzWith K (fun t => G (Function.update z i t))) →
      ∫ z, (G z - ∫ w, G w ∂piGauss n) ^ 2 ∂piGauss n ≤
      ∫ z, ∑ i : Fin n, (deriv (fun t => G (Function.update z i t)) (z i)) ^ 2 ∂piGauss n
  | 0, K, G, hG => by
    have hconst : ∀ z w : Fin 0 → ℝ, G z = G w := fun z w => by rw [Subsingleton.elim z w]
    have hm : ∫ w, G w ∂piGauss 0 = G 0 := by
      simp_rw [hconst _ 0, integral_const, probReal_univ, one_smul]
    simp_rw [hm, hconst _ 0, sub_self, sq, mul_zero, Finset.univ_eq_empty, Finset.sum_empty,
      integral_zero, le_rfl]
  | n + 1, K, G, hG => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hmp : MeasurePreserving e (piGauss (n + 1)) (γ₁.prod (piGauss n)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => γ₁) 0
    have he_symm : ∀ (t : ℝ) (x : Fin n → ℝ), e.symm (t, x) = Fin.cons t x := fun t x => by
      ext k; refine Fin.cases ?_ ?_ k
      · exact piFinSuccAbove_symm_self 0 t x
      · intro r; exact piFinSuccAbove_symm_succAbove 0 t x r
    let G' : ℝ × (Fin n → ℝ) → ℝ := fun p => G (Fin.cons p.1 p.2)
    have hG'_eq : ∀ z : Fin (n + 1) → ℝ, G z = G' (e z) := fun z => by
      dsimp only [G']; rw [← he_symm, e.symm_apply_apply]
    let H : (Fin n → ℝ) → ℝ := fun x => ∫ t, G (Fin.cons t x) ∂γ₁
    have hG_memLp : MemLp G 2 (piGauss (n + 1)) := coord_lip_memLp_two hG
    have hG'_memLp : MemLp G' 2 (γ₁.prod (piGauss n)) := by
      have hcomp : G' = G ∘ e.symm := funext fun p => by dsimp [G']; rw [← he_symm]
      rw [hcomp]
      exact hG_memLp.comp_measurePreserving (hmp.symm e)
    have hG'_int : Integrable G' (γ₁.prod (piGauss n)) := hG'_memLp.integrable one_le_two
    have hmean_G : ∫ w, G w ∂piGauss (n + 1) = ∫ x, H x ∂piGauss n := by
      have h1 : ∫ w, G w ∂piGauss (n + 1) = ∫ p, G' p ∂(γ₁.prod (piGauss n)) := by
        simp_rw [hG'_eq]
        exact integral_comp_mp hmp hG'_int.aestronglyMeasurable
      rw [h1, integral_prod_symm _ hG'_int]
    have hH_lip : ∀ j x, LipschitzWith K (fun s => H (Function.update x j s)) := by
      intro j x
      refine LipschitzWith.of_dist_le_mul fun s₁ s₂ => ?_
      simp only [Real.dist_eq, H]
      have hint_s : ∀ s, Integrable (fun t => G (Fin.cons t (Function.update x j s))) γ₁ := fun s => by
        refine integrable_lipschitz_γ₁ (K := K) ?_
        have h := hG 0 (Fin.cons 0 (Function.update x j s))
        have heq : (fun t => G (Fin.cons t (Function.update x j s))) =
            fun t => G (Function.update (Fin.cons 0 (Function.update x j s)) 0 t) := by
          ext t; rw [cons_update_zero]
        rwa [heq]
      rw [← integral_sub (hint_s s₁) (hint_s s₂)]
      calc |∫ t, (G (Fin.cons t (Function.update x j s₁)) -
              G (Fin.cons t (Function.update x j s₂))) ∂γ₁|
          ≤ ∫ t, |G (Fin.cons t (Function.update x j s₁)) -
              G (Fin.cons t (Function.update x j s₂))| ∂γ₁ := abs_integral_le_integral_abs
        _ ≤ ∫ _t, (K : ℝ) * |s₁ - s₂| ∂γ₁ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
              (integrable_const _) (ae_of_all _ fun t => ?_)
            have h := (hG j.succ (Fin.cons t x)).dist_le_mul s₁ s₂
            rw [Real.dist_eq, Real.dist_eq, cons_update_succ, cons_update_succ] at h
            exact h
        _ = (K : ℝ) * |s₁ - s₂| := by simp [integral_const]
    have hH_memLp : MemLp H 2 (piGauss n) := coord_lip_memLp_two hH_lip
    set μG := ∫ w, G w ∂piGauss (n + 1)
    have hsq_int : Integrable (fun p : ℝ × (Fin n → ℝ) => (G' p - μG) ^ 2)
        (γ₁.prod (piGauss n)) := by
      have hm := hG'_memLp.sub (memLp_const μG)
      simpa [Real.norm_eq_abs, sq_abs] using hm.integrable_norm_pow' (p := 2)
    have hH_sq_int : Integrable (fun x => (H x - μG) ^ 2) (piGauss n) := by
      have hm := hH_memLp.sub (memLp_const μG)
      simpa [Real.norm_eq_abs, sq_abs] using hm.integrable_norm_pow' (p := 2)
    have hinner : ∀ x : Fin n → ℝ,
        ∫ t, (G (Fin.cons t x) - μG) ^ 2 ∂γ₁ =
        (∫ t, (G (Fin.cons t x) - H x) ^ 2 ∂γ₁) + (H x - μG) ^ 2 := by
      intro x
      have hlip_x : LipschitzWith K (fun t => G (Fin.cons t x)) := by
        have h := hG 0 (Fin.cons 0 x)
        have heq : (fun t => G (Fin.cons t x)) = fun t => G (Function.update (Fin.cons 0 x) 0 t) := by
          ext t; rw [cons_update_zero]
        rwa [heq]
      have h1x : Integrable (fun t => G (Fin.cons t x)) γ₁ := integrable_lipschitz_γ₁ hlip_x
      have h2x : Integrable (fun t => (G (Fin.cons t x) - H x) ^ 2) γ₁ := by
        have hlip_sub : LipschitzWith K (fun t => G (Fin.cons t x) - H x) := by
          refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
          simpa [Real.dist_eq] using hlip_x.dist_le_mul t₁ t₂
        exact integrable_lipschitz_sq_γ₁ hlip_sub
      have hcross : Integrable (fun t => 2 * (H x - μG) * (G (Fin.cons t x) - H x)) γ₁ :=
        (h1x.sub (integrable_const _)).const_mul _
      have hexp : ∀ t, (G (Fin.cons t x) - μG) ^ 2 =
          (G (Fin.cons t x) - H x) ^ 2 + 2 * (H x - μG) * (G (Fin.cons t x) - H x) +
          (H x - μG) ^ 2 := fun t => by ring
      simp_rw [hexp]
      have h2c : Integrable (fun t =>
          (G (Fin.cons t x) - H x) ^ 2 + 2 * (H x - μG) * (G (Fin.cons t x) - H x)) γ₁ :=
        h2x.add hcross
      rw [integral_add h2c (integrable_const _), integral_add h2x hcross,
        integral_const_mul, integral_sub h1x (integrable_const _), integral_const, integral_const]
      simp only [probReal_univ, one_smul, H, sub_self, mul_zero, add_zero]
    have hvar_x_int : Integrable (fun x => ∫ t, (G (Fin.cons t x) - H x) ^ 2 ∂γ₁) (piGauss n) := by
      have hsub : (fun x => ∫ t, (G (Fin.cons t x) - H x) ^ 2 ∂γ₁) =
          fun x => (∫ t, (G (Fin.cons t x) - μG) ^ 2 ∂γ₁) - (H x - μG) ^ 2 := by
        ext x; linarith [hinner x]
      rw [hsub]
      exact hsq_int.integral_prod_right.sub hH_sq_int
    have hLTV : ∫ z, (G z - μG) ^ 2 ∂piGauss (n + 1) =
        (∫ x, (∫ t, (G (Fin.cons t x) - H x) ^ 2 ∂γ₁) ∂piGauss n) +
        ∫ x, (H x - μG) ^ 2 ∂piGauss n := by
      have h1 : ∫ z, (G z - μG) ^ 2 ∂piGauss (n + 1) =
          ∫ p, (G' p - μG) ^ 2 ∂(γ₁.prod (piGauss n)) := by
        simp_rw [hG'_eq]
        exact integral_comp_mp hmp hsq_int.aestronglyMeasurable
      rw [h1, integral_prod_symm _ hsq_int]
      simp_rw [G', hinner]
      rw [integral_add hvar_x_int hH_sq_int]
    -- Term 1: 1D Gaussian Poincaré on coordinate 0
    have hterm1 : ∫ x, (∫ t, (G (Fin.cons t x) - H x) ^ 2 ∂γ₁) ∂piGauss n ≤
        ∫ z, (deriv (fun t => G (Function.update z 0 t)) (z 0)) ^ 2 ∂piGauss (n + 1) := by
      have hpt : ∀ x : Fin n → ℝ,
          ∫ t, (G (Fin.cons t x) - H x) ^ 2 ∂γ₁ ≤
          ∫ t, (deriv (fun s => G (Fin.cons s x)) t) ^ 2 ∂γ₁ := by
        intro x
        have hlip_x : LipschitzWith K (fun t => G (Fin.cons t x)) := by
          have h := hG 0 (Fin.cons 0 x)
          have heq : (fun t => G (Fin.cons t x)) = fun t => G (Function.update (Fin.cons 0 x) 0 t) := by
            ext t; rw [cons_update_zero]
          rwa [heq]
        exact gaussianReal_poincare hlip_x
      have hint0 := coord_lip_integrable_deriv_sq hG 0
      have hint_p : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          (deriv (fun s => G (Fin.cons s p.2)) p.1) ^ 2) (γ₁.prod (piGauss n)) := by
        have h2 : (fun p : ℝ × (Fin n → ℝ) => (deriv (fun s => G (Fin.cons s p.2)) p.1) ^ 2) =
            (fun z => (deriv (fun t => G (Function.update z 0 t)) (z 0)) ^ 2) ∘ e.symm := by
          ext ⟨t, x⟩; simp only [Function.comp_apply, he_symm, cons_update_zero, Fin.cons_zero]
        rw [h2]; exact (hmp.symm e).integrable_comp_of_integrable hint0
      have hRHS_eq : ∫ z, (deriv (fun t => G (Function.update z 0 t)) (z 0)) ^ 2 ∂piGauss (n + 1) =
          ∫ x, (∫ t, (deriv (fun s => G (Fin.cons s x)) t) ^ 2 ∂γ₁) ∂piGauss n := by
        have hcomp := integral_comp_mp hmp hint_p.aestronglyMeasurable
        rw [← integral_prod_symm _ hint_p, ← hcomp]
        congr 1; ext z
        have hz : z = Fin.cons (e z).1 (e z).2 := by rw [← he_symm, e.symm_apply_apply]
        conv_lhs => rw [hz]
        simp only [cons_update_zero, Fin.cons_zero]
      rw [hRHS_eq]
      exact integral_mono hvar_x_int hint_p.integral_prod_right hpt
    -- Term 2: Inductive hypothesis on H + tensor_coord_bound
    have hIH := pi_gaussian_poincare hH_lip
    have hterm2_coord : ∀ j : Fin n,
        ∫ x, (deriv (fun s => H (Function.update x j s)) (x j)) ^ 2 ∂piGauss n ≤
        ∫ z, (deriv (fun s => G (Function.update z j.succ s)) (z j.succ)) ^ 2 ∂piGauss (n + 1) := by
      intro j
      cases n with
      | zero => exact Fin.elim0 j
      | succ m => exact tensor_coord_bound hG j
    have hRHS_split :
        ∫ z, ∑ i : Fin (n + 1), (deriv (fun t => G (Function.update z i t)) (z i)) ^ 2
          ∂piGauss (n + 1) =
        (∫ z, (deriv (fun t => G (Function.update z 0 t)) (z 0)) ^ 2 ∂piGauss (n + 1)) +
        ∑ j : Fin n, ∫ z, (deriv (fun s => G (Function.update z j.succ s)) (z j.succ)) ^ 2
          ∂piGauss (n + 1) := by
      rw [integral_finsetSum _ fun i _ => coord_lip_integrable_deriv_sq hG i, Fin.sum_univ_succ]
    have hIH_split :
        ∫ x, ∑ j : Fin n, (deriv (fun s => H (Function.update x j s)) (x j)) ^ 2 ∂piGauss n =
        ∑ j : Fin n, ∫ x, (deriv (fun s => H (Function.update x j s)) (x j)) ^ 2 ∂piGauss n :=
      integral_finsetSum _ fun j _ => coord_lip_integrable_deriv_sq hH_lip j
    rw [hLTV, hRHS_split]
    have hterm2 : ∫ x, (H x - μG) ^ 2 ∂piGauss n ≤
        ∑ j : Fin n, ∫ z, (deriv (fun s => G (Function.update z j.succ s)) (z j.succ)) ^ 2
          ∂piGauss (n + 1) := by
      calc ∫ x, (H x - μG) ^ 2 ∂piGauss n
          = ∫ x, (H x - ∫ w, H w ∂piGauss n) ^ 2 ∂piGauss n := by rw [← hmean_G]
        _ ≤ ∫ x, ∑ j : Fin n, (deriv (fun s => H (Function.update x j s)) (x j)) ^ 2
              ∂piGauss n := hIH
        _ = ∑ j : Fin n, ∫ x, (deriv (fun s => H (Function.update x j s)) (x j)) ^ 2
              ∂piGauss n := hIH_split
        _ ≤ ∑ j : Fin n, ∫ z, (deriv (fun s => G (Function.update z j.succ s)) (z j.succ)) ^ 2
              ∂piGauss (n + 1) := Finset.sum_le_sum fun j _ => hterm2_coord j
    linarith

/-! ### Section 3: Spectral representation of centered Gaussian, radial null sets, measurable selection -/

private lemma gaussian_spectral_repr {n : ℕ} {μ : Measure (Space n)} [IsGaussian μ]
    (hmean : (∫ x : Space n, x ∂μ) = 0)
    (hcov : ∀ u : Space n, covarianceBilin μ u u ≤ ‖u‖ ^ 2) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (Space n)) (lam : Fin n → ℝ),
      (∀ i, 0 ≤ lam i ∧ lam i ≤ 1) ∧
      μ = (piGauss n).map (fun z : Fin n → ℝ => ∑ i : Fin n, (√(lam i) * z i) • b i) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => covarianceBilin μ (e i) (e j)
  have hS_herm : S.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, S, Matrix.of_apply]
    exact covarianceBilin_comm (e j) (e i)
  have hS_bilin : ∀ u v : Space n,
      (u : Fin n → ℝ) ⬝ᵥ S *ᵥ (v : Fin n → ℝ) = covarianceBilin μ u v := by
    intro u v
    have hu : u = ∑ i : Fin n, u i • e i := by
      simpa [e, PiLp.inner_apply, PiLp.single_apply] using (e.sum_repr' u).symm
    have hv : v = ∑ j : Fin n, v j • e j := by
      simpa [e, PiLp.inner_apply, PiLp.single_apply] using (e.sum_repr' v).symm
    conv_rhs => rw [hu, hv]
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, dotProduct, Matrix.mulVec, S, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let b := hS_herm.eigenvectorBasis
  let lam := hS_herm.eigenvalues
  have hlam_eq : ∀ i : Fin n, lam i = covarianceBilin μ (b i) (b i) := fun i => by
    rw [← hS_bilin (b i) (b i), hS_herm.mulVec_eigenvectorBasis i]
    have hbi : (b i : Fin n → ℝ) ⬝ᵥ (b i : Fin n → ℝ) = 1 := by
      have h1 : ⟪b i, b i⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
      rw [PiLp.inner_apply] at h1
      simpa [dotProduct, sq] using h1
    have hdot : (b i : Fin n → ℝ) ⬝ᵥ (lam i • (b i : Fin n → ℝ)) =
        lam i * ((b i : Fin n → ℝ) ⬝ᵥ (b i : Fin n → ℝ)) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    change lam i = (b i : Fin n → ℝ) ⬝ᵥ (lam i • (b i : Fin n → ℝ))
    rw [hdot, hbi, mul_one]
  have hlam_bounds : ∀ i : Fin n, 0 ≤ lam i ∧ lam i ≤ 1 := fun i => by
    rw [hlam_eq i]
    refine ⟨covarianceBilin_self_nonneg (b i), ?_⟩
    have := hcov (b i)
    rwa [b.orthonormal.1 i, one_pow] at this
  have hcov_diag : ∀ u v : Space n,
      covarianceBilin μ u v = ∑ i : Fin n, lam i * ⟪b i, u⟫ * ⟪b i, v⟫ := by
    intro u v
    have h1 : ∀ i j : Fin n, covarianceBilin μ (b i) (b j) = if i = j then lam i else 0 := by
      intro i j
      rw [← hS_bilin (b i) (b j), hS_herm.mulVec_eigenvectorBasis j]
      have hbij : (b i : Fin n → ℝ) ⬝ᵥ (b j : Fin n → ℝ) = ⟪b j, b i⟫ := by
        simp [PiLp.inner_apply, dotProduct]
      have hdot : (b i : Fin n → ℝ) ⬝ᵥ (lam j • (b j : Fin n → ℝ)) = lam j * ⟪b j, b i⟫ := by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, ← hbij]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hdot, orthonormal_iff_ite.mp b.orthonormal j i]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hu : u = ∑ i : Fin n, ⟪b i, u⟫ • b i := (b.sum_repr' u).symm
    have hv : v = ∑ j : Fin n, ⟪b j, v⟫ • b j := (b.sum_repr' v).symm
    conv_lhs => rw [hu, hv]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Define T as a ContinuousLinearMap
  let T : (Fin n → ℝ) →L[ℝ] Space n :=
    ∑ i : Fin n, ((ContinuousLinearMap.proj i).smulRight ((√(lam i)) • b i))
  have hT_apply : ∀ z : Fin n → ℝ, T z = ∑ i : Fin n, (√(lam i) * z i) • b i := fun z => by
    simp only [T, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, smul_smul, mul_comm]
  have hT_gauss : IsGaussian ((piGauss n).map T) := by
    have : IsGaussian (piGauss n) := by
      refine isGaussian_of_charFunDual_eq fun L => ?_
      -- Use stdGaussian_eq_map_pi_orthonormalBasis via toLp 2 equivalence
      have hmap := map_pi_eq_stdGaussian (ι := Fin n)
      let equiv : (Fin n → ℝ) ≃L[ℝ] Space n :=
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
      have h1 : (piGauss n).map equiv = stdGaussian (Space n) := hmap
      have hG_eq : IsGaussian ((piGauss n).map equiv) := by rw [h1]; infer_instance
      have : IsGaussian (piGauss n) := (isGaussian_map_equiv_iff equiv).mp hG_eq
      exact IsGaussian.charFunDual_eq L
    infer_instance
  refine ⟨b, lam, hlam_bounds, ?_⟩
  have hfun : (fun z : Fin n → ℝ => ∑ i : Fin n, (√(lam i) * z i) • b i) = (T : (Fin n → ℝ) → Space n) :=
    funext fun z => (hT_apply z).symm
  rw [hfun]
  apply IsGaussian.ext
  · simp only [id_eq, hmean]
    change 0 = ∫ x : Space n, id x ∂((piGauss n).map T)
    rw [integral_map T.measurable.aemeasurable aestronglyMeasurable_id]
    simp_rw [id_eq, hT_apply]
    rw [integral_finsetSum _ fun i _ => by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => γ₁) i
      exact ((hmp.integrable_comp_of_integrable (IsGaussian.integrable_id (μ := γ₁))).const_mul _).smul_const _]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_smul_const, integral_const_mul]
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => γ₁) i
    have hi : ∫ z : Fin n → ℝ, z i ∂piGauss n = ∫ t : ℝ, t ∂γ₁ := integral_comp_mp hmp (g := fun t : ℝ => t) aestronglyMeasurable_id
    rw [hi, show ∫ t : ℝ, t ∂γ₁ = 0 by simp [γ₁]]
    simp
  · ext u v
    rw [hcov_diag u v]
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map (by fun_prop) (by fun_prop) T.measurable.aemeasurable]
    have hcomp_u : (fun x : Space n => ⟪u, x⟫) ∘ T =
        fun z : Fin n → ℝ => ∑ i : Fin n, (√(lam i) * ⟪u, b i⟫) * z i := by
      ext z; simp only [Function.comp_apply, hT_apply, inner_sum, real_inner_smul_right]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hcomp_v : (fun x : Space n => ⟪v, x⟫) ∘ T =
        fun z : Fin n → ℝ => ∑ j : Fin n, (√(lam j) * ⟪v, b j⟫) * z j := by
      ext z; simp only [Function.comp_apply, hT_apply, inner_sum, real_inner_smul_right]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hcomp_u, hcomp_v]
    have hmem : ∀ (c : Fin n → ℝ) (i : Fin n),
        MemLp (fun z : Fin n → ℝ => c i * z i) 2 (piGauss n) := fun c i => by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => γ₁) i
      exact ((memLp_id_gaussianReal 2).comp_measurePreserving hmp).const_mul (c i)
    rw [covariance_fun_sum_fun_sum
      (X := fun i (z : Fin n → ℝ) => (√(lam i) * ⟪u, b i⟫) * z i)
      (Y := fun j (z : Fin n → ℝ) => (√(lam j) * ⟪v, b j⟫) * z j)
      (fun i => hmem (fun i => √(lam i) * ⟪u, b i⟫) i)
      (fun j => hmem (fun j => √(lam j) * ⟪v, b j⟫) j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_self (measurable_pi_apply i).aemeasurable]
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin n => γ₁) i
      have hv : Var[fun z : Fin n → ℝ => z i; piGauss n] = 1 := by
        have := variance_map aemeasurable_id hmp.measurable.aemeasurable (μ := piGauss n)
        rw [hmp.map_eq] at this
        simpa [γ₁, variance_id_gaussianReal] using this.symm
      rw [hv, mul_one, real_inner_comm u (b i), real_inner_comm v (b i)]
      have hsq : √(lam i) * √(lam i) = lam i := Real.mul_self_sqrt (hlam_bounds i).1
      calc lam i * ⟪u, b i⟫ * ⟪v, b i⟫
          = (√(lam i) * √(lam i)) * ⟪u, b i⟫ * ⟪v, b i⟫ := by rw [hsq]
        _ = √(lam i) * ⟪u, b i⟫ * (√(lam i) * ⟪v, b i⟫) := by ring
    · intro j _ hji
      rw [covariance_const_mul_left, covariance_const_mul_right]
      have hind : IndepFun (fun z : Fin n → ℝ => z i) (fun z : Fin n → ℝ => z j) (piGauss n) :=
        iIndepFun.indepFun (iIndepFun_pi fun _ => aemeasurable_id) (Ne.symm hji)
      have hmi : MemLp (fun z : Fin n → ℝ => z i) 2 (piGauss n) :=
        (memLp_id_gaussianReal 2).comp_measurePreserving
          (MeasureTheory.measurePreserving_eval (fun _ : Fin n => γ₁) i)
      have hmj : MemLp (fun z : Fin n → ℝ => z j) 2 (piGauss n) :=
        (memLp_id_gaussianReal 2).comp_measurePreserving
          (MeasureTheory.measurePreserving_eval (fun _ : Fin n => γ₁) j)
      rw [hind.covariance_eq_zero hmi hmj]
      ring
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma volume_preimage_sqrt_quad_zero {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    {A : Set ℝ} (hA : volume A = 0) :
    volume {t : ℝ | √(a * t ^ 2 + c) ∈ A} = 0 := by
  have hpos_half : volume {t : ℝ | 0 < t ∧ √(a * t ^ 2 + c) ∈ A} = 0 := by
    let ψ : ℝ → ℝ := fun r => √((r ^ 2 - c) / a)
    have hcov : {t : ℝ | 0 < t ∧ √(a * t ^ 2 + c) ∈ A} ⊆ ψ '' (A ∩ Ioi (√c)) := by
      intro t ⟨ht, hmem⟩
      refine ⟨√(a * t ^ 2 + c), ⟨hmem, Real.sqrt_lt_sqrt hc (by nlinarith [sq_pos_of_pos ht])⟩, ?_⟩
      dsimp only [ψ]
      rw [Real.sq_sqrt (by positivity), add_sub_cancel_right,
        mul_div_cancel_left₀ _ ha.ne', Real.sqrt_sq ht.le]
    have hdiff : DifferentiableOn ℝ ψ (A ∩ Ioi (√c)) := fun r hr => by
      have hr_gt : √c < r := hr.2
      have hsq : c < r ^ 2 := by
        have := pow_lt_pow_left₀ hr_gt (Real.sqrt_nonneg c) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt hc] at this
      have hpos : 0 < (r ^ 2 - c) / a := div_pos (sub_pos.mpr hsq) ha
      have h1 : HasDerivAt (fun x : ℝ => (x ^ 2 - c) / a) (2 * r / a) r := by
        simpa using ((hasDerivAt_pow 2 r).sub_const c).div_const a
      exact ((Real.hasDerivAt_sqrt hpos.ne').comp r h1).differentiableAt.differentiableWithinAt
    exact measure_mono_null hcov
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff
        (measure_mono_null Set.inter_subset_left hA))
  have hsub : {t : ℝ | √(a * t ^ 2 + c) ∈ A} ⊆
      ({0} : Set ℝ) ∪ ({t : ℝ | 0 < t ∧ √(a * t ^ 2 + c) ∈ A} ∪
        {t : ℝ | t < 0 ∧ √(a * t ^ 2 + c) ∈ A}) := by
    intro t ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact Or.inr (Or.inr ⟨hlt, ht⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hgt, ht⟩)
  refine measure_mono_null hsub (measure_union_null (by simp) (measure_union_null hpos_half ?_))
  have hneg : {t : ℝ | t < 0 ∧ √(a * t ^ 2 + c) ∈ A} =
      Neg.neg ⁻¹' {t : ℝ | 0 < t ∧ √(a * t ^ 2 + c) ∈ A} := by
    ext t; simp
  rw [hneg, Measure.measure_preimage_neg]
  exact hpos_half

private lemma norm_pushforward_ac {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (Space n))
    (lam : Fin n → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i) (i₀ : Fin n) (hi₀ : 0 < lam i₀) :
    ((piGauss n).map (fun z : Fin n → ℝ => ∑ i : Fin n, (√(lam i) * z i) • b i)).map norm ≪
      volume := by
  let T : (Fin n → ℝ) → Space n := fun z => ∑ i : Fin n, (√(lam i) * z i) • b i
  have hT_meas : Measurable T := by fun_prop
  refine Measure.AbsolutelyContinuous.mk fun A hAm hA0 => ?_
  rw [Measure.map_apply measurable_norm hAm, Measure.map_apply hT_meas (measurable_norm hAm)]
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i₀
    have hmp : MeasurePreserving e (piGauss (m + 1)) (γ₁.prod (piGauss m)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => γ₁) i₀
    have hset : T ⁻¹' (norm ⁻¹' A) = e ⁻¹' (e.symm ⁻¹' (T ⁻¹' (norm ⁻¹' A))) := by
      ext z; simp
    rw [hset, hmp.measure_preimage
      ((e.symm.measurable (hT_meas (measurable_norm hAm))).nullMeasurableSet)]
    rw [Measure.prod_apply_symm (e.symm.measurable (hT_meas (measurable_norm hAm)))]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right
      (e.symm.measurable (hT_meas (measurable_norm hAm)))) |>.mpr ?_
    refine ae_of_all _ fun y => ?_
    -- Compute ‖T (e.symm (t, y))‖ = √(lam i₀ * t^2 + c)
    set c := ∑ j : Fin m, lam (i₀.succAbove j) * (y j) ^ 2
    have hc : 0 ≤ c := Finset.sum_nonneg fun j _ => mul_nonneg (hlam_nn _) (sq_nonneg _)
    have hnorm : ∀ t : ℝ, ‖T (e.symm (t, y))‖ = √(lam i₀ * t ^ 2 + c) := fun t => by
      have hsq : ‖T (e.symm (t, y))‖ ^ 2 = lam i₀ * t ^ 2 + c := by
        dsimp only [T]
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        have hsum : ∑ i : Fin (m + 1),
            ⟪(√(lam i) * e.symm (t, y) i) • b i, ∑ j, (√(lam j) * e.symm (t, y) j) • b j⟫ =
            ∑ i : Fin (m + 1), lam i * (e.symm (t, y) i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [inner_sum, Finset.sum_eq_single i]
          · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
              b.orthonormal.1 i, one_pow, mul_one]
            have h1 := Real.mul_self_sqrt (hlam_nn i)
            calc √(lam i) * e.symm (t, y) i * (√(lam i) * e.symm (t, y) i)
                = (√(lam i) * √(lam i)) * (e.symm (t, y) i) ^ 2 := by ring
              _ = lam i * (e.symm (t, y) i) ^ 2 := by rw [h1]
          · intro j _ hji
            rw [real_inner_smul_left, real_inner_smul_right,
              orthonormal_iff_ite.mp b.orthonormal i j, if_neg (Ne.symm hji)]
            ring
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum, Fin.sum_univ_succAbove _ i₀]
        simp only [e, piFinSuccAbove_symm_self, piFinSuccAbove_symm_succAbove, c]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hsec : (Prod.mk · y) ⁻¹' (e.symm ⁻¹' (T ⁻¹' (norm ⁻¹' A))) =
        {t : ℝ | √(lam i₀ * t ^ 2 + c) ∈ A} := by
      ext t; simp [hnorm]
    dsimp only
    rw [hsec]
    exact γ₁_ac_volume (volume_preimage_sqrt_quad_zero hi₀ hc hA0)

private lemma pi_gaussian_null_imp_volume_null :
    ∀ (k : ℕ) (S : Set (Fin k → ℝ)), MeasurableSet S → piGauss k S = 0 → volume S = 0
  | 0, S, _, hS => by
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have huniv : S = Set.univ := by
        ext y; simp [Subsingleton.elim y x, hx]
      rw [huniv, measure_univ] at hS
      exact absurd hS one_ne_zero
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
  | k + 1, S, hSm, hS => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp_g : MeasurePreserving e (piGauss (k + 1)) (γ₁.prod (piGauss k)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => γ₁) 0
    have hmp_v : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    set S' := e.symm ⁻¹' S
    have hS'm : MeasurableSet S' := e.symm.measurable hSm
    have hpre_eq : S = e ⁻¹' S' := by ext z; simp [S']
    have hS'g : (γ₁.prod (piGauss k)) S' = 0 := by
      rw [← hmp_g.measure_preimage hS'm.nullMeasurableSet, ← hpre_eq]
      exact hS
    rw [Measure.prod_apply_symm hS'm] at hS'g
    have hae_g := (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS'm)).mp hS'g
    have h1d : ∀ A : Set ℝ, MeasurableSet A → γ₁ A = 0 → volume A = 0 := fun A hAm hA => by
      change gaussianReal 0 1 A = 0 at hA
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hAm] at hA
      have hpos : ∀ t : ℝ, 0 < gaussianPDF 0 1 t := fun t => gaussianPDF_pos 0 one_ne_zero t
      have hae := (lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)).mp hA
      rw [Filter.EventuallyEq, ae_restrict_iff' hAm] at hae
      have h0 : ∀ᵐ t ∂volume, t ∉ A := by
        filter_upwards [hae] with t ht htA
        exact (hpos t).ne' (ht htA)
      rw [ae_iff] at h0
      simpa using h0
    let bad : Set (Fin k → ℝ) := {y : Fin k → ℝ | volume ((Prod.mk · y) ⁻¹' S') ≠ 0}
    have hbad_m : MeasurableSet bad :=
      (measurable_measure_prodMk_right hS'm (μ := volume) (measurableSet_singleton 0)).compl
    have hbad_g : piGauss k bad = 0 := by
      have hae_not : ∀ᵐ y ∂piGauss k, y ∉ bad := by
        filter_upwards [hae_g] with y hy
        dsimp only [bad, mem_ofPred_eq, Pi.zero_apply] at hy ⊢
        push Not
        exact h1d _ (hS'm.preimage (measurable_id.prodMk measurable_const)) hy
      rw [ae_iff] at hae_not
      simpa using hae_not
    have hbad_v : volume bad = 0 := pi_gaussian_null_imp_volume_null k bad hbad_m hbad_g
    have hS'v : (volume.prod volume) S' = 0 := by
      rw [Measure.prod_apply_symm hS'm]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS'm)).mpr ?_
      have hae_v : ∀ᵐ y ∂volume, y ∉ bad := by rw [ae_iff]; simpa using hbad_v
      filter_upwards [hae_v] with y hy
      dsimp only [bad, mem_ofPred_eq, Pi.zero_apply] at hy ⊢
      exact not_not.mp hy
    rw [hpre_eq, hmp_v.measure_preimage hS'm.nullMeasurableSet]
    exact hS'v

private lemma exists_unit_ray_ae_notMem {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (Space n))
    (lam : Fin n → ℝ) (hlam_nn : ∀ i, 0 ≤ lam i) (i₀ : Fin n) (hi₀ : 0 < lam i₀)
    {E : Set (Space n)} (hEm : MeasurableSet E)
    (hE0 : ((piGauss n).map (fun z : Fin n → ℝ => ∑ i : Fin n, (√(lam i) * z i) • b i)) E = 0) :
    ∃ u₀ : Space n, ‖u₀‖ = 1 ∧ ∀ᵐ r : ℝ ∂volume, 0 < r → r • u₀ ∉ E := by
  let J := {i : Fin n // 0 < lam i}
  let k := Fintype.card J
  have hk_pos : 0 < k := Fintype.card_pos_iff.mpr ⟨⟨i₀, hi₀⟩⟩
  let eJ : Fin k ≃ J := (Fintype.equivFin J).symm
  let idx : Fin k → Fin n := fun r => (eJ r).1
  have hidx_pos : ∀ r : Fin k, 0 < lam (idx r) := fun r => (eJ r).2
  have hidx_inj : Function.Injective idx := fun r₁ r₂ h => eJ.injective (Subtype.ext h)
  let ι : (Fin k → ℝ) → Space n := fun y => ∑ r : Fin k, (√(lam (idx r)) * y r) • b (idx r)
  have hι_meas : Measurable ι := by fun_prop
  have hι_smul : ∀ (t : ℝ) (y : Fin k → ℝ), ι (t • y) = t • ι y := fun t y => by
    dsimp only [ι]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, smul_smul]; ring_nf
  have hι_inj : ∀ y : Fin k → ℝ, ι y = 0 → y = 0 := fun y hy => by
    ext r
    have hinner : ⟪b (idx r), ι y⟫ = 0 := by rw [hy, inner_zero_right]
    dsimp only [ι] at hinner
    rw [inner_sum, Finset.sum_eq_single r] at hinner
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 (idx r), one_pow,
        mul_one] at hinner
      exact (mul_eq_zero.mp hinner).resolve_left (Real.sqrt_pos.mpr (hidx_pos r)).ne'
    · intro r' _ hr'r
      rw [real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal (idx r) (idx r'),
        if_neg (fun h => hr'r (hidx_inj h.symm)), mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  let T : (Fin n → ℝ) → Space n := fun z => ∑ i : Fin n, (√(lam i) * z i) • b i
  have hT_eq : ∀ z : Fin n → ℝ, T z = ι (fun r : Fin k => z (idx r)) := fun z => by
    dsimp only [T, ι]
    have hsub : ∑ i : Fin n, (√(lam i) * z i) • b i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < lam i), (√(lam i) * z i) • b i := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      have h0 : lam i = 0 := le_antisymm hi (hlam_nn i)
      simp [h0]
    rw [hsub]
    refine Finset.sum_nbij' (fun i => if h : 0 < lam i then eJ.symm ⟨i, h⟩ else ⟨0, hk_pos⟩) idx
      (fun i hi => Finset.mem_univ _)
      (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_pos r⟩)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi, idx])
      (fun r _ => by simp [hidx_pos r, idx])
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hi, idx])
  have hproj_mp : MeasurePreserving (fun z : Fin n → ℝ => fun r : Fin k => z (idx r))
      (piGauss n) (piGauss k) := by
    refine ⟨measurable_pi_lambda _ fun r => measurable_pi_apply (idx r), ?_⟩
    symm
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply (measurable_pi_lambda _ fun r => measurable_pi_apply (idx r))
      (MeasurableSet.univ_pi hs)]
    let t : Fin n → Set ℝ := fun i => if h : 0 < lam i then s (eJ.symm ⟨i, h⟩) else Set.univ
    have hpre : (fun z : Fin n → ℝ => fun r : Fin k => z (idx r)) ⁻¹' Set.univ.pi s =
        Set.univ.pi t := by
      ext z; simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies]
      constructor
      · intro hz i
        dsimp only [t]
        split_ifs with h
        · have hidx_eq : idx (eJ.symm ⟨i, h⟩) = i := by simp [idx]
          simpa [hidx_eq] using hz (eJ.symm ⟨i, h⟩)
        · trivial
      · intro hz r
        have h1 := hz (idx r)
        dsimp only [t] at h1
        rw [dif_pos (hidx_pos r)] at h1
        have hsym : eJ.symm ⟨idx r, hidx_pos r⟩ = r := by
          have : (⟨idx r, hidx_pos r⟩ : J) = eJ r := Subtype.ext rfl
          rw [this, Equiv.symm_apply_apply]
        rwa [hsym] at h1
    rw [hpre, Measure.pi_pi]
    have hprod : ∏ i : Fin n, γ₁ (t i) = ∏ r : Fin k, γ₁ (s r) := by
      have h1 : ∏ i : Fin n, γ₁ (t i) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin n => 0 < lam i), γ₁ (t i) := by
        refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        simp [t, not_lt.mpr hi]
      rw [h1]
      refine Finset.prod_nbij' (fun i => if h : 0 < lam i then eJ.symm ⟨i, h⟩ else ⟨0, hk_pos⟩) idx
        (fun i _ => Finset.mem_univ _)
        (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_pos r⟩)
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [hi, idx])
        (fun r _ => by simp [hidx_pos r, idx])
        (fun i hi => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [t, hi])
    exact hprod
  set S := ι ⁻¹' E
  have hSm : MeasurableSet S := hι_meas hEm
  have hS_gauss : piGauss k S = 0 := by
    have hT_meas : Measurable T := by fun_prop
    rw [Measure.map_apply hT_meas hEm] at hE0
    have hpre : T ⁻¹' E = (fun z : Fin n → ℝ => fun r : Fin k => z (idx r)) ⁻¹' S := by
      ext z; simp [S, hT_eq]
    rw [hpre] at hE0
    rwa [← hproj_mp.measure_preimage hSm.nullMeasurableSet]
  have hS_vol : volume S = 0 := pi_gaussian_null_imp_volume_null k S hSm hS_gauss
  -- Tonelli on (Fin k → ℝ) × (0, ∞) via scaling y ↦ t • y
  have hton : ∫⁻ y : Fin k → ℝ, ∫⁻ t : ℝ in Ioi 0, S.indicator (1 : (Fin k → ℝ) → ℝ≥0∞) (t • y) = 0 := by
    have hmeas_ind : Measurable (fun p : (Fin k → ℝ) × ℝ =>
        S.indicator (1 : (Fin k → ℝ) → ℝ≥0∞) (p.2 • p.1)) :=
      (measurable_const.indicator hSm).comp (measurable_snd.smul measurable_fst)
    rw [lintegral_lintegral_swap hmeas_ind.aemeasurable]
    refine setLIntegral_eq_zero measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := ht
    have hind : ∀ y : Fin k → ℝ, S.indicator (1 : (Fin k → ℝ) → ℝ≥0∞) (t • y) =
        ((t • ·) ⁻¹' S).indicator (1 : (Fin k → ℝ) → ℝ≥0∞) y := fun y => by
      by_cases hy : t • y ∈ S <;> simp [hy]
    simp_rw [hind]
    have hsm : MeasurableSet ((fun x : Fin k → ℝ => t • x) ⁻¹' S) :=
      hSm.preimage (measurable_id.const_smul t)
    rw [lintegral_indicator hsm]
    simp only [Pi.one_apply, Pi.zero_apply]
    rw [setLIntegral_one, Measure.addHaar_preimage_smul volume ht_pos.ne' S, hS_vol, mul_zero]
  have hae_y : ∀ᵐ y : Fin k → ℝ ∂volume,
      ∫⁻ t : ℝ in Ioi 0, S.indicator (1 : (Fin k → ℝ) → ℝ≥0∞) (t • y) = 0 := by
    refine (lintegral_eq_zero_iff ?_).mp hton
    exact Measurable.lintegral_prod_right'
      ((measurable_const.indicator hSm).comp (measurable_snd.smul measurable_fst))
  have hne0 : ∀ᵐ y : Fin k → ℝ ∂volume, y ≠ 0 := by
    have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    rw [ae_iff]; simp
  obtain ⟨y₀, hy₀_int, hy₀_ne⟩ := (hae_y.and hne0).exists
  have hιy₀_ne : ι y₀ ≠ 0 := fun h => hy₀_ne (hι_inj y₀ h)
  have hnorm_pos : 0 < ‖ι y₀‖ := norm_pos_iff.mpr hιy₀_ne
  refine ⟨‖ι y₀‖⁻¹ • ι y₀, by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
    inv_mul_cancel₀ hnorm_pos.ne'], ?_⟩
  have hae_t : ∀ᵐ t : ℝ ∂volume, 0 < t → t • y₀ ∉ S := by
    have hm_t : Measurable (fun t : ℝ => S.indicator (1 : (Fin k → ℝ) → ℝ≥0∞) (t • y₀)) :=
      (measurable_const.indicator hSm).comp (measurable_id.smul_const y₀)
    have h1 := (lintegral_eq_zero_iff hm_t).mp hy₀_int
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at h1
    filter_upwards [h1] with t ht ht_pos hmem
    have := ht ht_pos
    simp [hmem] at this
  have hscale : MeasurePreserving (fun r : ℝ => ‖ι y₀‖⁻¹ * r) volume
      (ENNReal.ofReal ‖ι y₀‖ • volume) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Real.map_volume_mul_left (inv_ne_zero hnorm_pos.ne'), inv_inv, abs_of_pos hnorm_pos]
  have hnull_t : volume {t : ℝ | 0 < t ∧ t • y₀ ∈ S} = 0 := by
    rw [ae_iff] at hae_t
    simpa [Classical.not_imp] using hae_t
  have hnull_r : volume {r : ℝ | 0 < r ∧ r • (‖ι y₀‖⁻¹ • ι y₀) ∈ E} = 0 := by
    have hset : {r : ℝ | 0 < r ∧ r • (‖ι y₀‖⁻¹ • ι y₀) ∈ E} =
        (fun r : ℝ => ‖ι y₀‖⁻¹ * r) ⁻¹' {t : ℝ | 0 < t ∧ t • y₀ ∈ S} := by
      ext r
      simp only [mem_ofPred_eq, mem_preimage, S, hι_smul, smul_smul]
      constructor
      · rintro ⟨hr, hmem⟩
        refine ⟨mul_pos (inv_pos.mpr hnorm_pos) hr, ?_⟩
        rwa [mul_comm]
      · rintro ⟨ht, hmem⟩
        refine ⟨by nlinarith [inv_pos.mpr hnorm_pos], ?_⟩
        rwa [mul_comm] at hmem
    rw [hset]
    have hSm_t : MeasurableSet {t : ℝ | 0 < t ∧ t • y₀ ∈ S} :=
      measurableSet_Ioi.inter ((measurable_id.smul_const y₀) hSm)
    have hmp := hscale.measure_preimage hSm_t.nullMeasurableSet
    rw [hmp, Measure.smul_apply, hnull_t, smul_zero]
  rw [ae_iff]
  simpa [Classical.not_imp] using hnull_r

/-! ### Section 4: Radial projection, gradient comparison, and main theorem -/

private lemma hasGradientAt_norm_of_ne_zero {n : ℕ} {x : Space n} (hx : x ≠ 0) :
    HasGradientAt (norm : Space n → ℝ) (‖x‖⁻¹ • x) x := by
  have h1 : HasFDerivAt (fun y : Space n => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasDerivAt Real.sqrt (1 / (2 * √(‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'
  have h3 := h2.comp_hasFDerivAt x h1
  have hfun : (Real.sqrt ∘ fun y : Space n => ‖y‖ ^ 2) = norm := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun] at h3
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsmul : (InnerProductSpace.toDual ℝ (Space n)) (‖x‖⁻¹ • x) =
      (1 / (2 * √(‖x‖ ^ 2))) • (2 • innerSL ℝ x) := by
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Real.sqrt_sq (norm_nonneg x)]
    field_simp [(norm_pos_iff.mpr hx).ne']
  exact hsmul.symm ▸ h3

private lemma clamp_gradient_le {n : ℕ} {x g : Space n} (hx : x ≠ 0) (hg : ‖g‖ ≤ 1) (c : ℝ) :
    ‖g - (max (-1 : ℝ) (min 1 (‖x‖ * c)) / ‖x‖) • x‖ ≤ ‖g - c • x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : Space n := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  have hu_sq : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  let a : ℝ := ⟪g, u⟫
  have ha : |a| ≤ 1 := by
    calc |⟪g, u⟫| ≤ ‖g‖ * ‖u‖ := abs_real_inner_le_norm g u
      _ ≤ 1 * 1 := mul_le_mul hg hu.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hpyth : ∀ t : ℝ, ‖g - t • u‖ ^ 2 = ‖g - a • u‖ ^ 2 + (a - t) ^ 2 := fun t => by
    have hsplit : g - t • u = (g - a • u) + (a - t) • u := by module
    have horth : ⟪g - a • u, (a - t) • u⟫ = 0 := by
      rw [real_inner_smul_right, inner_sub_left, real_inner_smul_left, hu_sq]
      dsimp [a]; ring
    have horth' : ⟪(a - t) • u, g - a • u⟫ = 0 := by rw [real_inner_comm, horth]
    rw [hsplit, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      horth, horth', real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
    ring
  have h1 : (max (-1 : ℝ) (min 1 (‖x‖ * c)) / ‖x‖) • x = max (-1 : ℝ) (min 1 (‖x‖ * c)) • u := by
    dsimp [u]; rw [smul_smul, div_eq_mul_inv]
  have h2 : c • x = (‖x‖ * c) • u := by
    dsimp [u]; rw [smul_smul]; congr 1; field_simp [hr.ne']
  rw [h1, h2]
  have hsq : ‖g - max (-1 : ℝ) (min 1 (‖x‖ * c)) • u‖ ^ 2 ≤ ‖g - (‖x‖ * c) • u‖ ^ 2 := by
    have ha_le : -1 ≤ a ∧ a ≤ 1 := abs_le.mp ha
    set b := ‖x‖ * c
    rw [hpyth (max (-1 : ℝ) (min 1 b)), hpyth b]
    have hclamp : (a - max (-1 : ℝ) (min 1 b)) ^ 2 ≤ (a - b) ^ 2 := by
      rcases le_total b (-1) with hb1 | hb1
      · have hm : max (-1 : ℝ) (min 1 b) = -1 := by
          rw [min_eq_right (by linarith), max_eq_left hb1]
        rw [hm]; nlinarith
      · rcases le_total b 1 with hb2 | hb2
        · have hm : max (-1 : ℝ) (min 1 b) = b := by
            rw [min_eq_right hb2, max_eq_right hb1]
          rw [hm]
        · have hm : max (-1 : ℝ) (min 1 b) = 1 := by
            rw [min_eq_left hb2, max_eq_right (by norm_num)]
          rw [hm]; nlinarith
    linarith
  nlinarith [norm_nonneg (g - max (-1 : ℝ) (min 1 (‖x‖ * c)) • u),
    norm_nonneg (g - (‖x‖ * c) • u)]

end MO294956

open OMA.S_mo_294956 (Space) in
theorem OMA.solution : type_of% @OMA.S_mo_294956.main := by
  refine ⟨1, one_pos, ?_⟩
  intro n μ hG hmean hcov f h ε hε hf_lip hf_diff hh_meas hgrad
  have : IsGaussian μ := hG
  obtain ⟨b, lam, hlam_bounds, hμ_eq⟩ := MO294956.gaussian_spectral_repr hmean hcov
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => (hlam_bounds i).1
  have hlam_le : ∀ i, lam i ≤ 1 := fun i => (hlam_bounds i).2
  let T : (Fin n → ℝ) → Space n := fun z => ∑ i : Fin n, (√(lam i) * z i) • b i
  have hT_meas : Measurable T := by fun_prop
  -- Split on whether all eigenvalues are 0 (degenerate dirac 0) or at least one is positive
  by_cases hall0 : ∀ i : Fin n, lam i = 0
  · -- Degenerate case: μ = dirac 0
    have hT0 : T = fun _ => (0 : Space n) := by
      ext z; simp [T, hall0]
    have hμ0 : μ = Measure.dirac 0 := by
      rw [hμ_eq, show (fun z : Fin n → ℝ => ∑ i : Fin n, (√(lam i) * z i) • b i) = T from rfl,
        hT0, Measure.map_const]
      simp
    refine ⟨fun _ => f 0, aemeasurable_const, ?_⟩
    rw [hμ0]
    have hzero : (fun x : Space n => f x - f 0) =ᵐ[Measure.dirac 0] (0 : Space n → ℝ) := by
      have hm : MeasurableSet {x : Space n | f x - f 0 = 0} :=
        (isClosed_eq (hf_lip.continuous.sub continuous_const) continuous_const).measurableSet
      rw [Filter.EventuallyEq]
      exact (ae_dirac_iff hm).mpr (by simp)
    rw [eLpNorm_congr_ae hzero, eLpNorm_zero]
    exact bot_le
  · push Not at hall0
    obtain ⟨i₀, hi₀_ne⟩ := hall0
    have hi₀ : 0 < lam i₀ := lt_of_le_of_ne (hlam_nn i₀) (Ne.symm hi₀_ne)
    -- Absolute continuity of norm pushforward and μ {0} = 0
    have hnorm_ac : μ.map norm ≪ volume := by
      rw [hμ_eq]; exact MO294956.norm_pushforward_ac b lam hlam_nn i₀ hi₀
    have hμ_zero : μ ({0} : Set (Space n)) = 0 := by
      have h1 : ({0} : Set (Space n)) = norm ⁻¹' {0} := by ext x; simp
      rw [h1, ← Measure.map_apply measurable_norm (measurableSet_singleton 0)]
      exact hnorm_ac (by simp)
    -- Extract a Borel measurable representative w of radialField h
    let w : Space n → Space n := hh_meas.mk (OMA.S_mo_294956.radialField h)
    have hw_meas : Measurable w := hh_meas.measurable_mk
    have hw_ae : OMA.S_mo_294956.radialField h =ᵐ[μ] w := hh_meas.ae_eq_mk
    let E₀ : Set (Space n) := {x : Space n | OMA.S_mo_294956.radialField h x ≠ w x}
    have hE₀ : μ E₀ = 0 := by rwa [← ae_iff]
    let E : Set (Space n) := toMeasurable μ E₀
    have hEm : MeasurableSet E := measurableSet_toMeasurable μ E₀
    have hE_zero : μ E = 0 := by rwa [measure_toMeasurable]
    have hE_zero' : (MO294956.piGauss n).map T E = 0 := by rwa [← hμ_eq]
    obtain ⟨u₀, hu₀_norm, hu₀_ae⟩ :=
      MO294956.exists_unit_ray_ae_notMem b lam hlam_nn i₀ hi₀ hEm hE_zero'
    -- Define bounded measurable ṽ : ℝ → ℝ
    let vtilde : ℝ → ℝ := fun r => max (-1 : ℝ) (min 1 ⟪w (r • u₀), u₀⟫)
    have hv_meas : Measurable vtilde := by
      have h1 : Measurable (fun r : ℝ => ⟪w (r • u₀), u₀⟫) :=
        ((hw_meas.comp (measurable_id.smul_const u₀)).inner measurable_const)
      exact measurable_const.max (measurable_const.min h1)
    have hv_bound : ∀ r : ℝ, |vtilde r| ≤ 1 := fun r => by
      dsimp only [vtilde]
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hv_ae_vol : ∀ᵐ r : ℝ ∂volume, 0 < r → vtilde r = max (-1 : ℝ) (min 1 (r * h r)) := by
      filter_upwards [hu₀_ae] with r hr hr_pos
      have hnotE₀ : r • u₀ ∉ E₀ := fun hm => hr hr_pos (subset_toMeasurable μ E₀ hm)
      simp only [E₀, mem_ofPred_eq, not_not] at hnotE₀
      have hrnorm : ‖r • u₀‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hu₀_norm, mul_one]
      have hinner : ⟪w (r • u₀), u₀⟫ = r * h r := by
        rw [← hnotE₀, OMA.S_mo_294956.radialField, hrnorm, smul_smul, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hu₀_norm, one_pow, mul_one, mul_comm]
      simp [vtilde, hinner]
    -- Define q₀(r) = ∫ t in 0..r, vtilde t
    let q₀ : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, vtilde t
    have hv_loc : LocallyIntegrable vtilde volume := by
      intro x
      refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_ball_lt_top.ne)).mono'
        hv_meas.aestronglyMeasurable (ae_of_all _ fun r => by rw [Real.norm_eq_abs]; exact hv_bound r)
    have hq₀_lip : LipschitzWith 1 q₀ := by
      refine LipschitzWith.of_dist_le_mul fun r₁ r₂ => ?_
      simp only [Real.dist_eq, NNReal.coe_one, one_mul, q₀]
      have hint_all : ∀ a b : ℝ, IntervalIntegrable vtilde volume a b := fun a b =>
        (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hv_meas.aestronglyMeasurable
          (ae_of_all _ fun r => by dsimp only; rw [Real.norm_eq_abs]; exact hv_bound r)
      have hsub : (∫ t in (0 : ℝ)..r₁, vtilde t) - (∫ t in (0 : ℝ)..r₂, vtilde t) =
          ∫ t in r₂..r₁, vtilde t := by
        have := intervalIntegral.integral_add_adjacent_intervals (hint_all 0 r₂) (hint_all r₂ r₁)
        linarith
      rw [hsub]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
        (a := r₂) (b := r₁) (f := vtilde) (fun t _ => by rw [Real.norm_eq_abs]; exact hv_bound t)
      simpa [Real.norm_eq_abs, abs_sub_comm] using h
    have hq₀_deriv_ae : ∀ᵐ r ∂volume, HasDerivAt q₀ (vtilde r) r := by
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hv_loc] with r hr
      exact hr 0
    -- Lift a.e. properties from volume on ℝ to μ via hnorm_ac
    have hq₀_grad_ae : ∀ᵐ x ∂μ,
        HasGradientAt (fun y : Space n => q₀ ‖y‖) ((vtilde ‖x‖ / ‖x‖) • x) x ∧
        vtilde ‖x‖ = max (-1 : ℝ) (min 1 (‖x‖ * h ‖x‖)) ∧ x ≠ 0 := by
      have hne0_ae : ∀ᵐ x ∂μ, x ≠ 0 := by rw [ae_iff]; simpa using hμ_zero
      have hvol_both : ∀ᵐ r ∂volume, HasDerivAt q₀ (vtilde r) r ∧
          (0 < r → vtilde r = max (-1 : ℝ) (min 1 (r * h r))) :=
        hq₀_deriv_ae.and hv_ae_vol
      have hμ_both : ∀ᵐ x ∂μ, HasDerivAt q₀ (vtilde ‖x‖) ‖x‖ ∧
          (0 < ‖x‖ → vtilde ‖x‖ = max (-1 : ℝ) (min 1 (‖x‖ * h ‖x‖))) := by
        have hnull : volume {r : ℝ | ¬(HasDerivAt q₀ (vtilde r) r ∧
            (0 < r → vtilde r = max (-1 : ℝ) (min 1 (r * h r))))} = 0 := by
          rwa [ae_iff] at hvol_both
        set B := toMeasurable volume {r : ℝ | ¬(HasDerivAt q₀ (vtilde r) r ∧
            (0 < r → vtilde r = max (-1 : ℝ) (min 1 (r * h r))))}
        have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
        have hB0 : volume B = 0 := by rwa [measure_toMeasurable]
        have hμB : μ (norm ⁻¹' B) = 0 := by
          rw [← Measure.map_apply measurable_norm hBm]; exact hnorm_ac hB0
        rw [ae_iff]
        refine measure_mono_null (t := norm ⁻¹' B) (fun x hx => subset_toMeasurable volume _ hx) hμB
      filter_upwards [hne0_ae, hμ_both] with x hx ⟨hd, hv⟩
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine ⟨?_, hv hpos, hx⟩
      have hgn := MO294956.hasGradientAt_norm_of_ne_zero hx
      rw [hasGradientAt_iff_hasFDerivAt] at hgn ⊢
      have hcomp := hd.comp_hasFDerivAt x hgn
      have hsmul : (InnerProductSpace.toDual ℝ (Space n)) ((vtilde ‖x‖ / ‖x‖) • x) =
          (vtilde ‖x‖) • (InnerProductSpace.toDual ℝ (Space n)) (‖x‖⁻¹ • x) := by
        ext y
        simp only [InnerProductSpace.toDual_apply_apply, smul_apply, real_inner_smul_left,
          smul_eq_mul, div_eq_mul_inv]
        ring
      exact hsmul.symm ▸ hcomp
    -- Define F(x) = f(x) - q₀(‖x‖) and G(z) = F(T z)
    let F : Space n → ℝ := fun x => f x - q₀ ‖x‖
    let G : (Fin n → ℝ) → ℝ := fun z => F (T z)
    have hF_lip : LipschitzWith 2 F := by
      have hq_norm : LipschitzWith 1 (fun x : Space n => q₀ ‖x‖) := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        have h1 := hq₀_lip.dist_le_mul ‖x‖ ‖y‖
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h1 ⊢
        exact h1.trans (by rw [dist_eq_norm]; exact abs_norm_sub_norm_le x y)
      have h1 := hf_lip.sub hq_norm
      norm_num at h1 ⊢
      exact h1
    have hG_lip : ∀ i z, LipschitzWith 2 (fun t => G (Function.update z i t)) := by
      intro i z
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
      have h1 := hF_lip.dist_le_mul (T (Function.update z i t₁)) (T (Function.update z i t₂))
      have hTdiff : T (Function.update z i t₁) - T (Function.update z i t₂) =
          (√(lam i) * (t₁ - t₂)) • b i := by
        dsimp only [T]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp only [Function.update_self, ← sub_smul]; congr 1; ring
        · intro j _ hji; simp [Function.update_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hdist : dist (T (Function.update z i t₁)) (T (Function.update z i t₂)) ≤ dist t₁ t₂ := by
        rw [dist_eq_norm, hTdiff, norm_smul, b.orthonormal.1 i, mul_one,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.dist_eq]
        have hsq : √(lam i) ≤ 1 := Real.sqrt_le_one.mpr (hlam_le i)
        nlinarith [dist_nonneg (x := t₁) (y := t₂)]
      exact h1.trans (mul_le_mul_of_nonneg_left hdist (by norm_num))
    -- Apply product Gaussian Poincaré to G
    have hpoinc := MO294956.pi_gaussian_poincare hG_lip
    -- Compare ∑ (∂_i G(z))² ≤ ‖∇F(T z)‖² ≤ ‖∇f(T z) - radialField h (T z)‖² a.e.
    have hF_grad_ae : ∀ᵐ x ∂μ,
        HasGradientAt F (gradient f x - (vtilde ‖x‖ / ‖x‖) • x) x ∧
        ‖gradient f x - (vtilde ‖x‖ / ‖x‖) • x‖ ≤ ‖gradient f x - OMA.S_mo_294956.radialField h x‖ := by
      filter_upwards [hf_diff, hq₀_grad_ae] with x hfd ⟨hqg, hv_eq, hx_ne⟩
      have hFg : HasGradientAt F (gradient f x - (vtilde ‖x‖ / ‖x‖) • x) x := by
        rw [hasGradientAt_iff_hasFDerivAt] at hqg ⊢
        rw [map_sub]
        exact hfd.hasGradientAt.hasFDerivAt.sub hqg
      refine ⟨hFg, ?_⟩
      have hnorm_gf : ‖gradient f x‖ ≤ 1 := by
        have h1 := norm_fderiv_le_of_lipschitz ℝ hf_lip (x₀ := x)
        have h2 : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
          rw [gradient, LinearIsometryEquiv.norm_map]
        simpa [h2] using h1
      rw [hv_eq]
      exact MO294956.clamp_gradient_le hx_ne hnorm_gf (h ‖x‖)
    -- Lift hF_grad_ae from μ = (piGauss n).map T to piGauss n
    have hG_grad_ae : ∀ᵐ z ∂MO294956.piGauss n,
        ∑ i : Fin n, (deriv (fun t => G (Function.update z i t)) (z i)) ^ 2 ≤
        ‖gradient f (T z) - OMA.S_mo_294956.radialField h (T z)‖ ^ 2 := by
      have hlift : ∀ᵐ z ∂MO294956.piGauss n,
          HasGradientAt F (gradient f (T z) - (vtilde ‖T z‖ / ‖T z‖) • T z) (T z) ∧
          ‖gradient f (T z) - (vtilde ‖T z‖ / ‖T z‖) • T z‖ ≤
            ‖gradient f (T z) - OMA.S_mo_294956.radialField h (T z)‖ := by
        rw [hμ_eq] at hF_grad_ae
        exact ae_of_ae_map hT_meas.aemeasurable hF_grad_ae
      filter_upwards [hlift] with z ⟨hFg, hle⟩
      set gF := gradient f (T z) - (vtilde ‖T z‖ / ‖T z‖) • T z
      have hpart : ∀ i : Fin n,
          deriv (fun t => G (Function.update z i t)) (z i) = √(lam i) * ⟪gF, b i⟫ := by
        intro i
        have hcurve : HasDerivAt (fun t : ℝ => T (Function.update z i t)) (√(lam i) • b i) (z i) := by
          have heq : (fun t : ℝ => T (Function.update z i t)) =
              fun t => T z + (√(lam i) * (t - z i)) • b i := by
            funext t
            have hdiff : T (Function.update z i t) - T z = (√(lam i) * (t - z i)) • b i := by
              dsimp only [T]
              rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
              · simp only [Function.update_self, ← sub_smul]; congr 1; ring
              · intro j _ hji; simp [Function.update_of_ne hji]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            exact eq_add_of_sub_eq' hdiff
          rw [heq]
          have h1 : HasDerivAt (fun t : ℝ => √(lam i) * (t - z i)) (√(lam i)) (z i) := by
            simpa using ((hasDerivAt_id (z i)).sub_const (z i)).const_mul (√(lam i))
          exact (h1.smul_const (b i)).const_add (T z)
        have hFg' : HasGradientAt F gF (T (Function.update z i (z i))) := by
          rwa [Function.update_eq_self]
        have hcomp := hFg'.hasFDerivAt.comp_hasDerivAt (z i) hcurve
        have hfun : (F ∘ fun t => T (Function.update z i t)) =
            fun t => G (Function.update z i t) := rfl
        rw [hfun] at hcomp
        rw [hcomp.deriv]
        simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_right]
      simp_rw [hpart]
      calc ∑ i : Fin n, (√(lam i) * ⟪gF, b i⟫) ^ 2
          = ∑ i : Fin n, lam i * ⟪gF, b i⟫ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_pow, Real.sq_sqrt (hlam_nn i)]
        _ ≤ ∑ i : Fin n, ⟪gF, b i⟫ ^ 2 :=
            Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hlam_le i)
        _ = ‖gF‖ ^ 2 := by
            have hp := b.sum_sq_inner_right gF
            refine (Finset.sum_congr rfl fun i _ => ?_).trans hp
            rw [real_inner_comm (b i) gF]
        _ ≤ ‖gradient f (T z) - OMA.S_mo_294956.radialField h (T z)‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
    -- Set c = ∫ F dμ and q(r) = q₀(r) + c
    let c : ℝ := ∫ x, F x ∂μ
    let q : ℝ → ℝ := fun r => q₀ r + c
    have hq₀c : Continuous q₀ := hq₀_lip.continuous
    refine ⟨q, by dsimp [q]; fun_prop, ?_⟩
    have hc_eq : c = ∫ w, G w ∂MO294956.piGauss n := by
      dsimp only [c, G]
      rw [hμ_eq, integral_map hT_meas.aemeasurable
        ((hF_lip.continuous).aestronglyMeasurable)]
    -- Compute eLpNorm (f - q ‖·‖) 2 μ ≤ ENNReal.ofReal (1 * ε)
    have hgrad_int : Integrable (fun x => ‖gradient f x - OMA.S_mo_294956.radialField h x‖ ^ 2) μ := by
      have hmeas_grad : AEMeasurable (fun x => gradient f x - OMA.S_mo_294956.radialField h x) μ := by
        have hg : Measurable (gradient f) :=
          (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
        exact hg.aemeasurable.sub hh_meas
      have hmem : MemLp (fun x => gradient f x - OMA.S_mo_294956.radialField h x) 2 μ :=
        ⟨hmeas_grad.aestronglyMeasurable, hgrad.trans_lt ENNReal.ofReal_lt_top⟩
      simpa using hmem.integrable_norm_pow' (p := 2)
    have hgrad_le_sq : ∫ x, ‖gradient f x - OMA.S_mo_294956.radialField h x‖ ^ 2 ∂μ ≤ ε ^ 2 := by
      have h1 : (∫⁻ x, ‖gradient f x - OMA.S_mo_294956.radialField h x‖ₑ ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          ENNReal.ofReal ε := by
        simpa [eLpNorm, eLpNorm', ENNReal.toReal_ofNat] using hgrad
      have h2 : ∫⁻ x, ‖gradient f x - OMA.S_mo_294956.radialField h x‖ₑ ^ (2 : ℝ) ∂μ ≤
          ENNReal.ofReal (ε ^ 2) := by
        have hpow := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 2)
        rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one] at hpow
        refine hpow.trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_nonneg hε (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      have h3 : ENNReal.ofReal (∫ x, ‖gradient f x - OMA.S_mo_294956.radialField h x‖ ^ 2 ∂μ) =
          ∫⁻ x, ‖gradient f x - OMA.S_mo_294956.radialField h x‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [ofReal_integral_eq_lintegral_ofReal hgrad_int (ae_of_all _ fun _ => sq_nonneg _)]
        refine lintegral_congr fun x => ?_
        rw [← Real.rpow_two,
          ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          ofReal_norm]
      rw [← h3, ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε)] at h2
      exact h2
    have hF_sq_le : ∫ x, (f x - q ‖x‖) ^ 2 ∂μ ≤ ε ^ 2 := by
      have hsub : (fun x => (f x - q ‖x‖) ^ 2) = fun x => (F x - c) ^ 2 := by
        ext x; dsimp only [F, q]; ring
      rw [hsub]
      have hμT : μ = (MO294956.piGauss n).map T := hμ_eq
      have hcont_Fc : Continuous (fun x : Space n => (F x - c) ^ 2) := by
        have hFc : Continuous F := hF_lip.continuous
        fun_prop
      have hLHS : ∫ x, (F x - c) ^ 2 ∂μ =
          ∫ z, (G z - ∫ w, G w ∂MO294956.piGauss n) ^ 2 ∂MO294956.piGauss n := by
        rw [hμT, integral_map hT_meas.aemeasurable hcont_Fc.aestronglyMeasurable, hc_eq]
      have hRHS : ∫ z, ‖gradient f (T z) - OMA.S_mo_294956.radialField h (T z)‖ ^ 2
            ∂MO294956.piGauss n =
          ∫ x, ‖gradient f x - OMA.S_mo_294956.radialField h x‖ ^ 2 ∂μ := by
        have hgm := hgrad_int.aestronglyMeasurable
        rw [hμT] at hgm
        rw [hμT, integral_map hT_meas.aemeasurable hgm]
      have hint_lhs : Integrable (fun z => ∑ i : Fin n,
          (deriv (fun t => G (Function.update z i t)) (z i)) ^ 2) (MO294956.piGauss n) :=
        integrable_finsetSum _ fun i _ => MO294956.coord_lip_integrable_deriv_sq hG_lip i
      have hint_rhs : Integrable (fun z =>
          ‖gradient f (T z) - OMA.S_mo_294956.radialField h (T z)‖ ^ 2) (MO294956.piGauss n) := by
        have hm := hgrad_int.aestronglyMeasurable
        rw [hμ_eq] at hgrad_int hm
        exact (integrable_map_measure hm hT_meas.aemeasurable).mp hgrad_int
      rw [hLHS]
      calc ∫ z, (G z - ∫ w, G w ∂MO294956.piGauss n) ^ 2 ∂MO294956.piGauss n
          ≤ ∫ z, ∑ i : Fin n, (deriv (fun t => G (Function.update z i t)) (z i)) ^ 2
              ∂MO294956.piGauss n := hpoinc
        _ ≤ ∫ z, ‖gradient f (T z) - OMA.S_mo_294956.radialField h (T z)‖ ^ 2
              ∂MO294956.piGauss n := integral_mono_ae hint_lhs hint_rhs hG_grad_ae
        _ = ∫ x, ‖gradient f x - OMA.S_mo_294956.radialField h x‖ ^ 2 ∂μ := hRHS
        _ ≤ ε ^ 2 := hgrad_le_sq
    -- Convert L² integral bound back to eLpNorm
    have hF_sq_int : Integrable (fun x => (f x - q ‖x‖) ^ 2) μ := by
      have hsub : (fun x => (f x - q ‖x‖) ^ 2) = fun x => (F x - c) ^ 2 := by
        ext x; dsimp only [F, q]; ring
      have hμT : μ = (MO294956.piGauss n).map T := hμ_eq
      have hcont_Fc : Continuous (fun x : Space n => (F x - c) ^ 2) := by
        have hFc : Continuous F := hF_lip.continuous
        fun_prop
      rw [hsub, hμT, integrable_map_measure hcont_Fc.aestronglyMeasurable hT_meas.aemeasurable]
      have hmem : MemLp (fun z => G z - c) 2 (MO294956.piGauss n) :=
        (MO294956.coord_lip_memLp_two hG_lip).sub (memLp_const c)
      simpa [Function.comp_def, G, Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow' (p := 2)
    rw [one_mul, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    have hlint : ∫⁻ x, ‖f x - q ‖x‖‖ₑ ^ (2 : ℝ) ∂μ =
        ENNReal.ofReal (∫ x, (f x - q ‖x‖) ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hF_sq_int (ae_of_all _ fun _ => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [hlint]
    calc (ENNReal.ofReal (∫ x, (f x - q ‖x‖) ^ 2 ∂μ)) ^ ((1 : ℝ) / 2)
        ≤ (ENNReal.ofReal (ε ^ 2)) ^ ((1 : ℝ) / 2) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hF_sq_le) (by positivity)
      _ = ENNReal.ofReal ε := by
          rw [← Real.rpow_two, ← ENNReal.ofReal_rpow_of_nonneg hε (by norm_num),
            ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0),
            ENNReal.rpow_one]
