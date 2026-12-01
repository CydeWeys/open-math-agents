import OMAStatements.S_mo_401707
import Mathlib

open OMA.S_mo_401707 Set Filter MeasureTheory MeasureTheory.Measure
open scoped Topology InnerProductSpace NNReal

private def pt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private lemma norm_sq_pt (a b : ℝ) : ‖pt a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [pt, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma norm_pt (a b : ℝ) : ‖pt a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_pt]

theorem OMA.solution : type_of% @OMA.S_mo_401707.main := by
  intro H
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => ‖x‖ ^ 2 - 1
  let W : Set (EuclideanSpace ℝ (Fin 2)) := {x | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  have hne : (φ ⁻¹' ({0} : Set ℝ)).Nonempty := by
    refine ⟨pt 1 0, ?_⟩
    simp [φ, norm_sq_pt]
  have hcomp : IsCompact W := by
    have hsub : W ⊆ Metric.closedBall 0 2 := fun x hx => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hclosed : IsClosed W :=
      (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset hclosed hsub
  have hinter : φ ⁻¹' ({0} : Set ℝ) ⊆ interior W := by
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 2}
    have hUopen : IsOpen U :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hUW : U ⊆ W := fun x hx => ⟨hx.1.le, hx.2.le⟩
    intro x hx
    apply interior_maximal hUW hUopen
    simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, sub_eq_zero] at hx
    have hnx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
    exact ⟨by linarith, by linarith⟩
  have hcd : ContDiffOn ℝ 1 φ W :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn
  have hfd : ∀ x ∈ W, fderiv ℝ φ x ≠ 0 := by
    intro x hx h0
    have hxeq : (fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖ ^ 2) = fun y => ⟪y, y⟫_ℝ := by
      ext y; exact (real_inner_self_eq_norm_sq y).symm
    have hsub : fderiv ℝ φ x = fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) => ‖y‖ ^ 2) x :=
      fderiv_sub_const 1
    have hval : fderiv ℝ φ x x = 2 * ‖x‖ ^ 2 := by
      rw [hsub, hxeq]
      change (fderiv ℝ (fun t => ⟪id t, id t⟫_ℝ) x) x = 2 * ‖x‖ ^ 2
      rw [fderiv_inner_apply ℝ differentiableAt_id differentiableAt_id]
      simp
      ring
    rw [h0] at hval
    simp only [zero_apply] at hval
    have hnx : (1 / 2 : ℝ) ≤ ‖x‖ := hx.1
    nlinarith
  have ht0 : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, |t| < t₀ → φ ⁻¹' {t} ⊆ W := by
    refine ⟨1 / 2, by norm_num, fun t ht x hx => ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, φ] at hx
    have h1 : (1 / 2 : ℝ) < ‖x‖ ^ 2 := by linarith [abs_lt.mp ht]
    have h2 : ‖x‖ ^ 2 < 3 / 2 := by linarith [abs_lt.mp ht]
    have hnn := norm_nonneg x
    exact ⟨by nlinarith, by nlinarith⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := Set.indicator (Metric.sphere 0 1) (fun _ => 1)
  have hf_int : Integrable f volume := by
    have hae : f =ᵐ[volume] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      have hsub : {x | ¬f x = 0} ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        intro x hx
        by_contra hxs
        simp [f] at hx
        exact hxs (by simpa [Metric.mem_sphere, dist_zero_right] using hx)
      exact measure_mono_null hsub (Measure.addHaar_sphere volume 0 1)
    exact (integrable_zero _ _ _).congr hae.symm
  have hlim := H φ W hne hcomp hinter hcd hfd ht0 f hf_int
  have hpre0 : φ ⁻¹' ({0} : Set ℝ) = Metric.sphere 0 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, sub_eq_zero, Metric.mem_sphere,
      dist_zero_right]
    constructor <;> intro h
    · nlinarith [norm_nonneg x]
    · rw [h]; norm_num
  have hzero : ∀ t : ℝ, t ≠ 0 → ∫ x in φ ⁻¹' {t}, f x ∂(μH[1]) = 0 := by
    intro t ht
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff, φ] at hx
    have hns : x ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right]
      intro h1
      apply ht
      rw [← hx, h1]
      norm_num
    exact Set.indicator_of_notMem hns _
  have htend0 : Tendsto (fun t : ℝ => ∫ x in φ ⁻¹' {t}, f x ∂(μH[1])) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (hzero t ht).symm)
  have heq0 : ∫ x in φ ⁻¹' ({0} : Set ℝ), f x ∂(μH[1]) = 0 :=
    tendsto_nhds_unique hlim htend0
  rw [hpre0] at heq0
  have hint_pos : 0 < ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x ∂(μH[1]) := by
    have h_eq : ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, f x ∂(μH[1]) =
        (μH[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
      have hcongr : Set.EqOn f (fun _ => 1) (Metric.sphere 0 1) := fun x hx =>
        Set.indicator_of_mem hx _
      rw [setIntegral_congr_fun Metric.isClosed_sphere.measurableSet hcongr, setIntegral_const,
        smul_eq_mul, mul_one, Measure.real]
    rw [h_eq]
    have hlow : (2 : ENNReal) ≤ μH[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => x 0
      have hp_lip : LipschitzWith 1 p := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        simpa [p, Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) 0
      have hp_img : Set.Icc (-1 : ℝ) 1 ⊆ p '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        intro u hu
        refine ⟨pt u (Real.sqrt (1 - u ^ 2)), ?_, ?_⟩
        · simp only [Metric.mem_sphere, dist_zero_right, norm_pt]
          have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
          rw [Real.sq_sqrt h1u]
          norm_num [add_sub_cancel]
        · simp [p, pt]
      have himg := hp_lip.hausdorffMeasure_image_le zero_le_one
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      simp at himg
      calc
        (2 : ENNReal) = volume (Set.Icc (-1 : ℝ) 1) := by
          rw [Real.volume_Icc]; norm_num
        _ ≤ volume (p '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := measure_mono hp_img
        _ ≤ μH[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := himg
    have htop : μH[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) < ⊤ := by
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ => pt (Real.cos θ) (Real.sin θ)
      have hγ_lip : LipschitzWith 2 γ := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro θ₁ θ₂
        rw [dist_eq_norm]
        have hcos : |Real.cos θ₁ - Real.cos θ₂| ≤ |θ₁ - θ₂| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ₁ θ₂
        have hsin : |Real.sin θ₁ - Real.sin θ₂| ≤ |θ₁ - θ₂| := by
          simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul θ₁ θ₂
        have hsq : ‖γ θ₁ - γ θ₂‖ ^ 2 ≤ (2 * |θ₁ - θ₂|) ^ 2 := by
          have hsub : γ θ₁ - γ θ₂ = pt (Real.cos θ₁ - Real.cos θ₂) (Real.sin θ₁ - Real.sin θ₂) := by
            ext i; fin_cases i <;> simp [γ, pt]
          rw [hsub, norm_sq_pt]
          have hc2 : (Real.cos θ₁ - Real.cos θ₂) ^ 2 ≤ |θ₁ - θ₂| ^ 2 := by
            rw [← sq_abs (Real.cos θ₁ - Real.cos θ₂)]
            exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
          have hs2 : (Real.sin θ₁ - Real.sin θ₂) ^ 2 ≤ |θ₁ - θ₂| ^ 2 := by
            rw [← sq_abs (Real.sin θ₁ - Real.sin θ₂)]
            exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
          nlinarith [sq_nonneg |θ₁ - θ₂|]
        have hle : ‖γ θ₁ - γ θ₂‖ ≤ 2 * |θ₁ - θ₂| := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ 2 * |θ₁ - θ₂|)]
          exact Real.sqrt_le_sqrt hsq
        simpa [Real.dist_eq] using hle
      have hγ_img : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
          γ '' Set.Icc 0 (2 * Real.pi) := by
        intro x hx
        simp only [Metric.mem_sphere, dist_zero_right] at hx
        let z : ℂ := ⟨x 0, x 1⟩
        have hz : ‖z‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_apply]
          have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1), ← hx, hsq]
          congr 1; ring
        have hexp : Complex.exp (z.arg * Complex.I) = z := by
          simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
        let θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
        have hθ_mem : θ ∈ Set.Icc 0 (2 * Real.pi) := by
          dsimp [θ]
          split_ifs with harg
          · exact ⟨harg, le_trans (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
          · have hneg := Complex.neg_pi_lt_arg z
            exact ⟨by linarith, by linarith⟩
        refine ⟨θ, hθ_mem, ?_⟩
        have hcos_sin : Real.cos θ = x 0 ∧ Real.sin θ = x 1 := by
          have hre := congrArg Complex.re hexp
          have him := congrArg Complex.im hexp
          rw [Complex.exp_mul_I] at hre him
          simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
            Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im, mul_one, sub_zero,
            add_zero, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, zero_add] at hre him
          dsimp [θ]
          split_ifs
          · exact ⟨hre, him⟩
          · exact ⟨by simpa [Real.cos_add_two_pi] using hre, by simpa [Real.sin_add_two_pi] using him⟩
        ext i
        fin_cases i
        · exact hcos_sin.1
        · exact hcos_sin.2
      have himg := hγ_lip.hausdorffMeasure_image_le zero_le_one (Set.Icc (0 : ℝ) (2 * Real.pi))
      calc
        μH[1] (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
            ≤ μH[1] (γ '' Set.Icc 0 (2 * Real.pi)) := measure_mono hγ_img
        _ ≤ (((2 : ℝ≥0) : ENNReal) ^ (1 : ℝ)) * μH[1] (Set.Icc (0 : ℝ) (2 * Real.pi)) := himg
        _ < ⊤ := by
              rw [hausdorffMeasure_real, Real.volume_Icc]
              apply ENNReal.mul_lt_top
              · simp [ENNReal.rpow_one]
              · exact ENNReal.ofReal_lt_top
    exact ENNReal.toReal_pos (by positivity) htop.ne
  linarith
