import OMAStatements.S_mo_347538
import Mathlib

open MeasureTheory Complex Filter Topology
open scoped FourierTransform RealInnerProductSpace SchwartzMap ContDiff

private lemma memLp_gauss_aux {d : ℕ} {b : ℝ} (hb : 0 < b) (a : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun y : EuclideanSpace ℝ (Fin d) => ((Real.exp (-b * ‖y - a‖ ^ 2) : ℝ) : ℂ)) 2 volume := by
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-(2 * b) * ‖y‖ ^ 2)) := by
    have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
      (b := ((2 * b : ℝ) : ℂ)) (by simpa using hb) 0 0
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using hc.norm
  have hint_shift :
      Integrable (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-(2 * b) * ‖y - a‖ ^ 2)) :=
    hint.comp_sub_right a
  rw [memLp_two_iff_integrable_sq_norm]
  · refine hint_shift.congr (ae_of_all _ fun y => ?_)
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1
    ring
  · exact Continuous.aestronglyMeasurable (by fun_prop)

private lemma memLp_gauss_real_half {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-‖y - a‖ ^ 2 / 2)) 2 volume := by
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-‖y - a‖ ^ 2)) := by
    have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin d))
      (b := (1 : ℂ)) (by norm_num) 0 0
    have h0 : Integrable (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-‖y‖ ^ 2)) := by
      simpa [Complex.norm_exp, ← Complex.ofReal_pow] using hc.norm
    exact h0.comp_sub_right a
  rw [memLp_two_iff_integrable_sq_norm]
  · refine hint.congr (ae_of_all _ fun y => ?_)
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1
    ring
  · exact Continuous.aestronglyMeasurable (by fun_prop)

private lemma integrable_half_gauss_mul_norm {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (g : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-‖y - a‖ ^ 2 / 2) * ‖g y‖) := by
  exact (memLp_gauss_real_half a).integrable_mul (Lp.memLp g).norm

private def contDiffCompact_to_schwartz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (η : V → ℝ) (hη_diff : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η) : 𝓢(V, ℂ) where
  toFun x := (η x : ℂ)
  smooth' := Complex.ofRealCLM.contDiff.comp hη_diff
  decay' k n := by
    let f : V → ℂ := fun x => (η x : ℂ)
    have hf_diff : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hη_diff
    have hf_supp : HasCompactSupport f := by
      refine hη_supp.comp_left Complex.ofReal_zero
    have hK : IsCompact (tsupport f) := hf_supp
    let φ : V → ℝ := fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖
    have hφ_cont : Continuous φ := by
      refine (continuous_norm.pow k).mul ?_
      exact ((hf_diff.of_le (mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).continuous_iteratedFDeriv le_rfl).norm
    obtain ⟨C, hC⟩ := hK.bddAbove_image hφ_cont.continuousOn
    refine ⟨max C 0, fun x => ?_⟩
    change φ x ≤ max C 0
    by_cases hx : x ∈ tsupport f
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ n f x = 0 := by
        have hnot : x ∉ tsupport (iteratedFDeriv ℝ n f) := fun h =>
          hx (tsupport_iteratedFDeriv_subset n h)
        exact image_eq_zero_of_notMem_tsupport hnot
      have hφ0 : φ x = 0 := by simp [φ, hzero]
      rw [hφ0]
      exact le_max_right C 0

theorem OMA.solution : type_of% @OMA.S_mo_347538.main := by
  intro d
  let V := EuclideanSpace ℝ (Fin d)
  obtain ⟨x, hx_dense⟩ := TopologicalSpace.exists_dense_seq V
  have hG : ∀ n : ℕ, MemLp
      (fun y : V => ((Real.exp (-‖y - x n‖ ^ 2) : ℝ) : ℂ)) 2 volume := by
    intro n
    simpa using memLp_gauss_aux (b := 1) (by norm_num) (x n)
  refine ⟨x, hG, ?_⟩
  let K : Submodule ℂ (Lp (α := V) ℂ 2 volume) :=
    Submodule.span ℂ (Set.range fun n : ℕ => (hG n).toLp _)
  rw [← Submodule.orthogonal_eq_bot_iff]
  rw [eq_bot_iff]
  intro g hg
  rw [Submodule.mem_bot]
  have h_orth_seq : ∀ n : ℕ,
      ∫ y : V, ((Real.exp (-‖y - x n‖ ^ 2) : ℝ) : ℂ) * g y = 0 := by
    intro n
    have hmem : (hG n).toLp _ ∈ K.topologicalClosure :=
      Submodule.le_topologicalClosure K (Submodule.subset_span ⟨n, rfl⟩)
    have hinner : inner ℂ ((hG n).toLp _) g = 0 :=
      (K.topologicalClosure.mem_orthogonal g).mp hg _ hmem
    rw [L2.inner_def] at hinner
    have hae : (fun y : V => inner ℂ (((hG n).toLp _) y) (g y)) =ᵐ[volume]
        fun y : V => ((Real.exp (-‖y - x n‖ ^ 2) : ℝ) : ℂ) * g y := by
      filter_upwards [(hG n).coeFn_toLp] with y hy
      rw [hy, RCLike.inner_apply, starRingEnd_apply, Complex.star_def,
        Complex.conj_ofReal, mul_comm]
    rw [integral_congr_ae hae] at hinner
    exact hinner
  let F : V → ℂ := fun a => ∫ y : V, ((Real.exp (-‖y - a‖ ^ 2) : ℝ) : ℂ) * g y
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro a₀
    let bound : V → ℝ := fun y => Real.exp 1 * (Real.exp (-‖y - a₀‖ ^ 2 / 2) * ‖g y‖)
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    · filter_upwards with a
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable g)
    · filter_upwards [Metric.ball_mem_nhds a₀ zero_lt_one] with a ha
      filter_upwards with y
      have ha_dist : ‖a - a₀‖ ≤ 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at ha
        exact ha.le
      have hnorm_tri : ‖y - a₀‖ ^ 2 ≤ 2 * ‖y - a‖ ^ 2 + 2 := by
        have h1 : ‖y - a₀‖ ≤ ‖y - a‖ + ‖a - a₀‖ := by
          rw [← sub_add_sub_cancel y a a₀]
          exact norm_add_le _ _
        have h2 : (‖y - a‖ + ‖a - a₀‖) ^ 2 ≤ 2 * ‖y - a‖ ^ 2 + 2 * ‖a - a₀‖ ^ 2 := by
          nlinarith [sq_nonneg (‖y - a‖ - ‖a - a₀‖)]
        have h3 : ‖y - a₀‖ ^ 2 ≤ (‖y - a‖ + ‖a - a₀‖) ^ 2 := by
          gcongr
        have ha_sq : ‖a - a₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (a - a₀)]
        linarith
      have hexp_le : Real.exp (-‖y - a‖ ^ 2) ≤ Real.exp 1 * Real.exp (-‖y - a₀‖ ^ 2 / 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      calc ‖((Real.exp (-‖y - a‖ ^ 2) : ℝ) : ℂ) * g y‖
          = Real.exp (-‖y - a‖ ^ 2) * ‖g y‖ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ (Real.exp 1 * Real.exp (-‖y - a₀‖ ^ 2 / 2)) * ‖g y‖ := by
              gcongr
        _ = bound y := by simp [bound, mul_assoc]
    · exact (integrable_half_gauss_mul_norm a₀ g).const_mul (Real.exp 1)
    · filter_upwards with y
      have hcont_y : Continuous fun a : V => ((Real.exp (-‖y - a‖ ^ 2) : ℝ) : ℂ) * g y := by
        fun_prop
      exact hcont_y.continuousAt
  have hF_zero : ∀ a : V, F a = 0 := by
    have hfun : F = fun _ => (0 : ℂ) := hx_dense.equalizer hF_cont continuous_const (funext h_orth_seq)
    intro a
    exact congrFun hfun a
  let h : V → ℂ := fun y => ((Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ) * g y
  have hh_int : Integrable h := by
    change Integrable (fun y : V => ((Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ) * g y)
    convert (memLp_gauss_aux (b := 1) (by norm_num) (0 : V)).integrable_mul (Lp.memLp g) using 2
    simp
  have h_fourier_zero : ∀ ξ : V, 𝓕 h ξ = 0 := by
    intro ξ
    let φ : ℂ → ℂ := fun z => ∫ y : V, Complex.exp (z * (⟪y, ξ⟫ : ℂ)) * h y
    have hφ_real : ∀ t : ℝ, φ (t : ℂ) = 0 := by
      intro t
      let a : V := (t / 2) • ξ
      have hid : ∀ y : V, -‖y‖ ^ 2 + t * ⟪y, ξ⟫ = -‖y - a‖ ^ 2 + ‖a‖ ^ 2 := by
        intro y
        rw [norm_sub_sq_real]
        simp only [a, real_inner_smul_right]
        ring
      have h_integrand : ∀ y : V, Complex.exp ((t : ℂ) * (⟪y, ξ⟫ : ℂ)) * h y =
          Complex.exp ((‖a‖ ^ 2 : ℝ)) * (((Real.exp (-‖y - a‖ ^ 2) : ℝ) : ℂ) * g y) := by
        intro y
        have hexp_real : Real.exp (t * ⟪y, ξ⟫) * Real.exp (-‖y‖ ^ 2) =
            Real.exp (‖a‖ ^ 2) * Real.exp (-‖y - a‖ ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          linarith [hid y]
        dsimp [h]
        rw [← Complex.ofReal_mul (t : ℝ), ← Complex.ofReal_exp, ← Complex.ofReal_exp (‖a‖ ^ 2)]
        rw [← mul_assoc, ← Complex.ofReal_mul, hexp_real, Complex.ofReal_mul, mul_assoc]
      simp_rw [φ, h_integrand, integral_const_mul]
      rw [show (∫ y : V, ((Real.exp (-‖y - a‖ ^ 2) : ℝ) : ℂ) * g y) = F a from rfl, hF_zero a,
        mul_zero]
    have hφ_diff : Differentiable ℂ φ := by
      intro z₀
      let R : ℝ := ‖z₀‖ + 1
      let C : ℝ := R * ‖ξ‖
      let Kbound : ℝ := ‖ξ‖ * Real.exp ((C + 1) ^ 2 / 2)
      let bound : V → ℝ := fun y => Kbound * (Real.exp (-‖y‖ ^ 2 / 2) * ‖g y‖)
      have hbound_int : Integrable bound := by
        simpa [bound] using (integrable_half_gauss_mul_norm (0 : V) g).const_mul Kbound
      let H : ℂ → V → ℂ := fun z y => Complex.exp (z * (⟪y, ξ⟫ : ℂ)) * h y
      let H' : ℂ → V → ℂ := fun z y => (⟪y, ξ⟫ : ℂ) * Complex.exp (z * (⟪y, ξ⟫ : ℂ)) * h y
      have h_gauss_bound : ∀ z ∈ Metric.ball z₀ 1, ∀ y : V,
          ‖Complex.exp (z * (⟪y, ξ⟫ : ℂ)) * h y‖ ≤
            Real.exp (C ^ 2 / 2) * (Real.exp (-‖y‖ ^ 2 / 2) * ‖g y‖) := by
        intro z hz y
        have hzR : ‖z‖ ≤ R := by
          rw [Metric.mem_ball, dist_eq_norm] at hz
          calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by abel_nf
            _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
            _ ≤ ‖z₀‖ + 1 := by linarith
        have hre : (z * (⟪y, ξ⟫ : ℂ)).re ≤ C * ‖y‖ := by
          calc (z * (⟪y, ξ⟫ : ℂ)).re ≤ ‖z * (⟪y, ξ⟫ : ℂ)‖ := Complex.re_le_norm _
            _ = ‖z‖ * |⟪y, ξ⟫| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ R * (‖y‖ * ‖ξ‖) := by gcongr; exact abs_real_inner_le_norm y ξ
            _ = C * ‖y‖ := by simp [C, mul_comm, mul_assoc]
        have hsq : C * ‖y‖ - ‖y‖ ^ 2 ≤ C ^ 2 / 2 + (-‖y‖ ^ 2 / 2) := by
          nlinarith [sq_nonneg (‖y‖ - C)]
        calc ‖Complex.exp (z * (⟪y, ξ⟫ : ℂ)) * h y‖
            = Real.exp (z * (⟪y, ξ⟫ : ℂ)).re * (Real.exp (-‖y‖ ^ 2) * ‖g y‖) := by
                simp only [h, norm_mul, Complex.norm_exp, Complex.norm_real,
                  Real.norm_of_nonneg (Real.exp_pos _).le]
          _ ≤ Real.exp (C * ‖y‖) * (Real.exp (-‖y‖ ^ 2) * ‖g y‖) := by gcongr
          _ = Real.exp (C * ‖y‖ - ‖y‖ ^ 2) * ‖g y‖ := by
                rw [← mul_assoc, ← Real.exp_add, sub_eq_add_neg]
          _ ≤ Real.exp (C ^ 2 / 2 + (-‖y‖ ^ 2 / 2)) * ‖g y‖ := by gcongr
          _ = Real.exp (C ^ 2 / 2) * (Real.exp (-‖y‖ ^ 2 / 2) * ‖g y‖) := by
                rw [Real.exp_add, mul_assoc]
      have hH_int0 : Integrable (H z₀) := by
        refine ((integrable_half_gauss_mul_norm (0 : V) g).const_mul (Real.exp (C ^ 2 / 2))).mono'
          ((Continuous.aestronglyMeasurable (by fun_prop)).mul hh_int.1) ?_
        filter_upwards with y
        simpa [H] using h_gauss_bound z₀ (Metric.mem_ball_self zero_lt_one) y
      have hH_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (H z) volume := by
        filter_upwards with z
        exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hh_int.1
      have hH'_meas : AEStronglyMeasurable (H' z₀) volume := by
        exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (Continuous.aestronglyMeasurable (by fun_prop))).mul hh_int.1
      have h_bound : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖H' z y‖ ≤ bound y := by
        filter_upwards with y
        intro z hz
        have hzR : ‖z‖ ≤ R := by
          rw [Metric.mem_ball, dist_eq_norm] at hz
          calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by abel_nf
            _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
            _ ≤ ‖z₀‖ + 1 := by linarith
        have hre : (z * (⟪y, ξ⟫ : ℂ)).re ≤ C * ‖y‖ := by
          calc (z * (⟪y, ξ⟫ : ℂ)).re ≤ ‖z * (⟪y, ξ⟫ : ℂ)‖ := Complex.re_le_norm _
            _ = ‖z‖ * |⟪y, ξ⟫| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ R * (‖y‖ * ‖ξ‖) := by gcongr; exact abs_real_inner_le_norm y ξ
            _ = C * ‖y‖ := by simp [C, mul_comm, mul_assoc]
        have hy_exp : ‖y‖ ≤ Real.exp ‖y‖ := by linarith [Real.add_one_le_exp ‖y‖]
        have hsq : (C + 1) * ‖y‖ - ‖y‖ ^ 2 ≤ (C + 1) ^ 2 / 2 + (-‖y‖ ^ 2 / 2) := by
          nlinarith [sq_nonneg (‖y‖ - (C + 1))]
        calc ‖H' z y‖
            = |⟪y, ξ⟫| * Real.exp (z * (⟪y, ξ⟫ : ℂ)).re * (Real.exp (-‖y‖ ^ 2) * ‖g y‖) := by
                simp only [H', h, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
                  Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
          _ ≤ (‖y‖ * ‖ξ‖) * Real.exp (C * ‖y‖) * (Real.exp (-‖y‖ ^ 2) * ‖g y‖) := by
                gcongr
                exact abs_real_inner_le_norm y ξ
          _ ≤ (Real.exp ‖y‖ * ‖ξ‖) * Real.exp (C * ‖y‖) * (Real.exp (-‖y‖ ^ 2) * ‖g y‖) := by
                gcongr
          _ = ‖ξ‖ * Real.exp ((C + 1) * ‖y‖ - ‖y‖ ^ 2) * ‖g y‖ := by
                have hexp3 : Real.exp ‖y‖ * Real.exp (C * ‖y‖) * Real.exp (-‖y‖ ^ 2) =
                    Real.exp ((C + 1) * ‖y‖ - ‖y‖ ^ 2) := by
                  rw [← Real.exp_add, ← Real.exp_add]
                  congr 1
                  ring
                calc (Real.exp ‖y‖ * ‖ξ‖) * Real.exp (C * ‖y‖) * (Real.exp (-‖y‖ ^ 2) * ‖g y‖)
                    = ‖ξ‖ * (Real.exp ‖y‖ * Real.exp (C * ‖y‖) * Real.exp (-‖y‖ ^ 2)) * ‖g y‖ := by
                        ring
                  _ = ‖ξ‖ * Real.exp ((C + 1) * ‖y‖ - ‖y‖ ^ 2) * ‖g y‖ := by rw [hexp3]
          _ ≤ ‖ξ‖ * Real.exp ((C + 1) ^ 2 / 2 + (-‖y‖ ^ 2 / 2)) * ‖g y‖ := by gcongr
          _ = bound y := by
                rw [Real.exp_add]
                simp [bound, Kbound, mul_assoc]
      have h_diff : ∀ᵐ y ∂volume, ∀ z ∈ Metric.ball z₀ 1, HasDerivAt (H · y) (H' z y) z := by
        filter_upwards with y z _
        have hd : HasDerivAt (fun w : ℂ => Complex.exp (w * (⟪y, ξ⟫ : ℂ)))
            (Complex.exp (z * (⟪y, ξ⟫ : ℂ)) * (⟪y, ξ⟫ : ℂ)) z := by
          simpa using ((hasDerivAt_id z).mul_const (⟪y, ξ⟫ : ℂ)).cexp
        simpa [H, H', mul_comm (⟪y, ξ⟫ : ℂ)] using hd.mul_const (h y)
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
        hH_meas hH_int0 hH'_meas h_bound hbound_int h_diff).2.differentiableAt
    have hφ_eq_zero : ∀ z : ℂ, φ z = 0 := by
      have h_an : AnalyticOnNhd ℂ φ Set.univ :=
        Complex.analyticOnNhd_univ_iff_differentiable.mpr hφ_diff
      have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), φ z = 0 := by
        have htend : Tendsto (fun n : ℕ => ((1 / (n + 1 : ℝ) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hreal : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ) : ℝ)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
          · filter_upwards with n
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
            positivity
        exact htend.frequently (Eventually.of_forall fun n : ℕ => hφ_real (1 / (n + 1 : ℝ))).frequently
      intro z
      exact h_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
        (Set.mem_univ 0) hfreq (Set.mem_univ z)
    rw [Real.fourier_eq']
    have hval := hφ_eq_zero (-2 * Real.pi * Complex.I)
    simpa [φ, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hval
  have hh_ae_zero : ∀ᵐ y ∂volume, h y = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh_int.locallyIntegrable
      fun η hη_diff hη_supp => ?_
    let ηS : 𝓢(V, ℂ) := contDiffCompact_to_schwartz η hη_diff hη_supp
    let ψ : 𝓢(V, ℂ) := 𝓕⁻ ηS
    have hψ_int : Integrable (ψ : V → ℂ) volume := ψ.integrable
    have h_fubini := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
      Real.continuous_fourierChar continuous_inner hψ_int hh_int
    have hflip : (innerₗ V).flip = innerₗ V := by
      ext a b
      simpa using real_inner_comm b a
    rw [hflip] at h_fubini
    have hψ_f : (𝓕 (ψ : V → ℂ)) = fun x => (η x : ℂ) := by
      have h1 : 𝓕 ψ = ηS := FourierTransform.fourier_fourierInv_eq ηS
      ext x
      rw [← SchwartzMap.fourier_coe, h1]
      rfl
    have h_rhs : ∫ ξ : V, (ψ ξ) • VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ V) h ξ = 0 := by
      have h0 : ∀ ξ : V, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ V) h ξ = 0 :=
        fun ξ => h_fourier_zero ξ
      simp [h0]
    rw [h_rhs] at h_fubini
    have h_lhs : (∫ x : V, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ V) (ψ : V → ℂ) x • h x) =
        ∫ x : V, η x • h x := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have hy : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ V) (ψ : V → ℂ) y =
          (η y : ℂ) := congrFun hψ_f y
      dsimp only
      rw [hy]
      simp [Complex.real_smul]
    rw [h_lhs] at h_fubini
    exact h_fubini
  have hg_ae_zero : (g : V → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hh_ae_zero] with y hy
    have hy' : ((Real.exp (-‖y‖ ^ 2) : ℝ) : ℂ) * g y = 0 := hy
    rw [mul_eq_zero] at hy'
    rcases hy' with hexp | hg0
    · exact absurd hexp (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))
    · exact hg0
  exact Lp.ext (hg_ae_zero.trans (Lp.coeFn_zero ℂ 2 volume).symm)
