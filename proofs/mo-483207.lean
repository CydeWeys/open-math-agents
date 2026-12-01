import OMAStatements.S_mo_483207

open MeasureTheory Filter
open scoped Interval

private noncomputable def rawOpFun (f : ContinuousMap ℂ ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-z) * ∫ t in (0 : ℝ)..1, z * (Complex.exp ((t : ℂ) * z) * f ((t : ℂ) * z))

private lemma hasDerivAt_rawIntegral (f : OMA.S_mo_483207.entire) (z₀ : ℂ) :
    HasDerivAt
      (fun z : ℂ => ∫ t in (0 : ℝ)..1, z * (Complex.exp ((t : ℂ) * z) * f.1 ((t : ℂ) * z)))
      (Complex.exp z₀ * f.1 z₀) z₀ := by
  have hf : Differentiable ℂ (fun w : ℂ => f.1 w) := f.2
  let h : ℂ → ℂ := fun w => Complex.exp w * f.1 w
  have hh : Differentiable ℂ h := by fun_prop
  have hh'_cont : Continuous (deriv h) := (hh.contDiff (n := 1)).continuous_deriv le_rfl
  let F : ℂ → ℝ → ℂ := fun z t => z * h ((t : ℂ) * z)
  let F' : ℂ → ℝ → ℂ := fun z t => h ((t : ℂ) * z) + z * ((t : ℂ) * deriv h ((t : ℂ) * z))
  have hF_cont : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℂ × ℝ => p.1 * h ((p.2 : ℂ) * p.1))
    fun_prop
  have hF'_cont : Continuous (Function.uncurry F') := by
    change Continuous (fun p : ℂ × ℝ =>
      h ((p.2 : ℂ) * p.1) + p.1 * ((p.2 : ℂ) * deriv h ((p.2 : ℂ) * p.1)))
    fun_prop
  have hK_comp : IsCompact (Metric.closedBall z₀ 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := (hK_comp.image hF'_cont.norm).bddAbove
  have hF_meas : ∀ᶠ z in nhds z₀,
      AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc 0 1)) :=
    Eventually.of_forall fun z => (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F z₀) volume 0 1 :=
    (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.uIoc 0 1)) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ z ∈ Metric.closedBall z₀ 1, ‖F' z t‖ ≤ C :=
    Eventually.of_forall fun t ht z hz => by
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le zero_le_one] using ht)
      exact hC ⟨(z, t), ⟨hz, ht'⟩, rfl⟩
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ z ∈ Metric.closedBall z₀ 1, HasDerivAt (fun x => F x t) (F' z t) z :=
    Eventually.of_forall fun t _ z _ => by
      have hlin : HasDerivAt (fun x : ℂ => (t : ℂ) * x) (t : ℂ) z :=
        ((hasDerivAt_id z).const_mul (t : ℂ)).congr_deriv (mul_one _)
      have hhz : HasDerivAt (fun x : ℂ => h ((t : ℂ) * x))
          ((t : ℂ) * deriv h ((t : ℂ) * z)) z :=
        ((hh.differentiableAt.hasDerivAt).comp z hlin).congr_deriv (mul_comm _ _)
      exact ((hasDerivAt_id z).mul hhz).congr_deriv (by simp [F'])
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds z₀ one_pos) hF_meas hF_int hF'_meas h_bound
    intervalIntegrable_const h_diff).2
  have hint_eq : ∫ t in (0 : ℝ)..1, F' z₀ t = h z₀ := by
    let G : ℝ → ℂ := fun t => (t : ℂ) * h ((t : ℂ) * z₀)
    have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (F' z₀ t) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * z₀) z₀ t :=
        (h1.mul_const z₀).congr_deriv (one_mul z₀)
      have h2 : HasDerivAt (fun x : ℝ => h ((x : ℂ) * z₀)) (z₀ * deriv h ((t : ℂ) * z₀)) t :=
        ((hh.differentiableAt.hasDerivAt).scomp t hlin).congr_deriv (by simp [smul_eq_mul, mul_comm])
      exact (h1.mul h2).congr_deriv (by simp only [F']; ring)
    have hF'int : IntervalIntegrable (F' z₀) volume 0 1 :=
      (hF'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hF'int]
    simp [G]
  rwa [hint_eq] at hmain

private lemma hasDerivAt_rawOpFun (f : OMA.S_mo_483207.entire) (z : ℂ) :
    HasDerivAt (rawOpFun f.1) (f.1 z - rawOpFun f.1 z) z := by
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-w)) (-Complex.exp (-z)) z := by
    simpa using (hasDerivAt_neg z).cexp
  refine (hexp.mul (hasDerivAt_rawIntegral f z)).congr_deriv ?_
  simp only [rawOpFun]
  have h1 : Complex.exp (-z) * Complex.exp z = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc
    (-Complex.exp (-z) * ∫ t in (0 : ℝ)..1, z * (Complex.exp ((t : ℂ) * z) * f.1 ((t : ℂ) * z))) +
        Complex.exp (-z) * (Complex.exp z * f.1 z)
        = Complex.exp (-z) * (Complex.exp z * f.1 z) -
          Complex.exp (-z) * ∫ t in (0 : ℝ)..1, z * (Complex.exp ((t : ℂ) * z) * f.1 ((t : ℂ) * z)) := by ring
    _ = f.1 z - Complex.exp (-z) * ∫ t in (0 : ℝ)..1, z * (Complex.exp ((t : ℂ) * z) * f.1 ((t : ℂ) * z)) := by
          rw [← mul_assoc, h1, one_mul]

private noncomputable def rawOp (f : OMA.S_mo_483207.entire) : OMA.S_mo_483207.entire :=
  ⟨⟨rawOpFun f.1, continuous_iff_continuousAt.2 fun z => (hasDerivAt_rawOpFun f z).continuousAt⟩,
    fun z => (hasDerivAt_rawOpFun f z).differentiableAt⟩

theorem OMA.solution : type_of% @OMA.S_mo_483207.main := by
  let Rlin : OMA.S_mo_483207.entire →ₗ[ℂ] OMA.S_mo_483207.entire :=
    { toFun := rawOp
      map_add' := fun f g => by
        ext z
        simp only [rawOp, ContinuousMap.coe_mk, Submodule.coe_add, ContinuousMap.add_apply,
          rawOpFun]
        have hf_int : IntervalIntegrable
            (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * f.1 ((t : ℂ) * z))) volume 0 1 := by
          have hc : Continuous (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * f.1 ((t : ℂ) * z))) := by
            fun_prop
          exact hc.intervalIntegrable 0 1
        have hg_int : IntervalIntegrable
            (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * g.1 ((t : ℂ) * z))) volume 0 1 := by
          have hc : Continuous (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * g.1 ((t : ℂ) * z))) := by
            fun_prop
          exact hc.intervalIntegrable 0 1
        simp_rw [mul_add]
        rw [intervalIntegral.integral_add hf_int hg_int, mul_add]
      map_smul' := fun c f => by
        ext z
        simp only [rawOp, ContinuousMap.coe_mk, RingHom.id_apply, SetLike.val_smul,
          ContinuousMap.smul_apply, smul_eq_mul, rawOpFun]
        have hmul : (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * (c * f.1 ((t : ℂ) * z)))) =
            fun t : ℝ => c • (z * (Complex.exp ((t : ℂ) * z) * f.1 ((t : ℂ) * z))) := by
          ext t; simp [smul_eq_mul]; ring
        rw [hmul, intervalIntegral.integral_smul, smul_eq_mul]
        ring }
  have hR_cont : Continuous Rlin := by
    rw [continuous_iff_continuousAt]
    intro f₀
    rw [ContinuousAt, Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    change Tendsto (fun f : OMA.S_mo_483207.entire => (Rlin f).1) (nhds f₀) (nhds (Rlin f₀).1)
    rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly, tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    have hK_bdd : Bornology.IsBounded K := hK.isBounded
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ ∀ z ∈ K, ‖z‖ ≤ r := by
      obtain ⟨r, hr⟩ := hK_bdd.subset_closedBall (0 : ℂ)
      exact ⟨max r 0, le_max_right _ _, fun z hz => by
        have := mem_closedBall_zero_iff.1 (hr hz)
        exact this.trans (le_max_left _ _)⟩
    let K' : Set ℂ := Metric.closedBall (0 : ℂ) r
    have hK' : IsCompact K' := isCompact_closedBall 0 r
    have hid : TendstoLocallyUniformly (fun (f : OMA.S_mo_483207.entire) w => f.1 w)
        (fun w => f₀.1 w) (nhds f₀) :=
      ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 continuous_subtype_val.continuousAt.tendsto
    have hunif : TendstoUniformlyOn (fun (f : OMA.S_mo_483207.entire) w => f.1 w)
        (fun w => f₀.1 w) (nhds f₀) K' :=
      (tendstoLocallyUniformly_iff_forall_isCompact.1 hid) K' hK'
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    let M : ℝ := max 1 (Real.exp r * (r * Real.exp r))
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [hunif (ε / (2 * M)) (by positivity)] with f hf z hz
    have hzr : ‖z‖ ≤ r := hr z hz
    have hdiff_sub : (Rlin f₀).1 z - (Rlin f).1 z =
        Complex.exp (-z) * ∫ t in (0 : ℝ)..1,
          z * (Complex.exp ((t : ℂ) * z) * (f₀.1 ((t : ℂ) * z) - f.1 ((t : ℂ) * z))) := by
      simp only [Rlin, LinearMap.coe_mk, AddHom.coe_mk, rawOp, ContinuousMap.coe_mk, rawOpFun]
      have hf0_int : IntervalIntegrable
          (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * f₀.1 ((t : ℂ) * z))) volume 0 1 := by
        have hc : Continuous (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * f₀.1 ((t : ℂ) * z))) := by
          fun_prop
        exact hc.intervalIntegrable 0 1
      have hf_int : IntervalIntegrable
          (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * f.1 ((t : ℂ) * z))) volume 0 1 := by
        have hc : Continuous (fun t : ℝ => z * (Complex.exp ((t : ℂ) * z) * f.1 ((t : ℂ) * z))) := by
          fun_prop
        exact hc.intervalIntegrable 0 1
      rw [← mul_sub, ← intervalIntegral.integral_sub hf0_int hf_int]
      congr 2
      ext t
      ring
    rw [Complex.dist_eq, hdiff_sub, norm_mul]
    have hexp_neg : ‖Complex.exp (-z)‖ ≤ Real.exp r := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.2 (le_trans (neg_le_abs _) (le_trans (Complex.abs_re_le_norm z) hzr))
    have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ‖z * (Complex.exp ((t : ℂ) * z) * (f₀.1 ((t : ℂ) * z) - f.1 ((t : ℂ) * z)))‖ ≤
          r * Real.exp r * (ε / (2 * M)) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2
      have htz_norm : ‖(t : ℂ) * z‖ ≤ r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
        calc
          t * ‖z‖ ≤ 1 * r := mul_le_mul ht1 hzr (norm_nonneg z) zero_le_one
          _ = r := one_mul r
      have htz_mem : (t : ℂ) * z ∈ K' := mem_closedBall_zero_iff.2 htz_norm
      have hexp_tz : ‖Complex.exp ((t : ℂ) * z)‖ ≤ Real.exp r := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans htz_norm)
      have hf_dist : ‖f₀.1 ((t : ℂ) * z) - f.1 ((t : ℂ) * z)‖ < ε / (2 * M) := by
        simpa [Complex.dist_eq] using hf ((t : ℂ) * z) htz_mem
      rw [norm_mul, norm_mul]
      calc
        ‖z‖ * (‖Complex.exp ((t : ℂ) * z)‖ * ‖f₀.1 ((t : ℂ) * z) - f.1 ((t : ℂ) * z)‖)
            ≤ r * (Real.exp r * (ε / (2 * M))) := by
              refine mul_le_mul hzr (mul_le_mul hexp_tz hf_dist.le (norm_nonneg _)
                (Real.exp_pos r).le) (by positivity) hr0
        _ = r * Real.exp r * (ε / (2 * M)) := by ring
    have hint_le : ‖∫ t in (0 : ℝ)..1,
        z * (Complex.exp ((t : ℂ) * z) * (f₀.1 ((t : ℂ) * z) - f.1 ((t : ℂ) * z)))‖ ≤
        r * Real.exp r * (ε / (2 * M)) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := r * Real.exp r * (ε / (2 * M))) fun t ht => hbound t (by simpa using ht)
      simpa using hle
    calc
      ‖Complex.exp (-z)‖ * ‖∫ t in (0 : ℝ)..1,
          z * (Complex.exp ((t : ℂ) * z) * (f₀.1 ((t : ℂ) * z) - f.1 ((t : ℂ) * z)))‖
          ≤ Real.exp r * (r * Real.exp r * (ε / (2 * M))) :=
            mul_le_mul hexp_neg hint_le (norm_nonneg _) (Real.exp_pos r).le
      _ = (Real.exp r * (r * Real.exp r)) * (ε / (2 * M)) := by ring
      _ ≤ M * (ε / (2 * M)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  refine ⟨⟨Rlin, hR_cont⟩, fun f z => ⟨rfl, ?_⟩⟩
  have hderiv : deriv (fun w : ℂ => (rawOp f).1 w) z = f.1 z - (rawOp f).1 z :=
    (hasDerivAt_rawOpFun f z).deriv
  change (rawOp f).1 z + deriv (fun w : ℂ => (rawOp f).1 w) z = f.1 z
  rw [hderiv]
  abel
