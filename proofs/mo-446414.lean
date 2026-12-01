import OMAStatements.S_mo_446414

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_446414.main) := by
  intro h
  let μ : Measure (Fin 1 → ℝ) := volume
  let S : Set (Fin 1 → ℝ) := Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) 1)
  have hs_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hs_vol : μ S = 1 := by
    change volume (Set.univ.pi fun _ : Fin 1 => Set.Ioo (0 : ℝ) 1) = 1
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    simp [Real.volume_Ioo]
  have hs_ne_top : μ S ≠ ⊤ := by rw [hs_vol]; exact ENNReal.one_ne_top
  have hs_ne_zero : μ S ≠ 0 := by rw [hs_vol]; exact one_ne_zero
  let ind : (Fin 1 → ℝ) → ℂ := S.indicator (fun _ => (1 : ℂ))
  have hind_mem : MemLp ind 2 μ := memLp_indicator_const 2 hs_meas (1 : ℂ) (Or.inr hs_ne_top)
  let φ : Lp ℂ 2 μ := hind_mem.toLp ind
  have hφ_ae : (φ : (Fin 1 → ℝ) → ℂ) =ᵐ[μ] ind := hind_mem.coeFn_toLp
  let uf : ℝ → (Fin 1 → ℝ) → ℂ := fun s ξ => Complex.exp (Complex.I * (s : ℂ) * (ξ 0 : ℂ)) * ind ξ
  have huf_meas : ∀ s : ℝ, AEStronglyMeasurable (uf s) μ := fun s =>
    ((Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0)))).measurable.aestronglyMeasurable).mul
      hind_mem.aestronglyMeasurable
  have huf_norm : ∀ s : ℝ, ∀ ξ : Fin 1 → ℝ, ‖uf s ξ‖ = ‖ind ξ‖ := fun s ξ => by
    have hexp : ‖Complex.exp (Complex.I * (s : ℂ) * (ξ 0 : ℂ))‖ = 1 := by
      have harg : Complex.I * (s : ℂ) * (ξ 0 : ℂ) = ((s * ξ 0 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    simp [uf, hexp]
  have huf_mem : ∀ s : ℝ, MemLp (uf s) 2 μ := fun s =>
    hind_mem.mono (huf_meas s) (Filter.Eventually.of_forall fun ξ => (huf_norm s ξ).le)
  let u : ℝ → Lp ℂ 2 μ := fun s => (huf_mem s).toLp (uf s)
  have hu_ae : ∀ s : ℝ, ∀ᵐ ξ ∂μ, u s ξ = Complex.exp (Complex.I * (1 : ℝ) * (s : ℂ) * (ξ 0 : ℂ)) * φ ξ := by
    intro s
    filter_upwards [(huf_mem s).coeFn_toLp, hφ_ae] with ξ h1 h2
    rw [h1, h2]
    simp [uf]
  let vf : (Fin 1 → ℝ) → ℂ := fun ξ => Complex.I * (ξ 0 : ℂ) * ind ξ
  have hvf_meas : AEStronglyMeasurable vf μ :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0))).measurable.aestronglyMeasurable).mul
      hind_mem.aestronglyMeasurable
  have hvf_norm : ∀ ξ : Fin 1 → ℝ, ‖vf ξ‖ ≤ ‖ind ξ‖ := fun ξ => by
    by_cases hξ : ξ ∈ S
    · have h01 : ξ 0 ∈ Set.Ioo (0 : ℝ) 1 := hξ 0 trivial
      have hnorm : ‖Complex.I * (ξ 0 : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg h01.1.le]
        exact h01.2.le
      calc
        ‖vf ξ‖ = ‖Complex.I * (ξ 0 : ℂ)‖ * ‖ind ξ‖ := by simp [vf]
        _ ≤ 1 * ‖ind ξ‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
        _ = ‖ind ξ‖ := one_mul _
    · simp [vf, ind, hξ]
  have hvf_mem : MemLp vf 2 μ :=
    hind_mem.mono hvf_meas (Filter.Eventually.of_forall hvf_norm)
  let v : Lp ℂ 2 μ := hvf_mem.toLp vf
  have hv_ae : (v : (Fin 1 → ℝ) → ℂ) =ᵐ[μ] vf := hvf_mem.coeFn_toLp
  have hderiv : HasDerivAt u v 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero_norm' ?_ (by
      have h0 : Filter.Tendsto (fun s : ℝ => ‖s‖ * ‖φ‖) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds (0 * ‖φ‖)) := by
        simpa using (((continuous_norm.tendsto (0 : ℝ)).mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).mul_const ‖φ‖)
      simpa using h0)
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with s hs_ne hs_ball
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hs_ne
    rw [Metric.mem_ball, dist_zero_right] at hs_ball
    have hdiff_ae : ∀ᵐ ξ ∂μ, ‖((slope u 0 s - v : Lp ℂ 2 μ) : (Fin 1 → ℝ) → ℂ) ξ‖ ≤ ‖s‖ * ‖φ ξ‖ := by
      have hu0 : (u 0 : (Fin 1 → ℝ) → ℂ) =ᵐ[μ] ind := by
        filter_upwards [(huf_mem 0).coeFn_toLp] with ξ hξ
        rw [hξ]
        simp [uf]
      filter_upwards [Lp.coeFn_sub (slope u 0 s) v,
        Lp.coeFn_smul (s⁻¹ : ℝ) (u s - u 0),
        Lp.coeFn_sub (u s) (u 0),
        (huf_mem s).coeFn_toLp, hu0, hv_ae, hφ_ae] with ξ h1 h2 h3 h4 h5 h6 h7
      have hslope_eq : slope u 0 s = s⁻¹ • (u s - u 0) := by
        simp [slope_def_module, sub_zero]
      rw [h1, Pi.sub_apply, hslope_eq, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6, h7]
      by_cases hξ : ξ ∈ S
      · have h01 : ξ 0 ∈ Set.Ioo (0 : ℝ) 1 := hξ 0 trivial
        let w : ℂ := Complex.I * (s : ℂ) * (ξ 0 : ℂ)
        have hw_norm : ‖w‖ ≤ ‖s‖ := by
          have h1' : ‖(ξ 0 : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_of_nonneg h01.1.le]
            exact h01.2.le
          calc
            ‖w‖ = ‖Complex.I‖ * ‖(s : ℂ)‖ * ‖(ξ 0 : ℂ)‖ := by simp [w]
            _ = 1 * ‖s‖ * ‖(ξ 0 : ℂ)‖ := by simp [Complex.norm_I, Complex.norm_real]
            _ ≤ 1 * ‖s‖ * 1 := by gcongr
            _ = ‖s‖ := by ring
        have hwb : ‖w‖ / ((2 : ℕ).succ : ℝ) ≤ 1 / 2 := by
          have : ‖w‖ < 1 := hw_norm.trans_lt hs_ball
          norm_num at *
          linarith
        have hexp := Complex.exp_bound' (n := 2) hwb
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
          Nat.factorial_two, Nat.cast_ofNat] at hexp
        have hexp' : ‖Complex.exp w - (1 + w)‖ ≤ ‖s‖ ^ 2 := by
          calc
            ‖Complex.exp w - (1 + w)‖ ≤ ‖w‖ ^ 2 / 2 * 2 := hexp
            _ = ‖w‖ ^ 2 := by ring
            _ ≤ ‖s‖ ^ 2 := by gcongr
        have hsmul : (s⁻¹ : ℝ) • (uf s ξ - ind ξ) - vf ξ =
            (s⁻¹ : ℂ) * (Complex.exp w - (1 + w)) * ind ξ := by
          simp only [uf, vf, w, Complex.real_smul, Complex.ofReal_inv]
          have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs_ne
          field_simp [hs0]
          ring
        rw [hsmul, norm_mul, norm_mul, norm_inv, Complex.norm_real]
        have hspos : 0 < ‖s‖ := norm_pos_iff.2 hs_ne
        calc
          ‖s‖⁻¹ * ‖Complex.exp w - (1 + w)‖ * ‖ind ξ‖
              ≤ ‖s‖⁻¹ * (‖s‖ ^ 2) * ‖ind ξ‖ := by gcongr
          _ = ‖s‖ * ‖ind ξ‖ := by field_simp [hspos.ne']
      · simp [uf, vf, ind, hξ]
    have hnorm_le : ‖slope u 0 s - v‖ ≤ ‖s‖ * ‖φ‖ := by
      have he : eLpNorm (slope u 0 s - v) 2 μ ≤ eLpNorm (‖s‖ • (φ : (Fin 1 → ℝ) → ℂ)) 2 μ := by
        refine eLpNorm_mono_ae ?_
        filter_upwards [hdiff_ae] with ξ hξ
        simpa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (norm_nonneg s)] using hξ
      have hφ_eq : ‖φ‖ = (eLpNorm (φ : (Fin 1 → ℝ) → ℂ) 2 μ).toReal := Lp.norm_def φ
      have hleft : ‖slope u 0 s - v‖ = (eLpNorm (slope u 0 s - v : Lp ℂ 2 μ) 2 μ).toReal :=
        Lp.norm_def _
      rw [hleft, hφ_eq]
      have hsm : eLpNorm (‖s‖ • (φ : (Fin 1 → ℝ) → ℂ)) 2 μ =
          ENNReal.ofReal ‖s‖ * eLpNorm (φ : (Fin 1 → ℝ) → ℂ) 2 μ := by
        rw [eLpNorm_const_smul, enorm_norm, ofReal_norm]
      rw [hsm] at he
      have htop : eLpNorm (φ : (Fin 1 → ℝ) → ℂ) 2 μ ≠ ⊤ := (Lp.memLp φ).eLpNorm_ne_top
      have hto : (eLpNorm (slope u 0 s - v : Lp ℂ 2 μ) 2 μ).toReal ≤
          (ENNReal.ofReal ‖s‖ * eLpNorm (φ : (Fin 1 → ℝ) → ℂ) 2 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) he
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg s)] using hto
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hnorm_le
  have hconc := h 1 0 1 φ u v hu_ae hderiv
  have hbad : ∀ᵐ ξ ∂μ, Complex.I * (ξ 0 : ℂ) * ind ξ = -Complex.I * (1 : ℝ) * (ξ 0 : ℂ) * ind ξ := by
    filter_upwards [hconc, hv_ae, hφ_ae] with ξ h1 h2 h3
    calc
      Complex.I * (ξ 0 : ℂ) * ind ξ = vf ξ := rfl
      _ = v ξ := h2.symm
      _ = -Complex.I * (1 : ℝ) * (ξ 0 : ℂ) * φ ξ := h1
      _ = -Complex.I * (1 : ℝ) * (ξ 0 : ℂ) * ind ξ := by rw [h3]
  have hex : ∃ ξ ∈ S, Complex.I * (ξ 0 : ℂ) * ind ξ = -Complex.I * (1 : ℝ) * (ξ 0 : ℂ) * ind ξ := by
    by_contra hnone
    push Not at hnone
    have hzero : μ S = 0 := by
      refine measure_mono_null (fun ξ hξ => ?_) hbad
      exact hnone ξ hξ
    exact hs_ne_zero hzero
  obtain ⟨ξ, hξS, hξeq⟩ := hex
  have h01 : ξ 0 ∈ Set.Ioo (0 : ℝ) 1 := hξS 0 trivial
  have hind1 : ind ξ = 1 := Set.indicator_of_mem hξS _
  rw [hind1] at hξeq
  simp only [mul_one, Complex.ofReal_one] at hξeq
  have h2 : (2 : ℂ) * Complex.I * (ξ 0 : ℂ) = 0 := by linear_combination hξeq
  have hne0 : (ξ 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h01.1.ne'
  simp [Complex.I_ne_zero, hne0] at h2
