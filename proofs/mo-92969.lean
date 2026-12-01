import OMAStatements.S_mo_92969

open MeasureTheory Metric Topology ENNReal NNReal
open scoped Pointwise
open OMA.S_mo_92969

section
private lemma nontrivial_space {n : ℕ} (hn : 0 < n) : Nontrivial (Space n) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h => by
    simpa using congr_arg (fun x : Space n => x ⟨0, hn⟩) h⟩⟩

private lemma toSphere_real_univ_pos {n : ℕ} (hn : 0 < n) :
    0 < ((volume : Measure (Space n)).toSphere).real Set.univ := by
  have := nontrivial_space hn
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (by simp [hn.ne', (Metric.measure_ball_pos volume (0 : Space n) zero_lt_one).ne'])
    (measure_ne_top _ _)
private noncomputable def negSphere {n : ℕ} : sphere (0 : Space n) 1 → sphere (0 : Space n) 1 :=
  fun u => ⟨-u.1, by simp⟩

private lemma measurePreserving_negSphere (n : ℕ) :
    MeasurePreserving (negSphere (n := n))
      (volume : Measure (Space n)).toSphere (volume : Measure (Space n)).toSphere := by
  have hmeas : Measurable (negSphere (n := n)) :=
    (continuous_neg.comp continuous_subtype_val).subtype_mk _ |>.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hmeas_pre : MeasurableSet (negSphere (n := n) ⁻¹' s) := hs.preimage hmeas
  rw [(volume : Measure (Space n)).toSphere_apply' hs,
    (volume : Measure (Space n)).toSphere_apply' hmeas_pre]
  congr 1
  have himg : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (negSphere (n := n) ⁻¹' s)) =
      -(Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    rw [Set.mem_neg]
    constructor
    · rintro ⟨t, ht, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨t, ht, -(v : Space n), ⟨negSphere v, hv, rfl⟩, by dsimp; rw [smul_neg]⟩
    · rintro ⟨t, ht, _, ⟨v, hv, rfl⟩, hxy⟩
      refine ⟨t, ht, -(v : Space n), ⟨negSphere v, ?_, rfl⟩, ?_⟩
      · simpa [negSphere] using hv
      · dsimp at hxy ⊢; rw [smul_neg, hxy, neg_neg]
  have hneg_eq : -(Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
      (-1 : ℝ) • (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext y
    rw [Set.mem_neg, Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  rw [himg, hneg_eq, Measure.addHaar_smul]
  simp

private lemma average_negSphere {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : sphere (0 : Space n) 1 → E) (hg : Continuous g) :
    (⨍ u, g (negSphere u) ∂(volume : Measure (Space n)).toSphere) =
      ⨍ u, g u ∂(volume : Measure (Space n)).toSphere := by
  simp only [average_eq]
  congr 1
  have hmeas : Measurable (negSphere (n := n)) :=
    (continuous_neg.comp continuous_subtype_val).subtype_mk _ |>.measurable
  conv_rhs => rw [← (measurePreserving_negSphere n).map_eq]
  exact (integral_map hmeas.aemeasurable hg.aestronglyMeasurable).symm

private lemma u0_norm_le {n : ℕ} (hn : 0 < n) (u : sphere (0 : Space n) 1) :
    ‖(u : Space n) ⟨0, hn⟩‖ ≤ 1 := by
  have hu : ‖(u : Space n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  calc ‖(u : Space n) ⟨0, hn⟩‖ ≤ ‖(u : Space n)‖ := PiLp.norm_apply_le _ _
    _ = 1 := hu

private noncomputable def phiSphere (n : ℕ) (hn : 0 < n) (z : ℂ) : ℂ :=
  ⨍ u : sphere (0 : Space n) 1,
    Complex.exp (z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ∂(volume : Measure (Space n)).toSphere

private noncomputable def coeffSphere (n : ℕ) (hn : 0 < n) (k : ℕ) : ℂ :=
  (⨍ u : sphere (0 : Space n) 1,
    ((u : Space n) ⟨0, hn⟩ : ℂ) ^ k ∂(volume : Measure (Space n)).toSphere) / (k.factorial : ℂ)

private noncomputable def hSphere (n : ℕ) (hn : 0 < n) (z : ℂ) : ℂ :=
  ∑' k : ℕ, coeffSphere n hn (k + 2) * z ^ k

private lemma norm_coeffSphere_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ‖coeffSphere n hn k‖ ≤ 1 / (k.factorial : ℝ) := by
  let σ := (volume : Measure (Space n)).toSphere
  have hσ_pos : 0 < σ.real Set.univ := toSphere_real_univ_pos hn
  have hbound : ‖⨍ u : sphere (0 : Space n) 1, ((u : Space n) ⟨0, hn⟩ : ℂ) ^ k ∂σ‖ ≤ 1 := by
    rw [average_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hint : ‖∫ u : sphere (0 : Space n) 1, ((u : Space n) ⟨0, hn⟩ : ℂ) ^ k ∂σ‖ ≤
        ∫ _ : sphere (0 : Space n) 1, (1 : ℝ) ∂σ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrable_const 1) (ae_of_all _ fun u => ?_)
      dsimp only
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (u0_norm_le hn u)
    calc (σ.real Set.univ)⁻¹ * ‖∫ u, ((u : Space n) ⟨0, hn⟩ : ℂ) ^ k ∂σ‖
        ≤ (σ.real Set.univ)⁻¹ * (∫ _, (1 : ℝ) ∂σ) := by gcongr
      _ = 1 := by
          rw [integral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hσ_pos.ne']
  rw [coeffSphere, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right hbound (by positivity)

private lemma phiSphere_eq_tsum {n : ℕ} (hn : 0 < n) (z : ℂ) :
    phiSphere n hn z = ∑' k : ℕ, coeffSphere n hn k * z ^ k := by
  let σ := (volume : Measure (Space n)).toSphere
  have hcont : ∀ u : sphere (0 : Space n) 1,
      Complex.exp (z * ((u : Space n) ⟨0, hn⟩ : ℂ)) =
        ∑' k : ℕ, (z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ^ k / (k.factorial : ℂ) := fun u =>
    by rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp_rw [phiSphere, hcont]
  have hint : ∀ k : ℕ, Integrable
      (fun u : sphere (0 : Space n) 1 => (z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ^ k / (k.factorial : ℂ)) σ :=
    fun k => Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  have hsum : Summable (fun k : ℕ => ∫ u : sphere (0 : Space n) 1,
      ‖(z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ^ k / (k.factorial : ℂ)‖ ∂σ) := by
    have hle : ∀ k : ℕ, ∫ u : sphere (0 : Space n) 1,
        ‖(z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ^ k / (k.factorial : ℂ)‖ ∂σ ≤
        σ.real Set.univ * (‖z‖ ^ k / (k.factorial : ℝ)) := fun k => by
      have h1 : ∀ u : sphere (0 : Space n) 1,
          ‖(z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
          ‖z‖ ^ k / (k.factorial : ℝ) := fun u => by
        rw [norm_div, Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        calc ‖z‖ * |((u : Space n) ⟨0, hn⟩)| ≤ ‖z‖ * 1 := by gcongr; exact u0_norm_le hn u
          _ = ‖z‖ := mul_one _
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (integrable_const _) (ae_of_all _ h1)).trans_eq ?_
      rw [integral_const, smul_eq_mul]
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) hle ?_
    exact (Real.summable_pow_div_factorial ‖z‖).mul_left _
  have hsum_enn : (∑' k : ℕ, ∫⁻ u : sphere (0 : Space n) 1,
      ‖(z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ^ k / (k.factorial : ℂ)‖ₑ ∂σ) ≠ ⊤ := by
    let a : ℕ → ℝ≥0 := fun k => ⟨‖z‖ ^ k / (k.factorial : ℝ), by positivity⟩
    have ha_sum : Summable a := by
      rw [← NNReal.summable_coe]
      exact Real.summable_pow_div_factorial ‖z‖
    have hle_lint : ∀ k : ℕ, ∫⁻ u : sphere (0 : Space n) 1,
        ‖(z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ^ k / (k.factorial : ℂ)‖ₑ ∂σ ≤
        (a k : ℝ≥0∞) * σ Set.univ := fun k => by
      have h1 : ∀ u : sphere (0 : Space n) 1,
          ‖(z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ^ k / (k.factorial : ℂ)‖ₑ ≤ (a k : ℝ≥0∞) := fun u => by
        change (‖(z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ^ k / (k.factorial : ℂ)‖₊ : ℝ≥0∞) ≤ (a k : ℝ≥0∞)
        rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
        change ‖(z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤ ‖z‖ ^ k / (k.factorial : ℝ)
        rw [norm_div, Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        calc ‖z‖ * |((u : Space n) ⟨0, hn⟩)| ≤ ‖z‖ * 1 := by gcongr; exact u0_norm_le hn u
          _ = ‖z‖ := mul_one _
      calc ∫⁻ u : sphere (0 : Space n) 1,
            ‖(z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ^ k / (k.factorial : ℂ)‖ₑ ∂σ
          ≤ ∫⁻ _ : sphere (0 : Space n) 1, (a k : ℝ≥0∞) ∂σ := lintegral_mono h1
        _ = (a k : ℝ≥0∞) * σ Set.univ := lintegral_const _
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle_lint)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr ha_sum) (measure_ne_top σ Set.univ)
  have hs_int : Summable (fun k : ℕ => ∫ u : sphere (0 : Space n) 1,
      (z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ^ k / (k.factorial : ℂ) ∂σ) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => norm_integral_le_integral_norm _) hsum)
  rw [average_eq, integral_tsum (fun k => (hint k).aestronglyMeasurable) hsum_enn,
    ← (hs_int.hasSum.const_smul (σ.real Set.univ)⁻¹).tsum_eq]
  congr 1 with k
  simp_rw [mul_pow, mul_div_assoc, integral_const_mul, integral_div]
  rw [Complex.real_smul, coeffSphere, average_eq, Complex.real_smul]
  ring

private lemma coeffSphere_zero {n : ℕ} (hn : 0 < n) : coeffSphere n hn 0 = 1 := by
  have hσ_pos := toSphere_real_univ_pos hn
  simp only [coeffSphere, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, average_eq,
    integral_const, Complex.real_smul, Complex.ofReal_inv, mul_one]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hσ_pos.ne')

private lemma coeffSphere_one {n : ℕ} (hn : 0 < n) : coeffSphere n hn 1 = 0 := by
  have heq : (⨍ u : sphere (0 : Space n) 1, ((u : Space n) ⟨0, hn⟩ : ℂ)
      ∂(volume : Measure (Space n)).toSphere) =
      -(⨍ u : sphere (0 : Space n) 1, ((u : Space n) ⟨0, hn⟩ : ℂ)
      ∂(volume : Measure (Space n)).toSphere) := by
    conv_lhs => rw [← average_negSphere (n := n) _ (by fun_prop)]
    have hneg : (fun u : sphere (0 : Space n) 1 =>
        (((negSphere u : sphere (0 : Space n) 1) : Space n) ⟨0, hn⟩ : ℂ)) =
        fun u : sphere (0 : Space n) 1 => -((u : Space n) ⟨0, hn⟩ : ℂ) := by
      ext u; simp [negSphere, PiLp.neg_apply]
    simp_rw [hneg, average_neg]
  have h0 : (⨍ u : sphere (0 : Space n) 1, ((u : Space n) ⟨0, hn⟩ : ℂ)
      ∂(volume : Measure (Space n)).toSphere) = 0 := by
    have : 2 * (⨍ u : sphere (0 : Space n) 1, ((u : Space n) ⟨0, hn⟩ : ℂ)
        ∂(volume : Measure (Space n)).toSphere) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  simp [coeffSphere, h0]

private lemma coeffSphere_two_ne_zero {n : ℕ} (hn : 0 < n) : coeffSphere n hn 2 ≠ 0 := by
  let σ := (volume : Measure (Space n)).toSphere
  have hσ_pos : 0 < σ.real Set.univ := toSphere_real_univ_pos hn
  let f2 : sphere (0 : Space n) 1 → ℝ := fun u => ((u : Space n) ⟨0, hn⟩) ^ 2
  have hf2_cont : Continuous f2 :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) ⟨0, hn⟩).comp continuous_subtype_val).pow 2
  let e0 : sphere (0 : Space n) 1 := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  let U : Set (sphere (0 : Space n) 1) := {u | 1 / 2 < (u : Space n) ⟨0, hn⟩}
  have hUo : IsOpen U := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) ⟨0, hn⟩).comp continuous_subtype_val)
  have hUne : U.Nonempty := ⟨e0, by simp [U, e0]; norm_num⟩
  have hUpos : 0 < σ.real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hUo.measure_ne_zero σ hUne) (measure_ne_top σ U)
  have hf2_int : Integrable f2 σ :=
    hf2_cont.integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  have hpos : 0 < ∫ u : sphere (0 : Space n) 1, f2 u ∂σ := by
    have h1 : σ.real U * (1 / 4 : ℝ) ≤ ∫ u : sphere (0 : Space n) 1, f2 u ∂σ := by
      calc σ.real U * (1 / 4 : ℝ)
          = ∫ _ in U, (1 / 4 : ℝ) ∂σ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ u in U, f2 u ∂σ := by
            refine setIntegral_mono_on integrableOn_const hf2_int.integrableOn hUo.measurableSet ?_
            intro u hu
            have hu' : 1 / 2 < (u : Space n) ⟨0, hn⟩ := hu
            dsimp [f2]
            nlinarith
        _ ≤ ∫ u : sphere (0 : Space n) 1, f2 u ∂σ :=
            setIntegral_le_integral hf2_int (ae_of_all _ fun _ => sq_nonneg _)
    linarith [mul_pos hUpos (by norm_num : (0 : ℝ) < 1 / 4)]
  have havg_pos : 0 < ⨍ u : sphere (0 : Space n) 1, f2 u ∂σ := by
    rw [average_eq, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hσ_pos) hpos
  have hc2 : coeffSphere n hn 2 = ((⨍ u : sphere (0 : Space n) 1, f2 u ∂σ : ℝ) : ℂ) / 2 := by
    simp only [coeffSphere, f2, Nat.factorial_two, Nat.cast_ofNat]
    congr 1
    rw [average_eq, average_eq, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
    have hre : ∫ u : sphere (0 : Space n) 1, ((u : Space n) ⟨0, hn⟩ : ℂ) ^ 2 ∂σ =
        ((∫ u : sphere (0 : Space n) 1, f2 u ∂σ : ℝ) : ℂ) := by
      have h1 : (fun u : sphere (0 : Space n) 1 => ((u : Space n) ⟨0, hn⟩ : ℂ) ^ 2) =
          fun u => (f2 u : ℂ) := by
        ext u; simp [f2]
      rw [h1]
      simpa using Complex.ofRealCLM.integral_comp_comm hf2_int
    rw [hre]
  rw [hc2]
  simp [havg_pos.ne']

private lemma phiSphere_eq_one_add_sq_mul_hSphere {n : ℕ} (hn : 0 < n) (z : ℂ) :
    phiSphere n hn z = 1 + z ^ 2 * hSphere n hn z := by
  rw [phiSphere_eq_tsum]
  have hs : Summable (fun k : ℕ => coeffSphere n hn k * z ^ k) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (Real.summable_pow_div_factorial ‖z‖)
    rw [norm_mul, norm_pow, div_eq_mul_inv, mul_comm (‖z‖ ^ k)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← one_div]
    exact norm_coeffSphere_le hn k
  have hs1 : Summable (fun k : ℕ => coeffSphere n hn (k + 1) * z ^ (k + 1)) :=
    hs.comp_injective Nat.succ_injective
  rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  simp only [zero_add, pow_zero, mul_one, pow_one, coeffSphere_zero, coeffSphere_one, zero_mul]
  have hs2 : Summable (fun k : ℕ => coeffSphere n hn (k + 2) * z ^ k) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (Real.summable_pow_div_factorial ‖z‖)
    rw [norm_mul, norm_pow]
    calc ‖coeffSphere n hn (k + 2)‖ * ‖z‖ ^ k
        ≤ (1 / ((k + 2).factorial : ℝ)) * ‖z‖ ^ k := by
          gcongr; exact norm_coeffSphere_le hn _
      _ ≤ ‖z‖ ^ k / (k.factorial : ℝ) := by
          rw [div_mul_eq_mul_div, one_mul]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (by exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2))
  have hmul : z ^ 2 * ∑' k : ℕ, coeffSphere n hn (k + 2) * z ^ k =
      ∑' k : ℕ, z ^ 2 * (coeffSphere n hn (k + 2) * z ^ k) :=
    (hs2.hasSum.mul_left (z ^ 2)).tsum_eq.symm
  rw [hSphere, hmul]
  congr 1
  refine tsum_congr fun k => ?_
  ring

private lemma phiSphere_neg {n : ℕ} (hn : 0 < n) (z : ℂ) :
    phiSphere n hn (-z) = phiSphere n hn z := by
  rw [phiSphere, ← average_negSphere (n := n) _ (by fun_prop)]
  simp only [phiSphere, negSphere, PiLp.neg_apply, Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]

private lemma differentiable_hSphere {n : ℕ} (hn : 0 < n) : Differentiable ℂ (hSphere n hn) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hR_pos : 0 < R := by positivity
  have hz₀ : z₀ ∈ ball (0 : ℂ) R := by simp [R]
  let g : ℕ → ℂ → ℂ := fun k z => coeffSphere n hn (k + 2) * z ^ k
  let g' : ℕ → ℂ → ℂ := fun k z => coeffSphere n hn (k + 2) * ((k : ℂ) * z ^ (k - 1))
  let u : ℕ → ℝ := fun k => (k : ℝ) * R ^ (k - 1) / ((k + 2).factorial : ℝ)
  have hu : Summable u := by
    refine (_root_.summable_nat_add_iff 1).mp ?_
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (Real.summable_pow_div_factorial R)
    simp only [u, Nat.add_sub_cancel]
    have hfac : (k + 1 : ℝ) * (k.factorial : ℝ) ≤ ((k + 1 + 2).factorial : ℝ) := by
      have hnat : (k + 1) * k.factorial ≤ (k + 3).factorial := by
        rw [show k + 3 = k + 2 + 1 by omega, Nat.factorial_succ]
        have h2 : k.factorial ≤ (k + 2).factorial := Nat.factorial_le (by omega)
        have h1 : k + 1 ≤ k + 2 + 1 := by omega
        exact Nat.mul_le_mul h1 h2
      exact_mod_cast hnat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((k + 1 : ℕ) : ℝ) * R ^ k * (k.factorial : ℝ)
        = R ^ k * ((k + 1 : ℝ) * (k.factorial : ℝ)) := by push_cast; ring
      _ ≤ R ^ k * ((k + 1 + 2).factorial : ℝ) := by gcongr
  have hg : ∀ k z, z ∈ ball (0 : ℂ) R → HasDerivAt (g k) (g' k z) z := fun k z _ => by
    rcases k with _ | k
    · simpa [g, g'] using hasDerivAt_const z (coeffSphere n hn 2)
    · simpa [g, g', mul_assoc] using ((hasDerivAt_pow (k + 1) z).const_mul (coeffSphere n hn (k + 1 + 2)))
  have hg' : ∀ k z, z ∈ ball (0 : ℂ) R → ‖g' k z‖ ≤ u k := fun k z hz => by
    rcases k with _ | k
    · simp [g', u]
    · simp only [g', u, Nat.add_sub_cancel]
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      have hz_lt : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
      calc ‖coeffSphere n hn (k + 1 + 2)‖ * ((k + 1 : ℕ) * ‖z‖ ^ k)
          ≤ (1 / ((k + 1 + 2).factorial : ℝ)) * ((k + 1 : ℕ) * R ^ k) := by
            refine mul_le_mul (norm_coeffSphere_le hn _) ?_ (by positivity) (by positivity)
            gcongr
        _ = ((k + 1 : ℕ) : ℝ) * R ^ k / ((k + 1 + 2).factorial : ℝ) := by ring
  have hg0 : Summable fun k => g k 0 := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp [g, zero_pow hk0]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    hg hg' (mem_ball_self hR_pos) hg0 hz₀
  exact hderiv.differentiableAt

private lemma hSphere_neg {n : ℕ} (hn : 0 < n) (z : ℂ) : hSphere n hn (-z) = hSphere n hn z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    have h1 := phiSphere_eq_one_add_sq_mul_hSphere hn (-z)
    have h2 := phiSphere_eq_one_add_sq_mul_hSphere hn z
    rw [phiSphere_neg, neg_sq] at h1
    have h3 : z ^ 2 * hSphere n hn (-z) = z ^ 2 * hSphere n hn z := by linear_combination h2 - h1
    exact mul_left_cancel₀ hz2 h3

private lemma exists_phiSphere_eq_one {n : ℕ} (hn : 0 < n) :
    ∃ z : ℂ, z ≠ 0 ∧ phiSphere n hn z = 1 := by
  by_contra hno
  push Not at hno
  have hH_ne : ∀ z : ℂ, hSphere n hn z ≠ 0 := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [hSphere, tsum_eq_single 0]
      · simpa using coeffSphere_two_ne_zero hn
      · intro k hk; simp [hk]
    · intro h0
      apply hno z hz
      rw [phiSphere_eq_one_add_sq_mul_hSphere, h0, mul_zero, add_zero]
  have hH_diff : Differentiable ℂ (hSphere n hn) := differentiable_hSphere hn
  have hlogderiv_diff : Differentiable ℂ (fun z => deriv (hSphere n hn) z / hSphere n hn z) :=
    (Differentiable.deriv hH_diff).div hH_diff hH_ne
  obtain ⟨g, hg⟩ := hlogderiv_diff.isExactOn_univ
  let G : ℂ → ℂ := fun z => g z - g 0 + Complex.log (hSphere n hn 0)
  have hG_diff : Differentiable ℂ G := fun z =>
    ((hg z (Set.mem_univ z)).differentiableAt.sub_const _).add_const _
  have hG_exp : ∀ z : ℂ, Complex.exp (G z) = hSphere n hn z := by
    let F : ℂ → ℂ := fun z => hSphere n hn z * Complex.exp (-g z)
    have hF_deriv : ∀ z : ℂ, HasDerivAt F 0 z := fun z => by
      have h1 : HasDerivAt (hSphere n hn) (deriv (hSphere n hn) z) z := (hH_diff z).hasDerivAt
      have h2 : HasDerivAt (fun w => Complex.exp (-g w))
          (Complex.exp (-g z) * -(deriv (hSphere n hn) z / hSphere n hn z)) z :=
        (hg z (Set.mem_univ z)).neg.cexp
      have h0 : deriv (hSphere n hn) z * Complex.exp (-g z) +
          hSphere n hn z * (Complex.exp (-g z) * -(deriv (hSphere n hn) z / hSphere n hn z)) = 0 := by
        have hHz := hH_ne z
        field_simp
        ring
      exact (h1.mul h2).congr_deriv h0
    have hF_const : ∀ z : ℂ, F z = F 0 := fun z =>
      is_const_of_deriv_eq_zero (fun w => (hF_deriv w).differentiableAt)
        (fun w => (hF_deriv w).deriv) z 0
    intro z
    have hFz := hF_const z
    simp only [F] at hFz
    have hexp_ne : Complex.exp (-g z) ≠ 0 := Complex.exp_ne_zero _
    calc Complex.exp (G z)
        = Complex.exp (g z) * Complex.exp (-g 0) * Complex.exp (Complex.log (hSphere n hn 0)) := by
          simp only [G, sub_eq_add_neg, Complex.exp_add]
      _ = Complex.exp (g z) * Complex.exp (-g 0) * hSphere n hn 0 := by
          rw [Complex.exp_log (hH_ne 0)]
      _ = Complex.exp (g z) * (hSphere n hn z * Complex.exp (-g z)) := by
          rw [mul_assoc, mul_comm (Complex.exp (-g 0)), ← hFz]
      _ = hSphere n hn z * (Complex.exp (g z) * Complex.exp (-g z)) := by ring
      _ = hSphere n hn z := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  have hG_re_le : ∀ z : ℂ, (G z).re ≤ max 2 ‖z‖ := fun z => by
    rw [← Real.exp_le_exp, ← Complex.norm_exp, hG_exp z]
    rcases le_or_gt ‖z‖ 2 with hz2 | hz2
    · calc ‖hSphere n hn z‖
          ≤ ∑' k : ℕ, ‖coeffSphere n hn (k + 2) * z ^ k‖ := by
            refine norm_tsum_le_tsum_norm ?_
            refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
              (Real.summable_pow_div_factorial 2)
            rw [norm_mul, norm_pow]
            calc ‖coeffSphere n hn (k + 2)‖ * ‖z‖ ^ k
                ≤ (1 / ((k + 2).factorial : ℝ)) * 2 ^ k := by
                  refine mul_le_mul (norm_coeffSphere_le hn _) (pow_le_pow_left₀ (norm_nonneg _) hz2 _)
                    (by positivity) (by positivity)
              _ ≤ 2 ^ k / (k.factorial : ℝ) := by
                  rw [div_mul_eq_mul_div, one_mul]
                  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                    (by exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2))
        _ ≤ ∑' k : ℕ, 2 ^ k / (k.factorial : ℝ) := by
            refine Summable.tsum_le_tsum (fun k => ?_) ?_ (Real.summable_pow_div_factorial 2)
            · rw [norm_mul, norm_pow]
              calc ‖coeffSphere n hn (k + 2)‖ * ‖z‖ ^ k
                  ≤ (1 / ((k + 2).factorial : ℝ)) * 2 ^ k := by
                    refine mul_le_mul (norm_coeffSphere_le hn _) (pow_le_pow_left₀ (norm_nonneg _) hz2 _)
                      (by positivity) (by positivity)
                _ ≤ 2 ^ k / (k.factorial : ℝ) := by
                    rw [div_mul_eq_mul_div, one_mul]
                    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                      (by exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2))
            · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
                (Real.summable_pow_div_factorial 2)
              rw [norm_mul, norm_pow]
              calc ‖coeffSphere n hn (k + 2)‖ * ‖z‖ ^ k
                  ≤ (1 / ((k + 2).factorial : ℝ)) * 2 ^ k := by
                    refine mul_le_mul (norm_coeffSphere_le hn _) (pow_le_pow_left₀ (norm_nonneg _) hz2 _)
                      (by positivity) (by positivity)
                _ ≤ 2 ^ k / (k.factorial : ℝ) := by
                    rw [div_mul_eq_mul_div, one_mul]
                    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
                      (by exact_mod_cast Nat.factorial_le (by omega : k ≤ k + 2))
        _ = Real.exp 2 := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        _ ≤ Real.exp (max 2 ‖z‖) := Real.exp_le_exp.mpr (le_max_left _ _)
    · have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz2; linarith
      have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
      have hphi_le : ‖phiSphere n hn z‖ ≤ Real.exp ‖z‖ := by
        let σ := (volume : Measure (Space n)).toSphere
        have hσ_pos : 0 < σ.real Set.univ := toSphere_real_univ_pos hn
        rw [phiSphere, average_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hint : ‖∫ u : sphere (0 : Space n) 1, Complex.exp (z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ∂σ‖ ≤
            ∫ _ : sphere (0 : Space n) 1, Real.exp ‖z‖ ∂σ := by
          refine (norm_integral_le_integral_norm _).trans ?_
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const _) (ae_of_all _ fun u => ?_)
          dsimp only
          rw [Complex.norm_exp]
          apply Real.exp_le_exp.mpr
          calc (z * ((u : Space n) ⟨0, hn⟩ : ℂ)).re
              ≤ ‖z * ((u : Space n) ⟨0, hn⟩ : ℂ)‖ := Complex.re_le_norm _
            _ = ‖z‖ * |((u : Space n) ⟨0, hn⟩)| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ ‖z‖ * 1 := by gcongr; exact u0_norm_le hn u
            _ = ‖z‖ := mul_one _
        calc (σ.real Set.univ)⁻¹ * ‖∫ u, Complex.exp (z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ∂σ‖
            ≤ (σ.real Set.univ)⁻¹ * (∫ _, Real.exp ‖z‖ ∂σ) := by gcongr
          _ = Real.exp ‖z‖ := by
              rw [integral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hσ_pos.ne', one_mul]
      have hH_eq : hSphere n hn z = (phiSphere n hn z - 1) / z ^ 2 := by
        rw [phiSphere_eq_one_add_sq_mul_hSphere, add_sub_cancel_left, mul_div_cancel_left₀ _ hz2_ne]
      rw [hH_eq, norm_div, norm_pow]
      calc ‖phiSphere n hn z - 1‖ / ‖z‖ ^ 2
          ≤ (‖phiSphere n hn z‖ + 1) / 4 := by
            refine div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (by simp))
              (by norm_num) (by nlinarith)
        _ ≤ (Real.exp ‖z‖ + Real.exp ‖z‖) / 4 := by
            gcongr
            exact Real.one_le_exp (norm_nonneg _)
        _ ≤ Real.exp ‖z‖ := by linarith [Real.exp_pos ‖z‖]
        _ ≤ Real.exp (max 2 ‖z‖) := Real.exp_le_exp.mpr (le_max_right _ _)
  have hG_iter2 : ∀ c : ℂ, iteratedDeriv 2 G c = 0 := fun c => by
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨R, hR⟩ := exists_nat_gt ((16 + 8 * ‖c‖ + 6 * ‖G 0‖ + 16) / ε + ‖c‖ + 2)
    have hR1 : 1 ≤ (R : ℝ) := by
      have : (0 : ℝ) ≤ (16 + 8 * ‖c‖ + 6 * ‖G 0‖ + 16) / ε + ‖c‖ := by positivity
      linarith
    have hR_pos : (0 : ℝ) < R := by linarith
    have hball_bound : ∀ z ∈ sphere c (R : ℝ),
        ‖G z‖ ≤ 4 * ((R : ℝ) + ‖c‖) + 3 * ‖G 0‖ + 4 := fun z hz => by
      have hz_norm : ‖z‖ ≤ (R : ℝ) + ‖c‖ := by
        have hzc : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
        calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ = R + ‖c‖ := by rw [hzc]
      let R2 : ℝ := 2 * ((R : ℝ) + ‖c‖ + 1)
      have hR2_pos : 0 < R2 := by positivity
      have hz_in : z ∈ ball (0 : ℂ) R2 := by
        rw [mem_ball_zero_iff]
        dsimp [R2]
        linarith
      have hM_bound : Set.MapsTo G (ball (0 : ℂ) R2) {w : ℂ | w.re ≤ R2} := fun w hw => by
        have hw' := mem_ball_zero_iff.mp hw
        have hc_nn : 0 ≤ ‖c‖ := norm_nonneg c
        calc (G w).re ≤ max 2 ‖w‖ := hG_re_le w
          _ ≤ R2 := max_le (by dsimp [R2]; linarith) hw'.le
      have hbc := Complex.borelCaratheodory hR2_pos hG_diff.differentiableOn hM_bound hR2_pos hz_in
      have h1 : 2 * R2 * ‖z‖ / (R2 - ‖z‖) ≤ 4 * ((R : ℝ) + ‖c‖ + 1) := by
        rw [div_le_iff₀ (by dsimp [R2]; linarith)]
        dsimp [R2]
        have : ‖z‖ ≤ R + ‖c‖ + 1 := by linarith
        nlinarith [show (0 : ℝ) ≤ R + ‖c‖ + 1 by positivity]
      have h2 : ‖G 0‖ * (R2 + ‖z‖) / (R2 - ‖z‖) ≤ 3 * ‖G 0‖ := by
        rw [div_le_iff₀ (by dsimp [R2]; linarith)]
        dsimp [R2]
        nlinarith [norm_nonneg (G 0), show (0 : ℝ) ≤ R + ‖c‖ + 1 by positivity]
      calc ‖G z‖ ≤ 2 * R2 * ‖z‖ / (R2 - ‖z‖) + ‖G 0‖ * (R2 + ‖z‖) / (R2 - ‖z‖) := hbc
        _ ≤ 4 * ((R : ℝ) + ‖c‖ + 1) + 3 * ‖G 0‖ := add_le_add h1 h2
        _ = 4 * ((R : ℝ) + ‖c‖) + 3 * ‖G 0‖ + 4 := by ring
    have h_cauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
      hR_pos hG_diff.diffContOnCl hball_bound
    simp only [Nat.factorial_two, Nat.cast_ofNat] at h_cauchy
    refine h_cauchy.trans ?_
    rw [zero_add, div_le_iff₀ (by positivity)]
    have hR_bound : 8 * (R : ℝ) + (8 * ‖c‖ + 6 * ‖G 0‖ + 8) ≤ ε * (R : ℝ) ^ 2 := by
      have h1 : (8 : ℝ) * (R : ℝ) + (8 * ‖c‖ + 6 * ‖G 0‖ + 8) ≤
          (8 + 8 * ‖c‖ + 6 * ‖G 0‖ + 8) * (R : ℝ) := by
        nlinarith [norm_nonneg c, norm_nonneg (G 0)]
      have h2 : (8 + 8 * ‖c‖ + 6 * ‖G 0‖ + 8) ≤ ε * (R : ℝ) := by
        rw [mul_comm ε _, ← div_le_iff₀ hε]
        have hc_nn : 0 ≤ ‖c‖ := norm_nonneg c
        have hg_nn : 0 ≤ ‖G 0‖ := norm_nonneg (G 0)
        have hle : (8 + 8 * ‖c‖ + 6 * ‖G 0‖ + 8) / ε ≤
            (16 + 8 * ‖c‖ + 6 * ‖G 0‖ + 16) / ε :=
          div_le_div_of_nonneg_right (by linarith) hε.le
        linarith
      calc 8 * (R : ℝ) + (8 * ‖c‖ + 6 * ‖G 0‖ + 8)
          ≤ (8 + 8 * ‖c‖ + 6 * ‖G 0‖ + 8) * (R : ℝ) := h1
        _ ≤ (ε * (R : ℝ)) * (R : ℝ) := by gcongr
        _ = ε * (R : ℝ) ^ 2 := by ring
    linarith
  have hG_deriv_const : ∀ z : ℂ, deriv G z = deriv G 0 := fun z =>
    is_const_of_deriv_eq_zero (Differentiable.deriv hG_diff)
      (fun c => by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hG_iter2 c) z 0
  have hG_lin : ∀ z : ℂ, G z = deriv G 0 * z + G 0 := fun z => by
    let K : ℂ → ℂ := fun w => G w - deriv G 0 * w
    have hK_const : K z = K 0 := is_const_of_deriv_eq_zero
      (hG_diff.sub ((differentiable_id).const_mul _))
      (fun w => by
        have hd1 : HasDerivAt G (deriv G 0) w := by
          rw [← hG_deriv_const w]; exact (hG_diff w).hasDerivAt
        have hd2 : HasDerivAt (fun t => deriv G 0 * t) (deriv G 0) w := by
          simpa using (hasDerivAt_id w).const_mul (deriv G 0)
        simpa [K] using (hd1.sub hd2).deriv) z 0
    simp only [K, mul_zero, sub_zero] at hK_const
    linear_combination hK_const
  have ha0 : deriv G 0 = 0 := by
    have hH_deriv0 : deriv (hSphere n hn) 0 = 0 := by
      have hev : (fun z => hSphere n hn (-z)) = hSphere n hn := funext (hSphere_neg hn)
      have h1 : HasDerivAt (fun z => hSphere n hn (-z)) (-deriv (hSphere n hn) 0) 0 := by
        have hcomp := (hH_diff (-0)).hasDerivAt.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
        rw [neg_zero, mul_neg, mul_one] at hcomp
        exact hcomp
      rw [hev] at h1
      have h2 := h1.unique (hH_diff 0).hasDerivAt
      have h3 : 2 * deriv (hSphere n hn) 0 = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
    have hG_deriv0 : deriv (hSphere n hn) 0 = deriv G 0 * hSphere n hn 0 := by
      have hd : HasDerivAt (fun z => Complex.exp (G z)) (Complex.exp (G 0) * deriv G 0) 0 :=
        (hG_diff 0).hasDerivAt.cexp
      have heq : (fun z => Complex.exp (G z)) = hSphere n hn := funext hG_exp
      rw [heq, hG_exp] at hd
      rw [hd.deriv, mul_comm]
    rw [hH_deriv0] at hG_deriv0
    exact (mul_eq_zero.mp hG_deriv0.symm).resolve_right (hH_ne 0)
  have hphi_poly : ∀ z : ℂ, phiSphere n hn z = 1 + Complex.exp (G 0) * z ^ 2 := fun z => by
    rw [phiSphere_eq_one_add_sq_mul_hSphere, ← hG_exp, hG_lin z, ha0, zero_mul, zero_add, mul_comm]
  let σ := (volume : Measure (Space n)).toSphere
  have hσ_pos : 0 < σ.real Set.univ := toSphere_real_univ_pos hn
  let e0 : sphere (0 : Space n) 1 := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  let U : Set (sphere (0 : Space n) 1) := {u | 1 / 2 < (u : Space n) ⟨0, hn⟩}
  have hUo : IsOpen U := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) ⟨0, hn⟩).comp continuous_subtype_val)
  have hUne : U.Nonempty := ⟨e0, by simp [U, e0]; norm_num⟩
  have hUpos : 0 < σ.real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hUo.measure_ne_zero σ hUne) (measure_ne_top σ U)
  let c0 : ℝ := σ.real U / σ.real Set.univ
  have hc0_pos : 0 < c0 := div_pos hUpos hσ_pos
  have h_lower : ∀ x : ℝ, 0 ≤ x → c0 * Real.exp (x / 2) ≤ (phiSphere n hn x).re := fun x hx => by
    have hphi_real : (phiSphere n hn (x : ℂ)).re =
        ⨍ u : sphere (0 : Space n) 1, Real.exp (x * (u : Space n) ⟨0, hn⟩) ∂σ := by
      rw [phiSphere, average_eq, average_eq]
      have hsmul : ((σ.real Set.univ)⁻¹ • ∫ u : sphere (0 : Space n) 1,
          Complex.exp ((x : ℂ) * ((u : Space n) ⟨0, hn⟩ : ℂ)) ∂σ).re =
          (σ.real Set.univ)⁻¹ * (∫ u : sphere (0 : Space n) 1,
          Complex.exp ((x : ℂ) * ((u : Space n) ⟨0, hn⟩ : ℂ)) ∂σ).re := by
        simp
      rw [hsmul, smul_eq_mul]
      congr 1
      have hint : Integrable (fun u : sphere (0 : Space n) 1 =>
          Complex.exp ((x : ℂ) * ((u : Space n) ⟨0, hn⟩ : ℂ))) σ :=
        Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
      have hre_int : (∫ u : sphere (0 : Space n) 1,
          Complex.exp ((x : ℂ) * ((u : Space n) ⟨0, hn⟩ : ℂ)) ∂σ).re =
          ∫ u : sphere (0 : Space n) 1,
          (Complex.exp ((x : ℂ) * ((u : Space n) ⟨0, hn⟩ : ℂ))).re ∂σ := by
        simpa using (Complex.reCLM.integral_comp_comm hint).symm
      rw [hre_int]
      congr 1 with u
      simp [← Complex.ofReal_mul, Complex.exp_ofReal_re]
    rw [hphi_real, average_eq, smul_eq_mul]
    have h_int_ge : σ.real U * Real.exp (x / 2) ≤
        ∫ u : sphere (0 : Space n) 1, Real.exp (x * (u : Space n) ⟨0, hn⟩) ∂σ := by
      have hint_exp : Integrable (fun u : sphere (0 : Space n) 1 =>
          Real.exp (x * (u : Space n) ⟨0, hn⟩)) σ :=
        Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
      calc σ.real U * Real.exp (x / 2)
          = ∫ _ in U, Real.exp (x / 2) ∂σ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ u in U, Real.exp (x * (u : Space n) ⟨0, hn⟩) ∂σ := by
            refine setIntegral_mono_on (integrableOn_const) hint_exp.integrableOn hUo.measurableSet ?_
            intro u hu
            apply Real.exp_le_exp.mpr
            have hu' : 1 / 2 < (u : Space n) ⟨0, hn⟩ := hu
            linarith [mul_le_mul_of_nonneg_left hu'.le hx]
        _ ≤ ∫ u : sphere (0 : Space n) 1, Real.exp (x * (u : Space n) ⟨0, hn⟩) ∂σ :=
            setIntegral_le_integral hint_exp (ae_of_all _ fun _ => (Real.exp_pos _).le)
    rw [← div_eq_inv_mul, le_div_iff₀ hσ_pos]
    calc c0 * Real.exp (x / 2) * σ.real Set.univ
        = σ.real U * Real.exp (x / 2) := by simp only [c0]; field_simp [hσ_pos.ne']
      _ ≤ ∫ u : sphere (0 : Space n) 1, Real.exp (x * (u : Space n) ⟨0, hn⟩) ∂σ := h_int_ge
  have h_upper : ∀ x : ℝ, (phiSphere n hn (x : ℂ)).re ≤ 1 + ‖Complex.exp (G 0)‖ * x ^ 2 := fun x => by
    calc (phiSphere n hn (x : ℂ)).re
        ≤ ‖phiSphere n hn (x : ℂ)‖ := Complex.re_le_norm _
      _ = ‖1 + Complex.exp (G 0) * (x : ℂ) ^ 2‖ := by rw [hphi_poly]
      _ ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (G 0) * (x : ℂ) ^ 2‖ := norm_add_le _ _
      _ = 1 + ‖Complex.exp (G 0)‖ * x ^ 2 := by simp [norm_pow]
  let x : ℝ := 2 + 48 * (1 + ‖Complex.exp (G 0)‖) / c0
  have hx0 : 0 ≤ x := by positivity
  have hx2 : 2 ≤ x := by dsimp [x]; linarith [show (0 : ℝ) ≤ 48 * (1 + ‖Complex.exp (G 0)‖) / c0 by positivity]
  have hexp_lb : (x / 2) ^ 3 / 6 ≤ Real.exp (x / 2) := by
    have hpow := Real.pow_div_factorial_le_exp (x / 2) (by positivity) 3
    simpa [Nat.factorial] using hpow
  have hle1 := h_lower x hx0
  have hle2 := h_upper x
  have h3 : 1 + ‖Complex.exp (G 0)‖ * x ^ 2 ≤ (1 + ‖Complex.exp (G 0)‖) * x ^ 2 := by
    have : (1 : ℝ) ≤ x ^ 2 := by nlinarith
    nlinarith
  have h4 : (1 + ‖Complex.exp (G 0)‖) * x ^ 2 < c0 * ((x / 2) ^ 3 / 6) := by
    have hx_gt : 48 * (1 + ‖Complex.exp (G 0)‖) / c0 < x := by
      dsimp [x]; linarith
    have hmul : 48 * (1 + ‖Complex.exp (G 0)‖) < c0 * x := by
      have h1 : 48 * (1 + ‖Complex.exp (G 0)‖) < x * c0 := (div_lt_iff₀ hc0_pos).mp hx_gt
      linarith
    have hx2_pos : 0 < x ^ 2 := by positivity
    nlinarith
  have h5 : c0 * ((x / 2) ^ 3 / 6) ≤ c0 * Real.exp (x / 2) :=
    mul_le_mul_of_nonneg_left hexp_lb hc0_pos.le
  linarith
end

theorem OMA.solution : type_of% @OMA.S_mo_92969.main := by
  intro n hn
  obtain ⟨z, hz0, hz_phi⟩ := exists_phiSphere_eq_one hn
  let f : Space n → ℝ := fun x => (Complex.exp (z * (x ⟨0, hn⟩ : ℂ))).re
  refine ⟨f, ?_, ?_, 1, zero_lt_one, ?_⟩
  · have hlin : ContDiff ℝ 2 (fun x : Space n => (x ⟨0, hn⟩ : ℝ)) :=
      (EuclideanSpace.proj ⟨0, hn⟩ : Space n →L[ℝ] ℝ).contDiff
    have hcomp : ContDiff ℝ 2 (fun x : Space n => z * ((x ⟨0, hn⟩ : ℝ) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlin)
    have hexp : ContDiff ℝ 2 (Complex.exp : ℂ → ℂ) :=
      (Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ
    exact Complex.reCLM.contDiff.comp (hexp.comp hcomp)
  · have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    have hderiv_at : ∀ x₀ : ℝ,
        deriv (deriv (fun t : ℝ => (Complex.exp (z * ((x₀ + t : ℝ) : ℂ))).re)) 0 =
          (z ^ 2 * Complex.exp (z * (x₀ : ℂ))).re := fun x₀ => by
      have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (Complex.exp (z * ((x₀ + s : ℝ) : ℂ))).re)
          (z * Complex.exp (z * ((x₀ + t : ℝ) : ℂ))).re t := fun t => by
        have h_in : HasDerivAt (fun w : ℂ => z * ((x₀ : ℂ) + w)) z (t : ℂ) := by
          simpa using (((hasDerivAt_id (t : ℂ)).const_add (x₀ : ℂ)).const_mul z)
        simpa [Complex.ofReal_add, mul_comm] using h_in.cexp.real_of_complex
      have hd2 : HasDerivAt (fun s : ℝ => (z * Complex.exp (z * ((x₀ + s : ℝ) : ℂ))).re)
          (z * (z * Complex.exp (z * ((x₀ + (0 : ℝ) : ℝ) : ℂ)))).re 0 := by
        have h_in : HasDerivAt (fun w : ℂ => z * ((x₀ : ℂ) + w)) z (0 : ℝ) := by
          simpa using (((hasDerivAt_id (0 : ℂ)).const_add (x₀ : ℂ)).const_mul z)
        simpa [Complex.ofReal_add, mul_comm, mul_left_comm] using
          (h_in.cexp.const_mul z).real_of_complex
      have heq_fn : deriv (fun s : ℝ => (Complex.exp (z * ((x₀ + s : ℝ) : ℂ))).re) =
          fun s => (z * Complex.exp (z * ((x₀ + s : ℝ) : ℂ))).re := by
        ext s; exact (hd1 s).deriv
      rw [heq_fn, hd2.deriv]
      simp [pow_two, mul_assoc]
    have hx_exists : ∃ x₀ : ℝ, (z ^ 2 * Complex.exp (z * (x₀ : ℂ))).re ≠ 0 := by
      by_cases h0 : (z ^ 2).re ≠ 0
      · exact ⟨0, by simpa using h0⟩
      · rw [not_not] at h0
        have him2 : (z ^ 2).im ≠ 0 := fun him => hz2_ne (Complex.ext h0 him)
        have hzim : z.im ≠ 0 := by
          intro hzi
          have hre2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [pow_two, Complex.mul_re]
          rw [hzi, zero_pow two_ne_zero, sub_zero] at hre2
          rw [h0] at hre2
          have hzre : z.re = 0 := sq_eq_zero_iff.mp hre2.symm
          exact hz0 (Complex.ext hzre hzi)
        refine ⟨Real.pi / (2 * z.im), ?_⟩
        have hmul : z * ((Real.pi / (2 * z.im) : ℝ) : ℂ) =
            ((z.re * (Real.pi / (2 * z.im)) : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
              Complex.add_re, Complex.I_re, Complex.I_im]
            ring
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
              Complex.add_im, Complex.I_re, Complex.I_im, mul_one]
            field_simp
        rw [hmul, Complex.exp_add]
        have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
          rw [Complex.ofReal_div, Complex.ofReal_ofNat]
          exact Complex.exp_pi_div_two_mul_I
        have hexp_re : Complex.exp (((z.re * (Real.pi / (2 * z.im)) : ℝ) : ℂ)) =
            ((Real.exp (z.re * (Real.pi / (2 * z.im))) : ℝ) : ℂ) :=
          (Complex.ofReal_exp _).symm
        rw [hpi2, hexp_re]
        have hre_val : (z ^ 2 * (((Real.exp (z.re * (Real.pi / (2 * z.im))) : ℝ) : ℂ) * Complex.I)).re =
            -(z ^ 2).im * Real.exp (z.re * (Real.pi / (2 * z.im))) := by
          rw [Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, h0]
          ring
        rw [hre_val]
        exact mul_ne_zero (neg_ne_zero.mpr him2) (Real.exp_pos _).ne'
    obtain ⟨x₀, hx₀⟩ := hx_exists
    let i0 : Fin n := ⟨0, hn⟩
    let e0 : Space n := EuclideanSpace.single i0 (1 : ℝ)
    refine ⟨x₀ • e0, ?_⟩
    have h_coord : ∀ (t : ℝ) (i : Fin n),
        (x₀ • e0 + t • EuclideanSpace.single i (1 : ℝ)) i0 =
          if i = i0 then x₀ + t else x₀ := fun t i => by
      simp only [e0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hi : i = i0
      · subst hi; simp
      · have hne : i0 ≠ i := Ne.symm hi
        simp [hi, hne]
    have hsum : (∑ i : Fin n, deriv (deriv (fun t : ℝ =>
        f (x₀ • e0 + t • EuclideanSpace.single i (1 : ℝ)))) 0) =
        deriv (deriv (fun t : ℝ => f (x₀ • e0 + t • e0))) 0 := by
      refine Finset.sum_eq_single i0 (fun i _ hi => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      have hconst : (fun t : ℝ => f (x₀ • e0 + t • EuclideanSpace.single i (1 : ℝ))) =
          fun _ => f (x₀ • e0) := by
        ext t
        have hc : (x₀ • e0 + t • EuclideanSpace.single i (1 : ℝ)) i0 = x₀ := by
          rw [h_coord t i, if_neg hi]
        have hc0 : (x₀ • e0) i0 = x₀ := by simp [e0]
        change (Complex.exp (z * ((x₀ • e0 + t • EuclideanSpace.single i (1 : ℝ)) i0 : ℂ))).re =
          (Complex.exp (z * ((x₀ • e0) i0 : ℂ))).re
        rw [hc, hc0]
      rw [hconst, deriv_const', deriv_const]
    rw [hsum]
    have hfn : (fun t : ℝ => f (x₀ • e0 + t • e0)) =
        fun t => (Complex.exp (z * ((x₀ + t : ℝ) : ℂ))).re := by
      ext t
      have hc : (x₀ • e0 + t • e0) i0 = x₀ + t := by
        rw [h_coord t i0, if_pos rfl]
      change (Complex.exp (z * ((x₀ • e0 + t • e0) i0 : ℂ))).re = _
      rw [hc]
    rw [hfn, hderiv_at x₀]
    exact hx₀
  · intro c
    let σ := (volume : Measure (Space n)).toSphere
    have h_eq : (fun u : sphere (0 : Space n) 1 => f (c + (1 : ℝ) • (u : Space n))) =
        fun u : sphere (0 : Space n) 1 => (Complex.exp (z * (c ⟨0, hn⟩ : ℂ)) *
          Complex.exp (z * ((u : Space n) ⟨0, hn⟩ : ℂ))).re := by
      ext u
      simp only [f, one_smul, PiLp.add_apply, Complex.ofReal_add, mul_add, Complex.exp_add]
    rw [h_eq]
    have hint : Integrable (fun u : sphere (0 : Space n) 1 =>
        Complex.exp (z * (c ⟨0, hn⟩ : ℂ)) * Complex.exp (z * ((u : Space n) ⟨0, hn⟩ : ℂ))) σ :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
    have hre_int : ∫ u : sphere (0 : Space n) 1,
        (Complex.exp (z * (c ⟨0, hn⟩ : ℂ)) * Complex.exp (z * ((u : Space n) ⟨0, hn⟩ : ℂ))).re ∂σ =
        (∫ u : sphere (0 : Space n) 1,
        Complex.exp (z * (c ⟨0, hn⟩ : ℂ)) * Complex.exp (z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ∂σ).re := by
      simpa using Complex.reCLM.integral_comp_comm hint
    have hsmul : ((σ.real Set.univ)⁻¹ * (Complex.exp (z * (c ⟨0, hn⟩ : ℂ)) *
        ∫ u : sphere (0 : Space n) 1, Complex.exp (z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ∂σ).re) =
        (Complex.exp (z * (c ⟨0, hn⟩ : ℂ)) *
        ((σ.real Set.univ)⁻¹ • ∫ u : sphere (0 : Space n) 1,
        Complex.exp (z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ∂σ)).re := by
      have h1 := Complex.reCLM.map_smul (σ.real Set.univ)⁻¹
        (Complex.exp (z * (c ⟨0, hn⟩ : ℂ)) *
        ∫ u : sphere (0 : Space n) 1, Complex.exp (z * ((u : Space n) ⟨0, hn⟩ : ℂ)) ∂σ)
      simp only [Complex.reCLM_apply, smul_eq_mul] at h1
      rw [← h1]
      congr 1
      rw [← mul_smul_comm]
    rw [average_eq, smul_eq_mul, hre_int, integral_const_mul, hsmul, ← average_eq]
    change (Complex.exp (z * (c ⟨0, hn⟩ : ℂ)) * phiSphere n hn z).re = f c
    rw [hz_phi, mul_one]

