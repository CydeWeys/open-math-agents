import OMAStatements.S_mo_492041

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

section Counterexample

private def natBoolEquiv : ℕ × Bool ≃ ℕ where
  toFun p := 2 * p.1 + if p.2 then 1 else 0
  invFun n := (n / 2, n % 2 == 1)
  left_inv p := by
    rcases p with ⟨k, b⟩
    cases b <;> simp <;> omega
  right_inv n := by
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · simp [h]; omega
    · simp [h]; omega

private noncomputable def w (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ (n / 2 + 2)

private lemma w_ne_top (n : ℕ) : w n ≠ ∞ := by
  dsimp [w]
  exact ENNReal.pow_ne_top (by norm_num)

private lemma w_pos (n : ℕ) : 0 < w n := by
  dsimp [w]
  exact ENNReal.pow_pos (by norm_num) _

private lemma w_toReal_pos (n : ℕ) : 0 < (w n).toReal :=
  ENNReal.toReal_pos (w_pos n).ne' (w_ne_top n)

private lemma w_toReal_eq (n : ℕ) : (w n).toReal = (2 : ℝ)⁻¹ ^ (n / 2 + 2) := by
  dsimp [w]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private lemma tsum_w : (∑' n : ℕ, w n) = 1 := by
  rw [← natBoolEquiv.tsum_eq, ENNReal.tsum_prod']
  have hpair : ∀ k : ℕ, (∑' b : Bool, w (natBoolEquiv (k, b))) = (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
    intro k
    rw [tsum_fintype, Fintype.sum_bool]
    have h1 : natBoolEquiv (k, true) = 2 * k + 1 := rfl
    have h0 : natBoolEquiv (k, false) = 2 * k := rfl
    rw [h1, h0]
    have hk1 : (2 * k + 1) / 2 = k := by omega
    have hk0 : (2 * k) / 2 = k := by omega
    dsimp [w]
    rw [hk1, hk0, ← two_mul, pow_succ', ← mul_assoc]
    have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [h2, one_mul]
  simp_rw [hpair]
  have hgeom : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k) = 2 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      have h1 : (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := by
        rw [← two_mul]
        exact (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
      rw [h1]
      exact ENNReal.add_sub_cancel_left (by norm_num)
    rw [hsub, inv_inv]
  have hshift : (fun k : ℕ => (2 : ℝ≥0∞)⁻¹ ^ (k + 1)) =
      fun k : ℕ => (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k := by
    ext k; rw [pow_succ']
  rw [hshift, ENNReal.tsum_mul_left, hgeom]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def ν : Measure ℕ :=
  Measure.sum (fun n : ℕ => w n • Measure.dirac n)

private noncomputable def μ : Measure Bool :=
  Measure.sum (fun b : Bool => (2 : ℝ≥0∞)⁻¹ • Measure.dirac b)

private lemma isProb_ν : IsProbabilityMeasure ν := by
  constructor
  rw [ν, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact tsum_w

private lemma isProb_μ : IsProbabilityMeasure μ := by
  constructor
  rw [μ, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, tsum_fintype, Fintype.sum_bool]
  rw [← two_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma ae_iff_forall_nat {P : ℕ → Prop} : (∀ᵐ n ∂ν, P n) ↔ ∀ n, P n := by
  constructor
  · intro h n
    by_contra hn
    have hzero : ν {n} = 0 := measure_mono_null (fun m hm => by subst hm; exact hn) (ae_iff.mp h)
    have hle : w n ≤ ν {n} := calc
      w n = (w n • Measure.dirac n) {n} := by simp
      _ ≤ ν {n} := Measure.le_sum (fun m : ℕ => w m • Measure.dirac m) n {n}
    rw [hzero] at hle
    exact (w_pos n).not_ge hle
  · intro h
    exact ae_of_all _ h

private lemma ae_iff_forall_bool {P : Bool → Prop} : (∀ᵐ b ∂μ, P b) ↔ ∀ b, P b := by
  constructor
  · intro h b
    by_contra hb
    have hzero : μ {b} = 0 := measure_mono_null (fun x hx => by subst hx; exact hb) (ae_iff.mp h)
    have hle : (2 : ℝ≥0∞)⁻¹ ≤ μ {b} := calc
      (2 : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0∞)⁻¹ • Measure.dirac b) {b} := by simp
      _ ≤ μ {b} := Measure.le_sum (fun x : Bool => (2 : ℝ≥0∞)⁻¹ • Measure.dirac x) b {b}
    rw [hzero] at hle
    exact (ENNReal.inv_pos.mpr (by norm_num)).not_ge hle
  · intro h
    exact ae_of_all _ h

private noncomputable def A0 (n : ℕ) : ℝ :=
  if Even n then 1 - 1 / ((n / 2 : ℕ) + 2 : ℝ) else 1 / ((n / 2 : ℕ) + 2 : ℝ)

private noncomputable def A1 (n : ℕ) : ℝ := 1 - A0 n

private lemma A0_pos (n : ℕ) : 0 < A0 n := by
  dsimp [A0]
  split_ifs
  · have : (0 : ℝ) ≤ (n / 2 : ℕ) := Nat.cast_nonneg _
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  · positivity

private lemma A0_lt_one (n : ℕ) : A0 n < 1 := by
  dsimp [A0]
  split_ifs
  · have : (0 : ℝ) < 1 / ((n / 2 : ℕ) + 2 : ℝ) := by positivity
    linarith
  · have : (0 : ℝ) ≤ (n / 2 : ℕ) := Nat.cast_nonneg _
    rw [div_lt_one (by linarith)]
    linarith

private lemma A1_pos (n : ℕ) : 0 < A1 n := by
  dsimp [A1]; linarith [A0_lt_one n]

private lemma A1_lt_one (n : ℕ) : A1 n < 1 := by
  dsimp [A1]; linarith [A0_pos n]

private lemma A0_even (k : ℕ) : A0 (2 * k) = 1 - 1 / ((k : ℝ) + 2) := by
  dsimp [A0]
  rw [if_pos (even_two_mul k)]
  have hk : (2 * k) / 2 = k := by omega
  rw [hk]

private lemma A0_odd (k : ℕ) : A0 (2 * k + 1) = 1 / ((k : ℝ) + 2) := by
  dsimp [A0]
  have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
  rw [if_neg hnot]
  have hk : (2 * k + 1) / 2 = k := by omega
  rw [hk]

private lemma integrable_mul_A {A : ℕ → ℝ} (hA : ∀ n, |A n| ≤ 1) (f : Lp ℝ 1 ν) :
    Integrable (fun n => A n * f n) ν := by
  refine (L1.integrable_coeFn f).bdd_mul (c := 1)
    (Measurable.aestronglyMeasurable (measurable_of_countable A)) ?_
  exact ae_of_all _ fun n => by simpa [Real.norm_eq_abs] using hA n

private noncomputable def phiCLM (A : ℕ → ℝ) (hA : ∀ n, |A n| ≤ 1) :
    Lp ℝ 1 ν →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => 2 * ∫ n, A n * f n ∂ν
      map_add' := fun f g => by
        have hfg : (fun n => A n * (f + g) n) =ᵐ[ν] fun n => A n * f n + A n * g n := by
          filter_upwards [Lp.coeFn_add f g] with n hn
          rw [hn, Pi.add_apply, mul_add]
        rw [integral_congr_ae hfg, integral_add (integrable_mul_A hA f) (integrable_mul_A hA g), mul_add]
      map_smul' := fun c f => by
        have hcf : (fun n => A n * (c • f) n) =ᵐ[ν] fun n => c * (A n * f n) := by
          filter_upwards [Lp.coeFn_smul c f] with n hn
          rw [hn, Pi.smul_apply, smul_eq_mul]
          ring
        rw [RingHom.id_apply, smul_eq_mul, integral_congr_ae hcf, integral_const_mul]
        ring }
    2
    (fun f => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num)]
      have h1 : |∫ n, A n * f n ∂ν| ≤ ∫ n, |A n * f n| ∂ν := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun n => A n * f n)
      have h2 : ∫ n, |A n * f n| ∂ν ≤ ∫ n, |f n| ∂ν := by
        refine integral_mono (integrable_mul_A hA f).abs (L1.integrable_coeFn f).abs fun n => ?_
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hA n)
      have h3 : ∫ n, |f n| ∂ν = ‖f‖ := by
        simpa [Real.norm_eq_abs] using (L1.norm_eq_integral_norm (μ := ν) f).symm
      linarith)

private lemma phiCLM_apply (A : ℕ → ℝ) (hA : ∀ n, |A n| ≤ 1) (f : Lp ℝ 1 ν) :
    phiCLM A hA f = 2 * ∫ n, A n * f n ∂ν := rfl

private noncomputable def toLpBool : (Bool → ℝ) →L[ℝ] Lp ℝ 1 μ :=
  letI := isProb_μ
  LinearMap.mkContinuous
    { toFun := fun h => MemLp.toLp h (memLp_one_iff_integrable.mpr (.of_finite (μ := μ)))
      map_add' := fun h₁ h₂ => by rw [MemLp.toLp_add]
      map_smul' := fun c h => by
        rw [RingHom.id_apply]
        apply Lp.ext
        have h1 : (MemLp.toLp (c • h) (memLp_one_iff_integrable.mpr (.of_finite (μ := μ))) : Bool → ℝ) =ᵐ[μ] c • h :=
          MemLp.coeFn_toLp _
        have hs := Lp.coeFn_smul c (MemLp.toLp h (memLp_one_iff_integrable.mpr (.of_finite (μ := μ))))
        have ht : (MemLp.toLp h (memLp_one_iff_integrable.mpr (.of_finite (μ := μ))) : Bool → ℝ) =ᵐ[μ] h :=
          MemLp.coeFn_toLp _
        have h2 : ((c • MemLp.toLp h (memLp_one_iff_integrable.mpr (.of_finite (μ := μ))) : Lp ℝ 1 μ) : Bool → ℝ) =ᵐ[μ] c • h := by
          filter_upwards [hs, ht] with b hb1 hb2
          rw [hb1, Pi.smul_apply, Pi.smul_apply, hb2]
        exact h1.trans h2.symm }
    1
    (fun h => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hnorm : ‖MemLp.toLp h (memLp_one_iff_integrable.mpr (.of_finite (μ := μ)))‖ =
          ∫ b, |h b| ∂μ := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        have hae : (MemLp.toLp h (memLp_one_iff_integrable.mpr (.of_finite (μ := μ))) : Bool → ℝ) =ᵐ[μ] h :=
          MemLp.coeFn_toLp _
        filter_upwards [hae] with b hb
        rw [hb, Real.norm_eq_abs]
      rw [hnorm, one_mul]
      have hle : ∫ b, |h b| ∂μ ≤ ∫ _ : Bool, ‖h‖ ∂μ := by
        refine integral_mono (.of_finite) (integrable_const _) fun b => ?_
        simpa [Real.norm_eq_abs] using norm_le_pi_norm h b
      have hconst : ∫ _ : Bool, ‖h‖ ∂μ = ‖h‖ := by
        rw [integral_const, measureReal_def, isProb_μ.measure_univ, ENNReal.toReal_one, one_smul]
      exact hle.trans_eq hconst)

private lemma integral_μ (g : Bool → ℝ) :
    ∫ b, g b ∂μ = (1 / 2 : ℝ) * g false + (1 / 2 : ℝ) * g true := by
  rw [μ, integral_sum_dirac (by intro _; norm_num)]
  rw [tsum_fintype, Fintype.sum_bool]
  have h2 : (2 : ℝ≥0∞)⁻¹.toReal = 1 / 2 := by simp
  rw [h2, smul_eq_mul, smul_eq_mul]
  ring

private lemma tsum_w_A0 : (∑' n : ℕ, (w n).toReal * A0 n) = 1 / 2 := by
  have hsum_w : Summable (fun n : ℕ => (w n).toReal) :=
    ENNReal.summable_toReal (f := w) (by rw [tsum_w]; exact ENNReal.one_ne_top)
  have hsumm : Summable (fun n : ℕ => (w n).toReal * A0 n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (w n).toReal) hsum_w fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (w_toReal_pos n)]
    exact mul_le_of_le_one_right (w_toReal_pos n).le
      (abs_le.mpr ⟨by linarith [A0_pos n], by linarith [A0_lt_one n]⟩)
  rw [← natBoolEquiv.tsum_eq (f := fun n => (w n).toReal * A0 n)]
  have hsumm_p : Summable (fun p : ℕ × Bool => (w (natBoolEquiv p)).toReal * A0 (natBoolEquiv p)) :=
    (natBoolEquiv.summable_iff (f := fun n => (w n).toReal * A0 n)).mpr hsumm
  rw [hsumm_p.tsum_prod' (fun _ => Summable.of_finite)]
  have hpair : ∀ k : ℕ, (∑' b : Bool, (w (natBoolEquiv (k, b))).toReal * A0 (natBoolEquiv (k, b))) =
      (2 : ℝ)⁻¹ ^ (k + 2) := by
    intro k
    rw [tsum_fintype, Fintype.sum_bool]
    have h1 : natBoolEquiv (k, true) = 2 * k + 1 := rfl
    have h0 : natBoolEquiv (k, false) = 2 * k := rfl
    rw [h1, h0, A0_even, A0_odd, w_toReal_eq, w_toReal_eq]
    have hk1 : (2 * k + 1) / 2 = k := by omega
    have hk0 : (2 * k) / 2 = k := by omega
    rw [hk1, hk0]
    ring
  simp_rw [hpair]
  have hgeom := hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
  have hshift : (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 2)) =
      fun k : ℕ => ((2 : ℝ)⁻¹ ^ 2) * (2 : ℝ)⁻¹ ^ k := by
    ext k; rw [pow_add]; ring
  rw [hshift]
  have hres := (hgeom.mul_left ((2 : ℝ)⁻¹ ^ 2)).tsum_eq
  rw [hres]
  norm_num

private lemma hA0_abs (n : ℕ) : |A0 n| ≤ 1 :=
  abs_le.mpr ⟨by linarith [A0_pos n], by linarith [A0_lt_one n]⟩

private lemma hA1_abs (n : ℕ) : |A1 n| ≤ 1 :=
  abs_le.mpr ⟨by linarith [A1_pos n], by linarith [A1_lt_one n]⟩

private noncomputable def phi0 : Lp ℝ 1 ν →L[ℝ] ℝ := phiCLM A0 hA0_abs

private noncomputable def phi1 : Lp ℝ 1 ν →L[ℝ] ℝ := phiCLM A1 hA1_abs

private lemma toLpBool_apply (h : Bool → ℝ) :
    toLpBool h = MemLp.toLp h (letI := isProb_μ; memLp_one_iff_integrable.mpr (.of_finite (μ := μ))) := by
  dsimp [toLpBool]

private noncomputable def T_op : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 μ :=
  toLpBool.comp (ContinuousLinearMap.pi fun b : Bool => if b then phi1 else phi0)

private lemma T_op_eval (f : Lp ℝ 1 ν) :
    (T_op f false = phi0 f) ∧ (T_op f true = phi1 f) := by
  haveI := isProb_μ
  have hTeq : T_op f = MemLp.toLp (fun b : Bool => if b then phi1 f else phi0 f)
      (memLp_one_iff_integrable.mpr (.of_finite (μ := μ))) := by
    rw [T_op, ContinuousLinearMap.comp_apply, toLpBool_apply]
    congr 1
    ext b
    simp only [ContinuousLinearMap.pi_apply]
    cases b <;> rfl
  have hae : (T_op f : Bool → ℝ) =ᵐ[μ] (fun b : Bool => if b then phi1 f else phi0 f) := by
    rw [hTeq]
    exact MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (.of_finite (μ := μ)))
  have hall := ae_iff_forall_bool.mp hae
  exact ⟨hall false, hall true⟩

private lemma T_op_isMarkov : @OMA.S_mo_492041.IsMarkovOperator ℕ Bool _ _ ν μ isProb_ν isProb_μ T_op := by
  haveI := isProb_ν
  haveI := isProb_μ
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    have hfn : ∀ n, 0 ≤ f n := fun n => ae_iff_forall_nat.mp ((Lp.coeFn_nonneg f).mpr hf) n
    have hp0 : 0 ≤ phi0 f := by
      rw [phi0, phiCLM_apply]
      exact mul_nonneg (by norm_num) (integral_nonneg fun n => mul_nonneg (A0_pos n).le (hfn n))
    have hp1 : 0 ≤ phi1 f := by
      rw [phi1, phiCLM_apply]
      exact mul_nonneg (by norm_num) (integral_nonneg fun n => mul_nonneg (A1_pos n).le (hfn n))
    rw [← Lp.coeFn_nonneg]
    refine ae_iff_forall_bool.mpr fun b => ?_
    cases b
    · rw [(T_op_eval f).1]; exact hp0
    · rw [(T_op_eval f).2]; exact hp1
  · have hconst : ∀ n, (Lp.const 1 ν (1 : ℝ)) n = 1 :=
      ae_iff_forall_nat.mp (Lp.coeFn_const 1 ν (1 : ℝ))
    have h_int_A0 : ∫ n, A0 n * (Lp.const 1 ν (1 : ℝ)) n ∂ν = 1 / 2 := by
      have heq : (fun n => A0 n * (Lp.const 1 ν (1 : ℝ)) n) = fun n => A0 n := by
        ext n; rw [hconst n, mul_one]
      rw [heq, ν, integral_sum_dirac w_ne_top]
      simpa [smul_eq_mul] using tsum_w_A0
    have h_int_A1 : ∫ n, A1 n * (Lp.const 1 ν (1 : ℝ)) n ∂ν = 1 / 2 := by
      have heq : (fun n => A1 n * (Lp.const 1 ν (1 : ℝ)) n) = fun n => 1 - A0 n := by
        ext n; rw [hconst n, mul_one, A1]
      have hint1 : Integrable (fun _ : ℕ => (1 : ℝ)) ν := integrable_const 1
      have hintA0 : Integrable A0 ν := by
        have := integrable_mul_A hA0_abs (Lp.const 1 ν (1 : ℝ))
        refine this.congr (ae_iff_forall_nat.mpr fun n => ?_)
        dsimp only
        rw [hconst n, mul_one]
      rw [heq, integral_sub hint1 hintA0]
      have h1 : ∫ _ : ℕ, (1 : ℝ) ∂ν = 1 := by simp [integral_const, measureReal_def, isProb_ν.measure_univ]
      have hA0_int : ∫ n, A0 n ∂ν = 1 / 2 := by
        rw [ν, integral_sum_dirac w_ne_top]
        simpa [smul_eq_mul] using tsum_w_A0
      rw [h1, hA0_int]
      norm_num
    have hp0 : phi0 (Lp.const 1 ν (1 : ℝ)) = 1 := by
      rw [phi0, phiCLM_apply, h_int_A0]; norm_num
    have hp1 : phi1 (Lp.const 1 ν (1 : ℝ)) = 1 := by
      rw [phi1, phiCLM_apply, h_int_A1]; norm_num
    apply Lp.ext
    refine ae_iff_forall_bool.mpr fun b => ?_
    have hc := ae_iff_forall_bool.mp (Lp.coeFn_const 1 μ (1 : ℝ)) b
    rw [hc]
    cases b
    · rw [(T_op_eval _).1, hp0]; rfl
    · rw [(T_op_eval _).2, hp1]; rfl
  · intro f
    rw [integral_μ, (T_op_eval f).1, (T_op_eval f).2, phi0, phi1, phiCLM_apply, phiCLM_apply]
    have hint0 := integrable_mul_A hA0_abs f
    have hint1 := integrable_mul_A hA1_abs f
    calc
      (1 / 2 : ℝ) * (2 * ∫ n, A0 n * f n ∂ν) + (1 / 2 : ℝ) * (2 * ∫ n, A1 n * f n ∂ν)
        = (∫ n, A0 n * f n ∂ν) + (∫ n, A1 n * f n ∂ν) := by ring
      _ = ∫ n, (A0 n * f n + A1 n * f n) ∂ν := (integral_add hint0 hint1).symm
      _ = ∫ n, f n ∂ν := by
          congr 1 with n
          dsimp [A1]
          ring

private lemma T_op_norm_le (f : Lp ℝ 1 ν) : ‖T_op f‖ ≤ ‖f‖ := by
  haveI := isProb_ν
  haveI := isProb_μ
  have hnormT : ‖T_op f‖ = (1 / 2 : ℝ) * |phi0 f| + (1 / 2 : ℝ) * |phi1 f| := by
    rw [L1.norm_eq_integral_norm, integral_μ, (T_op_eval f).1, (T_op_eval f).2]
    simp [Real.norm_eq_abs]
  rw [hnormT, phi0, phi1, phiCLM_apply, phiCLM_apply]
  have h0 : (1 / 2 : ℝ) * |2 * ∫ n, A0 n * f n ∂ν| ≤ ∫ n, A0 n * |f n| ∂ν := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have h1 : |∫ n, A0 n * f n ∂ν| ≤ ∫ n, |A0 n * f n| ∂ν := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun n => A0 n * f n)
    have h2 : (fun n => |A0 n * f n|) = fun n => A0 n * |f n| := by
      ext n; rw [abs_mul, abs_of_pos (A0_pos n)]
    rw [h2] at h1
    linarith
  have h1 : (1 / 2 : ℝ) * |2 * ∫ n, A1 n * f n ∂ν| ≤ ∫ n, A1 n * |f n| ∂ν := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have ha : |∫ n, A1 n * f n ∂ν| ≤ ∫ n, |A1 n * f n| ∂ν := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun n => A1 n * f n)
    have hb : (fun n => |A1 n * f n|) = fun n => A1 n * |f n| := by
      ext n; rw [abs_mul, abs_of_pos (A1_pos n)]
    rw [hb] at ha
    linarith
  have hint0 : Integrable (fun n => A0 n * |f n|) ν := by
    have := (integrable_mul_A hA0_abs f).abs
    refine this.congr (ae_of_all _ fun n => ?_)
    dsimp only; rw [abs_mul, abs_of_pos (A0_pos n)]
  have hint1 : Integrable (fun n => A1 n * |f n|) ν := by
    have := (integrable_mul_A hA1_abs f).abs
    refine this.congr (ae_of_all _ fun n => ?_)
    dsimp only; rw [abs_mul, abs_of_pos (A1_pos n)]
  calc
    (1 / 2 : ℝ) * |2 * ∫ n, A0 n * f n ∂ν| + (1 / 2 : ℝ) * |2 * ∫ n, A1 n * f n ∂ν|
      ≤ (∫ n, A0 n * |f n| ∂ν) + (∫ n, A1 n * |f n| ∂ν) := add_le_add h0 h1
    _ = ∫ n, (A0 n * |f n| + A1 n * |f n|) ∂ν := (integral_add hint0 hint1).symm
    _ = ∫ n, |f n| ∂ν := by
        congr 1 with n; dsimp [A1]; ring
    _ = ‖f‖ := by simpa [Real.norm_eq_abs] using (L1.norm_eq_integral_norm (μ := ν) f).symm

private lemma T_op_ball_eq :
    T_op '' Metric.ball (0 : Lp ℝ 1 ν) 1 = Metric.ball (0 : Lp ℝ 1 μ) 1 := by
  haveI := isProb_ν
  haveI := isProb_μ
  apply Set.Subset.antisymm
  · rintro _ ⟨f, hf, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hf ⊢
    exact (T_op_norm_le f).trans_lt hf
  · intro g hg
    rw [Metric.mem_ball, dist_zero_right] at hg
    have hg_norm : ‖g‖ = (1 / 2 : ℝ) * |g false| + (1 / 2 : ℝ) * |g true| := by
      rw [L1.norm_eq_integral_norm, integral_μ]
      simp [Real.norm_eq_abs]
    have hgap : 0 < (1 - ‖g‖) / 2 := by linarith
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hgap
    let ε : ℝ := 1 / ((k : ℝ) + 2)
    have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < (1 - ‖g‖) / 2 := by
      dsimp [ε]
      have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by
        gcongr; linarith
      exact hle.trans_lt hk
    have h12ε : 0 < 1 - 2 * ε := by linarith [norm_nonneg g]
    let y0 : ℝ := g false
    let y1 : ℝ := g true
    let a : ℝ := ((1 - ε) * (y0 / 2) - ε * (y1 / 2)) / (1 - 2 * ε)
    let b : ℝ := ((1 - ε) * (y1 / 2) - ε * (y0 / 2)) / (1 - 2 * ε)
    let f_fun : ℕ → ℝ := fun n =>
      if n = 2 * k then a / (w (2 * k)).toReal
      else if n = 2 * k + 1 then b / (w (2 * k + 1)).toReal
      else 0
    have hf_summ : Summable (fun n : ℕ => (w n).toReal * ‖f_fun n‖) := by
      refine summable_of_ne_finset_zero (s := {2 * k, 2 * k + 1}) fun n hn => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      dsimp [f_fun]
      rw [if_neg hn.1, if_neg hn.2]
      simp
    have hf_int : Integrable f_fun ν := integrable_sum_dirac w_ne_top hf_summ
    let f : Lp ℝ 1 ν := MemLp.toLp f_fun (memLp_one_iff_integrable.mpr hf_int)
    have hf_ae : ∀ n, f n = f_fun n :=
      ae_iff_forall_nat.mp (MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hf_int))
    have hsum_fn : ∀ (c : ℕ → ℝ), (∑' n : ℕ, (w n).toReal * (c n * f_fun n)) =
        c (2 * k) * a + c (2 * k + 1) * b := by
      intro c
      have hsupp : ∀ n ∉ ({2 * k, 2 * k + 1} : Finset ℕ), (w n).toReal * (c n * f_fun n) = 0 := by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        dsimp [f_fun]
        rw [if_neg hn.1, if_neg hn.2, mul_zero, mul_zero]
      rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega)]
      have hne1 : (2 * k + 1 : ℕ) ≠ 2 * k := by omega
      dsimp [f_fun]
      rw [if_pos rfl, if_neg hne1, if_pos rfl]
      have hw0 : (w (2 * k)).toReal ≠ 0 := (w_toReal_pos (2 * k)).ne'
      have hw1 : (w (2 * k + 1)).toReal ≠ 0 := (w_toReal_pos (2 * k + 1)).ne'
      field_simp [hw0, hw1]
    have hf_norm : ‖f‖ < 1 := by
      rw [L1.norm_eq_integral_norm]
      have heq : (fun n => ‖f n‖) = fun n => |f_fun n| := by
        ext n; rw [hf_ae n, Real.norm_eq_abs]
      rw [heq, ν, integral_sum_dirac w_ne_top]
      have hsupp : ∀ n ∉ ({2 * k, 2 * k + 1} : Finset ℕ), (w n).toReal • |f_fun n| = 0 := by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        dsimp [f_fun]
        rw [if_neg hn.1, if_neg hn.2]
        simp
      rw [tsum_eq_sum hsupp, Finset.sum_pair (by omega)]
      have hne1 : (2 * k + 1 : ℕ) ≠ 2 * k := by omega
      dsimp [f_fun]
      rw [if_pos rfl, if_neg hne1, if_pos rfl]
      rw [abs_div a _, abs_div b _, abs_of_pos (w_toReal_pos (2 * k)), abs_of_pos (w_toReal_pos (2 * k + 1))]
      have hw0 : (w (2 * k)).toReal ≠ 0 := (w_toReal_pos (2 * k)).ne'
      have hw1 : (w (2 * k + 1)).toReal ≠ 0 := (w_toReal_pos (2 * k + 1)).ne'
      have hsum_ab : (w (2 * k)).toReal * (|a| / (w (2 * k)).toReal) +
          (w (2 * k + 1)).toReal * (|b| / (w (2 * k + 1)).toReal) = |a| + |b| := by
        field_simp [hw0, hw1]
      rw [hsum_ab]
      have ha_le : |a| ≤ ((1 - ε) * (|y0| / 2) + ε * (|y1| / 2)) / (1 - 2 * ε) := by
        dsimp [a]
        rw [abs_div, abs_of_pos h12ε]
        gcongr
        calc
          |(1 - ε) * (y0 / 2) - ε * (y1 / 2)|
            ≤ |(1 - ε) * (y0 / 2)| + |ε * (y1 / 2)| := abs_sub _ _
          _ = (1 - ε) * (|y0| / 2) + ε * (|y1| / 2) := by
              rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos hε_pos, abs_div, abs_div,
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hb_le : |b| ≤ ((1 - ε) * (|y1| / 2) + ε * (|y0| / 2)) / (1 - 2 * ε) := by
        dsimp [b]
        rw [abs_div, abs_of_pos h12ε]
        gcongr
        calc
          |(1 - ε) * (y1 / 2) - ε * (y0 / 2)|
            ≤ |(1 - ε) * (y1 / 2)| + |ε * (y0 / 2)| := abs_sub _ _
          _ = (1 - ε) * (|y1| / 2) + ε * (|y0| / 2) := by
              rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_of_pos hε_pos, abs_div, abs_div,
                abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcomb : |a| + |b| ≤ ‖g‖ / (1 - 2 * ε) := by
        calc
          |a| + |b| ≤ (((1 - ε) * (|y0| / 2) + ε * (|y1| / 2)) +
              ((1 - ε) * (|y1| / 2) + ε * (|y0| / 2))) / (1 - 2 * ε) := by
              rw [add_div]; exact add_le_add ha_le hb_le
          _ = ((1 / 2 : ℝ) * |y0| + (1 / 2 : ℝ) * |y1|) / (1 - 2 * ε) := by ring
          _ = ‖g‖ / (1 - 2 * ε) := by rw [hg_norm]
      calc
        |a| + |b| ≤ ‖g‖ / (1 - 2 * ε) := hcomb
        _ < 1 := by rw [div_lt_one h12ε]; linarith
    refine ⟨f, by simpa [Metric.mem_ball, dist_zero_right] using hf_norm, ?_⟩
    have hp0 : phi0 f = y0 := by
      rw [phi0, phiCLM_apply]
      have heq : (fun n => A0 n * f n) = fun n => A0 n * f_fun n := by
        ext n; rw [hf_ae n]
      rw [heq, ν, integral_sum_dirac w_ne_top]
      simp only [smul_eq_mul]
      rw [hsum_fn A0, A0_even, A0_odd]
      change 2 * ((1 - ε) * a + ε * b) = y0
      dsimp [a, b]
      field_simp [h12ε.ne']
      ring
    have hp1 : phi1 f = y1 := by
      rw [phi1, phiCLM_apply]
      have heq : (fun n => A1 n * f n) = fun n => A1 n * f_fun n := by
        ext n; rw [hf_ae n]
      rw [heq, ν, integral_sum_dirac w_ne_top]
      simp only [smul_eq_mul]
      rw [hsum_fn A1]
      have hA1e : A1 (2 * k) = ε := by dsimp [A1, ε]; rw [A0_even]; ring
      have hA1o : A1 (2 * k + 1) = 1 - ε := by dsimp [A1, ε]; rw [A0_odd]
      rw [hA1e, hA1o]
      dsimp [a, b]
      field_simp [h12ε.ne']
      ring
    apply Lp.ext
    refine ae_iff_forall_bool.mpr fun c => ?_
    cases c
    · rw [(T_op_eval f).1, hp0]
    · rw [(T_op_eval f).2, hp1]

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492041.main) := by
  haveI := isProb_ν
  haveI := isProb_μ
  intro hmain
  have heq := hmain ℕ Bool ν μ T_op T_op_isMarkov T_op_ball_eq
  let ystar : Lp ℝ 1 μ := toLpBool (fun b : Bool => if b then 0 else 2)
  have hystar_eval : ystar false = 2 ∧ ystar true = 0 := by
    have hae : (ystar : Bool → ℝ) =ᵐ[μ] (fun b : Bool => if b then 0 else 2) := by
      dsimp [ystar]
      rw [toLpBool_apply]
      exact MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr (.of_finite (μ := μ)))
    have hall := ae_iff_forall_bool.mp hae
    exact ⟨hall false, hall true⟩
  have hystar_norm : ‖ystar‖ = 1 := by
    rw [L1.norm_eq_integral_norm, integral_μ, hystar_eval.1, hystar_eval.2]
    norm_num
  have hystar_mem : ystar ∈ closure (Metric.ball (0 : Lp ℝ 1 μ) 1) := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    let r : ℝ := 1 - 1 / ((m : ℝ) + 1)
    refine ⟨r • ystar, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, hystar_norm, mul_one, Real.norm_eq_abs]
      have hr0 : 0 ≤ r := by
        dsimp [r]
        have : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      rw [abs_of_nonneg hr0]
      dsimp [r]
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · rw [dist_eq_norm, show ystar - r • ystar = (1 - r) • ystar by module, norm_smul,
        hystar_norm, mul_one, Real.norm_eq_abs]
      have h1r : 1 - r = 1 / ((m : ℝ) + 1) := by dsimp [r]; ring
      rw [h1r, abs_of_pos (by positivity)]
      exact hm
  rw [← heq] at hystar_mem
  rcases hystar_mem with ⟨f, hf_clos, hf_eq⟩
  have hf_norm : ‖f‖ ≤ 1 := by
    have hsub : closure (Metric.ball (0 : Lp ℝ 1 ν) 1) ⊆ Metric.closedBall (0 : Lp ℝ 1 ν) 1 :=
      Metric.isClosed_closedBall.closure_subset_iff.mpr Metric.ball_subset_closedBall
    have hmem := hsub hf_clos
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hp0 : phi0 f = 2 := by
    rw [← (T_op_eval f).1, hf_eq, hystar_eval.1]
  have hint_A0_f : ∫ n, A0 n * f n ∂ν = 1 := by
    rw [phi0, phiCLM_apply] at hp0
    linarith
  have hint_A0_abs : 1 ≤ ∫ n, A0 n * |f n| ∂ν := by
    calc
      1 = ∫ n, A0 n * f n ∂ν := hint_A0_f.symm
      _ ≤ ∫ n, A0 n * |f n| ∂ν := by
          refine integral_mono (integrable_mul_A hA0_abs f) ?_ fun n => ?_
          · refine (integrable_mul_A hA0_abs f).abs.congr (ae_of_all _ fun n => ?_)
            dsimp only; rw [abs_mul, abs_of_pos (A0_pos n)]
          · exact mul_le_mul_of_nonneg_left (le_abs_self _) (A0_pos n).le
  have hint_A1_abs : ∫ n, A1 n * |f n| ∂ν ≤ 0 := by
    have hint0 : Integrable (fun n => A0 n * |f n|) ν := by
      refine (integrable_mul_A hA0_abs f).abs.congr (ae_of_all _ fun n => ?_)
      dsimp only; rw [abs_mul, abs_of_pos (A0_pos n)]
    have hint1 : Integrable (fun n => A1 n * |f n|) ν := by
      refine (integrable_mul_A hA1_abs f).abs.congr (ae_of_all _ fun n => ?_)
      dsimp only; rw [abs_mul, abs_of_pos (A1_pos n)]
    have hsum_int : (∫ n, A0 n * |f n| ∂ν) + (∫ n, A1 n * |f n| ∂ν) = ‖f‖ := by
      rw [← integral_add hint0 hint1]
      have heq : (fun n => A0 n * |f n| + A1 n * |f n|) = fun n => ‖f n‖ := by
        ext n; rw [Real.norm_eq_abs (f n)]; dsimp [A1]; ring
      rw [heq, ← L1.norm_eq_integral_norm]
    linarith
  have hint_A1_zero : ∫ n, A1 n * |f n| ∂ν = 0 := by
    refine le_antisymm hint_A1_abs ?_
    exact integral_nonneg fun n => mul_nonneg (A1_pos n).le (abs_nonneg _)
  have hint1_pos : Integrable (fun n => A1 n * |f n|) ν := by
    refine (integrable_mul_A hA1_abs f).abs.congr (ae_of_all _ fun n => ?_)
    dsimp only; rw [abs_mul, abs_of_pos (A1_pos n)]
  have hae_zero : (fun n => A1 n * |f n|) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun n => mul_nonneg (A1_pos n).le (abs_nonneg _)) hint1_pos).mp hint_A1_zero
  have hf_zero : ∀ n, f n = 0 := by
    intro n
    have hn := ae_iff_forall_nat.mp hae_zero n
    rw [Pi.zero_apply, mul_eq_zero] at hn
    rcases hn with hA1 | hf_abs
    · exact False.elim ((A1_pos n).ne' hA1)
    · exact abs_eq_zero.mp hf_abs
  have hint_zero : ∫ n, A0 n * f n ∂ν = 0 := by
    have : (fun n => A0 n * f n) = 0 := by ext n; rw [hf_zero n, mul_zero]; rfl
    simp [this]
  linarith
