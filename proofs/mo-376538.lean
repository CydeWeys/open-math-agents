import OMAStatements.S_mo_376538

open MeasureTheory ProbabilityTheory
open OMA.S_mo_376538

section Helpers

private noncomputable def signedLinear {n : ℕ} (s : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := signedSum s
      map_add' := fun x y => by
        simp [signedSum, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [signedSum, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [PiLp.smul_apply, smul_eq_mul]
        ring }

private lemma continuous_absSum {n : ℕ} :
    Continuous (absSum (n := n)) := by
  unfold absSum
  refine continuous_finsetSum _ fun i _ => ?_
  exact continuous_abs.comp (EuclideanSpace.proj i).continuous

private lemma signedSum_sq_le_absSum_sq {n : ℕ} (s : Fin n → Bool)
    (x : EuclideanSpace ℝ (Fin n)) :
    (signedSum s x) ^ 2 ≤ (absSum x) ^ 2 := by
  have hle : |signedSum s x| ≤ absSum x := by
    calc |signedSum s x|
        = |∑ i : Fin n, signWeight (s i) * x i| := rfl
      _ ≤ ∑ i : Fin n, |signWeight (s i) * x i| := Finset.abs_sum_le_sum_abs _ _
      _ = absSum x := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul]
          have hw : |signWeight (s i)| = 1 := by
            cases s i <;> norm_num [signWeight]
          rw [hw, one_mul]
  rcases abs_le.mp hle with ⟨h1, h2⟩
  exact sq_le_sq' h1 h2

private lemma exists_sign_eq_absSum {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ s : Fin n → Bool, absSum x = signedSum s x := by
  refine ⟨fun i => decide (0 ≤ x i), ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : 0 ≤ x i
  · simp [signWeight, h, abs_of_nonneg h]
  · have hlt : x i < 0 := not_le.mp h
    simp [signWeight, h, abs_of_neg hlt]

private lemma exp_absSum_le_sum {n : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Real.exp (t * absSum x ^ 2) ≤ ∑ s : Fin n → Bool, Real.exp (t * (signedSum s x) ^ 2) := by
  obtain ⟨s₀, hs₀⟩ := exists_sign_eq_absSum x
  rw [hs₀]
  exact Finset.single_le_sum (f := fun s : Fin n → Bool => Real.exp (t * (signedSum s x) ^ 2))
    (fun s _ => (Real.exp_pos _).le) (Finset.mem_univ s₀)

private lemma integrable_exp_absSum_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasGaussianLaw X P)
    (t : ℝ) (ht : 0 < t) :
    Integrable (fun ω => Real.exp (t * absSum (X ω) ^ 2)) P ↔
      ∀ s : Fin n → Bool, Integrable (fun ω => Real.exp (t * (signedSum s (X ω)) ^ 2)) P := by
  have hae : AEMeasurable X P := hX.aemeasurable
  have hmeas_abs : AEStronglyMeasurable (fun ω => Real.exp (t * absSum (X ω) ^ 2)) P := by
    refine AEMeasurable.aestronglyMeasurable ?_
    exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_absSum.pow 2))).measurable.comp_aemeasurable hae
  have hmeas_sgn : ∀ s : Fin n → Bool,
      AEStronglyMeasurable (fun ω => Real.exp (t * (signedSum s (X ω)) ^ 2)) P := fun s => by
    refine AEMeasurable.aestronglyMeasurable ?_
    exact (Real.continuous_exp.comp
      (continuous_const.mul ((signedLinear s).continuous.pow 2))).measurable.comp_aemeasurable hae
  constructor
  · intro hint s
    refine hint.mono' (hmeas_sgn s) (ae_of_all P fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (signedSum_sq_le_absSum_sq s (X ω)) ht.le)
  · intro hs
    have hsum : Integrable (fun ω => ∑ s : Fin n → Bool, Real.exp (t * (signedSum s (X ω)) ^ 2)) P :=
      MeasureTheory.integrable_finsetSum _ fun s _ => hs s
    refine hsum.mono' hmeas_abs (ae_of_all P fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact exp_absSum_le_sum t (X ω)

private lemma integrable_exp_gaussianReal_iff (μ : ℝ) (v : NNReal) (t : ℝ) (ht : 0 < t) :
    Integrable (fun y : ℝ => Real.exp (t * y ^ 2)) (gaussianReal μ v) ↔
      2 * t * (v : ℝ) < 1 := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var, integrable_dirac]
  · have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    rw [gaussianReal_of_var_ne_zero μ hv]
    have h_meas : Measurable (fun y : ℝ => Real.exp (t * y ^ 2)) := by fun_prop
    constructor
    · intro hint
      by_contra hge
      push Not at hge
      let S : Set ℝ := if 0 ≤ μ then Set.Ici 0 else Set.Iic 0
      have hS_meas : MeasurableSet S := by
        dsimp [S]; split_ifs <;> simp [measurableSet_Ici, measurableSet_Iic]
      have hS_vol : volume S = ⊤ := by
        dsimp [S]; split_ifs <;> simp [Real.volume_Ici, Real.volume_Iic]
      let c₀ : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-μ ^ 2 / (2 * v))
      have hc₀_pos : 0 < c₀ := by positivity
      have hpoint : ∀ y ∈ S,
          ENNReal.ofReal c₀ ≤
            gaussianPDF μ v y * ‖Real.exp (t * y ^ 2)‖ₑ := fun y hy => by
        rw [Real.enorm_of_nonneg (Real.exp_pos _).le, gaussianPDF_def,
          ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
        apply ENNReal.ofReal_le_ofReal
        rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hmu_y : 0 ≤ (μ / v) * y := by
          dsimp [S] at hy
          split_ifs at hy with hμ
          · exact mul_nonneg (div_nonneg hμ hv_pos.le) hy
          · have hμ' : μ ≤ 0 := (not_le.mp hμ).le
            exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg hμ' hv_pos.le) hy
        have hexp_eq :
            -(y - μ) ^ 2 / (2 * (v : ℝ)) + t * y ^ 2 =
              ((2 * t * v - 1) / (2 * v)) * y ^ 2 + (μ / v) * y + (-μ ^ 2 / (2 * v)) := by
          field_simp; ring
        rw [hexp_eq]
        have hquad : 0 ≤ ((2 * t * v - 1) / (2 * v)) * y ^ 2 :=
          mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)
        linarith
      have hlt := hint.hasFiniteIntegral.lt_top
      rw [lintegral_withDensity_eq_lintegral_mul _
        (measurable_gaussianPDF μ v) h_meas.enorm] at hlt
      simp only [Pi.mul_apply] at hlt
      have hinf : (⊤ : ENNReal) ≤
          ∫⁻ y, gaussianPDF μ v y * ‖Real.exp (t * y ^ 2)‖ₑ ∂volume := by
        calc (⊤ : ENNReal) = ENNReal.ofReal c₀ * volume S := by
              rw [hS_vol, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc₀_pos).ne']
          _ = ∫⁻ _y in S, ENNReal.ofReal c₀ ∂volume := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ y in S, gaussianPDF μ v y * ‖Real.exp (t * y ^ 2)‖ₑ ∂volume :=
              setLIntegral_mono' hS_meas hpoint
          _ ≤ ∫⁻ y, gaussianPDF μ v y * ‖Real.exp (t * y ^ 2)‖ₑ ∂volume :=
              setLIntegral_le_lintegral _ _
      exact (hlt.trans_le hinf).false
    · intro hlt
      let a : ℝ := 1 - 2 * t * v
      have ha_pos : 0 < a := by linarith
      let C : ℝ := (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (t * μ ^ 2 / a)
      have hint_prod : Integrable (fun y : ℝ => gaussianPDFReal μ v y * Real.exp (t * y ^ 2)) volume := by
        have heq : (fun y : ℝ => gaussianPDFReal μ v y * Real.exp (t * y ^ 2)) =
            fun y : ℝ => C * Real.exp (-(a / (2 * v)) * (y - μ / a) ^ 2) := by
          ext y
          rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
          dsimp [C]
          rw [mul_assoc ((Real.sqrt (2 * Real.pi * ↑v))⁻¹), ← Real.exp_add]
          congr 2
          field_simp [ha_pos.ne', hv_pos.ne']
          ring
        rw [heq]
        exact ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_right (μ / a)).const_mul C
      refine ⟨h_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def, lintegral_withDensity_eq_lintegral_mul _
        (measurable_gaussianPDF μ v) h_meas.enorm]
      simp only [Pi.mul_apply]
      have h_eq : ∫⁻ y, gaussianPDF μ v y * ‖Real.exp (t * y ^ 2)‖ₑ ∂volume =
          ∫⁻ y, ‖gaussianPDFReal μ v y * Real.exp (t * y ^ 2)‖ₑ ∂volume := by
        refine lintegral_congr fun y => ?_
        rw [Real.enorm_of_nonneg (Real.exp_pos _).le,
          Real.enorm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le),
          gaussianPDF_def, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      rw [h_eq]
      exact hint_prod.hasFiniteIntegral

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_376538.main := by
  intro n Ω _ P X hX t ht
  rw [integrable_exp_absSum_iff hX t ht]
  refine forall_congr' fun s => ?_
  have hY : HasGaussianLaw (fun ω => signedSum s (X ω)) P := hX.map (signedLinear s)
  have hmap : P.map (fun ω => signedSum s (X ω)) =
      gaussianReal P[fun ω => signedSum s (X ω)] Var[fun ω => signedSum s (X ω); P].toNNReal :=
    hY.map_eq_gaussianReal
  have hint_iff :
      Integrable (fun ω => Real.exp (t * (signedSum s (X ω)) ^ 2)) P ↔
        Integrable (fun y : ℝ => Real.exp (t * y ^ 2)) (P.map (fun ω => signedSum s (X ω))) := by
    have hsm : AEStronglyMeasurable (fun y : ℝ => Real.exp (t * y ^ 2))
        (P.map (fun ω => signedSum s (X ω))) := by fun_prop
    exact (integrable_map_measure hsm hY.aemeasurable).symm
  rw [hint_iff, hmap, integrable_exp_gaussianReal_iff _ _ t ht,
    Real.coe_toNNReal _ (variance_nonneg _ _)]
