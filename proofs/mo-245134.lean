import OMAStatements.S_mo_245134
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Exponential

theorem OMA.solution : type_of% @OMA.S_mo_245134.main := by
  intro A _
  constructor
  · rintro ⟨C, hC, hspec⟩ x y
    by_cases hnt : Nontrivial A
    swap
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact Subsingleton.elim _ _
    let f : ℂ → A := fun z => NormedSpace.exp (z • x) * y * NormedSpace.exp (z • (-x))
    have hdiff : Differentiable ℂ f :=
      ((differentiable_exp_smul_const ℂ x).mul_const y).mul
        (differentiable_exp_smul_const ℂ (-x))
    have hbound : Bornology.IsBounded (Set.range f) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨‖y‖ / C, ?_⟩
      rintro _ ⟨z, rfl⟩
      have hcomm : Commute (z • x) (z • (-x)) := by
        simp only [Commute, SemiconjBy, smul_neg, mul_neg, neg_mul, smul_mul_assoc,
          mul_smul_comm]
      have hrad : ∀ w : A, w ∈ Metric.eball (0 : A) (NormedSpace.expSeries ℂ A).radius :=
        fun w => (NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _
      have h1 : NormedSpace.exp (z • x) * NormedSpace.exp (z • (-x)) = 1 := by
        rw [← NormedSpace.exp_add_of_commute_of_mem_ball hcomm (hrad _) (hrad _),
          smul_neg, add_neg_cancel, NormedSpace.exp_zero]
      have h2 : NormedSpace.exp (z • (-x)) * NormedSpace.exp (z • x) = 1 := by
        rw [← NormedSpace.exp_add_of_commute_of_mem_ball hcomm.symm (hrad _) (hrad _),
          smul_neg, neg_add_cancel, NormedSpace.exp_zero]
      let u : Aˣ := ⟨NormedSpace.exp (z • x), NormedSpace.exp (z • (-x)), h1, h2⟩
      have hsub : spectrum ℂ (f z) ⊆ spectrum ℂ y := by
        intro μ hμ
        rw [spectrum.mem_iff] at hμ ⊢
        intro hu
        apply hμ
        have hu1 : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := u.mul_inv
        have hfz : f z = (u : A) * y * ((u⁻¹ : Aˣ) : A) := rfl
        have heq : algebraMap ℂ A μ - f z =
            (u : A) * (algebraMap ℂ A μ - y) * ((u⁻¹ : Aˣ) : A) := by
          rw [hfz]
          calc algebraMap ℂ A μ - (u : A) * y * ((u⁻¹ : Aˣ) : A)
              = 1 * algebraMap ℂ A μ - (u : A) * y * ((u⁻¹ : Aˣ) : A) := by rw [one_mul]
            _ = (u : A) * ((u⁻¹ : Aˣ) : A) * algebraMap ℂ A μ -
                  (u : A) * y * ((u⁻¹ : Aˣ) : A) := by rw [hu1]
            _ = (u : A) * (algebraMap ℂ A μ) * ((u⁻¹ : Aˣ) : A) -
                  (u : A) * y * ((u⁻¹ : Aˣ) : A) := by
                rw [mul_assoc (u : A) ((u⁻¹ : Aˣ) : A),
                  ← Algebra.commutes μ ((u⁻¹ : Aˣ) : A), ← mul_assoc]
            _ = (u : A) * (algebraMap ℂ A μ - y) * ((u⁻¹ : Aˣ) : A) := by
                simp only [mul_sub, sub_mul, mul_assoc]
        rw [heq]
        exact (u.isUnit.mul hu).mul u⁻¹.isUnit
      have hsr : spectralRadius ℂ (f z) ≤ spectralRadius ℂ y := by
        simp only [spectralRadius]
        exact iSup₂_le fun μ hμ => le_iSup₂ (f := fun μ _ => (‖μ‖₊ : ENNReal)) μ (hsub hμ)
      have hle : ENNReal.ofReal (C * ‖f z‖) ≤ (‖y‖₊ : ENNReal) := by
        calc ENNReal.ofReal (C * ‖f z‖)
            ≤ spectralRadius ℂ (f z) := hspec (f z)
          _ ≤ spectralRadius ℂ y := hsr
          _ ≤ ‖y‖₊ := spectrum.spectralRadius_le_nnnorm y
      have hmul : C * ‖f z‖ ≤ ‖y‖ := by
        have htr := ENNReal.toReal_mono ENNReal.coe_ne_top hle
        simpa [ENNReal.toReal_ofReal (mul_nonneg hC.le (norm_nonneg _))] using htr
      exact (le_div_iff₀' hC).mpr hmul
    have hf_const : f = fun _ => y := by
      ext z
      have hz := hdiff.apply_eq_apply_of_bounded hbound z 0
      simpa [f, NormedSpace.exp_zero] using hz
    have hderiv1 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • x)) x 0 := by
      simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℂ) x 0
    have hderiv2 : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • (-x))) (-x) 0 := by
      simpa [NormedSpace.exp_zero] using hasDerivAt_exp_smul_const (𝕂 := ℂ) (-x) 0
    have hderivf : HasDerivAt f (x * y - y * x) 0 := by
      have hm := (hderiv1.mul_const y).mul hderiv2
      simpa [f, Pi.mul_def, NormedSpace.exp_zero, sub_eq_add_neg] using hm
    have hderiv0 : HasDerivAt f 0 0 := by
      rw [hf_const]
      exact hasDerivAt_const 0 y
    exact sub_eq_zero.mp (hderivf.unique hderiv0)
  · intro hcomm
    refine ⟨1, one_pos, fun a => ?_⟩
    have : IsStarNormal a := ⟨by simpa [Commute, SemiconjBy] using hcomm (star a) a⟩
    rw [IsStarNormal.spectralRadius_eq_nnnorm a, one_mul]
    simp
