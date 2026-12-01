import OMAStatements.S_mo_318814

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_318814.main) := by
  intro hmain
  let Ω := ULift Bool
  let m : MeasurableSpace Ω := ⊤
  let μ : Measure Ω :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (ULift.up true) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (ULift.up false)
  have hμ_univ : μ Set.univ = 1 := by
    simp [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      ENNReal.inv_two_add_inv_two]
  have hProb : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have hFin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  let F : Filtration ℝ≥0 m := ⊥
  let H : Filtration ℝ≥0 m := ⊤
  let X : ℝ≥0 → Ω → ℝ := fun _ ω => if ω.down then 1 else -1
  let Y : ℝ≥0 → Ω → ℝ := fun _ ω => if ω.down then -1 else 1
  have hFH : F ≤ H := fun _ => bot_le
  have hRC : F.IsRightContinuous := by
    refine ⟨fun t => ?_⟩
    rw [Filtration.rightCont_eq]
    exact iInf₂_le_of_le (t + 1) (lt_add_one t) le_rfl
  have hComp : ∀ (t : ℝ≥0) (N : Set Ω),
      μ N = 0 → MeasurableSet[F t] N := by
    intro t N hN
    have hNe : N = ∅ := by
      by_contra hne
      obtain ⟨ω, hω⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hpos : μ {ω} ≠ 0 := by
        have hmω : MeasurableSet ({ω} : Set Ω) := trivial
        rcases ω with ⟨_ | _⟩ <;>
          simp [μ, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hmω]
      have hle : μ {ω} ≤ μ N := measure_mono (Set.singleton_subset_iff.mpr hω)
      rw [hN] at hle
      exact hpos (le_antisymm hle bot_le)
    rw [hNe]
    exact @MeasurableSet.empty _ (F t)
  have hAX : Adapted H X := fun _ _ _ => trivial
  have hAY : Adapted H Y := fun _ _ _ => trivial
  have hmX : OMA.S_mo_318814.momentsExist μ X := by
    intro s T _ k
    refine ⟨Filter.Eventually.of_forall fun ω => ?_, Integrable.of_finite⟩
    simp only [X]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hmY : OMA.S_mo_318814.momentsExist μ Y := by
    intro s T _ k
    refine ⟨Filter.Eventually.of_forall fun ω => ?_, Integrable.of_finite⟩
    simp only [Y]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hint_μ : ∀ f : Ω → ℝ,
      ∫ x, f x ∂μ = (2⁻¹ : ℝ) * f (ULift.up true) + (2⁻¹ : ℝ) * f (ULift.up false) := by
    intro f
    have hf : ∀ a : Ω, Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac a) := fun a => by
      have hfa : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac a) := by
        refine ⟨?_⟩
        simp [Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ]
      exact Integrable.of_finite
    dsimp only [μ]
    rw [integral_add_measure (hf _) (hf _)]
    simp [integral_smul_measure, integral_dirac]
  have hcond : ∀ (s T : ℝ≥0), s ≤ T → ∀ k : ℕ,
      μ[OMA.S_mo_318814.powerIntegral Y s T k | F s] =ᵐ[μ]
      μ[OMA.S_mo_318814.powerIntegral X s T k | F s] := by
    intro s T _ k
    change μ[OMA.S_mo_318814.powerIntegral Y s T k | ⊥] =ᵐ[μ]
      μ[OMA.S_mo_318814.powerIntegral X s T k | ⊥]
    rw [condExp_bot, condExp_bot]
    refine Filter.Eventually.of_forall fun _ => ?_
    rw [hint_μ, hint_μ]
    simp only [OMA.S_mo_318814.powerIntegral, X, Y]
    simp only [setIntegral_const, smul_eq_mul]
    norm_num
    ring
  have heq := hmain Ω μ F H X Y hFH hRC hComp hAX hAY hmX hmY hcond 0
  have hbad : μ {ω | X 0 ω ≠ Y 0 ω} = 0 := ae_iff.mp heq
  have huniv : {ω : Ω | X 0 ω ≠ Y 0 ω} = Set.univ := by
    ext ω
    rcases ω with ⟨_ | _⟩ <;> simp [X, Y] <;> norm_num
  rw [huniv, hμ_univ] at hbad
  exact one_ne_zero hbad
