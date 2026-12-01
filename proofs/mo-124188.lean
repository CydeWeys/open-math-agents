import OMAStatements.S_mo_124188

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124188.main) := by
  intro hmain
  let rad : Bool → ℂ := fun b => if b then 1 else -1
  let μ : Measure Bool :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
  have hμ_one : μ Set.univ = 1 := by
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by positivity) (by simp)]
  have hμ_prob : IsProbabilityMeasure μ := ⟨hμ_one⟩
  let Ω := (ℕ × ℕ) → Bool
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × ℕ => μ)
  let : ∀ _ : ℕ × ℕ, IsProbabilityMeasure μ := fun _ => hμ_prob
  let : IsProbabilityMeasure P := inferInstance
  let X : ℕ × ℕ → Ω → ℂ := fun i ω => rad (ω i)
  have hrad_meas : Measurable rad := measurable_from_top
  have hmeas : ∀ i, Measurable (X i) := fun i => hrad_meas.comp (measurable_pi_apply i)
  have hindep : iIndepFun X P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun (_ : ℕ × ℕ) b => rad b) (fun _ => hrad_meas)
  have hmap : ∀ i, P.map (X i) = μ.map rad := by
    intro i
    change P.map (rad ∘ fun ω : Ω => ω i) = μ.map rad
    rw [← Measure.map_map hrad_meas (measurable_pi_apply i), Measure.infinitePi_map_eval]
  have hident : ∀ i, IdentDistrib (X i) (X (0, 0)) P P := fun i =>
    ⟨(hmeas i).aemeasurable, (hmeas (0, 0)).aemeasurable, (hmap i).trans (hmap (0, 0)).symm⟩
  have hmean : (∫ ω, X (0, 0) ω ∂P) = 0 := by
    have heval : P.map (fun ω : Ω => ω (0, 0)) = μ := Measure.infinitePi_map_eval _ (0, 0)
    calc
      (∫ ω, X (0, 0) ω ∂P) = ∫ b, rad b ∂(P.map (fun ω : Ω => ω (0, 0))) := by
        rw [integral_map (measurable_pi_apply (0, 0)).aemeasurable hrad_meas.aestronglyMeasurable]
      _ = ∫ b, rad b ∂μ := by rw [heval]
      _ = 0 := by
        let : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac true) := ⟨by simp⟩
        let : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false) := ⟨by simp⟩
        have hint1 : Integrable rad ((2 : ℝ≥0∞)⁻¹ • Measure.dirac true) :=
          Integrable.of_finite
        have hint2 : Integrable rad ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false) :=
          Integrable.of_finite
        rw [integral_add_measure hint1 hint2,
          integral_smul_measure _ (2 : ℝ≥0∞)⁻¹,
          integral_smul_measure _ (2 : ℝ≥0∞)⁻¹,
          integral_dirac, integral_dirac]
        simp [rad]
  have hvar : (∫ ω, ‖X (0, 0) ω‖ ^ 2 ∂P) = 1 := by
    have h1 : ∀ ω, ‖X (0, 0) ω‖ ^ 2 = (1 : ℝ) := by
      intro ω
      dsimp [X, rad]
      split_ifs <;> simp
    simp [h1]
  let mat : (p : Σ n : ℕ, (Fin n → Fin n → Bool)) → Matrix (Fin p.1) (Fin p.1) ℂ :=
    fun p i j => rad (p.2 i j) / (Real.sqrt (p.1 : ℝ) : ℂ)
  let E : Set ℂ := ⋃ p : Σ n : ℕ, (Fin n → Fin n → Bool), {z : ℂ | z ∈ (mat p).charpoly.roots}
  have hE_count : E.Countable := by
    refine Set.countable_iUnion fun p => ?_
    exact (mat p).charpoly.roots.finite_toSet.countable
  have hE_zero : (volume : Measure ℂ) E = 0 := hE_count.measure_zero volume
  obtain ⟨U, hEU, hU_open, hU_lt⟩ :=
    Set.exists_isOpen_lt_of_lt E (1 : ℝ≥0∞) (by rw [hE_zero]; exact zero_lt_one)
  let F : Set ℂ := Uᶜ
  have hF_closed : IsClosed F := hU_open.isClosed_compl
  have hspec := hmain Ω P X hmeas hindep hident hmean hvar F hF_closed
  obtain ⟨ω, hω⟩ := hspec.exists
  have hzero : (fun n => OMA.S_mo_124188.spectralMass X n ω F) = fun _ => (0 : ℝ) := by
    ext n
    unfold OMA.S_mo_124188.spectralMass
    dsimp only
    classical
    let p : Σ m : ℕ, (Fin m → Fin m → Bool) := ⟨n, fun i j => ω (i.val, j.val)⟩
    let A : Matrix (Fin n) (Fin n) ℂ :=
      fun i j => X (i.val, j.val) ω / (Real.sqrt (n : ℝ) : ℂ)
    have hfilt : (A.charpoly.roots.filter (fun z => z ∈ F)) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro z hz
      have hzE : z ∈ E := Set.mem_iUnion.mpr ⟨p, hz⟩
      exact fun hzF => hzF (hEU hzE)
    have hcard : ((A.charpoly.roots.filter (fun z => z ∈ F)).card : ℝ) / (n : ℝ) = 0 := by
      rw [hfilt, Multiset.card_zero, Nat.cast_zero, zero_div]
    convert hcard
  rw [hzero] at hω
  have hlim0 : (volume (F ∩ Metric.closedBall (0 : ℂ) 1)).toReal / Real.pi = 0 :=
    tendsto_nhds_unique hω tendsto_const_nhds
  have hB : (volume : Measure ℂ) (Metric.closedBall (0 : ℂ) 1) = NNReal.pi := by
    rw [Complex.volume_closedBall]
    simp
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ (F ∩ Metric.closedBall (0 : ℂ) 1) ∪ U := by
    intro z hz
    by_cases hzU : z ∈ U
    · exact Or.inr hzU
    · exact Or.inl ⟨hzU, hz⟩
  have hineq : (NNReal.pi : ℝ≥0∞) ≤ volume (F ∩ Metric.closedBall (0 : ℂ) 1) + volume U := by
    rw [← hB]
    exact (measure_mono hsub).trans (measure_union_le _ _)
  have hpos : (0 : ℝ≥0∞) < volume (F ∩ Metric.closedBall (0 : ℂ) 1) := by
    by_contra hle
    have h0 : volume (F ∩ Metric.closedBall (0 : ℂ) 1) = 0 := le_antisymm (not_lt.mp hle) bot_le
    rw [h0, zero_add] at hineq
    have hpi1 : (1 : ℝ≥0∞) < NNReal.pi := by
      have : (1 : ℝ≥0) < NNReal.pi := by
        rw [← NNReal.coe_lt_coe]
        simpa using lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) Real.two_le_pi
      exact ENNReal.coe_lt_coe.mpr this
    exact (hU_lt.trans hpi1).not_ge hineq
  have hfin : volume (F ∩ Metric.closedBall (0 : ℂ) 1) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    rw [hB]
    exact ENNReal.coe_ne_top
  have htoReal_pos : 0 < (volume (F ∩ Metric.closedBall (0 : ℂ) 1)).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin
  have hdiv_pos : 0 < (volume (F ∩ Metric.closedBall (0 : ℂ) 1)).toReal / Real.pi :=
    div_pos htoReal_pos Real.pi_pos
  linarith
