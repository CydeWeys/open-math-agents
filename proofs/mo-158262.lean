import OMAStatements.S_mo_158262

open OMA.S_mo_158262 MeasureTheory ProbabilityTheory

private lemma measurable_proj (t : ℝ) : Measurable (proj t) :=
  Measurable.of_comap_le
    (le_iSup (fun s : ℝ => MeasurableSpace.comap (proj s) inferInstance) t)

private lemma gaussianReal_one_null {S : Set ℝ} (hS : volume S = 0) :
    gaussianReal 0 1 S = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact withDensity_absolutelyContinuous volume (gaussianPDF 0 1) hS

theorem OMA.solution : type_of% @OMA.S_mo_158262.main := by
  intro P hP
  have : IsProbabilityMeasure P := hP.1
  let hW := hP.2.1
  let A₁ : Set WienerPath := proj 1 ⁻¹' Set.range ((↑) : ℚ → ℝ)
  let A₂ : Set WienerPath := (fun η => proj 2 η - 2 * proj 1 η) ⁻¹' {0}
  refine ⟨A₁ ∪ A₂, ?_, ?_, ?_⟩
  · have hA₁ : MeasurableSet A₁ :=
      (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet.preimage (measurable_proj 1)
    have hA₂ : MeasurableSet A₂ :=
      (MeasurableSet.singleton (0 : ℝ)).preimage
        ((measurable_proj 2).sub ((measurable_proj 1).const_mul 2))
    exact hA₁.union hA₂
  · have hmap1 : P.map (proj 1) = gaussianReal 0 1 := by
      have h := hW.2.1 0 1 le_rfl (by norm_num)
      have heq : (fun ω : WienerPath => proj 1 ω - proj 0 ω) = proj 1 := by
        funext ω
        simp [proj, ω.map_zero]
      rw [heq] at h
      rw [h]
      congr 1
      apply NNReal.eq
      change (1 : ℝ) - 0 = 1
      norm_num
    have hmap21 : P.map (fun ω => proj 2 ω - proj 1 ω) = gaussianReal 0 1 := by
      have h := hW.2.1 1 2 (by norm_num) (by norm_num)
      rw [h]
      congr 1
      apply NNReal.eq
      change (2 : ℝ) - 1 = 1
      norm_num
    have hnull1 : P A₁ = 0 := by
      have hm : MeasurableSet (Set.range ((↑) : ℚ → ℝ)) :=
        (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet
      rw [show P A₁ = P.map (proj 1) (Set.range ((↑) : ℚ → ℝ)) from
        (Measure.map_apply (measurable_proj 1) hm).symm, hmap1]
      exact gaussianReal_one_null ((Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume)
    have hnull2 : P A₂ = 0 := by
      let t : Fin 3 → ℝ := ![0, 1, 2]
      have ht0 : 0 ≤ t 0 := by simp [t]
      have ht_mono : Monotone t := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [t]
      have hind := (hW.2.2 2 t ht0 ht_mono).indepFun (show (0 : Fin 2) ≠ 1 by decide)
      have hX_eq : (fun ω : WienerPath => proj (t (0 : Fin 2).succ) ω - proj (t (0 : Fin 2).castSucc) ω) =
          proj 1 := by
        funext ω
        simp [t, proj, ω.map_zero]
      have hY_eq : (fun ω : WienerPath => proj (t (1 : Fin 2).succ) ω - proj (t (1 : Fin 2).castSucc) ω) =
          fun ω => proj 2 ω - proj 1 ω := by
        funext ω
        simp [t]
      rw [hX_eq, hY_eq] at hind
      have hX_meas : Measurable (proj 1) := measurable_proj 1
      have hY_meas : Measurable (fun ω => proj 2 ω - proj 1 ω) :=
        (measurable_proj 2).sub (measurable_proj 1)
      have hprod : P.map (fun ω => (proj 1 ω, proj 2 ω - proj 1 ω)) =
          (gaussianReal 0 1).prod (gaussianReal 0 1) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable).mp hind,
          hmap1, hmap21]
      let D : Set (ℝ × ℝ) := {p | p.2 = p.1}
      have hD_meas : MeasurableSet D := (isClosed_eq continuous_snd continuous_fst).measurableSet
      have hA2_eq : A₂ = (fun ω => (proj 1 ω, proj 2 ω - proj 1 ω)) ⁻¹' D := by
        ext ω
        simp [A₂, D]
        constructor <;> intro h <;> linarith
      rw [hA2_eq, ← Measure.map_apply (hX_meas.prodMk hY_meas) hD_meas, hprod,
        Measure.prod_apply hD_meas]
      have hslice : ∀ x : ℝ, gaussianReal 0 1 (Prod.mk x ⁻¹' D) = 0 := by
        intro x
        have hs : Prod.mk x ⁻¹' D = {x} := by
          ext y
          simp [D]
        rw [hs]
        exact gaussianReal_one_null (measure_singleton x)
      simp [hslice]
    exact measure_union_null hnull1 hnull2
  · rw [Set.eq_univ_iff_forall]
    intro ω n
    let f : ℝ → ℝ := fun t => ω.toFun (t + 1) - ω.toFun t
    have hf : Continuous f :=
      (ω.toFun.continuous.comp (continuous_id.add continuous_const)).sub ω.toFun.continuous
    by_cases h : f (n : ℝ) = f ((n : ℝ) + 1)
    · refine ⟨(n : ℝ), le_rfl, Or.inr ?_⟩
      show proj 2 (shift (n : ℝ) ω) - 2 * proj 1 (shift (n : ℝ) ω) = 0
      simp only [proj, shift, ContinuousMap.coe_mk]
      have h1 : (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 := by ring
      have h2 : (2 : ℝ) + (n : ℝ) = (n : ℝ) + 1 + 1 := by ring
      rw [h1, h2]
      dsimp only [f] at h
      linarith
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
          hf.continuousOn ⟨hq1.le, hq2.le⟩
        refine ⟨t, ht.1, Or.inl ?_⟩
        refine ⟨q, ?_⟩
        show (q : ℝ) = proj 1 (shift t ω)
        simp only [proj, shift, ContinuousMap.coe_mk]
        rw [add_comm (1 : ℝ) t]
        exact hft.symm
      · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hgt
        obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
          hf.continuousOn ⟨hq1.le, hq2.le⟩
        refine ⟨t, ht.1, Or.inl ?_⟩
        refine ⟨q, ?_⟩
        show (q : ℝ) = proj 1 (shift t ω)
        simp only [proj, shift, ContinuousMap.coe_mk]
        rw [add_comm (1 : ℝ) t]
        exact hft.symm
