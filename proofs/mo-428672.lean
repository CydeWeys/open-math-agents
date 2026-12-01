import OMAStatements.S_mo_428672

namespace OMA.S_mo_428672.Proof

open MeasureTheory
open scoped Pointwise

theorem solution_aux : type_of% @OMA.S_mo_428672.main := by
  intro d Ω k u hΩ hk_nonneg hk_meas _ hu_meas hk_symm _ hu_compl _ hint
  let S : Set (Fin d → ℝ) := Ω + essSupp k
  have hS_open : IsOpen S := hΩ.add_right
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  let F : (Fin d → ℝ) → (Fin d → ℝ) → ENNReal :=
    fun x y => ENNReal.ofReal (|u y| ^ 2 * k (x - y))
  have hF_meas : Measurable (Function.uncurry F) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    exact ((hu_meas.comp measurable_snd).abs.pow_const 2).mul
      (hk_meas.comp (measurable_fst.sub measurable_snd))
  have hint_swap :
      (∫⁻ y in S, ∫⁻ x in Ω, F x y) = 0 := by
    rw [← lintegral_lintegral_swap hF_meas.aemeasurable]
    exact hint
  let g : (Fin d → ℝ) → ENNReal := fun y => ∫⁻ x in Ω, ENNReal.ofReal (k (x - y))
  have hg_meas : Measurable g := by
    refine Measurable.lintegral_prod_left ?_
    exact ENNReal.continuous_ofReal.measurable.comp
      (hk_meas.comp (measurable_fst.sub measurable_snd))
  have hint_factor : (∫⁻ y in S, ENNReal.ofReal (|u y| ^ 2) * g y) = 0 := by
    have hfun : (fun y => ENNReal.ofReal (|u y| ^ 2) * g y) = (fun y => ∫⁻ x in Ω, F x y) := by
      ext y
      simp only [F, g, ENNReal.ofReal_mul (sq_nonneg _)]
      exact (lintegral_const_mul (ENNReal.ofReal (|u y| ^ 2))
        (ENNReal.continuous_ofReal.measurable.comp
          (hk_meas.comp (measurable_id.sub measurable_const)))).symm
    rw [hfun]
    exact hint_swap
  have h_prod_ae : ∀ᵐ y ∂(volume.restrict S), ENNReal.ofReal (|u y| ^ 2) * g y = 0 := by
    have h_meas_prod : Measurable (fun y => ENNReal.ofReal (|u y| ^ 2) * g y) :=
      (ENNReal.continuous_ofReal.measurable.comp (hu_meas.abs.pow_const 2)).mul hg_meas
    exact (lintegral_eq_zero_iff h_meas_prod).mp hint_factor
  have hg_pos : ∀ y ∈ S, g y ≠ 0 := by
    rintro y ⟨x₀, hx₀, z₀, hz₀, rfl⟩ hy0
    let y : Fin d → ℝ := x₀ + z₀
    let O : Set (Fin d → ℝ) := (fun t => y - t) ⁻¹' Ω
    have hO_open : IsOpen O := hΩ.preimage (continuous_const.sub continuous_id)
    have hz₀_O : z₀ ∈ O := by
      change y - z₀ ∈ Ω
      simpa [y] using hx₀
    let φ : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) := Homeomorph.subLeft y
    have hφ_mp : MeasurePreserving φ volume volume := by
      have h1 : (φ : (Fin d → ℝ) → (Fin d → ℝ)) = Neg.neg ∘ (fun x => x - y) := by
        ext x i
        simp [φ, y]
      rw [h1]
      exact (Measure.measurePreserving_neg volume).comp (measurePreserving_sub_right volume y)
    have hφ_pre : φ ⁻¹' O = Ω := by
      ext x
      simp [O, φ]
    have hg_eq : g y = ∫⁻ t in O, ENNReal.ofReal (k t) := by
      have h_symm : ∀ x, k (x - y) = k (φ x) := fun x => by
        have := hk_symm (x - y)
        simpa [φ] using this
      calc g y = ∫⁻ x in φ ⁻¹' O, ENNReal.ofReal (k (φ x)) := by
            rw [hφ_pre]
            simp only [g, h_symm]
        _ = ∫⁻ t in O, ENNReal.ofReal (k t) :=
            hφ_mp.setLIntegral_comp_preimage_emb φ.measurableEmbedding
              (fun t => ENNReal.ofReal (k t)) O
    have hO_zero : (∫⁻ t in O, ENNReal.ofReal (k t)) = 0 := hg_eq.symm.trans hy0
    have hO_ae : k =ᵐ[volume.restrict O] 0 := by
      have hae := (lintegral_eq_zero_iff (ENNReal.continuous_ofReal.measurable.comp hk_meas)).mp hO_zero
      filter_upwards [hae] with t ht
      have hle : k t ≤ 0 := ENNReal.ofReal_eq_zero.mp ht
      exact le_antisymm hle (hk_nonneg t)
    apply hz₀
    exact Set.mem_sUnion.mpr ⟨O, ⟨hO_open, hO_ae⟩, hz₀_O⟩
  have hu_S : u =ᵐ[volume.restrict S] 0 := by
    change ∀ᵐ y ∂(volume.restrict S), u y = 0
    rw [ae_restrict_iff' hS_meas] at h_prod_ae ⊢
    filter_upwards [h_prod_ae] with y hy hyS
    have h1 := hy hyS
    rcases mul_eq_zero.mp h1 with h | h
    · have hle : |u y| ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp h
      have hsq : |u y| ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact abs_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact absurd h (hg_pos y hyS)
  change ∀ᵐ y ∂volume, u y = 0
  rw [ae_iff]
  have hsub : {y | ¬u y = 0} ⊆ ({y | ¬u y = 0} ∩ S) ∪ ({y | ¬u y = 0} ∩ Sᶜ) := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact Or.inl ⟨hy, hyS⟩
    · exact Or.inr ⟨hy, hyS⟩
  have hS0 : volume ({y | ¬u y = 0} ∩ S) = 0 := by
    rw [← Measure.restrict_apply' hS_meas]
    change ∀ᵐ y ∂(volume.restrict S), u y = 0 at hu_S
    exact ae_iff.mp hu_S
  have hSc0 : volume ({y | ¬u y = 0} ∩ Sᶜ) = 0 := by
    rw [← Measure.restrict_apply' hS_meas.compl]
    change ∀ᵐ y ∂(volume.restrict Sᶜ), u y = 0 at hu_compl
    exact ae_iff.mp hu_compl
  exact measure_mono_null hsub (measure_union_null hS0 hSc0)

end OMA.S_mo_428672.Proof

theorem OMA.solution : type_of% @OMA.S_mo_428672.main :=
  OMA.S_mo_428672.Proof.solution_aux
