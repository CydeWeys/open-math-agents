import OMAStatements.S_mo_441448

open MeasureTheory ProbabilityTheory Filter Topology

namespace OMA.S_mo_441448

universe u

private lemma condDistrib_ae_eq_rnDeriv
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (C : Set ℝ) (hC : MeasurableSet C) :
    (fun x : ℝ => condDistrib Y X P x C) =ᵐ[P.map X]
      Measure.rnDeriv ((P.restrict (Y ⁻¹' C)).map X) (P.map X) := by
  let μ := P.map X
  let ρ := (P.restrict (Y ⁻¹' C)).map X
  have hρ_le : ρ ≤ μ := Measure.le_intro fun A hA _ => by
    rw [Measure.map_apply hX hA, Measure.map_apply hX hA, Measure.restrict_apply (hX hA)]
    exact measure_mono Set.inter_subset_left
  have hρμ : ρ ≪ μ := fun s hs => le_antisymm (hs ▸ hρ_le s) bot_le
  have hwd : μ.withDensity (Measure.rnDeriv ρ μ) = ρ :=
    Measure.withDensity_rnDeriv_eq ρ μ hρμ
  have hmeas_cd : Measurable (fun x : ℝ => condDistrib Y X P x C) :=
    (condDistrib Y X P).measurable_coe hC
  have hwd_cd : μ.withDensity (fun x : ℝ => condDistrib Y X P x C) = ρ := by
    ext A hA
    rw [withDensity_apply _ hA]
    have hmap : Measure.map X (P.restrict (X ⁻¹' A)) = μ.restrict A := by
      ext B hB
      rw [Measure.restrict_apply hB, Measure.map_apply hX hB,
        Measure.map_apply hX (hB.inter hA),
        Measure.restrict_apply (hX hB), Set.preimage_inter]
    rw [← hmap, lintegral_map hmeas_cd hX, Measure.map_apply hX hA,
      Measure.restrict_apply (hX hA)]
    have hLHS_ne : ∫⁻ ω in X ⁻¹' A, condDistrib Y X P (X ω) C ∂P ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_)
      have hle : ∀ ω, condDistrib Y X P (X ω) C ≤ 1 := fun ω => prob_le_one
      exact lt_of_le_of_lt (lintegral_mono hle) (by simp)
    have hRHS_ne : P (X ⁻¹' A ∩ Y ⁻¹' C) ≠ ⊤ := measure_ne_top P _
    rw [← ENNReal.ofReal_toReal hLHS_ne, ← ENNReal.ofReal_toReal hRHS_ne]
    congr 1
    have hint1 : ∫ ω in X ⁻¹' A, (condDistrib Y X P (X ω) C).toReal ∂P =
        (∫⁻ ω in X ⁻¹' A, condDistrib Y X P (X ω) C ∂P).toReal := by
      have hle : ∀ ω, condDistrib Y X P (X ω) C < ⊤ := fun ω => measure_lt_top _ _
      exact integral_toReal (μ := P.restrict (X ⁻¹' A)) (hmeas_cd.comp hX).aemeasurable
        (ae_of_all _ hle)
    have hcd_eq := condDistrib_ae_eq_condExp (μ := P) hX hY hC
    have hint2 : ∫ ω in X ⁻¹' A, (condDistrib Y X P (X ω) C).toReal ∂P =
        ∫ ω in X ⁻¹' A, (P[(Y ⁻¹' C).indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap X inferInstance]) ω ∂P :=
      setIntegral_congr_ae (hX hA) (hcd_eq.mono fun ω hω _ => hω)
    have hint3 : ∫ ω in X ⁻¹' A, (P[(Y ⁻¹' C).indicator (fun _ => (1 : ℝ)) |
          MeasurableSpace.comap X inferInstance]) ω ∂P =
        ∫ ω in X ⁻¹' A, (Y ⁻¹' C).indicator (fun _ => (1 : ℝ)) ω ∂P := by
      exact setIntegral_condExp hX.comap_le ((integrable_const (1 : ℝ)).indicator (hY hC))
        ⟨A, hA, rfl⟩
    have hint4 : ∫ ω in X ⁻¹' A, (Y ⁻¹' C).indicator (fun _ => (1 : ℝ)) ω ∂P =
        (P (X ⁻¹' A ∩ Y ⁻¹' C)).toReal := by
      rw [setIntegral_indicator (hY hC), integral_const, smul_eq_mul, mul_one,
        measureReal_def, Measure.restrict_apply_univ]
    rw [← hint1, hint2, hint3, hint4]
  rw [← hwd] at hwd_cd
  exact (withDensity_eq_iff_of_sigmaFinite hmeas_cd.aemeasurable
    (Measure.measurable_rnDeriv ρ μ).aemeasurable).mp hwd_cd

private lemma ae_measure_ball_pos (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → 0 < μ (Metric.ball x r) := by
  let U : ℚ × ℕ → Set ℝ := fun p => Metric.ball (p.1 : ℝ) (1 / ((p.2 : ℝ) + 1))
  let N : Set ℝ := ⋃ p : ℚ × ℕ, if μ (U p) = 0 then U p else ∅
  have hN : μ N = 0 := by
    refine measure_iUnion_null fun p => ?_
    split_ifs with hp
    · exact hp
    · simp
  filter_upwards [compl_mem_ae_iff.mpr hN] with x hx
  intro r hr
  have hx' : ∀ p : ℚ × ℕ, x ∈ U p → μ (U p) ≠ 0 := by
    intro p hxp hp0
    apply hx
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    rw [if_pos hp0]
    exact hxp
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < r / 2)
  have hpos : 0 < (1 : ℝ) / (2 * ((n : ℝ) + 1)) := by positivity
  have hhalf : (1 : ℝ) / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - 1 / (2 * ((n : ℝ) + 1)) < x + 1 / (2 * ((n : ℝ) + 1)) by linarith)
  have hxq : x ∈ U (q, n) := by
    dsimp [U]
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hsub : U (q, n) ⊆ Metric.ball x r := by
    intro y hy
    dsimp [U] at hy
    rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
    have hxq' : |x - q| < 1 / ((n : ℝ) + 1) := by
      rw [abs_lt]; constructor <;> linarith
    have htri : |y - x| ≤ |y - q| + |x - q| := by
      calc |y - x| = |(y - q) - (x - q)| := by ring_nf
      _ ≤ |y - q| + |x - q| := abs_sub _ _
    linarith
  have hpos_U : 0 < μ (U (q, n)) := pos_iff_ne_zero.mpr (hx' (q, n) hxq)
  exact lt_of_lt_of_le hpos_U (measure_mono hsub)

lemma main_proof :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ),
      Measurable X → Measurable Y → ∀ C : Set ℝ, MeasurableSet C →
        ∀ᵐ x ∂(P.map X),
          Tendsto
            (fun ε : ℝ => P.real ({ω | Y ω ∈ C} ∩ {ω | X ω ∈ Metric.ball x ε}) /
              P.real {ω | X ω ∈ Metric.ball x ε})
            (𝓝[>] 0) (𝓝 (condDistrib Y X P x C).toReal) := by
  intro Ω _ P _ X Y hX hY C hC
  let μ := P.map X
  let ρ := (P.restrict (Y ⁻¹' C)).map X
  have h_rn := Besicovitch.ae_tendsto_rnDeriv ρ μ
  have h_cd := condDistrib_ae_eq_rnDeriv Ω P X Y hX hY C hC
  have h_pos := ae_measure_ball_pos μ
  filter_upwards [h_rn, h_cd, h_pos] with x h_rn_x h_cd_x h_pos_x
  rw [← h_cd_x] at h_rn_x
  set L : ℝ := (condDistrib Y X P x C).toReal
  have hL_ne_top : condDistrib Y X P x C ≠ ⊤ := measure_ne_top _ _
  have h_real_cb : Tendsto (fun t : ℝ => ρ.real (Metric.closedBall x t) / μ.real (Metric.closedBall x t))
      (𝓝[>] 0) (𝓝 L) := by
    have h1 := (ENNReal.tendsto_toReal hL_ne_top).comp h_rn_x
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp [Function.comp]
    rw [ENNReal.toReal_div, measureReal_def, measureReal_def]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  rw [Metric.tendsto_nhdsWithin_nhds] at h_real_cb
  rcases h_real_cb (η / 2) (by linarith) with ⟨δ, hδ_pos, hδ⟩
  refine ⟨δ, hδ_pos, fun r hr_mem hr_dist => ?_⟩
  have hr_pos : 0 < r := hr_mem
  have hr_lt : r < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
    exact hr_dist
  let t : ℕ → ℝ := fun k => r * (1 - 1 / ((k : ℝ) + 2))
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k => by
    have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    exact mul_pos hr_pos (sub_pos.mpr h1)
  have ht_lt : ∀ k : ℕ, t k < r := fun k => by
    have h1 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    nlinarith
  have ht_mono : Monotone t := fun k l hkl => by
    dsimp [t]
    gcongr
  have hUnion : (⋃ k : ℕ, Metric.closedBall x (t k)) = Metric.ball x r := by
    ext y
    simp only [Set.mem_iUnion, Metric.mem_closedBall, Metric.mem_ball]
    constructor
    · rintro ⟨k, hk⟩
      exact lt_of_le_of_lt hk (ht_lt k)
    · intro hy
      have hpos_gap : 0 < 1 - dist y x / r := by
        rw [sub_pos, div_lt_one hr_pos]
        exact hy
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos_gap
      refine ⟨k, ?_⟩
      have hk' : 1 / ((k : ℝ) + 2) < 1 - dist y x / r := by
        refine lt_of_le_of_lt ?_ hk
        gcongr
        linarith
      have hdiv : dist y x / r ≤ 1 - 1 / ((k : ℝ) + 2) := by linarith
      calc dist y x = (dist y x / r) * r := by field_simp [hr_pos.ne']
      _ ≤ (1 - 1 / ((k : ℝ) + 2)) * r := mul_le_mul_of_nonneg_right hdiv hr_pos.le
      _ = t k := by ring
  have h_ball_eq_ρ : ρ.real (Metric.ball x r) =
      P.real ({ω | Y ω ∈ C} ∩ {ω | X ω ∈ Metric.ball x r}) := by
    rw [measureReal_def, measureReal_def]
    congr 1
    rw [Measure.map_apply hX measurableSet_ball, Measure.restrict_apply (hX measurableSet_ball),
      Set.inter_comm (X ⁻¹' Metric.ball x r) (Y ⁻¹' C)]
    rfl
  have h_ball_eq_μ : μ.real (Metric.ball x r) = P.real {ω | X ω ∈ Metric.ball x r} := by
    rw [measureReal_def, measureReal_def]
    congr 1
    rw [Measure.map_apply hX measurableSet_ball]
    rfl
  rw [← h_ball_eq_ρ, ← h_ball_eq_μ]
  have hμ_pos : 0 < μ.real (Metric.ball x r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (h_pos_x r hr_pos).ne' (measure_ne_top μ _)
  have hρ_tend : Tendsto (fun k : ℕ => ρ.real (Metric.closedBall x (t k))) atTop
      (𝓝 (ρ.real (Metric.ball x r))) := by
    have htend := tendsto_measure_iUnion_atTop (μ := ρ) (s := fun k => Metric.closedBall x (t k))
      (fun _ _ h => Metric.closedBall_subset_closedBall (ht_mono h))
    rw [hUnion] at htend
    simp_rw [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp htend
  have hμ_tend : Tendsto (fun k : ℕ => μ.real (Metric.closedBall x (t k))) atTop
      (𝓝 (μ.real (Metric.ball x r))) := by
    have htend := tendsto_measure_iUnion_atTop (μ := μ) (s := fun k => Metric.closedBall x (t k))
      (fun _ _ h => Metric.closedBall_subset_closedBall (ht_mono h))
    rw [hUnion] at htend
    simp_rw [measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend
  have h_ineq : ∀ k : ℕ,
      (L - η / 2) * μ.real (Metric.closedBall x (t k)) ≤ ρ.real (Metric.closedBall x (t k)) ∧
      ρ.real (Metric.closedBall x (t k)) ≤ (L + η / 2) * μ.real (Metric.closedBall x (t k)) := by
    intro k
    have htk_mem : t k ∈ Set.Ioi (0 : ℝ) := ht_pos k
    have htk_dist : dist (t k) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos k)]
      exact lt_trans (ht_lt k) hr_lt
    have hratio := hδ htk_mem htk_dist
    rw [Real.dist_eq, abs_lt] at hratio
    have hμk_pos : 0 < μ.real (Metric.closedBall x (t k)) := by
      rw [measureReal_def]
      refine ENNReal.toReal_pos ?_ (measure_ne_top μ _)
      exact (lt_of_lt_of_le (h_pos_x (t k) (ht_pos k)) (measure_mono Metric.ball_subset_closedBall)).ne'
    constructor
    · have := mul_le_mul_of_nonneg_right hratio.1.le hμk_pos.le
      rw [sub_mul, div_mul_cancel₀ _ hμk_pos.ne'] at this
      linarith
    · have := mul_le_mul_of_nonneg_right hratio.2.le hμk_pos.le
      rw [sub_mul, div_mul_cancel₀ _ hμk_pos.ne'] at this
      linarith
  have h_lim_lo : (L - η / 2) * μ.real (Metric.ball x r) ≤ ρ.real (Metric.ball x r) :=
    le_of_tendsto_of_tendsto (hμ_tend.const_mul (L - η / 2)) hρ_tend
      (Eventually.of_forall fun k => (h_ineq k).1)
  have h_lim_hi : ρ.real (Metric.ball x r) ≤ (L + η / 2) * μ.real (Metric.ball x r) :=
    le_of_tendsto_of_tendsto hρ_tend (hμ_tend.const_mul (L + η / 2))
      (Eventually.of_forall fun k => (h_ineq k).2)
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := div_le_div_of_nonneg_right h_lim_lo hμ_pos.le
    rw [mul_div_cancel_right₀ _ hμ_pos.ne'] at this
    linarith
  · have := div_le_div_of_nonneg_right h_lim_hi hμ_pos.le
    rw [mul_div_cancel_right₀ _ hμ_pos.ne'] at this
    linarith

end OMA.S_mo_441448

theorem OMA.solution : type_of% @OMA.S_mo_441448.main :=
  OMA.S_mo_441448.main_proof
