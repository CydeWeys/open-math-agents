import OMAStatements.S_mo_268954

open MeasureTheory Filter Metric Set
open scoped Topology Interval

theorem OMA.solution : type_of% @OMA.S_mo_268954.main := by
  intro m hm D hDopen _ P hPD φ hφ
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hDopen P hPD
  set δ' := δ / 2
  have hδ'pos : 0 < δ' := half_pos hδpos
  have hclosed : Metric.closedBall P δ' ⊆ D :=
    (Metric.closedBall_subset_ball (half_lt_self hδpos)).trans hδsub
  have hcontD : ContinuousOn φ D := contDiffOn_zero.mp (hφ 0)
  have hcontCB : ContinuousOn φ (Metric.closedBall P δ') := hcontD.mono hclosed
  obtain ⟨M, hM⟩ := (isCompact_closedBall P δ').exists_bound_of_continuousOn hcontCB
  set M₀ := max M 0
  have hM_bound : ∀ x ∈ Metric.closedBall P δ', ‖φ x‖ ≤ M₀ := fun x hx =>
    (hM x hx).trans (le_max_left M 0)
  have hmem_cb : ∀ r ∈ Set.Icc (0 : ℝ) δ',
      ∀ β : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        P + r • (β : EuclideanSpace ℝ (Fin m)) ∈ Metric.closedBall P δ' := by
    intro r hr β
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.1,
      mem_sphere_zero_iff_norm.mp β.2, mul_one]
    exact hr.2
  let μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere
  set K := |1 / OMA.S_mo_268954.omega m| * (M₀ * μ.real Set.univ)
  have hK_nonneg : 0 ≤ K := by positivity
  have hQ_bound : ∀ r ∈ Set.Icc (0 : ℝ) δ', |OMA.S_mo_268954.Q φ P r| ≤ K := by
    intro r hr
    unfold OMA.S_mo_268954.Q
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le_const ?_
    exact Filter.Eventually.of_forall fun β => hM_bound _ (hmem_cb r hr β)
  have hQ_cont : ContinuousOn (OMA.S_mo_268954.Q φ P) (Set.Icc (0 : ℝ) δ') := by
    intro r hr
    unfold OMA.S_mo_268954.Q
    refine ContinuousWithinAt.mul continuousWithinAt_const ?_
    refine MeasureTheory.tendsto_integral_filter_of_norm_le_const ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with r' hr'
      have hcont_sphere : Continuous (fun β : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 =>
          φ (P + r' • (β : EuclideanSpace ℝ (Fin m)))) := by
        refine hcontCB.comp_continuous ?_ (fun β => hmem_cb r' hr' β)
        exact continuous_const.add
          ((continuous_const : Continuous fun _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 =>
            r').smul continuous_subtype_val)
      exact hcont_sphere.aestronglyMeasurable
    · refine ⟨M₀, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r' hr'
      exact Filter.Eventually.of_forall fun β => hM_bound _ (hmem_cb r' hr' β)
    · refine Filter.Eventually.of_forall fun β => ?_
      have hPt : P + r • (β : EuclideanSpace ℝ (Fin m)) ∈ D := hclosed (hmem_cb r hr β)
      have hcontAt : ContinuousAt φ (P + r • (β : EuclideanSpace ℝ (Fin m))) :=
        hcontD.continuousAt (hDopen.mem_nhds hPt)
      refine hcontAt.tendsto.comp ?_
      refine (Continuous.tendsto' ?_ r _ rfl).mono_left nhdsWithin_le_nhds
      exact continuous_const.add (continuous_id.smul continuous_const)
  set C := (1 / ((m - 2).factorial : ℝ)) * K
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ'pos] with t ht
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ δ' := ht.2.le
  set p : ℝ := ((m : ℝ) - 3) / 2
  have hp : -1 < p := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [p]
    linarith
  have hfac : ∀ r ∈ Set.Ioc (0 : ℝ) t,
      (t ^ 2 - r ^ 2) ^ p = (t - r) ^ p * (t + r) ^ p := by
    intro r hr
    have hsq : t ^ 2 - r ^ 2 = (t - r) * (t + r) := by ring
    rw [hsq]
    exact Real.mul_rpow (sub_nonneg.mpr hr.2) (by linarith [hr.1, ht_pos])
  have hint_sub : IntervalIntegrable (fun r => (t - r) ^ p) volume 0 t := by
    have h := (intervalIntegral.intervalIntegrable_rpow' hp :
      IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 t).comp_sub_left t
    simpa only [sub_zero, sub_self] using h.symm
  have hcont_tr : ContinuousOn (fun r : ℝ => (t + r) ^ p * r) [[0, t]] := by
    refine ContinuousOn.mul ?_ continuousOn_id
    refine (continuousOn_const.add continuousOn_id).rpow_const ?_
    intro r hr
    rw [uIcc_of_le ht_pos.le] at hr
    dsimp
    exact Or.inl (by linarith [hr.1, ht_pos])
  have huIcc_sub : [[0, t]] ⊆ Set.Icc (0 : ℝ) δ' := by
    rw [uIcc_of_le ht_pos.le]
    exact Icc_subset_Icc_right ht_le
  have hcont_trQ :
      ContinuousOn (fun r : ℝ => (t + r) ^ p * r * OMA.S_mo_268954.Q φ P r) [[0, t]] :=
    hcont_tr.mul (hQ_cont.mono huIcc_sub)
  have hint_g : IntervalIntegrable (fun r => (t ^ 2 - r ^ 2) ^ p * r) volume 0 t := by
    refine (hint_sub.mul_continuousOn hcont_tr).congr_ae ?_
    rw [uIoc_of_le ht_pos.le]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
    dsimp only
    rw [hfac r hr, mul_assoc]
  have hint_f :
      IntervalIntegrable (fun r => (t ^ 2 - r ^ 2) ^ p * r * OMA.S_mo_268954.Q φ P r) volume 0 t := by
    refine (hint_sub.mul_continuousOn hcont_trQ).congr_ae ?_
    rw [uIoc_of_le ht_pos.le]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
    dsimp only
    rw [hfac r hr]
    ring
  have hg_nonneg : ∀ r ∈ Set.Icc (0 : ℝ) t, 0 ≤ (t ^ 2 - r ^ 2) ^ p * r := by
    intro r hr
    have hsq_nonneg : 0 ≤ t ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    exact mul_nonneg (Real.rpow_nonneg hsq_nonneg p) hr.1
  have hf_bound : ∀ r ∈ Set.Icc (0 : ℝ) t,
      ‖(t ^ 2 - r ^ 2) ^ p * r * OMA.S_mo_268954.Q φ P r‖ ≤ K * ((t ^ 2 - r ^ 2) ^ p * r) := by
    intro r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg r hr), mul_comm]
    exact mul_le_mul_of_nonneg_right (hQ_bound r ⟨hr.1, hr.2.trans ht_le⟩) (hg_nonneg r hr)
  have hint_bound :
      ‖∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ p * r * OMA.S_mo_268954.Q φ P r‖ ≤
        K * ‖∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ p * r‖ := by
    calc
      ‖∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ p * r * OMA.S_mo_268954.Q φ P r‖
        ≤ ∫ r in (0 : ℝ)..t, ‖(t ^ 2 - r ^ 2) ^ p * r * OMA.S_mo_268954.Q φ P r‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht_pos.le
      _ ≤ ∫ r in (0 : ℝ)..t, K * ((t ^ 2 - r ^ 2) ^ p * r) :=
          intervalIntegral.integral_mono_on ht_pos.le hint_f.norm (hint_g.const_mul K) hf_bound
      _ = K * ∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ p * r :=
          intervalIntegral.integral_const_mul K _
      _ ≤ K * ‖∫ r in (0 : ℝ)..t, (t ^ 2 - r ^ 2) ^ p * r‖ :=
          mul_le_mul_of_nonneg_left (Real.le_norm_self _) hK_nonneg
  unfold OMA.S_mo_268954.v
  rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hint_bound (by positivity)
