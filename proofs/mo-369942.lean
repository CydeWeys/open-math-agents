import OMAStatements.S_mo_369942

open OMA.S_mo_369942 MeasureTheory Topology

private lemma holder_extension {n : ℕ} {U E : Set (EuclideanSpace ℝ (Fin n))} {α M C' : ℝ}
    (hα0 : 0 < α) (hC' : 0 ≤ C') (hU_sub : U ⊆ closure E)
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (hM : ∀ x ∈ E, |u x| ≤ M)
    (hH : ∀ x ∈ E, ∀ y ∈ E, |u x - u y| ≤ C' * ‖x - y‖ ^ α) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ x ∈ U, |v x| ≤ M) ∧
      (∀ x ∈ U, ∀ y ∈ U, |v x - v y| ≤ C' * ‖x - y‖ ^ α) ∧
      (∀ x ∈ E, x ∈ U → u x = v x) := by
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Filter.limUnder (nhdsWithin x E) u
  have h_tendsto_v : ∀ x ∈ U, Filter.Tendsto u (nhdsWithin x E) (𝓝 (v x)) := by
    intro x hx
    have h_ne : (nhdsWithin x E).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_sub hx)
    have h_cauchy : Cauchy ((nhdsWithin x E).map u) := by
      rw [Metric.cauchy_iff]
      refine ⟨h_ne.map u, fun ε hε => ?_⟩
      have h_cont0 : ContinuousAt (fun t : ℝ => C' * (2 * t) ^ α) 0 :=
        continuousAt_const.mul ((Real.continuous_rpow_const hα0.le).comp
          (continuous_const.mul continuous_id)).continuousAt
      have h_ev0 : ∀ᶠ t in 𝓝 (0 : ℝ), C' * (2 * t) ^ α < ε :=
        h_cont0.tendsto.eventually (by simpa [Real.zero_rpow hα0.ne'] using gt_mem_nhds hε)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp h_ev0
      have h_half : C' * (2 * (δ / 2)) ^ α < ε := by
        apply hδ
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ0)]
        linarith
      refine ⟨u '' (E ∩ Metric.ball x (δ / 2)), ?_, ?_⟩
      · exact Filter.image_mem_map (inter_mem_nhdsWithin E (Metric.ball_mem_nhds x (half_pos hδ0)))
      · rintro _ ⟨a, ⟨haE, ha_ball⟩, rfl⟩ _ ⟨b, ⟨hbE, hb_ball⟩, rfl⟩
        rw [Real.dist_eq]
        have hab : ‖a - b‖ < 2 * (δ / 2) := by
          calc ‖a - b‖ = ‖(a - x) + (x - b)‖ := by abel_nf
            _ ≤ ‖a - x‖ + ‖x - b‖ := norm_add_le _ _
            _ = dist a x + dist b x := by simp [dist_eq_norm, norm_sub_rev]
            _ < δ / 2 + δ / 2 := add_lt_add ha_ball hb_ball
            _ = 2 * (δ / 2) := by ring
        calc |u a - u b| ≤ C' * ‖a - b‖ ^ α := hH a haE b hbE
          _ ≤ C' * (2 * (δ / 2)) ^ α := by gcongr
          _ < ε := h_half
    exact tendsto_nhds_limUnder (CompleteSpace.complete h_cauchy)
  refine ⟨v, ?_, ?_, ?_⟩
  · intro x hx
    have : (nhdsWithin x E).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_sub hx)
    have h_abs : Filter.Tendsto (fun y => |u y|) (nhdsWithin x E) (𝓝 |v x|) :=
      continuous_abs.continuousAt.tendsto.comp (h_tendsto_v x hx)
    have h_ev : ∀ᶠ y in nhdsWithin x E, |u y| ≤ M :=
      eventually_nhdsWithin_of_forall hM
    exact le_of_tendsto h_abs h_ev
  · intro x hx y hy
    have hx_ne : (nhdsWithin x E).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_sub hx)
    have hy_ne : (nhdsWithin y E).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_sub hy)
    have : (nhdsWithin x E ×ˢ nhdsWithin y E).NeBot := Filter.prod_neBot.mpr ⟨hx_ne, hy_ne⟩
    have h_lhs : Filter.Tendsto (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        |u p.1 - u p.2|) (nhdsWithin x E ×ˢ nhdsWithin y E) (𝓝 |v x - v y|) :=
      continuous_abs.continuousAt.tendsto.comp
        (((h_tendsto_v x hx).comp Filter.tendsto_fst).sub
          ((h_tendsto_v y hy).comp Filter.tendsto_snd))
    have h_rhs : Filter.Tendsto (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
        C' * ‖p.1 - p.2‖ ^ α) (nhdsWithin x E ×ˢ nhdsWithin y E) (𝓝 (C' * ‖x - y‖ ^ α)) := by
      have h_fst : Filter.Tendsto (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => p.1)
          (nhdsWithin x E ×ˢ nhdsWithin y E) (𝓝 x) :=
        Filter.tendsto_fst.mono_right nhdsWithin_le_nhds
      have h_snd : Filter.Tendsto (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => p.2)
          (nhdsWithin x E ×ˢ nhdsWithin y E) (𝓝 y) :=
        Filter.tendsto_snd.mono_right nhdsWithin_le_nhds
      exact tendsto_const_nhds.mul
        ((Real.continuous_rpow_const hα0.le).continuousAt.tendsto.comp (h_fst.sub h_snd).norm)
    have h_ev : ∀ᶠ p in nhdsWithin x E ×ˢ nhdsWithin y E,
        |u p.1 - u p.2| ≤ C' * ‖p.1 - p.2‖ ^ α :=
      Filter.eventually_iff_exists_mem.mpr ⟨E ×ˢ E, Filter.prod_mem_prod self_mem_nhdsWithin
        self_mem_nhdsWithin, fun p hp => hH p.1 hp.1 p.2 hp.2⟩
    exact le_of_tendsto_of_tendsto h_lhs h_rhs h_ev
  · intro x hxE hxU
    have : (nhdsWithin x E).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_sub hxU)
    have h_tend_ux : Filter.Tendsto u (nhdsWithin x E) (𝓝 (u x)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h_cont0 : ContinuousAt (fun t : ℝ => C' * t ^ α) 0 :=
        continuousAt_const.mul (Real.continuous_rpow_const hα0.le).continuousAt
      have h_ev0 : ∀ᶠ t in 𝓝 (0 : ℝ), C' * t ^ α < ε :=
        h_cont0.tendsto.eventually (by simpa [Real.zero_rpow hα0.ne'] using gt_mem_nhds hε)
      obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp h_ev0
      have h_mem : E ∩ Metric.ball x (δ / 2) ∈ nhdsWithin x E :=
        inter_mem_nhdsWithin E (Metric.ball_mem_nhds x (half_pos hδ0))
      refine Filter.Eventually.mono h_mem fun y ⟨hyE, hy_ball⟩ => ?_
      rw [Real.dist_eq]
      have h_norm : ‖y - x‖ < δ / 2 := by simpa [dist_eq_norm] using hy_ball
      have h_lt : C' * ‖y - x‖ ^ α < ε := by
        apply hδ
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        linarith
      exact (hH y hyE x hxE).trans_lt h_lt
    exact tendsto_nhds_unique h_tend_ux (h_tendsto_v x hxU)

theorem OMA.solution : type_of% @OMA.S_mo_369942.main := by
  intro n U α hU hα0 _hα1 u ⟨M, hM⟩ ⟨C, hC⟩
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict U
  have hU_ae : ∀ᵐ x ∂μ, x ∈ U := ae_restrict_mem hU.measurableSet
  have hC_ae : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, |u x - u y| ≤ C * ‖x - y‖ ^ α :=
    Measure.ae_ae_of_ae_prod hC
  let E : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | x ∈ U ∧ |u x| ≤ M ∧ ∀ᵐ y ∂μ, |u x - u y| ≤ C * ‖x - y‖ ^ α}
  have hE_ae : ∀ᵐ x ∂μ, x ∈ E := hU_ae.and (hM.and hC_ae)
  have h_pos : ∀ {x : EuclideanSpace ℝ (Fin n)} {r : ℝ}, x ∈ U → 0 < r →
      0 < μ (Metric.ball x r ∩ U) := by
    intro x r hx hr
    have hV_open : IsOpen (Metric.ball x r ∩ U) := Metric.isOpen_ball.inter hU
    have hV_ne : (Metric.ball x r ∩ U).Nonempty := ⟨x, Metric.mem_ball_self hr, hx⟩
    have hV_vol : 0 < volume (Metric.ball x r ∩ U) := hV_open.measure_pos volume hV_ne
    simpa [μ, Measure.restrict_apply hV_open.measurableSet, Set.inter_assoc] using hV_vol
  have h_inter_E : ∀ {x : EuclideanSpace ℝ (Fin n)} {r : ℝ}, x ∈ U → 0 < r →
      (Metric.ball x r ∩ U ∩ E).Nonempty := by
    intro x r hx hr
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have h_sub : Metric.ball x r ∩ U ⊆ Eᶜ := fun z hz hze =>
      Set.eq_empty_iff_forall_notMem.mp h_empty z ⟨hz, hze⟩
    have h_null : μ (Metric.ball x r ∩ U) = 0 :=
      measure_mono_null h_sub (ae_iff.mp hE_ae)
    exact (h_pos hx hr).ne' h_null
  have hU_sub_clos : U ⊆ closure E := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, ⟨hy_ball, -⟩, hyE⟩ := h_inter_E hx hε
    exact ⟨y, hyE, by simpa [dist_comm] using hy_ball⟩
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right _ _
  have hE_holder : ∀ x ∈ E, ∀ y ∈ E, |u x - u y| ≤ C' * ‖x - y‖ ^ α := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp [hα0.ne']
    · have h_bound : ∀ r ∈ Set.Ioo (0 : ℝ) ‖x - y‖,
          |u x - u y| ≤ C * r ^ α + C * (‖x - y‖ + r) ^ α := by
        rintro r ⟨hr0, hrx⟩
        have hae_both : ∀ᵐ z ∂μ,
            |u x - u z| ≤ C * ‖x - z‖ ^ α ∧ |u y - u z| ≤ C * ‖y - z‖ ^ α :=
          hx.2.2.and hy.2.2
        have h_nonempty : ((Metric.ball x r ∩ U) ∩
            {z | |u x - u z| ≤ C * ‖x - z‖ ^ α ∧ |u y - u z| ≤ C * ‖y - z‖ ^ α}).Nonempty := by
          by_contra h_empty
          rw [Set.not_nonempty_iff_eq_empty] at h_empty
          have h_sub : Metric.ball x r ∩ U ⊆
              {z | |u x - u z| ≤ C * ‖x - z‖ ^ α ∧ |u y - u z| ≤ C * ‖y - z‖ ^ α}ᶜ :=
            fun z hz hze => Set.eq_empty_iff_forall_notMem.mp h_empty z ⟨hz, hze⟩
          exact (h_pos hx.1 hr0).ne' (measure_mono_null h_sub (ae_iff.mp hae_both))
        obtain ⟨z, ⟨hz_ball, _⟩, hxz, hyz⟩ := h_nonempty
        have hzx : ‖x - z‖ < r := by simpa [dist_eq_norm, norm_sub_rev] using hz_ball
        have hzy_pos : 0 < ‖y - z‖ := by
          rw [norm_pos_iff, sub_ne_zero]
          intro heq
          subst heq
          exact hrx.not_gt hzx
        have hC_nonneg : 0 ≤ C := by
          have h1 : 0 ≤ C * ‖y - z‖ ^ α := (abs_nonneg _).trans hyz
          have h2 : 0 < ‖y - z‖ ^ α := Real.rpow_pos_of_pos hzy_pos α
          exact nonneg_of_mul_nonneg_left h1 h2
        have h1 : ‖x - z‖ ^ α ≤ r ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) hzx.le hα0.le
        have h2_norm : ‖y - z‖ ≤ ‖x - y‖ + r := by
          calc ‖y - z‖ = ‖(y - x) + (x - z)‖ := by abel_nf
            _ ≤ ‖y - x‖ + ‖x - z‖ := norm_add_le _ _
            _ = ‖x - y‖ + ‖x - z‖ := by rw [norm_sub_rev]
            _ ≤ ‖x - y‖ + r := by linarith
        have h2 : ‖y - z‖ ^ α ≤ (‖x - y‖ + r) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) h2_norm hα0.le
        calc |u x - u y|
            = |(u x - u z) - (u y - u z)| := by ring_nf
          _ ≤ |u x - u z| + |u y - u z| := abs_sub _ _
          _ ≤ C * ‖x - z‖ ^ α + C * ‖y - z‖ ^ α := add_le_add hxz hyz
          _ ≤ C * r ^ α + C * (‖x - y‖ + r) ^ α := by gcongr
      have h_tendsto : Filter.Tendsto (fun r : ℝ => C * r ^ α + C * (‖x - y‖ + r) ^ α)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (C * ‖x - y‖ ^ α)) := by
        have h_cont : Continuous (fun r : ℝ => C * r ^ α + C * (‖x - y‖ + r) ^ α) :=
          (continuous_const.mul (Real.continuous_rpow_const hα0.le)).add
            (continuous_const.mul ((continuous_const.add continuous_id).rpow_const
              (fun _ => Or.inr hα0.le)))
        have h0 : C * (0 : ℝ) ^ α + C * (‖x - y‖ + 0) ^ α = C * ‖x - y‖ ^ α := by
          simp [Real.zero_rpow hα0.ne']
        rw [← h0]
        exact (h_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have h_ev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          |u x - u y| ≤ C * r ^ α + C * (‖x - y‖ + r) ^ α := by
        have h_mem : Set.Ioo (0 : ℝ) ‖x - y‖ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          Ioo_mem_nhdsGT (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
        exact Filter.Eventually.mono h_mem h_bound
      have h_final : |u x - u y| ≤ C * ‖x - y‖ ^ α := ge_of_tendsto h_tendsto h_ev
      exact h_final.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨v, hvM, hvH, hveq⟩ := holder_extension hα0 hC'_nonneg hU_sub_clos u (fun _ hx => hx.2.1) hE_holder
  exact ⟨v, ⟨M, hvM⟩, ⟨C', hvH⟩, hE_ae.mono fun x hx => hveq x hx hx.1⟩
