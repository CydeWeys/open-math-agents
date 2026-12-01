import OMAStatements.S_mo_498459

namespace OMA.P_mo_498459

open Filter UniformSpace Topology

private def zeroSeq : {s : ℕ → ℝ // CauchySeq s} :=
  ⟨fun _ => 0, cauchySeq_const 0⟩

private def stepSeq (k : ℕ) : {s : ℕ → ℝ // CauchySeq s} :=
  ⟨fun n => if n < k then 0 else 1, by
    have h : Tendsto (fun n : ℕ => if n < k then (0 : ℝ) else 1) atTop (𝓝 1) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_atTop.2 ⟨k, fun n hn => by simp [not_lt.2 hn]⟩)
    exact h.cauchySeq⟩

private lemma tendsto_stepSeq : Tendsto stepSeq atTop (𝓝 zeroSeq) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro n
  refine tendsto_const_nhds.congr' ?_
  refine Filter.eventually_atTop.2 ⟨n + 1, fun k hk => ?_⟩
  have hnk : n < k := Nat.lt_of_succ_le hk
  simp [stepSeq, zeroSeq, hnk]

end OMA.P_mo_498459

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498459.main) := by
  intro hall
  obtain ⟨q, hqlim, hqquot⟩ := hall ℝ
  have hqcont : Continuous q := hqquot.continuous
  have hq_zero : q OMA.P_mo_498459.zeroSeq = ((0 : ℝ) : UniformSpace.Completion ℝ) := by
    have h1 := hqlim OMA.P_mo_498459.zeroSeq
    have h2 : Filter.Tendsto (fun _ : ℕ => ((0 : ℝ) : UniformSpace.Completion ℝ))
        Filter.atTop (nhds ((0 : ℝ) : UniformSpace.Completion ℝ)) := tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hq_step : ∀ k, q (OMA.P_mo_498459.stepSeq k) = ((1 : ℝ) : UniformSpace.Completion ℝ) := by
    intro k
    have h1 := hqlim (OMA.P_mo_498459.stepSeq k)
    have h2 : Filter.Tendsto
        (fun n : ℕ => (((OMA.P_mo_498459.stepSeq k).val n : ℝ) : UniformSpace.Completion ℝ))
        Filter.atTop (nhds ((1 : ℝ) : UniformSpace.Completion ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_atTop.2 ⟨k, fun n hn => ?_⟩
      simp [OMA.P_mo_498459.stepSeq, not_lt.2 hn]
    exact tendsto_nhds_unique h1 h2
  have htend : Filter.Tendsto (fun k => q (OMA.P_mo_498459.stepSeq k))
      Filter.atTop (nhds (q OMA.P_mo_498459.zeroSeq)) :=
    hqcont.continuousAt.tendsto.comp OMA.P_mo_498459.tendsto_stepSeq
  have hconst : Filter.Tendsto (fun _ : ℕ => ((1 : ℝ) : UniformSpace.Completion ℝ))
      Filter.atTop (nhds ((0 : ℝ) : UniformSpace.Completion ℝ)) := by
    simp only [hq_step, hq_zero] at htend
    exact htend
  have heq : ((1 : ℝ) : UniformSpace.Completion ℝ) = ((0 : ℝ) : UniformSpace.Completion ℝ) :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  have h10 : (1 : ℝ) = 0 := UniformSpace.Completion.coe_inj.1 heq
  norm_num at h10
