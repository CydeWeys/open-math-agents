import OMAStatements.S_arxiv_2402_15311

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0 t₀ ht₀ i₀
  by_contra hlt
  push Not at hlt
  let w : ℝ → V → ℝ := fun t i => u t i - v t i
  let dw : ℝ → V → ℝ := fun t i => du t i - dv t i
  have hw_deriv : ∀ t : ℝ, 0 ≤ t → ∀ i : V,
      HasDerivWithinAt (fun s : ℝ => w s i) (dw t i) (Set.Ici 0) t :=
    fun t ht i => (hu t ht i).sub (hv t ht i)
  let S : Set ℝ := {t ∈ Set.Icc 0 t₀ | ∀ i : V, 0 ≤ w t i}
  have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₀⟩, fun i => sub_nonneg.mpr (h0 i)⟩
  have hS_bdd : BddAbove S := ⟨t₀, fun t ht => ht.1.2⟩
  have hS_closed : IsClosed S := by
    have h1 : S = Set.Icc 0 t₀ ∩ ⋂ i : V, {t ∈ Set.Icc 0 t₀ | 0 ≤ w t i} := by
      ext t
      simp only [S, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h, hi⟩ => ⟨h, fun i => ⟨h, hi i⟩⟩, fun ⟨h, hi⟩ => ⟨h, fun i => (hi i).2⟩⟩
    rw [h1]
    refine isClosed_Icc.inter (isClosed_iInter fun i => ?_)
    have hw_cont : ContinuousOn (fun s => w s i) (Set.Icc 0 t₀) :=
      fun s hs => ((hw_deriv s hs.1 i).continuousWithinAt).mono Set.Icc_subset_Ici_self
    exact hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem ⟨0, hS0⟩ hS_bdd
  have ht₁_le : t₁ ≤ t₀ := ht₁_mem.1.2
  have ht₁_lt : t₁ < t₀ := by
    refine lt_of_le_of_ne ht₁_le fun heq => ?_
    have := ht₁_mem.2 i₀
    rw [heq] at this
    linarith [hlt]
  have hev : ∀ᶠ s in nhdsWithin t₁ (Set.Ioi t₁), ∀ i : V, 0 < w s i := by
    rw [Filter.eventually_all]
    intro i
    have hnhds : nhdsWithin t₁ (Set.Ioi t₁) ≤ nhdsWithin t₁ (Set.Ici 0) :=
      nhdsWithin_mono t₁ (fun s hs => le_trans ht₁_mem.1.1 (le_of_lt hs))
    rcases lt_or_eq_of_le (ht₁_mem.2 i) with hpos | heq0
    · exact ((hw_deriv t₁ ht₁_mem.1.1 i).continuousWithinAt.eventually
        (isOpen_Ioi.mem_nhds hpos)).filter_mono hnhds
    · have hsum_nonneg : 0 ≤ ∑ j ∈ N i, a t₁ i j * (w t₁ j - w t₁ i) := by
        refine Finset.sum_nonneg fun j hj => mul_nonneg (ha t₁ ht₁_mem.1.1 i j hj) ?_
        linarith [ht₁_mem.2 j]
      have hdw_pos : 0 < dw t₁ i := by
        have hin := hineq t₁ ht₁_mem.1.1 i
        have hrew : ∑ j ∈ N i, a t₁ i j * (w t₁ j - w t₁ i) =
            (∑ j ∈ N i, a t₁ i j * (u t₁ j - u t₁ i)) -
            (∑ j ∈ N i, a t₁ i j * (v t₁ j - v t₁ i)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [w]
          ring
        linarith
      have hd : HasDerivWithinAt (fun s => w s i) (dw t₁ i) (Set.Ioi t₁) t₁ :=
        (hw_deriv t₁ ht₁_mem.1.1 i).mono
          (fun s (hs : s ∈ Set.Ioi t₁) => le_trans ht₁_mem.1.1 (le_of_lt hs))
      rw [hasDerivWithinAt_iff_tendsto_slope] at hd
      have hslope : ∀ᶠ s in nhdsWithin t₁ (Set.Ioi t₁), 0 < slope (fun s => w s i) t₁ s := by
        simpa [Set.diff_singleton_eq_self (lt_irrefl t₁)] using
          hd.eventually (isOpen_Ioi.mem_nhds hdw_pos)
      have hs_gt : ∀ᶠ s in nhdsWithin t₁ (Set.Ioi t₁), t₁ < s := eventually_mem_nhdsWithin
      filter_upwards [hslope, hs_gt] with s hs1 hs2
      rw [slope_def_field] at hs1
      have hsub_pos : 0 < s - t₁ := sub_pos.mpr hs2
      have := mul_pos hs1 hsub_pos
      rw [div_mul_cancel₀ _ hsub_pos.ne'] at this
      linarith
  have hIoc : Set.Ioc t₁ t₀ ∈ nhdsWithin t₁ (Set.Ioi t₁) := Ioc_mem_nhdsGT ht₁_lt
  obtain ⟨s, hs_pos, hs_ioc⟩ := (hev.and hIoc).exists
  have hs_mem : s ∈ S :=
    ⟨⟨le_trans ht₁_mem.1.1 hs_ioc.1.le, hs_ioc.2⟩, fun i => (hs_pos i).le⟩
  exact absurd (le_csSup hS_bdd hs_mem) (not_le.mpr hs_ioc.1)
