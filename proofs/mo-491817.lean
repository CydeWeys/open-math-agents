import OMAStatements.S_mo_491817

namespace OMA.S_mo_491817.Sol

open MeasureTheory CompactlySupported

section Helpers

lemma exists_compact_nhds_subset {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    [LocallyCompactSpace X] {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ K' : Set X, IsCompact K' ∧ K ⊆ interior K' ∧ K' ⊆ U := by
  obtain ⟨K₀, hK₀, hsub₀⟩ := exists_compact_superset hK
  obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    hK.isClosed (Set.disjoint_compl_left_iff_subset.mpr hKU)
  refine ⟨K₀ ∩ (f ⁻¹' Set.Ici (1 / 2)),
    hK₀.inter_right (isClosed_Ici.preimage f.continuous), ?_, ?_⟩
  · have hopen : IsOpen (interior K₀ ∩ (f ⁻¹' Set.Ioi (1 / 2))) :=
      isOpen_interior.inter (isOpen_Ioi.preimage f.continuous)
    refine Set.Subset.trans ?_ (interior_maximal ?_ hopen)
    · intro x hx
      exact ⟨hsub₀ hx, by change (1 / 2 : ℝ) < f x; rw [hf1 hx]; norm_num⟩
    · intro x ⟨hx1, hx2⟩
      exact ⟨interior_subset hx1, le_of_lt (show (1 / 2 : ℝ) < f x from hx2)⟩
  · intro x ⟨_, hx2⟩
    by_contra hnx
    have hfx0 : f x = 0 := hf0 hnx
    change (1 / 2 : ℝ) ≤ f x at hx2
    linarith

lemma exists_bump_in {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    [LocallyCompactSpace X] {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ g : X →C_c ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
      (∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ Set.EqOn g 1 V) ∧ tsupport g ⊆ U := by
  obtain ⟨K', hK', hK_int, hK'_sub⟩ := exists_compact_nhds_subset hK hU hKU
  obtain ⟨K₁, hK₁, hK_V, hK₁_sub⟩ := exists_compact_nhds_subset hK isOpen_interior hK_int
  obtain ⟨f, hf0, hf1, hf01⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hK₁.isClosed (Set.disjoint_compl_left_iff_subset.mpr hK₁_sub)
  have hsupp : Function.support f ⊆ K' := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnx
    have hnx' : x ∈ (interior K')ᶜ := fun h => hnx (interior_subset h)
    exact hx (hf0 hnx')
  have hcs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hK' hsupp
  refine ⟨⟨f, hcs⟩, fun x => hf01 x, ⟨interior K₁, isOpen_interior, hK_V, ?_⟩, ?_⟩
  · intro x hx
    exact hf1 (interior_subset hx)
  · exact (closure_minimal hsupp hK'.isClosed).trans hK'_sub

noncomputable def ccMul {X : Type*} [TopologicalSpace X] (u v : X →C_c ℝ) : X →C_c ℝ :=
  ⟨u.toContinuousMap * v.toContinuousMap, u.hasCompactSupport.mul_right⟩

@[simp]
lemma ccMul_apply {X : Type*} [TopologicalSpace X] (u v : X →C_c ℝ) (x : X) :
    ccMul u v x = u x * v x := rfl

lemma tsupport_ccMul_subset_left {X : Type*} [TopologicalSpace X] (u v : X →C_c ℝ) :
    tsupport (ccMul u v) ⊆ tsupport u :=
  tsupport_mul_subset_left

lemma tsupport_ccMul_subset_right {X : Type*} [TopologicalSpace X] (u v : X →C_c ℝ) :
    tsupport (ccMul u v) ⊆ tsupport v :=
  tsupport_mul_subset_right

noncomputable def ccPosPart {X : Type*} [TopologicalSpace X] [T2Space X] (u : X →C_c ℝ) : X →C_c ℝ :=
  ⟨⟨fun x => max (u x) 0, u.continuous.max continuous_const⟩, by
    refine HasCompactSupport.of_support_subset_isCompact u.hasCompactSupport.isCompact ?_
    intro x hx
    rw [Function.mem_support] at hx
    apply subset_tsupport
    rw [Function.mem_support]
    intro h0
    apply hx
    simp [h0]⟩

noncomputable def ccNegPart {X : Type*} [TopologicalSpace X] [T2Space X] (u : X →C_c ℝ) : X →C_c ℝ :=
  ⟨⟨fun x => max (-u x) 0, u.continuous.neg.max continuous_const⟩, by
    refine HasCompactSupport.of_support_subset_isCompact u.hasCompactSupport.isCompact ?_
    intro x hx
    rw [Function.mem_support] at hx
    apply subset_tsupport
    rw [Function.mem_support]
    intro h0
    apply hx
    simp [h0]⟩

lemma ccPosPart_sub_ccNegPart {X : Type*} [TopologicalSpace X] [T2Space X] (u : X →C_c ℝ) :
    ccPosPart u - ccNegPart u = u := by
  ext x
  simp only [CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply, ccPosPart, ccNegPart,
    CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
  rcases le_total (u x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

lemma ccPosPart_nonneg {X : Type*} [TopologicalSpace X] [T2Space X] (u : X →C_c ℝ) (x : X) :
    0 ≤ ccPosPart u x := le_max_right _ _

lemma ccNegPart_nonneg {X : Type*} [TopologicalSpace X] [T2Space X] (u : X →C_c ℝ) (x : X) :
    0 ≤ ccNegPart u x := le_max_right _ _

lemma main_nonneg {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (B : (X →C_c ℝ) →ₗ[ℝ] (X →C_c ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ u v : X →C_c ℝ, (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) → 0 ≤ B u v)
    (hdisj : ∀ u v : X →C_c ℝ, Disjoint (tsupport u) (tsupport v) → B u v = 0)
    (Λ : (X →C_c ℝ) →ₚ[ℝ] ℝ)
    (hΛ : ∀ f g : X →C_c ℝ, ∀ V : Set X, IsOpen V → tsupport f ⊆ V → Set.EqOn g 1 V →
      Λ f = B f g)
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (hμ_int : ∀ f : X →C_c ℝ, ∫ x, f x ∂μ = Λ f)
    (u v : X →C_c ℝ) (hu : ∀ x, 0 ≤ u x) :
    B u v = ∫ x, u x * v x ∂μ := by
  have hB_eq_of_eqOn : ∀ (w g₁ g₂ : X →C_c ℝ) (V : Set X),
      IsOpen V → tsupport w ⊆ V → Set.EqOn g₁ g₂ V → B w g₁ = B w g₂ := by
    intro w g₁ g₂ V hV hwV heq
    have hsub : tsupport (g₁ - g₂) ⊆ Vᶜ := by
      refine closure_minimal ?_ hV.isClosed_compl
      intro x hx hxV
      exact hx (sub_eq_zero.mpr (heq hxV))
    have hd : Disjoint (tsupport w) (tsupport (g₁ - g₂)) :=
      Set.disjoint_of_subset hwV hsub disjoint_compl_right
    have hz : B w (g₁ - g₂) = 0 := hdisj w (g₁ - g₂) hd
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  have hB_abs_bound : ∀ (w g₁ g₂ : X →C_c ℝ) (c : ℝ),
      (∀ x, 0 ≤ w x) → (∀ x, 0 ≤ g₁ x) → (∀ x, |g₂ x| ≤ c * g₁ x) →
      |B w g₂| ≤ c * B w g₁ := by
    intro w g₁ g₂ c hw hg₁ hbound
    have h1 : 0 ≤ B w (c • g₁ - g₂) := hpos w (c • g₁ - g₂) hw fun x => by
      have := (abs_le.mp (hbound x)).2
      simp only [CompactlySupportedContinuousMap.coe_sub, CompactlySupportedContinuousMap.coe_smul,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have h2 : 0 ≤ B w (c • g₁ + g₂) := hpos w (c • g₁ + g₂) hw fun x => by
      have := (abs_le.mp (hbound x)).1
      simp only [CompactlySupportedContinuousMap.coe_add, CompactlySupportedContinuousMap.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    rw [map_sub, map_smul, smul_eq_mul] at h1
    rw [map_add, map_smul, smul_eq_mul] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h_eps : ∀ ε : ℝ, 0 < ε → |B u v - ∫ x, u x * v x ∂μ| ≤ 2 * ε * ∫ x, u x ∂μ := by
    intro ε hε
    have h_cover : ∀ x : X, ∃ (η_x ρ_x : X →C_c ℝ) (V_x U_x : Set X),
        IsOpen V_x ∧ IsOpen U_x ∧ x ∈ U_x ∧
        (∀ y, 0 ≤ η_x y ∧ η_x y ≤ 1) ∧ Set.EqOn η_x 1 V_x ∧
        (∀ y ∈ tsupport η_x, |v y - v x| ≤ ε) ∧
        (∀ y, 0 ≤ ρ_x y ∧ ρ_x y ≤ 1) ∧ Set.EqOn ρ_x 1 U_x ∧
        tsupport ρ_x ⊆ V_x := by
      intro x
      let Wx : Set X := v ⁻¹' Metric.ball (v x) ε
      have hWx_open : IsOpen Wx := Metric.isOpen_ball.preimage v.continuous
      have hxWx : x ∈ Wx := Metric.mem_ball_self hε
      obtain ⟨η, hη01, ⟨V, hVopen, hxV, hη1⟩, hηsupp⟩ :=
        exists_bump_in isCompact_singleton hWx_open (Set.singleton_subset_iff.mpr hxWx)
      obtain ⟨ρ, hρ01, ⟨U, hUopen, hxU, hρ1⟩, hρsupp⟩ :=
        exists_bump_in isCompact_singleton hVopen hxV
      refine ⟨η, ρ, V, U, hVopen, hUopen, hxU (Set.mem_singleton x), hη01, hη1, ?_, hρ01, hρ1, hρsupp⟩
      intro y hy
      have hyWx : y ∈ Wx := hηsupp hy
      change dist (v y) (v x) < ε at hyWx
      rw [Real.dist_eq] at hyWx
      exact hyWx.le
    choose η ρt V U hVopen hUopen hxU hη01 hη1 hηv hρ01 hρ1 hρsupp using h_cover
    have hK_cov : tsupport u ⊆ ⋃ x : X, U x := fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩
    obtain ⟨t, ht_cov⟩ := u.hasCompactSupport.isCompact.elim_finite_subcover U hUopen hK_cov
    let Uunion : Set X := ⋃ j ∈ t, U j
    have hUunion_open : IsOpen Uunion := isOpen_biUnion fun j _ => hUopen j
    obtain ⟨χ₀, hχ₀01, ⟨W₀, hW₀open, hKW₀, hχ₀1⟩, hχ₀supp⟩ :=
      exists_bump_in u.hasCompactSupport.isCompact hUunion_open ht_cov
    let Dfun : X → ℝ := fun y => (1 - χ₀ y) + ∑ j ∈ t, ρt j y
    have hDcont : Continuous Dfun :=
      (continuous_const.sub χ₀.continuous).add (continuous_finsetSum t fun j _ => (ρt j).continuous)
    have hD_ge1 : ∀ y : X, 1 ≤ Dfun y := by
      intro y
      by_cases hy : y ∈ Uunion
      · simp only [Uunion, Set.mem_iUnion, exists_prop] at hy
        obtain ⟨j₀, hj₀t, hyj₀⟩ := hy
        have hsum_ge1 : 1 ≤ ∑ j ∈ t, ρt j y := by
          have h1 : ρt j₀ y = 1 := hρ1 j₀ hyj₀
          have hnonneg : ∀ j ∈ t, 0 ≤ ρt j y := fun j _ => (hρ01 j y).1
          calc (1 : ℝ) = ρt j₀ y := h1.symm
            _ ≤ ∑ j ∈ t, ρt j y := Finset.single_le_sum hnonneg hj₀t
        have h1m : 0 ≤ 1 - χ₀ y := sub_nonneg.mpr (hχ₀01 y).2
        dsimp only [Dfun]
        linarith
      · have hy0 : χ₀ y = 0 := by
          by_contra hne
          exact hy (hχ₀supp (subset_tsupport _ (Function.mem_support.mpr hne)))
        have hsum_nonneg : 0 ≤ ∑ j ∈ t, ρt j y :=
          Finset.sum_nonneg fun j _ => (hρ01 j y).1
        dsimp only [Dfun]
        linarith
    let ρ : X → (X →C_c ℝ) := fun j =>
      ⟨⟨fun y => ρt j y / Dfun y, (ρt j).continuous.div hDcont fun y => by linarith [hD_ge1 y]⟩, by
        refine HasCompactSupport.of_support_subset_isCompact (ρt j).hasCompactSupport.isCompact ?_
        intro y hy
        rw [Function.mem_support] at hy
        apply subset_tsupport
        rw [Function.mem_support]
        intro h0
        apply hy
        simp [h0]⟩
    have hρ_nonneg : ∀ j y, 0 ≤ ρ j y := fun j y =>
      div_nonneg (hρ01 j y).1 (by linarith [hD_ge1 y])
    have hρ_tsupp : ∀ j, tsupport (ρ j) ⊆ V j := by
      intro j
      have hsub : Function.support (ρ j) ⊆ tsupport (ρt j) := by
        intro y hy
        rw [Function.mem_support] at hy
        apply subset_tsupport
        rw [Function.mem_support]
        intro h0
        apply hy
        simp [ρ, h0]
      exact (closure_minimal hsub isClosed_closure).trans (hρsupp j)
    have hρ_sum_eq1 : ∀ y ∈ tsupport u, ∑ j ∈ t, ρ j y = 1 := by
      intro y hy
      have hχ1 : χ₀ y = 1 := hχ₀1 (hKW₀ hy)
      have hDy : Dfun y = ∑ j ∈ t, ρt j y := by
        dsimp only [Dfun]
        rw [hχ1]
        ring
      have hDy_pos : Dfun y ≠ 0 := by linarith [hD_ge1 y]
      simp only [ρ, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk]
      rw [← Finset.sum_div, ← hDy, div_self hDy_pos]
    have hu_decomp : u = ∑ j ∈ t, ccMul (ρ j) u := by
      ext y
      simp only [CompactlySupportedContinuousMap.coe_sum, Finset.sum_apply, ccMul_apply]
      by_cases hy : y ∈ tsupport u
      · rw [← Finset.sum_mul, hρ_sum_eq1 y hy, one_mul]
      · have huy : u y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [huy]
    have hB_u_decomp : B u v = ∑ j ∈ t, B (ccMul (ρ j) u) v := by
      conv_lhs => rw [hu_decomp, map_sum]
      simp only [LinearMap.sum_apply]
    have hint_u_decomp : ∫ x, u x ∂μ = ∑ j ∈ t, ∫ x, ccMul (ρ j) u x ∂μ := by
      have hint_j : ∀ j ∈ t, Integrable (fun x => ccMul (ρ j) u x) μ := fun j _ =>
        (ccMul (ρ j) u).continuous.integrable_of_hasCompactSupport (ccMul (ρ j) u).hasCompactSupport
      rw [← integral_finsetSum t hint_j]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      conv_lhs => rw [hu_decomp]
      simp only [CompactlySupportedContinuousMap.coe_sum, Finset.sum_apply]
    have hint_uv_decomp : ∫ x, u x * v x ∂μ = ∑ j ∈ t, ∫ x, ccMul (ρ j) u x * v x ∂μ := by
      have hint_j : ∀ j ∈ t, Integrable (fun x => ccMul (ρ j) u x * v x) μ := fun j _ =>
        (ccMul (ccMul (ρ j) u) v).continuous.integrable_of_hasCompactSupport
          (ccMul (ccMul (ρ j) u) v).hasCompactSupport
      rw [← integral_finsetSum t hint_j]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      conv_lhs => rw [hu_decomp]
      simp only [CompactlySupportedContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_mul]
    have hterm_B : ∀ j ∈ t,
        |B (ccMul (ρ j) u) v - v j * ∫ x, ccMul (ρ j) u x ∂μ| ≤
          ε * ∫ x, ccMul (ρ j) u x ∂μ := by
      intro j _
      let w := ccMul (ρ j) u
      have hw_nonneg : ∀ y, 0 ≤ w y := fun y => mul_nonneg (hρ_nonneg j y) (hu y)
      have hw_Vj : tsupport w ⊆ V j := (tsupport_ccMul_subset_left (ρ j) u).trans (hρ_tsupp j)
      have hB_eq1 : B w v = B w (ccMul (η j) v) := by
        refine hB_eq_of_eqOn w v (ccMul (η j) v) (V j) (hVopen j) hw_Vj ?_
        intro y hy
        have h1 : η j y = 1 := hη1 j hy
        simp only [ccMul_apply, h1, one_mul]
      have hB_eq2 : B w (η j) = ∫ x, w x ∂μ := by
        rw [hμ_int w]
        exact (hΛ w (η j) (V j) (hVopen j) hw_Vj (hη1 j)).symm
      have hB_eq3 : B w (ccMul (η j) v - v j • η j) =
          B w (ccMul (η j) v) - v j * B w (η j) := by
        rw [map_sub, map_smul, smul_eq_mul]
      have hdiff_bound : ∀ y, |(ccMul (η j) v - v j • η j) y| ≤ ε * η j y := by
        intro y
        simp only [CompactlySupportedContinuousMap.coe_sub, CompactlySupportedContinuousMap.coe_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ccMul_apply]
        have heq : η j y * v y - v j * η j y = η j y * (v y - v j) := by ring
        rw [heq, abs_mul, abs_of_nonneg (hη01 j y).1]
        by_cases hy : y ∈ tsupport (η j)
        · exact (mul_le_mul_of_nonneg_left (hηv j y hy) (hη01 j y).1).trans_eq (mul_comm _ _)
        · have h0 : η j y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [h0]
      have hbd := hB_abs_bound w (η j) (ccMul (η j) v - v j • η j) ε hw_nonneg
        (fun y => (hη01 j y).1) hdiff_bound
      rw [hB_eq3, ← hB_eq1, hB_eq2] at hbd
      exact hbd
    have hterm_int : ∀ j ∈ t,
        |∫ x, ccMul (ρ j) u x * v x ∂μ - v j * ∫ x, ccMul (ρ j) u x ∂μ| ≤
          ε * ∫ x, ccMul (ρ j) u x ∂μ := by
      intro j _
      let w := ccMul (ρ j) u
      have hw_nonneg : ∀ y, 0 ≤ w y := fun y => mul_nonneg (hρ_nonneg j y) (hu y)
      have hw_Vj : tsupport w ⊆ V j := (tsupport_ccMul_subset_left (ρ j) u).trans (hρ_tsupp j)
      have hint_w : Integrable (fun y => w y) μ :=
        w.continuous.integrable_of_hasCompactSupport w.hasCompactSupport
      have hint_wv : Integrable (fun y => w y * v y) μ :=
        (ccMul w v).continuous.integrable_of_hasCompactSupport (ccMul w v).hasCompactSupport
      have h_eq : ∫ y, w y * v y ∂μ - v j * ∫ y, w y ∂μ =
          ∫ y, (w y * v y - v j * w y) ∂μ := by
        rw [← integral_const_mul, ← integral_sub hint_wv (hint_w.const_mul (v j))]
      rw [h_eq]
      have hpt : ∀ y, |w y * v y - v j * w y| ≤ ε * w y := by
        intro y
        have heq : w y * v y - v j * w y = w y * (v y - v j) := by ring
        rw [heq, abs_mul, abs_of_nonneg (hw_nonneg y)]
        by_cases hy : y ∈ tsupport w
        · have hyη : y ∈ tsupport (η j) := by
            have hyV : y ∈ V j := hw_Vj hy
            apply subset_tsupport
            rw [Function.mem_support, hη1 j hyV]
            norm_num
          exact (mul_le_mul_of_nonneg_left (hηv j y hyη) (hw_nonneg y)).trans_eq (mul_comm _ _)
        · have h0 : w y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [h0]
      calc |∫ y, (w y * v y - v j * w y) ∂μ|
          ≤ ∫ y, |w y * v y - v j * w y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ y, (ε * w y) ∂μ :=
            integral_mono (hint_wv.sub (hint_w.const_mul (v j))).abs (hint_w.const_mul ε) hpt
        _ = ε * ∫ y, w y ∂μ := integral_const_mul ε _
    rw [hB_u_decomp, hint_uv_decomp, hint_u_decomp, Finset.mul_sum]
    calc |∑ j ∈ t, B (ccMul (ρ j) u) v - ∑ j ∈ t, ∫ x, ccMul (ρ j) u x * v x ∂μ|
        = |∑ j ∈ t, (B (ccMul (ρ j) u) v - ∫ x, ccMul (ρ j) u x * v x ∂μ)| := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ j ∈ t, |B (ccMul (ρ j) u) v - ∫ x, ccMul (ρ j) u x * v x ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ t, (|B (ccMul (ρ j) u) v - v j * ∫ x, ccMul (ρ j) u x ∂μ| +
            |∫ x, ccMul (ρ j) u x * v x ∂μ - v j * ∫ x, ccMul (ρ j) u x ∂μ|) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_sub_comm (∫ x, ccMul (ρ j) u x * v x ∂μ) _]
          exact abs_sub_le _ _ _
      _ ≤ ∑ j ∈ t, (ε * ∫ x, ccMul (ρ j) u x ∂μ + ε * ∫ x, ccMul (ρ j) u x ∂μ) :=
          Finset.sum_le_sum fun j hj => add_le_add (hterm_B j hj) (hterm_int j hj)
      _ = ∑ j ∈ t, (2 * ε * ∫ x, ccMul (ρ j) u x ∂μ) := by
          refine Finset.sum_congr rfl fun j _ => by ring
  have hint_u_nonneg : 0 ≤ ∫ x, u x ∂μ := integral_nonneg hu
  by_contra hne
  have hpos_diff : 0 < |B u v - ∫ x, u x * v x ∂μ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let δ := |B u v - ∫ x, u x * v x ∂μ|
  have h1 : 0 < δ / (4 * (∫ x, u x ∂μ + 1)) := by positivity
  have h2 := h_eps (δ / (4 * (∫ x, u x ∂μ + 1))) h1
  have h3 : 2 * (δ / (4 * (∫ x, u x ∂μ + 1))) * ∫ x, u x ∂μ ≤ δ / 2 := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h4 : δ ≤ δ / 2 := h2.trans h3
  linarith

end Helpers

end OMA.S_mo_491817.Sol

open OMA.S_mo_491817.Sol MeasureTheory CompactlySupported in
theorem OMA.solution : type_of% @OMA.S_mo_491817.main := by
  intro N Ω hΩ B hpos hdisj
  have : LocallyCompactSpace Ω := IsOpen.locallyCompactSpace hΩ
  have hB_eq_of_eqOn : ∀ (f g₁ g₂ : Ω →C_c ℝ) (V : Set Ω),
      IsOpen V → tsupport f ⊆ V → Set.EqOn g₁ g₂ V → B f g₁ = B f g₂ := by
    intro f g₁ g₂ V hV hfV heq
    have hsub : tsupport (g₁ - g₂) ⊆ Vᶜ := by
      refine closure_minimal ?_ hV.isClosed_compl
      intro x hx hxV
      exact hx (sub_eq_zero.mpr (heq hxV))
    have hd : Disjoint (tsupport f) (tsupport (g₁ - g₂)) :=
      Set.disjoint_of_subset hfV hsub disjoint_compl_right
    have hz : B f (g₁ - g₂) = 0 := hdisj f (g₁ - g₂) hd
    rw [map_sub, sub_eq_zero] at hz
    exact hz
  let χ_of : ∀ (K : Set Ω), IsCompact K →
      {g : Ω →C_c ℝ // (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ ∃ V : Set Ω, IsOpen V ∧ K ⊆ V ∧ Set.EqOn g 1 V} :=
    fun K hK => by
      have hex := exists_bump_in hK isOpen_univ (Set.subset_univ K)
      exact ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1⟩
  let Λ_fun : (Ω →C_c ℝ) → ℝ := fun f => B f (χ_of (tsupport f) f.hasCompactSupport.isCompact).1
  have hΛ_eq : ∀ (f g : Ω →C_c ℝ) (V : Set Ω),
      IsOpen V → tsupport f ⊆ V → Set.EqOn g 1 V → Λ_fun f = B f g := by
    intro f g V hV hfV hg1
    let c := χ_of (tsupport f) f.hasCompactSupport.isCompact
    obtain ⟨V₀, hV₀, hfV₀, hc1⟩ := c.2.2
    refine hB_eq_of_eqOn f c.1 g (V₀ ∩ V) (hV₀.inter hV) (Set.subset_inter hfV₀ hfV) ?_
    intro x ⟨hx₀, hx⟩
    rw [hc1 hx₀, hg1 hx]
  have hΛ_add : ∀ f g : Ω →C_c ℝ, Λ_fun (f + g) = Λ_fun f + Λ_fun g := by
    intro f g
    have hK : IsCompact (tsupport f ∪ tsupport g) :=
      f.hasCompactSupport.isCompact.union g.hasCompactSupport.isCompact
    obtain ⟨χ, _, ⟨V, hV, hKV, hχ1⟩, _⟩ := exists_bump_in hK isOpen_univ (Set.subset_univ _)
    have h1 : Λ_fun (f + g) = B (f + g) χ :=
      hΛ_eq (f + g) χ V hV ((tsupport_add f g).trans hKV) hχ1
    have h2 : Λ_fun f = B f χ :=
      hΛ_eq f χ V hV (Set.subset_union_left.trans hKV) hχ1
    have h3 : Λ_fun g = B g χ :=
      hΛ_eq g χ V hV (Set.subset_union_right.trans hKV) hχ1
    rw [h1, h2, h3, map_add, LinearMap.add_apply]
  have hΛ_smul : ∀ (c : ℝ) (f : Ω →C_c ℝ), Λ_fun (c • f) = c * Λ_fun f := by
    intro c f
    obtain ⟨χ, _, ⟨V, hV, hKV, hχ1⟩, _⟩ :=
      exists_bump_in f.hasCompactSupport.isCompact isOpen_univ (Set.subset_univ _)
    have hsub : tsupport (c • f) ⊆ tsupport f := by
      change tsupport (fun x => c • f x) ⊆ tsupport f
      exact tsupport_smul_subset_right (fun _ : Ω => c) f
    have h1 : Λ_fun (c • f) = B (c • f) χ :=
      hΛ_eq (c • f) χ V hV (hsub.trans hKV) hχ1
    have h2 : Λ_fun f = B f χ := hΛ_eq f χ V hV hKV hχ1
    rw [h1, h2, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hΛ_nonneg : ∀ f : Ω →C_c ℝ, (∀ x, 0 ≤ f x) → 0 ≤ Λ_fun f := by
    intro f hf
    exact hpos f _ hf fun x => (χ_of (tsupport f) f.hasCompactSupport.isCompact).2.1 x |>.1
  let Λ : (Ω →C_c ℝ) →ₚ[ℝ] ℝ :=
    { toFun := Λ_fun
      map_add' := hΛ_add
      map_smul' := fun c f => hΛ_smul c f
      monotone' := fun f g hfg => by
        have h0 : 0 ≤ Λ_fun (g - f) := hΛ_nonneg (g - f) fun x => sub_nonneg.mpr (hfg x)
        have hsub : Λ_fun (g - f) = Λ_fun g - Λ_fun f := by
          have heq : g - f = g + (-1 : ℝ) • f := by ext x; simp; ring
          rw [heq, hΛ_add, hΛ_smul]
          ring
        linarith }
  let μ : Measure Ω := RealRMK.rieszMeasure Λ
  have hμ_reg : μ.Regular := RealRMK.regular_rieszMeasure Λ
  have : IsFiniteMeasureOnCompacts μ := hμ_reg.toIsFiniteMeasureOnCompacts
  have hμ_int : ∀ f : Ω →C_c ℝ, ∫ x, f x ∂μ = Λ f := RealRMK.integral_rieszMeasure Λ
  refine ⟨μ, hμ_reg, fun u v => ?_⟩
  have h_pos := main_nonneg B hpos hdisj Λ hΛ_eq μ hμ_int (ccPosPart u) v (ccPosPart_nonneg u)
  have h_neg := main_nonneg B hpos hdisj Λ hΛ_eq μ hμ_int (ccNegPart u) v (ccNegPart_nonneg u)
  have hu_eq : u = ccPosPart u - ccNegPart u := (ccPosPart_sub_ccNegPart u).symm
  have hB_split : B u v = B (ccPosPart u) v - B (ccNegPart u) v := by
    conv_lhs => rw [hu_eq, map_sub, LinearMap.sub_apply]
  have hint_pos : Integrable (fun x => ccPosPart u x * v x) μ :=
    (ccMul (ccPosPart u) v).continuous.integrable_of_hasCompactSupport
      (ccMul (ccPosPart u) v).hasCompactSupport
  have hint_neg : Integrable (fun x => ccNegPart u x * v x) μ :=
    (ccMul (ccNegPart u) v).continuous.integrable_of_hasCompactSupport
      (ccMul (ccNegPart u) v).hasCompactSupport
  have hint_split : ∫ x, u x * v x ∂μ =
      ∫ x, ccPosPart u x * v x ∂μ - ∫ x, ccNegPart u x * v x ∂μ := by
    rw [← integral_sub hint_pos hint_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    conv_lhs => rw [hu_eq]
    simp only [CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply]
    ring
  rw [hB_split, h_pos, h_neg, hint_split]
