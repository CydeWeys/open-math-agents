import OMAStatements.S_mo_496093

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace OMA.S_mo_496093

section Helpers

private lemma inv_null_of_subset_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hreg : μ.Regular)
    {C A : Set G} (hC : IsCompact C) (hAC : A ⊆ C) (hA : μ A = 0) :
    μ A⁻¹ = 0 := by
  let ν : Measure G := μ.inv
  have : IsFiniteMeasureOnCompacts ν := ⟨fun K hK => by
    rw [Measure.inv_apply]
    exact hK.inv.measure_lt_top⟩
  have : Measure.IsOpenPosMeasure ν := ⟨fun U hU hUne => by
    rw [Measure.inv_apply]
    exact (hU.inv.measure_pos μ hUne.inv).ne'⟩
  obtain ⟨g₀, hg₀_comp, hg₀_nn, hg₀_pos⟩ := exists_continuous_nonneg_pos (X := G) (1 : G)
  let I₀ : ℝ := ∫ x, g₀ x ∂μ
  have hI₀_pos : 0 < I₀ :=
    g₀.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hg₀_comp hg₀_nn hg₀_pos
  let D : G → ℝ := fun x => ∫ z, g₀ (z⁻¹ * x) ∂ν
  have hD_cont : Continuous D := continuous_integral_apply_inv_mul g₀.continuous hg₀_comp
  have hD_pos : ∀ x : G, 0 < D x := by
    intro x
    have hC_cont : Continuous (fun y : G => g₀ (y⁻¹ * x)) := by fun_prop
    refine (integral_pos_iff_support_of_nonneg (fun y => hg₀_nn (y⁻¹ * x)) ?_).2 ?_
    · exact hC_cont.integrable_of_hasCompactSupport
        (hg₀_comp.comp_homeomorph ((Homeomorph.inv G).trans (Homeomorph.mulRight x)))
    · exact hC_cont.isOpen_support.measure_pos ν ⟨x * 1⁻¹, by simpa using hg₀_pos⟩
  obtain ⟨L, hL_comp, hCL⟩ := exists_compact_superset hC
  let M : ℝ := max 1 (sSup (D '' L))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD_le_M : ∀ y ∈ L, D y ≤ M := by
    intro y hy
    exact (le_csSup (hL_comp.image hD_cont).bddAbove ⟨y, hy, rfl⟩).trans (le_max_right _ _)
  suffices h_bound : ∀ ε : ℝ, 0 < ε → μ A⁻¹ ≤ ENNReal.ofReal (M * I₀⁻¹ * ε) by
    by_contra h_pos
    have h_ne_top : μ A⁻¹ ≠ ∞ :=
      ((measure_mono (Set.inv_subset_inv.mpr hAC)).trans_lt hC.inv.measure_lt_top).ne
    have h_gt : (0 : ℝ) < (μ A⁻¹).toReal := ENNReal.toReal_pos h_pos h_ne_top
    let ε : ℝ := (μ A⁻¹).toReal / (2 * (M * I₀⁻¹))
    have hε : 0 < ε := by positivity
    have h_le : (μ A⁻¹).toReal ≤ M * I₀⁻¹ * ε :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (h_bound ε hε)
    have h_half : M * I₀⁻¹ * ε = (μ A⁻¹).toReal / 2 := by
      dsimp [ε]
      field_simp [hM_pos.ne', hI₀_pos.ne']
    linarith
  intro ε hε
  obtain ⟨U, hAU, hU_open, hU_lt⟩ := A.exists_isOpen_lt_of_lt (ENNReal.ofReal ε) (by
    rw [hA]
    exact ENNReal.ofReal_pos.mpr hε)
  let V : Set G := U ∩ interior L
  have hV_open : IsOpen V := hU_open.inter isOpen_interior
  have hAV : A ⊆ V := subset_inter hAU (hAC.trans hCL)
  have hVL : V ⊆ L := inter_subset_right.trans interior_subset
  have hV_lt : μ V < ENNReal.ofReal ε := (measure_mono inter_subset_left).trans_lt hU_lt
  have hK_bound : ∀ K : Set G, K ⊆ V → IsCompact K →
      μ K⁻¹ ≤ ENNReal.ofReal (M * I₀⁻¹ * ε) := by
    intro K hKV hK_comp
    obtain ⟨φ, hφ_one, hφ_comp, hφ_supp, hφ_Icc⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK_comp hV_open hKV
    have hφ_nn : ∀ x : G, 0 ≤ φ x := fun x => (hφ_Icc x).1
    have hφ_le_one : ∀ x : G, φ x ≤ 1 := fun x => (hφ_Icc x).2
    have hφ_int_ν : Integrable φ ν := φ.continuous.integrable_of_hasCompactSupport hφ_comp
    have hK_le_int : (ν K).toReal ≤ ∫ y, φ y ∂ν := by
      have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
      have hK_ind_int : Integrable (K.indicator (fun _ => (1 : ℝ))) ν := by
        rw [integrable_indicator_iff hK_meas]
        exact integrableOn_const (hK_comp.measure_lt_top (μ := ν)).ne
      have h_mono : ∫ y, K.indicator (fun _ => (1 : ℝ)) y ∂ν ≤ ∫ y, φ y ∂ν := by
        refine integral_mono hK_ind_int hφ_int_ν fun y => ?_
        by_cases hy : y ∈ K
        · simp [hy, hφ_one hy]
        · simp [hy, hφ_nn y]
      simpa [hK_meas, Measure.real] using h_mono
    have hφ_D_int : Integrable (fun y => φ y * (D y)⁻¹) ν :=
      (φ.continuous.mul (hD_cont.inv₀ fun y => (hD_pos y).ne')).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_right hφ_comp)
    have h_int_ν_le : ∫ y, φ y ∂ν ≤ M * ∫ y, φ y * (D y)⁻¹ ∂ν := by
      rw [← integral_const_mul]
      refine integral_mono hφ_int_ν (hφ_D_int.const_mul M) fun y => ?_
      by_cases hy : y ∈ tsupport φ
      · have hyL : y ∈ L := hVL (hφ_supp hy)
        have hDy_pos : 0 < D y := hD_pos y
        calc
          φ y = (φ y * (D y)⁻¹) * D y := by field_simp [hDy_pos.ne']
          _ ≤ (φ y * (D y)⁻¹) * M :=
            mul_le_mul_of_nonneg_left (hD_le_M y hyL)
              (mul_nonneg (hφ_nn y) (inv_nonneg.mpr hDy_pos.le))
          _ = M * (φ y * (D y)⁻¹) := mul_comm _ _
      · have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [h0]
    have h_combo : ∫ x, φ x ∂μ = (∫ y, φ y * (D y)⁻¹ ∂ν) * I₀ :=
      Measure.integral_isMulLeftInvariant_isMulRightInvariant_combo φ.continuous hφ_comp g₀.continuous
        hg₀_comp hg₀_nn hg₀_pos
    have h_int_μ_le : ∫ x, φ x ∂μ ≤ ε := by
      have hV_meas : MeasurableSet V := hV_open.measurableSet
      have hV_lt_top : μ V ≠ ∞ := (hV_lt.trans ENNReal.ofReal_lt_top).ne
      have hφ_int_μ : Integrable φ μ := φ.continuous.integrable_of_hasCompactSupport hφ_comp
      have hV_ind_int : Integrable (V.indicator (fun _ => (1 : ℝ))) μ := by
        rw [integrable_indicator_iff hV_meas]
        exact integrableOn_const hV_lt_top
      have h_mono : ∫ x, φ x ∂μ ≤ ∫ x, V.indicator (fun _ => (1 : ℝ)) x ∂μ := by
        refine integral_mono hφ_int_μ hV_ind_int fun x => ?_
        by_cases hx : x ∈ tsupport φ
        · have hxV : x ∈ V := hφ_supp hx
          simp [hxV, hφ_le_one x]
        · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
          rw [h0]
          exact indicator_nonneg (fun _ _ => zero_le_one) x
      have h_ind_eq : ∫ x, V.indicator (fun _ => (1 : ℝ)) x ∂μ = (μ V).toReal := by
        simp [hV_meas, Measure.real]
      rw [h_ind_eq] at h_mono
      exact h_mono.trans (ENNReal.toReal_le_of_le_ofReal hε.le hV_lt.le)
    have h_real_bound : (ν K).toReal ≤ M * I₀⁻¹ * ε := by
      have h1 : ∫ y, φ y * (D y)⁻¹ ∂ν = (∫ x, φ x ∂μ) * I₀⁻¹ := by
        rw [h_combo, mul_assoc, mul_inv_cancel₀ hI₀_pos.ne', mul_one]
      calc
        (ν K).toReal ≤ ∫ y, φ y ∂ν := hK_le_int
        _ ≤ M * ∫ y, φ y * (D y)⁻¹ ∂ν := h_int_ν_le
        _ = M * ((∫ x, φ x ∂μ) * I₀⁻¹) := by rw [h1]
        _ = M * I₀⁻¹ * ∫ x, φ x ∂μ := by ring
        _ ≤ M * I₀⁻¹ * ε := mul_le_mul_of_nonneg_left h_int_μ_le (by positivity)
    rw [← Measure.inv_apply μ K]
    calc
      ν K = ENNReal.ofReal (ν K).toReal :=
        (ENNReal.ofReal_toReal (hK_comp.measure_lt_top (μ := ν)).ne).symm
      _ ≤ ENNReal.ofReal (M * I₀⁻¹ * ε) := ENNReal.ofReal_le_ofReal h_real_bound
  have hV_inv_le : μ V⁻¹ ≤ ENNReal.ofReal (M * I₀⁻¹ * ε) := by
    rw [hV_open.inv.measure_eq_iSup_isCompact μ]
    refine iSup₂_le fun K₁ hK₁V => iSup_le fun hK₁_comp => ?_
    have hK₁_inv_sub : K₁⁻¹ ⊆ V := by
      intro y hy
      rw [Set.mem_inv] at hy
      simpa using hK₁V hy
    simpa [inv_inv] using hK_bound K₁⁻¹ hK₁_inv_sub hK₁_comp.inv
  exact (measure_mono (Set.inv_subset_inv.mpr hAV)).trans hV_inv_le

private lemma ae_inv_mul_notMem_null_on_compact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (hreg : μ.Regular)
    {K N : Set G} (hK : IsCompact K) (hN : μ N = 0) (x : G) :
    ∀ᵐ y ∂μ, y ∈ K → y⁻¹ * x ∉ N := by
  let C : Set G := ((fun z : G => x⁻¹ * z) '' K)⁻¹
  let A : Set G := C ∩ N
  have hC : IsCompact C := (hK.image (continuous_const.mul continuous_id)).inv
  have hA : μ A = 0 := measure_mono_null inter_subset_right hN
  have hA_inv : μ A⁻¹ = 0 := inv_null_of_subset_isCompact μ hreg hC inter_subset_left hA
  have h_eq : {y : G | ¬ (y ∈ K → y⁻¹ * x ∉ N)} = (fun y : G => x⁻¹ * y) ⁻¹' A⁻¹ := by
    ext y
    change ¬ (y ∈ K → y⁻¹ * x ∉ N) ↔ x⁻¹ * y ∈ A⁻¹
    rw [Classical.not_imp, not_not, Set.mem_inv]
    change y ∈ K ∧ y⁻¹ * x ∈ N ↔ (x⁻¹ * y)⁻¹ ∈ C ∧ (x⁻¹ * y)⁻¹ ∈ N
    simp only [C, Set.mem_inv, inv_inv, Set.mem_image, mul_inv_rev]
    constructor
    · rintro ⟨hyK, hyN⟩
      exact ⟨⟨y, hyK, rfl⟩, hyN⟩
    · rintro ⟨⟨u, huK, hwu⟩, hyN⟩
      exact ⟨mul_left_cancel hwu ▸ huK, hyN⟩
  rw [ae_iff, h_eq, measure_preimage_mul μ x⁻¹ A⁻¹]
  exact hA_inv

private lemma exists_memLp_tsum_of_nonneg {G : Type*} [MeasurableSpace G] (μ : Measure G)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (u : ℕ → G → ℝ)
    (hu_nn : ∀ n x, 0 ≤ u n x) (hu_mem : ∀ n, MemLp (u n) q μ)
    (hu_sum : ∑' n, eLpNorm (u n) q μ ≠ ∞) :
    let g : G → ℝ := fun x => ∑' n, u n x
    MemLp g q μ ∧ (∀ x, 0 ≤ g x) ∧
      μ {x | ¬ Summable (fun n => u n x)} = 0 ∧
      (∀ n x, Summable (fun m => u m x) → u n x ≤ g x) := by
  intro g
  have : Fact (1 ≤ q) := ⟨hq⟩
  let U : ℕ → Lp ℝ q μ := fun n => (hu_mem n).toLp (u n)
  have hU_sum : ∑' n, ‖U n‖ₑ ≠ ∞ := by
    have h_eq : (fun n => ‖U n‖ₑ) = fun n => eLpNorm (u n) q μ := by
      ext n
      rw [Lp.enorm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hu_mem n))]
    simpa [h_eq] using hu_sum
  let S : Lp ℝ q μ := ∑' n, U n
  have h_coe_tsum : ⇑S =ᵐ[μ] fun x => ∑' n, U n x := Lp.coeFn_tsum hU_sum
  have h_ae_eq_u : ∀ᵐ x ∂μ, ∀ n, U n x = u n x :=
    ae_all_iff.2 fun n => MemLp.coeFn_toLp (hu_mem n)
  have h_summable_ae : ∀ᵐ x ∂μ, Summable (fun n => ‖u n x‖) :=
    summable_norm_of_tsum_eLpNorm_ne_top hq (fun n => (hu_mem n).aestronglyMeasurable) hu_sum
  have hg_ae : g =ᵐ[μ] S := by
    filter_upwards [h_coe_tsum, h_ae_eq_u] with x hxS hxu
    rw [hxS]
    change ∑' n, u n x = ∑' n, U n x
    simp_rw [hxu]
  refine ⟨(Lp.memLp S).ae_eq hg_ae.symm, fun x => tsum_nonneg (fun n => hu_nn n x), ?_, ?_⟩
  · rw [← ae_iff]
    filter_upwards [h_summable_ae] with x hx
    exact hx.of_norm
  · intro n x hx
    exact hx.le_tsum n (fun m _ => hu_nn m x)

private lemma memLp_exists_hasCompactSupport_eLpNorm_sub_le_t2 {G : Type*} [TopologicalSpace G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.Regular] {p : ℝ≥0∞} (hp : p ≠ ∞)
    {f : G → ℝ} (hf : MemLp f p μ) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : G → ℝ, HasCompactSupport g ∧ eLpNorm (f - g) p μ ≤ ε ∧ Continuous g ∧ MemLp g p μ := by
  suffices H : ∃ g : G → ℝ, eLpNorm (f - g) p μ ≤ ε ∧ Continuous g ∧ MemLp g p μ ∧ HasCompactSupport g by
    rcases H with ⟨g, hg, g_cont, g_mem, g_supp⟩
    exact ⟨g, g_supp, hg, g_cont, g_mem⟩
  apply hf.induction_dense hp _ _ _ _ hε
  rotate_left
  · rintro f g ⟨f_cont, f_mem, hf_supp⟩ ⟨g_cont, g_mem, hg_supp⟩
    exact ⟨f_cont.add g_cont, f_mem.add g_mem, hf_supp.add hg_supp⟩
  · rintro f ⟨_f_cont, f_mem, _hf⟩
    exact f_mem.aestronglyMeasurable
  intro c t ht htμ ε hε
  rcases exists_Lp_half ℝ μ p hε with ⟨δ, δpos, hδ⟩
  obtain ⟨η, ηpos, hη⟩ :
      ∃ η : ℝ≥0, 0 < η ∧ ∀ s : Set G, μ s ≤ η → eLpNorm (s.indicator fun _ => c) p μ ≤ δ :=
    exists_eLpNorm_indicator_le hp c δpos.ne'
  have hη_pos' : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.2 ηpos
  obtain ⟨s, st, s_compact, s_closed, μs⟩ :
      ∃ s, s ⊆ t ∧ IsCompact s ∧ IsClosed s ∧ μ (t \ s) < η :=
    ht.exists_isCompact_isClosed_sdiff_lt htμ.ne hη_pos'.ne'
  have hsμ : μ s < ∞ := (measure_mono st).trans_lt htμ
  have I1 : eLpNorm ((s.indicator fun _ => c) - t.indicator fun _ => c) p μ ≤ δ := by
    rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff st]
    exact hη _ μs.le
  obtain ⟨k, k_compact, sk⟩ : ∃ k : Set G, IsCompact k ∧ s ⊆ interior k :=
    exists_compact_superset s_compact
  obtain ⟨V, sV, V_open, _, hV⟩ := s_closed.measurableSet.exists_isOpen_sdiff_lt hsμ.ne hη_pos'.ne'
  let v : Set G := V ∩ interior k
  have hv_open : IsOpen v := V_open.inter isOpen_interior
  have hsv : s ⊆ v := subset_inter sV sk
  have hv_k : v ⊆ k := inter_subset_right.trans interior_subset
  have hμv_diff : μ (v \ s) ≤ η := by
    refine (measure_mono ?_).trans hV.le
    exact sdiff_subset_sdiff_left inter_subset_left
  obtain ⟨g, g_one, _, g_sub, g_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen s_compact hv_open hsv
  let fn : G → ℝ := fun x => g x * c
  have hfn_cont : Continuous fn := g.continuous.mul continuous_const
  have hfn_supp : HasCompactSupport fn := by
    refine HasCompactSupport.of_support_subset_isCompact k_compact fun x hx => ?_
    rw [Function.mem_support] at hx
    have hgx : g x ≠ 0 := fun h0 => hx (by simp [fn, h0])
    exact hv_k (g_sub (subset_tsupport _ hgx))
  have hfn_mem : MemLp fn p μ := by
    have hv_lt : μ v < ∞ := (measure_mono hv_k).trans_lt k_compact.measure_lt_top
    have h_ind_mem : MemLp (v.indicator fun _ => c) p μ :=
      memLp_indicator_const p hv_open.measurableSet c (Or.inr hv_lt.ne)
    refine h_ind_mem.mono hfn_cont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport g
    · have hxv : x ∈ v := g_sub hx
      simp only [fn, hxv, Set.indicator_of_mem, Real.norm_eq_abs, abs_mul]
      calc
        |g x| * |c| ≤ 1 * |c| := mul_le_mul_of_nonneg_right
          (by rw [abs_of_nonneg (g_Icc x).1]; exact (g_Icc x).2) (abs_nonneg c)
        _ = |c| := one_mul _
    · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [fn, hg0]
  have I2 : eLpNorm (fn - s.indicator fun _ => c) p μ ≤ δ := by
    refine (eLpNorm_mono fun x => ?_).trans (hη (v \ s) hμv_diff)
    simp only [Pi.sub_apply, fn, Real.norm_eq_abs]
    by_cases hxs : x ∈ s
    · have hxv : x ∈ v := hsv hxs
      have hxvs : x ∉ v \ s := fun h => h.2 hxs
      simp [hxs, g_one hxs, hxvs]
    · by_cases hxv : x ∈ v
      · have hxvs : x ∈ v \ s := ⟨hxv, hxs⟩
        simp only [hxs, Set.indicator_of_notMem, not_false_eq_true, sub_zero, hxvs,
          Set.indicator_of_mem, abs_mul]
        calc
          |g x| * |c| ≤ 1 * |c| := mul_le_mul_of_nonneg_right
            (by rw [abs_of_nonneg (g_Icc x).1]; exact (g_Icc x).2) (abs_nonneg c)
          _ = |c| := one_mul _
      · have hxt : x ∉ tsupport g := fun h => hxv (g_sub h)
        have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hxt
        have hxvs : x ∉ v \ s := fun h => hxv h.1
        simp [hg0, hxs, hxvs]
  have I3 : eLpNorm (fn - t.indicator fun _ => c) p μ ≤ ε := by
    have h_eq : (fn - t.indicator fun _ => c) =
        (fn - s.indicator fun _ => c) + ((s.indicator fun _ => c) - t.indicator fun _ => c) := by
      ext x; simp
    rw [h_eq]
    exact (hδ _ _
      (hfn_mem.aestronglyMeasurable.sub
        (aestronglyMeasurable_const.indicator s_closed.measurableSet))
      ((aestronglyMeasurable_const.indicator s_closed.measurableSet).sub
        (aestronglyMeasurable_const.indicator ht))
      I2 I1).le
  exact ⟨fn, I3, hfn_cont, hfn_mem, hfn_supp⟩

private lemma exists_nonneg_continuous_approx_of_amenable {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (hreg : μ.Regular)
    (hamen : IsAmenable G μ) (K : Set G) (hK : IsCompact K) :
    ∃ η : G → ℝ, Continuous η ∧ HasCompactSupport η ∧ (∀ x, 0 ≤ η x) ∧ MemLp η 2 μ ∧
      ENNReal.ofReal (7 / 8) ≤ eLpNorm η 2 μ ∧
      eLpNorm η 2 μ ≤ ENNReal.ofReal (9 / 8) ∧
      ∀ y ∈ K, eLpNorm (fun x => η (y⁻¹ * x) - η x) 2 μ ≤ ENNReal.ofReal (3 / 8) := by
  obtain ⟨ξ, hξ_mem, hξ_nn, hξ_norm, hξ_shift⟩ := hamen K hK (1 / 8) (by norm_num)
  obtain ⟨η₀, hη₀_supp, hη₀_close, hη₀_cont, hη₀_mem⟩ :=
    memLp_exists_hasCompactSupport_eLpNorm_sub_le_t2 (p := 2) (by norm_num) hξ_mem
      (ε := ENNReal.ofReal (1 / 8)) (by norm_num)
  let η : G → ℝ := fun x => max (η₀ x) 0
  have hη_cont : Continuous η := hη₀_cont.max continuous_const
  have hη_nn : ∀ x, 0 ≤ η x := fun x => le_max_right _ _
  have hη_supp : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact hη₀_supp fun x hx =>
      subset_tsupport _ fun h0 => hx (by simp [η, h0])
  have hη_mem : MemLp η 2 μ :=
    hη₀_mem.mono hη_cont.aestronglyMeasurable (Eventually.of_forall fun x => by
      simp only [η, Real.norm_eq_abs]
      by_cases h0 : 0 ≤ η₀ x
      · rw [max_eq_left h0]
      · rw [max_eq_right (not_le.1 h0).le, abs_zero]
        exact abs_nonneg _)
  have hξ_η_close : eLpNorm (ξ - η) 2 μ ≤ ENNReal.ofReal (1 / 8) := by
    refine (eLpNorm_mono_ae ?_).trans hη₀_close
    filter_upwards [hξ_nn] with x hx
    simp only [Pi.sub_apply, η, Real.norm_eq_abs]
    by_cases h0 : 0 ≤ η₀ x
    · simp [max_eq_left h0]
    · have hlt : η₀ x < 0 := lt_of_not_ge h0
      rw [max_eq_right hlt.le, sub_zero, abs_of_nonneg hx, abs_of_nonneg (by linarith)]
      linarith
  have hp2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hη_low : ENNReal.ofReal (7 / 8) ≤ eLpNorm η 2 μ := by
    have h_tri : eLpNorm ξ 2 μ ≤ eLpNorm (ξ - η) 2 μ + eLpNorm η 2 μ := by
      have h_eq : ξ = (ξ - η) + η := by ext x; simp
      conv_lhs => rw [h_eq]
      exact eLpNorm_add_le (hξ_mem.aestronglyMeasurable.sub hη_mem.aestronglyMeasurable)
        hη_mem.aestronglyMeasurable hp2
    rw [hξ_norm] at h_tri
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 8) + eLpNorm η 2 μ :=
      h_tri.trans (by gcongr)
    have h78 : ENNReal.ofReal (7 / 8) + ENNReal.ofReal (1 / 8) = (1 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [← h78, add_comm (ENNReal.ofReal (1 / 8))] at h1
    exact ENNReal.le_of_add_le_add_right (ENNReal.ofReal_lt_top.ne) h1
  have hη_high : eLpNorm η 2 μ ≤ ENNReal.ofReal (9 / 8) := by
    have h_tri : eLpNorm η 2 μ ≤ eLpNorm (ξ - η) 2 μ + eLpNorm ξ 2 μ := by
      have h_eq : η = -(ξ - η) + ξ := by ext x; simp
      conv_lhs => rw [h_eq]
      refine (eLpNorm_add_le ((hξ_mem.aestronglyMeasurable.sub hη_mem.aestronglyMeasurable).neg)
        hξ_mem.aestronglyMeasurable hp2).trans_eq ?_
      rw [eLpNorm_neg]
    calc
      eLpNorm η 2 μ ≤ ENNReal.ofReal (1 / 8) + 1 := by
        rw [← hξ_norm]
        exact h_tri.trans (by gcongr)
      _ = ENNReal.ofReal (9 / 8) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  have hη_shift : ∀ y ∈ K, eLpNorm (fun x => η (y⁻¹ * x) - η x) 2 μ ≤ ENNReal.ofReal (3 / 8) := by
    intro y hy
    have h_mp : MeasurePreserving (fun x : G => y⁻¹ * x) μ μ := measurePreserving_mul_left μ y⁻¹
    have h_shift_ξ_η : eLpNorm (fun x => η (y⁻¹ * x) - ξ (y⁻¹ * x)) 2 μ ≤ ENNReal.ofReal (1 / 8) := by
      have h_eq : (fun x => η (y⁻¹ * x) - ξ (y⁻¹ * x)) = -(fun x => (ξ - η) (y⁻¹ * x)) := by
        ext x; simp
      rw [h_eq, eLpNorm_neg]
      change eLpNorm ((ξ - η) ∘ fun x => y⁻¹ * x) 2 μ ≤ ENNReal.ofReal (1 / 8)
      rw [eLpNorm_comp_measurePreserving (hξ_mem.aestronglyMeasurable.sub hη_mem.aestronglyMeasurable)
        h_mp]
      exact hξ_η_close
    have h_comp1 : AEStronglyMeasurable (fun x => η (y⁻¹ * x) - ξ (y⁻¹ * x)) μ :=
      (hη_mem.aestronglyMeasurable.comp_quasiMeasurePreserving h_mp.quasiMeasurePreserving).sub
        (hξ_mem.aestronglyMeasurable.comp_quasiMeasurePreserving h_mp.quasiMeasurePreserving)
    have h_comp2 : AEStronglyMeasurable (fun x => ξ (y⁻¹ * x) - ξ x) μ :=
      (hξ_mem.aestronglyMeasurable.comp_quasiMeasurePreserving h_mp.quasiMeasurePreserving).sub
        hξ_mem.aestronglyMeasurable
    have h_comp3 : AEStronglyMeasurable (fun x => ξ x - η x) μ :=
      hξ_mem.aestronglyMeasurable.sub hη_mem.aestronglyMeasurable
    have h_eq : (fun x => η (y⁻¹ * x) - η x) =
        ((fun x => η (y⁻¹ * x) - ξ (y⁻¹ * x)) + (fun x => ξ (y⁻¹ * x) - ξ x)) +
          (fun x => ξ x - η x) := by
      ext x
      simp only [Pi.add_apply]
      ring
    rw [h_eq]
    refine (eLpNorm_add_le (h_comp1.add h_comp2) h_comp3 hp2).trans ?_
    have h_step12 : eLpNorm ((fun x => η (y⁻¹ * x) - ξ (y⁻¹ * x)) + (fun x => ξ (y⁻¹ * x) - ξ x)) 2 μ ≤
        eLpNorm (fun x => η (y⁻¹ * x) - ξ (y⁻¹ * x)) 2 μ + eLpNorm (fun x => ξ (y⁻¹ * x) - ξ x) 2 μ :=
      eLpNorm_add_le h_comp1 h_comp2 hp2
    have h1 : eLpNorm (fun x => ξ (y⁻¹ * x) - ξ x) 2 μ ≤ ENNReal.ofReal (1 / 8) :=
      (hξ_shift y hy).le
    have h2 : eLpNorm (fun x => ξ x - η x) 2 μ ≤ ENNReal.ofReal (1 / 8) := hξ_η_close
    calc
      eLpNorm ((fun x => η (y⁻¹ * x) - ξ (y⁻¹ * x)) + (fun x => ξ (y⁻¹ * x) - ξ x)) 2 μ +
          eLpNorm (fun x => ξ x - η x) 2 μ
        ≤ eLpNorm (fun x => η (y⁻¹ * x) - ξ (y⁻¹ * x)) 2 μ +
            eLpNorm (fun x => ξ (y⁻¹ * x) - ξ x) 2 μ +
            eLpNorm (fun x => ξ x - η x) 2 μ := by gcongr
      _ ≤ ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) := by
          gcongr
      _ = ENNReal.ofReal (3 / 8) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  exact ⟨η, hη_cont, hη_supp, hη_nn, hη_mem, hη_low, hη_high, hη_shift⟩

private lemma lower_bound_conv_indicator_continuous {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {K : Set G} (hK : IsCompact K) (_hK_pos : 0 < μ K)
    {η : G → ℝ} (hη_cont : Continuous η) (hη_supp : HasCompactSupport η)
    (_hη_nn : ∀ x, 0 ≤ η x) (_hη_mem : MemLp η 2 μ)
    (hη_low : ENNReal.ofReal (7 / 8) ≤ eLpNorm η 2 μ)
    (hη_shift : ∀ y ∈ K, eLpNorm (fun x => η (y⁻¹ * x) - η x) 2 μ ≤ ENNReal.ofReal (3 / 8)) :
    ENNReal.ofReal ((3 / 8 : ℝ) * (μ K).toReal) ≤
      eLpNorm (conv μ (K.indicator (fun _ => (1 : ℝ))) η) 2 μ := by
  let L : Set G := tsupport η
  have hL : IsCompact L := hη_supp
  have hKL : IsCompact (K * L) := hK.mul hL
  have hKL_meas : MeasurableSet (K * L) := hKL.isClosed.measurableSet
  have hKL_lt : μ (K * L) < ∞ := hKL.measure_lt_top
  let δ : ℝ := 1 / (16 * ((μ (K * L)).toReal ^ (1 / 2 : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_mul : δ * (μ (K * L)).toReal ^ (1 / 2 : ℝ) ≤ 1 / 8 := by
    have hnonneg : 0 ≤ (μ (K * L)).toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have h_nhd : ∀ y₀ : G, ∃ U : Set G, IsOpen U ∧ y₀ ∈ U ∧
      (y₀ ∈ K → ∀ y ∈ U, ∀ x ∈ K * L, |η (y⁻¹ * x) - η (y₀⁻¹ * x)| < δ) := by
    intro y₀
    let F : G × G → ℝ := fun p => |η (p.1⁻¹ * p.2) - η (y₀⁻¹ * p.2)|
    have hF_cont : Continuous F :=
      ((hη_cont.comp (continuous_fst.inv.mul continuous_snd)).sub
        (hη_cont.comp (continuous_const.mul continuous_snd))).abs
    have hF_open : IsOpen (F ⁻¹' Iio δ) := isOpen_Iio.preimage hF_cont
    have hF_sub : ({y₀} : Set G) ×ˢ (K * L) ⊆ F ⁻¹' Iio δ := by
      rintro ⟨y, x⟩ ⟨hy, _⟩
      rw [mem_singleton_iff] at hy
      subst hy
      simpa [F] using hδ_pos
    obtain ⟨U, W, hU_open, _, hy₀U, hKLW, hUW⟩ :=
      generalized_tube_lemma isCompact_singleton hKL hF_open hF_sub
    exact ⟨U, hU_open, hy₀U (mem_singleton y₀), fun _ y hy x hx => by
      exact hUW (mk_mem_prod hy (hKLW hx))⟩
  choose U hU_open hy₀U hU_diff using h_nhd
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover_image
    (fun y₀ _ => hU_open y₀)
    (fun y₀ hy₀ => mem_biUnion hy₀ (hy₀U y₀))
  let fs : Finset G := hs.2.1.toFinset
  let m : ℕ := fs.card
  let e : Fin m ≃ fs := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let y : Fin m → G := fun i => (e i).1
  have hyK : ∀ i, y i ∈ K := fun i => hs.1 (hs.2.1.mem_toFinset.1 (e i).2)
  let V : Fin m → Set G := fun i => U (y i)
  have hV_open : ∀ i, IsOpen (V i) := fun i => hU_open (y i)
  have hK_cov : K ⊆ ⋃ i : Fin m, V i := by
    intro x hx
    obtain ⟨z, hzs, hzx⟩ := mem_iUnion₂.1 (hs.2.2 hx)
    refine mem_iUnion.2 ⟨e.symm ⟨z, hs.2.1.mem_toFinset.2 hzs⟩, ?_⟩
    simpa [V, y] using hzx
  let A : Fin m → Set G := fun i => (K ∩ V i) \ ⋃ j ∈ Finset.Iio i, V j
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i =>
    (hK_meas.inter (hV_open i).measurableSet).diff
      (MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ => (hV_open j).measurableSet)
  have hA_disj : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [disjoint_left]
      intro x hxi hxj
      exact hxj.2 (mem_biUnion (Finset.mem_Iio.2 hlt) hxi.1.2)
    · exact (hij rfl).elim
    · rw [disjoint_left]
      intro x hxi hxj
      exact hxi.2 (mem_biUnion (Finset.mem_Iio.2 hgt) hxj.1.2)
  have hA_union : ⋃ i : Fin m, A i = K := by
    classical
    refine Subset.antisymm (iUnion_subset fun i => sdiff_subset.trans inter_subset_left) fun x hxK => ?_
    have hex : (Finset.univ.filter (fun i : Fin m => x ∈ V i)).Nonempty := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hK_cov hxK)
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := (Finset.univ.filter (fun i : Fin m => x ∈ V i)).min' hex
    have hi₀_mem := Finset.min'_mem _ hex
    rw [Finset.mem_filter] at hi₀_mem
    refine mem_iUnion.2 ⟨i₀, ⟨hxK, hi₀_mem.2⟩, ?_⟩
    simp only [mem_iUnion, exists_prop, not_exists, not_and]
    intro j hj hjx
    exact (Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjx⟩)).not_gt
      (Finset.mem_Iio.1 hj)
  have hμK_sum : ∑ i : Fin m, μ (A i) = μ K := by
    have h_eq : ⋃ i : Fin m, A i = ⋃ i ∈ (Finset.univ : Finset (Fin m)), A i := by simp
    rw [← hA_union, h_eq, measure_biUnion_finset (fun i _ j _ hij => hA_disj hij)
      (fun i _ => hA_meas i)]
  have hμA_lt : ∀ i, μ (A i) < ∞ := fun i =>
    (measure_mono (sdiff_subset.trans inter_subset_left)).trans_lt hK.measure_lt_top
  have hμK_toReal_sum : ∑ i : Fin m, (μ (A i)).toReal = (μ K).toReal := by
    rw [← ENNReal.toReal_sum (fun i _ => (hμA_lt i).ne), hμK_sum]
  let w : Fin m → ℝ := fun i => (μ (A i)).toReal
  have hw_nn : ∀ i, 0 ≤ w i := fun _ => ENNReal.toReal_nonneg
  let S : G → ℝ := fun x => ∑ i : Fin m, w i * η ((y i)⁻¹ * x)
  let Cη : G → ℝ := conv μ (K.indicator (fun _ => (1 : ℝ))) η
  have hCη_cont : Continuous Cη := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    let δ' : ℝ := ε / ((μ K).toReal + 1)
    have hδ'_pos : 0 < δ' := by positivity
    let F' : G × G → ℝ := fun p => |η (p.1⁻¹ * p.2) - η (p.1⁻¹ * x₀)|
    have hF'_cont : Continuous F' :=
      ((hη_cont.comp (continuous_fst.inv.mul continuous_snd)).sub
        (hη_cont.comp (continuous_fst.inv.mul continuous_const))).abs
    have hF'_sub : K ×ˢ ({x₀} : Set G) ⊆ F' ⁻¹' Iio δ' := by
      rintro ⟨z, x⟩ ⟨_, hx⟩
      rw [mem_singleton_iff] at hx
      subst hx
      simpa [F'] using hδ'_pos
    obtain ⟨U', W', _, hW'_open, hKU', hx₀W', hUW'⟩ :=
      generalized_tube_lemma hK isCompact_singleton (isOpen_Iio.preimage hF'_cont) hF'_sub
    filter_upwards [hW'_open.mem_nhds (hx₀W' (mem_singleton x₀))] with x hxW
    rw [Real.dist_eq]
    have h_int_x : IntegrableOn (fun z => η (z⁻¹ * x)) K μ :=
      (hη_cont.comp (continuous_id.inv.mul continuous_const)).continuousOn.integrableOn_compact hK
    have h_int_x₀ : IntegrableOn (fun z => η (z⁻¹ * x₀)) K μ :=
      (hη_cont.comp (continuous_id.inv.mul continuous_const)).continuousOn.integrableOn_compact hK
    have h_eq_x : Cη x = ∫ z in K, η (z⁻¹ * x) ∂μ := by
      simp only [Cη, conv]
      have h_mul : (fun z => K.indicator (fun _ => (1 : ℝ)) z * η (z⁻¹ * x)) =
          K.indicator (fun z => η (z⁻¹ * x)) := by
        ext z; by_cases hz : z ∈ K <;> simp [hz]
      rw [h_mul, integral_indicator hK_meas]
    have h_eq_x₀ : Cη x₀ = ∫ z in K, η (z⁻¹ * x₀) ∂μ := by
      simp only [Cη, conv]
      have h_mul : (fun z => K.indicator (fun _ => (1 : ℝ)) z * η (z⁻¹ * x₀)) =
          K.indicator (fun z => η (z⁻¹ * x₀)) := by
        ext z; by_cases hz : z ∈ K <;> simp [hz]
      rw [h_mul, integral_indicator hK_meas]
    rw [h_eq_x, h_eq_x₀, ← integral_sub h_int_x h_int_x₀]
    refine (abs_integral_le_integral_abs).trans_lt ?_
    have h_bd : ∀ z ∈ K, |η (z⁻¹ * x) - η (z⁻¹ * x₀)| ≤ δ' := fun z hz =>
      (hUW' (mk_mem_prod (hKU' hz) hxW)).le
    have h_le : ∫ z in K, |η (z⁻¹ * x) - η (z⁻¹ * x₀)| ∂μ ≤ ∫ _ in K, δ' ∂μ :=
      setIntegral_mono_on (h_int_x.sub h_int_x₀).abs (integrableOn_const hK.measure_lt_top.ne)
        hK_meas h_bd
    have h_const : ∫ _ in K, δ' ∂μ = (μ K).toReal * δ' := by
      simp [Measure.real, smul_eq_mul]
    rw [h_const] at h_le
    refine h_le.trans_lt ?_
    calc
      (μ K).toReal * δ' = ((μ K).toReal / ((μ K).toReal + 1)) * ε := by
        dsimp [δ']; ring
      _ < 1 * ε := by
        gcongr
        rw [div_lt_one (by positivity)]
        linarith
      _ = ε := one_mul ε
  have h_ptwise : ∀ x : G, |Cη x - S x| ≤ (μ K).toReal * δ * (K * L).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    let g_x : G → ℝ := fun z => η (z⁻¹ * x)
    have hg_x_cont : Continuous g_x := hη_cont.comp (continuous_id.inv.mul continuous_const)
    have hg_x_intK : IntegrableOn g_x K μ := hg_x_cont.continuousOn.integrableOn_compact hK
    have hg_x_intA : ∀ i, IntegrableOn g_x (A i) μ := fun i =>
      hg_x_intK.mono_set (sdiff_subset.trans inter_subset_left)
    have hCη_eq : Cη x = ∑ i : Fin m, ∫ z in A i, g_x z ∂μ := by
      simp only [Cη, conv, g_x]
      have h_mul_ind : (fun z => K.indicator (fun _ => (1 : ℝ)) z * η (z⁻¹ * x)) =
          K.indicator g_x := by
        ext z
        by_cases hz : z ∈ K <;> simp [hz, g_x]
      rw [h_mul_ind, integral_indicator hK_meas, ← hA_union]
      rw [integral_iUnion hA_meas hA_disj (by rwa [hA_union]), tsum_fintype]
    have hS_eq : S x = ∑ i : Fin m, ∫ _ in A i, η ((y i)⁻¹ * x) ∂μ := by
      simp only [S, w, setIntegral_const, smul_eq_mul, Measure.real]
    rw [hCη_eq, hS_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_term : ∀ i : Fin m,
        |∫ z in A i, g_x z ∂μ - ∫ _ in A i, η ((y i)⁻¹ * x) ∂μ| ≤
          w i * (δ * (K * L).indicator (fun _ => (1 : ℝ)) x) := by
      intro i
      rw [← integral_sub (hg_x_intA i) (integrableOn_const (hμA_lt i).ne)]
      refine (abs_integral_le_integral_abs).trans ?_
      have h_bd : ∀ z ∈ A i, |g_x z - η ((y i)⁻¹ * x)| ≤
          δ * (K * L).indicator (fun _ => (1 : ℝ)) x := by
        intro z hzA
        have hzK : z ∈ K := hzA.1.1
        have hzV : z ∈ V i := hzA.1.2
        by_cases hxKL : x ∈ K * L
        · simp only [hxKL, indicator_of_mem, mul_one]
          exact (hU_diff (y i) (hyK i) z hzV x hxKL).le
        · simp only [hxKL, indicator_of_notMem, not_false_eq_true, mul_zero]
          have h1 : z⁻¹ * x ∉ L := fun h => hxKL ⟨z, hzK, z⁻¹ * x, h, by group⟩
          have h2 : (y i)⁻¹ * x ∉ L := fun h => hxKL ⟨y i, hyK i, (y i)⁻¹ * x, h, by group⟩
          have he1 : η (z⁻¹ * x) = 0 := image_eq_zero_of_notMem_tsupport h1
          have he2 : η ((y i)⁻¹ * x) = 0 := image_eq_zero_of_notMem_tsupport h2
          simp [g_x, he1, he2]
      calc
        ∫ z in A i, |g_x z - η ((y i)⁻¹ * x)| ∂μ
          ≤ ∫ _ in A i, δ * (K * L).indicator (fun _ => (1 : ℝ)) x ∂μ := by
            refine setIntegral_mono_on (hg_x_intA i |>.sub
              (integrableOn_const (hμA_lt i).ne)).abs
              (integrableOn_const (hμA_lt i).ne) (hA_meas i) h_bd
        _ = w i * (δ * (K * L).indicator (fun _ => (1 : ℝ)) x) := by
            simp [w, Measure.real, smul_eq_mul]
    calc
      ∑ i : Fin m, |∫ z in A i, g_x z ∂μ - ∫ _ in A i, η ((y i)⁻¹ * x) ∂μ|
        ≤ ∑ i : Fin m, w i * (δ * (K * L).indicator (fun _ => (1 : ℝ)) x) :=
          Finset.sum_le_sum fun i _ => h_term i
      _ = (∑ i : Fin m, w i) * (δ * (K * L).indicator (fun _ => (1 : ℝ)) x) := by
          rw [Finset.sum_mul]
      _ = (μ K).toReal * δ * (K * L).indicator (fun _ => (1 : ℝ)) x := by
          rw [hμK_toReal_sum, mul_assoc]
  have hp2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hS_cont : Continuous S := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (hη_cont.comp (continuous_const.mul continuous_id))
  have h_err2 : eLpNorm (S - Cη) 2 μ ≤ ENNReal.ofReal ((1 / 8 : ℝ) * (μ K).toReal) := by
    have h_mono : eLpNorm (S - Cη) 2 μ ≤
        eLpNorm (fun x => ((μ K).toReal * δ) * (K * L).indicator (fun _ => (1 : ℝ)) x) 2 μ := by
      refine eLpNorm_mono fun x => ?_
      simp only [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm]
      calc
        |Cη x - S x| ≤ (μ K).toReal * δ * (K * L).indicator (fun _ => (1 : ℝ)) x := h_ptwise x
        _ ≤ |(μ K).toReal * δ * (K * L).indicator (fun _ => (1 : ℝ)) x| := le_abs_self _
    have h_ind : eLpNorm (fun x => ((μ K).toReal * δ) * (K * L).indicator (fun _ => (1 : ℝ)) x) 2 μ ≤
        ENNReal.ofReal ((1 / 8 : ℝ) * (μ K).toReal) := by
      have h_smul : (fun x => ((μ K).toReal * δ) * (K * L).indicator (fun _ => (1 : ℝ)) x) =
          ((μ K).toReal * δ) • (K * L).indicator (fun _ => (1 : ℝ)) := rfl
      rw [h_smul, eLpNorm_const_smul, eLpNorm_indicator_const hKL_meas (by norm_num) (by norm_num)]
      have h_norm : ‖(μ K).toReal * δ‖ₑ = ENNReal.ofReal ((μ K).toReal * δ) := by
        rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hδ_pos.le)]
      have h_one : ‖(1 : ℝ)‖ₑ = 1 := by simp
      rw [h_norm, h_one, one_mul, ENNReal.toReal_ofNat]
      calc
        ENNReal.ofReal ((μ K).toReal * δ) * μ (K * L) ^ (1 / 2 : ℝ)
          = ENNReal.ofReal ((μ K).toReal * δ) *
              ENNReal.ofReal ((μ (K * L)).toReal ^ (1 / 2 : ℝ)) := by
            congr 1
            rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
              ENNReal.ofReal_toReal hKL_lt.ne]
        _ = ENNReal.ofReal (((μ K).toReal * δ) * (μ (K * L)).toReal ^ (1 / 2 : ℝ)) :=
            (ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hδ_pos.le)).symm
        _ ≤ ENNReal.ofReal ((1 / 8 : ℝ) * (μ K).toReal) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc
              (μ K).toReal * δ * (μ (K * L)).toReal ^ (1 / 2 : ℝ)
                = (δ * (μ (K * L)).toReal ^ (1 / 2 : ℝ)) * (μ K).toReal := by ring
              _ ≤ (1 / 8 : ℝ) * (μ K).toReal :=
                  mul_le_mul_of_nonneg_right hδ_mul ENNReal.toReal_nonneg
    exact h_mono.trans h_ind
  have h_err1 : eLpNorm ((μ K).toReal • η - S) 2 μ ≤ ENNReal.ofReal ((3 / 8 : ℝ) * (μ K).toReal) := by
    have h_eq : (μ K).toReal • η - S =
        ∑ i : Fin m, fun x => w i * (η x - η ((y i)⁻¹ * x)) := by
      ext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, S]
      rw [← hμK_toReal_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h_eq]
    have h_aem : ∀ i : Fin m, AEStronglyMeasurable (fun x => w i * (η x - η ((y i)⁻¹ * x))) μ :=
      fun i => (continuous_const.mul (hη_cont.sub
        (hη_cont.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
    refine (eLpNorm_sum_le (fun i _ => h_aem i) hp2).trans ?_
    have h_term : ∀ i : Fin m, eLpNorm (fun x => w i * (η x - η ((y i)⁻¹ * x))) 2 μ ≤
        ENNReal.ofReal (w i * (3 / 8 : ℝ)) := by
      intro i
      have h_smul : (fun x => w i * (η x - η ((y i)⁻¹ * x))) =
          w i • -(fun x => η ((y i)⁻¹ * x) - η x) := by
        ext x; simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      rw [h_smul, eLpNorm_const_smul, eLpNorm_neg, Real.enorm_eq_ofReal_abs, abs_of_nonneg (hw_nn i)]
      calc
        ENNReal.ofReal (w i) * eLpNorm (fun x => η ((y i)⁻¹ * x) - η x) 2 μ
          ≤ ENNReal.ofReal (w i) * ENNReal.ofReal (3 / 8) := by
            gcongr
            exact hη_shift (y i) (hyK i)
        _ = ENNReal.ofReal (w i * (3 / 8 : ℝ)) := (ENNReal.ofReal_mul (hw_nn i)).symm
    calc
      ∑ i : Fin m, eLpNorm (fun x => w i * (η x - η ((y i)⁻¹ * x))) 2 μ
        ≤ ∑ i : Fin m, ENNReal.ofReal (w i * (3 / 8 : ℝ)) := Finset.sum_le_sum fun i _ => h_term i
      _ = ENNReal.ofReal (∑ i : Fin m, w i * (3 / 8 : ℝ)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw_nn i) (by norm_num)).symm
      _ = ENNReal.ofReal ((3 / 8 : ℝ) * (μ K).toReal) := by
          rw [← Finset.sum_mul, hμK_toReal_sum, mul_comm]
  have h_low_lhs : ENNReal.ofReal ((7 / 8 : ℝ) * (μ K).toReal) ≤ eLpNorm ((μ K).toReal • η) 2 μ := by
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      mul_comm (7 / 8 : ℝ), ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    gcongr
  have h_tri : eLpNorm ((μ K).toReal • η) 2 μ ≤
      eLpNorm ((μ K).toReal • η - S) 2 μ + eLpNorm (S - Cη) 2 μ + eLpNorm Cη 2 μ := by
    have h_eq : (μ K).toReal • η = ((μ K).toReal • η - S) + (S - Cη) + Cη := by
      ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
    conv_lhs => rw [h_eq]
    have h1 : AEStronglyMeasurable ((μ K).toReal • η - S) μ :=
      ((continuous_const.mul hη_cont).sub hS_cont).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (S - Cη) μ := (hS_cont.sub hCη_cont).aestronglyMeasurable
    have h3 : AEStronglyMeasurable Cη μ := hCη_cont.aestronglyMeasurable
    exact (eLpNorm_add_le (h1.add h2) h3 hp2).trans (by gcongr; exact eLpNorm_add_le h1 h2 hp2)
  have h_sum_err : ENNReal.ofReal ((3 / 8 : ℝ) * (μ K).toReal) +
      (ENNReal.ofReal ((3 / 8 : ℝ) * (μ K).toReal) +
        ENNReal.ofReal ((1 / 8 : ℝ) * (μ K).toReal)) = ENNReal.ofReal ((7 / 8 : ℝ) * (μ K).toReal) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have h_ineq : ENNReal.ofReal ((3 / 8 : ℝ) * (μ K).toReal) +
      (ENNReal.ofReal ((3 / 8 : ℝ) * (μ K).toReal) +
        ENNReal.ofReal ((1 / 8 : ℝ) * (μ K).toReal)) ≤
      eLpNorm Cη 2 μ +
      (ENNReal.ofReal ((3 / 8 : ℝ) * (μ K).toReal) +
        ENNReal.ofReal ((1 / 8 : ℝ) * (μ K).toReal)) := by
    calc
      ENNReal.ofReal ((3 / 8 : ℝ) * (μ K).toReal) +
          (ENNReal.ofReal ((3 / 8 : ℝ) * (μ K).toReal) +
            ENNReal.ofReal ((1 / 8 : ℝ) * (μ K).toReal))
        = ENNReal.ofReal ((7 / 8 : ℝ) * (μ K).toReal) := h_sum_err
      _ ≤ eLpNorm ((μ K).toReal • η) 2 μ := h_low_lhs
      _ ≤ eLpNorm ((μ K).toReal • η - S) 2 μ + eLpNorm (S - Cη) 2 μ + eLpNorm Cη 2 μ := h_tri
      _ ≤ ENNReal.ofReal ((3 / 8 : ℝ) * (μ K).toReal) +
            ENNReal.ofReal ((1 / 8 : ℝ) * (μ K).toReal) + eLpNorm Cη 2 μ := by gcongr
      _ = eLpNorm Cη 2 μ +
            (ENNReal.ofReal ((3 / 8 : ℝ) * (μ K).toReal) +
              ENNReal.ofReal ((1 / 8 : ℝ) * (μ K).toReal)) := add_comm _ _
  exact ENNReal.le_of_add_le_add_right (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) h_ineq

private lemma exists_compact_with_large_measure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [NoncompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (hreg : μ.Regular) (M : ℝ) :
    ∃ K : Set G, IsCompact K ∧ 0 < μ K ∧ M ≤ (μ K).toReal := by
  have h_univ : μ univ = ⊤ := measure_univ_of_isMulLeftInvariant μ
  let R : ℝ := max M 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨K, _, hK_comp, hK_gt⟩ := isOpen_univ.exists_lt_isCompact (μ := μ)
    (by rw [h_univ]; exact ENNReal.ofReal_lt_top : ENNReal.ofReal R < μ univ)
  have hK_pos : 0 < μ K := (ENNReal.ofReal_pos.mpr hR_pos).trans hK_gt
  have hM_le : M ≤ (μ K).toReal := by
    calc
      M ≤ R := le_max_left _ _
      _ ≤ (μ K).toReal := ENNReal.ofReal_le_iff_le_toReal hK_comp.measure_lt_top.ne |>.1 hK_gt.le
  exact ⟨K, hK_comp, hK_pos, hM_le⟩

private lemma exists_compact_coeff_seq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [NoncompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (hreg : μ.Regular)
    (p : ℝ≥0∞) (hp : 1 < p) :
    ∃ (K : ℕ → Set G) (a : ℕ → ℝ),
      (∀ n, IsCompact (K n)) ∧
      (∀ n, 0 < μ (K n)) ∧
      (∀ n, 0 < a n) ∧
      (∀ n, MemLp (fun y => a n * (K n).indicator (fun _ => (1 : ℝ)) y) p μ) ∧
      (∑' n, eLpNorm (fun y => a n * (K n).indicator (fun _ => (1 : ℝ)) y) p μ ≠ ∞) ∧
      (∀ n : ℕ, (n + 1 : ℝ) ≤ a n * (1 / 2 : ℝ) ^ n * ((3 / 8 : ℝ) * (μ (K n)).toReal)) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    have h_step : ∀ n : ℕ, ∃ K : Set G, IsCompact K ∧ 0 < μ K ∧
        4 * (4 : ℝ) ^ n * (n + 1 : ℝ) ≤ (μ K).toReal := fun n =>
      exists_compact_with_large_measure μ hreg (4 * (4 : ℝ) ^ n * (n + 1 : ℝ))
    choose K hK_comp hK_pos hK_large using h_step
    let a : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
    have ha_pos : ∀ n, 0 < a n := fun n => by positivity
    have h_mem : ∀ n, MemLp (fun y => a n * (K n).indicator (fun _ => (1 : ℝ)) y) ⊤ μ := by
      intro n
      refine memLp_top_of_bound ?_ (a n) (Eventually.of_forall fun y => ?_)
      · exact (aestronglyMeasurable_const.indicator (hK_comp n).isClosed.measurableSet).const_mul _
      · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ha_pos n)]
        by_cases hy : y ∈ K n
        · simp [hy]
        · simp [hy, (ha_pos n).le]
    have h_eLp : ∀ n, eLpNorm (fun y => a n * (K n).indicator (fun _ => (1 : ℝ)) y) ⊤ μ ≤
        ENNReal.ofReal (a n) := by
      intro n
      refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ha_pos n)]
      by_cases hy : y ∈ K n
      · simp [hy]
      · simp [hy, (ha_pos n).le]
    have h_sum : ∑' n, eLpNorm (fun y => a n * (K n).indicator (fun _ => (1 : ℝ)) y) ⊤ μ ≠ ∞ := by
      have h_le : ∑' n, eLpNorm (fun y => a n * (K n).indicator (fun _ => (1 : ℝ)) y) ⊤ μ ≤
          ∑' n, ENNReal.ofReal (a n) := ENNReal.tsum_le_tsum h_eLp
      have h_fin : ∑' n, ENNReal.ofReal (a n) < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (ha_pos n).le)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
        exact ENNReal.ofReal_lt_top
      exact (h_le.trans_lt h_fin).ne
    refine ⟨K, a, hK_comp, hK_pos, ha_pos, h_mem, h_sum, fun n => ?_⟩
    calc
      (n + 1 : ℝ) ≤ (3 / 2 : ℝ) * (n + 1 : ℝ) := by linarith
      _ = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n * ((3 / 8 : ℝ) * (4 * (4 : ℝ) ^ n * (n + 1 : ℝ))) := by
          have h4 : (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n = 1 := by
            rw [← mul_pow, ← mul_pow]
            norm_num
          calc
            (3 / 2 : ℝ) * (n + 1 : ℝ) = (3 / 8 : ℝ) * 4 * 1 * (n + 1 : ℝ) := by ring
            _ = (3 / 8 : ℝ) * 4 * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n) * (n + 1 : ℝ) := by
                rw [h4]
            _ = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n * ((3 / 8 : ℝ) * (4 * (4 : ℝ) ^ n * (n + 1 : ℝ))) := by
                ring
      _ ≤ a n * (1 / 2 : ℝ) ^ n * ((3 / 8 : ℝ) * (μ (K n)).toReal) := by
          gcongr
          exact hK_large n
  · have hp_one_lt_real : 1 < p.toReal := by
      rw [← ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) hp_top]
      simpa using hp
    let q : ℝ := p.toReal
    have hq_pos : 0 < q := lt_trans zero_lt_one hp_one_lt_real
    let r : ℝ := 1 - 1 / q
    have hr_pos : 0 < r := by
      have : 1 / q < 1 := div_lt_one hq_pos |>.2 hp_one_lt_real
      linarith
    have h_step : ∀ n : ℕ, ∃ K : Set G, IsCompact K ∧ 0 < μ K ∧
        max 1 (((8 / 3 : ℝ) * (4 : ℝ) ^ n * (n + 1 : ℝ)) ^ (1 / r)) ≤ (μ K).toReal := fun n =>
      exists_compact_with_large_measure μ hreg
        (max 1 (((8 / 3 : ℝ) * (4 : ℝ) ^ n * (n + 1 : ℝ)) ^ (1 / r)))
    choose K hK_comp hK_pos hK_large using h_step
    let a : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n * (μ (K n)).toReal ^ (-(1 / q))
    have hμ_ge_one : ∀ n, 1 ≤ (μ (K n)).toReal := fun n =>
      (le_max_left _ _).trans (hK_large n)
    have hμ_pos_real : ∀ n, 0 < (μ (K n)).toReal := fun n =>
      lt_of_lt_of_le zero_lt_one (hμ_ge_one n)
    have ha_pos : ∀ n, 0 < a n := fun n =>
      mul_pos (by positivity) (Real.rpow_pos_of_pos (hμ_pos_real n) _)
    have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have h_eLp : ∀ n, eLpNorm (fun y => a n * (K n).indicator (fun _ => (1 : ℝ)) y) p μ =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      intro n
      have h_smul : (fun y => a n * (K n).indicator (fun _ => (1 : ℝ)) y) =
          a n • (K n).indicator (fun _ => (1 : ℝ)) := rfl
      rw [h_smul, eLpNorm_const_smul,
        eLpNorm_indicator_const (hK_comp n).isClosed.measurableSet hp_ne_zero hp_top]
      have h1 : ‖a n‖ₑ = ENNReal.ofReal (a n) := by
        rw [Real.enorm_eq_ofReal_abs, abs_of_pos (ha_pos n)]
      have h2 : ‖(1 : ℝ)‖ₑ = 1 := by simp
      have h3 : μ (K n) ^ (1 / p.toReal) = ENNReal.ofReal ((μ (K n)).toReal ^ (1 / q)) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (hμ_pos_real n).le (by positivity),
          ENNReal.ofReal_toReal (hK_comp n).measure_lt_top.ne]
      rw [h1, h2, one_mul, h3, ← ENNReal.ofReal_mul (ha_pos n).le]
      congr 1
      dsimp [a]
      rw [mul_assoc, ← Real.rpow_add (hμ_pos_real n)]
      simp
    have h_mem : ∀ n, MemLp (fun y => a n * (K n).indicator (fun _ => (1 : ℝ)) y) p μ := by
      intro n
      refine ⟨(aestronglyMeasurable_const.indicator (hK_comp n).isClosed.measurableSet).const_mul _,
        ?_⟩
      rw [h_eLp n]
      exact ENNReal.ofReal_lt_top
    have h_sum : ∑' n, eLpNorm (fun y => a n * (K n).indicator (fun _ => (1 : ℝ)) y) p μ ≠ ∞ := by
      simp_rw [h_eLp]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_lt_top.ne
    refine ⟨K, a, hK_comp, hK_pos, ha_pos, h_mem, h_sum, fun n => ?_⟩
    have h_rpow : (8 / 3 : ℝ) * (4 : ℝ) ^ n * (n + 1 : ℝ) ≤ (μ (K n)).toReal ^ r := by
      have hbase : ((8 / 3 : ℝ) * (4 : ℝ) ^ n * (n + 1 : ℝ)) ^ (1 / r) ≤ (μ (K n)).toReal :=
        (le_max_right _ _).trans (hK_large n)
      have h_nonneg : 0 ≤ (8 / 3 : ℝ) * (4 : ℝ) ^ n * (n + 1 : ℝ) := by positivity
      calc
        (8 / 3 : ℝ) * (4 : ℝ) ^ n * (n + 1 : ℝ)
          = (((8 / 3 : ℝ) * (4 : ℝ) ^ n * (n + 1 : ℝ)) ^ (1 / r)) ^ r := by
            rw [← Real.rpow_mul h_nonneg, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
        _ ≤ (μ (K n)).toReal ^ r := Real.rpow_le_rpow (by positivity) hbase hr_pos.le
    calc
      (n + 1 : ℝ) = (3 / 8 : ℝ) * ((1 / 4 : ℝ) ^ n) * ((8 / 3 : ℝ) * (4 : ℝ) ^ n * (n + 1 : ℝ)) := by
          have h4 : (1 / 4 : ℝ) ^ n * (4 : ℝ) ^ n = 1 := by
            rw [← mul_pow]; norm_num
          calc
            (n + 1 : ℝ) = 1 * (n + 1 : ℝ) := (one_mul _).symm
            _ = ((1 / 4 : ℝ) ^ n * (4 : ℝ) ^ n) * (n + 1 : ℝ) := by rw [h4]
            _ = (3 / 8 : ℝ) * ((1 / 4 : ℝ) ^ n) * ((8 / 3 : ℝ) * (4 : ℝ) ^ n * (n + 1 : ℝ)) := by ring
      _ ≤ (3 / 8 : ℝ) * ((1 / 4 : ℝ) ^ n) * ((μ (K n)).toReal ^ r) :=
          mul_le_mul_of_nonneg_left h_rpow (by positivity)
      _ = a n * (1 / 2 : ℝ) ^ n * ((3 / 8 : ℝ) * (μ (K n)).toReal) := by
          dsimp [a, r]
          have h_pow : (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = (1 / 4 : ℝ) ^ n := by
            rw [← mul_pow]; norm_num
          have h_exp : (μ (K n)).toReal ^ (-(1 / q)) * (μ (K n)).toReal =
              (μ (K n)).toReal ^ (1 - 1 / q) := by
            conv_lhs => rhs; rw [← Real.rpow_one (μ (K n)).toReal]
            rw [← Real.rpow_add (hμ_pos_real n), neg_add_eq_sub]
          calc
            (3 / 8 : ℝ) * ((1 / 4 : ℝ) ^ n) * ((μ (K n)).toReal ^ (1 - 1 / q))
              = (3 / 8 : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) *
                  ((μ (K n)).toReal ^ (-(1 / q)) * (μ (K n)).toReal) := by
                rw [h_pow, h_exp]
            _ = (1 / 2 : ℝ) ^ n * (μ (K n)).toReal ^ (-(1 / q)) * (1 / 2 : ℝ) ^ n *
                  ((3 / 8 : ℝ) * (μ (K n)).toReal) := by ring

end Helpers

end OMA.S_mo_496093

theorem OMA.solution : type_of% @OMA.S_mo_496093.main := by
  intro G _ _ _ _ _ _ _ μ _ hreg hamen p hp hconv
  by_contra h_nc
  have : NoncompactSpace G := ⟨fun hc => h_nc ⟨hc⟩⟩
  obtain ⟨K, a, hK_comp, hK_pos, ha_pos, hf_mem_n, hf_sum, h_growth⟩ :=
    OMA.S_mo_496093.exists_compact_coeff_seq μ hreg p hp
  have hη_seq : ∀ n : ℕ, ∃ η : G → ℝ, Continuous η ∧ HasCompactSupport η ∧ (∀ x, 0 ≤ η x) ∧
      MemLp η 2 μ ∧ ENNReal.ofReal (7 / 8) ≤ eLpNorm η 2 μ ∧
      eLpNorm η 2 μ ≤ ENNReal.ofReal (9 / 8) ∧
      ∀ y ∈ K n, eLpNorm (fun x => η (y⁻¹ * x) - η x) 2 μ ≤ ENNReal.ofReal (3 / 8) :=
    fun n => OMA.S_mo_496093.exists_nonneg_continuous_approx_of_amenable μ hreg hamen (K n) (hK_comp n)
  choose η hη_cont hη_supp hη_nn hη_mem hη_low hη_high hη_shift using hη_seq
  let f_n : ℕ → G → ℝ := fun n y => a n * (K n).indicator (fun _ => (1 : ℝ)) y
  let g_n : ℕ → G → ℝ := fun n z => (1 / 2 : ℝ) ^ n * η n z
  have hf_n_nn : ∀ n y, 0 ≤ f_n n y := fun n y =>
    mul_nonneg (ha_pos n).le (Set.indicator_nonneg (fun _ _ => zero_le_one) y)
  have hg_n_nn : ∀ n z, 0 ≤ g_n n z := fun n z =>
    mul_nonneg (by positivity) (hη_nn n z)
  have hg_n_mem : ∀ n, MemLp (g_n n) 2 μ := fun n => (hη_mem n).const_mul _
  have hg_n_sum : ∑' n, eLpNorm (g_n n) 2 μ ≠ ∞ := by
    have h_le : ∀ n, eLpNorm (g_n n) 2 μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (9 / 8 : ℝ)) := by
      intro n
      have h_smul : g_n n = ((1 / 2 : ℝ) ^ n) • η n := rfl
      rw [h_smul, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
        abs_of_nonneg (by positivity)]
      calc
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * eLpNorm (η n) 2 μ
          ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * ENNReal.ofReal (9 / 8 : ℝ) := by
            gcongr; exact hη_high n
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (9 / 8 : ℝ)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
    have h_tsum_le : ∑' n, eLpNorm (g_n n) 2 μ ≤
        ∑' n, ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (9 / 8 : ℝ)) :=
      ENNReal.tsum_le_tsum h_le
    have h_fin : ∑' n, ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (9 / 8 : ℝ)) < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)]
      exact ENNReal.ofReal_lt_top
    exact (h_tsum_le.trans_lt h_fin).ne
  obtain ⟨hf_mem, hf_nn, hf_null, hf_le⟩ :=
    OMA.S_mo_496093.exists_memLp_tsum_of_nonneg μ hp.le f_n hf_n_nn hf_mem_n hf_sum
  obtain ⟨hg_mem, hg_nn, hg_null, hg_le⟩ :=
    OMA.S_mo_496093.exists_memLp_tsum_of_nonneg μ (by norm_num) g_n hg_n_nn hg_n_mem hg_n_sum
  let f : G → ℝ := fun y => ∑' n, f_n n y
  let g : G → ℝ := fun z => ∑' n, g_n n z
  obtain ⟨h_int, h_conv_mem⟩ := hconv f g hf_mem hg_mem
  have h_conv_lt : eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ < ∞ := h_conv_mem.eLpNorm_lt_top
  obtain ⟨n, hn⟩ := exists_nat_gt (eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ).toReal
  let Nf : Set G := {y | ¬ Summable (fun m => f_n m y)}
  let Ng : Set G := {z | ¬ Summable (fun m => g_n m z)}
  have h_ae_sub : ∀ᵐ x ∂μ,
      a n * (1 / 2 : ℝ) ^ n * OMA.S_mo_496093.conv μ ((K n).indicator (fun _ => (1 : ℝ))) (η n) x ≤
        OMA.S_mo_496093.conv μ f g x := by
    filter_upwards [h_int] with x hx_int
    have h_ae_f : ∀ᵐ y ∂μ, y ∉ Nf := by
      simp only [ae_iff, Nf, mem_ofPred_eq, not_not]
      exact hf_null
    have h_ae_g : ∀ᵐ y ∂μ, y ∈ K n → y⁻¹ * x ∉ Ng :=
      OMA.S_mo_496093.ae_inv_mul_notMem_null_on_compact μ hreg (hK_comp n) hg_null x
    have h_ind_int : Integrable (fun y => (K n).indicator (fun _ => (1 : ℝ)) y * η n (y⁻¹ * x)) μ := by
      have h_eq : (fun y => (K n).indicator (fun _ => (1 : ℝ)) y * η n (y⁻¹ * x)) =
          (K n).indicator (fun y => η n (y⁻¹ * x)) := by
        ext y; by_cases hy : y ∈ K n <;> simp [hy]
      rw [h_eq, integrable_indicator_iff (hK_comp n).isClosed.measurableSet]
      exact ((hη_cont n).comp (continuous_id.inv.mul continuous_const)).continuousOn.integrableOn_compact
        (hK_comp n)
    simp only [OMA.S_mo_496093.conv]
    rw [← integral_const_mul]
    refine integral_mono_ae (h_ind_int.const_mul _) hx_int ?_
    filter_upwards [h_ae_f, h_ae_g] with y hyf hyg
    by_cases hyK : y ∈ K n
    · have hf_le_y : a n ≤ f y := by
        simpa [f, f_n, hyK] using hf_le n y (by simpa [Nf] using hyf)
      have hg_le_y : (1 / 2 : ℝ) ^ n * η n (y⁻¹ * x) ≤ g (y⁻¹ * x) := by
        simpa [g, g_n] using hg_le n (y⁻¹ * x) (by simpa [Ng] using hyg hyK)
      calc
        a n * (1 / 2 : ℝ) ^ n * ((K n).indicator (fun _ => (1 : ℝ)) y * η n (y⁻¹ * x))
          = (a n) * ((1 / 2 : ℝ) ^ n * η n (y⁻¹ * x)) := by simp [hyK]; ring
        _ ≤ f y * g (y⁻¹ * x) :=
            mul_le_mul hf_le_y hg_le_y (mul_nonneg (by positivity) (hη_nn n (y⁻¹ * x))) (hf_nn y)
    · simp only [hyK, Set.indicator_of_notMem, not_false_eq_true, zero_mul, mul_zero]
      exact mul_nonneg (hf_nn y) (hg_nn (y⁻¹ * x))
  have h_eLp_le :
      ENNReal.ofReal (a n * (1 / 2 : ℝ) ^ n) *
        eLpNorm (OMA.S_mo_496093.conv μ ((K n).indicator (fun _ => (1 : ℝ))) (η n)) 2 μ ≤
        eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ := by
    have h_smul : ENNReal.ofReal (a n * (1 / 2 : ℝ) ^ n) *
        eLpNorm (OMA.S_mo_496093.conv μ ((K n).indicator (fun _ => (1 : ℝ))) (η n)) 2 μ =
        eLpNorm (fun x => a n * (1 / 2 : ℝ) ^ n *
          OMA.S_mo_496093.conv μ ((K n).indicator (fun _ => (1 : ℝ))) (η n) x) 2 μ := by
      have h_eq : (fun x => a n * (1 / 2 : ℝ) ^ n *
          OMA.S_mo_496093.conv μ ((K n).indicator (fun _ => (1 : ℝ))) (η n) x) =
          (a n * (1 / 2 : ℝ) ^ n) •
            OMA.S_mo_496093.conv μ ((K n).indicator (fun _ => (1 : ℝ))) (η n) := rfl
      rw [h_eq, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (ha_pos n).le (by positivity))]
    rw [h_smul]
    refine eLpNorm_mono_ae ?_
    filter_upwards [h_ae_sub] with x hx
    have h_nn_lhs : 0 ≤ a n * (1 / 2 : ℝ) ^ n *
        OMA.S_mo_496093.conv μ ((K n).indicator (fun _ => (1 : ℝ))) (η n) x := by
      refine mul_nonneg (mul_nonneg (ha_pos n).le (by positivity)) ?_
      exact integral_nonneg fun y =>
        mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) y) (hη_nn n (y⁻¹ * x))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h_nn_lhs, abs_of_nonneg (h_nn_lhs.trans hx)]
    exact hx
  have h_low_conv := OMA.S_mo_496093.lower_bound_conv_indicator_continuous μ (hK_comp n) (hK_pos n)
    (hη_cont n) (hη_supp n) (hη_nn n) (hη_mem n) (hη_low n) (hη_shift n)
  have h_contra : ENNReal.ofReal (n + 1 : ℝ) ≤ eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ := by
    calc
      ENNReal.ofReal (n + 1 : ℝ)
        ≤ ENNReal.ofReal (a n * (1 / 2 : ℝ) ^ n * ((3 / 8 : ℝ) * (μ (K n)).toReal)) :=
          ENNReal.ofReal_le_ofReal (h_growth n)
      _ = ENNReal.ofReal (a n * (1 / 2 : ℝ) ^ n) *
          ENNReal.ofReal ((3 / 8 : ℝ) * (μ (K n)).toReal) :=
          ENNReal.ofReal_mul (mul_nonneg (ha_pos n).le (by positivity))
      _ ≤ ENNReal.ofReal (a n * (1 / 2 : ℝ) ^ n) *
          eLpNorm (OMA.S_mo_496093.conv μ ((K n).indicator (fun _ => (1 : ℝ))) (η n)) 2 μ := by
          gcongr
      _ ≤ eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ := h_eLp_le
  have h_real_contra : (n + 1 : ℝ) ≤ (eLpNorm (OMA.S_mo_496093.conv μ f g) 2 μ).toReal :=
    ENNReal.ofReal_le_iff_le_toReal h_conv_lt.ne |>.1 h_contra
  linarith

