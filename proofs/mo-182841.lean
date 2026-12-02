import OMAStatements.S_mo_182841

open OMA.S_mo_182841 MeasureTheory ENNReal

private noncomputable def ratSeq : ℕ → ℚ :=
  Classical.choose (exists_surjective_nat ℚ)

private lemma ratSeq_surjective : Function.Surjective ratSeq :=
  Classical.choose_spec (exists_surjective_nat ℚ)

private noncomputable def openCover : Set ℝ :=
  ⋃ n : ℕ, Metric.ball (ratSeq n : ℝ) ((2⁻¹ : ℝ) ^ (n + 4))

private noncomputable def fatCantor : Set ℝ :=
  Set.Icc (0 : ℝ) 1 \ openCover

private lemma isCompact_fatCantor : IsCompact fatCantor :=
  isCompact_Icc.diff (isOpen_iUnion fun _ => Metric.isOpen_ball)

private lemma interior_fatCantor_eq_empty : interior fatCantor = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨q, hdist⟩ := Rat.denseRange_cast.exists_dist_lt x hr
  obtain ⟨n, rfl⟩ := ratSeq_surjective q
  have hmem : (ratSeq n : ℝ) ∈ fatCantor :=
    interior_subset (hball (by simpa [Metric.mem_ball, dist_comm] using hdist))
  apply hmem.2
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  simp only [Metric.mem_ball, dist_self]
  positivity

private lemma volume_openCover_le : volume openCover ≤ 1 / 4 := by
  have hsum : (∑' n : ℕ, volume (Metric.ball (ratSeq n : ℝ) ((2⁻¹ : ℝ) ^ (n + 4)))) =
      1 / 4 := by
    simp only [Real.volume_ball]
    have hnonneg : ∀ n : ℕ, 0 ≤ 2 * ((2⁻¹ : ℝ) ^ (n + 4)) := fun n => by positivity
    have hterm : ∀ n : ℕ, 2 * ((2⁻¹ : ℝ) ^ (n + 4)) = (1 / 8 : ℝ) * ((1 : ℝ) / 2) ^ n := by
      intro n; ring
    simp_rw [hterm]
    have hsumm : Summable (fun n : ℕ => (1 / 8 : ℝ) * ((1 : ℝ) / 2) ^ n) :=
      Summable.mul_left _ (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm, tsum_mul_left,
      tsum_geometric_two]
    norm_num
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  exact (measure_iUnion_le _).trans hsum.le

private lemma volume_fatCantor_pos : 0 < volume fatCantor := by
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ fatCantor ∪ openCover := Set.subset_sdiff_union _ _
  have hle : (1 : ℝ≥0∞) ≤ volume fatCantor + 1 / 4 := by
    calc
      (1 : ℝ≥0∞) = volume (Set.Icc (0 : ℝ) 1) := by rw [Real.volume_Icc]; norm_num
      _ ≤ volume (fatCantor ∪ openCover) := measure_mono hsub
      _ ≤ volume fatCantor + volume openCover := measure_union_le _ _
      _ ≤ volume fatCantor + 1 / 4 := add_le_add le_rfl volume_openCover_le
  exact pos_iff_ne_zero.mpr (fun h0 => by rw [h0, zero_add] at hle; exact absurd hle (by norm_num))

private noncomputable def fatSet : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (fatCantor ×ˢ fatCantor)

private lemma mem_fatSet_iff (z : ℂ) : z ∈ fatSet ↔ z.re ∈ fatCantor ∧ z.im ∈ fatCantor :=
  Iff.rfl

private lemma isCompact_fatSet : IsCompact fatSet := by
  have h : fatSet = Complex.equivRealProdCLM.toHomeomorph ⁻¹' (fatCantor ×ˢ fatCantor) := rfl
  rw [h]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_fatCantor.prod isCompact_fatCantor)

private lemma interior_fatSet_eq_empty : interior fatSet = ∅ := by
  have h : fatSet = Complex.equivRealProdCLM.toHomeomorph ⁻¹' (fatCantor ×ˢ fatCantor) := rfl
  rw [h, ← Complex.equivRealProdCLM.toHomeomorph.preimage_interior, interior_prod_eq,
    interior_fatCantor_eq_empty, Set.empty_prod, Set.preimage_empty]

private lemma fatSet_subset_closedBall : fatSet ⊆ Metric.closedBall 0 2 := by
  intro z hz
  rw [mem_fatSet_iff] at hz
  have hre : z.re ∈ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset hz.1
  have him : z.im ∈ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset hz.2
  rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_def]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  rw [Complex.normSq_apply]
  nlinarith [hre.1, hre.2, him.1, him.2]

private lemma volume_fatSet_pos : 0 < volume fatSet := by
  have hmeas : MeasurableSet (fatCantor ×ˢ fatCantor) :=
    isCompact_fatCantor.measurableSet.prod isCompact_fatCantor.measurableSet
  have hvol : volume fatSet = volume fatCantor * volume fatCantor := by
    rw [fatSet, Complex.volume_preserving_equiv_real_prod.measure_preimage hmeas.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod]
  rw [hvol]
  exact ENNReal.mul_pos volume_fatCantor_pos.ne' volume_fatCantor_pos.ne'

private lemma volume_fatSet_lt_top : volume fatSet < ⊤ := by
  have hle : volume fatSet ≤ volume (Metric.closedBall (0 : ℂ) 2) :=
    measure_mono fatSet_subset_closedBall
  exact hle.trans_lt (isCompact_closedBall (0 : ℂ) 2).measure_lt_top

private lemma nonempty_fatSet : fatSet.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hv := volume_fatSet_pos
  simp [h] at hv

private lemma lipschitzBoundary_subset_fatSet_eq_empty {E : Set ℂ}
    (hsub : E ⊆ fatSet) (hlip : HasLipschitzBoundary E) : E = ∅ := by
  have hint : interior E = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    have hmem : z ∈ interior fatSet := interior_mono hsub hz
    rw [interior_fatSet_eq_empty] at hmem
    exact hmem
  have hfront : frontier E = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨r, hr, T, L, φ, hφ, hcase⟩ := hlip p hp
    have hcl : p ∈ closure E := hp.1
    obtain ⟨q₀, hq₀E, hq₀ball⟩ := Metric.mem_closure_iff.mp hcl r hr
    rw [dist_comm] at hq₀ball
    obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball q₀ (Metric.mem_ball.mpr hq₀ball)
    let q₁ : ℂ := q₀ + T.symm ((δ / 2 : ℝ) * Complex.I)
    have hq₁_dist : dist q₁ q₀ < δ := by
      simp only [q₁, dist_eq_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map,
        Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ)]
      linarith
    have hq₁_ball : q₁ ∈ Metric.ball p r := hδball hq₁_dist
    have hTdiff : T (q₁ - p) = T (q₀ - p) + (δ / 2 : ℝ) * Complex.I := by
      have : q₁ - p = (q₀ - p) + T.symm ((δ / 2 : ℝ) * Complex.I) := by simp [q₁]; ring
      rw [this, map_add, T.apply_symm_apply]
    have hre_eq : (T (q₁ - p)).re = (T (q₀ - p)).re := by simp [hTdiff]
    have him_eq : (T (q₁ - p)).im = (T (q₀ - p)).im + δ / 2 := by simp [hTdiff]
    have hlt : φ (T (q₁ - p)).re < (T (q₁ - p)).im := by
      have hq₀_le : φ (T (q₀ - p)).re ≤ (T (q₀ - p)).im := by
        rcases hcase with hlt_case | hle_case
        · exact ((hlt_case q₀ (Metric.mem_ball.mpr hq₀ball)).mp hq₀E).le
        · exact (hle_case q₀ (Metric.mem_ball.mpr hq₀ball)).mp hq₀E
      rw [hre_eq, him_eq]; linarith
    let U : Set ℂ := Metric.ball p r ∩ {q : ℂ | φ (T (q - p)).re < (T (q - p)).im}
    have hUopen : IsOpen U := by
      refine Metric.isOpen_ball.inter ?_
      have hcont1 : Continuous (fun q : ℂ => φ (T (q - p)).re) :=
        hφ.continuous.comp (Complex.continuous_re.comp (T.continuous.comp (continuous_id.sub continuous_const)))
      have hcont2 : Continuous (fun q : ℂ => (T (q - p)).im) :=
        Complex.continuous_im.comp (T.continuous.comp (continuous_id.sub continuous_const))
      exact isOpen_lt hcont1 hcont2
    have hUsub : U ⊆ E := fun q hq => by
      rcases hcase with hlt_case | hle_case
      · exact (hlt_case q hq.1).mpr hq.2
      · exact (hle_case q hq.1).mpr hq.2.le
    have hq₁_int : q₁ ∈ interior E := mem_interior.mpr ⟨U, hUsub, hUopen, hq₁_ball, hlt⟩
    rw [hint] at hq₁_int
    exact hq₁_int
  rcases frontier_eq_empty_iff.mp hfront with h_empty | h_univ
  · exact h_empty
  · exfalso
    have h10 : (10 : ℂ) ∈ fatSet := hsub (by simp [h_univ])
    have hball := fatSet_subset_closedBall h10
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    norm_num at hball

private lemma logCap_empty : logCap ∅ = 0 := by
  have hcomp : compactLogCap ∅ = 0 := by
    rw [compactLogCap]
    rw [if_neg]
    rintro ⟨μ, hprob, hc, _⟩
    have h1 : μ Set.univ = 1 := hprob.measure_univ
    simp only [Set.compl_empty] at hc
    rw [hc] at h1
    exact zero_ne_one h1
  have hset : {c : ℝ | ∃ K : Set ℂ, K ⊆ ∅ ∧ IsCompact K ∧ c = compactLogCap K} = {0} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.subset_empty_iff]
    constructor
    · rintro ⟨K, rfl, _, rfl⟩
      exact hcomp
    · rintro rfl
      exact ⟨∅, rfl, isCompact_empty, hcomp.symm⟩
  rw [logCap, hset, csSup_singleton]

private lemma re_eq_null {μ : Measure ℂ} (hμ : μ ≤ (volume fatSet)⁻¹ • volume.restrict fatSet) :
    (μ.prod μ) {p : ℂ × ℂ | p.1.re = p.2.re} = 0 := by
  have hmeas : MeasurableSet {p : ℂ × ℂ | p.1.re = p.2.re} :=
    (isClosed_eq (Complex.continuous_re.comp continuous_fst)
      (Complex.continuous_re.comp continuous_snd)).measurableSet
  have : IsFiniteMeasure μ := ⟨(hμ Set.univ).trans_lt (by
    simpa [Measure.smul_apply] using ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr volume_fatSet_pos) volume_fatSet_lt_top)⟩
  rw [Measure.prod_apply hmeas]
  have hzero : ∀ z : ℂ, μ (Prod.mk z ⁻¹' {p : ℂ × ℂ | p.1.re = p.2.re}) = 0 := by
    intro z
    have hle : μ {w : ℂ | z.re = w.re} ≤ (volume fatSet)⁻¹ * volume {w : ℂ | z.re = w.re} := by
      have hres : (volume.restrict fatSet) {w : ℂ | z.re = w.re} ≤ volume {w : ℂ | z.re = w.re} :=
        Measure.restrict_apply_le _ _
      refine (hμ _).trans ?_
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr
    have hset : {w : ℂ | z.re = w.re} =
        Complex.measurableEquivRealProd ⁻¹' ({z.re} ×ˢ Set.univ) := by
      ext w; simp [Complex.measurableEquivRealProd_apply, eq_comm]
    have hv : volume {w : ℂ | z.re = w.re} = 0 := by
      rw [hset, Complex.volume_preserving_equiv_real_prod.measure_preimage
        ((measurableSet_singleton z.re).prod MeasurableSet.univ).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    rw [hv, mul_zero] at hle
    exact le_bot_iff.mp hle
  simp_rw [hzero, lintegral_zero]

private lemma lintegral_abs_sub_inv_sqrt_le (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫⁻ y in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (|x - y| ^ (-1 / 2 : ℝ)) ≤ 4 := by
  have hIoc_int : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by norm_num : (-1 : ℝ) < -1 / 2)).1
  have hIoc_val : ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-1 / 2 : ℝ)) = 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hIoc_int]
    · have hi : ∫ t in (0 : ℝ)..1, t ^ (-1 / 2 : ℝ) = 2 := by
        rw [integral_rpow (Or.inl (by norm_num))]; norm_num
      rw [intervalIntegral.integral_of_le (by norm_num)] at hi; rw [hi]; norm_num
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact Real.rpow_nonneg ht.1.le _
  have hsplit : Set.Icc (0 : ℝ) 1 ⊆ Set.Ico 0 x ∪ {x} ∪ Set.Ioc x 1 := by
    intro y hy
    rcases lt_trichotomy y x with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨hy.1, hlt⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨hgt, hy.2⟩
  let g : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (|x - y| ^ (-1 / 2 : ℝ))
  calc
    ∫⁻ y in Set.Icc (0 : ℝ) 1, g y
      ≤ ∫⁻ y in Set.Ico 0 x ∪ {x} ∪ Set.Ioc x 1, g y := lintegral_mono_set hsplit
    _ ≤ (∫⁻ y in Set.Ico 0 x, g y) + (∫⁻ y in ({x} : Set ℝ), g y) + (∫⁻ y in Set.Ioc x 1, g y) := by
        have hu1 : volume.restrict (Set.Ico 0 x ∪ {x} ∪ Set.Ioc x 1) ≤
            volume.restrict (Set.Ico 0 x ∪ {x}) + volume.restrict (Set.Ioc x 1) :=
          Measure.restrict_union_le _ _
        have hu2 : volume.restrict (Set.Ico 0 x ∪ {x}) + volume.restrict (Set.Ioc x 1) ≤
            volume.restrict (Set.Ico 0 x) + volume.restrict {x} + volume.restrict (Set.Ioc x 1) :=
          add_le_add (Measure.restrict_union_le _ _) le_rfl
        exact (lintegral_mono' (hu1.trans hu2) le_rfl).trans_eq
          (by rw [lintegral_add_measure, lintegral_add_measure])
    _ ≤ 2 + 0 + 2 := by
        refine add_le_add (add_le_add ?_ (by simp)) ?_
        · have h1 : Set.EqOn g (fun y => ENNReal.ofReal ((x - y) ^ (-1 / 2 : ℝ))) (Set.Ico 0 x) :=
            fun y hy => by simp [g, abs_of_pos (sub_pos.mpr hy.2)]
          rw [setLIntegral_congr_fun measurableSet_Ico h1]
          have hsub_ind : (fun y : ℝ => (Set.Ico 0 x).indicator (fun y => ENNReal.ofReal ((x - y) ^ (-1 / 2 : ℝ))) y) =
              fun y => (Set.Ioc 0 x).indicator (fun t => ENNReal.ofReal (t ^ (-1 / 2 : ℝ))) (x - y) := by
            ext y; by_cases hy : y ∈ Set.Ico 0 x
            · have hy' : x - y ∈ Set.Ioc 0 x := ⟨sub_pos.mpr hy.2, by linarith [hy.1]⟩; simp [hy, hy']
            · have hy' : x - y ∉ Set.Ioc 0 x := fun hmem => hy ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
              simp [hy, hy']
          rw [← lintegral_indicator measurableSet_Ico, hsub_ind,
            (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).lintegral_comp_emb
              (MeasurableEquiv.subLeft x).measurableEmbedding,
            lintegral_indicator measurableSet_Ioc]
          exact (lintegral_mono_set (Set.Ioc_subset_Ioc_right hx.2)).trans hIoc_val.le
        · have h2 : Set.EqOn g (fun y => ENNReal.ofReal ((y - x) ^ (-1 / 2 : ℝ))) (Set.Ioc x 1) :=
            fun y hy => by dsimp [g]; rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy.1)]
          rw [setLIntegral_congr_fun measurableSet_Ioc h2]
          have hsub_ind : (fun y : ℝ => (Set.Ioc x 1).indicator (fun y => ENNReal.ofReal ((y - x) ^ (-1 / 2 : ℝ))) y) =
              fun y => (Set.Ioc 0 (1 - x)).indicator (fun t => ENNReal.ofReal (t ^ (-1 / 2 : ℝ))) (y - x) := by
            ext y; by_cases hy : y ∈ Set.Ioc x 1
            · have hy' : y - x ∈ Set.Ioc 0 (1 - x) := ⟨sub_pos.mpr hy.1, sub_le_sub_right hy.2 x⟩
              simp [hy, hy']
            · have hy' : y - x ∉ Set.Ioc 0 (1 - x) := fun hmem => hy ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
              simp [hy, hy']
          have hadd : (fun y : ℝ => (Set.Ioc 0 (1 - x)).indicator (fun t => ENNReal.ofReal (t ^ (-1 / 2 : ℝ))) (y - x)) =
              fun y => (Set.Ioc 0 (1 - x)).indicator (fun t => ENNReal.ofReal (t ^ (-1 / 2 : ℝ))) (y + (-x)) := by
            simp only [sub_eq_add_neg]
          rw [← lintegral_indicator measurableSet_Ioc, hsub_ind, hadd,
            (measurePreserving_add_right (volume : Measure ℝ) (-x)).lintegral_comp_emb
              (MeasurableEquiv.addRight (-x)).measurableEmbedding,
            lintegral_indicator measurableSet_Ioc]
          exact (lintegral_mono_set (Set.Ioc_subset_Ioc_right (by linarith [hx.1]))).trans hIoc_val.le
    _ = 4 := by norm_num

private lemma logEnergyPos_fatSet_lt_top :
    let μ : Measure ℂ := (volume fatSet)⁻¹ • volume.restrict fatSet
    logEnergyPos μ < ⊤ := by
  intro μ
  have hμ_le : μ ≤ (volume fatSet)⁻¹ • volume.restrict fatSet := le_rfl
  have hnull := re_eq_null hμ_le
  have : IsFiniteMeasure μ := ⟨(hμ_le Set.univ).trans_lt (by
    simpa [Measure.smul_apply] using ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr volume_fatSet_pos) volume_fatSet_lt_top)⟩
  have hae : ∀ᵐ p ∂(μ.prod μ),
      (if p.1 = p.2 then ⊤ else ENNReal.ofReal (-Real.log ‖p.1 - p.2‖)) ≤
      2 * ENNReal.ofReal (|p.1.re - p.2.re| ^ (-1 / 2 : ℝ)) := by
    have h1 : ∀ᵐ p ∂(μ.prod μ), p.1.re ≠ p.2.re := ae_iff.mpr (by simpa using hnull)
    filter_upwards [h1] with p hre
    rw [if_neg (fun h => hre (congrArg Complex.re h))]
    have ht_pos : 0 < |p.1.re - p.2.re| := abs_pos.mpr (sub_ne_zero.mpr hre)
    have hlog1 : -Real.log ‖p.1 - p.2‖ ≤ -Real.log |p.1.re - p.2.re| :=
      neg_le_neg (Real.log_le_log ht_pos (Complex.abs_re_le_norm (p.1 - p.2)))
    have hlog2 : -Real.log |p.1.re - p.2.re| ≤ 2 * |p.1.re - p.2.re| ^ (-1 / 2 : ℝ) := by
      have hsub1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos (-1 / 2 : ℝ))
      rw [Real.log_rpow ht_pos] at hsub1
      linarith
    calc
      ENNReal.ofReal (-Real.log ‖p.1 - p.2‖)
        ≤ ENNReal.ofReal (2 * |p.1.re - p.2.re| ^ (-1 / 2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal (hlog1.trans hlog2)
      _ = 2 * ENNReal.ofReal (|p.1.re - p.2.re| ^ (-1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hle1 : logEnergyPos μ ≤
      2 * ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (|p.1.re - p.2.re| ^ (-1 / 2 : ℝ)) ∂(μ.prod μ) := by
    rw [logEnergyPos, ← lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
    exact lintegral_mono_ae hae
  let rect : Set ℂ := Complex.measurableEquivRealProd ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
  have hfat_rect : fatSet ⊆ rect := fun z hz => ⟨Set.sdiff_subset hz.1, Set.sdiff_subset hz.2⟩
  let ν : Measure ℂ := volume.restrict rect
  have hμ_ν : μ ≤ (volume fatSet)⁻¹ • ν := by
    have hres : volume.restrict fatSet ≤ volume.restrict rect := Measure.restrict_mono hfat_rect le_rfl
    refine Measure.le_intro fun s _ _ => ?_
    simp only [μ, ν, Measure.smul_apply, smul_eq_mul]
    have := hres s; gcongr
  have hprod_ν : μ.prod μ ≤ ((volume fatSet)⁻¹ * (volume fatSet)⁻¹) • (ν.prod ν) := by
    refine (Measure.prod_mono hμ_ν hμ_ν).trans ?_
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hrect_int : ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (|p.1.re - p.2.re| ^ (-1 / 2 : ℝ)) ∂(ν.prod ν) ≤ 4 := by
    have hmeas_g : Measurable (fun p : ℂ × ℂ => ENNReal.ofReal (|p.1.re - p.2.re| ^ (-1 / 2 : ℝ))) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_abs.comp (((Complex.continuous_re.comp continuous_fst).sub
          (Complex.continuous_re.comp continuous_snd)).measurable)).pow_const _)
    rw [lintegral_prod _ hmeas_g.aemeasurable]
    have hinner : ∀ z ∈ rect,
        ∫⁻ w : ℂ, ENNReal.ofReal (|z.re - w.re| ^ (-1 / 2 : ℝ)) ∂ν ≤ 4 := by
      intro z hz
      have hz_re : z.re ∈ Set.Icc (0 : ℝ) 1 := hz.1
      have hmp := Complex.volume_preserving_equiv_real_prod
      have heq_w : ∫⁻ w : ℂ, ENNReal.ofReal (|z.re - w.re| ^ (-1 / 2 : ℝ)) ∂ν =
          ∫⁻ q : ℝ × ℝ in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
            ENNReal.ofReal (|z.re - q.1| ^ (-1 / 2 : ℝ)) ∂volume := by
        have h := hmp.setLIntegral_comp_preimage_emb
          Complex.measurableEquivRealProd.measurableEmbedding
          (fun q : ℝ × ℝ => ENNReal.ofReal (|z.re - q.1| ^ (-1 / 2 : ℝ)))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
        simpa [ν, rect, Complex.measurableEquivRealProd_apply] using h
      rw [heq_w, Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hmeas_y : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (|z.re - q.1| ^ (-1 / 2 : ℝ))) :=
        ENNReal.measurable_ofReal.comp ((measurable_abs.comp (measurable_const.sub measurable_fst)).pow_const _)
      rw [lintegral_prod _ hmeas_y.aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, mul_one]
      exact lintegral_abs_sub_inv_sqrt_le z.re hz_re
    have hrect_vol : volume rect = 1 := by
      have h : volume (Complex.measurableEquivRealProd ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) =
          volume (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        Complex.volume_preserving_equiv_real_prod.measure_preimage
          (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
      change volume (Complex.measurableEquivRealProd ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) = 1
      rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
    calc
      ∫⁻ z : ℂ, ∫⁻ w : ℂ, ENNReal.ofReal (|z.re - w.re| ^ (-1 / 2 : ℝ)) ∂ν ∂ν
        ≤ ∫⁻ _ in rect, (4 : ℝ≥0∞) := by
          refine setLIntegral_mono' (isClosed_Icc.preimage Complex.continuous_re |>.inter
            (isClosed_Icc.preimage Complex.continuous_im) |>.measurableSet) hinner
      _ = 4 := by simp [hrect_vol]
  have hle2 : logEnergyPos μ ≤ 2 * (((volume fatSet)⁻¹ * (volume fatSet)⁻¹) * 4) := by
    calc
      logEnergyPos μ ≤ 2 * ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (|p.1.re - p.2.re| ^ (-1 / 2 : ℝ)) ∂(μ.prod μ) := hle1
      _ ≤ 2 * ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (|p.1.re - p.2.re| ^ (-1 / 2 : ℝ))
          ∂(((volume fatSet)⁻¹ * (volume fatSet)⁻¹) • (ν.prod ν)) := by gcongr
      _ = 2 * (((volume fatSet)⁻¹ * (volume fatSet)⁻¹) *
          ∫⁻ p : ℂ × ℂ, ENNReal.ofReal (|p.1.re - p.2.re| ^ (-1 / 2 : ℝ)) ∂(ν.prod ν)) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ 2 * (((volume fatSet)⁻¹ * (volume fatSet)⁻¹) * 4) := by gcongr
  have hinv_lt : (volume fatSet)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr volume_fatSet_pos
  exact hle2.trans_lt (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hinv_lt hinv_lt) (by norm_num)))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_182841.main) := by
  intro h
  let f : ℂ → ℝ := fun z => max 0 (1 - Metric.infDist z fatSet)
  have hf_cont : Continuous f :=
    continuous_const.max (continuous_const.sub (Metric.continuous_infDist_pt fatSet))
  have hf_nn : ∀ z, 0 ≤ f z := fun z => le_max_left _ _
  have hf_supp : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 4) ?_
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hinf : 1 ≤ Metric.infDist z fatSet := by
      refine (Metric.le_infDist nonempty_fatSet).mpr ?_
      intro w hw
      have hw_ball := fatSet_subset_closedBall hw
      rw [Metric.mem_closedBall, dist_zero_right] at hw_ball
      calc
        (1 : ℝ) ≤ 4 - 2 := by norm_num
        _ ≤ ‖z‖ - ‖w‖ := by linarith
        _ ≤ ‖z - w‖ := norm_sub_norm_le z w
        _ = dist z w := (dist_eq_norm z w).symm
    have hf0 : f z = 0 := max_eq_left (by linarith)
    exact hz hf0
  have hf_pre : f ⁻¹' Set.Ici 1 = fatSet := by
    ext z
    simp only [Set.mem_preimage, Set.mem_Ici, f, le_max_iff]
    constructor
    · rintro (hbad | hle)
      · linarith
      · have h0 : Metric.infDist z fatSet = 0 := le_antisymm (by linarith) Metric.infDist_nonneg
        have hcl : z ∈ closure fatSet := (Metric.mem_closure_iff_infDist_zero nonempty_fatSet).mpr h0
        rwa [isCompact_fatSet.isClosed.closure_eq] at hcl
    · intro hz
      right
      have hz_dist : Metric.infDist z fatSet = 0 := Metric.infDist_zero_of_mem hz
      linarith
  have hf_ne : (f ⁻¹' Set.Ici 1).Nonempty := by
    rw [hf_pre]
    exact nonempty_fatSet
  obtain ⟨S_n, hS_n, htend⟩ := h f hf_cont hf_supp hf_nn 1 one_pos hf_ne
  have hS_zero : (fun n => logCap (S_n n)) = fun _ => 0 := by
    funext n
    have hsub : S_n n ⊆ fatSet := by rw [← hf_pre]; exact (hS_n n).1
    rw [lipschitzBoundary_subset_fatSet_eq_empty hsub (hS_n n).2.2, logCap_empty]
  rw [hS_zero] at htend
  have hlim : (0 : ℝ) = logCap fatSet := by rw [← hf_pre]; exact tendsto_const_nhds_iff.mp htend
  let μ : Measure ℂ := (volume fatSet)⁻¹ • volume.restrict fatSet
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel volume_fatSet_pos.ne' volume_fatSet_lt_top.ne⟩
  have hμ_compl : μ fatSetᶜ = 0 := by simp [μ, Measure.smul_apply, isCompact_fatSet.measurableSet]
  have hex_pos : ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν fatSetᶜ = 0 ∧ logEnergyPos ν < ⊤ :=
    ⟨μ, hμ_prob, hμ_compl, logEnergyPos_fatSet_lt_top⟩
  have hcomp_pos : 0 < compactLogCap fatSet := by rw [compactLogCap, if_pos hex_pos]; exact Real.exp_pos _
  have hbdd : BddAbove {c : ℝ | ∃ K : Set ℂ, K ⊆ fatSet ∧ IsCompact K ∧ c = compactLogCap K} := by
    refine ⟨Real.exp (Real.log 4), ?_⟩
    rintro c ⟨K, hK_sub, _, rfl⟩
    by_cases hexK : ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ logEnergyPos ν < ⊤
    · rw [compactLogCap, if_pos hexK]
      apply Real.exp_le_exp.mpr
      have hne_set : {I : EReal | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧
          logEnergyPos ν < ⊤ ∧ I = logEnergy ν}.Nonempty := by
        obtain ⟨ν, h1, h2, h3⟩ := hexK
        exact ⟨logEnergy ν, ν, h1, h2, h3, rfl⟩
      have hlb : ∀ I ∈ {I : EReal | ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧
          logEnergyPos ν < ⊤ ∧ I = logEnergy ν}, (-((Real.log 4 : ℝ) : EReal)) ≤ I := by
        rintro I ⟨ν, hν_prob, hν_compl, hν_fin, rfl⟩
        have hneg_le : logEnergyNeg ν ≤ Real.log 4 := by
          have hprod_compl : (ν.prod ν) (K ×ˢ K)ᶜ = 0 := by
            have hsub : (K ×ˢ K)ᶜ ⊆ (Kᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ Kᶜ) := by
              rintro ⟨z, w⟩ hzw
              by_cases hz : z ∈ K
              · exact Or.inr ⟨trivial, fun hw => hzw ⟨hz, hw⟩⟩
              · exact Or.inl ⟨hz, trivial⟩
            refine measure_mono_null hsub (measure_union_null ?_ ?_)
            · rw [Measure.prod_prod, hν_compl, zero_mul]
            · rw [Measure.prod_prod, hν_compl, mul_zero]
          have hae_le : ∀ᵐ p ∂(ν.prod ν), max 0 (Real.log ‖p.1 - p.2‖) ≤ Real.log 4 := by
            have hmem : ∀ᵐ p ∂(ν.prod ν), p ∈ K ×ˢ K := ae_iff.mpr hprod_compl
            filter_upwards [hmem] with p hp
            refine max_le (Real.log_nonneg (by norm_num)) ?_
            have h1 := fatSet_subset_closedBall (hK_sub hp.1)
            have h2 := fatSet_subset_closedBall (hK_sub hp.2)
            rw [Metric.mem_closedBall, dist_zero_right] at h1 h2
            by_cases h0 : ‖p.1 - p.2‖ = 0
            · rw [h0, Real.log_zero]; exact Real.log_nonneg (by norm_num)
            · refine Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) ?_
              exact (norm_sub_le _ _).trans (by linarith)
          have hInt_const : Integrable (fun _ : ℂ × ℂ => Real.log 4) (ν.prod ν) := integrable_const _
          have hInt_neg : Integrable (fun p : ℂ × ℂ => max 0 (Real.log ‖p.1 - p.2‖)) (ν.prod ν) := by
            refine hInt_const.mono' ?_ ?_
            · exact ((measurable_const.max (Real.measurable_log.comp
                (continuous_fst.sub continuous_snd).norm.measurable)).aestronglyMeasurable)
            · filter_upwards [hae_le] with p hp
              rw [Real.norm_of_nonneg (le_max_left _ _)]
              exact hp
          calc
            logEnergyNeg ν ≤ ∫ _ : ℂ × ℂ, Real.log 4 ∂(ν.prod ν) :=
              integral_mono_ae hInt_neg hInt_const hae_le
            _ = Real.log 4 := by
              rw [integral_const, measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod,
                hν_prob.measure_univ]; simp
        have h1 : (-((Real.log 4 : ℝ) : EReal)) = (0 : EReal) - ((Real.log 4 : ℝ) : EReal) := by
          norm_num
        rw [h1]
        exact EReal.sub_le_sub (by positivity) (EReal.coe_le_coe_iff.mpr hneg_le)
      have hsInf_lb : (-((Real.log 4 : ℝ) : EReal)) ≤ sInf {I : EReal | ∃ ν : Measure ℂ,
          IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ logEnergyPos ν < ⊤ ∧ I = logEnergy ν} :=
        le_sInf hlb
      have hsInf_ub : sInf {I : EReal | ∃ ν : Measure ℂ,
          IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ logEnergyPos ν < ⊤ ∧ I = logEnergy ν} < ⊤ := by
        obtain ⟨I₀, hI₀⟩ := hne_set
        refine (sInf_le hI₀).trans_lt ?_
        rcases hI₀ with ⟨ν, _, _, hfin, rfl⟩
        obtain ⟨r, hpos⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
        rw [logEnergy, ← hpos]
        change ((r : ℝ) : EReal) - (logEnergyNeg ν : EReal) < ⊤
        rw [← EReal.coe_sub]
        exact EReal.coe_lt_top _
      have htoReal : -Real.log 4 ≤ (sInf {I : EReal | ∃ ν : Measure ℂ,
          IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧ logEnergyPos ν < ⊤ ∧ I = logEnergy ν}).toReal := by
        rw [← EReal.toReal_coe (-Real.log 4)]
        exact EReal.toReal_le_toReal hsInf_lb (EReal.coe_ne_bot _) hsInf_ub.ne
      linarith
    · rw [compactLogCap, if_neg hexK]
      positivity
  have hle_cap : compactLogCap fatSet ≤ logCap fatSet :=
    le_csSup hbdd ⟨fatSet, Set.Subset.rfl, isCompact_fatSet, rfl⟩
  linarith
