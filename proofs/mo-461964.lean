import OMAStatements.S_mo_461964
import Mathlib

open OMA.S_mo_461964
open Set MeasureTheory
open scoped ENNReal

private lemma integrable_of_memLp_two_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    IntegrableOn f (Ioc 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  exact hf.integrable (by norm_num)

private lemma continuousOn_intervalIntegral_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T) volume) :
    ContinuousOn (fun t ↦ ∫ s in 0..t, f s) (Icc 0 T) := by
  have hf' : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hf
  have hcont : ContinuousOn (fun t ↦ ∫ s in 0..t, f s) (uIcc 0 T) :=
    intervalIntegral.continuousOn_primitive_interval' hf' left_mem_uIcc
  rwa [uIcc_of_le hT] at hcont

private lemma continuousOn_primitive_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) (a : E) {f : ℝ → E}
    (hf : IntegrableOn f (Ioc 0 T) volume) :
    ContinuousOn (primitive a f) (Icc 0 T) :=
  continuousOn_const.add (continuousOn_intervalIntegral_Icc hT hf)

private lemma memLp_two_clm_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ} (B : E →L[ℝ] F →L[ℝ] G)
    {du : ℝ → E} {v : ℝ → F}
    (hdu : MemLp du 2 (volume.restrict (Ioc 0 T)))
    (hv : ContinuousOn v (Icc 0 T)) :
    MemLp (fun t ↦ B (du t) (v t)) 2 (volume.restrict (Ioc 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Ioc 0 T)) :=
    (hv.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hmeas : AEStronglyMeasurable (fun t ↦ B (du t) (v t)) (volume.restrict (Ioc 0 T)) :=
    B.continuous₂.comp_aestronglyMeasurable (hdu.aestronglyMeasurable.prodMk hv_meas)
  refine hdu.of_le_mul (c := ‖B‖ * max C 0) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hvt : ‖v t‖ ≤ max C 0 := (hC t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
  calc
    ‖B (du t) (v t)‖ ≤ ‖B‖ * ‖du t‖ * ‖v t‖ := B.le_opNorm₂ (du t) (v t)
    _ ≤ ‖B‖ * ‖du t‖ * max C 0 := by gcongr
    _ = (‖B‖ * max C 0) * ‖du t‖ := by ring

private lemma ibp_primitive_Ioc {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (B : E →L[ℝ] F →L[ℝ] G) (a : E) (b : F)
    {du : ℝ → E} {dv : ℝ → F} {t : ℝ} (ht : 0 ≤ t)
    (hdu : IntegrableOn du (Ioc 0 t) volume)
    (hdv : IntegrableOn dv (Ioc 0 t) volume) :
    B (primitive a du t) (primitive b dv t) - B a b =
      ∫ s in 0..t, (B (du s) (primitive b dv s) + B (primitive a du s) (dv s)) := by
  let U : ℝ → E := fun s ↦ ∫ r in 0..s, du r
  let V : ℝ → F := fun s ↦ ∫ r in 0..s, dv r
  have hU_eq : ∀ s, primitive a du s = a + U s := fun _ ↦ rfl
  have hV_eq : ∀ s, primitive b dv s = b + V s := fun _ ↦ rfl
  have hU_int_s : ∀ s ∈ Ioc 0 t, IntegrableOn du (Ioc 0 s) volume :=
    fun s hs ↦ hdu.mono_set (Ioc_subset_Ioc_right hs.2)
  have hV_int_s : ∀ s ∈ Ioc 0 t, IntegrableOn dv (Ioc 0 s) volume :=
    fun s hs ↦ hdv.mono_set (Ioc_subset_Ioc_right hs.2)
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ B (du p.1) (dv p.2)) (μ.prod μ) := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ du p.1) (μ.prod μ) :=
      hdu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ dv p.2) (μ.prod μ) :=
      hdv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hpair : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (du p.1, dv p.2)) (μ.prod μ) :=
      h1.prodMk h2
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ B (du p.1) (dv p.2)) (μ.prod μ) :=
      B.continuous₂.comp_aestronglyMeasurable hpair
    have hnorm : Integrable (fun p : ℝ × ℝ ↦ ‖B‖ * (‖du p.1‖ * ‖dv p.2‖)) (μ.prod μ) :=
      (hdu.norm.mul_prod hdv.norm).const_mul ‖B‖
    refine hnorm.mono' hmeas ?_
    filter_upwards with p
    calc
      ‖B (du p.1) (dv p.2)‖ ≤ ‖B‖ * ‖du p.1‖ * ‖dv p.2‖ := B.le_opNorm₂ _ _
      _ = ‖B‖ * (‖du p.1‖ * ‖dv p.2‖) := by ring
  have htotal : (∫ p : ℝ × ℝ, B (du p.1) (dv p.2) ∂(μ.prod μ)) = B (U t) (V t) := by
    rw [integral_prod _ hprod_int]
    have hinner : ∀ s, (∫ r, B (du s) (dv r) ∂μ) = B (du s) (V t) := by
      intro s
      dsimp only [μ, V]
      rw [(B (du s)).integral_comp_comm hdv, intervalIntegral.integral_of_le ht]
    simp_rw [hinner]
    dsimp only [μ, U]
    have hflip : (fun s ↦ B (du s) (V t)) = (fun s ↦ (B.flip (V t)) (du s)) := rfl
    rw [hflip, (B.flip (V t)).integral_comp_comm hdu, ContinuousLinearMap.flip_apply,
      intervalIntegral.integral_of_le ht]
  let A₁ : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  let A₂ : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hA₁_m : MeasurableSet A₁ := measurableSet_le measurable_snd measurable_fst
  have hA₂_m : MeasurableSet A₂ := measurableSet_lt measurable_fst measurable_snd
  have hdisj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    intro p h1 h2
    simp only [A₁, A₂, Set.mem_ofPred_eq] at h1 h2
    exact not_le_of_gt h2 h1
  have huniv : A₁ ∪ A₂ = Set.univ := by
    ext p
    simp [A₁, A₂, le_or_gt]
  have hsplit : (∫ p : ℝ × ℝ, B (du p.1) (dv p.2) ∂(μ.prod μ)) =
      (∫ p in A₁, B (du p.1) (dv p.2) ∂(μ.prod μ)) +
      (∫ p in A₂, B (du p.1) (dv p.2) ∂(μ.prod μ)) := by
    rw [← setIntegral_univ (μ := μ.prod μ) (f := fun p : ℝ × ℝ ↦ B (du p.1) (dv p.2)),
      ← huniv, setIntegral_union hdisj hA₂_m hprod_int.integrableOn hprod_int.integrableOn]
  have hI₁ : (∫ p in A₁, B (du p.1) (dv p.2) ∂(μ.prod μ)) =
      ∫ s in Ioc 0 t, B (du s) (V s) := by
    rw [← integral_indicator hA₁_m, integral_prod _ (hprod_int.indicator hA₁_m)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsub : μ.restrict (Iic s) = volume.restrict (Ioc 0 s) := by
      dsimp only [μ]
      rw [Measure.restrict_restrict measurableSet_Iic]
      congr 1
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩
    have hind : (∫ r, A₁.indicator (fun p : ℝ × ℝ ↦ B (du p.1) (dv p.2)) (s, r) ∂μ) =
        ∫ r in Iic s, B (du s) (dv r) ∂μ := by
      rw [← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      simp [Set.indicator, A₁]
    have hcomm : (∫ r in Ioc 0 s, B (du s) (dv r)) =
        B (du s) (∫ r in Ioc 0 s, dv r) :=
      (B (du s)).integral_comp_comm (hV_int_s s hs)
    have hVs : (∫ r in Ioc 0 s, dv r) = V s := by
      dsimp only [V]
      rw [intervalIntegral.integral_of_le hs.1.le]
    rw [hind, hsub, hcomm, hVs]
  have hI₂ : (∫ p in A₂, B (du p.1) (dv p.2) ∂(μ.prod μ)) =
      ∫ r in Ioc 0 t, B (U r) (dv r) := by
    rw [← integral_indicator hA₂_m, integral_prod_symm _ (hprod_int.indicator hA₂_m)]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hsub : μ.restrict (Iio r) = volume.restrict (Ioo 0 r) := by
      dsimp only [μ]
      rw [Measure.restrict_restrict measurableSet_Iio]
      congr 1
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hr.2⟩⟩
    have hind : (∫ s, A₂.indicator (fun p : ℝ × ℝ ↦ B (du p.1) (dv p.2)) (s, r) ∂μ) =
        ∫ s in Iio r, B (du s) (dv r) ∂μ := by
      rw [← integral_indicator measurableSet_Iio]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      simp [Set.indicator, A₂]
    have hdu_oo : IntegrableOn du (Ioo 0 r) volume :=
      (hU_int_s r hr).mono_set Ioo_subset_Ioc_self
    have hU_r : (∫ s in Ioo 0 r, du s) = U r := by
      dsimp only [U]
      rw [intervalIntegral.integral_of_le hr.1.le, setIntegral_congr_set Ioo_ae_eq_Ioc]
    have hcomm : (∫ s in Ioo 0 r, B (du s) (dv r)) =
        (B.flip (dv r)) (∫ s in Ioo 0 r, du s) := by
      have hflip : (fun s ↦ B (du s) (dv r)) = (fun s ↦ (B.flip (dv r)) (du s)) := rfl
      rw [hflip, (B.flip (dv r)).integral_comp_comm hdu_oo]
    rw [hind, hsub, hcomm, hU_r]
    rfl
  have hUV : B (U t) (V t) =
      (∫ s in Ioc 0 t, B (du s) (V s)) + (∫ r in Ioc 0 t, B (U r) (dv r)) := by
    rw [← htotal, hsplit, hI₁, hI₂]
  have hU_cont : ContinuousOn U (Icc 0 t) := continuousOn_intervalIntegral_Icc ht hdu
  have hV_cont : ContinuousOn V (Icc 0 t) := continuousOn_intervalIntegral_Icc ht hdv
  have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := ⟨by simp⟩
  have hB1 : IntervalIntegrable (fun s ↦ B (du s) b) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (B.flip b).integrable_comp hdu
  have hB2 : IntervalIntegrable (fun s ↦ B a (dv s)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (B a).integrable_comp hdv
  have hB3 : IntervalIntegrable (fun s ↦ B (du s) (V s)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hV_cont
    have hV_meas : AEStronglyMeasurable V (volume.restrict (Ioc 0 t)) :=
      (hV_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hm : AEStronglyMeasurable (fun s ↦ B (du s) (V s)) (volume.restrict (Ioc 0 t)) :=
      B.continuous₂.comp_aestronglyMeasurable (hdu.aestronglyMeasurable.prodMk hV_meas)
    refine (hdu.norm.const_mul (‖B‖ * max C 0)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hVs : ‖V s‖ ≤ max C 0 := (hC s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _)
    calc
      ‖B (du s) (V s)‖ ≤ ‖B‖ * ‖du s‖ * ‖V s‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * ‖du s‖ * max C 0 := by gcongr
      _ = ‖B‖ * max C 0 * ‖du s‖ := by ring
  have hB4 : IntervalIntegrable (fun s ↦ B (U s) (dv s)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
    have hU_meas : AEStronglyMeasurable U (volume.restrict (Ioc 0 t)) :=
      (hU_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hm : AEStronglyMeasurable (fun s ↦ B (U s) (dv s)) (volume.restrict (Ioc 0 t)) :=
      B.continuous₂.comp_aestronglyMeasurable (hU_meas.prodMk hdv.aestronglyMeasurable)
    refine (hdv.norm.const_mul (‖B‖ * max C 0)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hUs : ‖U s‖ ≤ max C 0 := (hC s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _)
    calc
      ‖B (U s) (dv s)‖ ≤ ‖B‖ * ‖U s‖ * ‖dv s‖ := B.le_opNorm₂ _ _
      _ ≤ ‖B‖ * max C 0 * ‖dv s‖ := by gcongr
  have hInt1 : (∫ s in 0..t, B (du s) (primitive b dv s)) =
      B (U t) b + ∫ s in Ioc 0 t, B (du s) (V s) := by
    have hfun : (fun s ↦ B (du s) (primitive b dv s)) =
        (fun s ↦ B (du s) b + B (du s) (V s)) := by
      ext s; simp only [hV_eq, map_add]
    rw [hfun, intervalIntegral.integral_add hB1 hB3, intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le ht]
    congr 1
    dsimp only [U]
    rw [intervalIntegral.integral_of_le ht]
    exact (B.flip b).integral_comp_comm hdu
  have hInt2 : (∫ s in 0..t, B (primitive a du s) (dv s)) =
      B a (V t) + ∫ s in Ioc 0 t, B (U s) (dv s) := by
    have hfun : (fun s ↦ B (primitive a du s) (dv s)) =
        (fun s ↦ B a (dv s) + B (U s) (dv s)) := by
      ext s; simp only [hU_eq, map_add, add_apply]
    rw [hfun, intervalIntegral.integral_add hB2 hB4, intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le ht]
    congr 1
    dsimp only [V]
    rw [intervalIntegral.integral_of_le ht]
    exact (B a).integral_comp_comm hdv
  have hB13 : IntervalIntegrable (fun s ↦ B (du s) (primitive b dv s)) volume 0 t := by
    have hfun : (fun s ↦ B (du s) (primitive b dv s)) =
        (fun s ↦ B (du s) b + B (du s) (V s)) := by
      ext s; simp only [hV_eq, map_add]
    rw [hfun]
    exact hB1.add hB3
  have hB24 : IntervalIntegrable (fun s ↦ B (primitive a du s) (dv s)) volume 0 t := by
    have hfun : (fun s ↦ B (primitive a du s) (dv s)) =
        (fun s ↦ B a (dv s) + B (U s) (dv s)) := by
      ext s; simp only [hU_eq, map_add, add_apply]
    rw [hfun]
    exact hB2.add hB4
  rw [intervalIntegral.integral_add hB13 hB24, hInt1, hInt2]
  have hLHS : B (primitive a du t) (primitive b dv t) - B a b =
      B (U t) b + B a (V t) + B (U t) (V t) := by
    simp only [hU_eq, hV_eq, map_add, add_apply]
    abel
  rw [hLHS, hUV]
  abel

private lemma clm_product_rule {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (B : E →L[ℝ] F →L[ℝ] G) {T : ℝ} (hT : 0 < T) (a : E) (b : F)
    {du : ℝ → E} {dv : ℝ → F}
    (hdu : MemLp du 2 (volume.restrict (Ioc 0 T)))
    (hdv : MemLp dv 2 (volume.restrict (Ioc 0 T))) :
    let u := primitive a du
    let v := primitive b dv
    IsPrimitive T (fun t ↦ B (u t) (v t))
      (fun t ↦ B (du t) (v t) + B (u t) (dv t)) ∧
    (∫ t in 0..T, B (du t) (v t)) =
      B (u T) (v T) - B (u 0) (v 0) - ∫ t in 0..T, B (u t) (dv t) := by
  intro u v
  have hdu_int : IntegrableOn du (Ioc 0 T) volume := integrable_of_memLp_two_Ioc hdu
  have hdv_int : IntegrableOn dv (Ioc 0 T) volume := integrable_of_memLp_two_Ioc hdv
  have hu_cont : ContinuousOn u (Icc 0 T) := continuousOn_primitive_Icc hT.le a hdu_int
  have hv_cont : ContinuousOn v (Icc 0 T) := continuousOn_primitive_Icc hT.le b hdv_int
  have hm1 : MemLp (fun t ↦ B (du t) (v t)) 2 (volume.restrict (Ioc 0 T)) :=
    memLp_two_clm_comp B hdu hv_cont
  have hm2 : MemLp (fun t ↦ B (u t) (dv t)) 2 (volume.restrict (Ioc 0 T)) :=
    memLp_two_clm_comp B.flip hdv hu_cont
  have hu0 : u 0 = a := by simp [u, primitive]
  have hv0 : v 0 = b := by simp [v, primitive]
  have hibp : ∀ t ∈ Icc 0 T,
      B (u t) (v t) - B (u 0) (v 0) =
        ∫ s in 0..t, (B (du s) (v s) + B (u s) (dv s)) := by
    intro t ht
    rw [hu0, hv0]
    exact ibp_primitive_Ioc B a b ht.1
      (hdu_int.mono_set (Ioc_subset_Ioc_right ht.2))
      (hdv_int.mono_set (Ioc_subset_Ioc_right ht.2))
  refine ⟨⟨hm1.add hm2, fun t ht ↦ ?_⟩, ?_⟩
  · dsimp only [primitive]
    rw [← hibp t ht]
    abel
  · have hT_mem : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
    have h1 : IntervalIntegrable (fun t ↦ B (du t) (v t)) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact integrable_of_memLp_two_Ioc hm1
    have h2 : IntervalIntegrable (fun t ↦ B (u t) (dv t)) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact integrable_of_memLp_two_Ioc hm2
    have hsum := hibp T hT_mem
    rw [intervalIntegral.integral_add h1 h2] at hsum
    exact eq_sub_of_add_eq hsum.symm

theorem OMA.solution : type_of% @OMA.S_mo_461964.main := by
  intro n Ω _ T hT a b du dv hdu hdv
  exact clm_product_rule (spatialMul Ω) hT a b hdu hdv
