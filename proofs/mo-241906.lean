import OMAStatements.S_mo_241906

open MeasureTheory Filter Topology ENNReal ProbabilityTheory

namespace OMA.Proof_mo_241906

lemma halfspace_convex :
    Convex ℝ ({x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0}) := by
  intro x hx y hy a b ha hb _
  change (a • x + b • y) 0 + (a • x + b • y) 1 ≤ 0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hx' : x 0 + x 1 ≤ 0 := hx
  have hy' : y 0 + y 1 ≤ 0 := hy
  nlinarith

lemma halfspace_closed :
    IsClosed ({x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0}) :=
  isClosed_le ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)) continuous_const

lemma halfspace_interior_nonempty :
    (interior ({x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0})).Nonempty := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
  refine ⟨x₀, mem_interior.mpr ⟨{x | x 0 + x 1 < 0}, fun x hx => show x 0 + x 1 ≤ 0 from le_of_lt hx, ?_, ?_⟩⟩
  · exact isOpen_lt ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)) continuous_const
  · change x₀ 0 + x₀ 1 < 0
    simp [x₀]

lemma halfspace_frontier_subset :
    frontier ({x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0}) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 0} := by
  intro x hx
  rw [halfspace_closed.frontier_eq] at hx
  have hxA : x 0 + x 1 ≤ 0 := hx.1
  have hx_not_lt : ¬ (x 0 + x 1 < 0) := by
    intro hlt
    apply hx.2
    refine mem_interior.mpr ⟨{y | y 0 + y 1 < 0}, fun y hy => show y 0 + y 1 ≤ 0 from le_of_lt hy, ?_, hlt⟩
    exact isOpen_lt ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)) continuous_const
  change x 0 + x 1 = 0
  linarith

lemma surfaceMeasure_two :
    OMA.S_mo_241906.surfaceMeasure 2 = μH[1] := by
  unfold OMA.S_mo_241906.surfaceMeasure
  simp only [Nat.cast_ofNat]
  have h1 : ((2 : ℝ) - 1) = 1 := by norm_num
  have hgamma : Real.Gamma (1 / 2 + 1) = (1 / 2 : ℝ) * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hconst :
      Real.pi ^ (((2 : ℝ) - 1) / 2) / Real.Gamma (((2 : ℝ) - 1) / 2 + 1) /
          2 ^ ((2 : ℝ) - 1) = 1 := by
    rw [h1, hgamma, ← Real.sqrt_eq_rpow, Real.rpow_one]
    have hpi : √Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp [hpi]
  rw [hconst, h1, ENNReal.ofReal_one, one_smul]

noncomputable def lineMap (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[t / √2, -t / √2]

lemma lineMap_isometry : Isometry lineMap := by
  refine Isometry.of_dist_eq fun t s => ?_
  rw [EuclideanSpace.dist_eq, Real.dist_eq, Fin.sum_univ_two]
  simp only [lineMap, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcalc : |t / √2 - s / √2| ^ 2 + |-t / √2 - -s / √2| ^ 2 = (t - s) ^ 2 := by
    rw [sq_abs, sq_abs]
    have hsub1 : t / √2 - s / √2 = (t - s) / √2 := by ring
    have hsub2 : -t / √2 - -s / √2 = -(t - s) / √2 := by ring
    rw [hsub1, hsub2, div_pow, div_pow, neg_sq, h2]
    ring
  rw [hcalc, Real.sqrt_sq_eq_abs]

lemma lineMap_range :
    Set.range lineMap = {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 0} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    simp [lineMap]
    ring
  · intro hx
    refine ⟨x 0 * √2, ?_⟩
    have h2 : √2 ≠ 0 := by positivity
    ext i
    fin_cases i
    · simp [lineMap, h2]
    · simp [lineMap]
      have hdiv : -(x 0 * √2) / √2 = -x 0 := by field_simp [h2]
      rw [hdiv]
      linarith [show x 0 + x 1 = 0 from hx]

lemma hausdorff_restrict_lineMap :
    (μH[(1 : ℝ)] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Set.range lineMap) =
      Measure.map lineMap volume := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.map_apply lineMap_isometry.continuous.measurable hs]
  rw [← Set.image_preimage_eq_inter_range]
  rw [lineMap_isometry.hausdorffMeasure_image (Or.inl (by norm_num)) (lineMap ⁻¹' s)]
  rw [MeasureTheory.hausdorffMeasure_real]

lemma rhs_le_bound :
    ∫⁻ x in frontier ({x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0}),
        ENNReal.ofReal (OMA.S_mo_241906.gaussDensity 2 x) ∂OMA.S_mo_241906.surfaceMeasure 2 ≤
      ENNReal.ofReal (1 / √(2 * Real.pi)) := by
  rw [surfaceMeasure_two]
  calc
    ∫⁻ x in frontier ({x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0}),
        ENNReal.ofReal (OMA.S_mo_241906.gaussDensity 2 x) ∂μH[1]
      ≤ ∫⁻ x in Set.range lineMap,
          ENNReal.ofReal (OMA.S_mo_241906.gaussDensity 2 x) ∂μH[1] := by
        refine lintegral_mono_set ?_
        rw [lineMap_range]
        exact halfspace_frontier_subset
    _ = ∫⁻ t : ℝ, ENNReal.ofReal (OMA.S_mo_241906.gaussDensity 2 (lineMap t)) := by
        rw [hausdorff_restrict_lineMap]
        refine lintegral_map ?_ lineMap_isometry.continuous.measurable
        refine Measurable.ennreal_ofReal ?_
        unfold OMA.S_mo_241906.gaussDensity
        exact measurable_const.mul
          (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 2)).measurable
    _ = ∫⁻ t : ℝ, ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
        refine lintegral_congr fun t => ?_
        unfold OMA.S_mo_241906.gaussDensity
        simp only [Nat.cast_ofNat]
        have hnorm : ‖lineMap t‖ ^ 2 = t ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [lineMap, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
          have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          rw [div_pow, div_pow, neg_sq, h2]
          ring
        have hpow : (2 * Real.pi) ^ (-(2 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
          norm_num [Real.rpow_neg_one]
        rw [hnorm, hpow]
        congr 2
        ring_nf
    _ = ENNReal.ofReal (∫ t : ℝ, (2 * Real.pi)⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
        symm
        refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
        · exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
        · exact ae_of_all _ fun t => by positivity
    _ = ENNReal.ofReal (1 / √(2 * Real.pi)) := by
        rw [integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
        congr 1
        have hpi : 0 < 2 * Real.pi := by positivity
        have hsqrt : √(2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi)
        have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
        rw [hdiv]
        calc
          (2 * Real.pi)⁻¹ * √(2 * Real.pi)
            = √(2 * Real.pi) / (√(2 * Real.pi) * √(2 * Real.pi)) := by
              rw [Real.mul_self_sqrt hpi.le]; ring
          _ = 1 / √(2 * Real.pi) := by field_simp [hsqrt]

lemma strip_subset_lpNbhd_diff {ε : ℝ} (hε : 0 < ε) :
    {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 + y 1 ∧ y 0 + y 1 ≤ 2 * ε} ⊆
      OMA.S_mo_241906.lpNbhd ⊤ {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0} ε \
        {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0} := by
  intro y ⟨hy_pos, hy_le⟩
  refine ⟨⟨!₂[y 0 - ε, y 1 - ε], ?_, ?_⟩, ?_⟩
  · change (y 0 - ε) + (y 1 - ε) ≤ 0
    linarith
  · unfold OMA.S_mo_241906.lpDist
    rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i => ?_
    fin_cases i
    · simp [Real.norm_eq_abs, abs_le]; linarith
    · simp [Real.norm_eq_abs, abs_le]; linarith
  · change ¬ (y 0 + y 1 ≤ 0)
    linarith

lemma stdGaussian_strip_eq {ε : ℝ} :
    stdGaussian (EuclideanSpace ℝ (Fin 2))
        {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 + y 1 ∧ y 0 + y 1 ≤ 2 * ε} =
      gaussianReal 0 1 (Set.Ioc 0 (√2 * ε)) := by
  let w0 : EuclideanSpace ℝ (Fin 2) := !₂[1 / √2, 1 / √2]
  let w1 : EuclideanSpace ℝ (Fin 2) := !₂[1 / √2, -1 / √2]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![w0, w1]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_ne : √2 ≠ 0 := by positivity
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · rw [if_pos rfl, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v, w0, h2]
      norm_num
    · rw [if_neg (by decide)]
      simp [v, w0, w1, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    · rw [if_neg (by decide)]
      simp [v, w0, w1, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    · rw [if_pos rfl, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v, w1, h2]
      norm_num
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![((x 0 + x 1) / √2), ((x 0 - x 1) / √2)], ?_⟩
    rw [Fin.sum_univ_two]
    ext i
    fin_cases i <;>
      simp [v, w0, w1] <;> field_simp [h2_ne] <;> ring_nf <;> simp [h2]
  let b' : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := OrthonormalBasis.mk hon hsp
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃ Fin 2 := finCongr hdim
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))).equiv b' e
  have hmap : Measure.map R (stdGaussian (EuclideanSpace ℝ (Fin 2))) =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) :=
    stdGaussian_map R
  have hset : MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 + y 1 ∧ y 0 + y 1 ≤ 2 * ε} := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt measurable_const
        ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)).measurable
    · exact measurableSet_le
        ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)).measurable
        measurable_const
  rw [← hmap, Measure.map_apply R.continuous.measurable hset]
  unfold stdGaussian
  have hlin_meas : Measurable (fun x : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ =>
      ∑ i, x i • stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)) i) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact (measurable_pi_apply i).smul_const _
  rw [Measure.map_apply hlin_meas (hset.preimage R.continuous.measurable)]
  have hpre :
      (fun x : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) → ℝ =>
          ∑ i, x i • stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)) i) ⁻¹'
        (R ⁻¹' {y : EuclideanSpace ℝ (Fin 2) | 0 < y 0 + y 1 ∧ y 0 + y 1 ≤ 2 * ε}) =
      Function.eval (e.symm 0) ⁻¹' Set.Ioc 0 (√2 * ε) := by
    ext c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
    have hRc :
        R (∑ i, c i • stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2)) i) =
          c (e.symm 0) • w0 + c (e.symm 1) • w1 := by
      simp only [R, map_sum, map_smul, OrthonormalBasis.equiv_apply]
      rw [Fintype.sum_equiv e _ (fun j => c (e.symm j) • b' j) (fun i => by simp)]
      rw [Fin.sum_univ_two]
      dsimp only [b']
      rw [OrthonormalBasis.coe_mk]
      simp [v]
    have hsum : (c (e.symm 0) • w0 + c (e.symm 1) • w1) 0 +
        (c (e.symm 0) • w0 + c (e.symm 1) • w1) 1 = c (e.symm 0) * √2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w0, w1,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h12 : (1 : ℝ) / √2 + 1 / √2 = √2 := by
        field_simp [h2_ne]
        linarith [h2]
      calc
        c (e.symm 0) * (1 / √2) + c (e.symm 1) * (1 / √2) +
            (c (e.symm 0) * (1 / √2) + c (e.symm 1) * (-1 / √2))
          = c (e.symm 0) * (1 / √2 + 1 / √2) := by ring
        _ = c (e.symm 0) * √2 := by rw [h12]
    rw [hRc, hsum]
    have hsqrt_pos : 0 < √2 := by positivity
    constructor
    · rintro ⟨hpos, hle⟩
      refine ⟨mul_pos_iff.mp hpos |>.elim (fun h => h.1)
        (fun h => absurd hsqrt_pos (not_lt.mpr h.2.le)), ?_⟩
      refine le_of_mul_le_mul_right ?_ hsqrt_pos
      calc
        c (e.symm 0) * √2 ≤ 2 * ε := hle
        _ = √2 * ε * √2 := by
          calc
            2 * ε = (√2) ^ 2 * ε := by rw [h2]
            _ = √2 * ε * √2 := by ring
    · rintro ⟨hpos, hle⟩
      refine ⟨mul_pos hpos hsqrt_pos, ?_⟩
      calc
        c (e.symm 0) * √2 ≤ √2 * ε * √2 := mul_le_mul_of_nonneg_right hle hsqrt_pos.le
        _ = (√2) ^ 2 * ε := by ring
        _ = 2 * ε := by rw [h2]
  rw [hpre]
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) => gaussianReal (0 : ℝ) 1)
    (e.symm 0)).measure_preimage measurableSet_Ioc.nullMeasurableSet

lemma lhs_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ENNReal.ofReal ((15 / 16 : ℝ) * √2 / √(2 * Real.pi)) ≤
      stdGaussian (EuclideanSpace ℝ (Fin 2))
          (OMA.S_mo_241906.lpNbhd ⊤ {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0} ε \
            {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0}) /
        ENNReal.ofReal ε := by
  have h1 :
      gaussianReal 0 1 (Set.Ioc 0 (√2 * ε)) ≤
        stdGaussian (EuclideanSpace ℝ (Fin 2))
          (OMA.S_mo_241906.lpNbhd ⊤ {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0} ε \
            {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0}) := by
    rw [← stdGaussian_strip_eq]
    exact measure_mono (strip_subset_lpNbhd_diff hε0)
  have h2 :
      ENNReal.ofReal ((15 / 16 : ℝ) * √2 / √(2 * Real.pi)) * ENNReal.ofReal ε ≤
        gaussianReal 0 1 (Set.Ioc 0 (√2 * ε)) := by
    rw [gaussianReal_apply 0 one_ne_zero (Set.Ioc 0 (√2 * ε))]
    have hconst_le :
        ∀ x ∈ Set.Ioc (0 : ℝ) (√2 * ε),
          ENNReal.ofReal ((15 / 16 : ℝ) / √(2 * Real.pi)) ≤ gaussianPDF 0 1 x := by
      intro x hx
      rw [gaussianPDF_def, gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero, neg_div]
      have hx_sq : x ^ 2 / 2 ≤ 1 / 16 := by
        have hle : x ≤ √2 * ε := hx.2
        have hpos : 0 ≤ x := hx.1.le
        have hsq : x ^ 2 ≤ (√2 * ε) ^ 2 := sq_le_sq' (by linarith) hle
        have h2sq : (√2 * ε) ^ 2 = 2 * ε ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have heps : ε ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := sq_le_sq' (by linarith) hε1.le
        linarith
      have hexp : (15 / 16 : ℝ) ≤ Real.exp (-(x ^ 2 / 2)) := by
        have hlin : (15 / 16 : ℝ) = (-1 / 16 : ℝ) + 1 := by norm_num
        rw [hlin]
        refine le_trans (Real.add_one_le_exp (-1 / 16)) ?_
        exact Real.exp_le_exp.mpr (by linarith)
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul : (15 / 16 : ℝ) / √(2 * Real.pi) ≤ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
        rw [div_eq_mul_inv, mul_comm (15 / 16 : ℝ) _]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      simpa [div_eq_mul_inv] using hmul
    calc
      ENNReal.ofReal ((15 / 16 : ℝ) * √2 / √(2 * Real.pi)) * ENNReal.ofReal ε
        = ENNReal.ofReal ((15 / 16 : ℝ) / √(2 * Real.pi)) * ENNReal.ofReal (√2 * ε) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
      _ = ENNReal.ofReal ((15 / 16 : ℝ) / √(2 * Real.pi)) * volume (Set.Ioc (0 : ℝ) (√2 * ε)) := by
          rw [Real.volume_Ioc, sub_zero]
      _ = ∫⁻ _ in Set.Ioc (0 : ℝ) (√2 * ε),
            ENNReal.ofReal ((15 / 16 : ℝ) / √(2 * Real.pi)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Set.Ioc (0 : ℝ) (√2 * ε), gaussianPDF 0 1 x :=
          setLIntegral_mono' measurableSet_Ioc hconst_le
  have h3 : ENNReal.ofReal ((15 / 16 : ℝ) * √2 / √(2 * Real.pi)) * ENNReal.ofReal ε ≤
      stdGaussian (EuclideanSpace ℝ (Fin 2))
          (OMA.S_mo_241906.lpNbhd ⊤ {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0} ε \
            {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0}) :=
    le_trans h2 h1
  exact ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hε0)))
    (Or.inl ENNReal.ofReal_ne_top) |>.mpr h3

end OMA.Proof_mo_241906

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241906.main) := by
  intro hmain
  have hlim := hmain 2 (by norm_num) ⊤ (le_top)
    {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0}
    OMA.Proof_mo_241906.halfspace_convex
    OMA.Proof_mo_241906.halfspace_closed
    OMA.Proof_mo_241906.halfspace_interior_nonempty
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal ((15 / 16 : ℝ) * √2 / √(2 * Real.pi)) ≤
        stdGaussian (EuclideanSpace ℝ (Fin 2))
            (OMA.S_mo_241906.lpNbhd ⊤ {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0} ε \
              {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0}) /
          ENNReal.ofReal ε := by
    have hmem : Set.Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with ε hε
    exact OMA.Proof_mo_241906.lhs_lower_bound hε.1 hε.2
  have hle_lim :
      ENNReal.ofReal ((15 / 16 : ℝ) * √2 / √(2 * Real.pi)) ≤
        ∫⁻ x in frontier {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 ≤ 0},
          ENNReal.ofReal (OMA.S_mo_241906.gaussDensity 2 x) ∂OMA.S_mo_241906.surfaceMeasure 2 :=
    ge_of_tendsto hlim hbound
  have hle_rhs :
      ENNReal.ofReal ((15 / 16 : ℝ) * √2 / √(2 * Real.pi)) ≤ ENNReal.ofReal (1 / √(2 * Real.pi)) :=
    le_trans hle_lim OMA.Proof_mo_241906.rhs_le_bound
  have hreal : (15 / 16 : ℝ) * √2 / √(2 * Real.pi) ≤ 1 / √(2 * Real.pi) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_rhs
  have hsqrt_pi_pos : 0 < √(2 * Real.pi) := by positivity
  have hsqrt2 : (15 / 16 : ℝ) * √2 ≤ 1 := by
    rwa [div_le_div_iff_of_pos_right hsqrt_pi_pos] at hreal
  have hsq : ((15 : ℝ) * √2) ^ 2 ≤ 16 ^ 2 := by
    have h15 : (15 : ℝ) * √2 ≤ 16 := by linarith
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) h15
  have h450 : (450 : ℝ) ≤ 256 := by
    have hsq_eq : ((15 : ℝ) * √2) ^ 2 = 450 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  norm_num at h450
