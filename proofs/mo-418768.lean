import OMAStatements.S_mo_418768

open MeasureTheory Set

namespace OMA.P_mo_418768

/-- Measure-preserving isometry from `EuclideanSpace ℝ (Fin 1)` to `ℝ`. -/
noncomputable def e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma e1_apply (x : EuclideanSpace ℝ (Fin 1)) : e1 x = x 0 := rfl

lemma e1_measurePreserving : MeasurePreserving e1 volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

lemma dist_eq_abs_e1 (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |e1 x - e1 y| := by
  rw [EuclideanSpace.dist_eq]
  simp [e1_apply, Real.dist_eq, Real.sqrt_sq_eq_abs]

lemma ball_eq_preimage_Ioo :
    Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 = e1 ⁻¹' Ioo (-1) 1 := by
  ext x
  simp only [Metric.mem_ball, mem_preimage, mem_Ioo, dist_eq_abs_e1, e1_apply,
    PiLp.zero_apply, sub_zero, abs_lt]

/-- Clamping `t` to `[0, 1/2]`. -/
noncomputable def clamp (t : ℝ) : ℝ := max 0 (min (1 / 2) t)

lemma clamp_eq_self {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : clamp t = t := by
  unfold clamp
  rw [min_eq_right h1, max_eq_right h0]

lemma abs_clamp_sub_clamp_le (x y : ℝ) : |clamp x - clamp y| ≤ |x - y| := by
  unfold clamp
  rw [abs_le]
  constructor
  · have h1 : min (1 / 2) y ≤ min (1 / 2) x + |x - y| := by
      rcases le_total (1 / 2) x with hx | hx
      · rw [min_eq_left hx]; exact le_trans (min_le_left _ _) (le_add_of_nonneg_right (abs_nonneg _))
      · rw [min_eq_right hx]
        exact le_trans (min_le_right _ _) (by linarith [neg_abs_le (x - y)])
    have h2 : max 0 (min (1 / 2) y) ≤ max 0 (min (1 / 2) x) + |x - y| :=
      max_le (le_trans (le_max_left _ _) (le_add_of_nonneg_right (abs_nonneg _)))
        (le_trans h1 (add_le_add_left (le_max_right _ _) _))
    linarith
  · have h1 : min (1 / 2) x ≤ min (1 / 2) y + |x - y| := by
      rcases le_total (1 / 2) y with hy | hy
      · rw [min_eq_left hy]; exact le_trans (min_le_left _ _) (le_add_of_nonneg_right (abs_nonneg _))
      · rw [min_eq_right hy]
        exact le_trans (min_le_right _ _) (by linarith [le_abs_self (x - y)])
    have h2 : max 0 (min (1 / 2) x) ≤ max 0 (min (1 / 2) y) + |x - y| :=
      max_le (le_trans (le_max_left _ _) (le_add_of_nonneg_right (abs_nonneg _)))
        (le_trans h1 (add_le_add_left (le_max_right _ _) _))
    linarith

/-- Oscillatory 1D profile `f_m(t) = 1/2 + sin(4 π m clamp(t))`. -/
noncomputable def fm (m : ℕ) (t : ℝ) : ℝ :=
  1 / 2 + Real.sin (4 * Real.pi * (m : ℝ) * clamp t)

/-- Corresponding function on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def um (m : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  fm m (e1 x)

lemma fm_lipschitz (m : ℕ) (x y : ℝ) :
    |fm m x - fm m y| ≤ 4 * Real.pi * (m : ℝ) * |x - y| := by
  unfold fm
  have hsub : 1 / 2 + Real.sin (4 * Real.pi * (m : ℝ) * clamp x) -
      (1 / 2 + Real.sin (4 * Real.pi * (m : ℝ) * clamp y)) =
      Real.sin (4 * Real.pi * (m : ℝ) * clamp x) -
      Real.sin (4 * Real.pi * (m : ℝ) * clamp y) := by ring
  rw [hsub]
  have hsin : |Real.sin (4 * Real.pi * (m : ℝ) * clamp x) -
      Real.sin (4 * Real.pi * (m : ℝ) * clamp y)| ≤
      |4 * Real.pi * (m : ℝ) * clamp x - 4 * Real.pi * (m : ℝ) * clamp y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul
      (4 * Real.pi * (m : ℝ) * clamp x) (4 * Real.pi * (m : ℝ) * clamp y)
  have hfac : |4 * Real.pi * (m : ℝ) * clamp x - 4 * Real.pi * (m : ℝ) * clamp y| =
      4 * Real.pi * (m : ℝ) * |clamp x - clamp y| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  calc |Real.sin (4 * Real.pi * (m : ℝ) * clamp x) -
          Real.sin (4 * Real.pi * (m : ℝ) * clamp y)|
      ≤ 4 * Real.pi * (m : ℝ) * |clamp x - clamp y| := hfac ▸ hsin
    _ ≤ 4 * Real.pi * (m : ℝ) * |x - y| :=
        mul_le_mul_of_nonneg_left (abs_clamp_sub_clamp_le x y) (by positivity)

lemma fm_continuous (m : ℕ) : Continuous (fm m) := by
  unfold fm clamp
  fun_prop

lemma um_continuous (m : ℕ) : Continuous (um m) := by
  have he1 : Continuous e1 := by
    have : (e1 : EuclideanSpace ℝ (Fin 1) → ℝ) = fun x => x 0 := rfl
    rw [this]
    exact EuclideanSpace.proj (0 : Fin 1) |>.continuous
  exact (fm_continuous m).comp he1

lemma lintegral_abs_rpow_neg_half_lt_top :
    (∫⁻ t in Ioo (-2 : ℝ) 2, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) < ⊤ := by
  have hpos : (∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)))) < ⊤ := by
    have hint : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 2 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hion : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioo 0 2) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hint
    have hfin := hion.2
    refine lt_of_le_of_lt ?_ hfin
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg ht.1.le _)]
  have hsplit : Ioo (-2 : ℝ) 2 ⊆ Ioo (-2 : ℝ) 0 ∪ ({0} ∪ Ioo (0 : ℝ) 2) := by
    intro t ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact Or.inl ⟨ht.1, hlt⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hgt, ht.2⟩)
  have hneg : (∫⁻ t in Ioo (-2 : ℝ) 0, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) =
      ∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) := by
    have hmp : MeasurePreserving (fun t : ℝ => -t) volume volume := Measure.measurePreserving_neg volume
    have hpre : (fun t : ℝ => -t) ⁻¹' Ioo (0 : ℝ) 2 = Ioo (-2 : ℝ) 0 := by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    have h1 : (∫⁻ t in Ioo (-2 : ℝ) 0, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) =
        ∫⁻ t in (fun t : ℝ => -t) ⁻¹' Ioo (0 : ℝ) 2, ENNReal.ofReal (|-t| ^ (-(1 / 2 : ℝ))) := by
      rw [hpre]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => by rw [abs_neg]
    rw [h1, hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t : ℝ => ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) (Ioo (0 : ℝ) 2)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [abs_of_pos ht.1]
  have hzero : (∫⁻ t in ({0} : Set ℝ), ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) = 0 :=
    setLIntegral_measure_zero _ _ (by simp)
  calc (∫⁻ t in Ioo (-2 : ℝ) 2, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))))
      ≤ (∫⁻ t in Ioo (-2 : ℝ) 0 ∪ ({0} ∪ Ioo (0 : ℝ) 2),
          ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) := lintegral_mono_set hsplit
    _ ≤ (∫⁻ t in Ioo (-2 : ℝ) 0, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) +
        ((∫⁻ t in ({0} : Set ℝ), ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) +
         (∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))))) :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ = (∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)))) +
        (0 + (∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))))) := by
        rw [hneg, hzero]
        congr 2
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [abs_of_pos ht.1]
    _ < ⊤ := by
        rw [zero_add]
        exact ENNReal.add_lt_top.mpr ⟨hpos, hpos⟩

lemma um_inWs1 (m : ℕ) :
    OMA.S_mo_418768.InWs1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) (1 / 2) (um m) := by
  refine ⟨?_, ?_⟩
  · exact ((um_continuous m).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  · rw [ball_eq_preimage_Ioo]
    have htr : (∫⁻ x in e1 ⁻¹' Ioo (-1) 1, ∫⁻ y in e1 ⁻¹' Ioo (-1) 1,
          ENNReal.ofReal (|um m x - um m y| / dist x y ^ (((1 : ℕ) : ℝ) + 1 / 2))) =
        ∫⁻ x in Ioo (-1 : ℝ) 1, ∫⁻ y in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal (|fm m x - fm m y| / |x - y| ^ (3 / 2 : ℝ)) := by
      have hcast : ((1 : ℕ) : ℝ) + 1 / 2 = (3 / 2 : ℝ) := by norm_num
      simp_rw [hcast, um, dist_eq_abs_e1]
      have hinner_tr : ∀ x : EuclideanSpace ℝ (Fin 1),
          (∫⁻ y in e1 ⁻¹' Ioo (-1) 1,
            ENNReal.ofReal (|fm m (e1 x) - fm m (e1 y)| / |e1 x - e1 y| ^ (3 / 2 : ℝ))) =
          ∫⁻ y in Ioo (-1) 1,
            ENNReal.ofReal (|fm m (e1 x) - fm m y| / |e1 x - y| ^ (3 / 2 : ℝ)) := fun x =>
        e1_measurePreserving.setLIntegral_comp_preimage_emb e1.measurableEmbedding
          (fun y => ENNReal.ofReal (|fm m (e1 x) - fm m y| / |e1 x - y| ^ (3 / 2 : ℝ))) (Ioo (-1) 1)
      simp_rw [hinner_tr]
      exact e1_measurePreserving.setLIntegral_comp_preimage_emb e1.measurableEmbedding
        (fun x => ∫⁻ y in Ioo (-1) 1, ENNReal.ofReal (|fm m x - fm m y| / |x - y| ^ (3 / 2 : ℝ)))
        (Ioo (-1) 1)
    rw [htr]
    let K : ENNReal :=
      ENNReal.ofReal (4 * Real.pi * (m : ℝ)) *
        ∫⁻ t in Ioo (-2 : ℝ) 2, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))
    have hK_lt : K < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_abs_rpow_neg_half_lt_top
    have hinner : ∀ x ∈ Ioo (-1 : ℝ) 1,
        (∫⁻ y in Ioo (-1 : ℝ) 1, ENNReal.ofReal (|fm m x - fm m y| / |x - y| ^ (3 / 2 : ℝ))) ≤ K := by
      intro x hx
      have hpoint : ∀ y : ℝ,
          ENNReal.ofReal (|fm m x - fm m y| / |x - y| ^ (3 / 2 : ℝ)) ≤
            ENNReal.ofReal (4 * Real.pi * (m : ℝ)) * ENNReal.ofReal (|y - x| ^ (-(1 / 2 : ℝ))) := by
        intro y
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        by_cases hxy : x = y
        · subst hxy; simp
        · have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
          have h1 := fm_lipschitz m x y
          have hpow : |x - y| / |x - y| ^ (3 / 2 : ℝ) = |y - x| ^ (-(1 / 2 : ℝ)) := by
            rw [abs_sub_comm x y]
            have hpos' : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hxy))
            calc |y - x| / |y - x| ^ (3 / 2 : ℝ)
                = |y - x| ^ (1 : ℝ) / |y - x| ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
              _ = |y - x| ^ ((1 : ℝ) - 3 / 2) := (Real.rpow_sub hpos' 1 (3 / 2)).symm
              _ = |y - x| ^ (-(1 / 2 : ℝ)) := by norm_num
          calc |fm m x - fm m y| / |x - y| ^ (3 / 2 : ℝ)
              ≤ (4 * Real.pi * (m : ℝ) * |x - y|) / |x - y| ^ (3 / 2 : ℝ) :=
                div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg _) _)
            _ = 4 * Real.pi * (m : ℝ) * (|x - y| / |x - y| ^ (3 / 2 : ℝ)) := mul_div_assoc _ _ _
            _ = 4 * Real.pi * (m : ℝ) * |y - x| ^ (-(1 / 2 : ℝ)) := by rw [hpow]
      have hsub : Ioo (-1 : ℝ) 1 ⊆ Ioo (x - 2) (x + 2) := fun y hy =>
        ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
      have hshift : (∫⁻ y in Ioo (x - 2) (x + 2), ENNReal.ofReal (|y - x| ^ (-(1 / 2 : ℝ)))) =
          ∫⁻ t in Ioo (-2 : ℝ) 2, ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ))) := by
        have hmp : MeasurePreserving (fun y : ℝ => y + (-x)) volume volume :=
          measurePreserving_add_right volume (-x)
        have hpre : (fun y : ℝ => y + (-x)) ⁻¹' Ioo (-2 : ℝ) 2 = Ioo (x - 2) (x + 2) := by
          ext y; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
        have h1 : (∫⁻ y in Ioo (x - 2) (x + 2), ENNReal.ofReal (|y - x| ^ (-(1 / 2 : ℝ)))) =
            ∫⁻ y in (fun y : ℝ => y + (-x)) ⁻¹' Ioo (-2 : ℝ) 2,
              ENNReal.ofReal (|y + (-x)| ^ (-(1 / 2 : ℝ))) := by
          rw [hpre]; simp_rw [sub_eq_add_neg]
        rw [h1]
        exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.addRight (-x)).measurableEmbedding
          (fun t : ℝ => ENNReal.ofReal (|t| ^ (-(1 / 2 : ℝ)))) (Ioo (-2 : ℝ) 2)
      calc (∫⁻ y in Ioo (-1 : ℝ) 1, ENNReal.ofReal (|fm m x - fm m y| / |x - y| ^ (3 / 2 : ℝ)))
          ≤ ∫⁻ y in Ioo (-1 : ℝ) 1,
              ENNReal.ofReal (4 * Real.pi * (m : ℝ)) * ENNReal.ofReal (|y - x| ^ (-(1 / 2 : ℝ))) :=
            lintegral_mono hpoint
        _ = ENNReal.ofReal (4 * Real.pi * (m : ℝ)) *
              ∫⁻ y in Ioo (-1 : ℝ) 1, ENNReal.ofReal (|y - x| ^ (-(1 / 2 : ℝ))) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (4 * Real.pi * (m : ℝ)) *
              ∫⁻ y in Ioo (x - 2) (x + 2), ENNReal.ofReal (|y - x| ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul' le_rfl (lintegral_mono_set hsub)
        _ = K := by rw [hshift]
    calc (∫⁻ x in Ioo (-1 : ℝ) 1, ∫⁻ y in Ioo (-1 : ℝ) 1,
            ENNReal.ofReal (|fm m x - fm m y| / |x - y| ^ (3 / 2 : ℝ)))
        ≤ ∫⁻ _ in Ioo (-1 : ℝ) 1, K := setLIntegral_mono' measurableSet_Ioo hinner
      _ = K * volume (Ioo (-1 : ℝ) 1) := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top hK_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)

/-- Measure of `{t ∈ (-1, 1) | fm m t ∈ S}` is independent of `m ≥ 1` whenever `1/2 ∉ S`. -/
lemma volume_level_set_const {S : Set ℝ} (hS : MeasurableSet S) (hmid : (1 / 2 : ℝ) ∉ S)
    {m : ℕ} (hm : 1 ≤ m) :
    volume {t ∈ Ioo (-1 : ℝ) 1 | fm m t ∈ S} =
      ENNReal.ofReal (1 / 2) * volume {w ∈ Ioo (0 : ℝ) 1 | 1 / 2 + Real.sin (2 * Real.pi * w) ∈ S} := by
  let E : Set ℝ := {w ∈ Ioo (0 : ℝ) 1 | 1 / 2 + Real.sin (2 * Real.pi * w) ∈ S}
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  let cell (j : ℕ) : Set ℝ := (fun t : ℝ => 2 * (m : ℝ) * t - (j : ℝ)) ⁻¹' E
  have hcell_eq : ∀ j : ℕ, j < m →
      cell j = {t ∈ Ioo ((j : ℝ) / (2 * (m : ℝ))) (((j : ℝ) + 1) / (2 * (m : ℝ))) | fm m t ∈ S} := by
    intro j hj
    ext t
    simp only [cell, E, mem_preimage, mem_ofPred_eq, mem_Ioo]
    have hlt : 0 < 2 * (m : ℝ) * t - (j : ℝ) ∧ 2 * (m : ℝ) * t - (j : ℝ) < 1 ↔
        (j : ℝ) / (2 * (m : ℝ)) < t ∧ t < ((j : ℝ) + 1) / (2 * (m : ℝ)) := by
      rw [div_lt_iff₀ h2m_pos, lt_div_iff₀ h2m_pos]
      constructor <;> intro h <;> constructor <;> linarith
    constructor
    · rintro ⟨h1, h2⟩
      have ht := hlt.mp h1
      have h0 : 0 ≤ t := le_trans (by positivity) ht.1.le
      have hhalf : t ≤ 1 / 2 := by
        have hj1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
        have : ((j : ℝ) + 1) / (2 * (m : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ h2m_pos (by norm_num)]; linarith
        exact le_trans ht.2.le this
      refine ⟨ht, ?_⟩
      unfold fm
      rw [clamp_eq_self h0 hhalf]
      have hang : 4 * Real.pi * (m : ℝ) * t =
          2 * Real.pi * (2 * (m : ℝ) * t - (j : ℝ)) + (j : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [hang, Real.sin_add_int_mul_two_pi]
      exact h2
    · rintro ⟨ht, h2⟩
      have h1 := hlt.mpr ht
      have h0 : 0 ≤ t := le_trans (by positivity) ht.1.le
      have hhalf : t ≤ 1 / 2 := by
        have hj1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
        have : ((j : ℝ) + 1) / (2 * (m : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ h2m_pos (by norm_num)]; linarith
        exact le_trans ht.2.le this
      refine ⟨h1, ?_⟩
      unfold fm at h2
      rw [clamp_eq_self h0 hhalf] at h2
      have hang : 4 * Real.pi * (m : ℝ) * t =
          2 * Real.pi * (2 * (m : ℝ) * t - (j : ℝ)) + (j : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [hang, Real.sin_add_int_mul_two_pi] at h2
      exact h2
  have hunion : {t ∈ Ioo (-1 : ℝ) 1 | fm m t ∈ S} = ⋃ j ∈ Finset.range m, cell j := by
    ext t
    simp only [mem_ofPred_eq, mem_Ioo, mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨_, htS⟩
      have ht0 : 0 < t := by
        by_contra hle; push Not at hle
        have hcl : clamp t = 0 := by
          unfold clamp; rw [min_eq_right (by linarith), max_eq_left hle]
        have : fm m t = 1 / 2 := by simp [fm, hcl]
        exact hmid (this ▸ htS)
      have hthalf : t < 1 / 2 := by
        by_contra hge; push Not at hge
        have hcl : clamp t = 1 / 2 := by
          unfold clamp; rw [min_eq_left hge, max_eq_right (by norm_num)]
        have : fm m t = 1 / 2 := by
          unfold fm; rw [hcl]
          have : 4 * Real.pi * (m : ℝ) * (1 / 2) = 0 + (m : ℤ) * (2 * Real.pi) := by push_cast; ring
          rw [this, Real.sin_add_int_mul_two_pi, Real.sin_zero, add_zero]
        exact hmid (this ▸ htS)
      let j : ℕ := Nat.floor (2 * (m : ℝ) * t)
      have hj_le : (j : ℝ) ≤ 2 * (m : ℝ) * t := Nat.floor_le (by positivity)
      have hj_lt : 2 * (m : ℝ) * t < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hjm : j < m := by
        have : (j : ℝ) < (m : ℝ) := by nlinarith
        exact_mod_cast this
      have hj_ne : (j : ℝ) ≠ 2 * (m : ℝ) * t := by
        intro heq
        have : fm m t = 1 / 2 := by
          unfold fm; rw [clamp_eq_self ht0.le hthalf.le]
          have : 4 * Real.pi * (m : ℝ) * t = 0 + (j : ℤ) * (2 * Real.pi) := by
            have hstep : 4 * Real.pi * (m : ℝ) * t = (2 * (m : ℝ) * t) * (2 * Real.pi) := by ring
            rw [hstep, ← heq]; push_cast; ring
          rw [this, Real.sin_add_int_mul_two_pi, Real.sin_zero, add_zero]
        exact hmid (this ▸ htS)
      refine ⟨j, hjm, ?_⟩
      rw [hcell_eq j hjm]
      refine ⟨⟨?_, ?_⟩, htS⟩
      · rw [div_lt_iff₀ h2m_pos]; linarith [lt_of_le_of_ne hj_le hj_ne]
      · rw [lt_div_iff₀ h2m_pos]; linarith
    · rintro ⟨j, hjm, htj⟩
      rw [hcell_eq j hjm] at htj
      have hj1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjm
      have hlo : (0 : ℝ) ≤ (j : ℝ) / (2 * (m : ℝ)) := by positivity
      have hhi : ((j : ℝ) + 1) / (2 * (m : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h2m_pos (by norm_num)]; linarith
      exact ⟨⟨by linarith [htj.1.1], by linarith [htj.1.2]⟩, htj.2⟩
  have hmeasE : MeasurableSet E :=
    measurableSet_Ioo.inter ((by fun_prop : Continuous fun w : ℝ => 1 / 2 + Real.sin (2 * Real.pi * w)).measurable hS)
  have hmeas_cell : ∀ j, MeasurableSet (cell j) := fun j =>
    (by fun_prop : Continuous fun t : ℝ => 2 * (m : ℝ) * t - (j : ℝ)).measurable hmeasE
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) cell := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    rw [Function.onFun, Set.disjoint_left]
    intro t ht1 ht2
    rw [hcell_eq j₁ hj₁] at ht1
    rw [hcell_eq j₂ hj₂] at ht2
    have h1 := (div_lt_iff₀ h2m_pos).mp ht1.1.1
    have h2 := (lt_div_iff₀ h2m_pos).mp ht1.1.2
    have h3 := (div_lt_iff₀ h2m_pos).mp ht2.1.1
    have h4 := (lt_div_iff₀ h2m_pos).mp ht2.1.2
    have : j₁ < j₂ ∨ j₂ < j₁ := lt_or_gt_of_ne hne
    rcases this with hlt | hgt
    · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      linarith
  have hvol_cell : ∀ j : ℕ, volume (cell j) = ENNReal.ofReal (1 / (2 * (m : ℝ))) * volume E := by
    intro j
    have hcomp : cell j = (fun t : ℝ => 2 * (m : ℝ) * t) ⁻¹' ((fun y : ℝ => y - (j : ℝ)) ⁻¹' E) := rfl
    rw [hcomp, Real.volume_preimage_mul_left h2m_pos.ne',
      show (fun y : ℝ => y - (j : ℝ)) ⁻¹' E = (fun y : ℝ => y + -(j : ℝ)) ⁻¹' E from rfl,
      measure_preimage_add_right, abs_inv, abs_of_pos h2m_pos, one_div]
  rw [hunion, measure_biUnion_finset hdisj (fun j _ => hmeas_cell j)]
  simp_rw [hvol_cell, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
  congr 1
  field_simp

lemma sin_ge_half_on_middle {θ : ℝ} (h1 : Real.pi / 3 < θ) (h2 : θ < 2 * Real.pi / 3) :
    1 / 2 < Real.sin θ := by
  have hpi3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hsqrt : (1 / 2 : ℝ) < Real.sqrt 3 / 2 := by
    have : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rcases le_total θ (Real.pi / 2) with hle | hge
  · exact lt_of_lt_of_le (hpi3 ▸ hsqrt)
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle h1.le)
  · rw [← Real.sin_pi_sub θ]
    exact lt_of_lt_of_le (hpi3 ▸ hsqrt)
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith))

lemma double_integral_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ) / 144 * Real.sqrt (m : ℝ)) ≤
      ∫⁻ x in {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | um m x < 0},
        ∫⁻ y in {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | 1 < um m y},
          ENNReal.ofReal (1 / dist x y ^ (((1 : ℕ) : ℝ) + 1 / 2)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  let A_neg : Set ℝ := {t ∈ Ioo (-1 : ℝ) 1 | fm m t < 0}
  let A_pos : Set ℝ := {t ∈ Ioo (-1 : ℝ) 1 | 1 < fm m t}
  have htr : (∫⁻ x in {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | um m x < 0},
        ∫⁻ y in {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | 1 < um m y},
          ENNReal.ofReal (1 / dist x y ^ (((1 : ℕ) : ℝ) + 1 / 2))) =
      ∫⁻ x in A_neg, ∫⁻ y in A_pos, ENNReal.ofReal (1 / |x - y| ^ (3 / 2 : ℝ)) := by
    have hpre_neg : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | um m x < 0} = e1 ⁻¹' A_neg := by
      rw [ball_eq_preimage_Ioo]; rfl
    have hpre_pos : {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | 1 < um m y} = e1 ⁻¹' A_pos := by
      rw [ball_eq_preimage_Ioo]; rfl
    have hcast : ((1 : ℕ) : ℝ) + 1 / 2 = (3 / 2 : ℝ) := by norm_num
    rw [hpre_neg, hpre_pos]
    simp_rw [hcast, dist_eq_abs_e1]
    have hinner_tr : ∀ x : EuclideanSpace ℝ (Fin 1),
        (∫⁻ y in e1 ⁻¹' A_pos, ENNReal.ofReal (1 / |e1 x - e1 y| ^ (3 / 2 : ℝ))) =
        ∫⁻ y in A_pos, ENNReal.ofReal (1 / |e1 x - y| ^ (3 / 2 : ℝ)) := fun x =>
      e1_measurePreserving.setLIntegral_comp_preimage_emb e1.measurableEmbedding
        (fun y => ENNReal.ofReal (1 / |e1 x - y| ^ (3 / 2 : ℝ))) A_pos
    simp_rw [hinner_tr]
    exact e1_measurePreserving.setLIntegral_comp_preimage_emb e1.measurableEmbedding
      (fun x => ∫⁻ y in A_pos, ENNReal.ofReal (1 / |x - y| ^ (3 / 2 : ℝ))) A_neg
  rw [htr]
  let J_neg (j : ℕ) : Set ℝ := Ioo (((j : ℝ) + 2 / 3) / (2 * (m : ℝ))) (((j : ℝ) + 5 / 6) / (2 * (m : ℝ)))
  let J_pos (j : ℕ) : Set ℝ := Ioo (((j : ℝ) + 1 / 6) / (2 * (m : ℝ))) (((j : ℝ) + 1 / 3) / (2 * (m : ℝ)))
  have hJneg_sub : ∀ j ∈ Finset.range m, J_neg j ⊆ A_neg := by
    intro j hj x hx
    rw [Finset.mem_range] at hj
    have hj1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
    have h1 := (div_lt_iff₀ h2m_pos).mp hx.1
    have h2 := (lt_div_iff₀ h2m_pos).mp hx.2
    have hx0 : 0 ≤ x := by nlinarith
    have hxhalf : x ≤ 1 / 2 := by nlinarith
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    unfold fm; rw [clamp_eq_self hx0 hxhalf]
    set θ := 4 * Real.pi * (m : ℝ) * x - (j : ℝ) * (2 * Real.pi) - Real.pi
    have hθ1 : Real.pi / 3 < θ := by
      dsimp only [θ]; nlinarith [Real.pi_pos]
    have hθ2 : θ < 2 * Real.pi / 3 := by
      dsimp only [θ]; nlinarith [Real.pi_pos]
    have hsin : Real.sin (4 * Real.pi * (m : ℝ) * x) = -Real.sin θ := by
      have hang : 4 * Real.pi * (m : ℝ) * x = (θ + Real.pi) + (j : ℤ) * (2 * Real.pi) := by
        dsimp only [θ]; push_cast; ring
      rw [hang, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
    rw [hsin]
    linarith [sin_ge_half_on_middle hθ1 hθ2]
  have hJpos_sub : ∀ j ∈ Finset.range m, J_pos j ⊆ A_pos := by
    intro j hj y hy
    rw [Finset.mem_range] at hj
    have hj1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
    have h1 := (div_lt_iff₀ h2m_pos).mp hy.1
    have h2 := (lt_div_iff₀ h2m_pos).mp hy.2
    have hy0 : 0 ≤ y := by nlinarith
    have hyhalf : y ≤ 1 / 2 := by nlinarith
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    unfold fm; rw [clamp_eq_self hy0 hyhalf]
    set θ := 4 * Real.pi * (m : ℝ) * y - (j : ℝ) * (2 * Real.pi)
    have hθ1 : Real.pi / 3 < θ := by
      dsimp only [θ]; nlinarith [Real.pi_pos]
    have hθ2 : θ < 2 * Real.pi / 3 := by
      dsimp only [θ]; nlinarith [Real.pi_pos]
    have hsin : Real.sin (4 * Real.pi * (m : ℝ) * y) = Real.sin θ := by
      have hang : 4 * Real.pi * (m : ℝ) * y = θ + (j : ℤ) * (2 * Real.pi) := by
        dsimp only [θ]; push_cast; ring
      rw [hang, Real.sin_add_int_mul_two_pi]
    rw [hsin]
    linarith [sin_ge_half_on_middle hθ1 hθ2]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range m) : Set ℕ) J_neg := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    rw [Function.onFun, Set.disjoint_left]
    intro t ht1 ht2
    have h1 := (div_lt_iff₀ h2m_pos).mp ht1.1
    have h2 := (lt_div_iff₀ h2m_pos).mp ht1.2
    have h3 := (div_lt_iff₀ h2m_pos).mp ht2.1
    have h4 := (lt_div_iff₀ h2m_pos).mp ht2.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hgt
      linarith
  have hsub_union : (⋃ j ∈ Finset.range m, J_neg j) ⊆ A_neg :=
    iUnion₂_subset hJneg_sub
  have hterm : ∀ j ∈ Finset.range m,
      ENNReal.ofReal ((2 * (m : ℝ)) ^ (3 / 2 : ℝ)) *
        ENNReal.ofReal (1 / (12 * (m : ℝ))) * ENNReal.ofReal (1 / (12 * (m : ℝ))) ≤
      ∫⁻ x in J_neg j, ∫⁻ y in A_pos, ENNReal.ofReal (1 / |x - y| ^ (3 / 2 : ℝ)) := by
    intro j hj
    have hvol_neg : volume (J_neg j) = ENNReal.ofReal (1 / (12 * (m : ℝ))) := by
      rw [Real.volume_Ioo]; congr 1; field_simp; ring
    have hvol_pos : volume (J_pos j) = ENNReal.ofReal (1 / (12 * (m : ℝ))) := by
      rw [Real.volume_Ioo]; congr 1; field_simp; ring
    have hinner : ∀ x ∈ J_neg j,
        ENNReal.ofReal ((2 * (m : ℝ)) ^ (3 / 2 : ℝ)) * ENNReal.ofReal (1 / (12 * (m : ℝ))) ≤
          ∫⁻ y in A_pos, ENNReal.ofReal (1 / |x - y| ^ (3 / 2 : ℝ)) := by
      intro x hx
      calc ENNReal.ofReal ((2 * (m : ℝ)) ^ (3 / 2 : ℝ)) * ENNReal.ofReal (1 / (12 * (m : ℝ)))
          = ∫⁻ _ in J_pos j, ENNReal.ofReal ((2 * (m : ℝ)) ^ (3 / 2 : ℝ)) := by
            rw [setLIntegral_const, hvol_pos]
        _ ≤ ∫⁻ y in J_pos j, ENNReal.ofReal (1 / |x - y| ^ (3 / 2 : ℝ)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun y hy => ENNReal.ofReal_le_ofReal ?_
            have hx1 := (div_lt_iff₀ h2m_pos).mp hx.1
            have hx2 := (lt_div_iff₀ h2m_pos).mp hx.2
            have hy1 := (div_lt_iff₀ h2m_pos).mp hy.1
            have hy2 := (lt_div_iff₀ h2m_pos).mp hy.2
            have hdiff_pos : 0 < x - y := by nlinarith
            have hdiff_lt : x - y < 1 / (2 * (m : ℝ)) := by
              rw [lt_div_iff₀ h2m_pos]; linarith
            rw [abs_of_pos hdiff_pos]
            have hle_pow : (x - y) ^ (3 / 2 : ℝ) ≤ (1 / (2 * (m : ℝ))) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow hdiff_pos.le hdiff_lt.le (by norm_num)
            calc (2 * (m : ℝ)) ^ (3 / 2 : ℝ)
                = 1 / (1 / (2 * (m : ℝ))) ^ (3 / 2 : ℝ) := by
                  rw [one_div (2 * (m : ℝ)), Real.inv_rpow h2m_pos.le, div_inv_eq_mul, one_mul]
              _ ≤ 1 / (x - y) ^ (3 / 2 : ℝ) :=
                  one_div_le_one_div_of_le (Real.rpow_pos_of_pos hdiff_pos _) hle_pow
        _ ≤ ∫⁻ y in A_pos, ENNReal.ofReal (1 / |x - y| ^ (3 / 2 : ℝ)) :=
            lintegral_mono_set (hJpos_sub j hj)
    calc ENNReal.ofReal ((2 * (m : ℝ)) ^ (3 / 2 : ℝ)) *
            ENNReal.ofReal (1 / (12 * (m : ℝ))) * ENNReal.ofReal (1 / (12 * (m : ℝ)))
        = ∫⁻ _ in J_neg j,
            ENNReal.ofReal ((2 * (m : ℝ)) ^ (3 / 2 : ℝ)) * ENNReal.ofReal (1 / (12 * (m : ℝ))) := by
          rw [setLIntegral_const, hvol_neg]
      _ ≤ ∫⁻ x in J_neg j, ∫⁻ y in A_pos, ENNReal.ofReal (1 / |x - y| ^ (3 / 2 : ℝ)) :=
          setLIntegral_mono' measurableSet_Ioo hinner
  have hsum_le :
      (m : ENNReal) * (ENNReal.ofReal ((2 * (m : ℝ)) ^ (3 / 2 : ℝ)) *
        ENNReal.ofReal (1 / (12 * (m : ℝ))) * ENNReal.ofReal (1 / (12 * (m : ℝ)))) ≤
      ∫⁻ x in A_neg, ∫⁻ y in A_pos, ENNReal.ofReal (1 / |x - y| ^ (3 / 2 : ℝ)) := by
    calc (m : ENNReal) * (ENNReal.ofReal ((2 * (m : ℝ)) ^ (3 / 2 : ℝ)) *
            ENNReal.ofReal (1 / (12 * (m : ℝ))) * ENNReal.ofReal (1 / (12 * (m : ℝ))))
        = ∑ _j ∈ Finset.range m,
            ENNReal.ofReal ((2 * (m : ℝ)) ^ (3 / 2 : ℝ)) *
              ENNReal.ofReal (1 / (12 * (m : ℝ))) * ENNReal.ofReal (1 / (12 * (m : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range m,
            ∫⁻ x in J_neg j, ∫⁻ y in A_pos, ENNReal.ofReal (1 / |x - y| ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ∫⁻ x in ⋃ j ∈ Finset.range m, J_neg j,
            ∫⁻ y in A_pos, ENNReal.ofReal (1 / |x - y| ^ (3 / 2 : ℝ)) :=
          (lintegral_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo) _).symm
      _ ≤ ∫⁻ x in A_neg, ∫⁻ y in A_pos, ENNReal.ofReal (1 / |x - y| ^ (3 / 2 : ℝ)) :=
          lintegral_mono_set hsub_union
  refine le_trans ?_ hsum_le
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hmul_pow : (2 * (m : ℝ)) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) :=
    Real.mul_rpow (by norm_num) (Nat.cast_nonneg m)
  have hm32 : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) * Real.sqrt (m : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg m) (by norm_num)]
    norm_num
  rw [hmul_pow, hm32]
  have hne : (m : ℝ) ≠ 0 := hm_pos.ne'
  field_simp
  ring_nf
  exact le_rfl

end OMA.P_mo_418768

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418768.main) := by
  intro hmain
  obtain ⟨C, hC⟩ := hmain 1 le_rfl (1 / 2) (by norm_num) (by norm_num)
    (0 : EuclideanSpace ℝ (Fin 1)) 1 zero_lt_one 0 1 zero_lt_one
  let v_neg : ℝ :=
    (ENNReal.ofReal (1 / 2) *
      volume {w ∈ Ioo (0 : ℝ) 1 | 1 / 2 + Real.sin (2 * Real.pi * w) ∈ Iio (0 : ℝ)}).toReal
  let v_pos : ℝ :=
    (ENNReal.ofReal (1 / 2) *
      volume {w ∈ Ioo (0 : ℝ) 1 | 1 / 2 + Real.sin (2 * Real.pi * w) ∈ Ioi (1 : ℝ)}).toReal
  let K : ℝ := max (C v_neg v_pos) 0
  let M : ℕ := Nat.ceil (144 * K + 1)
  let m : ℕ := M ^ 2 + 1
  have hm : 1 ≤ m := by omega
  have hbound := hC (OMA.P_mo_418768.um m) (OMA.P_mo_418768.um_inWs1 m)
  have hvol_neg :
      (volume {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | OMA.P_mo_418768.um m x < 0}).toReal =
        v_neg := by
    have hpre : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | OMA.P_mo_418768.um m x < 0} =
        OMA.P_mo_418768.e1 ⁻¹' (Ioo (-1 : ℝ) 1 ∩ OMA.P_mo_418768.fm m ⁻¹' Iio (0 : ℝ)) := by
      rw [OMA.P_mo_418768.ball_eq_preimage_Ioo]; rfl
    rw [hpre, OMA.P_mo_418768.e1_measurePreserving.measure_preimage
      ((measurableSet_Ioo.inter ((OMA.P_mo_418768.fm_continuous m).measurable measurableSet_Iio)).nullMeasurableSet)]
    change (volume {t ∈ Ioo (-1 : ℝ) 1 | OMA.P_mo_418768.fm m t ∈ Iio (0 : ℝ)}).toReal = v_neg
    rw [OMA.P_mo_418768.volume_level_set_const measurableSet_Iio (by norm_num) hm]
  have hvol_pos :
      (volume {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | 1 < OMA.P_mo_418768.um m x}).toReal =
        v_pos := by
    have hpre : {x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 | 1 < OMA.P_mo_418768.um m x} =
        OMA.P_mo_418768.e1 ⁻¹' (Ioo (-1 : ℝ) 1 ∩ OMA.P_mo_418768.fm m ⁻¹' Ioi (1 : ℝ)) := by
      rw [OMA.P_mo_418768.ball_eq_preimage_Ioo]; rfl
    rw [hpre, OMA.P_mo_418768.e1_measurePreserving.measure_preimage
      ((measurableSet_Ioo.inter ((OMA.P_mo_418768.fm_continuous m).measurable measurableSet_Ioi)).nullMeasurableSet)]
    change (volume {t ∈ Ioo (-1 : ℝ) 1 | OMA.P_mo_418768.fm m t ∈ Ioi (1 : ℝ)}).toReal = v_pos
    rw [OMA.P_mo_418768.volume_level_set_const measurableSet_Ioi (by norm_num) hm]
  rw [hvol_neg, hvol_pos] at hbound
  have hle : ENNReal.ofReal ((2 : ℝ) ^ (3 / 2 : ℝ) / 144 * Real.sqrt (m : ℝ)) ≤
      ENNReal.ofReal (C v_neg v_pos) :=
    le_trans (OMA.P_mo_418768.double_integral_lower_bound hm) hbound
  have hpos_lhs : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) / 144 * Real.sqrt (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hreal : (2 : ℝ) ^ (3 / 2 : ℝ) / 144 * Real.sqrt (m : ℝ) ≤ C v_neg v_pos := by
    by_contra hlt
    push Not at hlt
    have hC_pos : 0 < C v_neg v_pos ∨ C v_neg v_pos ≤ 0 := lt_or_ge 0 _
    rcases hC_pos with hCp | hCn
    · exact not_le_of_gt hlt ((ENNReal.ofReal_le_ofReal_iff hCp.le).mp hle)
    · rw [ENNReal.ofReal_of_nonpos hCn] at hle
      exact not_lt_of_ge (ENNReal.ofReal_eq_zero.mp (le_antisymm hle bot_le)) hpos_lhs
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hsqrt : (M : ℝ) < Real.sqrt (m : ℝ) := by
    rw [Real.lt_sqrt (Nat.cast_nonneg M)]
    have : (M : ℝ) ^ 2 < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith
    exact this
  have hM : 144 * K + 1 ≤ (M : ℝ) := Nat.le_ceil _
  have hCK : C v_neg v_pos ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := le_max_right _ _
  have hstep1 : (1 : ℝ) / 144 * Real.sqrt (m : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) / 144 * Real.sqrt (m : ℝ) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h2pow (by norm_num)) (Real.sqrt_nonneg _)
  linarith
