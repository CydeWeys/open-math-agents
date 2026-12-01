import OMAStatements.S_mo_488298

namespace Solution_mo_488298

open Real unitInterval Topology

abbrev BaseY := Circle × unitInterval

lemma continuous_circle_coe : Continuous (fun z : Circle => (z : ℂ)) :=
  continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)

noncomputable def deltaY (x : BaseY) : ℝ :=
  min 1 (‖(x.1 : ℂ) - 1‖ + (x.2 : ℝ))

lemma deltaY_nonneg (x : BaseY) : 0 ≤ deltaY x :=
  le_min zero_le_one (add_nonneg (norm_nonneg _) x.2.2.1)

lemma deltaY_le_one (x : BaseY) : deltaY x ≤ 1 :=
  min_le_left _ _

lemma deltaY_eq_zero_iff (x : BaseY) : deltaY x = 0 ↔ x = (1, 0) := by
  constructor
  · intro h
    unfold deltaY at h
    have hle : ‖(x.1 : ℂ) - 1‖ + (x.2 : ℝ) ≤ 0 := by
      by_cases h1 : 1 ≤ ‖(x.1 : ℂ) - 1‖ + (x.2 : ℝ)
      · rw [min_eq_left h1] at h; linarith
      · rw [min_eq_right (le_of_not_ge h1)] at h; linarith
    have h1 : ‖(x.1 : ℂ) - 1‖ = 0 := by linarith [norm_nonneg ((x.1 : ℂ) - 1), x.2.2.1]
    have h2 : (x.2 : ℝ) = 0 := by linarith [norm_nonneg ((x.1 : ℂ) - 1), x.2.2.1]
    ext
    · exact sub_eq_zero.mp (norm_eq_zero.mp h1)
    · exact h2
  · rintro rfl
    simp [deltaY]

lemma continuous_deltaY : Continuous deltaY := by
  unfold deltaY
  refine continuous_const.min (Continuous.add ?_ (continuous_subtype_val.comp continuous_snd))
  exact ((continuous_circle_coe.comp continuous_fst).sub continuous_const).norm

noncomputable def tPrime (p : BaseY × unitInterval) : ℝ :=
  max 0 ((p.2 : ℝ) - 4 * deltaY p.1)

lemma tPrime_mem (p : BaseY × unitInterval) : tPrime p ∈ unitInterval := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have h1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
  have h2 : 0 ≤ 4 * deltaY p.1 := by linarith [deltaY_nonneg p.1]
  linarith

lemma continuous_tPrime : Continuous tPrime :=
  continuous_const.max ((continuous_subtype_val.comp continuous_snd).sub
    (continuous_const.mul (continuous_deltaY.comp continuous_fst)))

noncomputable def lam (p : BaseY × unitInterval) : ℝ :=
  if deltaY p.1 = 0 then 1
  else min 1 (max 0 (((p.2 : ℝ) - 2 * deltaY p.1) / (2 * deltaY p.1)))

lemma lam_nonneg (p : BaseY × unitInterval) : 0 ≤ lam p := by
  unfold lam
  split_ifs
  · exact zero_le_one
  · exact le_min zero_le_one (le_max_left _ _)

lemma lam_le_one (p : BaseY × unitInterval) : lam p ≤ 1 := by
  unfold lam
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma lam_zero_of_ne_base {x : BaseY} (hx : deltaY x ≠ 0) : lam (x, 0) = 0 := by
  unfold lam
  rw [if_neg hx]
  have hd : 0 < deltaY x := lt_of_le_of_ne (deltaY_nonneg x) (Ne.symm hx)
  have hdiv : ((0 : ℝ) - 2 * deltaY x) / (2 * deltaY x) ≤ 0 := by
    rw [zero_sub, neg_div, div_self (by linarith)]
    norm_num
  change min 1 (max 0 (((0 : ℝ) - 2 * deltaY x) / (2 * deltaY x))) = 0
  rw [max_eq_left hdiv]
  simp

lemma lam_zero_of_half_le {p : BaseY × unitInterval} (hd : 1 / 2 ≤ deltaY p.1) : lam p = 0 := by
  unfold lam
  have hne : deltaY p.1 ≠ 0 := by linarith
  rw [if_neg hne]
  have hnum : (p.2 : ℝ) - 2 * deltaY p.1 ≤ 0 := by linarith [p.2.2.2]
  have hdiv : ((p.2 : ℝ) - 2 * deltaY p.1) / (2 * deltaY p.1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum (by linarith)
  rw [max_eq_left hdiv]
  simp

lemma lam_eq_one_of_tPrime_pos {p : BaseY × unitInterval} (ht : 0 < tPrime p) : lam p = 1 := by
  unfold lam
  split_ifs with h0
  · rfl
  · have hd : 0 < deltaY p.1 := lt_of_le_of_ne (deltaY_nonneg p.1) (Ne.symm h0)
    have h4 : 4 * deltaY p.1 < (p.2 : ℝ) := by
      have : tPrime p = (p.2 : ℝ) - 4 * deltaY p.1 := by
        unfold tPrime at ht ⊢
        rcases max_cases (0 : ℝ) ((p.2 : ℝ) - 4 * deltaY p.1) with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · linarith
        · exact hmax
      linarith
    have hge : 1 ≤ ((p.2 : ℝ) - 2 * deltaY p.1) / (2 * deltaY p.1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hmax : 1 ≤ max 0 (((p.2 : ℝ) - 2 * deltaY p.1) / (2 * deltaY p.1)) :=
      le_trans hge (le_max_right _ _)
    exact min_eq_left hmax

lemma continuousAt_lam_of_delta_pos {p₀ : BaseY × unitInterval} (hd : 0 < deltaY p₀.1) :
    ContinuousAt lam p₀ := by
  let g : BaseY × unitInterval → ℝ := fun p =>
    min 1 (max 0 (((p.2 : ℝ) - 2 * deltaY p.1) / (2 * deltaY p.1)))
  have hg : ContinuousAt g p₀ := by
    have hq : ContinuousAt (fun p : BaseY × unitInterval =>
        ((p.2 : ℝ) - 2 * deltaY p.1) / (2 * deltaY p.1)) p₀ := by
      refine ContinuousAt.div ?_ ?_ (by linarith)
      · exact (continuous_subtype_val.comp continuous_snd).continuousAt.sub
          (continuousAt_const.mul (continuous_deltaY.comp continuous_fst).continuousAt)
      · exact continuousAt_const.mul (continuous_deltaY.comp continuous_fst).continuousAt
    exact (continuous_const.min continuous_id).continuousAt.comp
      ((continuous_const.max continuous_id).continuousAt.comp hq)
  have hev : g =ᶠ[𝓝 p₀] lam := by
    have hopen : IsOpen {p : BaseY × unitInterval | 0 < deltaY p.1} :=
      isOpen_lt continuous_const (continuous_deltaY.comp continuous_fst)
    filter_upwards [hopen.mem_nhds hd] with p hp
    simp [lam, g, hp.ne']
  exact hg.congr hev

noncomputable def rawCircle (p : BaseY × unitInterval) : ℂ :=
  ((1 - lam p : ℝ) : ℂ) * (p.1.1 : ℂ) + ((lam p : ℝ) : ℂ)

lemma rawCircle_ne_zero (p : BaseY × unitInterval) : rawCircle p ≠ 0 := by
  by_cases hd : 1 / 2 ≤ deltaY p.1
  · rw [rawCircle, lam_zero_of_half_le hd]
    simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero]
    exact Circle.coe_ne_zero p.1.1
  · have hlt : deltaY p.1 < 1 / 2 := lt_of_not_ge hd
    have hnorm : ‖(p.1.1 : ℂ) - 1‖ < 1 / 2 := by
      have hsum : ‖(p.1.1 : ℂ) - 1‖ + (p.1.2 : ℝ) < 1 / 2 := by
        by_cases h1 : 1 ≤ ‖(p.1.1 : ℂ) - 1‖ + (p.1.2 : ℝ)
        · have hd1 : deltaY p.1 = 1 := min_eq_left h1
          linarith
        · have hd2 : deltaY p.1 = ‖(p.1.1 : ℂ) - 1‖ + (p.1.2 : ℝ) := min_eq_right (le_of_not_ge h1)
          linarith
      linarith [p.1.2.2.1]
    have hdiff : ‖rawCircle p - 1‖ < 1 / 2 := by
      have heq : rawCircle p - 1 = ((1 - lam p : ℝ) : ℂ) * ((p.1.1 : ℂ) - 1) := by
        unfold rawCircle
        push_cast
        ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (lam_le_one p))]
      calc
        (1 - lam p) * ‖(p.1.1 : ℂ) - 1‖ ≤ 1 * ‖(p.1.1 : ℂ) - 1‖ := by
          gcongr
          linarith [lam_nonneg p]
        _ = ‖(p.1.1 : ℂ) - 1‖ := one_mul _
        _ < 1 / 2 := hnorm
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hdiff
    linarith

noncomputable def zPrimeVal (p : BaseY × unitInterval) : ℂ :=
  rawCircle p / ((‖rawCircle p‖ : ℝ) : ℂ)

noncomputable def zPrime (p : BaseY × unitInterval) : Circle :=
  ⟨zPrimeVal p, Metric.mem_sphere.2 <| by
    rw [dist_zero_right, zPrimeVal, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr (rawCircle_ne_zero p))⟩

noncomputable def sPrimeVal (p : BaseY × unitInterval) : ℝ :=
  (1 - lam p) * (p.1.2 : ℝ)

lemma sPrimeVal_mem (p : BaseY × unitInterval) : sPrimeVal p ∈ unitInterval :=
  ⟨mul_nonneg (sub_nonneg.mpr (lam_le_one p)) p.1.2.2.1,
    mul_le_one₀ (by linarith [lam_nonneg p]) p.1.2.2.1 p.1.2.2.2⟩

noncomputable def sPrime (p : BaseY × unitInterval) : unitInterval :=
  ⟨sPrimeVal p, sPrimeVal_mem p⟩

lemma zPrime_at_zero (x : BaseY) : zPrime (x, 0) = x.1 := by
  by_cases hd : deltaY x = 0
  · have hx := (deltaY_eq_zero_iff x).mp hd
    subst hx
    ext
    simp [zPrime, zPrimeVal, rawCircle, lam]
  · ext
    simp [zPrime, zPrimeVal, rawCircle, lam_zero_of_ne_base hd, Circle.norm_coe]

lemma sPrime_at_zero (x : BaseY) : sPrime (x, 0) = x.2 := by
  by_cases hd : deltaY x = 0
  · have hx := (deltaY_eq_zero_iff x).mp hd
    subst hx
    ext
    simp [sPrime, sPrimeVal, lam]
  · ext
    simp [sPrime, sPrimeVal, lam_zero_of_ne_base hd]

lemma zPrime_at_base (t : unitInterval) : zPrime ((1, 0), t) = 1 := by
  ext
  simp [zPrime, zPrimeVal, rawCircle, lam, deltaY]

lemma sPrime_at_base (t : unitInterval) : sPrime ((1, 0), t) = 0 := by
  ext
  simp [sPrime, sPrimeVal, lam, deltaY]

lemma zPrime_of_tPrime_pos {p : BaseY × unitInterval} (ht : 0 < tPrime p) : zPrime p = 1 := by
  ext
  simp [zPrime, zPrimeVal, rawCircle, lam_eq_one_of_tPrime_pos ht]

lemma sPrime_of_tPrime_pos {p : BaseY × unitInterval} (ht : 0 < tPrime p) : sPrime p = 0 := by
  ext
  simp [sPrime, sPrimeVal, lam_eq_one_of_tPrime_pos ht]

lemma continuous_zPrimeVal : Continuous zPrimeVal := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases hd : deltaY p₀.1 = 0
  · have hx0 := (deltaY_eq_zero_iff p₀.1).mp hd
    have hz0 : zPrimeVal p₀ = 1 := by
      have hp0 : p₀ = ((1, 0), p₀.2) := Prod.ext hx0 rfl
      rw [hp0]
      exact congrArg (fun z : Circle => (z : ℂ)) (zPrime_at_base p₀.2)
    rw [ContinuousAt, hz0, Metric.tendsto_nhds]
    intro ε hε
    have hcont_c : Continuous (fun p : BaseY × unitInterval => ‖(p.1.1 : ℂ) - 1‖) :=
      ((continuous_circle_coe.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm
    have hc0 : (fun p : BaseY × unitInterval => ‖(p.1.1 : ℂ) - 1‖) p₀ = 0 := by
      dsimp; rw [hx0]; simp
    have hlt_c : ∀ᶠ p in 𝓝 p₀, ‖(p.1.1 : ℂ) - 1‖ < min (1 / 4) (ε / 5) :=
      (isOpen_lt hcont_c continuous_const).mem_nhds (by
        change ‖(p₀.1.1 : ℂ) - 1‖ < min (1 / 4) (ε / 5)
        rw [hx0]
        simp only [Circle.coe_one, sub_self, norm_zero, lt_min_iff]
        exact ⟨by norm_num, by linarith⟩)
    have hlt_d : ∀ᶠ p in 𝓝 p₀, deltaY p.1 < 1 / 2 :=
      (isOpen_lt (continuous_deltaY.comp continuous_fst) continuous_const).mem_nhds (by
        change deltaY p₀.1 < 1 / 2
        rw [hd]
        norm_num)
    filter_upwards [hlt_c, hlt_d] with p hc hp_d
    rw [dist_eq_norm]
    have hraw_diff : ‖rawCircle p - 1‖ < ε / 5 := by
      have heq : rawCircle p - 1 = ((1 - lam p : ℝ) : ℂ) * ((p.1.1 : ℂ) - 1) := by
        unfold rawCircle; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (lam_le_one p))]
      have hmin := lt_of_lt_of_le hc (min_le_right _ _)
      have h1 : (1 - lam p) * ‖(p.1.1 : ℂ) - 1‖ ≤ 1 * ‖(p.1.1 : ℂ) - 1‖ := by
        gcongr; linarith [lam_nonneg p]
      linarith
    have hraw_diff_half : ‖rawCircle p - 1‖ < 1 / 2 := by
      have heq : rawCircle p - 1 = ((1 - lam p : ℝ) : ℂ) * ((p.1.1 : ℂ) - 1) := by
        unfold rawCircle; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (lam_le_one p))]
      have hmin := lt_of_lt_of_le hc (min_le_left _ _)
      have h1 : (1 - lam p) * ‖(p.1.1 : ℂ) - 1‖ ≤ 1 * ‖(p.1.1 : ℂ) - 1‖ := by
        gcongr; linarith [lam_nonneg p]
      linarith
    have hnorm_gt : 1 / 2 < ‖rawCircle p‖ := by
      have htri : (1 : ℝ) ≤ ‖rawCircle p‖ + ‖(1 : ℂ) - rawCircle p‖ := by
        calc
          (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
          _ = ‖rawCircle p + ((1 : ℂ) - rawCircle p)‖ := by ring_nf
          _ ≤ ‖rawCircle p‖ + ‖(1 : ℂ) - rawCircle p‖ := norm_add_le _ _
      rw [norm_sub_rev] at htri
      linarith
    have hnum : ‖rawCircle p - ((‖rawCircle p‖ : ℝ) : ℂ)‖ ≤ 2 * ‖rawCircle p - 1‖ := by
      have heq : rawCircle p - ((‖rawCircle p‖ : ℝ) : ℂ) =
          (rawCircle p - 1) + ((1 : ℂ) - ((‖rawCircle p‖ : ℝ) : ℂ)) := by ring
      rw [heq]
      have h2 : ‖(1 : ℂ) - ((‖rawCircle p‖ : ℝ) : ℂ)‖ = |1 - ‖rawCircle p‖| := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h3 : |1 - ‖rawCircle p‖| ≤ ‖(1 : ℂ) - rawCircle p‖ := by
        simpa [norm_one] using abs_norm_sub_norm_le (1 : ℂ) (rawCircle p)
      rw [norm_sub_rev] at h3
      calc
        ‖(rawCircle p - 1) + ((1 : ℂ) - ((‖rawCircle p‖ : ℝ) : ℂ))‖
            ≤ ‖rawCircle p - 1‖ + ‖(1 : ℂ) - ((‖rawCircle p‖ : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 * ‖rawCircle p - 1‖ := by linarith
    have hdiv_eq : zPrimeVal p - 1 =
        (rawCircle p - ((‖rawCircle p‖ : ℝ) : ℂ)) / ((‖rawCircle p‖ : ℝ) : ℂ) := by
      unfold zPrimeVal
      have hne : ((‖rawCircle p‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ‖rawCircle p‖ ≠ 0)
      field_simp [hne]
    rw [hdiv_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hdiv_lt : ‖rawCircle p - ((‖rawCircle p‖ : ℝ) : ℂ)‖ / ‖rawCircle p‖ ≤ 4 * ‖rawCircle p - 1‖ := by
      rw [div_le_iff₀ (by linarith)]
      calc
        ‖rawCircle p - ((‖rawCircle p‖ : ℝ) : ℂ)‖ ≤ 2 * ‖rawCircle p - 1‖ := hnum
        _ = (4 * ‖rawCircle p - 1‖) * (1 / 2) := by ring
        _ ≤ (4 * ‖rawCircle p - 1‖) * ‖rawCircle p‖ := by
          gcongr
    linarith
  · have hd_pos : 0 < deltaY p₀.1 := lt_of_le_of_ne (deltaY_nonneg p₀.1) (Ne.symm hd)
    have hlam : ContinuousAt lam p₀ := continuousAt_lam_of_delta_pos hd_pos
    have hraw : ContinuousAt rawCircle p₀ := by
      refine ContinuousAt.add ?_ (Complex.continuous_ofReal.continuousAt.comp hlam)
      exact (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub hlam)).mul
        (continuous_circle_coe.comp (continuous_fst.comp continuous_fst)).continuousAt
    have hnorm_ne : ((‖rawCircle p₀‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr (rawCircle_ne_zero p₀)
    exact hraw.div (Complex.continuous_ofReal.continuousAt.comp hraw.norm) hnorm_ne

lemma continuous_zPrime : Continuous zPrime :=
  continuous_zPrimeVal.subtype_mk _

lemma continuous_sPrimeVal : Continuous sPrimeVal := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases hd : deltaY p₀.1 = 0
  · have hx0 := (deltaY_eq_zero_iff p₀.1).mp hd
    have hs0 : sPrimeVal p₀ = 0 := by
      dsimp [sPrimeVal]; rw [hx0]; simp
    rw [ContinuousAt, hs0, Metric.tendsto_nhds]
    intro ε hε
    have hcont_s : Continuous (fun p : BaseY × unitInterval => (p.1.2 : ℝ)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hs_eq0 : (fun p : BaseY × unitInterval => (p.1.2 : ℝ)) p₀ = 0 := by
      dsimp; rw [hx0]; rfl
    have hlt_s : ∀ᶠ p in 𝓝 p₀, (p.1.2 : ℝ) < ε :=
      (isOpen_lt hcont_s continuous_const).mem_nhds (by
        change (p₀.1.2 : ℝ) < ε; rw [hx0]; exact hε)
    filter_upwards [hlt_s] with p hp_s
    rw [Real.dist_eq, sub_zero]
    dsimp [sPrimeVal]
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (lam_le_one p)) p.1.2.2.1)]
    calc
      (1 - lam p) * (p.1.2 : ℝ) ≤ 1 * (p.1.2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith [lam_nonneg p]) p.1.2.2.1
      _ = (p.1.2 : ℝ) := one_mul _
      _ < ε := hp_s
  · have hd_pos : 0 < deltaY p₀.1 := lt_of_le_of_ne (deltaY_nonneg p₀.1) (Ne.symm hd)
    have hlam : ContinuousAt lam p₀ := continuousAt_lam_of_delta_pos hd_pos
    exact (continuousAt_const.sub hlam).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).continuousAt

lemma continuous_sPrime : Continuous sPrime :=
  continuous_sPrimeVal.subtype_mk _

noncomputable def retractY : C(BaseY × unitInterval, BaseY × unitInterval) where
  toFun p := ((zPrime p, sPrime p), ⟨tPrime p, tPrime_mem p⟩)
  continuous_toFun := (continuous_zPrime.prodMk continuous_sPrime).prodMk
    (continuous_tPrime.subtype_mk _)

lemma retractY_zero (x : BaseY) : retractY (x, 0) = (x, 0) := by
  ext
  · exact congrArg (fun z : Circle => (z : ℂ)) (zPrime_at_zero x)
  · exact congrArg (fun s : unitInterval => (s : ℝ)) (sPrime_at_zero x)
  · change tPrime (x, 0) = 0
    unfold tPrime
    have h : (0 : ℝ) - 4 * deltaY x ≤ 0 := by linarith [deltaY_nonneg x]
    exact max_eq_left h

lemma retractY_base (t : unitInterval) : retractY ((1, 0), t) = ((1, 0), t) := by
  ext
  · exact congrArg (fun z : Circle => (z : ℂ)) (zPrime_at_base t)
  · exact congrArg (fun s : unitInterval => (s : ℝ)) (sPrime_at_base t)
  · change tPrime ((1, 0), t) = (t : ℝ)
    dsimp [tPrime, deltaY]
    norm_num
    exact t.2.1

lemma retractY_image (p : BaseY × unitInterval) :
    (retractY p).2 = 0 ∨ (retractY p).1 = (1, 0) := by
  by_cases ht : tPrime p = 0
  · left
    ext
    exact ht
  · right
    have htpos : 0 < tPrime p := lt_of_le_of_ne (tPrime_mem p).1 (Ne.symm ht)
    ext
    · exact congrArg (fun z : Circle => (z : ℂ)) (zPrime_of_tPrime_pos htpos)
    · exact congrArg (fun s : unitInterval => (s : ℝ)) (sPrime_of_tPrime_pos htpos)

lemma deformY_mem (p : BaseY × unitInterval) :
    (1 - (p.2 : ℝ)) * (p.1.2 : ℝ) + (p.2 : ℝ) ∈ unitInterval := by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr p.2.2.2) p.1.2.2.1) p.2.2.1
  · nlinarith [p.1.2.2.1, p.1.2.2.2, p.2.2.1, p.2.2.2]

noncomputable def deformY : C(BaseY × unitInterval, BaseY) where
  toFun p := (p.1.1, ⟨(1 - (p.2 : ℝ)) * (p.1.2 : ℝ) + (p.2 : ℝ), deformY_mem p⟩)
  continuous_toFun := (continuous_fst.comp continuous_fst).prodMk
    (Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).add
        (continuous_subtype_val.comp continuous_snd))
      deformY_mem)

lemma deformY_zero (x : BaseY) : deformY (x, 0) = x := by
  ext <;> simp [deformY]

lemma deformY_one (x : BaseY) : (deformY (x, 1)).2 = 1 := by
  ext
  simp [deformY]

lemma no_rel_deform_Y :
    ¬ (∃ K : C(BaseY × unitInterval, BaseY),
      (∀ x : BaseY, K (x, 0) = x) ∧
      (∀ x : BaseY, K (x, 1) ∈ ({(1, 0)} : Set BaseY) ∪ Set.range (fun z : Circle => (z, 1))) ∧
      (∀ t : unitInterval, K ((1, 0), t) = (1, 0))) := by
  rintro ⟨K, hK0, hK1, hKa⟩
  let f : BaseY → BaseY := fun x => K (x, 1)
  have hf_cont : Continuous f := K.continuous.comp (continuous_id.prodMk continuous_const)
  let U0 : Set BaseY := {x | (f x).2 = 0}
  let U1 : Set BaseY := {x | (f x).2 = 1}
  have hU0_closed : IsClosed U0 := isClosed_eq (continuous_snd.comp hf_cont) continuous_const
  have hU1_closed : IsClosed U1 := isClosed_eq (continuous_snd.comp hf_cont) continuous_const
  have hdisj : Disjoint U0 U1 := Set.disjoint_iff.mpr fun x ⟨hx0, hx1⟩ => by
    have : (0 : unitInterval) = 1 := hx0.symm.trans hx1
    exact zero_ne_one this
  have hunion : U0 ∪ U1 = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, U0, U1, Set.mem_ofPred_eq]
    rcases hK1 x with h | ⟨z, hz⟩
    · left; change (K (x, 1)).2 = 0; rw [h]
    · right; change (K (x, 1)).2 = 1; rw [← hz]
  have hU0_open : IsOpen U0 := by
    have hcomp : U0ᶜ = U1 := by
      ext x
      constructor
      · intro hx
        have hmem : x ∈ U0 ∪ U1 := hunion ▸ Set.mem_univ x
        rcases hmem with h0 | h1
        · exact absurd h0 hx
        · exact h1
      · intro hx1 hx0
        exact Set.disjoint_left.mp hdisj hx0 hx1
    rw [← isClosed_compl_iff, hcomp]
    exact hU1_closed
  have hclopen : IsClopen U0 := ⟨hU0_closed, hU0_open⟩
  have haU0 : ((1 : Circle), (0 : unitInterval)) ∈ U0 := by
    change (K ((1, 0), 1)).2 = 0
    rw [hKa 1]
  have hU0_univ : U0 = Set.univ := hclopen.eq_univ ⟨(1, 0), haU0⟩
  have hK1_base : ∀ z : Circle, K ((z, 0), 1) = (1, 0) := by
    intro z
    have hzU0 : (z, (0 : unitInterval)) ∈ U0 := hU0_univ ▸ Set.mem_univ _
    rcases hK1 (z, 0) with h | ⟨w, hw⟩
    · exact h
    · exfalso
      have hz0 : (f (z, 0)).2 = 0 := hzU0
      have hz1 : (f (z, 0)).2 = 1 := by change (K ((z, 0), 1)).2 = 1; rw [← hw]
      exact zero_ne_one (hz0.symm.trans hz1)
  let γ0 : C(unitInterval, Circle) :=
    ⟨fun t => Circle.exp (2 * π * (t : ℝ)),
      Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩
  let γ1 : C(unitInterval, Circle) := ContinuousMap.const unitInterval 1
  let H : γ0.HomotopyRel γ1 {0, 1} :=
    { toFun := fun p => (K ((γ0 p.2, 0), p.1)).1
      continuous_toFun := continuous_fst.comp (K.continuous.comp
        (((γ0.continuous.comp continuous_snd).prodMk continuous_const).prodMk continuous_fst))
      map_zero_left := fun t => by simp [hK0]
      map_one_left := fun t => by simp [hK1_base (γ0 t), γ1]
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · have hg : γ0 0 = 1 := by simp [γ0]
          change (K ((γ0 0, 0), s)).1 = γ0 0
          rw [hg, hKa s]
        · have hg : γ0 1 = 1 := by simp [γ0]
          change (K ((γ0 1, 0), s)).1 = γ0 1
          rw [hg, hKa s] }
  have hhom : γ0.HomotopicRel γ1 {0, 1} := ⟨H⟩
  have h0 : γ0 0 = Circle.exp 0 := by simp [γ0]
  have h1 : γ1 0 = Circle.exp 0 := by simp [γ1]
  have hlift := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel hhom 0 h0 h1
  let Γ0 : C(unitInterval, ℝ) := ⟨fun t => 2 * π * (t : ℝ), continuous_const.mul continuous_subtype_val⟩
  let Γ1 : C(unitInterval, ℝ) := ContinuousMap.const unitInterval 0
  have hΓ0 : Γ0 = Circle.isCoveringMap_exp.liftPath γ0 0 h0 :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' (γ := γ0) (e := 0) (γ_0 := h0)).mpr
      ⟨by ext t; rfl, by simp [Γ0]⟩
  have hΓ1 : Γ1 = Circle.isCoveringMap_exp.liftPath γ1 0 h1 :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' (γ := γ1) (e := 0) (γ_0 := h1)).mpr
      ⟨by ext t; simp [γ1, Γ1], by simp [Γ1]⟩
  rw [← hΓ0, ← hΓ1] at hlift
  have hval : 2 * π = 0 := by simp [Γ0, Γ1] at hlift
  exact Real.two_pi_pos.ne' hval

end Solution_mo_488298

theorem OMA.solution : type_of% @OMA.S_mo_488298.main := by
  intro hmain
  let X := ULift Solution_mo_488298.BaseY
  let a : X := ULift.up (1, 0)
  let A : Set X := ULift.up '' (({(1, 0)} : Set Solution_mo_488298.BaseY) ∪
    Set.range (fun z : Circle => (z, 1)))
  have ha : a ∈ A := ⟨(1, 0), Or.inl rfl, rfl⟩
  have ha_closed : IsClosed ({a} : Set X) := isClosed_singleton
  let r : C(X × unitInterval, X × unitInterval) :=
    { toFun := fun p =>
        let q := Solution_mo_488298.retractY (p.1.down, p.2)
        (ULift.up q.1, q.2)
      continuous_toFun :=
        (continuous_uliftUp.comp (continuous_fst.comp
          (Solution_mo_488298.retractY.continuous.comp
            ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd)))).prodMk
          (continuous_snd.comp (Solution_mo_488298.retractY.continuous.comp
            ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd))) }
  have hr : (∀ x : X, r (x, 0) = (x, 0)) ∧
      (∀ t : unitInterval, r (a, t) = (a, t)) ∧
      (∀ z : X × unitInterval, (r z).2 = 0 ∨ (r z).1 = a) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rcases x with ⟨y⟩
      have hy := Solution_mo_488298.retractY_zero y
      ext <;> simp [r, hy]
    · intro t
      have ht := Solution_mo_488298.retractY_base t
      ext <;> simp [r, a, ht]
    · intro z
      rcases Solution_mo_488298.retractY_image (z.1.down, z.2) with h | h
      · left; exact h
      · right; exact congrArg ULift.up h
  let H : C(X × unitInterval, X) :=
    { toFun := fun p => ULift.up (Solution_mo_488298.deformY (p.1.down, p.2))
      continuous_toFun := continuous_uliftUp.comp
        (Solution_mo_488298.deformY.continuous.comp
          ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd)) }
  have hH : (∀ x : X, H (x, 0) = x) ∧ (∀ x : X, H (x, 1) ∈ A) := by
    refine ⟨?_, ?_⟩
    · intro x
      rcases x with ⟨y⟩
      simp [H, Solution_mo_488298.deformY_zero]
    · intro x
      refine ⟨Solution_mo_488298.deformY (x.down, 1), Or.inr ?_, rfl⟩
      refine ⟨(Solution_mo_488298.deformY (x.down, 1)).1, ?_⟩
      ext
      · rfl
      · exact (congrArg Subtype.val (Solution_mo_488298.deformY_one x.down)).symm
  rcases hmain X A a ha ha_closed ⟨r, hr⟩ ⟨H, hH⟩ with ⟨K, hK0, hK1, hKa⟩
  apply Solution_mo_488298.no_rel_deform_Y
  refine ⟨⟨fun p => (K (ULift.up p.1, p.2)).down, continuous_uliftDown.comp
    (K.continuous.comp ((continuous_uliftUp.comp continuous_fst).prodMk continuous_snd))⟩, ?_, ?_, ?_⟩
  · intro y
    simpa using congrArg ULift.down (hK0 (ULift.up y))
  · intro y
    rcases hK1 (ULift.up y) with ⟨w, hw, hweq⟩
    have hdown : (K (ULift.up y, 1)).down = w := by simpa using congrArg ULift.down hweq.symm
    dsimp
    rw [hdown]
    exact hw
  · intro t
    simpa [a] using congrArg ULift.down (hKa t)
