import OMAStatements.S_mo_417593

open OMA.S_mo_417593
open MeasureTheory

section Helpers

private noncomputable def fLog (x : ℝ) : ℝ := Real.log (1 + |x|)

private lemma fLog_nonneg (x : ℝ) : 0 ≤ fLog x :=
  Real.log_nonneg (by linarith [abs_nonneg x])

private lemma fLog_continuous : Continuous fLog :=
  Continuous.log (by fun_prop) (fun x => by positivity)

private lemma fLog_lipschitz_aux {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Real.log (1 + v) - Real.log (1 + u) ≤ v - u := by
  have hu1 : (0 : ℝ) < 1 + u := by linarith
  have hv1 : (0 : ℝ) < 1 + v := by linarith
  rw [← Real.log_div hv1.ne' hu1.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hv1 hu1)
  have h2 : (1 + v) / (1 + u) - 1 = (v - u) / (1 + u) := by
    field_simp; ring
  rw [h2] at h1
  exact h1.trans (div_le_self (by linarith) (by linarith))

private lemma fLog_lipschitz (x y : ℝ) : |fLog x - fLog y| ≤ |x - y| := by
  dsimp [fLog]
  rcases le_total |x| |y| with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith)))]
    exact (fLog_lipschitz_aux (abs_nonneg x) h).trans (by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub y x)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith)))]
    exact (fLog_lipschitz_aux (abs_nonneg y) h).trans (abs_sub_abs_le_abs_sub x y)

private lemma meanOsc_le_of_const {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : IntervalIntegrable g volume a b) (c : ℝ) :
    meanOsc g a b ≤ 2 * (b - a)⁻¹ * ∫ y in a..b, |g y - c| := by
  have hL : 0 < b - a := sub_pos.mpr hab
  have h_avg : |c - average g a b| ≤ (b - a)⁻¹ * ∫ y in a..b, |g y - c| := by
    have hc : c = (b - a)⁻¹ * ∫ _ in a..b, c := by
      simp [intervalIntegral.integral_const, hL.ne']
    have hsub : c - average g a b = (b - a)⁻¹ * ∫ y in a..b, (c - g y) := by
      change c - (b - a)⁻¹ * ∫ y in a..b, g y = (b - a)⁻¹ * ∫ y in a..b, (c - g y)
      conv_lhs => rw [hc]
      rw [← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const hg]
    rw [hsub, abs_mul, abs_of_pos (inv_pos.mpr hL)]
    gcongr
    calc |∫ y in a..b, (c - g y)|
        ≤ ∫ y in a..b, |c - g y| :=
          intervalIntegral.abs_integral_le_integral_abs hab.le
      _ = ∫ y in a..b, |g y - c| :=
          intervalIntegral.integral_congr fun y _ => abs_sub_comm c (g y)
  have h_abs_int : IntervalIntegrable (fun y => |g y - c|) volume a b :=
    (hg.sub intervalIntegrable_const).abs
  have h_osc_int : IntervalIntegrable (fun y => |g y - average g a b|) volume a b :=
    (hg.sub intervalIntegrable_const).abs
  have h_pt : ∀ y ∈ Set.Icc a b,
      |g y - average g a b| ≤ |g y - c| + |c - average g a b| := fun y _ => by
    calc |g y - average g a b| = |(g y - c) + (c - average g a b)| := by ring_nf
      _ ≤ |g y - c| + |c - average g a b| := abs_add_le _ _
  have h_mono := intervalIntegral.integral_mono_on hab.le h_osc_int
    (h_abs_int.add intervalIntegrable_const) h_pt
  rw [intervalIntegral.integral_add h_abs_int intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h_mono
  dsimp [meanOsc]
  calc (b - a)⁻¹ * ∫ y in a..b, |g y - average g a b|
      ≤ (b - a)⁻¹ * ((∫ y in a..b, |g y - c|) + (b - a) * |c - average g a b|) := by
        gcongr
    _ = (b - a)⁻¹ * (∫ y in a..b, |g y - c|) + |c - average g a b| := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
    _ ≤ (b - a)⁻¹ * (∫ y in a..b, |g y - c|) + (b - a)⁻¹ * ∫ y in a..b, |g y - c| := by
        gcongr
    _ = 2 * (b - a)⁻¹ * ∫ y in a..b, |g y - c| := by ring

private lemma meanOsc_fLog_le_two_mul {a b : ℝ} (hab : a < b) :
    meanOsc fLog a b ≤ 2 * (b - a) := by
  have hint : IntervalIntegrable fLog volume a b := fLog_continuous.intervalIntegrable a b
  refine (meanOsc_le_of_const hab hint (fLog a)).trans ?_
  have h_mono : ∫ y in a..b, |fLog y - fLog a| ≤ ∫ _ in a..b, (b - a) := by
    refine intervalIntegral.integral_mono_on hab.le
      ((hint.sub intervalIntegrable_const).abs) intervalIntegrable_const ?_
    intro y hy
    calc |fLog y - fLog a| ≤ |y - a| := fLog_lipschitz y a
      _ = y - a := abs_of_nonneg (sub_nonneg.mpr hy.1)
      _ ≤ b - a := sub_le_sub_right hy.2 a
  rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
  calc 2 * (b - a)⁻¹ * ∫ y in a..b, |fLog y - fLog a|
      ≤ 2 * (b - a)⁻¹ * ((b - a) * (b - a)) := by gcongr
    _ = 2 * (b - a) := by field_simp

private lemma integral_log_one_add_sub {M : ℝ} (hM : 0 ≤ M) :
    ∫ y in (0 : ℝ)..M, (Real.log (1 + M) - Real.log (1 + y)) ≤ M := by
  have hcont : ContinuousOn (fun y : ℝ => Real.log (1 + y)) (Set.uIcc 0 M) := by
    refine ContinuousOn.log (by fun_prop) (fun y hy => ?_)
    rw [Set.uIcc_of_le hM] at hy
    linarith [hy.1]
  have hint : IntervalIntegrable (fun y : ℝ => Real.log (1 + y)) volume 0 M :=
    hcont.intervalIntegrable
  have h_log : ∫ y in (0 : ℝ)..M, Real.log (1 + y) = (1 + M) * Real.log (1 + M) - M := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) M,
        HasDerivAt (fun t => (1 + t) * Real.log (1 + t) - t) (Real.log (1 + y)) y := by
      intro y hy
      rw [Set.uIcc_of_le hM] at hy
      have hy1 : (0 : ℝ) < 1 + y := by linarith [hy.1]
      have h1 : HasDerivAt (fun t => 1 + t) 1 y := by simpa using (hasDerivAt_id y).const_add 1
      have h2 : HasDerivAt (fun t => Real.log (1 + t)) ((1 + y)⁻¹ * 1) y :=
        (Real.hasDerivAt_log hy1.ne').comp y h1
      have h3 := (h1.mul h2).sub (hasDerivAt_id y)
      refine h3.congr_deriv ?_
      field_simp [hy1.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, h_log]
  have hpos : 0 ≤ Real.log (1 + M) := Real.log_nonneg (by linarith)
  linarith

private lemma isBMO_fLog : IsBMO fLog := by
  refine ⟨fLog_continuous.locallyIntegrable, 8, fun a b hab => ?_⟩
  have hL : 0 < b - a := sub_pos.mpr hab
  let M : ℝ := max |a| |b|
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  have ha_le : |a| ≤ M := le_max_left _ _
  have hb_le : |b| ≤ M := le_max_right _ _
  have hint : IntervalIntegrable fLog volume a b := fLog_continuous.intervalIntegrable a b
  refine (meanOsc_le_of_const hab hint (Real.log (1 + M))).trans ?_
  by_cases hML : M ≤ 2 * (b - a)
  · have h_abs_eq : ∀ y ∈ Set.Icc a b,
        |fLog y - Real.log (1 + M)| = Real.log (1 + M) - Real.log (1 + |y|) := by
      intro y hy
      have hyM : |y| ≤ M := abs_le.mpr
        ⟨by linarith [neg_le_abs a, ha_le, hy.1], by linarith [le_abs_self b, hb_le, hy.2]⟩
      have hsub : 0 ≤ Real.log (1 + M) - Real.log (1 + |y|) :=
        sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
      dsimp [fLog]
      rw [abs_sub_comm, abs_of_nonneg hsub]
    have h_int_nonneg : ∀ y : ℝ, |y| ≤ M → 0 ≤ Real.log (1 + M) - Real.log (1 + |y|) := by
      intro y hy
      exact sub_nonneg.mpr (Real.log_le_log (by linarith [abs_nonneg y]) (by linarith))
    have h_cont : Continuous (fun y : ℝ => Real.log (1 + M) - Real.log (1 + |y|)) :=
      continuous_const.sub fLog_continuous
    have ha_ge : -M ≤ a := by linarith [neg_le_abs a, ha_le]
    have hb_le' : b ≤ M := by linarith [le_abs_self b, hb_le]
    have h_sub_int : ∫ y in a..b, |fLog y - Real.log (1 + M)| ≤
        ∫ y in (-M)..M, (Real.log (1 + M) - Real.log (1 + |y|)) := by
      rw [intervalIntegral.integral_congr (fun y hy => h_abs_eq y (Set.uIcc_of_le hab.le ▸ hy))]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (h_cont.intervalIntegrable (μ := volume) (-M) a) (h_cont.intervalIntegrable (μ := volume) a M)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (h_cont.intervalIntegrable (μ := volume) a b) (h_cont.intervalIntegrable (μ := volume) b M)
      have hL1 : 0 ≤ ∫ y in (-M)..a, (Real.log (1 + M) - Real.log (1 + |y|)) :=
        intervalIntegral.integral_nonneg ha_ge fun y hy =>
          h_int_nonneg y (abs_le.mpr ⟨hy.1, by linarith [hy.2, hb_le', hab]⟩)
      have hR1 : 0 ≤ ∫ y in b..M, (Real.log (1 + M) - Real.log (1 + |y|)) :=
        intervalIntegral.integral_nonneg hb_le' fun y hy =>
          h_int_nonneg y (abs_le.mpr ⟨by linarith [hy.1, ha_ge, hab], hy.2⟩)
      linarith
    have h_symm : ∫ y in (-M)..M, (Real.log (1 + M) - Real.log (1 + |y|)) =
        2 * ∫ y in (0 : ℝ)..M, (Real.log (1 + M) - Real.log (1 + y)) := by
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (h_cont.intervalIntegrable (μ := volume) (-M) 0) (h_cont.intervalIntegrable (μ := volume) 0 M)).symm
      have hleft : ∫ y in (-M)..0, (Real.log (1 + M) - Real.log (1 + |y|)) =
          ∫ y in (0 : ℝ)..M, (Real.log (1 + M) - Real.log (1 + y)) := by
        have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := M)
          (f := fun y => Real.log (1 + M) - Real.log (1 + |y|))
        simp only [neg_zero, abs_neg] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le hM_nonneg] at hy
        rw [abs_of_nonneg hy.1]
      have hright : ∫ y in (0 : ℝ)..M, (Real.log (1 + M) - Real.log (1 + |y|)) =
          ∫ y in (0 : ℝ)..M, (Real.log (1 + M) - Real.log (1 + y)) := by
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [Set.uIcc_of_le hM_nonneg] at hy
        rw [abs_of_nonneg hy.1]
      linarith
    have h_bound : ∫ y in a..b, |fLog y - Real.log (1 + M)| ≤ 2 * M :=
      h_sub_int.trans (h_symm ▸ (mul_le_mul_of_nonneg_left (integral_log_one_add_sub hM_nonneg) (by norm_num)))
    calc 2 * (b - a)⁻¹ * ∫ y in a..b, |fLog y - Real.log (1 + M)|
        ≤ 2 * (b - a)⁻¹ * (2 * M) := by gcongr
      _ ≤ 2 * (b - a)⁻¹ * (2 * (2 * (b - a))) := by gcongr
      _ = 8 := by field_simp; ring
  · push Not at hML
    have h_pt : ∀ y ∈ Set.Icc a b, |fLog y - Real.log (1 + M)| ≤ Real.log 2 := by
      intro y hy
      have hyM : |y| ≤ M := abs_le.mpr
        ⟨by linarith [neg_le_abs a, ha_le, hy.1], by linarith [le_abs_self b, hb_le, hy.2]⟩
      have hy_low : M / 2 < |y| := by
        rcases le_max_iff.mp (le_refl M) with _ | _
        · rcases le_or_gt 0 a with ha0 | ha0
          · have haM : a = M := by rw [← abs_of_nonneg ha0]; exact le_antisymm ha_le (by assumption)
            have hy0 : 0 ≤ y := by linarith [hy.1]
            rw [abs_of_nonneg hy0]
            linarith [hy.1]
          · have haM : -a = M := by rw [← abs_of_neg ha0]; exact le_antisymm ha_le (by assumption)
            have hy0 : y < 0 := by linarith [hy.2]
            rw [abs_of_neg hy0]
            linarith [hy.2]
        · rcases le_or_gt 0 b with hb0 | hb0
          · have hbM : b = M := by rw [← abs_of_nonneg hb0]; exact le_antisymm hb_le (by assumption)
            have hy0 : 0 < y := by linarith [hy.1]
            rw [abs_of_nonneg hy0.le]
            linarith [hy.1]
          · have hbM : -b = M := by rw [← abs_of_neg hb0]; exact le_antisymm hb_le (by assumption)
            have hy0 : y ≤ 0 := by linarith [hy.2]
            rw [abs_of_nonpos hy0]
            linarith [hy.2]
      dsimp [fLog]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith)))]
      rw [← Real.log_div (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
    have h_mono := intervalIntegral.integral_mono_on hab.le
      ((hint.sub intervalIntegrable_const).abs) intervalIntegrable_const h_pt
    rw [intervalIntegral.integral_const, smul_eq_mul] at h_mono
    have h_log2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    calc 2 * (b - a)⁻¹ * ∫ y in a..b, |fLog y - Real.log (1 + M)|
        ≤ 2 * (b - a)⁻¹ * ((b - a) * Real.log 2) := by gcongr
      _ = 2 * Real.log 2 := by field_simp
      _ ≤ 8 := by linarith

private lemma isVMO_fLog : IsVMO fLog := by
  refine ⟨isBMO_fLog, fun ε hε => ⟨ε / 2, by linarith, fun a b hab hba => ?_⟩⟩
  exact (meanOsc_fLog_le_two_mul hab).trans_lt (by linarith)

private lemma not_isBMO_fLog_sq : ¬ IsBMO (fun x => fLog x * fLog x) := by
  rintro ⟨_, C, hC⟩
  let h : ℝ → ℝ := fun x => fLog x * fLog x
  have h_cont : Continuous h := fLog_continuous.mul fLog_continuous
  let R : ℝ := max 4 (2 * Real.exp (4 * max C 0 / Real.log 2 + 1))
  have hR4 : 4 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hC_R := hC 0 R hR_pos
  let A : ℝ := average h 0 R
  have hint_fn : ∀ c d : ℝ, IntervalIntegrable (fun y => |h y - A|) volume c d :=
    fun c d => ((h_cont.sub continuous_const).abs.intervalIntegrable c d)
  have h_split : (∫ y in (0 : ℝ)..(R / 4), |h y - A|) + (∫ y in (3 * R / 4)..R, |h y - A|) ≤
      ∫ y in (0 : ℝ)..R, |h y - A| := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_fn 0 (R / 4)) (hint_fn (R / 4) R)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_fn (R / 4) (3 * R / 4)) (hint_fn (3 * R / 4) R)
    have h_mid : 0 ≤ ∫ y in (R / 4)..(3 * R / 4), |h y - A| :=
      intervalIntegral.integral_nonneg (by linarith) (fun y _ => abs_nonneg _)
    linarith
  have h_shift : ∫ y in (3 * R / 4)..R, |h y - A| =
      ∫ y in (0 : ℝ)..(R / 4), |h (y + 3 * R / 4) - A| := by
    simpa [zero_add, show R / 4 + 3 * R / 4 = R by ring] using
      (intervalIntegral.integral_comp_add_right (fun y => |h y - A|) (3 * R / 4)
        (a := 0) (b := R / 4)).symm
  have h_comb : ∫ y in (0 : ℝ)..(R / 4), (|h y - A| + |h (y + 3 * R / 4) - A|) ≤
      ∫ y in (0 : ℝ)..R, |h y - A| := by
    rw [intervalIntegral.integral_add (f := fun y => |h y - A|) (g := fun y => |h (y + 3 * R / 4) - A|)
      (hint_fn 0 (R / 4))
      (((h_cont.comp (continuous_id.add continuous_const)).sub continuous_const).abs.intervalIntegrable 0 (R / 4))]
    linarith
  have h_lower : ∀ y ∈ Set.Icc (0 : ℝ) (R / 4),
      Real.log 2 * Real.log (1 + 3 * R / 4) ≤ |h y - A| + |h (y + 3 * R / 4) - A| := by
    intro y hy
    have hy0 : 0 ≤ y := hy.1
    have hy4 : y ≤ R / 4 := hy.2
    have h_tri : h (y + 3 * R / 4) - h y ≤ |h y - A| + |h (y + 3 * R / 4) - A| := by
      have := (le_abs_self (h (y + 3 * R / 4) - h y)).trans (abs_sub_le (h (y + 3 * R / 4)) A (h y))
      rw [abs_sub_comm A (h y)] at this
      linarith
    have h_f1 : fLog y = Real.log (1 + y) := by simp [fLog, abs_of_nonneg hy0]
    have h_f2 : fLog (y + 3 * R / 4) = Real.log (1 + y + 3 * R / 4) := by
      simp [fLog, abs_of_nonneg (by linarith : 0 ≤ y + 3 * R / 4), add_assoc]
    have h_diff_log : Real.log 2 ≤ Real.log (1 + y + 3 * R / 4) - Real.log (1 + y) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (by positivity)]; linarith)
    have h_sum_log : Real.log (1 + 3 * R / 4) ≤ Real.log (1 + y + 3 * R / 4) + Real.log (1 + y) := by
      have h1 : Real.log (1 + 3 * R / 4) ≤ Real.log (1 + y + 3 * R / 4) :=
        Real.log_le_log (by positivity) (by linarith)
      have h2 : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
      linarith
    have h_mul : Real.log 2 * Real.log (1 + 3 * R / 4) ≤
        (Real.log (1 + y + 3 * R / 4) - Real.log (1 + y)) *
        (Real.log (1 + y + 3 * R / 4) + Real.log (1 + y)) :=
      mul_le_mul h_diff_log h_sum_log (Real.log_nonneg (by linarith))
        (sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith)))
    have h_sq : h (y + 3 * R / 4) - h y =
        (Real.log (1 + y + 3 * R / 4) - Real.log (1 + y)) *
        (Real.log (1 + y + 3 * R / 4) + Real.log (1 + y)) := by
      dsimp [h]; rw [h_f1, h_f2]; ring
    linarith
  have h_int_lower : (R / 4) * (Real.log 2 * Real.log (1 + 3 * R / 4)) ≤
      ∫ y in (0 : ℝ)..R, |h y - A| := by
    have h_mono := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ R / 4)
      intervalIntegrable_const
      ((hint_fn 0 (R / 4)).add
        (((h_cont.comp (continuous_id.add continuous_const)).sub continuous_const).abs.intervalIntegrable 0 (R / 4)))
      h_lower
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h_mono
    exact h_mono.trans h_comb
  have h_mean_lower : (1 / 4 : ℝ) * Real.log 2 * Real.log (1 + 3 * R / 4) ≤ meanOsc h 0 R := by
    dsimp [meanOsc]
    rw [sub_zero]
    calc (1 / 4 : ℝ) * Real.log 2 * Real.log (1 + 3 * R / 4)
        = R⁻¹ * ((R / 4) * (Real.log 2 * Real.log (1 + 3 * R / 4))) := by field_simp
      _ ≤ R⁻¹ * ∫ y in (0 : ℝ)..R, |h y - A| := by gcongr
  have h_log_big : 4 * max C 0 / Real.log 2 + 1 < Real.log (1 + 3 * R / 4) := by
    have hR_exp : 2 * Real.exp (4 * max C 0 / Real.log 2 + 1) ≤ R := le_max_right _ _
    have hR_lt : Real.exp (4 * max C 0 / Real.log 2 + 1) < 1 + 3 * R / 4 := by
      have hexp_pos : 0 < Real.exp (4 * max C 0 / Real.log 2 + 1) := Real.exp_pos _
      linarith
    rw [← Real.log_exp (4 * max C 0 / Real.log 2 + 1)]
    exact Real.log_lt_log (Real.exp_pos _) hR_lt
  have h_log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_lt : C < (1 / 4 : ℝ) * Real.log 2 * Real.log (1 + 3 * R / 4) := by
    calc C ≤ max C 0 := le_max_left _ _
      _ < max C 0 + Real.log 2 / 4 := by linarith
      _ = (1 / 4 : ℝ) * Real.log 2 * (4 * max C 0 / Real.log 2 + 1) := by field_simp
      _ < (1 / 4 : ℝ) * Real.log 2 * Real.log (1 + 3 * R / 4) := by
        gcongr
  linarith

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_417593.main := by
  exact ⟨fLog, fLog, isVMO_fLog, isVMO_fLog, fun hv => not_isBMO_fLog_sq hv.1⟩
