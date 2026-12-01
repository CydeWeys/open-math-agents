import OMAStatements.S_mo_483839

namespace OMA.P_mo_483839

open MeasureTheory Filter Topology

private noncomputable def d : ℝ := 100000
private noncomputable def c : ℝ := 3 / 4

private noncomputable def lam (t : ℝ) : ℝ := max (1 - |t|) 0

private noncomputable def G (t : ℝ) : ℝ := lam t + c * (lam (t - d) + lam (t + d))

private noncomputable def F (t : ℝ) : ℂ := (G t : ℂ) / (1 + Complex.I * (t : ℂ))

private noncomputable def w (v : ℝ) : ℝ := 2 * ∫ t in (0 : ℝ)..1, (1 - t) * Real.cos (v * t)

private noncomputable def w' (v : ℝ) : ℝ := -2 * ∫ t in (0 : ℝ)..1, t * (1 - t) * Real.sin (v * t)

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h1 := Real.cos_add (x / 2) (x / 2)
    have h2 : x / 2 + x / 2 = x := by ring
    rw [h2] at h1
    have h3 := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  have hsin : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have h : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
    nlinarith [abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2),
      sq_abs (Real.sin (x / 2)), sq_abs (x / 2)]
  linarith

private lemma abs_sin_sub_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hab
      (Continuous.continuousOn Real.continuous_sin) (fun x _ => Real.hasDerivAt_sin x)
    have h1 : Real.sin b - Real.sin a = Real.cos ξ * (b - a) := by
      field_simp [sub_ne_zero.mpr hab.ne'] at hξ ⊢
      linarith
    rw [abs_sub_comm (Real.sin a) (Real.sin b), h1, abs_mul, abs_sub_comm b a]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one ξ)
  · simp
  · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos hba
      (Continuous.continuousOn Real.continuous_sin) (fun x _ => Real.hasDerivAt_sin x)
    have h1 : Real.sin a - Real.sin b = Real.cos ξ * (a - b) := by
      field_simp [sub_ne_zero.mpr hba.ne'] at hξ ⊢
      linarith
    rw [h1, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one ξ)

private lemma lam_continuous : Continuous lam := by
  unfold lam
  fun_prop

private lemma G_continuous : Continuous G := by
  unfold G
  have h1 : Continuous lam := lam_continuous
  have h2 : Continuous (fun t => lam (t - d)) := lam_continuous.comp (continuous_id.sub continuous_const)
  have h3 : Continuous (fun t => lam (t + d)) := lam_continuous.comp (continuous_add_const d)
  exact h1.add (continuous_const.mul (h2.add h3))

private lemma one_add_I_mul_ne_zero (t : ℝ) : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private lemma F_continuous : Continuous F := by
  unfold F
  refine Continuous.div (Complex.continuous_ofReal.comp G_continuous) ?_ one_add_I_mul_ne_zero
  fun_prop

private lemma lam_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : lam t = 0 := by
  simp only [lam, max_eq_right_iff]
  linarith

private lemma G_eq_zero_of_large {t : ℝ} (ht : d + 1 ≤ |t|) : G t = 0 := by
  have hd : (d : ℝ) = 100000 := rfl
  have h0 : 1 ≤ |t| := by linarith
  have h1 : 1 ≤ |t - d| := by
    rcases abs_cases t with ⟨_, _⟩ | ⟨_, _⟩
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  have h2 : 1 ≤ |t + d| := by
    rcases abs_cases t with ⟨_, _⟩ | ⟨_, _⟩
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  simp only [G, lam_eq_zero_of_one_le h0, lam_eq_zero_of_one_le h1, lam_eq_zero_of_one_le h2,
    add_zero, mul_zero]

private lemma G_hasCompactSupport : HasCompactSupport G := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Set.Icc (-(d + 1)) (d + 1))) ?_
  intro t ht
  rw [Function.mem_support] at ht
  rw [Set.mem_Icc]
  by_contra hnot
  apply ht
  apply G_eq_zero_of_large
  rw [not_and_or, not_le, not_le] at hnot
  rcases hnot with h1 | h2
  · rw [abs_of_neg (by unfold d at *; linarith)]; linarith
  · rw [abs_of_pos (by unfold d at *; linarith)]; linarith

private lemma F_hasCompactSupport : HasCompactSupport F := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Set.Icc (-(d + 1)) (d + 1))) ?_
  intro t ht
  rw [Function.mem_support] at ht
  rw [Set.mem_Icc]
  by_contra hnot
  apply ht
  have hge : d + 1 ≤ |t| := by
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by unfold d at *; linarith)]; linarith
    · rw [abs_of_pos (by unfold d at *; linarith)]; linarith
  simp only [F, G_eq_zero_of_large hge, Complex.ofReal_zero, zero_div]

private lemma integral_lam_eq (v : ℝ) :
    (∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) = (w v : ℂ) := by
  have hsupp : ∀ t : ℝ, t ∉ Set.Ioc (-1 : ℝ) 1 →
      Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ) = 0 := by
    intro t ht
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    have h1 : 1 ≤ |t| := by
      rcases ht with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [lam_eq_zero_of_one_le h1]
  have hint_supp : (∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) =
      ∫ t in (-1 : ℝ)..1, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ) := by
    have h1 : (∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) =
        ∫ t in Set.Ioc (-1 : ℝ) 1, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; ext t
      by_cases ht : t ∈ Set.Ioc (-1 : ℝ) 1
      · simp [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, hsupp t ht]
    rw [h1, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [hint_supp]
  have hcont : Continuous (fun t : ℝ => Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) :=
    Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp lam_continuous)
  have hsplit : (∫ t in (-1 : ℝ)..1, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) =
      (∫ t in (-1 : ℝ)..0, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) +
      ∫ t in (0 : ℝ)..1, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)).symm
  have hneg : (∫ t in (-1 : ℝ)..0, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) =
      ∫ t in (0 : ℝ)..1, Complex.exp ((-(v * t) : ℝ) * Complex.I) * (lam t : ℂ) := by
    let ψ : ℝ → ℂ := fun t => Complex.exp ((-(v * t) : ℝ) * Complex.I) * (lam t : ℂ)
    have h1 : (∫ t in (-1 : ℝ)..0, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) =
        ∫ t in (-1 : ℝ)..0, ψ (-t) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [ψ, lam, abs_neg]
    rw [h1, intervalIntegral.integral_comp_neg]
    simp [ψ]
  rw [hsplit, hneg]
  have hint_pos : IntervalIntegrable (fun t : ℝ => Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have hint_neg : IntervalIntegrable (fun t : ℝ => Complex.exp ((-(v * t) : ℝ) * Complex.I) * (lam t : ℂ)) volume 0 1 :=
    (Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp lam_continuous)).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add hint_neg hint_pos]
  have hcombine : (∫ t in (0 : ℝ)..1,
        Complex.exp ((-(v * t) : ℝ) * Complex.I) * (lam t : ℂ) +
        Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) =
      ∫ t in (0 : ℝ)..1, ((2 * ((1 - t) * Real.cos (v * t)) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hlam : lam t = 1 - t := by
      simp only [lam, abs_of_nonneg ht.1, max_eq_left_iff]
      linarith [ht.2]
    rw [hlam]
    push_cast
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [hcombine, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  unfold w
  push_cast
  rfl

private lemma integrable_exp_lam_shift (v s₀ : ℝ) :
    Integrable (fun t : ℝ => Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t + s₀) : ℂ)) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp (lam_continuous.comp (continuous_add_const s₀)))
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Set.Icc (-s₀ - 1) (-s₀ + 1))) ?_
    intro t ht
    rw [Function.mem_support] at ht
    rw [Set.mem_Icc]
    by_contra hnot
    apply ht
    have h1 : 1 ≤ |t + s₀| := by
      rw [not_and_or, not_le, not_le] at hnot
      rcases hnot with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [lam_eq_zero_of_one_le h1]

private lemma integral_G_eq (v : ℝ) :
    (∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (G t : ℂ)) =
      (((1 + 2 * c * Real.cos (d * v)) * w v : ℝ) : ℂ) := by
  have hint_lam : Integrable (fun t : ℝ => Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) := by
    simpa using integrable_exp_lam_shift v 0
  have hint_sub : Integrable (fun t : ℝ => Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t - d) : ℂ)) := by
    simpa [sub_eq_add_neg] using integrable_exp_lam_shift v (-d)
  have hint_add : Integrable (fun t : ℝ => Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t + d) : ℂ)) :=
    integrable_exp_lam_shift v d
  have hlam_shift_sub : (∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t - d) : ℂ)) =
      Complex.exp ((v * d : ℝ) * Complex.I) * (w v : ℂ) := by
    have h1 : (∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t - d) : ℂ)) =
        ∫ t : ℝ, Complex.exp ((v * (t + d) : ℝ) * Complex.I) * (lam t : ℂ) := by
      rw [← integral_add_right_eq_self _ d]
      simp
    rw [h1]
    have h2 : (fun t : ℝ => Complex.exp ((v * (t + d) : ℝ) * Complex.I) * (lam t : ℂ)) =
        fun t : ℝ => Complex.exp ((v * d : ℝ) * Complex.I) *
          (Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) := by
      ext t
      have hexp : ((v * (t + d) : ℝ) : ℂ) * Complex.I =
          ((v * d : ℝ) : ℂ) * Complex.I + ((v * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.exp_add, mul_assoc]
    rw [h2, integral_const_mul, integral_lam_eq]
  have hlam_shift_add : (∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t + d) : ℂ)) =
      Complex.exp ((-(v * d) : ℝ) * Complex.I) * (w v : ℂ) := by
    have h1 : (∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t + d) : ℂ)) =
        ∫ t : ℝ, Complex.exp ((v * (t - d) : ℝ) * Complex.I) * (lam t : ℂ) := by
      rw [← integral_sub_right_eq_self _ d]
      simp
    rw [h1]
    have h2 : (fun t : ℝ => Complex.exp ((v * (t - d) : ℝ) * Complex.I) * (lam t : ℂ)) =
        fun t : ℝ => Complex.exp ((-(v * d) : ℝ) * Complex.I) *
          (Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) := by
      ext t
      have hexp : ((v * (t - d) : ℝ) : ℂ) * Complex.I =
          ((-(v * d) : ℝ) : ℂ) * Complex.I + ((v * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.exp_add, mul_assoc]
    rw [h2, integral_const_mul, integral_lam_eq]
  have hexpand : (fun t : ℝ => Complex.exp ((v * t : ℝ) * Complex.I) * (G t : ℂ)) =
      (fun t : ℝ => Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ) +
        (c : ℂ) * (Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t - d) : ℂ) +
          Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t + d) : ℂ))) := by
    ext t
    simp only [G]
    push_cast
    ring
  have h1 : (∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (G t : ℂ)) =
      (∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) +
      (c : ℂ) * ((∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t - d) : ℂ)) +
        ∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t + d) : ℂ)) := by
    calc (∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (G t : ℂ))
        = ∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ) +
            (c : ℂ) * (Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t - d) : ℂ) +
              Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t + d) : ℂ)) := by rw [hexpand]
      _ = (∫ t : ℝ, Complex.exp ((v * t : ℝ) * Complex.I) * (lam t : ℂ)) +
            ∫ t : ℝ, (c : ℂ) * (Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t - d) : ℂ) +
              Complex.exp ((v * t : ℝ) * Complex.I) * (lam (t + d) : ℂ)) :=
          integral_add hint_lam ((hint_sub.add hint_add).const_mul (c : ℂ))
      _ = _ := by
          rw [integral_const_mul]
          congr 2
          exact integral_add hint_sub hint_add
  rw [h1, integral_lam_eq, hlam_shift_sub, hlam_shift_add]
  push_cast
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.cos_neg, Complex.sin_neg, mul_comm v d]
  ring

private lemma w_eq_of_ne_zero {v : ℝ} (hv : v ≠ 0) :
    w v = 2 * (1 - Real.cos v) / v ^ 2 := by
  let H : ℝ → ℝ := fun t => (1 - t) * Real.sin (v * t) / v - Real.cos (v * t) / v ^ 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H ((1 - t) * Real.cos (v * t)) t := by
    intro t _
    have hvt : HasDerivAt (fun x => v * x) v t := by
      simpa using (hasDerivAt_id t).const_mul v
    have h1 : HasDerivAt (fun x => (1 - x) * Real.sin (v * x))
        (-1 * Real.sin (v * t) + (1 - t) * (Real.cos (v * t) * v)) t := by
      have hlin : HasDerivAt (fun x => (1 : ℝ) - x) (-1) t := (hasDerivAt_id t).const_sub 1
      have hsin : HasDerivAt (fun x => Real.sin (v * x)) (Real.cos (v * t) * v) t :=
        (Real.hasDerivAt_sin (v * t)).comp t hvt
      exact hlin.mul hsin
    have h2 : HasDerivAt (fun x => Real.cos (v * x)) (-Real.sin (v * t) * v) t :=
      (Real.hasDerivAt_cos (v * t)).comp t hvt
    have hdiv1 := h1.div_const v
    have hdiv2 := h2.div_const (v ^ 2)
    refine (hdiv1.sub hdiv2).congr_deriv ?_
    field_simp [hv]
    ring
  have hint : IntervalIntegrable (fun t => (1 - t) * Real.cos (v * t)) volume 0 1 :=
    (by fun_prop : Continuous fun t => (1 - t) * Real.cos (v * t)).intervalIntegrable 0 1
  unfold w
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [H, mul_one, mul_zero, sub_self, zero_mul, zero_div, Real.cos_zero, Real.sin_zero, zero_sub]
  ring

private lemma w_lower_bound (v : ℝ) : (1 - Real.cos v) / (1 + v ^ 2) ≤ w v := by
  by_cases hv : 1 ≤ |v|
  · have hv0 : v ≠ 0 := by intro h0; rw [h0, abs_zero] at hv; linarith
    rw [w_eq_of_ne_zero hv0]
    have hcos : 0 ≤ 1 - Real.cos v := by linarith [Real.cos_le_one v]
    have hv2 : 1 ≤ v ^ 2 := by nlinarith [sq_abs v]
    have hden1 : 0 < v ^ 2 := by linarith
    have hden2 : 0 < 1 + v ^ 2 := by linarith
    rw [div_le_div_iff₀ hden2 hden1]
    nlinarith
  · rw [not_le] at hv
    have hw_half : 1 / 2 ≤ w v := by
      have hconst : (1 / 2 : ℝ) = 2 * ∫ t in (0 : ℝ)..1, (1 - t) * (1 / 2) := by
        have h1 : (∫ t in (0 : ℝ)..1, (1 - t) * (1 / 2 : ℝ)) = 1 / 4 := by
          have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun x => -(1 - x) ^ 2 / 4) ((1 - t) * (1 / 2)) t := by
            intro t _
            have hlin : HasDerivAt (fun x => (1 : ℝ) - x) (-1) t := (hasDerivAt_id t).const_sub 1
            refine ((hlin.pow 2).neg.div_const 4).congr_deriv ?_
            ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous fun t => (1 - t) * (1 / 2 : ℝ)).intervalIntegrable 0 1)]
          norm_num
        linarith
      rw [hconst]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous fun t => (1 - t) * (1 / 2 : ℝ)).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun t => (1 - t) * Real.cos (v * t)).intervalIntegrable 0 1) ?_
      intro t ht
      rw [Set.mem_Icc] at ht
      have hvt : |v * t| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg ht.1]
        nlinarith [abs_nonneg v, ht.2]
      have hcos : 1 / 2 ≤ Real.cos (v * t) := by
        have h1 := one_sub_sq_div_two_le_cos (v * t)
        have h2 : (v * t) ^ 2 ≤ 1 := by nlinarith [sq_abs (v * t), abs_nonneg (v * t)]
        linarith
      exact mul_le_mul_of_nonneg_left hcos (by linarith [ht.2])
    have hnum : 1 - Real.cos v ≤ 1 / 2 := by
      have h1 := one_sub_sq_div_two_le_cos v
      have h2 : v ^ 2 ≤ 1 := by nlinarith [sq_abs v, abs_nonneg v]
      linarith
    have hden : 1 ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg v]
    have hfrac : (1 - Real.cos v) / (1 + v ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith

private lemma w_nonneg (v : ℝ) : 0 ≤ w v := by
  have h1 := w_lower_bound v
  have hnum : 0 ≤ 1 - Real.cos v := by linarith [Real.cos_le_one v]
  have hden : 0 < 1 + v ^ 2 := by positivity
  exact le_trans (div_nonneg hnum hden.le) h1

private lemma w_le_one (v : ℝ) : w v ≤ 1 := by
  have hconst : (1 : ℝ) = 2 * ∫ t in (0 : ℝ)..1, (1 - t) * 1 := by
    have h1 : (∫ t in (0 : ℝ)..1, (1 - t) * (1 : ℝ)) = 1 / 2 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x => -(1 - x) ^ 2 / 2) ((1 - t) * 1) t := by
        intro t _
        have hlin : HasDerivAt (fun x => (1 : ℝ) - x) (-1) t := (hasDerivAt_id t).const_sub 1
        refine ((hlin.pow 2).neg.div_const 2).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t => (1 - t) * (1 : ℝ)).intervalIntegrable 0 1)]
      norm_num
    linarith
  rw [hconst]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous fun t => (1 - t) * Real.cos (v * t)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun t => (1 - t) * (1 : ℝ)).intervalIntegrable 0 1) ?_
  intro t ht
  rw [Set.mem_Icc] at ht
  exact mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by linarith [ht.2])

private lemma w_le_div (v : ℝ) : w v ≤ 8 / (1 + v ^ 2) := by
  by_cases hv : 1 ≤ |v|
  · have hv0 : v ≠ 0 := by intro h0; rw [h0, abs_zero] at hv; linarith
    rw [w_eq_of_ne_zero hv0]
    have hv2 : 1 ≤ v ^ 2 := by nlinarith [sq_abs v]
    have hnum : 2 * (1 - Real.cos v) ≤ 4 := by linarith [Real.neg_one_le_cos v]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [not_le] at hv
    have hv2 : v ^ 2 ≤ 1 := by nlinarith [sq_abs v, abs_nonneg v]
    have h1 : (1 : ℝ) ≤ 8 / (1 + v ^ 2) := by
      rw [le_div_iff₀ (by nlinarith [sq_nonneg v])]
      linarith
    exact le_trans (w_le_one v) h1

private lemma hasDerivAt_w (v : ℝ) : HasDerivAt w (w' v) v := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine eventually_nhdsWithin_iff.mpr ?_
  rw [Metric.eventually_nhds_iff]
  refine ⟨ε / 2, by positivity, fun h hh hh0 => ?_⟩
  have hh0' : h ≠ 0 := by simpa using hh0
  have hbound : ‖h⁻¹ • (w (v + h) - w v) - w' v‖ ≤ 2 * |h| := by
    have hdiff : h⁻¹ • (w (v + h) - w v) - w' v =
        2 * ∫ t in (0 : ℝ)..1, (1 - t) *
          ((Real.cos ((v + h) * t) - Real.cos (v * t)) / h + t * Real.sin (v * t)) := by
      have hi1 : IntervalIntegrable (fun t => (1 - t) * Real.cos ((v + h) * t)) volume 0 1 :=
        (by fun_prop : Continuous fun t => (1 - t) * Real.cos ((v + h) * t)).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t => (1 - t) * Real.cos (v * t)) volume 0 1 :=
        (by fun_prop : Continuous fun t => (1 - t) * Real.cos (v * t)).intervalIntegrable 0 1
      have hi3 : IntervalIntegrable (fun t => t * (1 - t) * Real.sin (v * t)) volume 0 1 :=
        (by fun_prop : Continuous fun t => t * (1 - t) * Real.sin (v * t)).intervalIntegrable 0 1
      have hi12 : IntervalIntegrable (fun t =>
          ((1 - t) * Real.cos ((v + h) * t) - (1 - t) * Real.cos (v * t)) / h) volume 0 1 :=
        (hi1.sub hi2).div_const h
      simp only [w, w', smul_eq_mul]
      rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2, mul_comm h⁻¹, mul_assoc,
        ← div_eq_mul_inv, ← intervalIntegral.integral_div,
        show (2 : ℝ) * (∫ t in (0 : ℝ)..1, ((1 - t) * Real.cos ((v + h) * t) - (1 - t) * Real.cos (v * t)) / h) -
            -2 * ∫ t in (0 : ℝ)..1, t * (1 - t) * Real.sin (v * t) =
          2 * ((∫ t in (0 : ℝ)..1, ((1 - t) * Real.cos ((v + h) * t) - (1 - t) * Real.cos (v * t)) / h) +
            ∫ t in (0 : ℝ)..1, t * (1 - t) * Real.sin (v * t)) by ring,
        ← intervalIntegral.integral_add hi12 hi3]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hint_le : |∫ t in (0 : ℝ)..1, (1 - t) *
        ((Real.cos ((v + h) * t) - Real.cos (v * t)) / h + t * Real.sin (v * t))| ≤ |h| := by
      have hi : IntervalIntegrable (fun t => (1 - t) *
          ((Real.cos ((v + h) * t) - Real.cos (v * t)) / h + t * Real.sin (v * t))) volume 0 1 :=
        (by fun_prop : Continuous fun t => (1 - t) *
          ((Real.cos ((v + h) * t) - Real.cos (v * t)) / h + t * Real.sin (v * t))).intervalIntegrable 0 1
      calc |∫ t in (0 : ℝ)..1, (1 - t) *
              ((Real.cos ((v + h) * t) - Real.cos (v * t)) / h + t * Real.sin (v * t))|
          ≤ ∫ t in (0 : ℝ)..1, |(1 - t) *
              ((Real.cos ((v + h) * t) - Real.cos (v * t)) / h + t * Real.sin (v * t))| :=
            intervalIntegral.abs_integral_le_integral_abs (by norm_num)
        _ ≤ ∫ _ in (0 : ℝ)..1, |h| := by
            refine intervalIntegral.integral_mono_on (by norm_num) hi.abs
              (continuous_const.intervalIntegrable 0 1) ?_
            intro t ht
            rw [Set.mem_Icc] at ht
            rw [abs_mul, abs_of_nonneg (by linarith [ht.2])]
            have hmvt : |(Real.cos ((v + h) * t) - Real.cos (v * t)) / h + t * Real.sin (v * t)| ≤ |h| := by
              have hslope : ∃ ξ, |ξ - v| ≤ |h| ∧
                  (Real.cos ((v + h) * t) - Real.cos (v * t)) / h = -t * Real.sin (ξ * t) := by
                rcases lt_or_gt_of_ne hh0' with hneg | hpos
                · obtain ⟨ξ, hξmem, hξ⟩ := exists_hasDerivAt_eq_slope (fun s => Real.cos (s * t))
                    (fun s => -t * Real.sin (s * t)) (by linarith : v + h < v)
                    (Continuous.continuousOn (by fun_prop)) (fun s _ => by
                      have h1 := (Real.hasDerivAt_cos (s * t)).comp s ((hasDerivAt_id s).mul_const t)
                      exact h1.congr_deriv (by ring))
                  refine ⟨ξ, ?_, ?_⟩
                  · rw [abs_of_neg hneg]; rw [Set.mem_Ioo] at hξmem
                    rw [abs_sub_comm]; rw [abs_of_pos (by linarith)]; linarith
                  · rw [show (Real.cos ((v + h) * t) - Real.cos (v * t)) / h =
                        (Real.cos (v * t) - Real.cos ((v + h) * t)) / (v - (v + h)) by
                      field_simp [hh0']; ring]
                    exact hξ.symm
                · obtain ⟨ξ, hξmem, hξ⟩ := exists_hasDerivAt_eq_slope (fun s => Real.cos (s * t))
                    (fun s => -t * Real.sin (s * t)) (by linarith : v < v + h)
                    (Continuous.continuousOn (by fun_prop)) (fun s _ => by
                      have h1 := (Real.hasDerivAt_cos (s * t)).comp s ((hasDerivAt_id s).mul_const t)
                      exact h1.congr_deriv (by ring))
                  refine ⟨ξ, ?_, ?_⟩
                  · rw [abs_of_pos hpos]; rw [Set.mem_Ioo] at hξmem
                    rw [abs_of_nonneg (by linarith)]; linarith
                  · rw [show (Real.cos ((v + h) * t) - Real.cos (v * t)) / h =
                        (Real.cos ((v + h) * t) - Real.cos (v * t)) / ((v + h) - v) by
                      ring_nf]
                    exact hξ.symm
              rcases hslope with ⟨ξ, hξ_abs, hξ_eq⟩
              rw [hξ_eq]
              have hsin := abs_sin_sub_le (ξ * t) (v * t)
              have hfac : -t * Real.sin (ξ * t) + t * Real.sin (v * t) =
                  -t * (Real.sin (ξ * t) - Real.sin (v * t)) := by ring
              rw [hfac, abs_mul, abs_neg, abs_of_nonneg ht.1]
              calc t * |Real.sin (ξ * t) - Real.sin (v * t)|
                  ≤ 1 * |(ξ - v) * t| := by
                    refine mul_le_mul ht.2 ?_ (abs_nonneg _) (by norm_num)
                    simpa [sub_mul] using hsin
                _ = |ξ - v| * t := by rw [one_mul, abs_mul, abs_of_nonneg ht.1]
                _ ≤ |h| * 1 := mul_le_mul hξ_abs ht.2 ht.1 (abs_nonneg _)
                _ = |h| := mul_one _
            calc (1 - t) * |(Real.cos ((v + h) * t) - Real.cos (v * t)) / h + t * Real.sin (v * t)|
                ≤ 1 * |h| := mul_le_mul (by linarith [ht.1]) hmvt (abs_nonneg _) (by norm_num)
              _ = |h| := one_mul _
        _ = |h| := by simp
    linarith
  have hh' : |h| < ε / 2 := by simpa [Real.dist_eq] using hh
  change dist (h⁻¹ • (w (v + h) - w v)) (w' v) < ε
  rw [Real.dist_eq]
  change ‖h⁻¹ • (w (v + h) - w v) - w' v‖ < ε at *
  linarith

private lemma w_continuous : Continuous w :=
  Differentiable.continuous fun x => (hasDerivAt_w x).differentiableAt

private lemma w'_continuous : Continuous w' := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε / 2, by positivity, fun b hb => ?_⟩
  have hbound : |w' b - w' a| ≤ 2 * |b - a| := by
    have hi1 : IntervalIntegrable (fun t => t * (1 - t) * Real.sin (b * t)) volume 0 1 :=
      (by fun_prop : Continuous fun t => t * (1 - t) * Real.sin (b * t)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun t => t * (1 - t) * Real.sin (a * t)) volume 0 1 :=
      (by fun_prop : Continuous fun t => t * (1 - t) * Real.sin (a * t)).intervalIntegrable 0 1
    have hdiff : w' b - w' a =
        -2 * ∫ t in (0 : ℝ)..1, t * (1 - t) * (Real.sin (b * t) - Real.sin (a * t)) := by
      simp only [w']
      rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hi : IntervalIntegrable (fun t => t * (1 - t) * (Real.sin (b * t) - Real.sin (a * t))) volume 0 1 :=
      (by fun_prop : Continuous fun t => t * (1 - t) * (Real.sin (b * t) - Real.sin (a * t))).intervalIntegrable 0 1
    calc 2 * |∫ t in (0 : ℝ)..1, t * (1 - t) * (Real.sin (b * t) - Real.sin (a * t))|
        ≤ 2 * ∫ t in (0 : ℝ)..1, |t * (1 - t) * (Real.sin (b * t) - Real.sin (a * t))| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) (by norm_num)
      _ ≤ 2 * ∫ _ in (0 : ℝ)..1, |b - a| := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine intervalIntegral.integral_mono_on (by norm_num) hi.abs
            (continuous_const.intervalIntegrable 0 1) ?_
          intro t ht
          rw [Set.mem_Icc] at ht
          rw [abs_mul, abs_of_nonneg (mul_nonneg ht.1 (by linarith [ht.2]))]
          have ht1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
          have hsin := abs_sin_sub_le (b * t) (a * t)
          calc t * (1 - t) * |Real.sin (b * t) - Real.sin (a * t)|
              ≤ 1 * |(b - a) * t| := by
                refine mul_le_mul ht1 ?_ (abs_nonneg _) (by norm_num)
                simpa [sub_mul] using hsin
            _ = |b - a| * t := by rw [one_mul, abs_mul, abs_of_nonneg ht.1]
            _ ≤ |b - a| * 1 := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
            _ = |b - a| := mul_one _
      _ = 2 * |b - a| := by simp
  rw [Real.dist_eq] at hb ⊢
  linarith

private lemma abs_w'_le (v : ℝ) : |w' v| ≤ 20 / (1 + v ^ 2) := by
  by_cases hv : 1 ≤ |v|
  · have hv0 : v ≠ 0 := by intro h0; rw [h0, abs_zero] at hv; linarith
    let g : ℝ → ℝ := fun x => 2 * (1 - Real.cos x) / x ^ 2
    have hfg : w =ᶠ[𝓝 v] g := by
      filter_upwards [eventually_ne_nhds hv0] with x hx
      exact w_eq_of_ne_zero hx
    have hdg : HasDerivAt g ((2 * v * Real.sin v - 4 * (1 - Real.cos v)) / v ^ 3) v := by
      have hnum : HasDerivAt (fun x => 2 * (1 - Real.cos x)) (2 * Real.sin v) v := by
        have h1 := ((Real.hasDerivAt_cos v).const_sub 1).const_mul 2
        refine h1.congr_deriv ?_
        ring
      have hden : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v) v := by
        simpa using hasDerivAt_pow 2 v
      have hdiv := hnum.div hden (pow_ne_zero 2 hv0)
      refine hdiv.congr_deriv ?_
      field_simp [hv0]
      ring
    have hdw_g : HasDerivAt w ((2 * v * Real.sin v - 4 * (1 - Real.cos v)) / v ^ 3) v :=
      hdg.congr_of_eventuallyEq hfg
    have hw'_eq : w' v = (2 * v * Real.sin v - 4 * (1 - Real.cos v)) / v ^ 3 :=
      (hasDerivAt_w v).unique hdw_g
    rw [hw'_eq, abs_div, abs_pow]
    have hnum_le : |2 * v * Real.sin v - 4 * (1 - Real.cos v)| ≤ 10 * |v| := by
      have h1 : |2 * v * Real.sin v| ≤ 2 * |v| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc 2 * |v| * |Real.sin v| ≤ 2 * |v| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one v) (by positivity)
          _ = 2 * |v| := mul_one _
      have h2 : |4 * (1 - Real.cos v)| ≤ 8 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (by linarith [Real.cos_le_one v])]
        linarith [Real.neg_one_le_cos v]
      calc |2 * v * Real.sin v - 4 * (1 - Real.cos v)|
          ≤ |2 * v * Real.sin v| + |4 * (1 - Real.cos v)| := abs_sub _ _
        _ ≤ 2 * |v| + 8 := add_le_add h1 h2
        _ ≤ 10 * |v| := by linarith
    have hv3 : 0 < |v| ^ 3 := by positivity
    have h1 : |2 * v * Real.sin v - 4 * (1 - Real.cos v)| / |v| ^ 3 ≤ 10 * |v| / |v| ^ 3 :=
      div_le_div_of_nonneg_right hnum_le hv3.le
    have h2 : 10 * |v| / |v| ^ 3 = 10 / v ^ 2 := by
      rw [← sq_abs v]
      field_simp [abs_pos.mpr hv0 |>.ne']
    have h3 : 10 / v ^ 2 ≤ 20 / (1 + v ^ 2) := by
      have hv2 : 1 ≤ v ^ 2 := by nlinarith [sq_abs v]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  · rw [not_le] at hv
    have hw'_le2 : |w' v| ≤ 2 := by
      have hi : IntervalIntegrable (fun t => t * (1 - t) * Real.sin (v * t)) volume 0 1 :=
        (by fun_prop : Continuous fun t => t * (1 - t) * Real.sin (v * t)).intervalIntegrable 0 1
      simp only [w', abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |∫ t in (0 : ℝ)..1, t * (1 - t) * Real.sin (v * t)|
          ≤ 2 * ∫ t in (0 : ℝ)..1, |t * (1 - t) * Real.sin (v * t)| :=
            mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) (by norm_num)
        _ ≤ 2 * ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine intervalIntegral.integral_mono_on (by norm_num) hi.abs
              (continuous_const.intervalIntegrable 0 1) ?_
            intro t ht
            rw [Set.mem_Icc] at ht
            rw [abs_mul, abs_of_nonneg (mul_nonneg ht.1 (by linarith [ht.2]))]
            calc t * (1 - t) * |Real.sin (v * t)| ≤ 1 * 1 :=
                  mul_le_mul (by nlinarith [ht.1, ht.2]) (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
              _ = 1 := one_mul 1
        _ = 2 := by simp
    have hv2 : v ^ 2 ≤ 1 := by nlinarith [sq_abs v, abs_nonneg v]
    have h20 : (2 : ℝ) ≤ 20 / (1 + v ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith

private lemma integrableOn_exp_neg_Ioi : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Set.Ioi 0) volume := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (1 : ℝ) 0
    (fun _ => (Real.continuous_exp.comp continuous_neg).integrableOn_Ioc)
    tendsto_id ?_
  have heq : ∀ R : ℝ, (∫ s in (0 : ℝ)..R, ‖Real.exp (-s)‖) = 1 - Real.exp (-R) := by
    intro R
    have hnorm : (fun s : ℝ => ‖Real.exp (-s)‖) = fun s => Real.exp (-s) := by
      ext s; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [hnorm]
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) R, HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-s)) s := by
      intro s _
      refine ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).neg.congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 R)]
    simp
    ring
  simp_rw [id_eq, heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero

private lemma integral_exp_neg_mul_Ioi (t : ℝ) :
    (∫ s in Set.Ioi (0 : ℝ), Complex.exp (-((1 : ℂ) + Complex.I * (t : ℂ)) * (s : ℂ))) =
      ((1 : ℂ) + Complex.I * (t : ℂ))⁻¹ := by
  let a : ℂ := (1 : ℂ) + Complex.I * (t : ℂ)
  have ha0 : a ≠ 0 := one_add_I_mul_ne_zero t
  have hnorm : ∀ s : ℝ, ‖Complex.exp (-a * (s : ℂ))‖ = Real.exp (-s) := by
    intro s
    rw [Complex.norm_exp]
    congr 1
    simp [a]
  have hint : IntegrableOn (fun s : ℝ => Complex.exp (-a * (s : ℂ))) (Set.Ioi 0) volume := by
    refine integrableOn_exp_neg_Ioi.mono' (by fun_prop : Continuous fun s : ℝ => Complex.exp (-a * (s : ℂ))).aestronglyMeasurable ?_
    filter_upwards with s
    rw [hnorm s]
  have htend1 : Tendsto (fun R : ℝ => ∫ s in (0 : ℝ)..R, Complex.exp (-a * (s : ℂ))) atTop
      (𝓝 (∫ s in Set.Ioi (0 : ℝ), Complex.exp (-a * (s : ℂ)))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have heq : (fun R : ℝ => ∫ s in (0 : ℝ)..R, Complex.exp (-a * (s : ℂ))) =
      fun R : ℝ => a⁻¹ - Complex.exp (-a * (R : ℂ)) / a := by
    ext R
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt (fun x : ℝ => -Complex.exp (-a * (x : ℂ)) / a) (Complex.exp (-a * (s : ℂ))) s := by
      intro s _
      have hlin : HasDerivAt (fun x : ℝ => -a * (x : ℂ)) (-a) s := by
        have h1 := (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-a)
        refine h1.congr_deriv ?_
        simp
      have hexp := (Complex.hasDerivAt_exp (-a * (s : ℂ))).comp s hlin
      refine (hexp.neg.div_const a).congr_deriv ?_
      field_simp [ha0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ => Complex.exp (-a * (s : ℂ))).intervalIntegrable 0 R)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [ha0]
    ring
  have htend2 : Tendsto (fun R : ℝ => a⁻¹ - Complex.exp (-a * (R : ℂ)) / a) atTop (𝓝 a⁻¹) := by
    have hzero : Tendsto (fun R : ℝ => Complex.exp (-a * (R : ℂ)) / a) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hne : (fun R : ℝ => ‖Complex.exp (-a * (R : ℂ)) / a‖) = fun R => Real.exp (-R) / ‖a‖ := by
        ext R; rw [norm_div, hnorm R]
      rw [hne]
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.div_const ‖a‖
    simpa using (tendsto_const_nhds (x := a⁻¹)).sub hzero
  rw [heq] at htend1
  exact tendsto_nhds_unique htend1 htend2

private lemma nice_F : OMA.S_mo_483839.Nice F := by
  intro u
  let Φ : ℝ → ℝ → ℂ := fun t s =>
    Complex.exp ((u * t : ℝ) * Complex.I) * (G t : ℂ) *
      Complex.exp (-((1 : ℂ) + Complex.I * (t : ℂ)) * (s : ℂ))
  have hΦ_cont : Continuous (Function.uncurry Φ) := by
    unfold Φ Function.uncurry
    refine Continuous.mul ?_ ?_
    · refine Continuous.mul ?_ (Complex.continuous_ofReal.comp (G_continuous.comp continuous_fst))
      fun_prop
    · fun_prop
  have hΦ_int : Integrable (Function.uncurry Φ) (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hG_int : Integrable (fun t : ℝ => |G t|) volume :=
      G_continuous.abs.integrable_of_hasCompactSupport G_hasCompactSupport.abs
    have hexp_int : Integrable (fun s : ℝ => Real.exp (-s)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      integrableOn_exp_neg_Ioi
    have hprod_int := hG_int.mul_prod hexp_int
    refine hprod_int.mono' hΦ_cont.aestronglyMeasurable ?_
    filter_upwards with p
    rcases p with ⟨t, s⟩
    simp only [Φ, Function.uncurry_apply_pair, norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : ((((u * t : ℝ) : ℂ) * Complex.I).re) = 0 := by simp
    have h2 : (-((1 : ℂ) + Complex.I * (t : ℂ)) * (s : ℂ)).re = -s := by simp
    rw [h1, h2, Real.exp_zero, one_mul]
  have hswap := MeasureTheory.integral_integral_swap hΦ_int
  have hLHS : (∫ t : ℝ, ∫ s in Set.Ioi (0 : ℝ), Φ t s) =
      ∫ t : ℝ, Complex.exp ((u * t : ℝ) * Complex.I) * F t := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [Φ]
    rw [integral_const_mul, integral_exp_neg_mul_Ioi]
    simp only [F, div_eq_mul_inv, mul_assoc]
  have hRHS : (∫ s in Set.Ioi (0 : ℝ), ∫ t : ℝ, Φ t s) =
      ((∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * ((1 + 2 * c * Real.cos (d * (u - s))) * w (u - s)) : ℝ) : ℂ) := by
    have hinner : ∀ s : ℝ, (∫ t : ℝ, Φ t s) =
        ((Real.exp (-s) * ((1 + 2 * c * Real.cos (d * (u - s))) * w (u - s)) : ℝ) : ℂ) := by
      intro s
      have hfactor : (fun t : ℝ => Φ t s) = fun t : ℝ =>
          (Real.exp (-s) : ℂ) * (Complex.exp (((u - s) * t : ℝ) * Complex.I) * (G t : ℂ)) := by
        ext t
        dsimp only [Φ]
        rw [Complex.ofReal_exp, Complex.ofReal_neg]
        calc Complex.exp (↑(u * t) * Complex.I) * ↑(G t) * Complex.exp (-(1 + Complex.I * ↑t) * ↑s)
            = (Complex.exp (↑(u * t) * Complex.I) * Complex.exp (-(1 + Complex.I * ↑t) * ↑s)) * ↑(G t) := by ring
          _ = Complex.exp (↑(u * t) * Complex.I + -(1 + Complex.I * ↑t) * ↑s) * ↑(G t) := by
              rw [Complex.exp_add]
          _ = Complex.exp (-↑s + ↑((u - s) * t) * Complex.I) * ↑(G t) := by
              congr 2; push_cast; ring
          _ = Complex.exp (-↑s) * (Complex.exp (↑((u - s) * t) * Complex.I) * ↑(G t)) := by
              rw [Complex.exp_add, mul_assoc]
      rw [hfactor, integral_const_mul, integral_G_eq (u - s)]
      push_cast
      ring
    simp_rw [hinner]
    exact integral_ofReal
  let r : ℝ := ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * ((1 + 2 * c * Real.cos (d * (u - s))) * w (u - s))
  refine ⟨r, ?_, ?_⟩
  · have hr_int : IntegrableOn
        (fun s : ℝ => Real.exp (-s) * ((1 + 2 * c * Real.cos (d * (u - s))) * w (u - s)))
        (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun s : ℝ => 3 * Real.exp (-s)) (Set.Ioi 0) volume :=
        integrableOn_exp_neg_Ioi.const_mul 3
      refine hdom.mono' ?_ ?_
      · refine (Continuous.mul (Real.continuous_exp.comp continuous_neg) (Continuous.mul ?_ ?_)).aestronglyMeasurable
        · fun_prop
        · exact w_continuous.comp (continuous_const.sub continuous_id)
      · filter_upwards with s
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-s))]
        have h1 : |1 + 2 * c * Real.cos (d * (u - s))| ≤ 3 := by
          have hc : c = 3 / 4 := rfl
          have hcos := Real.abs_cos_le_one (d * (u - s))
          calc |1 + 2 * c * Real.cos (d * (u - s))|
              ≤ |1| + |2 * c * Real.cos (d * (u - s))| := abs_add_le _ _
            _ = 1 + (2 * c) * |Real.cos (d * (u - s))| := by
                rw [abs_one, abs_mul, abs_of_pos (by unfold c; norm_num : 0 < 2 * c)]
            _ ≤ 1 + (2 * c) * 1 := by
                have := mul_le_mul_of_nonneg_left hcos (by unfold c; norm_num : 0 ≤ 2 * c)
                linarith
            _ ≤ 3 := by unfold c; norm_num
        have h2 : |w (u - s)| ≤ 1 := by
          rw [abs_of_nonneg (w_nonneg _)]
          exact w_le_one _
        calc Real.exp (-s) * |(1 + 2 * c * Real.cos (d * (u - s))) * w (u - s)|
            = Real.exp (-s) * (|1 + 2 * c * Real.cos (d * (u - s))| * |w (u - s)|) := by rw [abs_mul]
          _ ≤ Real.exp (-s) * (3 * 1) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) (Real.exp_pos _).le
          _ = 3 * Real.exp (-s) := by ring
    have htend : Tendsto (fun R : ℝ =>
        ∫ s in (0 : ℝ)..R, Real.exp (-s) * ((1 + 2 * c * Real.cos (d * (u - s))) * w (u - s)))
        atTop (𝓝 r) :=
      intervalIntegral_tendsto_integral_Ioi 0 hr_int tendsto_id
    let L : ℝ := (1 / 400 - 2 * c * 128 / Real.sqrt (1 + d ^ 2)) / (1 + u ^ 2)
    have hL_pos : 0 ≤ L := by
      have hsq : d < Real.sqrt (1 + d ^ 2) := by
        rw [Real.lt_sqrt (by unfold d; positivity)]
        unfold d; norm_num
      have hnum : 0 ≤ 1 / 400 - 2 * c * 128 / Real.sqrt (1 + d ^ 2) := by
        have hd_pos : 0 < d := by unfold d; norm_num
        have hdiv : 2 * c * 128 / Real.sqrt (1 + d ^ 2) < 2 * c * 128 / d := by
          exact div_lt_div_of_pos_left (by unfold c; norm_num) hd_pos hsq
        have hval : 2 * c * 128 / d ≤ 1 / 400 := by unfold c d; norm_num
        linarith
      exact div_nonneg hnum (by positivity)
    have htend_lb : Tendsto (fun R : ℝ => L - 2 * c * Real.exp (-R) / Real.sqrt (1 + d ^ 2))
        atTop (𝓝 L) := by
      have hz : Tendsto (fun R : ℝ => 2 * c * Real.exp (-R) / Real.sqrt (1 + d ^ 2)) atTop (𝓝 0) := by
        simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * c)).div_const (Real.sqrt (1 + d ^ 2)))
      simpa using (tendsto_const_nhds (x := L)).sub hz
    have hbound : ∀ᶠ R in atTop,
        L - 2 * c * Real.exp (-R) / Real.sqrt (1 + d ^ 2) ≤
          ∫ s in (0 : ℝ)..R, Real.exp (-s) * ((1 + 2 * c * Real.cos (d * (u - s))) * w (u - s)) := by
      rw [eventually_atTop]
      refine ⟨2, fun R hR => ?_⟩
      have hsplit_fun : (fun s : ℝ => Real.exp (-s) * ((1 + 2 * c * Real.cos (d * (u - s))) * w (u - s))) =
          fun s => Real.exp (-s) * w (u - s) +
            2 * c * (Real.exp (-s) * w (u - s) * Real.cos (d * (u - s))) := by
        ext s; ring
      have hi_main : IntervalIntegrable (fun s : ℝ => Real.exp (-s) * w (u - s)) volume 0 R :=
        (Continuous.mul (Real.continuous_exp.comp continuous_neg)
          (w_continuous.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 R
      have hi_osc : IntervalIntegrable (fun s : ℝ => Real.exp (-s) * w (u - s) * Real.cos (d * (u - s))) volume 0 R :=
        (Continuous.mul (Continuous.mul (Real.continuous_exp.comp continuous_neg)
          (w_continuous.comp (continuous_const.sub continuous_id)))
          (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub continuous_id)))).intervalIntegrable 0 R
      rw [hsplit_fun, intervalIntegral.integral_add hi_main (hi_osc.const_mul _),
        intervalIntegral.integral_const_mul]
      have hi_main_02 : IntervalIntegrable (fun s : ℝ => Real.exp (-s) * w (u - s)) volume 0 2 :=
        (Continuous.mul (Real.continuous_exp.comp continuous_neg)
          (w_continuous.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 2
      have hi_main_2R : IntervalIntegrable (fun s : ℝ => Real.exp (-s) * w (u - s)) volume 2 R :=
        (Continuous.mul (Real.continuous_exp.comp continuous_neg)
          (w_continuous.comp (continuous_const.sub continuous_id))).intervalIntegrable 2 R
      have hmain_lb : 1 / (400 * (1 + u ^ 2)) ≤ ∫ s in (0 : ℝ)..R, Real.exp (-s) * w (u - s) := by
        have hadd : (∫ s in (0 : ℝ)..R, Real.exp (-s) * w (u - s)) =
            (∫ s in (0 : ℝ)..2, Real.exp (-s) * w (u - s)) +
              ∫ s in (2 : ℝ)..R, Real.exp (-s) * w (u - s) :=
          (intervalIntegral.integral_add_adjacent_intervals hi_main_02 hi_main_2R).symm
        have htail_nonneg : 0 ≤ ∫ s in (2 : ℝ)..R, Real.exp (-s) * w (u - s) :=
          intervalIntegral.integral_nonneg hR (fun s _ => mul_nonneg (Real.exp_pos _).le (w_nonneg _))
        have h02 : 1 / (400 * (1 + u ^ 2)) ≤ ∫ s in (0 : ℝ)..2, Real.exp (-s) * w (u - s) := by
          have hexp2 : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
            have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have he2 : Real.exp 2 < 8 := by
              have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
                rw [← Real.exp_add]; norm_num
              rw [this]
              nlinarith [Real.exp_pos 1]
            rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 2)]
            linarith
          have hint_cos : IntervalIntegrable (fun s : ℝ => (1 - Real.cos (u - s)) / (80 * (1 + u ^ 2))) volume 0 2 :=
            (by fun_prop : Continuous fun s : ℝ => (1 - Real.cos (u - s)) / (80 * (1 + u ^ 2))).intervalIntegrable 0 2
          have hmono : (∫ s in (0 : ℝ)..2, (1 - Real.cos (u - s)) / (80 * (1 + u ^ 2))) ≤
              ∫ s in (0 : ℝ)..2, Real.exp (-s) * w (u - s) := by
            refine intervalIntegral.integral_mono_on (by norm_num) hint_cos hi_main_02 ?_
            intro s hs
            rw [Set.mem_Icc] at hs
            have hes : 1 / 8 ≤ Real.exp (-s) := le_trans hexp2 (Real.exp_le_exp.mpr (by linarith [hs.2]))
            have h1us : 1 + (u - s) ^ 2 ≤ 10 * (1 + u ^ 2) := by
              have hs2 : s ^ 2 ≤ 4 := by nlinarith [hs.1, hs.2]
              nlinarith [sq_nonneg u, sq_nonneg (u - s)]
            have hwus := w_lower_bound (u - s)
            have hfrac : (1 - Real.cos (u - s)) / (10 * (1 + u ^ 2)) ≤ (1 - Real.cos (u - s)) / (1 + (u - s) ^ 2) := by
              refine div_le_div_of_nonneg_left (by linarith [Real.cos_le_one (u - s)]) (by positivity) h1us
            calc (1 - Real.cos (u - s)) / (80 * (1 + u ^ 2))
                = (1 / 8) * ((1 - Real.cos (u - s)) / (10 * (1 + u ^ 2))) := by field_simp; ring
              _ ≤ Real.exp (-s) * w (u - s) := by
                  refine mul_le_mul hes (le_trans hfrac hwus) (div_nonneg (by linarith [Real.cos_le_one (u - s)]) (by positivity)) (Real.exp_pos _).le
          have hcos_int : (∫ s in (0 : ℝ)..2, (1 - Real.cos (u - s)) / (80 * (1 + u ^ 2))) =
              (2 - (Real.sin u - Real.sin (u - 2))) / (80 * (1 + u ^ 2)) := by
            rw [intervalIntegral.integral_div]
            congr 1
            have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt (fun x => x + Real.sin (u - x)) (1 - Real.cos (u - s)) s := by
              intro s _
              have h1 := (Real.hasDerivAt_sin (u - s)).comp s ((hasDerivAt_id s).const_sub u)
              refine ((hasDerivAt_id s).add h1).congr_deriv ?_
              ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((by fun_prop : Continuous fun s : ℝ => 1 - Real.cos (u - s)).intervalIntegrable 0 2)]
            ring
          have hsin_diff : Real.sin u - Real.sin (u - 2) ≤ 9 / 5 := by
            have htrig : Real.sin u - Real.sin (u - 2) = 2 * Real.sin 1 * Real.cos (u - 1) := by
              have h1 := Real.sin_add (u - 1) 1
              have h2 := Real.sin_sub (u - 1) 1
              rw [show u - 1 + 1 = u by ring] at h1
              rw [show u - 1 - 1 = u - 2 by ring] at h2
              linarith
            have hsin1 : Real.sin 1 ≤ 9 / 10 := by
              have hpi3 : (1 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
              have hsin_le : Real.sin 1 ≤ Real.sin (Real.pi / 3) :=
                (Real.strictMonoOn_sin.le_iff_le
                  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
                  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mpr hpi3
              rw [Real.sin_pi_div_three] at hsin_le
              have hsqrt : Real.sqrt 3 / 2 ≤ 9 / 10 := by
                rw [div_le_iff₀ (by norm_num)]
                nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
              exact le_trans hsin_le hsqrt
            rw [htrig]
            have hcos_abs : |Real.cos (u - 1)| ≤ 1 := Real.abs_cos_le_one _
            have hsin1_pos : 0 ≤ Real.sin 1 := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three])
            nlinarith [abs_le.mp hcos_abs]
          have hnum : (1 / 5 : ℝ) ≤ 2 - (Real.sin u - Real.sin (u - 2)) := by linarith
          have hfin : 1 / (400 * (1 + u ^ 2)) ≤ (2 - (Real.sin u - Real.sin (u - 2))) / (80 * (1 + u ^ 2)) := by
            rw [show (1 : ℝ) / (400 * (1 + u ^ 2)) = (1 / 5) / (80 * (1 + u ^ 2)) by field_simp; ring]
            exact div_le_div_of_nonneg_right hnum (by positivity)
          linarith
        linarith
      have hosc_ub : |∫ s in (0 : ℝ)..R, Real.exp (-s) * w (u - s) * Real.cos (d * (u - s))| ≤
          (128 / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2) + Real.exp (-R) / Real.sqrt (1 + d ^ 2) := by
        let P : ℝ → ℝ := fun s =>
          Real.exp (-s) * (-Real.cos (d * (u - s)) - d * Real.sin (d * (u - s))) / (1 + d ^ 2)
        have hP_abs : ∀ s : ℝ, |P s| ≤ Real.exp (-s) / Real.sqrt (1 + d ^ 2) := by
          intro s
          simp only [P]
          have hsq : (-Real.cos (d * (u - s)) - d * Real.sin (d * (u - s))) ^ 2 ≤ 1 + d ^ 2 := by
            have hcs : (-1 * Real.cos (d * (u - s)) + (-d) * Real.sin (d * (u - s))) ^ 2 ≤
                ((-1) ^ 2 + (-d) ^ 2) * (Real.cos (d * (u - s)) ^ 2 + Real.sin (d * (u - s)) ^ 2) := by
              nlinarith [sq_nonneg ((-1) * Real.sin (d * (u - s)) - (-d) * Real.cos (d * (u - s)))]
            rw [Real.cos_sq_add_sin_sq, mul_one] at hcs
            linarith
          have hlin : |-Real.cos (d * (u - s)) - d * Real.sin (d * (u - s))| ≤ Real.sqrt (1 + d ^ 2) := by
            rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
            exact Real.sqrt_le_sqrt hsq
          have hden_pos : 0 < 1 + d ^ 2 := by positivity
          rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos (-s)), abs_of_pos hden_pos]
          have hrt : Real.sqrt (1 + d ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
          calc Real.exp (-s) * |-Real.cos (d * (u - s)) - d * Real.sin (d * (u - s))| / (1 + d ^ 2)
              ≤ Real.exp (-s) * Real.sqrt (1 + d ^ 2) / (1 + d ^ 2) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le) hden_pos.le
            _ = Real.exp (-s) * Real.sqrt (1 + d ^ 2) / (Real.sqrt (1 + d ^ 2) * Real.sqrt (1 + d ^ 2)) := by
                rw [Real.mul_self_sqrt hden_pos.le]
            _ = Real.exp (-s) / Real.sqrt (1 + d ^ 2) := by
                rw [mul_div_mul_right _ _ hrt]
        have hderiv_P : ∀ s ∈ Set.uIcc (0 : ℝ) R,
            HasDerivAt (fun x => w (u - x) * P x)
              (Real.exp (-s) * w (u - s) * Real.cos (d * (u - s)) - w' (u - s) * P s) s := by
          intro s _
          have hw_s : HasDerivAt (fun x => w (u - x)) (-w' (u - s)) s := by
            have h1 := (hasDerivAt_w (u - s)).comp s ((hasDerivAt_id s).const_sub u)
            exact h1.congr_deriv (by ring)
          have hP_s : HasDerivAt P (Real.exp (-s) * Real.cos (d * (u - s))) s := by
            have he : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-s)) s := by
              have h1 := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
              exact h1.congr_deriv (by ring)
            have htrig : HasDerivAt (fun x => -Real.cos (d * (u - x)) - d * Real.sin (d * (u - x)))
                ((-d * Real.sin (d * (u - s))) + d ^ 2 * Real.cos (d * (u - s))) s := by
              have hin : HasDerivAt (fun x => d * (u - x)) (-d) s := by
                have h1 := ((hasDerivAt_id s).const_sub u).const_mul d
                exact h1.congr_deriv (by ring)
              have hc1 := (Real.hasDerivAt_cos (d * (u - s))).comp s hin
              have hs1 := (Real.hasDerivAt_sin (d * (u - s))).comp s hin
              refine ((hc1.neg).sub (hs1.const_mul d)).congr_deriv ?_
              ring
            have hm := (he.mul htrig).div_const (1 + d ^ 2)
            refine hm.congr_deriv ?_
            have hden0 : 1 + d ^ 2 ≠ 0 := by positivity
            field_simp [hden0]
            ring
          refine (hw_s.mul hP_s).congr_deriv ?_
          ring
        have hi_w'P : IntervalIntegrable (fun s : ℝ => w' (u - s) * P s) volume 0 R := by
          refine (Continuous.mul (w'_continuous.comp (continuous_const.sub continuous_id)) ?_).intervalIntegrable 0 R
          unfold P; fun_prop
        have hi_P : IntervalIntegrable
            (fun s : ℝ => Real.exp (-s) * w (u - s) * Real.cos (d * (u - s)) - w' (u - s) * P s) volume 0 R :=
          hi_osc.sub hi_w'P
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_P hi_P
        rw [intervalIntegral.integral_sub hi_osc hi_w'P] at hftc
        have hosc_eq : (∫ s in (0 : ℝ)..R, Real.exp (-s) * w (u - s) * Real.cos (d * (u - s))) =
            (w (u - R) * P R - w u * P 0) + ∫ s in (0 : ℝ)..R, w' (u - s) * P s := by
          simp only [sub_zero] at hftc
          linarith
        have hbd1 : |w (u - R) * P R| ≤ Real.exp (-R) / Real.sqrt (1 + d ^ 2) := by
          rw [abs_mul, abs_of_nonneg (w_nonneg _)]
          calc w (u - R) * |P R| ≤ 1 * (Real.exp (-R) / Real.sqrt (1 + d ^ 2)) :=
                mul_le_mul (w_le_one _) (hP_abs R) (abs_nonneg _) (by norm_num)
            _ = Real.exp (-R) / Real.sqrt (1 + d ^ 2) := one_mul _
        have hbd2 : |w u * P 0| ≤ (8 / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2) := by
          rw [abs_mul, abs_of_nonneg (w_nonneg _)]
          calc w u * |P 0| ≤ (8 / (1 + u ^ 2)) * (Real.exp (-0) / Real.sqrt (1 + d ^ 2)) :=
                mul_le_mul (w_le_div u) (hP_abs 0) (abs_nonneg _) (by positivity)
            _ = (8 / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2) := by simp [div_eq_mul_inv]
        have hbd3 : |∫ s in (0 : ℝ)..R, w' (u - s) * P s| ≤ (120 / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2) := by
          have hi_dom : IntervalIntegrable (fun s : ℝ =>
              (40 * Real.exp (-s) * (1 + s ^ 2) / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2)) volume 0 R :=
            (by fun_prop : Continuous fun s : ℝ =>
              (40 * Real.exp (-s) * (1 + s ^ 2) / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2)).intervalIntegrable 0 R
          have hexp_s2 : ∫ s in (0 : ℝ)..R, Real.exp (-s) * (1 + s ^ 2) ≤ 3 := by
            have hd : ∀ s ∈ Set.uIcc (0 : ℝ) R,
                HasDerivAt (fun x => -Real.exp (-x) * (x ^ 2 + 2 * x + 3)) (Real.exp (-s) * (1 + s ^ 2)) s := by
              intro s _
              have he : HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-s)) s := by
                have h1 := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
                exact h1.neg.congr_deriv (by ring)
              have hp : HasDerivAt (fun x : ℝ => x ^ 2 + 2 * x + 3) (2 * s + 2) s := by
                have h1 := hasDerivAt_pow 2 s
                have h2 := (hasDerivAt_id s).const_mul 2
                have h3 := hasDerivAt_const s (3 : ℝ)
                refine ((h1.add h2).add h3).congr_deriv ?_
                ring
              refine (he.mul hp).congr_deriv ?_
              ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
              ((by fun_prop : Continuous fun s : ℝ => Real.exp (-s) * (1 + s ^ 2)).intervalIntegrable 0 R)]
            simp only [neg_zero, Real.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              mul_zero, add_zero, zero_add, neg_mul, one_mul, sub_neg_eq_add]
            have hnonneg : 0 ≤ Real.exp (-R) * (R ^ 2 + 2 * R + 3) := by positivity
            linarith
          calc |∫ s in (0 : ℝ)..R, w' (u - s) * P s|
              ≤ ∫ s in (0 : ℝ)..R, |w' (u - s) * P s| :=
                intervalIntegral.abs_integral_le_integral_abs (by linarith)
            _ ≤ ∫ s in (0 : ℝ)..R, (40 * Real.exp (-s) * (1 + s ^ 2) / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2) := by
                refine intervalIntegral.integral_mono_on (by linarith) hi_w'P.abs hi_dom ?_
                intro s _
                rw [abs_mul]
                have hw'_b := abs_w'_le (u - s)
                have h1u : 1 + u ^ 2 ≤ 2 * (1 + (u - s) ^ 2) * (1 + s ^ 2) := by
                  have : 1 + (u - s + s) ^ 2 ≤ 1 + 2 * (u - s) ^ 2 + 2 * s ^ 2 := by
                    nlinarith [sq_nonneg (u - s - s)]
                  nlinarith [sq_nonneg (u - s), sq_nonneg s]
                have hw'_b2 : |w' (u - s)| ≤ 40 * (1 + s ^ 2) / (1 + u ^ 2) := by
                  have hdiv : 20 / (1 + (u - s) ^ 2) ≤ 40 * (1 + s ^ 2) / (1 + u ^ 2) := by
                    rw [div_le_div_iff₀ (by positivity) (by positivity)]
                    linarith
                  exact le_trans hw'_b hdiv
                calc |w' (u - s)| * |P s|
                    ≤ (40 * (1 + s ^ 2) / (1 + u ^ 2)) * (Real.exp (-s) / Real.sqrt (1 + d ^ 2)) :=
                      mul_le_mul hw'_b2 (hP_abs s) (abs_nonneg _) (by positivity)
                  _ = (40 * Real.exp (-s) * (1 + s ^ 2) / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2) := by ring
            _ = (40 / (1 + u ^ 2) / Real.sqrt (1 + d ^ 2)) * ∫ s in (0 : ℝ)..R, Real.exp (-s) * (1 + s ^ 2) := by
                rw [← intervalIntegral.integral_const_mul]
                congr 1; ext s; ring
            _ ≤ (40 / (1 + u ^ 2) / Real.sqrt (1 + d ^ 2)) * 3 :=
                mul_le_mul_of_nonneg_left hexp_s2 (by positivity)
            _ = (120 / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2) := by ring
        rw [hosc_eq]
        calc |w (u - R) * P R - w u * P 0 + ∫ s in (0 : ℝ)..R, w' (u - s) * P s|
            ≤ |w (u - R) * P R - w u * P 0| + |∫ s in (0 : ℝ)..R, w' (u - s) * P s| := abs_add_le _ _
          _ ≤ |w (u - R) * P R| + |w u * P 0| + |∫ s in (0 : ℝ)..R, w' (u - s) * P s| := by
              linarith [abs_sub (w (u - R) * P R) (w u * P 0)]
          _ ≤ Real.exp (-R) / Real.sqrt (1 + d ^ 2) + (8 / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2) +
              (120 / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2) := by linarith
          _ = (128 / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2) + Real.exp (-R) / Real.sqrt (1 + d ^ 2) := by ring
      have hosc_lb := (abs_le.mp hosc_ub).1
      have hc_pos : 0 ≤ 2 * c := by unfold c; norm_num
      have hmul : -(2 * c * ((128 / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2) + Real.exp (-R) / Real.sqrt (1 + d ^ 2))) ≤
          2 * c * ∫ s in (0 : ℝ)..R, Real.exp (-s) * w (u - s) * Real.cos (d * (u - s)) := by
        nlinarith
      have halg : (1 / 400 - 2 * c * 128 / Real.sqrt (1 + d ^ 2)) / (1 + u ^ 2) -
            2 * c * Real.exp (-R) / Real.sqrt (1 + d ^ 2) =
          1 / (400 * (1 + u ^ 2)) -
            2 * c * ((128 / (1 + u ^ 2)) / Real.sqrt (1 + d ^ 2) + Real.exp (-R) / Real.sqrt (1 + d ^ 2)) := by
        field_simp
        ring
      simp only [L]
      rw [halg]
      linarith
    exact le_trans hL_pos (le_of_tendsto_of_tendsto htend_lb htend hbound)
  · rw [← hLHS, hswap, hRHS]

private lemma not_nice_G : ¬ OMA.S_mo_483839.Nice (fun t : ℝ => F t * (1 + Complex.I * (t : ℂ))) := by
  intro hnice
  have hFG : (fun t : ℝ => F t * (1 + Complex.I * (t : ℂ))) = fun t : ℝ => (G t : ℂ) := by
    ext t
    simp only [F]
    exact div_mul_cancel₀ _ (one_add_I_mul_ne_zero t)
  rw [hFG] at hnice
  rcases hnice (Real.pi / d) with ⟨r, hr_nonneg, hr_eq⟩
  rw [integral_G_eq (Real.pi / d)] at hr_eq
  have hr_val : r = (1 + 2 * c * Real.cos (d * (Real.pi / d))) * w (Real.pi / d) :=
    Complex.ofReal_injective hr_eq.symm
  have hd_ne : d ≠ 0 := by unfold d; norm_num
  have hcos : Real.cos (d * (Real.pi / d)) = -1 := by
    rw [mul_div_cancel₀ _ hd_ne, Real.cos_pi]
  have hw_pos : 0 < w (Real.pi / d) := by
    have hlb := w_lower_bound (Real.pi / d)
    have hpi_d : Real.pi / d < 1 := by
      have := Real.pi_lt_four
      unfold d
      linarith
    have hcos_lt : Real.cos (Real.pi / d) < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by unfold d; positivity, by unfold d; linarith [Real.pi_pos]⟩
        (by unfold d; positivity)
    have hpos : 0 < (1 - Real.cos (Real.pi / d)) / (1 + (Real.pi / d) ^ 2) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hc_neg : 1 + 2 * c * Real.cos (d * (Real.pi / d)) = -1 / 2 := by
    rw [hcos]
    unfold c
    norm_num
  rw [hc_neg] at hr_val
  linarith

end OMA.P_mo_483839

open OMA.P_mo_483839

theorem OMA.solution : type_of% @OMA.S_mo_483839.main := by
  refine ⟨F, F_continuous, F_hasCompactSupport, nice_F, ?_, not_nice_G⟩
  intro t
  refine ⟨G t, ?_⟩
  simp only [F]
  exact div_mul_cancel₀ _ (one_add_I_mul_ne_zero t)
