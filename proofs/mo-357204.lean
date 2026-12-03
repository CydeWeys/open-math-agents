import OMAStatements.S_mo_357204

open OMA.S_mo_357204

namespace OMA.P_mo_357204

private lemma gamma_ne_zero_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) : Complex.Gamma w ≠ 0 :=
  Complex.Gamma_ne_zero fun m hm => by
    have him := congrArg Complex.im hm
    simp at him
    exact hw him

private lemma gamma_add_nat (w : ℂ) (hw : w.im ≠ 0) :
    ∀ n : ℕ, Complex.Gamma (w + (n : ℂ)) =
      (∏ j ∈ Finset.range n, (w + (j : ℂ))) * Complex.Gamma w
  | 0 => by simp
  | n + 1 => by
      have hne : w + (n : ℂ) ≠ 0 := by
        intro h
        have him := congrArg Complex.im h
        simp at him
        exact hw him
      have harg : w + ((n + 1 : ℕ) : ℂ) = (w + (n : ℂ)) + 1 := by push_cast; ring
      rw [harg, Complex.Gamma_add_one _ hne, gamma_add_nat w hw n, Finset.prod_range_succ]
      ring

private noncomputable def besselFactorTerm (ν : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k / ((Nat.factorial k : ℂ) * ∏ j ∈ Finset.range k, (ν + (j : ℂ) + 1))

private noncomputable def besselFactor (ν : ℂ) : ℂ := ∑' k : ℕ, besselFactorTerm ν k

private lemma norm_besselFactorTerm_le {ν : ℂ} (hν : 4 ≤ |ν.im|) (k : ℕ) :
    ‖besselFactorTerm ν k‖ ≤ (4 : ℝ)⁻¹ ^ k := by
  dsimp [besselFactorTerm]
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, Complex.norm_natCast,
    norm_prod]
  have hfact : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
  have hprod : (4 : ℝ) ^ k ≤ ∏ j ∈ Finset.range k, ‖ν + (j : ℂ) + 1‖ := by
    calc
      (4 : ℝ) ^ k = ∏ _j ∈ Finset.range k, (4 : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range k, ‖ν + (j : ℂ) + 1‖ := by
        refine Finset.prod_le_prod (fun _ _ => by norm_num) fun j _ => ?_
        have him : (ν + (j : ℂ) + 1).im = ν.im := by simp
        calc
          (4 : ℝ) ≤ |ν.im| := hν
          _ = |(ν + (j : ℂ) + 1).im| := by rw [him]
          _ ≤ ‖ν + (j : ℂ) + 1‖ := Complex.abs_im_le_norm _
  have hdenom : (4 : ℝ) ^ k ≤ (Nat.factorial k : ℝ) * ∏ j ∈ Finset.range k, ‖ν + (j : ℂ) + 1‖ := by
    calc
      (4 : ℝ) ^ k = 1 * (4 : ℝ) ^ k := (one_mul _).symm
      _ ≤ (Nat.factorial k : ℝ) * ∏ j ∈ Finset.range k, ‖ν + (j : ℂ) + 1‖ :=
        mul_le_mul hfact hprod (by positivity) (by positivity)
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) hdenom

private lemma summable_besselFactorTerm {ν : ℂ} (hν : 4 ≤ |ν.im|) :
    Summable (besselFactorTerm ν) := by
  have hgeom : Summable (fun k : ℕ => (4 : ℝ)⁻¹ ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  exact Summable.of_norm_bounded hgeom (norm_besselFactorTerm_le hν)

private lemma besselJ_two_eq {ν : ℂ} (hν : 4 ≤ |ν.im|) :
    besselJ ν 2 = (Complex.Gamma (ν + 1))⁻¹ * besselFactor ν := by
  have him : ν.im ≠ 0 := fun h => by simp [h] at hν; linarith
  have him1 : (ν + 1).im ≠ 0 := by simpa using him
  dsimp [besselJ, besselFactor]
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hone : ((2 / 2 : ℝ) : ℂ) ^ (ν + (2 * k : ℂ)) = 1 := by
    norm_num
  rw [hone, mul_one]
  have hgam : Complex.Gamma (ν + (k : ℂ) + 1) =
      (∏ j ∈ Finset.range k, (ν + (j : ℂ) + 1)) * Complex.Gamma (ν + 1) := by
    have h1 : ν + (k : ℂ) + 1 = (ν + 1) + (k : ℂ) := by ring
    rw [h1, gamma_add_nat (ν + 1) him1 k]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  rw [hgam]
  dsimp [besselFactorTerm]
  ring

private lemma besselFactor_bounds {ν : ℂ} (hν : 4 ≤ |ν.im|) :
    (2 / 3 : ℝ) ≤ ‖besselFactor ν‖ ∧ ‖besselFactor ν‖ ≤ (4 / 3 : ℝ) := by
  have hs := summable_besselFactorTerm hν
  have hsplit : besselFactor ν = 1 + ∑' k : ℕ, besselFactorTerm ν (k + 1) := by
    dsimp [besselFactor]
    rw [hs.tsum_eq_zero_add]
    congr 1
    simp [besselFactorTerm]
  have htail_norm : ‖∑' k : ℕ, besselFactorTerm ν (k + 1)‖ ≤ 1 / 3 := by
    have hs1 : Summable (fun k : ℕ => ‖besselFactorTerm ν (k + 1)‖) :=
      ((summable_nat_add_iff 1).2 hs.norm)
    have hgeom1 : Summable (fun k : ℕ => (4 : ℝ)⁻¹ ^ (k + 1)) :=
      (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by positivity) (by norm_num))
    calc
      ‖∑' k : ℕ, besselFactorTerm ν (k + 1)‖
          ≤ ∑' k : ℕ, ‖besselFactorTerm ν (k + 1)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' k : ℕ, (4 : ℝ)⁻¹ ^ (k + 1) :=
        Summable.tsum_le_tsum (fun k => norm_besselFactorTerm_le hν (k + 1)) hs1 hgeom1
      _ = 1 / 3 := by
        have hrew : (fun k : ℕ => (4 : ℝ)⁻¹ ^ (k + 1)) = fun k => (4 : ℝ)⁻¹ ^ k * (4 : ℝ)⁻¹ := by
          funext k; rw [pow_succ]
        rw [hrew, tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        norm_num
  rw [hsplit]
  constructor
  · have h1 := norm_sub_norm_le (1 : ℂ) (-(∑' k : ℕ, besselFactorTerm ν (k + 1)))
    rw [sub_neg_eq_add, norm_one, norm_neg] at h1
    linarith
  · calc
      ‖1 + ∑' k : ℕ, besselFactorTerm ν (k + 1)‖
          ≤ ‖(1 : ℂ)‖ + ‖∑' k : ℕ, besselFactorTerm ν (k + 1)‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 3 := by rw [norm_one]; linarith
      _ = 4 / 3 := by norm_num

private lemma norm_gamma_le_two {z : ℂ} (h1 : 1 ≤ z.re) (h2 : z.re ≤ 2) :
    ‖Complex.Gamma z‖ ≤ 2 := by
  have hzpos : 0 < z.re := by linarith
  rw [Complex.Gamma_eq_integral hzpos]
  have hint_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)‖ = Real.exp (-t) * t ^ (z.re - 1) := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp
  have hint_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      Real.exp (-t) * t ^ (z.re - 1) ≤
        Real.exp (-t) * t ^ ((1 : ℝ) - 1) + Real.exp (-t) * t ^ ((2 : ℝ) - 1) := by
    intro t ht
    have hpow : t ^ (z.re - 1) ≤ t ^ ((1 : ℝ) - 1) + t ^ ((2 : ℝ) - 1) := by
      have ht_pos : 0 < t := ht
      by_cases ht1 : t ≤ 1
      · have hle1 : t ^ (z.re - 1) ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by linarith)
        have h1' : t ^ ((1 : ℝ) - 1) = 1 := by simp
        have hnonneg : 0 ≤ t ^ ((2 : ℝ) - 1) := Real.rpow_nonneg ht_pos.le _
        linarith
      · push Not at ht1
        have hle2 : t ^ (z.re - 1) ≤ t ^ ((2 : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
        have hnonneg : 0 ≤ t ^ ((1 : ℝ) - 1) := Real.rpow_nonneg ht_pos.le _
        linarith
    have hexp := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (-t)).le
    linarith
  have hi1 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((1 : ℝ) - 1))
      (Set.Ioi 0) := Real.GammaIntegral_convergent (by norm_num)
  have hi2 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((2 : ℝ) - 1))
      (Set.Ioi 0) := Real.GammaIntegral_convergent (by norm_num)
  have hiz : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (z.re - 1))
      (Set.Ioi 0) := Real.GammaIntegral_convergent hzpos
  calc
    ‖∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (z.re - 1) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hint_eq
    _ ≤ ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-t) * t ^ ((1 : ℝ) - 1) + Real.exp (-t) * t ^ ((2 : ℝ) - 1)) :=
      MeasureTheory.setIntegral_mono_on hiz (hi1.add hi2) measurableSet_Ioi hint_le
    _ = (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((1 : ℝ) - 1)) +
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((2 : ℝ) - 1)) :=
      MeasureTheory.integral_add hi1 hi2
    _ = Real.Gamma 1 + Real.Gamma 2 := by
      rw [← Real.Gamma_eq_integral (by norm_num), ← Real.Gamma_eq_integral (by norm_num)]
    _ = 2 := by
      rw [Real.Gamma_one, Real.Gamma_two]
      norm_num

private lemma sin_pi_ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.sin (Real.pi * w) ≠ 0 := by
  intro hsin
  rw [Complex.sin, div_eq_zero_iff] at hsin
  rcases hsin with hnum | hden
  · have hsub : Complex.exp (-(Real.pi * w) * Complex.I) - Complex.exp (Real.pi * w * Complex.I) = 0 :=
      (mul_eq_zero.1 hnum).resolve_right Complex.I_ne_zero
    have heq : Complex.exp (Real.pi * w * Complex.I) = Complex.exp (-(Real.pi * w * Complex.I)) := by
      have h2 := sub_eq_zero.1 hsub
      simpa [mul_comm, mul_left_comm, mul_assoc] using h2.symm
    have hnorm := congrArg norm heq
    rw [Complex.norm_exp, Complex.norm_exp] at hnorm
    have hre1 : (Real.pi * w * Complex.I).re = -(Real.pi * w.im) := by simp
    have hre2 : (-(Real.pi * w * Complex.I)).re = Real.pi * w.im := by simp
    rw [hre1, hre2] at hnorm
    have hinj := Real.exp_injective hnorm
    have hpos : 0 < Real.pi * w.im := mul_pos Real.pi_pos hw
    linarith
  · exact two_ne_zero hden

private lemma norm_sin_pi_le {w : ℂ} (hw : 0 < w.im) :
    ‖Complex.sin (Real.pi * w)‖ ≤ Real.exp (Real.pi * w.im) := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (-(Real.pi * w * Complex.I))‖ = Real.exp (Real.pi * w.im) := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (Real.pi * w * Complex.I)‖ = Real.exp (-(Real.pi * w.im)) := by
    rw [Complex.norm_exp]; simp
  have hle : Real.exp (-(Real.pi * w.im)) ≤ Real.exp (Real.pi * w.im) :=
    Real.exp_le_exp.2 (by linarith [mul_pos Real.pi_pos hw])
  have hsub : ‖Complex.exp (-(Real.pi * w * Complex.I)) - Complex.exp (Real.pi * w * Complex.I)‖ ≤
      2 * Real.exp (Real.pi * w.im) := by
    calc
      ‖Complex.exp (-(Real.pi * w * Complex.I)) - Complex.exp (Real.pi * w * Complex.I)‖
          ≤ ‖Complex.exp (-(Real.pi * w * Complex.I))‖ + ‖Complex.exp (Real.pi * w * Complex.I)‖ :=
        norm_sub_le _ _
      _ = Real.exp (Real.pi * w.im) + Real.exp (-(Real.pi * w.im)) := by rw [h1, h2]
      _ ≤ 2 * Real.exp (Real.pi * w.im) := by linarith
  have hrew : (Real.pi * w) * Complex.I = Real.pi * w * Complex.I := rfl
  have hsub' : ‖(Complex.exp (-(Real.pi * w * Complex.I)) - Complex.exp (Real.pi * w * Complex.I))‖ =
      ‖Complex.exp (-(Real.pi * w * Complex.I)) - Complex.exp (Real.pi * w * Complex.I)‖ := rfl
  have hdiv : ‖Complex.exp (-(Real.pi * w * Complex.I)) - Complex.exp (Real.pi * w * Complex.I)‖ / 2 ≤
      Real.exp (Real.pi * w.im) := by linarith
  simpa [mul_comm, mul_left_comm, mul_assoc] using hdiv

private lemma norm_gamma_strip_ge {w : ℂ} (hre1 : 1 ≤ w.re) (hre2 : w.re ≤ 2) (him : 1 ≤ w.im) :
    Real.exp (-(Real.pi * w.im)) ≤ ‖Complex.Gamma w‖ := by
  have hw_im_pos : 0 < w.im := by linarith
  have hne1 : w - 1 ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
  have hne2 : w - 2 ≠ 0 := fun h => by have := congrArg Complex.im h; simp at this; linarith
  have href := Complex.Gamma_mul_Gamma_one_sub (w - 2)
  have h3w : 1 - (w - 2) = 3 - w := by ring
  have hsin_eq : Complex.sin (Real.pi * (w - 2)) = Complex.sin (Real.pi * w) := by
    have h1 : (Real.pi : ℂ) * (w - 2) = Real.pi * w - 2 * Real.pi := by ring
    rw [h1, Complex.sin_sub_two_pi]
  rw [h3w, hsin_eq] at href
  have hgam_w : Complex.Gamma w = (w - 1) * ((w - 2) * Complex.Gamma (w - 2)) := by
    have h1 : w = (w - 1) + 1 := by ring
    have h2 : w - 1 = (w - 2) + 1 := by ring
    conv_lhs => rw [h1]
    rw [Complex.Gamma_add_one _ hne1]
    conv_lhs => rw [h2]
    rw [Complex.Gamma_add_one _ hne2]
    ring
  have hsin_ne : Complex.sin (Real.pi * w) ≠ 0 := sin_pi_ne_zero_of_im_pos hw_im_pos
  have hprod_eq : Complex.Gamma w * Complex.Gamma (3 - w) * Complex.sin (Real.pi * w) =
      (Real.pi : ℂ) * (w - 1) * (w - 2) := by
    rw [hgam_w]
    calc
      (w - 1) * ((w - 2) * Complex.Gamma (w - 2)) * Complex.Gamma (3 - w) * Complex.sin (Real.pi * w)
          = (w - 1) * (w - 2) * ((Complex.Gamma (w - 2) * Complex.Gamma (3 - w)) * Complex.sin (Real.pi * w)) := by ring
      _ = (w - 1) * (w - 2) * ((Real.pi : ℂ) / Complex.sin (Real.pi * w) * Complex.sin (Real.pi * w)) := by
        rw [href]
      _ = (Real.pi : ℂ) * (w - 1) * (w - 2) := by
        rw [div_mul_cancel₀ _ hsin_ne]
        ring
  have hnorm_rhs : 2 ≤ ‖(Real.pi : ℂ) * (w - 1) * (w - 2)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have hw1 : 1 ≤ ‖w - 1‖ := by
      calc (1 : ℝ) ≤ |w.im| := by rw [abs_of_pos hw_im_pos]; exact him
        _ = |(w - 1).im| := by simp
        _ ≤ ‖w - 1‖ := Complex.abs_im_le_norm _
    have hw2 : 1 ≤ ‖w - 2‖ := by
      calc (1 : ℝ) ≤ |w.im| := by rw [abs_of_pos hw_im_pos]; exact him
        _ = |(w - 2).im| := by simp
        _ ≤ ‖w - 2‖ := Complex.abs_im_le_norm _
    have hpi2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    calc
      (2 : ℝ) ≤ Real.pi := hpi2
      _ = Real.pi * 1 * 1 := by ring
      _ ≤ Real.pi * ‖w - 1‖ * ‖w - 2‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw1 Real.pi_pos.le) hw2 zero_le_one (by positivity)
  have hnorm_3w : ‖Complex.Gamma (3 - w)‖ ≤ 2 := by
    apply norm_gamma_le_two
    · simp; linarith
    · simp; linarith
  have hnorm_sin : ‖Complex.sin (Real.pi * w)‖ ≤ Real.exp (Real.pi * w.im) :=
    norm_sin_pi_le hw_im_pos
  have hnorm_lhs : ‖Complex.Gamma w * Complex.Gamma (3 - w) * Complex.sin (Real.pi * w)‖ ≤
      ‖Complex.Gamma w‖ * (2 * Real.exp (Real.pi * w.im)) := by
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hnorm_3w hnorm_sin (norm_nonneg _) (by norm_num)) (norm_nonneg _)
  have hineq : 2 ≤ ‖Complex.Gamma w‖ * (2 * Real.exp (Real.pi * w.im)) := by
    rw [← hprod_eq] at hnorm_rhs
    exact le_trans hnorm_rhs hnorm_lhs
  have hexp_pos : 0 < Real.exp (Real.pi * w.im) := Real.exp_pos _
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hexp_pos]
  linarith

private lemma norm_gamma_succ_lower {ν : ℂ} (hre : 2 ≤ ν.re) (him : 4 ≤ ν.im) :
    Real.exp ((Nat.floor ν.re : ℝ) * Real.log ν.im - Real.pi * ν.im) ≤ ‖Complex.Gamma (ν + 1)‖ := by
  set N : ℕ := Nat.floor ν.re
  set w : ℂ := ν + 1 - (N : ℂ)
  have hN_le : (N : ℝ) ≤ ν.re := Nat.floor_le (by linarith)
  have hlt_N : ν.re < (N : ℝ) + 1 := Nat.lt_floor_add_one ν.re
  have hw_re : w.re = ν.re + 1 - (N : ℝ) := by simp [w]
  have hw_re1 : 1 ≤ w.re := by rw [hw_re]; linarith
  have hw_re2 : w.re ≤ 2 := by rw [hw_re]; linarith
  have hw_im : w.im = ν.im := by simp [w]
  have hw_im_ne : w.im ≠ 0 := by rw [hw_im]; linarith
  have hgam_eq : Complex.Gamma (ν + 1) = (∏ j ∈ Finset.range N, (w + (j : ℂ))) * Complex.Gamma w := by
    have h1 : ν + 1 = w + (N : ℂ) := by dsimp [w]; ring
    rw [h1, gamma_add_nat w hw_im_ne N]
  have hprod_ge : ν.im ^ N ≤ ‖∏ j ∈ Finset.range N, (w + (j : ℂ))‖ := by
    rw [norm_prod]
    calc
      ν.im ^ N = ∏ _j ∈ Finset.range N, ν.im := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range N, ‖w + (j : ℂ)‖ := by
        refine Finset.prod_le_prod (fun _ _ => by linarith) fun j _ => ?_
        calc
          ν.im = |(w + (j : ℂ)).im| := by simp [hw_im, abs_of_pos (by linarith : 0 < ν.im)]
          _ ≤ ‖w + (j : ℂ)‖ := Complex.abs_im_le_norm _
  have hstrip : Real.exp (-(Real.pi * ν.im)) ≤ ‖Complex.Gamma w‖ := by
    rw [← hw_im]
    exact norm_gamma_strip_ge hw_re1 hw_re2 (by rw [hw_im]; linarith)
  have hpow_exp : Real.exp ((N : ℝ) * Real.log ν.im) = ν.im ^ N := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith), Real.rpow_natCast]
  calc
    Real.exp ((N : ℝ) * Real.log ν.im - Real.pi * ν.im)
        = Real.exp ((N : ℝ) * Real.log ν.im) * Real.exp (-(Real.pi * ν.im)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    _ = ν.im ^ N * Real.exp (-(Real.pi * ν.im)) := by rw [hpow_exp]
    _ ≤ ‖∏ j ∈ Finset.range N, (w + (j : ℂ))‖ * ‖Complex.Gamma w‖ :=
      mul_le_mul hprod_ge hstrip (Real.exp_pos _).le (norm_nonneg _)
    _ = ‖Complex.Gamma (ν + 1)‖ := by rw [hgam_eq, norm_mul]

private lemma hankel_div_bessel_lower {ν : ℂ} (_hre : 2 ≤ ν.re) (him : 4 ≤ ν.im) :
    ‖Complex.Gamma (ν + 1)‖ ^ 2 / (2 * Real.pi * ‖ν‖) - 4 ≤ ‖hankelH1 ν 2 / besselJ ν 2‖ := by
  have hν_im_pos : 0 < ν.im := by linarith
  have hν_ne : ν ≠ 0 := fun h => by simp [h] at hν_im_pos
  have hν_abs : 4 ≤ |ν.im| := by rw [abs_of_pos hν_im_pos]; exact him
  have hmν_abs : 4 ≤ |(-ν).im| := by simp [abs_of_pos hν_im_pos, him]
  have hJp := besselJ_two_eq hν_abs
  have hJm := besselJ_two_eq hmν_abs
  have hSp := besselFactor_bounds hν_abs
  have hSm := besselFactor_bounds hmν_abs
  have hSp_ne : besselFactor ν ≠ 0 := fun h => by simp [h] at hSp; linarith
  have hGp_ne : Complex.Gamma (ν + 1) ≠ 0 :=
    gamma_ne_zero_of_im_ne_zero (by simp; linarith)
  have hGm_ne : Complex.Gamma (-ν + 1) ≠ 0 :=
    gamma_ne_zero_of_im_ne_zero (by simp; linarith)
  have hJp_ne : besselJ ν 2 ≠ 0 := by
    rw [hJp]
    exact mul_ne_zero (inv_ne_zero hGp_ne) hSp_ne
  have hsin_ne : Complex.sin (Real.pi * ν) ≠ 0 := sin_pi_ne_zero_of_im_pos hν_im_pos
  have hratio_J : besselJ (-ν) 2 / besselJ ν 2 =
      (Complex.Gamma (ν + 1) ^ 2 * Complex.sin (Real.pi * ν) / ((Real.pi : ℂ) * ν)) *
        (besselFactor (-ν) / besselFactor ν) := by
    have href : Complex.Gamma (ν + 1) * Complex.Gamma (-ν + 1) =
        (Real.pi : ℂ) * ν / Complex.sin (Real.pi * ν) := by
      have h1 := Complex.Gamma_mul_Gamma_one_sub ν
      have h2 : -ν + 1 = 1 - ν := by ring
      rw [h2, Complex.Gamma_add_one ν hν_ne]
      calc
        ν * Complex.Gamma ν * Complex.Gamma (1 - ν)
            = ν * (Complex.Gamma ν * Complex.Gamma (1 - ν)) := by ring
        _ = ν * ((Real.pi : ℂ) / Complex.sin (Real.pi * ν)) := by rw [h1]
        _ = (Real.pi : ℂ) * ν / Complex.sin (Real.pi * ν) := by ring
    have hGratio : Complex.Gamma (ν + 1) / Complex.Gamma (-ν + 1) =
        Complex.Gamma (ν + 1) ^ 2 * Complex.sin (Real.pi * ν) / ((Real.pi : ℂ) * ν) := by
      have hpin : (Real.pi : ℂ) * ν ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) hν_ne
      rw [div_eq_div_iff hGm_ne hpin]
      calc
        Complex.Gamma (ν + 1) * ((Real.pi : ℂ) * ν)
            = Complex.Gamma (ν + 1) * ((Complex.Gamma (ν + 1) * Complex.Gamma (-ν + 1)) * Complex.sin (Real.pi * ν)) := by
          rw [href, div_mul_cancel₀ _ hsin_ne]
        _ = Complex.Gamma (ν + 1) ^ 2 * Complex.sin (Real.pi * ν) * Complex.Gamma (-ν + 1) := by ring
    rw [hJm, hJp]
    calc
      ((Complex.Gamma (-ν + 1))⁻¹ * besselFactor (-ν)) / ((Complex.Gamma (ν + 1))⁻¹ * besselFactor ν)
          = (Complex.Gamma (ν + 1) / Complex.Gamma (-ν + 1)) * (besselFactor (-ν) / besselFactor ν) := by
        field_simp [hGp_ne, hGm_ne, hSp_ne]
      _ = (Complex.Gamma (ν + 1) ^ 2 * Complex.sin (Real.pi * ν) / ((Real.pi : ℂ) * ν)) *
            (besselFactor (-ν) / besselFactor ν) := by rw [hGratio]
  have hH_eq : hankelH1 ν 2 / besselJ ν 2 =
      (Complex.Gamma (ν + 1) ^ 2 / (Complex.I * (Real.pi : ℂ) * ν)) *
        (besselFactor (-ν) / besselFactor ν) -
      Complex.exp (-Complex.I * Real.pi * ν) / (Complex.I * Complex.sin (Real.pi * ν)) := by
    dsimp [hankelH1]
    rw [div_div, mul_comm (Complex.I * Complex.sin (Real.pi * ν)), ← div_div, sub_div,
      mul_div_cancel_right₀ _ hJp_ne, hratio_J, sub_div]
    congr 1
    have hpin : (Real.pi : ℂ) * ν ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) hν_ne
    have hsin_ne' : Complex.sin (ν * Real.pi) ≠ 0 := by rwa [mul_comm]
    field_simp [Complex.I_ne_zero, hsin_ne, hsin_ne', hpin]
  have hsecond_le : ‖Complex.exp (-Complex.I * Real.pi * ν) / (Complex.I * Complex.sin (Real.pi * ν))‖ ≤ 4 := by
    have hdenom_eq : Complex.I * Complex.sin (Real.pi * ν) =
        -(Complex.exp (-Complex.I * Real.pi * ν) * (1 - Complex.exp (2 * Complex.I * Real.pi * ν))) / 2 := by
      rw [Complex.sin]
      have h1 : Complex.exp (-(Real.pi * ν) * Complex.I) = Complex.exp (-Complex.I * Real.pi * ν) := by
        congr 1; ring
      have h2 : Complex.exp (Real.pi * ν * Complex.I) =
          Complex.exp (-Complex.I * Real.pi * ν) * Complex.exp (2 * Complex.I * Real.pi * ν) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [h1, h2]
      calc
        Complex.I * ((Complex.exp (-Complex.I * Real.pi * ν) -
            Complex.exp (-Complex.I * Real.pi * ν) * Complex.exp (2 * Complex.I * Real.pi * ν)) *
            Complex.I / 2)
            = (Complex.I * Complex.I) * (Complex.exp (-Complex.I * Real.pi * ν) *
              (1 - Complex.exp (2 * Complex.I * Real.pi * ν))) / 2 := by ring
        _ = -(Complex.exp (-Complex.I * Real.pi * ν) * (1 - Complex.exp (2 * Complex.I * Real.pi * ν))) / 2 := by
          rw [Complex.I_mul_I]; ring
    have hexp_norm : ‖Complex.exp (2 * Complex.I * Real.pi * ν)‖ ≤ 1 / 2 := by
      rw [Complex.norm_exp]
      have hre2 : (2 * Complex.I * Real.pi * ν).re = -(2 * Real.pi * ν.im) := by simp
      rw [hre2]
      have hle : -(2 * Real.pi * ν.im) ≤ -1 := by nlinarith [Real.pi_gt_three]
      calc
        Real.exp (-(2 * Real.pi * ν.im)) ≤ Real.exp (-1) := Real.exp_le_exp.2 hle
        _ ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          have h := Real.add_one_le_exp (1 : ℝ)
          linarith
    have h1sub : (1 / 2 : ℝ) ≤ ‖1 - Complex.exp (2 * Complex.I * Real.pi * ν)‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (Complex.exp (2 * Complex.I * Real.pi * ν))
      rw [norm_one] at h
      linarith
    have h1sub_ne : (1 : ℂ) - Complex.exp (2 * Complex.I * Real.pi * ν) ≠ 0 := by
      intro h; rw [h, norm_zero] at h1sub; linarith
    have hquot : Complex.exp (-Complex.I * Real.pi * ν) / (Complex.I * Complex.sin (Real.pi * ν)) =
        -(2 : ℂ) / (1 - Complex.exp (2 * Complex.I * Real.pi * ν)) := by
      rw [hdenom_eq]
      field_simp [Complex.exp_ne_zero, h1sub_ne]
    rw [hquot, norm_div, norm_neg, Complex.norm_ofNat]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hfirst_ge : ‖Complex.Gamma (ν + 1)‖ ^ 2 / (2 * Real.pi * ‖ν‖) ≤
      ‖(Complex.Gamma (ν + 1) ^ 2 / (Complex.I * (Real.pi : ℂ) * ν)) *
        (besselFactor (-ν) / besselFactor ν)‖ := by
    rw [norm_mul, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_div]
    have hSr : (1 / 2 : ℝ) ≤ ‖besselFactor (-ν)‖ / ‖besselFactor ν‖ := by
      rw [le_div_iff₀ (by linarith)]
      linarith [hSm.1, hSp.2]
    have hmain_nn : 0 ≤ ‖Complex.Gamma (ν + 1)‖ ^ 2 / (Real.pi * ‖ν‖) := by positivity
    calc
      ‖Complex.Gamma (ν + 1)‖ ^ 2 / (2 * Real.pi * ‖ν‖)
          = (‖Complex.Gamma (ν + 1)‖ ^ 2 / (Real.pi * ‖ν‖)) * (1 / 2) := by ring
      _ ≤ (‖Complex.Gamma (ν + 1)‖ ^ 2 / (Real.pi * ‖ν‖)) *
            (‖besselFactor (-ν)‖ / ‖besselFactor ν‖) :=
        mul_le_mul_of_nonneg_left hSr hmain_nn
  rw [hH_eq]
  have htri := norm_sub_norm_le
    ((Complex.Gamma (ν + 1) ^ 2 / (Complex.I * (Real.pi : ℂ) * ν)) *
      (besselFactor (-ν) / besselFactor ν))
    (Complex.exp (-Complex.I * Real.pi * ν) / (Complex.I * Complex.sin (Real.pi * ν)))
  linarith

end OMA.P_mo_357204

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357204.main) := by
  intro hmain
  set θ : ℝ := 5 * Real.pi / 12
  have hθ_lo : Real.pi / 3 < θ := by dsimp [θ]; linarith [Real.pi_pos]
  have hθ_hi : θ < Real.pi / 2 := by dsimp [θ]; linarith [Real.pi_pos]
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ]; linarith [Real.pi_pos], hθ_hi⟩
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_mem_Ioo ⟨by dsimp [θ]; linarith [Real.pi_pos], by dsimp [θ]; linarith [Real.pi_pos]⟩
  have htend := hmain 2 θ (by norm_num) hθ_lo hθ_hi
  rw [Metric.tendsto_atTop] at htend
  rcases htend 1 zero_lt_one with ⟨R₀, hR₀⟩
  set C : ℝ := 2 * Real.pi * Real.sin θ / Real.cos θ + 2
  set r : ℝ := max (max R₀ (max (2 / Real.cos θ) (4 / Real.sin θ)))
    (max (Real.exp C / Real.sin θ) (7 * Real.pi / Real.cos θ ^ 2 + 1))
  have hr_ge_R₀ : R₀ ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hr_cos : 2 ≤ r * Real.cos θ := by
    have h1 : 2 / Real.cos θ ≤ r :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    exact (div_le_iff₀ hcos_pos).1 h1
  have hr_sin : 4 ≤ r * Real.sin θ := by
    have h1 : 4 / Real.sin θ ≤ r :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    exact (div_le_iff₀ hsin_pos).1 h1
  have hr_log : C ≤ Real.log (r * Real.sin θ) := by
    have h1 : Real.exp C / Real.sin θ ≤ r :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : Real.exp C ≤ r * Real.sin θ := (div_le_iff₀ hsin_pos).1 h1
    rw [← Real.log_exp C]
    exact Real.log_le_log (Real.exp_pos C) h2
  have hr_big : 7 * Real.pi / Real.cos θ ^ 2 < r := by
    have h1 : 7 * Real.pi / Real.cos θ ^ 2 + 1 ≤ r :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hr_pos : 0 < r := by
    have h1 : 0 < 2 / Real.cos θ := by positivity
    have h2 : 2 / Real.cos θ ≤ r :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    linarith
  set ν : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hν_re : ν.re = r * Real.cos θ := by
    dsimp [ν]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have hν_im : ν.im = r * Real.sin θ := by
    dsimp [ν]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  have hν_norm : ‖ν‖ = r := by
    dsimp [ν]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hN_ge : r * Real.cos θ / 2 ≤ (Nat.floor ν.re : ℝ) := by
    rw [hν_re]
    linarith [Nat.lt_floor_add_one (r * Real.cos θ)]
  have hexp_ge : Real.exp (r * Real.cos θ) ≤ ‖Complex.Gamma (ν + 1)‖ := by
    have h1 := OMA.P_mo_357204.norm_gamma_succ_lower (by rw [hν_re]; exact hr_cos)
      (by rw [hν_im]; exact hr_sin)
    have hC_pos : 0 < C := by dsimp [C]; positivity
    have hlog_ge : r * Real.cos θ ≤ (Nat.floor ν.re : ℝ) * Real.log ν.im - Real.pi * ν.im := by
      rw [hν_im]
      have hmul : (r * Real.cos θ / 2) * C ≤ (Nat.floor ν.re : ℝ) * Real.log (r * Real.sin θ) :=
        mul_le_mul hN_ge hr_log hC_pos.le (Nat.cast_nonneg _)
      have hC_eq : (r * Real.cos θ / 2) * C - Real.pi * (r * Real.sin θ) = r * Real.cos θ := by
        dsimp [C]
        field_simp [hcos_pos.ne']
        ring
      linarith
    exact le_trans (Real.exp_le_exp.2 hlog_ge) h1
  have hsq_ge : 2 * (r * Real.cos θ) ^ 2 ≤ ‖Complex.Gamma (ν + 1)‖ ^ 2 := by
    have h1 : Real.exp (2 * (r * Real.cos θ)) ≤ ‖Complex.Gamma (ν + 1)‖ ^ 2 := by
      have h2 : Real.exp (2 * (r * Real.cos θ)) = Real.exp (r * Real.cos θ) ^ 2 := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [h2]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_ge 2
    have hquad : 2 * (r * Real.cos θ) ^ 2 ≤ Real.exp (2 * (r * Real.cos θ)) := by
      have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r * Real.cos θ)) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      nlinarith
    exact le_trans hquad h1
  have hlower := OMA.P_mo_357204.hankel_div_bessel_lower (by rw [hν_re]; exact hr_cos)
    (by rw [hν_im]; exact hr_sin)
  rw [hν_norm] at hlower
  have hgt3 : 3 < ‖hankelH1 ν 2 / besselJ ν 2‖ := by
    have h7 : 7 < ‖Complex.Gamma (ν + 1)‖ ^ 2 / (2 * Real.pi * r) := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : 7 * Real.pi < r * Real.cos θ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hcos_pos)).1 hr_big
      have h2 : 7 * (2 * Real.pi * r) < 2 * (r * Real.cos θ) ^ 2 := by
        have := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 2 * r)
        nlinarith
      linarith
    linarith
  have hdist := hR₀ r hr_ge_R₀
  rw [Complex.dist_eq] at hdist
  have hlt3 : ‖hankelH1 ν 2 / besselJ ν 2‖ < 3 := by
    have htri := norm_sub_norm_le (hankelH1 ν 2 / besselJ ν 2) (2 : ℂ)
    rw [Complex.norm_ofNat] at htri
    linarith
  linarith
