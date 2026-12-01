import OMAStatements.S_mo_462200

namespace OMA.P_mo_462200

open OMA.S_mo_462200
open MeasureTheory

theorem main_disproof : ¬ (∀ (f : ℝ → ℝ) (g : Polynomial ℝ),
    ContDiff ℝ ⊤ f → decay f →
    ∃ (F : ℝ → ℝ) (C₁ C₂ : ℝ), decay F ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ q p h : ℝ, 0 < h → h ≤ 1 →
        ‖overlap f g q p h‖ ≤ F q / h ^ C₁ * Real.exp (-C₂ * dsq g q p / h)) := by
  intro hmain
  let f : ℝ → ℝ := fun y => Real.exp (-(y ^ 2))
  let g : Polynomial ℝ := 2 * Polynomial.X
  have hf_smooth : ContDiff ℝ ⊤ f := (contDiff_id.pow 2).neg.exp
  have hf_decay : decay f := by
    refine ⟨Real.exp 1, 1, Real.exp_pos 1, one_pos, fun x => ?_⟩
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (|x| - 1 / 2) ^ 2 := sq_nonneg _
    have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    linarith
  obtain ⟨F, C₁, C₂, _, hC₁, hC₂, hbound⟩ := hmain f g hf_smooth hf_decay
  have hg_deriv : g.derivative = 2 := by
    simp [g]
  have hdsq : 1 ≤ dsq g 0 1 := by
    unfold dsq
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨x, rfl⟩
    simp only [hg_deriv, Polynomial.eval_ofNat]
    nlinarith
  let m : ℕ := Nat.ceil (C₁ + 1)
  have hm_ge : C₁ + 1 ≤ (m : ℝ) := Nat.le_ceil (C₁ + 1)
  let c₀ : ℝ := Real.exp (-1 - Real.pi)
  have hc₀ : 0 < c₀ := Real.exp_pos _
  let K : ℝ := c₀ * C₂ ^ (m + 2) / ((m + 2).factorial : ℝ)
  have hK : 0 < K := by positivity
  let u : ℝ := max 1 ((max (F 0) 0 + 1) / K)
  have hu1 : 1 ≤ u := le_max_left _ _
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
  have hu_big : (max (F 0) 0 + 1) / K ≤ u := le_max_right _ _
  let h : ℝ := 1 / u
  have hh0 : 0 < h := div_pos one_pos hu0
  have hh1 : h ≤ 1 := (div_le_one hu0).mpr hu1
  have hspec := hbound 0 1 h hh0 hh1
  have hsimp : ∀ y : ℝ,
      star (packet 0 1 h y) * state f g h y =
        ((coeff h * Real.exp (-(1 + Real.pi / h) * y ^ 2) : ℝ) : ℂ) := by
    intro y
    unfold packet state f
    have hgx : g.eval y = 2 * y := by simp [g]
    rw [hgx]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.exp_conj, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    have hcalc : Complex.exp (-↑Real.pi * (↑y - 0) ^ 2 / ↑h) *
          (Complex.exp (2 * -Complex.I * ↑Real.pi * 1 * ↑y / ↑h) * ↑(coeff h)) *
          (Complex.exp (-↑y ^ 2) * Complex.exp (Complex.I * ↑Real.pi * (2 * ↑y) / ↑h)) =
        ↑(coeff h) * Complex.exp (-(1 + ↑Real.pi / ↑h) * ↑y ^ 2) := by
      calc Complex.exp (-↑Real.pi * (↑y - 0) ^ 2 / ↑h) *
            (Complex.exp (2 * -Complex.I * ↑Real.pi * 1 * ↑y / ↑h) * ↑(coeff h)) *
            (Complex.exp (-↑y ^ 2) * Complex.exp (Complex.I * ↑Real.pi * (2 * ↑y) / ↑h))
          = ↑(coeff h) * (Complex.exp (-↑Real.pi * (↑y - 0) ^ 2 / ↑h) * Complex.exp (-↑y ^ 2)) *
            (Complex.exp (2 * -Complex.I * ↑Real.pi * 1 * ↑y / ↑h) *
              Complex.exp (Complex.I * ↑Real.pi * (2 * ↑y) / ↑h)) := by ring
        _ = ↑(coeff h) * Complex.exp (-(1 + ↑Real.pi / ↑h) * ↑y ^ 2) := by
            rw [← Complex.exp_add, ← Complex.exp_add,
              show 2 * -Complex.I * ↑Real.pi * 1 * (y : ℂ) / (h : ℂ) +
                Complex.I * ↑Real.pi * (2 * (y : ℂ)) / (h : ℂ) = 0 by ring,
              Complex.exp_zero, mul_one]
            congr 2
            ring
    rw [hcalc, show -(1 + (Real.pi : ℂ) / (h : ℂ)) * (y : ℂ) ^ 2 =
        ((-(1 + Real.pi / h) * y ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have hoverlap_eq : overlap f g 0 1 h =
      ((∫ y : ℝ, coeff h * Real.exp (-(1 + Real.pi / h) * y ^ 2) : ℝ) : ℂ) := by
    unfold overlap
    simp_rw [hsimp]
    exact integral_ofReal
  have hb_pos : 0 < 1 + Real.pi / h := by positivity
  have hint : Integrable (fun y : ℝ => coeff h * Real.exp (-(1 + Real.pi / h) * y ^ 2)) :=
    (integrable_exp_neg_mul_sq hb_pos).const_mul (coeff h)
  have hnonneg : ∀ y : ℝ, 0 ≤ coeff h * Real.exp (-(1 + Real.pi / h) * y ^ 2) := fun y =>
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hcoeff1 : 1 ≤ coeff h := by
    unfold coeff
    have h2h : 1 ≤ 2 / h := (one_le_div hh0).mpr (by linarith)
    exact Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr h2h)
  have hlower_int : Real.sqrt h * c₀ ≤
      ∫ y : ℝ, coeff h * Real.exp (-(1 + Real.pi / h) * y ^ 2) := by
    let s : Set ℝ := Set.Icc 0 (Real.sqrt h)
    have hs_meas : MeasurableSet s := measurableSet_Icc
    have hconst_le : ∀ y ∈ s, c₀ ≤ coeff h * Real.exp (-(1 + Real.pi / h) * y ^ 2) := by
      intro y hy
      have hy0 : 0 ≤ y := hy.1
      have hy1 : y ≤ Real.sqrt h := hy.2
      have hy2 : y ^ 2 ≤ h := by
        calc y ^ 2 ≤ (Real.sqrt h) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg h]) hy1
          _ = h := Real.sq_sqrt hh0.le
      have hexp : c₀ ≤ Real.exp (-(1 + Real.pi / h) * y ^ 2) := by
        apply Real.exp_le_exp.mpr
        have hpi_y : Real.pi * y ^ 2 / h ≤ Real.pi := by
          rw [div_le_iff₀ hh0]
          nlinarith [Real.pi_pos]
        have hy2_1 : y ^ 2 ≤ 1 := hy2.trans hh1
        calc -1 - Real.pi ≤ -(y ^ 2) - Real.pi * y ^ 2 / h := by linarith
          _ = -(1 + Real.pi / h) * y ^ 2 := by ring
      calc c₀ = 1 * c₀ := (one_mul _).symm
        _ ≤ coeff h * Real.exp (-(1 + Real.pi / h) * y ^ 2) :=
            mul_le_mul hcoeff1 hexp hc₀.le (Real.sqrt_nonneg _)
    have hset_int : Real.sqrt h * c₀ ≤
        ∫ y in s, coeff h * Real.exp (-(1 + Real.pi / h) * y ^ 2) := by
      have hconst_int : ∫ _ in s, c₀ = Real.sqrt h * c₀ := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal (Real.sqrt_nonneg h), smul_eq_mul]
      rw [← hconst_int]
      exact setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (hint.integrableOn) hs_meas hconst_le
    exact hset_int.trans (setIntegral_le_integral hint (ae_of_all _ hnonneg))
  have hnorm_ge : h * c₀ ≤ ‖overlap f g 0 1 h‖ := by
    rw [hoverlap_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg hnonneg)]
    have hsqrt_ge : h ≤ Real.sqrt h := by
      have : h ^ 2 ≤ h := by nlinarith
      exact (Real.le_sqrt hh0.le hh0.le).mpr (by simpa [sq] using this)
    exact (mul_le_mul_of_nonneg_right hsqrt_ge hc₀.le).trans hlower_int
  have hrhs_le : F 0 / h ^ C₁ * Real.exp (-C₂ * dsq g 0 1 / h) ≤
      (max (F 0) 0) * u ^ m * Real.exp (-C₂ * u) := by
    have hexp_dsq : Real.exp (-C₂ * dsq g 0 1 / h) ≤ Real.exp (-C₂ * u) := by
      apply Real.exp_le_exp.mpr
      have h1 : C₂ ≤ C₂ * dsq g 0 1 := le_mul_of_one_le_right hC₂.le hdsq
      have h2 : -C₂ * dsq g 0 1 ≤ -C₂ := by linarith
      have h3 : -C₂ * dsq g 0 1 / h ≤ -C₂ / h := div_le_div_of_nonneg_right h2 hh0.le
      simpa [h] using h3
    have hF : F 0 / h ^ C₁ ≤ max (F 0) 0 * u ^ m := by
      have hpow_le : u ^ C₁ ≤ u ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      have hpow_eq : (h ^ C₁)⁻¹ = u ^ C₁ := by
        rw [← Real.inv_rpow hh0.le, show h⁻¹ = u by simp [h]]
      calc F 0 / h ^ C₁ = F 0 * (h ^ C₁)⁻¹ := div_eq_mul_inv _ _
        _ = F 0 * u ^ C₁ := by rw [hpow_eq]
        _ ≤ max (F 0) 0 * u ^ C₁ := by
            apply mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu0.le _)
        _ ≤ max (F 0) 0 * u ^ (m : ℝ) := by
            apply mul_le_mul_of_nonneg_left hpow_le (le_max_right _ _)
        _ = max (F 0) 0 * u ^ m := by rw [Real.rpow_natCast]
    exact mul_le_mul hF hexp_dsq (Real.exp_pos _).le (by positivity)
  have hcontra : h * c₀ ≤ max (F 0) 0 * u ^ m * Real.exp (-C₂ * u) :=
    hnorm_ge.trans (hspec.trans hrhs_le)
  have hmul : c₀ * Real.exp (C₂ * u) ≤ max (F 0) 0 * u ^ (m + 1) := by
    have heq1 : h * c₀ * u * Real.exp (C₂ * u) = c₀ * Real.exp (C₂ * u) := by
      have hu_ne : u ≠ 0 := hu0.ne'
      simp only [h, one_div]
      field_simp
    have heq2 : max (F 0) 0 * u ^ m * Real.exp (-C₂ * u) * u * Real.exp (C₂ * u) =
        max (F 0) 0 * u ^ (m + 1) := by
      rw [pow_succ]
      have hexp_canc : Real.exp (-C₂ * u) * Real.exp (C₂ * u) = 1 := by
        rw [← Real.exp_add]; simp
      calc max (F 0) 0 * u ^ m * Real.exp (-C₂ * u) * u * Real.exp (C₂ * u)
          = max (F 0) 0 * (u ^ m * u) * (Real.exp (-C₂ * u) * Real.exp (C₂ * u)) := by ring
        _ = max (F 0) 0 * (u ^ m * u) := by rw [hexp_canc, mul_one]
    have hpos : 0 ≤ u * Real.exp (C₂ * u) := by positivity
    have hle := mul_le_mul_of_nonneg_right hcontra hpos
    linarith [heq1, heq2, show h * c₀ * (u * Real.exp (C₂ * u)) = h * c₀ * u * Real.exp (C₂ * u) by ring,
      show max (F 0) 0 * u ^ m * Real.exp (-C₂ * u) * (u * Real.exp (C₂ * u)) =
        max (F 0) 0 * u ^ m * Real.exp (-C₂ * u) * u * Real.exp (C₂ * u) by ring]
  have hC2u_nn : 0 ≤ C₂ * u := by positivity
  have hexp_bound : (C₂ * u) ^ (m + 2) / ((m + 2).factorial : ℝ) ≤ Real.exp (C₂ * u) :=
    Real.pow_div_factorial_le_exp (C₂ * u) hC2u_nn (m + 2)
  have hK_bound : (K * u) * u ^ (m + 1) ≤ c₀ * Real.exp (C₂ * u) := by
    have h1 : (K * u) * u ^ (m + 1) = c₀ * ((C₂ * u) ^ (m + 2) / ((m + 2).factorial : ℝ)) := by
      simp only [K]
      rw [mul_pow, show m + 2 = (m + 1) + 1 from rfl, pow_succ]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hexp_bound hc₀.le
  have hfinal : (K * u) * u ^ (m + 1) ≤ max (F 0) 0 * u ^ (m + 1) := hK_bound.trans hmul
  have hKu : max (F 0) 0 + 1 ≤ K * u := by
    have := mul_le_mul_of_nonneg_left hu_big hK.le
    simpa [mul_div_cancel₀ _ hK.ne'] using this
  have hu_pow_pos : 0 < u ^ (m + 1) := pow_pos hu0 _
  have hF_le : K * u ≤ max (F 0) 0 := le_of_mul_le_mul_right hfinal hu_pow_pos
  linarith

end OMA.P_mo_462200

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462200.main) :=
  OMA.P_mo_462200.main_disproof
