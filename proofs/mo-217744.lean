import OMAStatements.S_mo_217744

open OMA.S_mo_217744 MeasureTheory Set Real

namespace OMA.P_mo_217744

private lemma studentDensity_pos (v x : ℝ) : 0 < studentDensity v x := by
  unfold studentDensity; positivity

private lemma studentDensity_integrable {v : ℝ} (hv : 0 < v) :
    Integrable (studentDensity v) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := v + 1) (by simp; linarith)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [studentDensity, Real.norm_eq_abs, sq_abs]

private lemma charFun_re_eq {v t : ℝ} (hv : 0 < v) :
    (OMA.S_mo_217744.charFun v t).re =
      (∫ x : ℝ, studentDensity v x)⁻¹ *
        ∫ x : ℝ, studentDensity v x * Real.cos (t * x) := by
  have hint : Integrable (fun x : ℝ => (studentDensity v x : ℂ) * Complex.exp (Complex.I * t * x)) := by
    refine (studentDensity_integrable hv).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact Measurable.aestronglyMeasurable (by unfold studentDensity; fun_prop)
    · rw [Complex.norm_mul, Complex.norm_real]
      have hre : (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp [mul_assoc]
      rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have hexp : ∀ x : ℝ, Complex.exp (Complex.I * t * x) =
      (Real.cos (t * x) : ℂ) + (Real.sin (t * x) : ℂ) * Complex.I := fun x => by
    rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    push_cast; rfl
  rw [OMA.S_mo_217744.charFun, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  congr 1; refine (integral_re hint).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  have hmul : (studentDensity v x : ℂ) * Complex.exp (Complex.I * t * x) =
      ((studentDensity v x * Real.cos (t * x) : ℝ) : ℂ) +
        ((studentDensity v x * Real.sin (t * x) : ℝ) : ℂ) * Complex.I := by
    rw [hexp x]; push_cast; ring
  dsimp only; rw [hmul]
  exact (by simp : ∀ a b : ℝ, RCLike.re ((a : ℂ) + (b : ℂ) * Complex.I) = a) _ _

private lemma gaussian_cos_integral {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∫ x : ℝ, Real.exp (-s * x ^ 2) * Real.cos (t * x) =
      Real.sqrt (Real.pi / s) * Real.exp (-t ^ 2 / (4 * s)) := by
  have hF := fourierIntegral_gaussian (b := (s : ℂ)) (by simpa using hs) (t : ℂ)
  have hint : Integrable (fun x : ℝ => Complex.exp (Complex.I * t * x) * Complex.exp (-(s : ℂ) * x ^ 2)) := by
    refine (integrable_exp_neg_mul_sq hs).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact Measurable.aestronglyMeasurable (by fun_prop)
    · have h1 : (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp [mul_assoc]
      have h2 : (-(s : ℂ) * (x : ℂ) ^ 2).re = -s * x ^ 2 := by norm_cast
      rw [Complex.norm_mul, Complex.norm_exp, h1, Real.exp_zero, one_mul, Complex.norm_exp, h2]
  have hre : RCLike.re (∫ x : ℝ, Complex.exp (Complex.I * t * x) * Complex.exp (-(s : ℂ) * x ^ 2)) =
      (((Real.pi : ℂ) / s) ^ (1 / 2 : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / (4 * s))).re := congrArg Complex.re hF
  rw [← integral_re hint] at hre
  have hL : (∫ x : ℝ, RCLike.re (Complex.exp (Complex.I * t * x) * Complex.exp (-(s : ℂ) * x ^ 2))) =
      ∫ x : ℝ, Real.exp (-s * x ^ 2) * Real.cos (t * x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hexp : Complex.exp (Complex.I * t * x) = (Real.cos (t * x) : ℂ) + (Real.sin (t * x) : ℂ) * Complex.I := by
      rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]; push_cast; rfl
    have hexp2 : Complex.exp (-(s : ℂ) * (x : ℂ) ^ 2) = (Real.exp (-s * x ^ 2) : ℂ) := by norm_cast
    have hmul : Complex.exp (Complex.I * t * x) * Complex.exp (-(s : ℂ) * (x : ℂ) ^ 2) =
        ((Real.exp (-s * x ^ 2) * Real.cos (t * x) : ℝ) : ℂ) +
          ((Real.exp (-s * x ^ 2) * Real.sin (t * x) : ℝ) : ℂ) * Complex.I := by
      rw [hexp, hexp2]; push_cast; ring
    dsimp only; rw [hmul]
    exact (by simp : ∀ a b : ℝ, RCLike.re ((a : ℂ) + (b : ℂ) * Complex.I) = a) _ _
  have hR : (((Real.pi : ℂ) / s) ^ (1 / 2 : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / (4 * s))).re =
      Real.sqrt (Real.pi / s) * Real.exp (-t ^ 2 / (4 * s)) := by
    have hpi : 0 ≤ Real.pi / s := div_nonneg Real.pi_pos.le hs.le
    rw [show ((Real.pi : ℂ) / s) = ((Real.pi / s : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow hpi,
      show (-(t : ℂ) ^ 2 / (4 * s)) = ((-t ^ 2 / (4 * s) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re, ← Real.sqrt_eq_rpow]
  rw [hL, hR] at hre; exact hre

private lemma schwinger_rep {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    ∫ s in Ioi 0, Real.exp (-A * s) * s ^ (a - 1) = Real.Gamma a * A ^ (-a) := by
  have hG := Real.Gamma_eq_integral ha
  have hsc := integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-u) * u ^ (a - 1)) 0 hA
  rw [mul_zero, ← hG, smul_eq_mul] at hsc
  have heq : (fun s : ℝ => Real.exp (-A * s) * s ^ (a - 1)) =ᶠ[ae (volume.restrict (Ioi 0))]
      (fun s : ℝ => A ^ (1 - a) * (Real.exp (-(A * s)) * (A * s) ^ (a - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.mul_rpow hA.le hs.le, mul_left_comm (A ^ (1 - a)), ← mul_assoc (A ^ (1 - a)),
      ← Real.rpow_add hA (1 - a) (a - 1), show (1 - a) + (a - 1) = 0 by ring, Real.rpow_zero, one_mul, neg_mul]
  rw [integral_congr_ae heq, integral_const_mul, hsc, ← mul_assoc, ← Real.rpow_neg_one A,
    ← Real.rpow_add hA (1 - a) (-1), show (1 - a) + (-1) = -a by ring, mul_comm]

private lemma kern_integrable {v : ℝ} (hv : 0 < v) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-p.2 * (1 + p.1 ^ 2)) * p.2 ^ ((v + 1) / 2 - 1))
      (volume.prod (volume.restrict (Ioi 0))) := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ => Real.exp (-p.2 * (1 + p.1 ^ 2)) * p.2 ^ ((v + 1) / 2 - 1))
      (volume.prod (volume.restrict (Ioi 0))) := Measurable.aestronglyMeasurable (by fun_prop)
  refine (integrable_prod_iff' hmeas).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hfn : (fun x : ℝ => Real.exp (-s * (1 + x ^ 2)) * s ^ ((v + 1) / 2 - 1)) =
        (fun x : ℝ => (Real.exp (-s) * s ^ ((v + 1) / 2 - 1)) * Real.exp (-s * x ^ 2)) := by
      ext x; rw [mul_add, mul_one, Real.exp_add]; ring
    rw [hfn]; exact (integrable_exp_neg_mul_sq hs).const_mul _
  · have hG := (Real.GammaIntegral_convergent (show 0 < v / 2 by linarith)).const_mul (Real.sqrt Real.pi)
    refine hG.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hfn : (fun x : ℝ => ‖Real.exp (-s * (1 + x ^ 2)) * s ^ ((v + 1) / 2 - 1)‖) =
        (fun x : ℝ => (Real.exp (-s) * s ^ ((v + 1) / 2 - 1)) * Real.exp (-s * x ^ 2)) := by
      ext x
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.le _)),
        mul_add, mul_one, Real.exp_add]; ring
    rw [hfn, integral_const_mul, integral_gaussian s, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_eq_rpow s, div_eq_mul_inv (Real.sqrt Real.pi), ← Real.rpow_neg hs.le (1 / 2)]
    have hexp : s ^ ((v + 1) / 2 - 1) * s ^ (-(1 / 2 : ℝ)) = s ^ (v / 2 - 1) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    rw [show Real.exp (-s) * s ^ ((v + 1) / 2 - 1) * (Real.sqrt Real.pi * s ^ (-(1 / 2 : ℝ))) =
        Real.sqrt Real.pi * (Real.exp (-s) * (s ^ ((v + 1) / 2 - 1) * s ^ (-(1 / 2 : ℝ)))) by ring,
      hexp]

private lemma student_cos_eq {v t : ℝ} (hv : 0 < v) :
    ∫ x : ℝ, studentDensity v x * Real.cos (t * x) =
      (Real.sqrt Real.pi / Real.Gamma ((v + 1) / 2)) *
        ∫ s in Ioi 0, Real.exp (-s - t ^ 2 / (4 * s)) * s ^ (v / 2 - 1) := by
  have ha : 0 < (v + 1) / 2 := by linarith
  have hGpos : Real.Gamma ((v + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  let F : ℝ × ℝ → ℝ := fun p =>
    Real.exp (-p.2 * (1 + p.1 ^ 2)) * p.2 ^ ((v + 1) / 2 - 1) * Real.cos (t * p.1)
  have hF_int : Integrable F (volume.prod (volume.restrict (Ioi 0))) := by
    refine (kern_integrable hv).mono (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hpt : ∀ x : ℝ, studentDensity v x * Real.cos (t * x) =
      (Real.Gamma ((v + 1) / 2))⁻¹ * ∫ s in Ioi 0, F (x, s) := fun x => by
    have hA : 0 < 1 + x ^ 2 := by positivity
    have hsch := schwinger_rep hA ha
    have hsc' : (Real.Gamma ((v + 1) / 2))⁻¹ * ∫ s in Ioi 0, Real.exp (-(1 + x ^ 2) * s) * s ^ ((v + 1) / 2 - 1) =
        (1 + x ^ 2) ^ (-((v + 1) / 2)) := by
      rw [hsch, inv_mul_cancel_left₀ hGpos]
    calc studentDensity v x * Real.cos (t * x)
        = (1 + x ^ 2) ^ (-((v + 1) / 2)) * Real.cos (t * x) := by rw [studentDensity, neg_div]
      _ = ((Real.Gamma ((v + 1) / 2))⁻¹ * ∫ s in Ioi 0, Real.exp (-(1 + x ^ 2) * s) * s ^ ((v + 1) / 2 - 1)) *
            Real.cos (t * x) := by rw [hsc']
      _ = (Real.Gamma ((v + 1) / 2))⁻¹ * ∫ s in Ioi 0, F (x, s) := by
          rw [mul_assoc, ← integral_mul_const]
          congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_); simp only [F]; ring
  have hL : ∫ x : ℝ, studentDensity v x * Real.cos (t * x) =
      (Real.Gamma ((v + 1) / 2))⁻¹ * ∫ x : ℝ, ∫ s in Ioi 0, F (x, s) := by
    simp_rw [hpt]; rw [integral_const_mul]
  rw [hL, integral_integral_swap hF_int]
  have hR : ∫ s in Ioi 0, ∫ x : ℝ, F (x, s) =
      Real.sqrt Real.pi * ∫ s in Ioi 0, Real.exp (-s - t ^ 2 / (4 * s)) * s ^ (v / 2 - 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hfn : (fun x : ℝ => F (x, s)) =
        (fun x : ℝ => (Real.exp (-s) * s ^ ((v + 1) / 2 - 1)) * (Real.exp (-s * x ^ 2) * Real.cos (t * x))) := by
      ext x; simp only [F]; rw [mul_add, mul_one, Real.exp_add]; ring
    have hs12 : (s ^ (1 / 2 : ℝ))⁻¹ = s ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg hs.le (1 / 2)).symm
    have hexp : s ^ ((v + 1) / 2 - 1) * s ^ (-(1 / 2 : ℝ)) = s ^ (v / 2 - 1) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    have hexp2 : Real.exp (-s) * Real.exp (-t ^ 2 / (4 * s)) = Real.exp (-s - t ^ 2 / (4 * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hfn, integral_const_mul, gaussian_cos_integral hs t, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_eq_rpow s, div_eq_mul_inv (Real.sqrt Real.pi), hs12]
    calc Real.exp (-s) * s ^ ((v + 1) / 2 - 1) * (Real.sqrt Real.pi * s ^ (-(1 / 2 : ℝ)) * Real.exp (-t ^ 2 / (4 * s)))
        = Real.sqrt Real.pi * ((Real.exp (-s) * Real.exp (-t ^ 2 / (4 * s))) *
            (s ^ ((v + 1) / 2 - 1) * s ^ (-(1 / 2 : ℝ)))) := by ring
      _ = Real.sqrt Real.pi * (Real.exp (-s - t ^ 2 / (4 * s)) * s ^ (v / 2 - 1)) := by rw [hexp, hexp2]
  rw [hR]; ring

private lemma charFun_re_repr {v t : ℝ} (hv : 0 < v) :
    (OMA.S_mo_217744.charFun v t).re = (Real.Gamma (v / 2))⁻¹ *
      ∫ s in Ioi 0, Real.exp (-s - t ^ 2 / (4 * s)) * s ^ (v / 2 - 1) := by
  have h0 := student_cos_eq (t := 0) hv
  simp only [zero_mul, Real.cos_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, sub_zero, ← Real.Gamma_eq_integral (show 0 < v / 2 by linarith)] at h0
  set J := ∫ s in Ioi 0, Real.exp (-s - t ^ 2 / (4 * s)) * s ^ (v / 2 - 1)
  rw [charFun_re_eq hv, h0, student_cos_eq hv]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hG1 : Real.Gamma ((v + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  change (Real.sqrt Real.pi / Real.Gamma ((v + 1) / 2) * Real.Gamma (v / 2))⁻¹ *
      (Real.sqrt Real.pi / Real.Gamma ((v + 1) / 2) * J) = (Real.Gamma (v / 2))⁻¹ * J
  field_simp [hpi, hG1]

private lemma integrand_integrable {v t : ℝ} (hv : 0 < v) :
    IntegrableOn (fun s : ℝ => Real.exp (-s - t ^ 2 / (4 * s)) * s ^ (v / 2 - 1)) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent (show 0 < v / 2 by linarith)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have hnn : 0 ≤ t ^ 2 / (4 * s) := by positivity
  have hle : Real.exp (-s - t ^ 2 / (4 * s)) ≤ Real.exp (-s) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.le _))]
  exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hs.le _)

private lemma charFun_re_upper {v t : ℝ} (hv : 0 < v) (ht : 2 ≤ |t|) :
    (OMA.S_mo_217744.charFun v t).re ≤ |t| ^ (v / 2) * Real.exp (1 - |t|) := by
  rw [charFun_re_repr hv]
  have hGpos : 0 < Real.Gamma (v / 2) := Real.Gamma_pos_of_pos (by linarith)
  have htpos : 0 < |t| := by linarith
  have hsc := integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-u) * u ^ (v / 2 - 1)) 0 (inv_pos.mpr htpos)
  rw [mul_zero, ← Real.Gamma_eq_integral (show 0 < v / 2 by linarith), inv_inv, smul_eq_mul] at hsc
  have hpt_eq : ∀ s : ℝ, 0 < s →
      Real.exp (-s / |t|) * s ^ (v / 2 - 1) =
        |t| ^ (v / 2 - 1) * (Real.exp (-(|t|⁻¹ * s)) * (|t|⁻¹ * s) ^ (v / 2 - 1)) := by
    intro s hs
    rw [Real.mul_rpow (inv_nonneg.mpr htpos.le) hs.le, Real.inv_rpow htpos.le,
      ← Real.rpow_neg htpos.le, neg_div, div_eq_mul_inv (s : ℝ), mul_comm s |t|⁻¹]
    calc Real.exp (-(|t|⁻¹ * s)) * s ^ (v / 2 - 1)
        = Real.exp (-(|t|⁻¹ * s)) * ((|t| ^ (v / 2 - 1) * |t| ^ (-(v / 2 - 1))) * s ^ (v / 2 - 1)) := by
            rw [← Real.rpow_add htpos, add_neg_cancel, Real.rpow_zero, one_mul]
      _ = |t| ^ (v / 2 - 1) * (Real.exp (-(|t|⁻¹ * s)) * (|t| ^ (-(v / 2 - 1)) * s ^ (v / 2 - 1))) := by ring
  have heq : ∫ s in Ioi 0, Real.exp (-s / |t|) * s ^ (v / 2 - 1) = |t| ^ (v / 2) * Real.Gamma (v / 2) := by
    have hfn : (fun s : ℝ => Real.exp (-s / |t|) * s ^ (v / 2 - 1)) =ᶠ[ae (volume.restrict (Ioi 0))]
        (fun s : ℝ => |t| ^ (v / 2 - 1) * (Real.exp (-(|t|⁻¹ * s)) * (|t|⁻¹ * s) ^ (v / 2 - 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      exact hpt_eq s hs
    rw [integral_congr_ae hfn, integral_const_mul, hsc, ← mul_assoc,
      ← Real.rpow_add_one htpos.ne', show (v / 2 - 1) + 1 = v / 2 by ring]
  have hdom : IntegrableOn (fun s : ℝ => Real.exp (1 - |t|) * (Real.exp (-s / |t|) * s ^ (v / 2 - 1))) (Ioi 0) := by
    refine Integrable.const_mul ?_ _
    have hG := Real.GammaIntegral_convergent (show 0 < v / 2 by linarith)
    have hsc_int := ((integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => Real.exp (-u) * u ^ (v / 2 - 1)) 0 (inv_pos.mpr htpos)).mpr (by simpa using hG)).const_mul (|t| ^ (v / 2 - 1))
    refine hsc_int.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact (hpt_eq s hs).symm
  have hle : ∫ s in Ioi 0, Real.exp (-s - t ^ 2 / (4 * s)) * s ^ (v / 2 - 1) ≤
      ∫ s in Ioi 0, Real.exp (1 - |t|) * (Real.exp (-s / |t|) * s ^ (v / 2 - 1)) := by
    refine setIntegral_mono_on (integrand_integrable hv) hdom measurableSet_Ioi fun s (hs : 0 < s) => ?_
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hs.le _)
    have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have hineq : 0 ≤ (|t| - 1) * (2 * s - |t|) ^ 2 + |t| ^ 2 := by nlinarith [sq_nonneg (2 * s - |t|)]
    have hd : 0 < 4 * s * |t| := by positivity
    have h1 : (-s - t ^ 2 / (4 * s)) * (4 * s * |t|) = -4 * s ^ 2 * |t| - |t| ^ 3 := by
      rw [hsq]; field_simp [hs.ne']
    have h2 : (1 - |t| + -s / |t|) * (4 * s * |t|) = 4 * s * |t| - 4 * s * |t| ^ 2 - 4 * s ^ 2 := by
      field_simp [htpos.ne']; ring
    exact le_of_mul_le_mul_right (by linarith [hineq, h1, h2]) hd
  rw [integral_const_mul, heq] at hle
  calc (Real.Gamma (v / 2))⁻¹ * ∫ s in Ioi 0, Real.exp (-s - t ^ 2 / (4 * s)) * s ^ (v / 2 - 1)
      ≤ (Real.Gamma (v / 2))⁻¹ * (Real.exp (1 - |t|) * (|t| ^ (v / 2) * Real.Gamma (v / 2))) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hGpos.le)
    _ = |t| ^ (v / 2) * Real.exp (1 - |t|) := by field_simp [hGpos.ne']

private lemma charFun_re_lower {v t : ℝ} (hv : 0 < v) (ht : 2 ≤ |t|) :
    (Real.Gamma (v / 2))⁻¹ * min ((|t| / 2) ^ (v / 2 - 1)) (|t| ^ (v / 2 - 1)) * Real.exp (-|t| - 1) ≤
      (OMA.S_mo_217744.charFun v t).re := by
  rw [charFun_re_repr hv]
  have hGpos : 0 < Real.Gamma (v / 2) := Real.Gamma_pos_of_pos (by linarith)
  have htpos : 0 < |t| := by linarith
  let c := min ((|t| / 2) ^ (v / 2 - 1)) (|t| ^ (v / 2 - 1)) * Real.exp (-|t| - 1)
  have hsub : Icc (|t| / 2) (|t| / 2 + 1) ⊆ Ioi 0 := fun s ⟨hs1, _⟩ => by
    change 0 < s; linarith
  have hvol : c = ∫ _ in Icc (|t| / 2) (|t| / 2 + 1), c := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      show |t| / 2 + 1 - |t| / 2 = 1 by ring, ENNReal.toReal_ofReal zero_le_one, one_mul]
  have hle : ∫ _ in Icc (|t| / 2) (|t| / 2 + 1), c ≤
      ∫ s in Ioi 0, Real.exp (-s - t ^ 2 / (4 * s)) * s ^ (v / 2 - 1) := by
    have hle1 : ∫ _ in Icc (|t| / 2) (|t| / 2 + 1), c ≤
        ∫ s in Icc (|t| / 2) (|t| / 2 + 1), Real.exp (-s - t ^ 2 / (4 * s)) * s ^ (v / 2 - 1) := by
      refine setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        ((integrand_integrable hv).mono_set hsub) measurableSet_Icc fun s ⟨hs1, hs2⟩ => ?_
      have hs0 : 0 < s := by linarith
      have hst : s ≤ |t| := by linarith
      have hexp : Real.exp (-|t| - 1) ≤ Real.exp (-s - t ^ 2 / (4 * s)) := by
        apply Real.exp_le_exp.mpr
        have h1 : t ^ 2 / (4 * s) ≤ |t| / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two, ← sq_abs t]
          nlinarith [hs1, ht]
        linarith
      have hrpow : min ((|t| / 2) ^ (v / 2 - 1)) (|t| ^ (v / 2 - 1)) ≤ s ^ (v / 2 - 1) := by
        rcases le_or_gt 0 (v / 2 - 1) with hge | hlt
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by linarith) hs1 hge)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hs0 hst hlt.le)
      exact mul_le_mul hrpow hexp (Real.exp_pos _).le (Real.rpow_nonneg hs0.le _) |>.trans_eq (mul_comm _ _)
    have hle2 : ∫ s in Icc (|t| / 2) (|t| / 2 + 1), Real.exp (-s - t ^ 2 / (4 * s)) * s ^ (v / 2 - 1) ≤
        ∫ s in Ioi 0, Real.exp (-s - t ^ 2 / (4 * s)) * s ^ (v / 2 - 1) :=
      setIntegral_mono_set (integrand_integrable hv) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
        exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.le _)) hsub.eventuallyLE
    exact hle1.trans hle2
  rw [← hvol] at hle
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hGpos.le)

private lemma charExp_div_abs_tendsto {v : ℝ} (hv : 0 < v) :
    Filter.Tendsto (fun t : ℝ => charExp v t / |t|) (Filter.cocompact ℝ) (nhds 1) := by
  rw [cocompact_eq_atBot_atTop, ← Filter.comap_abs_atTop]
  have h1 : Filter.Tendsto (fun u : ℝ => (u - 1 - (v / 2) * Real.log u) / u) Filter.atTop (nhds 1) := by
    have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hinv : Filter.Tendsto (fun u : ℝ => 1 / u) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hsub : Filter.Tendsto (fun u : ℝ => 1 - 1 / u - (v / 2) * (Real.log u / u)) Filter.atTop (nhds (1 - 0 - (v / 2) * 0)) :=
      (tendsto_const_nhds.sub hinv).sub (tendsto_const_nhds.mul hlog)
    simp only [sub_zero, mul_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
    field_simp [show u ≠ 0 by linarith]
  have h2 : Filter.Tendsto (fun u : ℝ =>
      (u + 1 + Real.log (Real.Gamma (v / 2)) - Real.log (min ((u / 2) ^ (v / 2 - 1)) (u ^ (v / 2 - 1)))) / u)
      Filter.atTop (nhds 1) := by
    have hlog1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hinv : Filter.Tendsto (fun u : ℝ => 1 / u) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hlog2 : Filter.Tendsto (fun u : ℝ => Real.log 2 / u) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log 2)).mul hinv
    have hlog_half : Filter.Tendsto (fun u : ℝ => Real.log (u / 2) / u) Filter.atTop (nhds 0) := by
      have h' : Filter.Tendsto (fun u : ℝ => Real.log u / u - Real.log 2 / u) Filter.atTop (nhds (0 - 0)) :=
        hlog1.sub hlog2
      rw [sub_zero] at h'
      refine h'.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
      rw [Real.log_div (by linarith) two_ne_zero]; ring
    have hev : ∀ᶠ u : ℝ in Filter.atTop,
        (u + 1 + Real.log (Real.Gamma (v / 2)) - Real.log (min ((u / 2) ^ (v / 2 - 1)) (u ^ (v / 2 - 1)))) / u =
          1 + (1 + Real.log (Real.Gamma (v / 2))) * (1 / u) -
            (v / 2 - 1) * (if 0 ≤ v / 2 - 1 then Real.log (u / 2) / u else Real.log u / u) := by
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with u hu
      have hu0 : 0 < u := by linarith
      have hu2 : 0 < u / 2 := by linarith
      split_ifs with hge
      · have hm : min ((u / 2) ^ (v / 2 - 1)) (u ^ (v / 2 - 1)) = (u / 2) ^ (v / 2 - 1) :=
          min_eq_left (Real.rpow_le_rpow hu2.le (by linarith) hge)
        rw [hm, Real.log_rpow hu2]; field_simp [hu0.ne']; ring
      · have hm : min ((u / 2) ^ (v / 2 - 1)) (u ^ (v / 2 - 1)) = u ^ (v / 2 - 1) :=
          min_eq_right (Real.rpow_le_rpow_of_nonpos hu2 (by linarith) (le_of_not_ge hge))
        rw [hm, Real.log_rpow hu0]; field_simp [hu0.ne']; ring
    rw [Filter.tendsto_congr' hev]
    have hlim : Filter.Tendsto (fun u : ℝ =>
        1 + (1 + Real.log (Real.Gamma (v / 2))) * (1 / u) -
          (v / 2 - 1) * (if 0 ≤ v / 2 - 1 then Real.log (u / 2) / u else Real.log u / u))
        Filter.atTop (nhds (1 + (1 + Real.log (Real.Gamma (v / 2))) * 0 - (v / 2 - 1) * 0)) := by
      refine (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).sub (tendsto_const_nhds.mul ?_)
      split_ifs <;> assumption
    simpa using hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h1.comp Filter.tendsto_comap)
    (h2.comp Filter.tendsto_comap) ?_ ?_
  · filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop (2 : ℝ))] with t (ht : 2 ≤ |t|)
    have hGpos : 0 < Real.Gamma (v / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hpos : 0 < (OMA.S_mo_217744.charFun v t).re := by
      have hm : 0 < (Real.Gamma (v / 2))⁻¹ * min ((|t| / 2) ^ (v / 2 - 1)) (|t| ^ (v / 2 - 1)) * Real.exp (-|t| - 1) := by
        positivity
      exact hm.trans_le (charFun_re_lower hv ht)
    have hup := charFun_re_upper hv ht
    have hlog := Real.log_le_log hpos hup
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow (by linarith), Real.log_exp] at hlog
    rw [Function.comp_apply, charExp, div_le_div_iff_of_pos_right (by linarith : 0 < |t|)]
    linarith
  · filter_upwards [Filter.preimage_mem_comap (Filter.eventually_ge_atTop (2 : ℝ))] with t (ht : 2 ≤ |t|)
    have hGpos : 0 < Real.Gamma (v / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hlow := charFun_re_lower hv ht
    have hpos : 0 < (Real.Gamma (v / 2))⁻¹ * min ((|t| / 2) ^ (v / 2 - 1)) (|t| ^ (v / 2 - 1)) * Real.exp (-|t| - 1) := by
      positivity
    have hlog := Real.log_le_log hpos hlow
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) (by positivity),
      Real.log_inv, Real.log_exp] at hlog
    rw [Function.comp_apply, charExp, div_le_div_iff_of_pos_right (by linarith : 0 < |t|)]
    linarith

end OMA.P_mo_217744

theorem OMA.solution : type_of% @OMA.S_mo_217744.main := by
  intro v hv
  let S : Set ℝ := {p : ℝ | 0 < p ∧
    Filter.Tendsto (fun t : ℝ => charExp v t / |t| ^ p) (Filter.cocompact ℝ) (nhds 0)}
  change sInf S = 1
  have htend := OMA.P_mo_217744.charExp_div_abs_tendsto hv
  have hcocomp : Filter.Tendsto (fun t : ℝ => |t|) (Filter.cocompact ℝ) Filter.atTop := by
    rw [cocompact_eq_atBot_atTop, ← Filter.comap_abs_atTop]; exact Filter.tendsto_comap
  have hmem : ∀ p : ℝ, 1 < p → p ∈ S := fun p hp => by
    refine ⟨by linarith, ?_⟩
    have hrpow : Filter.Tendsto (fun t : ℝ => |t| ^ (1 - p)) (Filter.cocompact ℝ) (nhds 0) :=
      ((tendsto_rpow_neg_atTop (show 0 < p - 1 by linarith)).comp hcocomp).congr (fun t => by simp [neg_sub])
    have hmul : Filter.Tendsto (fun t : ℝ => (charExp v t / |t|) * |t| ^ (1 - p)) (Filter.cocompact ℝ) (nhds (1 * 0)) :=
      htend.mul hrpow
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [hcocomp.eventually (Filter.eventually_ge_atTop 1)] with t ht1
    have ht0 : 0 < |t| := by linarith
    rw [show 1 - p = -p + 1 by ring, Real.rpow_add ht0, Real.rpow_one, Real.rpow_neg ht0.le]
    field_simp [ht0.ne']
  have hbdd : BddBelow S := ⟨0, fun p hp => hp.1.le⟩
  have hne : S.Nonempty := ⟨2, hmem 2 one_lt_two⟩
  refine le_antisymm ?_ (le_csInf hne fun p hp => ?_)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    exact (csInf_le hbdd (hmem (1 + ε) (by linarith))).trans (by linarith)
  · by_contra hlt; push Not at hlt
    have hdiv : Filter.Tendsto (fun t : ℝ => (charExp v t / |t| ^ p) / (charExp v t / |t|))
        (Filter.cocompact ℝ) (nhds (0 / 1)) := hp.2.div htend one_ne_zero
    rw [zero_div] at hdiv
    have hev : (fun t : ℝ => (charExp v t / |t| ^ p) / (charExp v t / |t|)) =ᶠ[Filter.cocompact ℝ]
        (fun t : ℝ => |t| ^ (1 - p)) := by
      have hpos : ∀ᶠ t in Filter.cocompact ℝ, 1 ≤ |t| ∧ 0 < charExp v t / |t| :=
        (hcocomp.eventually (Filter.eventually_ge_atTop 1)).and
          (htend.eventually (lt_mem_nhds zero_lt_one))
      filter_upwards [hpos] with t ⟨ht1, hct⟩
      have hce : charExp v t ≠ 0 := fun h0 => by simp [h0] at hct
      have ht0 : 0 < |t| := by linarith
      rw [div_div_div_eq, mul_comm (charExp v t) |t|, mul_div_mul_right _ _ hce]
      nth_rw 1 [← Real.rpow_one |t|]
      exact (Real.rpow_sub ht0 1 p).symm
    rw [Filter.tendsto_congr' hev] at hdiv
    have hinf : Filter.Tendsto (fun t : ℝ => |t| ^ (1 - p)) (Filter.cocompact ℝ) Filter.atTop := by
      rcases eq_or_lt_of_le hlt.le with rfl | hp1
      · simp at hdiv
      · exact (tendsto_rpow_atTop (by linarith : 0 < 1 - p)).comp hcocomp
    exact not_tendsto_nhds_of_tendsto_atTop hinf 0 hdiv
