import OMAStatements.S_arxiv_1911_03942

namespace OMA.Arxiv191103942

open Polynomial MeasureTheory Set Real
open scoped Nat

lemma integrable_pow_mul_exp_neg_two_sq (d : ℕ) :
    Integrable (fun x : ℝ => x ^ d * Real.exp (-2 * x ^ 2)) := by
  have hIoi : IntegrableOn (fun x : ℝ => x ^ d * Real.exp (-2 * x ^ 2)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_sq (b := 2) (by norm_num)
      (s := (d : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) d])).congr_fun
      (fun x _ => ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, neg_sq, neg_preimage, neg_Iio, neg_zero]
  refine hIoi.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx0,
    abs_of_nonneg (Real.exp_pos _).le, mul_comm, le_refl]

lemma integral_pow_mul_exp_neg_two_sq_odd {d : ℕ} (hd : Odd d) :
    ∫ x : ℝ, x ^ d * Real.exp (-2 * x ^ 2) = 0 := by
  let f : ℝ → ℝ := fun x => x ^ d * Real.exp (-2 * x ^ 2)
  have hsplit : (∫ x in Ioi (0 : ℝ), f x) + ∫ x in (Ioi (0 : ℝ))ᶜ, f x = ∫ x, f x :=
    integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi (integrable_pow_mul_exp_neg_two_sq d)
  have hIic : ∫ x in (Ioi (0 : ℝ))ᶜ, f x = - ∫ x in Ioi (0 : ℝ), f x := by
    rw [compl_Ioi]
    calc ∫ x in Iic (0 : ℝ), f x
        = ∫ x in Ioi (0 : ℝ), f (-x) := by
          simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) f).symm
      _ = ∫ x in Ioi (0 : ℝ), -f x := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
          simp only [f, hd.neg_pow, neg_sq, neg_mul]
      _ = - ∫ x in Ioi (0 : ℝ), f x := integral_neg _
  change ∫ x, f x = 0
  rw [← hsplit, hIic, add_neg_cancel]

lemma integral_pow_mul_exp_neg_two_sq_even (j : ℕ) :
    Real.sqrt (2 / Real.pi) * ∫ x : ℝ, x ^ (2 * j) * Real.exp (-2 * x ^ 2) =
      ((2 * j - 1 : ℕ)‼ : ℝ) / 4 ^ j := by
  let f : ℝ → ℝ := fun x => x ^ (2 * j) * Real.exp (-2 * x ^ 2)
  have hsplit : (∫ x in Ioi (0 : ℝ), f x) + ∫ x in (Ioi (0 : ℝ))ᶜ, f x = ∫ x, f x :=
    integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi (integrable_pow_mul_exp_neg_two_sq (2 * j))
  have hIic : ∫ x in (Ioi (0 : ℝ))ᶜ, f x = ∫ x in Ioi (0 : ℝ), f x := by
    rw [compl_Ioi]
    calc ∫ x in Iic (0 : ℝ), f x
        = ∫ x in Ioi (0 : ℝ), f (-x) := by
          simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) f).symm
      _ = ∫ x in Ioi (0 : ℝ), f x := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
          simp only [f, (even_two_mul j).neg_pow, neg_sq]
  have hIuniv : ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
    rw [← hsplit, hIic, two_mul]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hscale : ∫ x in Ioi (0 : ℝ), f x =
      (Real.sqrt 2)⁻¹ ^ (2 * j + 1) * ∫ y in Ioi (0 : ℝ), y ^ (2 * j) * Real.exp (-y ^ 2) := by
    let g : ℝ → ℝ := fun y => (y / Real.sqrt 2) ^ (2 * j) * Real.exp (-y ^ 2)
    have hcomp : ∫ x in Ioi (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), g (Real.sqrt 2 * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [f, g, mul_div_cancel_left₀ _ hsqrt2_pos.ne', mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring_nf
    rw [hcomp, MeasureTheory.integral_comp_mul_left_Ioi g 0 hsqrt2_pos, mul_zero, smul_eq_mul]
    have hg_eq : ∀ y : ℝ, g y = ((Real.sqrt 2)⁻¹ ^ (2 * j)) * (y ^ (2 * j) * Real.exp (-y ^ 2)) := by
      intro y
      simp only [g, div_eq_mul_inv, mul_pow]
      ring
    simp_rw [hg_eq, integral_const_mul]
    rw [pow_succ']
    ring
  have hgamma : 2 * ∫ y in Ioi (0 : ℝ), y ^ (2 * j) * Real.exp (-y ^ 2) =
      ((2 * j - 1 : ℕ)‼ : ℝ) * Real.sqrt Real.pi / 2 ^ j := by
    rw [← Real.Gamma_nat_add_half j, Real.Gamma_eq_integral (by positivity : (0 : ℝ) < j + 1 / 2)]
    have hint_eq : ∀ y ∈ Ioi (0 : ℝ),
        (2 * y ^ ((2 : ℝ) - 1)) • (Real.exp (-(y ^ (2 : ℝ))) * (y ^ (2 : ℝ)) ^ ((j : ℝ) + 1 / 2 - 1)) =
          2 * (y ^ (2 * j) * Real.exp (-y ^ 2)) := by
      intro y hy
      have hy0 : 0 < y := hy
      rw [smul_eq_mul, ← Real.rpow_mul hy0.le, Real.rpow_two,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      have hpow : y ^ (2 * ((j : ℝ) + 1 / 2 - 1)) = y ^ ((2 * j : ℕ) : ℝ) / y := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← Real.rpow_sub_one hy0.ne']
        congr 1; ring
      rw [hpow]
      field_simp [hy0.ne']
      rw [Real.rpow_natCast]
    conv_rhs =>
      rw [← MeasureTheory.integral_comp_rpow_Ioi_of_pos
        (g := fun t => Real.exp (-t) * t ^ ((j : ℝ) + 1 / 2 - 1)) zero_lt_two,
        setIntegral_congr_fun measurableSet_Ioi hint_eq, integral_const_mul]
  have hcomb : ∫ x : ℝ, f x =
      (Real.sqrt 2)⁻¹ ^ (2 * j + 1) * (((2 * j - 1 : ℕ)‼ : ℝ) * Real.sqrt Real.pi / 2 ^ j) := by
    calc ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := hIuniv
      _ = 2 * ((Real.sqrt 2)⁻¹ ^ (2 * j + 1) * ∫ y in Ioi (0 : ℝ), y ^ (2 * j) * Real.exp (-y ^ 2)) := by
          rw [hscale]
      _ = (Real.sqrt 2)⁻¹ ^ (2 * j + 1) * (2 * ∫ y in Ioi (0 : ℝ), y ^ (2 * j) * Real.exp (-y ^ 2)) := by
          ring
      _ = (Real.sqrt 2)⁻¹ ^ (2 * j + 1) * (((2 * j - 1 : ℕ)‼ : ℝ) * Real.sqrt Real.pi / 2 ^ j) := by
          rw [hgamma]
  change Real.sqrt (2 / Real.pi) * ∫ x : ℝ, f x = _
  rw [hcomb]
  have hsqrt_pow : (Real.sqrt 2) ^ (2 * j + 1) = (2 : ℝ) ^ j * Real.sqrt 2 := by
    rw [pow_succ, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [inv_pow, hsqrt_pow, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2j_ne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  have h4j : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  rw [h4j]
  field_simp [hpi_pos.ne', hsqrt2_pos.ne', h2j_ne]

lemma integral_pow_mul_exp_neg_two_sq (d : ℕ) :
    Real.sqrt (2 / Real.pi) * ∫ x : ℝ, x ^ d * Real.exp (-2 * x ^ 2) =
      OMA.S_arxiv_1911_03942.gaussianMoment d := by
  simp only [OMA.S_arxiv_1911_03942.gaussianMoment]
  split_ifs with hd
  · obtain ⟨j, rfl⟩ := hd
    rw [← two_mul, Nat.mul_div_right _ two_pos]
    exact integral_pow_mul_exp_neg_two_sq_even j
  · have hodd : Odd d := Nat.not_even_iff_odd.mp hd
    rw [integral_pow_mul_exp_neg_two_sq_odd hodd, mul_zero]

lemma integral_poly_mul_exp_neg_two_sq (p : ℝ[X]) :
    Real.sqrt (2 / Real.pi) * (∫ x : ℝ, p.eval x * Real.exp (-2 * x ^ 2)) =
      ∑ d ∈ p.support, p.coeff d * OMA.S_arxiv_1911_03942.gaussianMoment d := by
  have heval : (fun x : ℝ => p.eval x * Real.exp (-2 * x ^ 2)) =
      fun x : ℝ => ∑ d ∈ p.support, p.coeff d * (x ^ d * Real.exp (-2 * x ^ 2)) := by
    ext x
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [heval, integral_finsetSum _ (fun d _ =>
    (integrable_pow_mul_exp_neg_two_sq d).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_const_mul, ← mul_assoc, mul_comm (Real.sqrt (2 / Real.pi)) (p.coeff d),
    mul_assoc, integral_pow_mul_exp_neg_two_sq d]

end OMA.Arxiv191103942

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_03942.main :=
  fun n m l k =>
    OMA.Arxiv191103942.integral_poly_mul_exp_neg_two_sq
      (OMA.S_arxiv_1911_03942.physicistsHermite n * OMA.S_arxiv_1911_03942.physicistsHermite m *
        OMA.S_arxiv_1911_03942.physicistsHermite l * OMA.S_arxiv_1911_03942.physicistsHermite k)
