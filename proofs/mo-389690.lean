import OMAStatements.S_mo_389690

open OMA.S_mo_389690 Real intervalIntegral Finset

open scoped Matrix.Norms.L2Operator RealInnerProductSpace

private lemma integral_cos_int (d : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos ((d : ℝ) * θ) = if d = 0 then 2 * π else 0 := by
  split_ifs with hd
  · subst hd; simp
  · have hd' : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
      (f := fun θ => Real.sin ((d : ℝ) * θ) / (d : ℝ))
      (f' := fun θ => Real.cos ((d : ℝ) * θ))
      (fun θ _ => by
        have h1 : HasDerivAt (fun t => (d : ℝ) * t) (d : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (d : ℝ)
        have h2 := ((hasDerivAt_sin ((d : ℝ) * θ)).comp θ h1).div_const (d : ℝ)
        exact h2.congr_deriv (by field_simp [hd']))
      ((continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 (2 * π))
    rw [h]
    have hsin : Real.sin ((d : ℝ) * (2 * π)) = 0 := by
      rw [show (d : ℝ) * (2 * π) = ((2 * d : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * d)
    simp [hsin]

private lemma integral_pi_sub_mul_sin_int (d : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), (π - θ) * Real.sin ((d : ℝ) * θ) =
      if d = 0 then 0 else 2 * π / (d : ℝ) := by
  split_ifs with hd
  · subst hd; simp
  · have hd' : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * π)
      (f := fun θ => -(π - θ) * Real.cos ((d : ℝ) * θ) / (d : ℝ) -
        Real.sin ((d : ℝ) * θ) / (d : ℝ) ^ 2)
      (f' := fun θ => (π - θ) * Real.sin ((d : ℝ) * θ))
      (fun θ _ => by
        have hlin : HasDerivAt (fun t => (d : ℝ) * t) (d : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (d : ℝ)
        have hc : HasDerivAt (fun t => Real.cos ((d : ℝ) * t)) (-Real.sin ((d : ℝ) * θ) * (d : ℝ)) θ :=
          (hasDerivAt_cos ((d : ℝ) * θ)).comp θ hlin
        have hs : HasDerivAt (fun t => Real.sin ((d : ℝ) * t)) (Real.cos ((d : ℝ) * θ) * (d : ℝ)) θ :=
          (hasDerivAt_sin ((d : ℝ) * θ)).comp θ hlin
        have hp : HasDerivAt (fun t => -(π - t)) 1 θ := by
          have := ((hasDerivAt_const θ π).sub (hasDerivAt_id θ)).neg
          exact this.congr_deriv (by ring)
        have hmul := (hp.mul hc).div_const (d : ℝ)
        have hsub := hmul.sub (hs.div_const ((d : ℝ) ^ 2))
        have hfun : (fun x => (-(π - x) * Real.cos ((d : ℝ) * x)) / (d : ℝ) -
            Real.sin ((d : ℝ) * x) / (d : ℝ) ^ 2) =
            (fun θ => -(π - θ) * Real.cos ((d : ℝ) * θ) / (d : ℝ) -
            Real.sin ((d : ℝ) * θ) / (d : ℝ) ^ 2) := by
          ext x; ring
        rw [← hfun]
        exact hsub.congr_deriv (by field_simp [hd']; ring))
      (((continuous_const.sub continuous_id).mul
        (continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 (2 * π))
    rw [h]
    have hcos : Real.cos ((d : ℝ) * (2 * π)) = 1 := Real.cos_int_mul_two_pi d
    have hsin : Real.sin ((d : ℝ) * (2 * π)) = 0 := by
      rw [show (d : ℝ) * (2 * π) = ((2 * d : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi (2 * d)
    rw [hcos, hsin]
    simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_div, sub_zero, mul_one]
    ring

private noncomputable def hilb (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if i = j then 0 else 1 / ((i : ℝ) - (j : ℝ))

private lemma dotProduct_hilb_bound (m : ℕ) (u v : Fin m → ℝ) :
    |u ⬝ᵥ ((hilb m).mulVec v)| ≤ (π / 2) * (∑ i, u i ^ 2 + ∑ j, v j ^ 2) := by
  let Cu : ℝ → ℝ := fun θ => ∑ i : Fin m, u i * Real.cos ((i : ℝ) * θ)
  let Su : ℝ → ℝ := fun θ => ∑ i : Fin m, u i * Real.sin ((i : ℝ) * θ)
  let Cv : ℝ → ℝ := fun θ => ∑ j : Fin m, v j * Real.cos ((j : ℝ) * θ)
  let Sv : ℝ → ℝ := fun θ => ∑ j : Fin m, v j * Real.sin ((j : ℝ) * θ)
  have hCu : Continuous Cu := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))
  have hSu : Continuous Su := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_sin.comp (continuous_const.mul continuous_id))
  have hCv : Continuous Cv := continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))
  have hSv : Continuous Sv := continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_sin.comp (continuous_const.mul continuous_id))
  have hcross : ∀ θ, Su θ * Cv θ - Cu θ * Sv θ =
      ∑ i : Fin m, ∑ j : Fin m, u i * v j * Real.sin ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    simp only [Su, Cv, Cu, Sv]
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ = (i : ℝ) * θ - (j : ℝ) * θ := by push_cast; ring
    rw [this, Real.sin_sub]
    ring
  have hnorm_u : ∀ θ, Su θ ^ 2 + Cu θ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, u i * u j * Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    simp only [sq, Su, Cu, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ = (i : ℝ) * θ - (j : ℝ) * θ := by push_cast; ring
    rw [this, Real.cos_sub]
    ring
  have hnorm_v : ∀ θ, Cv θ ^ 2 + Sv θ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, v i * v j * Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    simp only [sq, Cv, Sv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ = (i : ℝ) * θ - (j : ℝ) * θ := by push_cast; ring
    rw [this, Real.cos_sub]
    ring
  have hint_cross : ∫ θ in (0 : ℝ)..(2 * π), (π - θ) * (Su θ * Cv θ - Cu θ * Sv θ) =
      2 * π * (u ⬝ᵥ (hilb m).mulVec v) := by
    have hfun : (fun θ => (π - θ) * (Su θ * Cv θ - Cu θ * Sv θ)) =
        (fun θ => ∑ i : Fin m, ∑ j : Fin m,
          u i * v j * ((π - θ) * Real.sin ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ))) := by
      ext θ; rw [hcross, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfun, intervalIntegral.integral_finsetSum]
    · trans (∑ i : Fin m, ∑ j : Fin m, ∫ θ in (0 : ℝ)..(2 * π),
        u i * v j * ((π - θ) * Real.sin ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)))
      · exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum fun j _ =>
          (Continuous.intervalIntegrable (by fun_prop) _ _)
      simp_rw [intervalIntegral.integral_const_mul, integral_pi_sub_mul_sin_int]
      simp only [dotProduct, Matrix.mulVec, hilb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hijz : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij)
        simp only [if_neg hij, if_neg hijz]
        push_cast
        ring
    · intro i _
      exact (continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_const.sub continuous_id).mul
        (continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hint_u : ∫ θ in (0 : ℝ)..(2 * π), (Su θ ^ 2 + Cu θ ^ 2) = 2 * π * ∑ i : Fin m, u i ^ 2 := by
    have hfun : (fun θ => Su θ ^ 2 + Cu θ ^ 2) =
        (fun θ => ∑ i : Fin m, ∑ j : Fin m,
          u i * u j * Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)) := funext hnorm_u
    rw [hfun, intervalIntegral.integral_finsetSum]
    · trans (∑ i : Fin m, ∑ j : Fin m, ∫ θ in (0 : ℝ)..(2 * π),
        u i * u j * Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ))
      · exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum fun j _ =>
          (Continuous.intervalIntegrable (by fun_prop) _ _)
      simp_rw [intervalIntegral.integral_const_mul, integral_cos_int]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [sq, mul_assoc, mul_left_comm, mul_comm]
      · intro j _ hij
        have hijz : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij.symm)
        simp [hijz]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro i _
      exact (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint_v : ∫ θ in (0 : ℝ)..(2 * π), (Cv θ ^ 2 + Sv θ ^ 2) = 2 * π * ∑ j : Fin m, v j ^ 2 := by
    have hfun : (fun θ => Cv θ ^ 2 + Sv θ ^ 2) =
        (fun θ => ∑ i : Fin m, ∑ j : Fin m,
          v i * v j * Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ)) := funext hnorm_v
    rw [hfun, intervalIntegral.integral_finsetSum]
    · trans (∑ i : Fin m, ∑ j : Fin m, ∫ θ in (0 : ℝ)..(2 * π),
        v i * v j * Real.cos ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * θ))
      · exact Finset.sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum fun j _ =>
          (Continuous.intervalIntegrable (by fun_prop) _ _)
      simp_rw [intervalIntegral.integral_const_mul, integral_cos_int]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [sq, mul_assoc, mul_left_comm, mul_comm]
      · intro j _ hij
        have hijz : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij.symm)
        simp [hijz]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro i _
      exact (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
      |(π - θ) * (Su θ * Cv θ - Cu θ * Sv θ)| ≤
        (π / 2) * ((Su θ ^ 2 + Cu θ ^ 2) + (Cv θ ^ 2 + Sv θ ^ 2)) := by
    intro θ hθ
    have h1 : |π - θ| ≤ π := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have h2 : 2 * |Su θ * Cv θ - Cu θ * Sv θ| ≤ (Su θ ^ 2 + Cu θ ^ 2) + (Cv θ ^ 2 + Sv θ ^ 2) := by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, abs_le]
      constructor <;> nlinarith [sq_nonneg (Su θ + Cv θ), sq_nonneg (Cu θ - Sv θ),
        sq_nonneg (Su θ - Cv θ), sq_nonneg (Cu θ + Sv θ)]
    rw [abs_mul]
    calc |π - θ| * |Su θ * Cv θ - Cu θ * Sv θ|
        ≤ π * |Su θ * Cv θ - Cu θ * Sv θ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ π * (((Su θ ^ 2 + Cu θ ^ 2) + (Cv θ ^ 2 + Sv θ ^ 2)) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
      _ = (π / 2) * ((Su θ ^ 2 + Cu θ ^ 2) + (Cv θ ^ 2 + Sv θ ^ 2)) := by ring
  have hint_le : |∫ θ in (0 : ℝ)..(2 * π), (π - θ) * (Su θ * Cv θ - Cu θ * Sv θ)| ≤
      ∫ θ in (0 : ℝ)..(2 * π), (π / 2) * ((Su θ ^ 2 + Cu θ ^ 2) + (Cv θ ^ 2 + Sv θ ^ 2)) := by
    have hI1 : IntervalIntegrable (fun θ => |(π - θ) * (Su θ * Cv θ - Cu θ * Sv θ)|) MeasureTheory.volume 0 (2 * π) :=
      (((continuous_const.sub continuous_id).mul ((hSu.mul hCv).sub (hCu.mul hSv))).abs).intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun θ => (π / 2) * ((Su θ ^ 2 + Cu θ ^ 2) + (Cv θ ^ 2 + Sv θ ^ 2)))
        MeasureTheory.volume 0 (2 * π) :=
      (continuous_const.mul (((hSu.pow 2).add (hCu.pow 2)).add ((hCv.pow 2).add (hSv.pow 2)))).intervalIntegrable _ _
    refine (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans ?_
    refine intervalIntegral.integral_mono_on (by positivity) hI1 hI2 hpt
  rw [hint_cross, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hint_le
  have hint_rhs : ∫ θ in (0 : ℝ)..(2 * π), ((Su θ ^ 2 + Cu θ ^ 2) + (Cv θ ^ 2 + Sv θ ^ 2)) =
      2 * π * ∑ i : Fin m, u i ^ 2 + 2 * π * ∑ j : Fin m, v j ^ 2 := by
    rw [← hint_u, ← hint_v]
    exact intervalIntegral.integral_add
      ((hSu.pow 2).add (hCu.pow 2) |>.intervalIntegrable _ _)
      ((hCv.pow 2).add (hSv.pow 2) |>.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, hint_rhs] at hint_le
  have hpi : 0 < 2 * π := by positivity
  nlinarith

private noncomputable def B (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun r c =>
    if r.val < 2 * (n / 2) ∧ c.val < 2 * (n / 2) then
      let i := r.val / 2
      let j := c.val / 2
      if i = j then 0
      else if r.val % 2 = 0 ∧ c.val % 2 = 1 then 1 / ((i : ℝ) - (j : ℝ))
      else if r.val % 2 = 1 ∧ c.val % 2 = 0 then -1 / ((i : ℝ) - (j : ℝ))
      else 0
    else 0

private lemma B_isSymm (n : ℕ) : (B n).IsSymm := by
  ext r c
  simp only [Matrix.transpose_apply, B]
  by_cases h : r.val < 2 * (n / 2) ∧ c.val < 2 * (n / 2)
  · have h' : c.val < 2 * (n / 2) ∧ r.val < 2 * (n / 2) := ⟨h.2, h.1⟩
    rw [if_pos h', if_pos h]
    by_cases hij : r.val / 2 = c.val / 2
    · have hji : c.val / 2 = r.val / 2 := hij.symm
      rw [if_pos hji, if_pos hij]
    · have hji : c.val / 2 ≠ r.val / 2 := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one r.val with hr | hr <;>
        rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc <;>
        simp [hr, hc]
      · rw [neg_div, one_div, ← inv_neg]; congr 1; ring
      · rw [neg_div, one_div]; conv_rhs => rw [← inv_neg]
        congr 1; ring
  · have h' : ¬(c.val < 2 * (n / 2) ∧ r.val < 2 * (n / 2)) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h']

private lemma opNorm_le_of_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hM : ∀ x y : Fin n → ℝ, |y ⬝ᵥ (M.mulVec x)| ≤ (K / 2) * (∑ i, y i ^ 2 + ∑ j, x j ^ 2)) :
    ‖M‖ ≤ K := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  set T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M
  by_cases hx : ‖x‖ = 0
  · simp [norm_eq_zero.mp hx]
  by_cases hTx : ‖T x‖ = 0
  · rw [hTx]; positivity
  have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
  have hTxpos : 0 < ‖T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTx)
  let x' : EuclideanSpace ℝ (Fin n) := (‖x‖⁻¹) • x
  let y' : EuclideanSpace ℝ (Fin n) := (‖T x‖⁻¹) • T x
  have hx' : ∑ j : Fin n, x'.ofLp j ^ 2 = 1 := by
    have h1 : ‖x'‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hxpos.le, inv_mul_cancel₀ hxpos.ne']
    have h2 := EuclideanSpace.norm_sq_eq x'
    simp only [h1, one_pow, Real.norm_eq_abs, sq_abs] at h2
    exact h2.symm
  have hy' : ∑ i : Fin n, y'.ofLp i ^ 2 = 1 := by
    have h1 : ‖y'‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hTxpos.le, inv_mul_cancel₀ hTxpos.ne']
    have h2 := EuclideanSpace.norm_sq_eq y'
    simp only [h1, one_pow, Real.norm_eq_abs, sq_abs] at h2
    exact h2.symm
  have hbound := hM x'.ofLp y'.ofLp
  rw [hx', hy'] at hbound
  have hinner : y'.ofLp ⬝ᵥ (M.mulVec x'.ofLp) = ‖T x‖ / ‖x‖ := by
    rw [← Matrix.inner_toEuclideanCLM (A := M) y' x']
    simp only [y', x', inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      map_smul, real_inner_self_eq_norm_sq, T]
    field_simp [hTxpos.ne', hxpos.ne']
  rw [hinner, abs_of_nonneg (div_nonneg hTxpos.le hxpos.le)] at hbound
  have hbound' : ‖T x‖ / ‖x‖ ≤ K := hbound.trans (by ring_nf; rfl)
  exact (div_le_iff₀ hxpos).mp hbound'

private lemma sum_fin_lt_two_mul {n : ℕ} (f : Fin n → ℝ) :
    ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => r.val < 2 * (n / 2)), f r =
      ∑ i : Fin (n / 2), (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  have h : ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r => r.val < 2 * (n / 2)), f r =
      ∑ p : Fin (n / 2) × Fin 2, f ⟨2 * p.1.val + p.2.val, by omega⟩ := by
    refine Finset.sum_bij'
      (fun r hr => (⟨r.val / 2, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega⟩,
        ⟨r.val % 2, Nat.mod_lt _ (by norm_num)⟩))
      (fun p _ => ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; simp
    · intro p _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro r _; ext; dsimp only; omega
    · intro p _; ext <;> dsimp only <;> omega
    · intro r _; congr 1; ext; dsimp only; omega
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => by simp [Fin.sum_univ_two]

private lemma sum_fin_split_ge {n : ℕ} (f : Fin n → ℝ) (hf : ∀ r, 0 ≤ f r) :
    ∑ i : Fin (n / 2), (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) ≤ ∑ r : Fin n, f r := by
  rw [← sum_fin_lt_two_mul]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ => hf r

private lemma sum_fin_eq_pairs {n : ℕ} (f : Fin n → ℝ)
    (hf : ∀ r : Fin n, 2 * (n / 2) ≤ r.val → f r = 0) :
    ∑ r : Fin n, f r = ∑ i : Fin (n / 2), (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  rw [← sum_fin_lt_two_mul]
  exact (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr =>
    hf r (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr; exact hr)).symm

private lemma B_norm_le_pi (n : ℕ) : ‖B n‖ ≤ π := by
  refine opNorm_le_of_dotProduct (B n) Real.pi_pos.le fun x y => ?_
  let m := n / 2
  let u₀ : Fin m → ℝ := fun i => y ⟨2 * i.val, by omega⟩
  let u₁ : Fin m → ℝ := fun i => y ⟨2 * i.val + 1, by omega⟩
  let v₀ : Fin m → ℝ := fun j => x ⟨2 * j.val, by omega⟩
  let v₁ : Fin m → ℝ := fun j => x ⟨2 * j.val + 1, by omega⟩
  have hsum_eq : y ⬝ᵥ ((B n).mulVec x) = (u₀ ⬝ᵥ ((hilb m).mulVec v₁)) - (u₁ ⬝ᵥ ((hilb m).mulVec v₀)) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [sum_fin_eq_pairs _ (fun r hr => by
      have hrm : ¬(r.val < 2 * (n / 2)) := by omega
      have hz : ∀ c : Fin n, B n r c = 0 := fun c => by simp [B, hrm]
      simp [hz])]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_fin_eq_pairs (fun c => y ⟨2 * i.val, by omega⟩ * (B n ⟨2 * i.val, by omega⟩ c * x c)) (fun c hc => by
      have hcm : ¬(c.val < 2 * (n / 2)) := by omega
      simp [B, hcm])]
    rw [sum_fin_eq_pairs (fun c => y ⟨2 * i.val + 1, by omega⟩ * (B n ⟨2 * i.val + 1, by omega⟩ c * x c)) (fun c hc => by
      have hcm : ¬(c.val < 2 * (n / 2)) := by omega
      simp [B, hcm])]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h00 : B n ⟨2 * i.val, by omega⟩ ⟨2 * j.val, by omega⟩ = 0 := by
      simp only [B]
      rw [if_pos ⟨by have := i.isLt; change i.val < n / 2 at this; omega,
                 by have := j.isLt; change j.val < n / 2 at this; omega⟩]
      split_ifs with h2 h3 h4 <;> try rfl
      · exfalso; obtain ⟨_, hc⟩ := h3; omega
      · exfalso; obtain ⟨hr, _⟩ := h4; omega
    have h11 : B n ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = 0 := by
      simp only [B]
      rw [if_pos ⟨by have := i.isLt; change i.val < n / 2 at this; omega,
                 by have := j.isLt; change j.val < n / 2 at this; omega⟩]
      split_ifs with h2 h3 h4 <;> try rfl
      · exfalso; obtain ⟨_, hc⟩ := h3; omega
      · exfalso; obtain ⟨hr, _⟩ := h4; omega
    have h01 : B n ⟨2 * i.val, by omega⟩ ⟨2 * j.val + 1, by omega⟩ = hilb m i j := by
      simp only [B, hilb]
      have hi1 : (2 * i.val) < 2 * (n / 2) := by omega
      have hj1 : (2 * j.val + 1) < 2 * (n / 2) := by omega
      have hdiv1 : (2 * i.val) / 2 = i.val := by omega
      have hdiv2 : (2 * j.val + 1) / 2 = j.val := by omega
      have hmod1 : (2 * i.val) % 2 = 0 := by omega
      have hmod2 : (2 * j.val + 1) % 2 = 1 := by omega
      simp only [hi1, hj1, and_self, ↓reduceIte, hdiv1, hdiv2, hmod1, hmod2]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : i.val ≠ j.val := Fin.val_ne_of_ne hij
        simp [hij, hij']
    have h10 : B n ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ = -hilb m i j := by
      simp only [B, hilb]
      have hi1 : (2 * i.val + 1) < 2 * (n / 2) := by omega
      have hj1 : (2 * j.val) < 2 * (n / 2) := by omega
      have hdiv1 : (2 * i.val + 1) / 2 = i.val := by omega
      have hdiv2 : (2 * j.val) / 2 = j.val := by omega
      have hmod1 : (2 * i.val + 1) % 2 = 1 := by omega
      have hmod2 : (2 * j.val) % 2 = 0 := by omega
      simp only [hi1, hj1, and_self, ↓reduceIte, hdiv1, hdiv2, hmod1, hmod2]
      by_cases hij : i = j
      · subst hij; simp
      · have hij' : i.val ≠ j.val := Fin.val_ne_of_ne hij
        simp [hij, hij', neg_div]
    rw [h00, h11, h01, h10]
    simp only [u₀, u₁, v₀, v₁]
    ring
  have hb1 := dotProduct_hilb_bound m u₀ v₁
  have hb2 := dotProduct_hilb_bound m u₁ v₀
  have hu_le : ∑ i : Fin m, (u₀ i ^ 2 + u₁ i ^ 2) ≤ ∑ r : Fin n, y r ^ 2 :=
    sum_fin_split_ge (fun r => y r ^ 2) (fun _ => sq_nonneg _)
  have hv_le : ∑ j : Fin m, (v₁ j ^ 2 + v₀ j ^ 2) ≤ ∑ c : Fin n, x c ^ 2 := by
    have := sum_fin_split_ge (fun c => x c ^ 2) (fun _ => sq_nonneg _)
    refine (le_of_eq ?_).trans this
    refine Finset.sum_congr rfl fun j _ => by simp only [v₀, v₁]; ring
  rw [hsum_eq]
  calc |u₀ ⬝ᵥ ((hilb m).mulVec v₁) - u₁ ⬝ᵥ ((hilb m).mulVec v₀)|
      ≤ |u₀ ⬝ᵥ ((hilb m).mulVec v₁)| + |u₁ ⬝ᵥ ((hilb m).mulVec v₀)| := abs_sub _ _
    _ ≤ (π / 2) * (∑ i, u₀ i ^ 2 + ∑ j, v₁ j ^ 2) +
        (π / 2) * (∑ i, u₁ i ^ 2 + ∑ j, v₀ j ^ 2) := add_le_add hb1 hb2
    _ = (π / 2) * ((∑ i, (u₀ i ^ 2 + u₁ i ^ 2)) + (∑ j, (v₁ j ^ 2 + v₀ j ^ 2))) := by
        simp only [Finset.sum_add_distrib]; ring
    _ ≤ (π / 2) * (∑ r, y r ^ 2 + ∑ c, x c ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hu_le hv_le) (by positivity)

private lemma one_le_B_norm {n : ℕ} (hn : 4 ≤ n) : 1 ≤ ‖B n‖ := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ))
  have hx : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x, Pi.single_apply]
    nlinarith [norm_nonneg x]
  have hentry : ((B n).mulVec x.ofLp) ⟨3, by omega⟩ = -1 := by
    simp only [Matrix.mulVec, dotProduct, x, Pi.single_apply]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp only [↓reduceIte, mul_one, B]
      have h1 : (3 : ℕ) < 2 * (n / 2) := by omega
      have h2 : (0 : ℕ) < 2 * (n / 2) := by omega
      simp only [h1, h2, and_self, ↓reduceIte]
      norm_num
    · intro c _ hc; simp [hc]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hle := Matrix.l2_opNorm_mulVec (B n) x
  rw [hx, mul_one] at hle
  have hsq : (1 : ℝ) ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((B n).mulVec x.ofLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hmem : ⟨3, by omega⟩ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have h1 := Finset.single_le_sum (f := fun i : Fin n => ‖((B n).mulVec x.ofLp) i‖ ^ 2)
      (fun _ _ => sq_nonneg _) hmem
    rw [hentry, norm_neg, norm_one, one_pow] at h1
    exact h1
  nlinarith [norm_nonneg (B n), norm_nonneg ((EuclideanSpace.equiv (Fin n) ℝ).symm ((B n).mulVec x.ofLp))]

private lemma harmonic_upper (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / j ≤ 1 + Real.log k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have hlog : (1 : ℝ) / (k + 2 : ℕ) ≤ Real.log (k + 2 : ℕ) - Real.log (k + 1 : ℕ) := by
        have hpos : (0 : ℝ) < (k + 1 : ℕ) / (k + 2 : ℕ) := by positivity
        have h := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (by positivity) (by positivity)] at h
        push_cast at h ⊢
        linarith [show ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 = -(1 / ((k : ℝ) + 2)) by field_simp; ring]
      push_cast at ih hlog ⊢
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      linarith

private lemma harmonic_lower (k : ℕ) :
    Real.log (k + 1 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 k, (1 : ℝ) / j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hlog : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / (k + 1 : ℕ) := by
      have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div (by positivity) (by positivity)] at h
      push_cast at h ⊢
      linarith [show ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) by field_simp; ring]
    push_cast at ih hlog ⊢
    rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
    linarith

private lemma abs_L_le {n : ℕ} (r c : Fin n) :
    let L : Matrix (Fin n) (Fin n) ℝ := fun r c => if c ≤ r then B n r c else 0
    |L r c| ≤ if r.val < 2 * (n / 2) ∧ c.val < 2 * (n / 2) ∧
        c.val / 2 < r.val / 2 ∧ c.val % 2 ≠ r.val % 2 then
      (1 : ℝ) / ((r.val / 2 : ℕ) - (c.val / 2 : ℕ)) else 0 := by
  intro L
  dsimp only [L, B]
  by_cases h1 : c ≤ r
  · have h1' : c.val ≤ r.val := Fin.le_def.mp h1
    simp only [h1, ↓reduceIte]
    by_cases h2 : r.val < 2 * (n / 2) ∧ c.val < 2 * (n / 2)
    · simp only [h2]
      by_cases hij : r.val / 2 = c.val / 2
      · simp [hij]
      · have hlt : c.val / 2 < r.val / 2 := by omega
        have hpos : (0 : ℝ) < (r.val / 2 : ℕ) - (c.val / 2 : ℕ) := sub_pos.mpr (by exact_mod_cast hlt)
        simp only [hij, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one r.val with hr | hr <;>
          rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc <;>
          simp only [hr, hc, and_self, ↓reduceIte, ne_eq, zero_ne_one, one_ne_zero,
            not_false_eq_true, and_true, hlt]
        · norm_num
        · rw [abs_div, abs_one, abs_of_pos hpos]
        · rw [abs_div, abs_neg, abs_one, abs_of_pos hpos]
        · norm_num
    · have h2' : ¬(r.val < 2 * (n / 2) ∧ c.val < 2 * (n / 2) ∧
          c.val / 2 < r.val / 2 ∧ c.val % 2 ≠ r.val % 2) := fun ⟨a, b, _⟩ => h2 ⟨a, b⟩
      simp [h2, h2']
  · simp only [h1, ↓reduceIte, abs_zero]
    split_ifs with hs
    · exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast hs.2.2.1.le))
    · exact le_rfl

private lemma L_norm_le {n : ℕ} (hn : 1 ≤ n) :
    let L : Matrix (Fin n) (Fin n) ℝ := fun r c => if c ≤ r then B n r c else 0
    ‖L‖ ≤ 1 + Real.log n := by
  intro L
  have hlog_nonneg : 0 ≤ 1 + Real.log n := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.log_nonneg h1]
  have hrow : ∀ r : Fin n, ∑ c : Fin n, |L r c| ≤ 1 + Real.log n := by
    intro r
    let m := n / 2
    by_cases hr : 2 * m ≤ r.val
    · have hrm : ¬(r.val < 2 * (n / 2)) := by omega
      have hz : ∀ c : Fin n, |L r c| = 0 := fun c => by simp [L, B, hrm]
      simp [hz, hlog_nonneg]
    · have h1 : ∑ c : Fin n, |L r c| ≤ ∑ c : Fin n,
          (if r.val < 2 * (n / 2) ∧ c.val < 2 * (n / 2) ∧
              c.val / 2 < r.val / 2 ∧ c.val % 2 ≠ r.val % 2 then
            (1 : ℝ) / ((r.val / 2 : ℕ) - (c.val / 2 : ℕ)) else 0) :=
        Finset.sum_le_sum fun c _ => abs_L_le r c
      refine h1.trans ?_
      rw [sum_fin_eq_pairs _ (fun c hc => by
        have hcm : ¬(c.val < 2 * (n / 2)) := by omega
        exact if_neg (fun h => hcm h.2.1))]
      have h2 : ∑ j : Fin m, ((if r.val < 2 * m ∧ (2 * j.val) < 2 * m ∧
              (2 * j.val) / 2 < r.val / 2 ∧ (2 * j.val) % 2 ≠ r.val % 2 then
            (1 : ℝ) / ((r.val / 2 : ℕ) - ((2 * j.val) / 2 : ℕ)) else 0) +
            (if r.val < 2 * m ∧ (2 * j.val + 1) < 2 * m ∧
              (2 * j.val + 1) / 2 < r.val / 2 ∧ (2 * j.val + 1) % 2 ≠ r.val % 2 then
            (1 : ℝ) / ((r.val / 2 : ℕ) - ((2 * j.val + 1) / 2 : ℕ)) else 0)) ≤
          ∑ k ∈ Finset.Icc 1 (r.val / 2), (1 : ℝ) / k := by
        have hstep : ∑ j : Fin m, ((if r.val < 2 * m ∧ (2 * j.val) < 2 * m ∧
              (2 * j.val) / 2 < r.val / 2 ∧ (2 * j.val) % 2 ≠ r.val % 2 then
            (1 : ℝ) / ((r.val / 2 : ℕ) - ((2 * j.val) / 2 : ℕ)) else 0) +
            (if r.val < 2 * m ∧ (2 * j.val + 1) < 2 * m ∧
              (2 * j.val + 1) / 2 < r.val / 2 ∧ (2 * j.val + 1) % 2 ≠ r.val % 2 then
            (1 : ℝ) / ((r.val / 2 : ℕ) - ((2 * j.val + 1) / 2 : ℕ)) else 0)) ≤
            ∑ j : Fin m, if j.val < r.val / 2 then (1 : ℝ) / ((r.val / 2 - j.val : ℕ) : ℝ) else 0 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hdiv0 : (2 * j.val) / 2 = j.val := by omega
          have hdiv1 : (2 * j.val + 1) / 2 = j.val := by omega
          have hmod0 : (2 * j.val) % 2 = 0 := by omega
          have hmod1 : (2 * j.val + 1) % 2 = 1 := by omega
          have hr1 : r.val < 2 * m := by omega
          have hj1 : 2 * j.val < 2 * m := by omega
          have hj2 : 2 * j.val + 1 < 2 * m := by omega
          simp only [hdiv0, hdiv1, hmod0, hmod1, hr1, hj1, hj2, true_and]
          by_cases hj : j.val < r.val / 2
          · have hsub : ((r.val / 2 : ℕ) : ℝ) - (j.val : ℝ) = ((r.val / 2 - j.val : ℕ) : ℝ) :=
              (Nat.cast_sub hj.le).symm
            rcases Nat.mod_two_eq_zero_or_one r.val with hrm | hrm <;> simp [hj, hrm, hsub]
          · simp [hj]
        refine hstep.trans ?_
        have hbij : (∑ j : Fin m, if j.val < r.val / 2 then (1 : ℝ) / ((r.val / 2 - j.val : ℕ) : ℝ) else 0) =
            ∑ k ∈ Finset.Icc 1 (r.val / 2), (1 : ℝ) / k := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij' (fun j _ => r.val / 2 - j.val)
            (fun k hk => ⟨r.val / 2 - k, by simp only [Finset.mem_Icc] at hk; omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [Finset.mem_Icc]; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            ext; dsimp only; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            dsimp only; omega
          · intro j _; rfl
        rw [hbij]
      refine h2.trans ((harmonic_upper (r.val / 2)).trans ?_)
      by_cases h0 : r.val / 2 = 0
      · simp [h0]; exact Real.log_nonneg (by exact_mod_cast hn)
      · have hpos : (0 : ℝ) < ((r.val / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        have hle : ((r.val / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : r.val / 2 ≤ n)
        linarith [Real.log_le_log hpos hle]
  have hcol : ∀ c : Fin n, ∑ r : Fin n, |L r c| ≤ 1 + Real.log n := by
    intro c
    let m := n / 2
    by_cases hc : 2 * m ≤ c.val
    · have hcm : ¬(c.val < 2 * (n / 2)) := by omega
      have hz : ∀ r : Fin n, |L r c| = 0 := fun r => by simp [L, B, hcm]
      simp [hz, hlog_nonneg]
    · have h1 : ∑ r : Fin n, |L r c| ≤ ∑ r : Fin n,
          (if r.val < 2 * (n / 2) ∧ c.val < 2 * (n / 2) ∧
              c.val / 2 < r.val / 2 ∧ c.val % 2 ≠ r.val % 2 then
            (1 : ℝ) / ((r.val / 2 : ℕ) - (c.val / 2 : ℕ)) else 0) :=
        Finset.sum_le_sum fun r _ => abs_L_le r c
      refine h1.trans ?_
      rw [sum_fin_eq_pairs _ (fun r hr => by
        have hrm : ¬(r.val < 2 * (n / 2)) := by omega
        exact if_neg (fun h => hrm h.1))]
      have h2 : ∑ i : Fin m, ((if (2 * i.val) < 2 * m ∧ c.val < 2 * m ∧
              c.val / 2 < (2 * i.val) / 2 ∧ c.val % 2 ≠ (2 * i.val) % 2 then
            (1 : ℝ) / (((2 * i.val) / 2 : ℕ) - (c.val / 2 : ℕ)) else 0) +
            (if (2 * i.val + 1) < 2 * m ∧ c.val < 2 * m ∧
              c.val / 2 < (2 * i.val + 1) / 2 ∧ c.val % 2 ≠ (2 * i.val + 1) % 2 then
            (1 : ℝ) / (((2 * i.val + 1) / 2 : ℕ) - (c.val / 2 : ℕ)) else 0)) ≤
          ∑ k ∈ Finset.Icc 1 (m - 1 - c.val / 2), (1 : ℝ) / k := by
        have hstep : ∑ i : Fin m, ((if (2 * i.val) < 2 * m ∧ c.val < 2 * m ∧
              c.val / 2 < (2 * i.val) / 2 ∧ c.val % 2 ≠ (2 * i.val) % 2 then
            (1 : ℝ) / (((2 * i.val) / 2 : ℕ) - (c.val / 2 : ℕ)) else 0) +
            (if (2 * i.val + 1) < 2 * m ∧ c.val < 2 * m ∧
              c.val / 2 < (2 * i.val + 1) / 2 ∧ c.val % 2 ≠ (2 * i.val + 1) % 2 then
            (1 : ℝ) / (((2 * i.val + 1) / 2 : ℕ) - (c.val / 2 : ℕ)) else 0)) ≤
            ∑ i : Fin m, if c.val / 2 < i.val then (1 : ℝ) / ((i.val - c.val / 2 : ℕ) : ℝ) else 0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hdiv0 : (2 * i.val) / 2 = i.val := by omega
          have hdiv1 : (2 * i.val + 1) / 2 = i.val := by omega
          have hmod0 : (2 * i.val) % 2 = 0 := by omega
          have hmod1 : (2 * i.val + 1) % 2 = 1 := by omega
          have hi1 : 2 * i.val < 2 * m := by omega
          have hi2 : 2 * i.val + 1 < 2 * m := by omega
          have hc' : c.val < 2 * m := by omega
          simp only [hdiv0, hdiv1, hmod0, hmod1, hi1, hi2, hc', true_and]
          by_cases hi : c.val / 2 < i.val
          · have hsub : ((i.val : ℝ) - (c.val / 2 : ℕ)) = ((i.val - c.val / 2 : ℕ) : ℝ) :=
              (Nat.cast_sub hi.le).symm
            rcases Nat.mod_two_eq_zero_or_one c.val with hcm | hcm <;> simp [hi, hcm, hsub]
          · simp [hi]
        refine hstep.trans ?_
        have hbij : (∑ i : Fin m, if c.val / 2 < i.val then (1 : ℝ) / ((i.val - c.val / 2 : ℕ) : ℝ) else 0) =
            ∑ k ∈ Finset.Icc 1 (m - 1 - c.val / 2), (1 : ℝ) / k := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij' (fun i _ => i.val - c.val / 2)
            (fun k hk => ⟨c.val / 2 + k, by simp only [Finset.mem_Icc] at hk; omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_Icc]; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            ext; dsimp only; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            dsimp only; omega
          · intro i _; rfl
        rw [hbij]
      refine h2.trans ((harmonic_upper (m - 1 - c.val / 2)).trans ?_)
      by_cases h0 : m - 1 - c.val / 2 = 0
      · simp [h0]; exact Real.log_nonneg (by exact_mod_cast hn)
      · have hpos : (0 : ℝ) < ((m - 1 - c.val / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
        have hle : ((m - 1 - c.val / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : m - 1 - c.val / 2 ≤ n)
        linarith [Real.log_le_log hpos hle]
  refine opNorm_le_of_dotProduct L hlog_nonneg fun x y => ?_
  have h2 : 2 * |y ⬝ᵥ (L.mulVec x)| ≤ (1 + Real.log n) * (∑ r, y r ^ 2 + ∑ c, x c ^ 2) := by
    have hstep1 : 2 * |y ⬝ᵥ (L.mulVec x)| ≤ ∑ r : Fin n, ∑ c : Fin n, |L r c| * (y r ^ 2 + x c ^ 2) := by
      simp only [dotProduct, Matrix.mulVec]
      calc 2 * |∑ r : Fin n, y r * ∑ c : Fin n, L r c * x c|
          ≤ 2 * ∑ r : Fin n, ∑ c : Fin n, |y r * (L r c * x c)| := by
            gcongr
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
            rw [Finset.mul_sum]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => le_of_eq (by ring_nf))
        _ = ∑ r : Fin n, ∑ c : Fin n, 2 * (|L r c| * (|y r| * |x c|)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
            simp only [abs_mul]; ring
        _ ≤ ∑ r : Fin n, ∑ c : Fin n, |L r c| * (y r ^ 2 + x c ^ 2) := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun c _ => ?_
            nlinarith [abs_nonneg (L r c), sq_abs (y r), sq_abs (x c), sq_nonneg (|y r| - |x c|)]
    refine hstep1.trans ?_
    have hsplit : (∑ r : Fin n, ∑ c : Fin n, |L r c| * (y r ^ 2 + x c ^ 2)) =
        (∑ r : Fin n, y r ^ 2 * ∑ c : Fin n, |L r c|) +
        (∑ c : Fin n, x c ^ 2 * ∑ r : Fin n, |L r c|) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsplit]
    calc (∑ r : Fin n, y r ^ 2 * ∑ c : Fin n, |L r c|) +
          (∑ c : Fin n, x c ^ 2 * ∑ r : Fin n, |L r c|)
        ≤ (∑ r : Fin n, y r ^ 2 * (1 + Real.log n)) +
          (∑ c : Fin n, x c ^ 2 * (1 + Real.log n)) := by
          refine add_le_add (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hrow r) (sq_nonneg _))
            (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hcol c) (sq_nonneg _))
      _ = (1 + Real.log n) * (∑ r, y r ^ 2 + ∑ c, x c ^ 2) := by
          simp only [← Finset.sum_mul]; ring
  linarith

private lemma L_norm_ge {n : ℕ} (hn : 100 ≤ n) :
    let L : Matrix (Fin n) (Fin n) ℝ := fun r c => if c ≤ r then B n r c else 0
    (1 / 3 : ℝ) * Real.log n ≤ ‖L‖ := by
  intro L
  let m := n / 2
  have hm_pos : 0 < m := by omega
  let x : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun c : Fin n => if c.val < 2 * m ∧ c.val % 2 = 0 then (1 : ℝ) else 0)
  have hx_sq : ‖x‖ ^ 2 = (m : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [x]
    rw [sum_fin_eq_pairs _ (fun c hc => by simp [show ¬(c.val < 2 * m) by omega])]
    have hterm : ∀ j : Fin m,
        ‖if (2 * j.val) < 2 * m ∧ (2 * j.val) % 2 = 0 then (1 : ℝ) else 0‖ ^ 2 +
        ‖if (2 * j.val + 1) < 2 * m ∧ (2 * j.val + 1) % 2 = 0 then (1 : ℝ) else 0‖ ^ 2 = 1 := by
      intro j
      have h1 : 2 * j.val < 2 * m ∧ (2 * j.val) % 2 = 0 := ⟨by omega, by omega⟩
      have h2 : ¬((2 * j.val + 1) < 2 * m ∧ (2 * j.val + 1) % 2 = 0) := by omega
      simp [h1]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rfl
  have hlog_ge : (1 / 2 : ℝ) * Real.log n ≤ Real.log ((n / 4 + 1 : ℕ) : ℝ) := by
    have hsq : (n : ℝ) ≤ ((n / 4 + 1 : ℕ) : ℝ) ^ 2 := by
      have : n ≤ (n / 4 + 1) ^ 2 := by nlinarith [Nat.div_add_mod n 4, Nat.mod_lt n (by norm_num : 0 < 4)]
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 := Real.log_le_log hn_pos hsq
    rw [Real.log_pow] at h1
    have h1' : Real.log (n : ℝ) ≤ 2 * Real.log ((n / 4 + 1 : ℕ) : ℝ) := by simpa using h1
    linarith
  have hlog_nonneg : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hentry : ∀ i : Fin m, m / 2 ≤ i.val →
      (1 / 2 : ℝ) * Real.log n ≤ |((L.mulVec x.ofLp) ⟨2 * i.val + 1, by omega⟩)| := by
    intro i hi
    have hval : (L.mulVec x.ofLp) ⟨2 * i.val + 1, by omega⟩ =
        - ∑ k ∈ Finset.Icc 1 i.val, (1 : ℝ) / k := by
      simp only [Matrix.mulVec, dotProduct, x]
      rw [sum_fin_eq_pairs _ (fun c hc => by
        have hcm : ¬(c.val < 2 * (n / 2)) := by omega
        simp [L, B, hcm])]
      have hpair : ∀ j : Fin m,
          L ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val, by omega⟩ *
            (if 2 * j.val < 2 * m ∧ (2 * j.val) % 2 = 0 then (1 : ℝ) else 0) +
          L ⟨2 * i.val + 1, by omega⟩ ⟨2 * j.val + 1, by omega⟩ *
            (if 2 * j.val + 1 < 2 * m ∧ (2 * j.val + 1) % 2 = 0 then (1 : ℝ) else 0) =
          if j.val < i.val then -((1 : ℝ) / ((i.val - j.val : ℕ) : ℝ)) else 0 := by
        intro j
        have h0 : 2 * j.val < 2 * m ∧ (2 * j.val) % 2 = 0 := ⟨by omega, by omega⟩
        have h1 : ¬(2 * j.val + 1 < 2 * m ∧ (2 * j.val + 1) % 2 = 0) := by omega
        simp only [h0, h1, ↓reduceIte, mul_zero, add_zero, L, B]
        have hri : (2 * i.val + 1) < 2 * (n / 2) := by omega
        have hcj : 2 * j.val < 2 * (n / 2) := by omega
        have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
        have hd2 : (2 * j.val) / 2 = j.val := by omega
        have hm1 : (2 * i.val + 1) % 2 = 1 := by omega
        have hm2 : (2 * j.val) % 2 = 0 := by omega
        rcases lt_trichotomy j.val i.val with hj | heq | hgt
        · have hle : (⟨2 * j.val, by omega⟩ : Fin n) ≤ ⟨2 * i.val + 1, by omega⟩ :=
            Fin.le_def.mpr (show 2 * j.val ≤ 2 * i.val + 1 by omega)
          have hne : i.val ≠ j.val := by omega
          simp only [hj, hle, ↓reduceIte, hri, hcj, and_self, hd1, hd2, hm1, hne,
            zero_ne_one, and_false, mul_one]
          rw [neg_div, Nat.cast_sub hj.le]
        · have hnot : ¬(j.val < i.val) := by omega
          have hdiv : (2 * i.val + 1) / 2 = (2 * j.val) / 2 := by omega
          simp [hnot, hdiv]
        · have hnot : ¬(j.val < i.val) := by omega
          have hle_iff : ¬((⟨2 * j.val, by omega⟩ : Fin n) ≤ ⟨2 * i.val + 1, by omega⟩) := fun h => by
            have h' : 2 * j.val ≤ 2 * i.val + 1 := Fin.le_def.mp h
            omega
          simp [hnot, hle_iff]
      simp_rw [hpair, ← Finset.sum_filter, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_bij' (fun j _ => i.val - j.val)
        (fun k hk => ⟨i.val - k, by simp only [Finset.mem_Icc] at hk; omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_Icc]; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        ext; dsimp only; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        dsimp only; omega
      · intro j _; rfl
    rw [hval, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    refine hlog_ge.trans (le_trans ?_ (harmonic_lower i.val))
    exact Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n / 4 + 1 ≤ i.val + 1))
  have hnorm_sq : ((1 / 3 : ℝ) * Real.log n) ^ 2 * ‖x‖ ^ 2 ≤
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (L.mulVec x.ofLp)‖ ^ 2 := by
    nth_rw 2 [EuclideanSpace.norm_sq_eq]
    have h1 := sum_fin_split_ge (fun r : Fin n => ‖(L.mulVec x.ofLp) r‖ ^ 2) (fun _ => sq_nonneg _)
    have h2 : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => m / 2 ≤ i.val),
        ‖(L.mulVec x.ofLp) ⟨2 * i.val + 1, by omega⟩‖ ^ 2 ≤
        ∑ i : Fin m, (‖(L.mulVec x.ofLp) ⟨2 * i.val, by omega⟩‖ ^ 2 +
          ‖(L.mulVec x.ofLp) ⟨2 * i.val + 1, by omega⟩‖ ^ 2) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _).trans ?_
      exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (sq_nonneg _)
    have h3 : ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => m / 2 ≤ i.val),
        ((1 / 2 : ℝ) * Real.log n) ^ 2 ≤
        ∑ i ∈ (Finset.univ : Finset (Fin m)).filter (fun i => m / 2 ≤ i.val),
        ‖(L.mulVec x.ofLp) ⟨2 * i.val + 1, by omega⟩‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [hentry i hi, hlog_nonneg]) (hentry i hi)
    have hcard : (m : ℝ) / 2 ≤ ((Finset.univ : Finset (Fin m)).filter (fun i => m / 2 ≤ i.val)).card := by
      have hcard_eq : ((Finset.univ : Finset (Fin m)).filter (fun i => m / 2 ≤ i.val)).card = m - m / 2 := by
        have hbij : ((Finset.univ : Finset (Fin m)).filter (fun i => m / 2 ≤ i.val)).card =
            (Finset.Ico (m / 2) m).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_Ico]; exact ⟨hi, i.isLt⟩
          · intro a _ b _ h; exact Fin.ext h
          · intro k hk; simp only [Finset.mem_Ico] at hk
            exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
        rw [hbij, Nat.card_Ico]
      rw [hcard_eq]
      have : m ≤ 2 * (m - m / 2) := by omega
      exact_mod_cast (by linarith [show (m : ℝ) ≤ 2 * ((m - m / 2 : ℕ) : ℝ) by exact_mod_cast this] :
        (m : ℝ) / 2 ≤ ((m - m / 2 : ℕ) : ℝ))
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 : ((1 / 3 : ℝ) * Real.log n) ^ 2 * ‖x‖ ^ 2 ≤
        (((Finset.univ : Finset (Fin m)).filter (fun i => m / 2 ≤ i.val)).card : ℝ) *
          ((1 / 2 : ℝ) * Real.log n) ^ 2 := by
      rw [hx_sq]
      calc ((1 / 3 : ℝ) * Real.log n) ^ 2 * (m : ℝ)
          ≤ ((1 / 8 : ℝ) * (m : ℝ)) * (Real.log n) ^ 2 := by
            have : (0 : ℝ) ≤ (m : ℝ) * (Real.log n) ^ 2 := by positivity
            linarith [show ((1 / 3 : ℝ) * Real.log n) ^ 2 * (m : ℝ) = (1 / 9 : ℝ) * ((m : ℝ) * (Real.log n) ^ 2) by ring,
              show ((1 / 8 : ℝ) * (m : ℝ)) * (Real.log n) ^ 2 = (1 / 8 : ℝ) * ((m : ℝ) * (Real.log n) ^ 2) by ring]
        _ = ((m : ℝ) / 2) * ((1 / 2 : ℝ) * Real.log n) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    exact h4.trans (h3.trans (h2.trans h1))
  have hle := Matrix.l2_opNorm_mulVec L x
  have hxpos : 0 < ‖x‖ := by
    have : (0 : ℝ) < ‖x‖ ^ 2 := by rw [hx_sq]; exact_mod_cast hm_pos
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at this; norm_num at this)
  have hnn1 : 0 ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (L.mulVec x.ofLp)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖L‖ * ‖x‖ := mul_nonneg (norm_nonneg L) (norm_nonneg x)
  have hsq_le : ((1 / 3 : ℝ) * Real.log n) ^ 2 * ‖x‖ ^ 2 ≤ (‖L‖ * ‖x‖) ^ 2 :=
    hnorm_sq.trans (sq_le_sq' (by linarith) hle)
  have hsq_L : ((1 / 3 : ℝ) * Real.log n) ^ 2 ≤ ‖L‖ ^ 2 := by
    have hxsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hxpos
    nlinarith [show (‖L‖ * ‖x‖) ^ 2 = ‖L‖ ^ 2 * ‖x‖ ^ 2 by ring]
  nlinarith [norm_nonneg L, hlog_nonneg]

theorem OMA.solution : type_of% @OMA.S_mo_389690.main := by
  refine ⟨B, B_isSymm, 1 / (3 * π), 2, by positivity, by norm_num, 100, fun n hn => ?_⟩
  intro L
  have hB1 : 1 ≤ ‖B n‖ := one_le_B_norm (by omega)
  have hBpi : ‖B n‖ ≤ π := B_norm_le_pi n
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by
    have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    have hexp : Real.exp 1 ≤ (n : ℝ) := (Real.exp_one_lt_d9.le).trans (by linarith)
    simpa using Real.log_le_log (Real.exp_pos 1) hexp
  refine ⟨by linarith, ?_, ?_⟩
  · have hc : (1 / (3 * π)) * ‖B n‖ ≤ 1 / 3 := by
      calc (1 / (3 * π)) * ‖B n‖ ≤ (1 / (3 * π)) * π :=
            mul_le_mul_of_nonneg_left hBpi (by positivity)
        _ = 1 / 3 := by field_simp [Real.pi_ne_zero]
    calc (1 / (3 * π)) * ‖B n‖ * Real.log (n : ℝ)
        ≤ (1 / 3) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hc (by linarith)
      _ ≤ ‖L‖ := L_norm_ge hn
  · calc ‖L‖ ≤ 1 + Real.log (n : ℝ) := L_norm_le (by omega)
      _ ≤ 2 * 1 * Real.log (n : ℝ) := by linarith
      _ ≤ 2 * ‖B n‖ * Real.log (n : ℝ) := by
          have : 0 ≤ 2 * Real.log (n : ℝ) := by linarith
          nlinarith
