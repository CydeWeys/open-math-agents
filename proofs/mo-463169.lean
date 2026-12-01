import OMAStatements.S_mo_463169

namespace OMA.P_mo_463169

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

private lemma f_pi_div_two_bound :
    OMA.S_mo_463169.f 400 (1 / 2) (Real.pi / 2) ≤ 9 * ((9 / 4 : ℝ) ^ (200 : ℕ)) := by
  unfold OMA.S_mo_463169.f
  let g : ℝ → ℝ := fun x => (5 / 4 + Real.cos x) ^ (200 : ℕ) * (402 * |Real.sin x|)
  have hg_eq : ∀ x : ℝ,
      (1 + (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) * Real.cos x) ^ ((400 : ℝ) / 2) *
        |(2 + 400) * Real.cos (x + Real.pi / 2) - 400 * (1 / 2) * Real.cos (Real.pi / 2)| =
      g x := by
    intro x
    have hbase : 1 + (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) * Real.cos x = 5 / 4 + Real.cos x := by ring
    have hexp : (400 : ℝ) / 2 = ((200 : ℕ) : ℝ) := by norm_num
    rw [hbase, hexp, Real.rpow_natCast]
    have h1 : (2 + (400 : ℝ)) * Real.cos (x + Real.pi / 2) - 400 * (1 / 2) * Real.cos (Real.pi / 2) =
        -(402 * Real.sin x) := by
      rw [Real.cos_add_pi_div_two, Real.cos_pi_div_two]
      ring
    rw [h1, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 402)]
  simp_rw [hg_eq]
  have hg_cont : Continuous g := by fun_prop
  have hg_even : ∀ x : ℝ, g (-x) = g x := by
    intro x
    simp only [g, Real.cos_neg, Real.sin_neg, abs_neg]
  have hsplit : (∫ x in (-Real.pi)..Real.pi, g x) =
      (∫ x in (-Real.pi)..0, g x) + ∫ x in 0..Real.pi, g x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-Real.pi) 0)
      (hg_cont.intervalIntegrable 0 Real.pi)).symm
  have hneg : (∫ x in (-Real.pi)..0, g x) = ∫ x in 0..Real.pi, g x := by
    have h1 : (∫ x in (-Real.pi)..0, g x) = ∫ x in (-Real.pi)..0, g (-x) :=
      intervalIntegral.integral_congr fun x _ => (hg_even x).symm
    rw [h1, intervalIntegral.integral_comp_neg]
    simp
  rw [hsplit, hneg]
  have hhalf : (∫ x in 0..Real.pi, g x) =
      ∫ x in 0..Real.pi, 402 * (5 / 4 + Real.cos x) ^ (200 : ℕ) * Real.sin x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_mem_Icc hx
    simp only [g, abs_of_nonneg hsin]
    ring
  rw [hhalf]
  let F : ℝ → ℝ := fun x => -2 * (5 / 4 + Real.cos x) ^ (201 : ℕ)
  have hderiv : ∀ x ∈ Set.uIcc 0 Real.pi,
      HasDerivAt F (402 * (5 / 4 + Real.cos x) ^ (200 : ℕ) * Real.sin x) x := by
    intro x _
    have h1 : ∀ m : ℕ, HasDerivAt (fun t => -2 * (5 / 4 + Real.cos t) ^ (m + 1))
        (2 * ((m : ℝ) + 1) * (5 / 4 + Real.cos x) ^ m * Real.sin x) x := by
      intro m
      have ha := ((hasDerivAt_const x (5 / 4 : ℝ)).add (Real.hasDerivAt_cos x)).pow (m + 1)
      refine (ha.const_mul (-2 : ℝ)).congr_deriv ?_
      simp only [Pi.add_apply, Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one, zero_add]
      ring
    have h2 := h1 200
    rw [show (2 : ℝ) * (((200 : ℕ) : ℝ) + 1) = 402 by norm_num] at h2
    exact h2
  have hint : IntervalIntegrable (fun x => 402 * (5 / 4 + Real.cos x) ^ (200 : ℕ) * Real.sin x)
      MeasureTheory.volume 0 Real.pi :=
    (by fun_prop : Continuous fun x => 402 * (5 / 4 + Real.cos x) ^ (200 : ℕ) * Real.sin x).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = -2 * (9 / 4 : ℝ) ^ (201 : ℕ) := by
    dsimp only [F]
    rw [Real.cos_zero, show (5 / 4 : ℝ) + 1 = 9 / 4 by norm_num]
  have hFpi : F Real.pi = -2 * (1 / 4 : ℝ) ^ (201 : ℕ) := by
    dsimp only [F]
    rw [Real.cos_pi, show (5 / 4 : ℝ) + -1 = 1 / 4 by norm_num]
  rw [hF0, hFpi]
  have hpow_pos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (201 : ℕ) := by positivity
  have hpow_eq : (9 / 4 : ℝ) ^ (201 : ℕ) = (9 / 4 : ℝ) * (9 / 4 : ℝ) ^ (200 : ℕ) := by
    rw [pow_succ']
  linarith

private lemma f_zero_bound :
    (160 / 9 : ℝ) * ((9 / 4 : ℝ) ^ (200 : ℕ)) ≤ OMA.S_mo_463169.f 400 (1 / 2) 0 := by
  unfold OMA.S_mo_463169.f
  let g : ℝ → ℝ := fun x => (5 / 4 + Real.cos x) ^ (200 : ℕ) * |402 * Real.cos x - 200|
  have hg_eq : ∀ x : ℝ,
      (1 + (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) * Real.cos x) ^ ((400 : ℝ) / 2) *
        |(2 + 400) * Real.cos (x + 0) - 400 * (1 / 2) * Real.cos 0| =
      g x := by
    intro x
    have hbase : 1 + (1 / 2 : ℝ) ^ 2 + 2 * (1 / 2) * Real.cos x = 5 / 4 + Real.cos x := by ring
    have hexp : (400 : ℝ) / 2 = ((200 : ℕ) : ℝ) := by norm_num
    rw [hbase, hexp, Real.rpow_natCast, add_zero, Real.cos_zero]
    rw [show (2 + (400 : ℝ)) * Real.cos x - 400 * (1 / 2) * 1 = 402 * Real.cos x - 200 by ring]
  simp_rw [hg_eq]
  have hg_cont : Continuous g := by fun_prop
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := by
    intro x
    have hbase : 0 ≤ 5 / 4 + Real.cos x := by linarith [Real.neg_one_le_cos x]
    exact mul_nonneg (pow_nonneg hbase 200) (abs_nonneg _)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsplit1 : (∫ x in (-Real.pi)..Real.pi, g x) =
      (∫ x in (-Real.pi)..(-1 / 20 : ℝ), g x) + ∫ x in (-1 / 20 : ℝ)..Real.pi, g x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-Real.pi) (-1 / 20 : ℝ))
      (hg_cont.intervalIntegrable (-1 / 20 : ℝ) Real.pi)).symm
  have hsplit2 : (∫ x in (-1 / 20 : ℝ)..Real.pi, g x) =
      (∫ x in (-1 / 20 : ℝ)..(1 / 20 : ℝ), g x) + ∫ x in (1 / 20 : ℝ)..Real.pi, g x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1 / 20 : ℝ) (1 / 20 : ℝ))
      (hg_cont.intervalIntegrable (1 / 20 : ℝ) Real.pi)).symm
  have hleft : 0 ≤ ∫ x in (-Real.pi)..(-1 / 20 : ℝ), g x :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => hg_nonneg x)
  have hright : 0 ≤ ∫ x in (1 / 20 : ℝ)..Real.pi, g x :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => hg_nonneg x)
  have hmid : (160 / 9 : ℝ) * ((9 / 4 : ℝ) ^ (200 : ℕ)) ≤
      ∫ x in (-1 / 20 : ℝ)..(1 / 20 : ℝ), g x := by
    let c : ℝ := (9 / 4 : ℝ) ^ (200 : ℕ) * (8 / 9) * 200
    have hc_int : (∫ _ in (-1 / 20 : ℝ)..(1 / 20 : ℝ), c) =
        (160 / 9 : ℝ) * ((9 / 4 : ℝ) ^ (200 : ℕ)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      simp only [c]
      ring
    rw [← hc_int]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable _ _)
      (hg_cont.intervalIntegrable _ _) ?_
    intro x hx
    have hx_abs : x ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
      rw [Set.mem_Icc] at hx
      nlinarith
    have hcos_lb : (799 / 800 : ℝ) ≤ Real.cos x := by
      have h := one_sub_sq_div_two_le_cos x
      linarith
    have hlin_lb : (200 : ℝ) ≤ |402 * Real.cos x - 200| := by
      have h1 : (200 : ℝ) ≤ 402 * Real.cos x - 200 := by linarith
      exact le_trans h1 (le_abs_self _)
    have hbase_lb : (9 / 4 : ℝ) * (1 + (-1 / 1800 : ℝ)) ≤ 5 / 4 + Real.cos x := by
      linarith
    have hbase_pos : (0 : ℝ) ≤ (9 / 4 : ℝ) * (1 + (-1 / 1800 : ℝ)) := by norm_num
    have hpow_lb : (9 / 4 : ℝ) ^ (200 : ℕ) * (8 / 9) ≤ (5 / 4 + Real.cos x) ^ (200 : ℕ) := by
      have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -1 / 1800) 200
      have hb' : (8 / 9 : ℝ) ≤ (1 + (-1 / 1800 : ℝ)) ^ (200 : ℕ) := by
        norm_num at hb
        linarith
      calc (9 / 4 : ℝ) ^ (200 : ℕ) * (8 / 9)
          ≤ (9 / 4 : ℝ) ^ (200 : ℕ) * (1 + (-1 / 1800 : ℝ)) ^ (200 : ℕ) :=
            mul_le_mul_of_nonneg_left hb' (by positivity)
        _ = ((9 / 4 : ℝ) * (1 + (-1 / 1800 : ℝ))) ^ (200 : ℕ) := by rw [mul_pow]
        _ ≤ (5 / 4 + Real.cos x) ^ (200 : ℕ) :=
            pow_le_pow_left₀ hbase_pos hbase_lb 200
    exact mul_le_mul hpow_lb hlin_lb (by norm_num) (by positivity)
  calc (160 / 9 : ℝ) * ((9 / 4 : ℝ) ^ (200 : ℕ))
      ≤ ∫ x in (-1 / 20 : ℝ)..(1 / 20 : ℝ), g x := hmid
    _ ≤ (∫ x in (-Real.pi)..(-1 / 20 : ℝ), g x) +
        ((∫ x in (-1 / 20 : ℝ)..(1 / 20 : ℝ), g x) + ∫ x in (1 / 20 : ℝ)..Real.pi, g x) := by
        linarith
    _ = ∫ x in (-Real.pi)..Real.pi, g x := by rw [← hsplit2, ← hsplit1]

end OMA.P_mo_463169

open OMA.P_mo_463169

theorem OMA.solution : type_of% @OMA.S_mo_463169.main := by
  intro h
  have h1 := h 400 (1 / 2) (by norm_num) (by norm_num) 0
  have h2 := f_pi_div_two_bound
  have h3 := f_zero_bound
  have h4 : (160 / 9 : ℝ) * ((9 / 4 : ℝ) ^ (200 : ℕ)) ≤ 9 * ((9 / 4 : ℝ) ^ (200 : ℕ)) :=
    h3.trans (h1.trans h2)
  have hpos : (0 : ℝ) < (9 / 4 : ℝ) ^ (200 : ℕ) := by positivity
  have h5 : (160 / 9 : ℝ) ≤ 9 := le_of_mul_le_mul_right h4 hpos
  norm_num at h5
