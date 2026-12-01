import OMAStatements.S_mo_111586

open OMA.S_mo_111586 Real Set MeasureTheory Filter Topology

section Helpers

private noncomputable def taylorExpNeg : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, t => taylorExpNeg n t + (-1 : ℝ) ^ n * t ^ n / (n.factorial : ℝ)

private lemma taylorExpNeg_eq_sum (n : ℕ) (t : ℝ) :
    taylorExpNeg n t = ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ k / (k.factorial : ℝ) := by
  induction n with
  | zero => simp [taylorExpNeg]
  | succ n ih =>
    rw [taylorExpNeg, Finset.sum_range_succ, ih]

private lemma taylorExpNeg_zero (n : ℕ) : taylorExpNeg (n + 1) 0 = 1 := by
  induction n with
  | zero => simp [taylorExpNeg]
  | succ n ih =>
    rw [taylorExpNeg, ih]
    simp

private lemma hasDerivAt_taylorExpNeg (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x => taylorExpNeg (n + 1) x) (-taylorExpNeg n t) t := by
  induction n generalizing t with
  | zero =>
    simp only [taylorExpNeg, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, div_one, neg_zero]
    exact hasDerivAt_const t (1 : ℝ)
  | succ n ih =>
    have h1 : HasDerivAt (fun x => taylorExpNeg (n + 1) x) (-taylorExpNeg n t) t := ih t
    have h2 : HasDerivAt (fun x => (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) / ((n + 1).factorial : ℝ))
        ((-1 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * t ^ n) / ((n + 1).factorial : ℝ)) t :=
      ((hasDerivAt_pow (n + 1) t).const_mul _).div_const _
    have hsum := h1.add h2
    have heq : -taylorExpNeg n t +
        (-1 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * t ^ n) / ((n + 1).factorial : ℝ) =
        -taylorExpNeg (n + 1) t := by
      simp only [taylorExpNeg]
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac]
      have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      rw [pow_succ]
      ring
    rw [heq] at hsum
    exact hsum

private lemma taylorExpNeg_bounds :
    ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t →
      taylorExpNeg (2 * m) t ≤ Real.exp (-t) ∧ Real.exp (-t) ≤ taylorExpNeg (2 * m + 1) t := by
  intro m
  induction m with
  | zero =>
    intro t ht
    refine ⟨?_, ?_⟩
    · simp only [taylorExpNeg]
      exact (Real.exp_pos _).le
    · simp only [zero_add, taylorExpNeg, pow_zero, Nat.factorial_zero, Nat.cast_one,
        mul_one, div_one]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  | succ m ih =>
    have h_even : ∀ t : ℝ, 0 ≤ t → taylorExpNeg (2 * (m + 1)) t ≤ Real.exp (-t) := by
      intro t ht
      let g : ℝ → ℝ := fun x => taylorExpNeg (2 * m + 1 + 1) x - Real.exp (-x)
      have hg_anti : AntitoneOn g (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ => ((hasDerivAt_taylorExpNeg (2 * m + 1) x).continuousAt.sub
            (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt)
          (fun x _ => ((hasDerivAt_taylorExpNeg (2 * m + 1) x).sub
            ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).differentiableAt.differentiableWithinAt)
          fun x hx => ?_
        have hderiv : HasDerivAt g (-taylorExpNeg (2 * m + 1) x + Real.exp (-x)) x := by
          have h0 := (hasDerivAt_taylorExpNeg (2 * m + 1) x).sub
            ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
          exact h0.congr_deriv (by ring)
        rw [hderiv.deriv]
        have hx0 : 0 ≤ x := interior_subset hx
        linarith [(ih x hx0).2]
      have hg0 : g 0 = 0 := by
        simp [g, taylorExpNeg_zero (2 * m + 1)]
      have hle := hg_anti (Set.mem_Ici.mpr le_rfl) ht ht
      rw [hg0] at hle
      dsimp only [g] at hle
      have h_eq : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
      rw [h_eq]
      linarith
    intro t ht
    refine ⟨h_even t ht, ?_⟩
    let h : ℝ → ℝ := fun x => Real.exp (-x) - taylorExpNeg (2 * (m + 1) + 1) x
    have hh_anti : AntitoneOn h (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun x _ => ((Real.continuous_exp.comp continuous_neg).continuousAt.sub
          (hasDerivAt_taylorExpNeg (2 * (m + 1)) x).continuousAt).continuousWithinAt)
        (fun x _ => (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).sub
          (hasDerivAt_taylorExpNeg (2 * (m + 1)) x)).differentiableAt.differentiableWithinAt)
        fun x hx => ?_
      have hderiv : HasDerivAt h (-(Real.exp (-x)) + taylorExpNeg (2 * (m + 1)) x) x := by
        have h0 := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).sub
          (hasDerivAt_taylorExpNeg (2 * (m + 1)) x)
        exact h0.congr_deriv (by ring)
      rw [hderiv.deriv]
      have hx0 : 0 ≤ x := interior_subset hx
      linarith [h_even x hx0]
    have hh0 : h 0 = 0 := by
      simp [h, taylorExpNeg_zero (2 * (m + 1))]
    have hle := hh_anti (Set.mem_Ici.mpr le_rfl) ht ht
    rw [hh0] at hle
    dsimp only [h] at hle
    linarith

private lemma sqrt_pi_bounds :
    (17724 / 10000 : ℝ) < Real.sqrt Real.pi ∧ Real.sqrt Real.pi < (17725 / 10000 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d4]
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d4]

private lemma continuous_taylorExpNeg (n : ℕ) : Continuous (taylorExpNeg n) := by
  have h : taylorExpNeg n = fun x => ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ k / (k.factorial : ℝ) :=
    funext (taylorExpNeg_eq_sum n)
  rw [h]
  fun_prop

private lemma taylor_int_eq (n : ℕ) :
    ∫ t in (0 : ℝ)..1, taylorExpNeg n (t ^ 2) =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 1)) := by
  simp_rw [taylorExpNeg_eq_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hfun : (fun t : ℝ => (-1 : ℝ) ^ k * (t ^ 2) ^ k / (k.factorial : ℝ)) =
        fun t : ℝ => ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * t ^ (2 * k) := by
      ext t
      rw [← pow_mul]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
  · intro k _
    exact (Continuous.intervalIntegrable (by fun_prop) 0 1)

private lemma erf_one_bounds : (842 / 1000 : ℝ) < erf 1 ∧ erf 1 < (843 / 1000 : ℝ) := by
  have hI_lo : (∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 1))) ≤
      ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) := by
    rw [← taylor_int_eq 6]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((continuous_taylorExpNeg 6).comp (continuous_pow 2)).intervalIntegrable 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t _ => ?_
    exact (taylorExpNeg_bounds 3 (t ^ 2) (sq_nonneg t)).1
  have hI_hi : (∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2)) ≤
      ∑ k ∈ Finset.range 7, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 1)) := by
    rw [← taylor_int_eq 7]
    refine intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (((continuous_taylorExpNeg 7).comp (continuous_pow 2)).intervalIntegrable 0 1) fun t _ => ?_
    exact (taylorExpNeg_bounds 3 (t ^ 2) (sq_nonneg t)).2
  have hnum_lo : (7467 / 10000 : ℝ) <
      ∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 1)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hnum_hi : (∑ k ∈ Finset.range 7, (-1 : ℝ) ^ k / ((k.factorial : ℝ) * (2 * k + 1))) <
      (7469 / 10000 : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hI1_lo : (7467 / 10000 : ℝ) < ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) := hnum_lo.trans_le hI_lo
  have hI1_hi : (∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2)) < (7469 / 10000 : ℝ) := hI_hi.trans_lt hnum_hi
  obtain ⟨hpi_lo, hpi_hi⟩ := sqrt_pi_bounds
  have hpi_pos : 0 < Real.sqrt Real.pi := by linarith
  refine ⟨?_, ?_⟩
  · unfold erf
    rw [div_mul_eq_mul_div, lt_div_iff₀ hpi_pos]
    nlinarith
  · unfold erf
    calc
      2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2)
          = (2 * ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2)) / Real.sqrt Real.pi := by ring
      _ < (2 * (7469 / 10000 : ℝ)) / (17724 / 10000 : ℝ) := by gcongr
      _ < 843 / 1000 := by norm_num

private lemma erf_eq_one_sub {x : ℝ} (hx : 0 ≤ x) :
    erf x = 1 - 2 / Real.sqrt Real.pi * ∫ t in Ioi x, Real.exp (-t ^ 2) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn
  have hgauss : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  have hunion : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Set.Ioc_union_Ioi_eq_Ioi hx).symm
  have hsplit : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) =
      (∫ t in Ioc 0 x, Real.exp (-t ^ 2)) + ∫ t in Ioi x, Real.exp (-t ^ 2) := by
    rw [hunion]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set (Set.Ioc_subset_Ioi_self)) (hint.mono_set (Set.Ioi_subset_Ioi hx))
  rw [← intervalIntegral.integral_of_le hx, hgauss] at hsplit
  have hmul := congrArg (2 / Real.sqrt Real.pi * ·) hsplit
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (lt_trans (by norm_num) sqrt_pi_bounds.1).ne'
  have h1 : 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = 1 := by field_simp [hsqrt_ne]
  rw [h1, mul_add] at hmul
  unfold erf
  linarith

private lemma erf_le_one {x : ℝ} (hx : 0 ≤ x) : erf x ≤ 1 := by
  rw [erf_eq_one_sub hx]
  have hnonneg : 0 ≤ ∫ t in Ioi x, Real.exp (-t ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => (Real.exp_pos _).le
  have hpos : 0 < 2 / Real.sqrt Real.pi := div_pos two_pos (lt_trans (by norm_num) sqrt_pi_bounds.1)
  nlinarith

private lemma erf_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : erf x ≤ erf y := by
  unfold erf
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
  exact intervalIntegral.integral_mono_interval le_rfl hx hxy
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    (Continuous.intervalIntegrable (by fun_prop) 0 y)

private lemma one_sub_erf_le {x : ℝ} (hx : 0 < x) :
    1 - erf x ≤ Real.exp (-x ^ 2) / (x * Real.sqrt Real.pi) := by
  rw [erf_eq_one_sub hx.le]
  have hint_x : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2)) (Ioi x) := by
    simpa using (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn
  have htend : Tendsto (fun b : ℝ => ∫ t in x..b, Real.exp (-t ^ 2)) atTop
      (𝓝 (∫ t in Ioi x, Real.exp (-t ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi x hint_x tendsto_id
  have hbd : ∀ᶠ b in atTop, ∫ t in x..b, Real.exp (-t ^ 2) ≤ Real.exp (-x ^ 2) / (2 * x) := by
    refine eventually_atTop.mpr ⟨x, fun b hb => ?_⟩
    have h_ftc : ∫ t in x..b, 2 * t * Real.exp (-t ^ 2) = Real.exp (-x ^ 2) - Real.exp (-b ^ 2) := by
      have hd : ∀ t ∈ Set.uIcc x b, HasDerivAt (fun s => -Real.exp (-s ^ 2))
          (2 * t * Real.exp (-t ^ 2)) t := by
        intro t _
        have h2 := ((Real.hasDerivAt_exp (-t ^ 2)).comp t (hasDerivAt_pow 2 t).neg).neg
        exact h2.congr_deriv (by norm_num; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) x b)]
      ring
    have hmono : ∫ t in x..b, Real.exp (-t ^ 2) ≤
        ∫ t in x..b, (1 / (2 * x)) * (2 * t * Real.exp (-t ^ 2)) := by
      refine intervalIntegral.integral_mono_on hb
        (Continuous.intervalIntegrable (by fun_prop) x b)
        (Continuous.intervalIntegrable (by fun_prop) x b) fun t ht => ?_
      have hxt : x ≤ t := ht.1
      have h1 : 1 ≤ t / x := (one_le_div hx).mpr hxt
      calc
        Real.exp (-t ^ 2) = 1 * Real.exp (-t ^ 2) := (one_mul _).symm
        _ ≤ (t / x) * Real.exp (-t ^ 2) := by gcongr
        _ = (1 / (2 * x)) * (2 * t * Real.exp (-t ^ 2)) := by
            field_simp [hx.ne']
    rw [intervalIntegral.integral_const_mul, h_ftc] at hmono
    calc
      ∫ t in x..b, Real.exp (-t ^ 2)
          ≤ (1 / (2 * x)) * (Real.exp (-x ^ 2) - Real.exp (-b ^ 2)) := hmono
      _ ≤ (1 / (2 * x)) * Real.exp (-x ^ 2) := by
          gcongr
          linarith [Real.exp_pos (-b ^ 2)]
      _ = Real.exp (-x ^ 2) / (2 * x) := by ring
  have hint_le : ∫ t in Ioi x, Real.exp (-t ^ 2) ≤ Real.exp (-x ^ 2) / (2 * x) :=
    le_of_tendsto htend hbd
  have hpi_pos : 0 < Real.sqrt Real.pi := lt_trans (by norm_num) sqrt_pi_bounds.1
  calc
    1 - (1 - 2 / Real.sqrt Real.pi * ∫ t in Ioi x, Real.exp (-t ^ 2))
        = 2 / Real.sqrt Real.pi * ∫ t in Ioi x, Real.exp (-t ^ 2) := by ring
    _ ≤ 2 / Real.sqrt Real.pi * (Real.exp (-x ^ 2) / (2 * x)) := by
        gcongr
    _ = Real.exp (-x ^ 2) / (x * Real.sqrt Real.pi) := by
        field_simp [hx.ne', hpi_pos.ne']

private lemma weierstrass_prod (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have has : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i s)
    have hih := ih has
    have hprod_nonneg : 0 ≤ ∏ j ∈ s, (1 - a j) :=
      Finset.prod_nonneg fun j hj => sub_nonneg.mpr (has j hj).2
    have hsum_nonneg : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg fun j hj => (has j hj).1
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    nlinarith [hai.1, hai.2, hih, hprod_nonneg, hsum_nonneg]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_111586.main := by
  have he_gt : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpi_lo : (17724 / 10000 : ℝ) < Real.sqrt Real.pi := sqrt_pi_bounds.1
  let δ : ℕ → ℝ := fun n => Real.exp (-((n : ℝ) + 1) ^ 2) / (((n : ℝ) + 1) * Real.sqrt Real.pi)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n => by
    have hpi : 0 < Real.sqrt Real.pi := by linarith
    positivity
  have herf_pos : ∀ n : ℕ, 0 < erf ((n : ℝ) + 1) := fun n => by
    have h1 := erf_one_bounds.1
    have hmono := erf_mono zero_le_one (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
    linarith
  have herf_le1 : ∀ n : ℕ, erf ((n : ℝ) + 1) ≤ 1 := fun n => erf_le_one (by positivity)
  have h_one_sub : ∀ n : ℕ, 1 - erf ((n : ℝ) + 1) ≤ δ n := fun n =>
    one_sub_erf_le (by positivity)
  have hδ_geom : ∀ m : ℕ, δ (m + 1) ≤ (1 / 187 : ℝ) * (1 / 140 : ℝ) ^ m := by
    intro m
    have hexp_inv : Real.exp (-1 : ℝ) < 10 / 27 := by
      rw [Real.exp_neg]
      exact (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by linarith)
    have h4 : Real.exp (-4 : ℝ) < 1 / 53 := by
      rw [show (-4 : ℝ) = ((4 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
      calc
        (Real.exp (-1)) ^ 4 < (10 / 27 : ℝ) ^ 4 := pow_lt_pow_left₀ hexp_inv (Real.exp_pos _).le (by norm_num)
        _ < 1 / 53 := by norm_num
    have h5 : Real.exp (-5 : ℝ) < 1 / 140 := by
      rw [show (-5 : ℝ) = ((5 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
      calc
        (Real.exp (-1)) ^ 5 < (10 / 27 : ℝ) ^ 5 := pow_lt_pow_left₀ hexp_inv (Real.exp_pos _).le (by norm_num)
        _ < 1 / 140 := by norm_num
    have hsq : (4 : ℝ) + 5 * (m : ℝ) ≤ ((m : ℝ) + 2) ^ 2 := by
      cases m with
      | zero => norm_num
      | succ k =>
        push_cast
        nlinarith
    have hexp_sq : Real.exp (-(((m : ℝ) + 1 + 1) ^ 2)) ≤ (1 / 53 : ℝ) * (1 / 140 : ℝ) ^ m := by
      calc
        Real.exp (-(((m : ℝ) + 1 + 1) ^ 2)) = Real.exp (-(((m : ℝ) + 2) ^ 2)) := by ring_nf
        _ ≤ Real.exp (-(4 + 5 * (m : ℝ))) := by gcongr
        _ = Real.exp (-4) * (Real.exp (-5)) ^ m := by
            rw [show -(4 + 5 * (m : ℝ)) = (-4 : ℝ) + ((m : ℕ) : ℝ) * (-5) by ring,
              Real.exp_add, Real.exp_nat_mul]
        _ ≤ (1 / 53 : ℝ) * (1 / 140 : ℝ) ^ m := by
            gcongr
    have hden : (354 / 100 : ℝ) ≤ (((m : ℝ) + 1 + 1) * Real.sqrt Real.pi) := by
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    calc
      δ (m + 1) = Real.exp (-(((m : ℝ) + 1 + 1) ^ 2)) / (((m : ℝ) + 1 + 1) * Real.sqrt Real.pi) := by
          simp [δ, Nat.cast_add]
      _ ≤ ((1 / 53 : ℝ) * (1 / 140 : ℝ) ^ m) / (354 / 100 : ℝ) := by
          gcongr
      _ ≤ (1 / 187 : ℝ) * (1 / 140 : ℝ) ^ m := by
          have hpow : 0 ≤ (1 / 140 : ℝ) ^ m := by positivity
          nlinarith
  have hsum_tail : Summable (fun m : ℕ => δ (m + 1)) := by
    refine Summable.of_nonneg_of_le (fun m => (hδ_pos (m + 1)).le) hδ_geom ?_
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have htail_val : ∑' m : ℕ, δ (m + 1) ≤ (1 / 185 : ℝ) := by
    have hle : ∑' m : ℕ, δ (m + 1) ≤ ∑' m : ℕ, (1 / 187 : ℝ) * (1 / 140 : ℝ) ^ m :=
      hsum_tail.tsum_le_tsum hδ_geom ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    linarith
  have hlog_summable : Summable (fun n : ℕ => -Real.log (erf ((n : ℝ) + 1))) := by
    have h_erf2 : ∀ m : ℕ, (99 / 100 : ℝ) ≤ erf ((m + 1 : ℕ) + 1 : ℝ) := by
      intro m
      have h1 := h_one_sub (m + 1)
      have h2 := hδ_geom m
      have h3 : (1 / 187 : ℝ) * (1 / 140 : ℝ) ^ m ≤ 1 / 187 := by
        have : (1 / 140 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      simp only [Nat.cast_add, Nat.cast_one] at h1 ⊢
      linarith
    have h_log_bd : ∀ m : ℕ, -Real.log (erf ((m + 1 : ℕ) + 1 : ℝ)) ≤ 2 * δ (m + 1) := by
      intro m
      have hp : 0 < erf ((m + 1 : ℕ) + 1 : ℝ) := herf_pos (m + 1)
      have h99 := h_erf2 m
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
      rw [Real.log_inv] at hlog
      have hdiff : (erf ((m + 1 : ℕ) + 1 : ℝ))⁻¹ - 1 =
          (1 - erf ((m + 1 : ℕ) + 1 : ℝ)) / erf ((m + 1 : ℕ) + 1 : ℝ) := by
        field_simp [hp.ne']
      rw [hdiff] at hlog
      have hle2 : (1 - erf ((m + 1 : ℕ) + 1 : ℝ)) / erf ((m + 1 : ℕ) + 1 : ℝ) ≤
          (1 - erf ((m + 1 : ℕ) + 1 : ℝ)) / (99 / 100 : ℝ) := by
        gcongr
        linarith [herf_le1 (m + 1)]
      have h1s : 1 - erf ((m + 1 : ℕ) + 1 : ℝ) ≤ δ (m + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using h_one_sub (m + 1)
      have hδnn := (hδ_pos (m + 1)).le
      have hdiv_le : (1 - erf ((m + 1 : ℕ) + 1 : ℝ)) / (99 / 100 : ℝ) ≤ 2 * δ (m + 1) := by
        linarith
      linarith
    have h_tail_log : Summable (fun m : ℕ => -Real.log (erf (((m + 1 : ℕ) : ℝ) + 1))) :=
      Summable.of_nonneg_of_le
        (fun m => neg_nonneg.mpr (Real.log_nonpos (herf_pos (m + 1)).le (herf_le1 (m + 1))))
        h_log_bd (hsum_tail.mul_left 2)
    exact (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using h_tail_log)
  have hlog_sum : Summable (fun n : ℕ => Real.log (erf ((n : ℝ) + 1))) := by
    simpa using hlog_summable.neg
  obtain ⟨L, hL⟩ := hlog_sum
  have hprod : HasProd (fun n : ℕ => erf ((n : ℝ) + 1)) (Real.exp L) := by
    have h1 : Tendsto (fun s : Finset ℕ => Real.exp (∑ i ∈ s, Real.log (erf ((i : ℝ) + 1))))
        atTop (𝓝 (Real.exp L)) :=
      Real.continuous_exp.continuousAt.tendsto.comp hL
    refine h1.congr fun s => ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => Real.exp_log (herf_pos i)
  have hmulti : Multipliable (fun n : ℕ => erf ((n : ℝ) + 1)) := ⟨Real.exp L, hprod⟩
  have htprod : (∏' n : ℕ, erf ((n : ℝ) + 1)) = Real.exp L := hprod.tprod_eq
  refine ⟨hmulti, ?_, ?_⟩
  · rw [htprod]
    have hbd_lo : ∀ᶠ s : Finset ℕ in atTop, erf 1 * (1 - (1 / 185 : ℝ)) ≤
        ∏ i ∈ s, erf ((i : ℝ) + 1) := by
      refine eventually_atTop.mpr ⟨{0}, fun s hs => ?_⟩
      have h0 : (0 : ℕ) ∈ s := hs (Finset.mem_singleton_self 0)
      rw [← Finset.mul_prod_erase s _ h0]
      simp only [Nat.cast_zero, zero_add]
      have hweier : 1 - ∑ i ∈ s.erase 0, (1 - erf ((i : ℝ) + 1)) ≤
          ∏ i ∈ s.erase 0, erf ((i : ℝ) + 1) := by
        have h_eq : ∏ i ∈ s.erase 0, erf ((i : ℝ) + 1) =
            ∏ i ∈ s.erase 0, (1 - (1 - erf ((i : ℝ) + 1))) := by
          refine Finset.prod_congr rfl fun i _ => by ring
        rw [h_eq]
        exact weierstrass_prod (s.erase 0) (fun i => 1 - erf ((i : ℝ) + 1)) fun i _ =>
          ⟨sub_nonneg.mpr (herf_le1 i), by linarith [herf_pos i]⟩
      have hsum_er : ∑ i ∈ s.erase 0, (1 - erf ((i : ℝ) + 1)) ≤ ∑' m : ℕ, δ (m + 1) := by
        let t : Finset ℕ := (s.erase 0).image (fun i => i - 1)
        have hsub : ∑ i ∈ s.erase 0, (1 - erf ((i : ℝ) + 1)) ≤ ∑ i ∈ s.erase 0, δ i :=
          Finset.sum_le_sum fun i _ => h_one_sub i
        have himg : ∑ i ∈ s.erase 0, δ i = ∑ m ∈ t, δ (m + 1) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
          · intro i hi j hj hij
            have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
            have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
            dsimp only at hij
            omega
        rw [himg] at hsub
        exact hsub.trans (hsum_tail.sum_le_tsum t fun m _ => (hδ_pos (m + 1)).le)
      have hfactor : 1 - (1 / 185 : ℝ) ≤ ∏ i ∈ s.erase 0, erf ((i : ℝ) + 1) := by
        linarith
      exact mul_le_mul_of_nonneg_left hfactor (erf_one_bounds.1.le.trans' (by norm_num))
    have hle_exp : erf 1 * (1 - (1 / 185 : ℝ)) ≤ Real.exp L :=
      ge_of_tendsto hprod hbd_lo
    have h_erf1_lo := erf_one_bounds.1
    linarith
  · rw [htprod]
    have hbd_hi : ∀ᶠ s : Finset ℕ in atTop, ∏ i ∈ s, erf ((i : ℝ) + 1) ≤ erf 1 := by
      refine eventually_atTop.mpr ⟨{0}, fun s hs => ?_⟩
      have h0 : (0 : ℕ) ∈ s := hs (Finset.mem_singleton_self 0)
      rw [← Finset.mul_prod_erase s _ h0]
      simp only [Nat.cast_zero, zero_add]
      have hprod1 : ∏ i ∈ s.erase 0, erf ((i : ℝ) + 1) ≤ 1 :=
        Finset.prod_le_one (fun i _ => (herf_pos i).le) (fun i _ => herf_le1 i)
      exact mul_le_of_le_one_right (erf_one_bounds.1.le.trans' (by norm_num)) hprod1
    have hle_exp : Real.exp L ≤ erf 1 := le_of_tendsto hprod hbd_hi
    linarith [erf_one_bounds.2]
