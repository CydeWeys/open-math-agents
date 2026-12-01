import OMAStatements.S_mo_38790

open OMA.S_mo_38790

private lemma coeff_abs_le_one (k : ℕ) : ∀ n : ℤ, |coeff k n| ≤ 1 := by
  induction k with
  | zero =>
    intro n
    simp only [coeff]
    split_ifs <;> norm_num
  | succ k ih =>
    intro n
    simp only [coeff]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hden : (0 : ℝ) < 2 * ((k : ℝ) + 1 + (n : ℝ) ^ 2) := by positivity
    have hle_den : 2 * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1 + (n : ℝ) ^ 2) := by
      nlinarith [sq_nonneg (n : ℝ)]
    have h1 := ih (n + 1)
    have h2 := ih (n - 1)
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    have hnum : |((k : ℝ) + 1) * (coeff k (n + 1) + coeff k (n - 1))| ≤ 2 * ((k : ℝ) + 1) := by
      rw [abs_mul, abs_of_pos hk]
      have hsum : |coeff k (n + 1) + coeff k (n - 1)| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      nlinarith
    exact hnum.trans hle_den

private lemma coeff_neg (k : ℕ) : ∀ n : ℤ, coeff k (-n) = coeff k n := by
  induction k with
  | zero =>
    intro n
    simp [coeff]
  | succ k ih =>
    intro n
    simp only [coeff]
    have h1 : -n + 1 = -(n - 1) := by ring
    have h2 : -n - 1 = -(n + 1) := by ring
    rw [h1, h2, ih (n - 1), ih (n + 1)]
    push_cast
    ring

private lemma summable_term (n : ℤ) (t : ℝ) :
    Summable (fun k => term (coeff · n) k t) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) fun k => ?_
  simp only [term, Real.norm_eq_abs, abs_mul, abs_div, abs_pow]
  have hfac : |(k.factorial : ℝ)| = (k.factorial : ℝ) := abs_of_nonneg (by positivity)
  rw [hfac]
  have hc := coeff_abs_le_one k n
  have hpow : 0 ≤ |t| ^ k := by positivity
  calc |coeff k n| / (k.factorial : ℝ) * |t| ^ k
      ≤ 1 / (k.factorial : ℝ) * |t| ^ k := by gcongr
    _ = |t| ^ k / (k.factorial : ℝ) := by ring

private lemma solution_analytic (n : ℤ) (t : ℝ) :
    AnalyticAt ℝ (solution n) t := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ (fun k => coeff k n / (k.factorial : ℝ))
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r => ?_
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (Real.summable_pow_div_factorial (r : ℝ))
    rw [FormalMultilinearSeries.ofScalars_norm]
    simp only [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ k.factorial)]
    have hc := coeff_abs_le_one k n
    have hr : 0 ≤ (r : ℝ) ^ k := by positivity
    calc |coeff k n| / (k.factorial : ℝ) * (r : ℝ) ^ k
        ≤ 1 / (k.factorial : ℝ) * (r : ℝ) ^ k := by gcongr
      _ = (r : ℝ) ^ k / (k.factorial : ℝ) := by ring
  have hp : HasFPowerSeriesOnBall p.sum p 0 ⊤ :=
    hrad ▸ p.hasFPowerSeriesOnBall (by simp [hrad])
  have hsum_eq : p.sum = OMA.S_mo_38790.solution n := by
    ext y
    change FormalMultilinearSeries.ofScalarsSum (fun k => coeff k n / (k.factorial : ℝ)) y =
      OMA.S_mo_38790.solution n y
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp [OMA.S_mo_38790.solution, term, smul_eq_mul]
  rw [← hsum_eq]
  exact hp.analyticAt_of_mem (by simp)

private lemma hasDerivAt_solution (n : ℤ) (t : ℝ) :
    HasDerivAt (solution n) (∑' k : ℕ, coeff (k + 1) n / (k.factorial : ℝ) * t ^ k) t := by
  let R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  let g : ℕ → ℝ → ℝ := fun k y => term (coeff · n) k y
  let g' : ℕ → ℝ → ℝ := fun k y =>
    if k = 0 then 0 else coeff k n / ((k - 1).factorial : ℝ) * y ^ (k - 1)
  let u : ℕ → ℝ := fun k => if k = 0 then 0 else R ^ (k - 1) / ((k - 1).factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using Real.summable_pow_div_factorial R
  have hg : ∀ k y, y ∈ Metric.ball (0 : ℝ) R → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    cases k with
    | zero =>
      simp only [g, g', term, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, ↓reduceIte]
      exact hasDerivAt_const y _
    | succ k =>
      simp only [g, g', term, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hpow : HasDerivAt (fun z : ℝ => z ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * y ^ k) y :=
        hasDerivAt_pow (k + 1) y
      have hmul := hpow.const_mul (coeff (k + 1) n / ((k + 1).factorial : ℝ))
      have hder_eq : coeff (k + 1) n / ((k + 1).factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * y ^ k) =
          coeff (k + 1) n / (k.factorial : ℝ) * y ^ k := by
        have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        rw [hfac]
        push_cast
        field_simp [hk1]
      rwa [← hder_eq]
  have hg' : ∀ k y, y ∈ Metric.ball (0 : ℝ) R → ‖g' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_div, abs_pow]
      have hyR : |y| ≤ R := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
        exact hy.le
      have hfac : |(k.factorial : ℝ)| = (k.factorial : ℝ) := abs_of_nonneg (by positivity)
      rw [hfac]
      have hc := coeff_abs_le_one (k + 1) n
      calc |coeff (k + 1) n| / (k.factorial : ℝ) * |y| ^ k
          ≤ 1 / (k.factorial : ℝ) * R ^ k := by
            gcongr
        _ = R ^ k / (k.factorial : ℝ) := by ring
  have hmain := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected hg hg' (Metric.mem_ball_self hR)
    (summable_term n 0) (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have hsum_g' : Summable (fun k => g' k t) :=
    Summable.of_norm_bounded hu fun k => hg' k t (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have heq_deriv : (∑' k : ℕ, g' k t) = ∑' k : ℕ, coeff (k + 1) n / (k.factorial : ℝ) * t ^ k := by
    rw [hsum_g'.tsum_eq_zero_add]
    simp [g']
  rwa [heq_deriv] at hmain

theorem OMA.solution : type_of% @OMA.S_mo_38790.main := by
  refine ⟨OMA.S_mo_38790.solution, fun n => ⟨?_, fun t _ht => ⟨summable_term n t |>.hasSum, solution_analytic n t, ?_, ?_⟩⟩⟩
  · have hz : (fun k => term (coeff · n) k 0) = fun k => if k = 0 then coeff 0 n else 0 := by
      ext k
      cases k with
      | zero => simp [term]
      | succ k => simp [term]
    simp only [OMA.S_mo_38790.solution, hz, tsum_ite_eq, coeff]
  · simp only [OMA.S_mo_38790.solution, term]
    refine tsum_congr fun k => ?_
    rw [coeff_neg]
  · have hd := (hasDerivAt_solution n t).deriv
    rw [hd]
    have hs_n := summable_term n t
    have hs_d : Summable (fun k : ℕ => coeff (k + 1) n / (k.factorial : ℝ) * t ^ k) := by
      refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) fun k => ?_
      simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ k.factorial)]
      have hc := coeff_abs_le_one (k + 1) n
      have hpow : 0 ≤ |t| ^ k := by positivity
      calc |coeff (k + 1) n| / (k.factorial : ℝ) * |t| ^ k
          ≤ 1 / (k.factorial : ℝ) * |t| ^ k := by gcongr
        _ = |t| ^ k / (k.factorial : ℝ) := by ring
    have hs_n1 := summable_term (n + 1) t
    have hs_n_1 := summable_term (n - 1) t
    have hlhs1 : (n : ℝ) ^ 2 * OMA.S_mo_38790.solution n t =
        ∑' k : ℕ, (n : ℝ) ^ 2 * term (coeff · n) (k + 1) t := by
      rw [OMA.S_mo_38790.solution, hs_n.tsum_eq_zero_add, tsum_mul_left, mul_add]
      have hz : (n : ℝ) ^ 2 * term (coeff · n) 0 t = 0 := by
        simp only [term, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, coeff]
        split_ifs with hn
        · simp [hn]
        · ring
      rw [hz, zero_add]
    have hlhs2 : t * (∑' k : ℕ, coeff (k + 1) n / (k.factorial : ℝ) * t ^ k) =
        ∑' k : ℕ, t * (coeff (k + 1) n / (k.factorial : ℝ) * t ^ k) := by
      rw [← tsum_mul_left]
    have hrhs : t / 2 * (OMA.S_mo_38790.solution (n + 1) t + OMA.S_mo_38790.solution (n - 1) t) =
        ∑' k : ℕ, t / 2 * (term (coeff · (n + 1)) k t + term (coeff · (n - 1)) k t) := by
      rw [OMA.S_mo_38790.solution, OMA.S_mo_38790.solution, ← hs_n1.tsum_add hs_n_1, ← tsum_mul_left]
    have hs_n_succ : Summable (fun k : ℕ => (n : ℝ) ^ 2 * term (coeff · n) (k + 1) t) :=
      (hs_n.comp_injective Nat.succ_injective).mul_left ((n : ℝ) ^ 2)
    rw [hlhs1, hlhs2, hrhs, ← hs_n_succ.tsum_add (hs_d.mul_left t)]
    refine tsum_congr fun k => ?_
    simp only [term, coeff]
    have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    have hden : 2 * ((k : ℝ) + 1 + (n : ℝ) ^ 2) ≠ 0 := by positivity
    rw [hfac, pow_succ']
    field_simp [hk1, hkf, hden]
    ring
