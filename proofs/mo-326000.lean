import OMAStatements.S_mo_326000

namespace MO326000

open OMA.S_mo_326000 Polynomial MeasureTheory

private lemma denom_pos (j : ℕ) : 0 < (ascPochhammer ℝ j).eval (1 / 2 : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval]
    positivity

private lemma amp_zero (σ : ℝ) (k : ℕ) : amplitude σ k 0 = 1 := by
  simp [amplitude]

private lemma amp_of_gt (σ : ℝ) (k j : ℕ) (hj : k < j) : amplitude σ k j = 0 := by
  simp [amplitude, Nat.choose_eq_zero_of_lt hj]

private lemma amp_succ (σ : ℝ) (k j : ℕ) :
    ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)) * amplitude σ k (j + 1) =
      -(2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1) - 2 * (j : ℝ) * (2 * (j : ℝ) - 1) -
        4 * (j : ℝ) * (σ + 1)) * amplitude σ k j := by
  rcases lt_trichotomy j k with hj | rfl | hj
  · have hchoose : (k.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (k.choose j : ℝ) * ((k : ℝ) - (j : ℝ)) := by
      have hnat := Nat.choose_succ_right_eq k j
      have hcast : (k.choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          (k.choose j : ℝ) * ((k - j : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_succ, Nat.cast_sub hj.le] at hcast
      exact hcast
    have hq_ne : (ascPochhammer ℝ j).eval (1 / 2 : ℝ) ≠ 0 := (denom_pos j).ne'
    have hq_succ : (ascPochhammer ℝ (j + 1)).eval (1 / 2 : ℝ) =
        (ascPochhammer ℝ j).eval (1 / 2 : ℝ) * (1 / 2 + (j : ℝ)) :=
      ascPochhammer_succ_eval j (1 / 2)
    have hp_succ : (ascPochhammer ℝ (j + 1)).eval ((k : ℝ) + σ + 1 / 2) =
        (ascPochhammer ℝ j).eval ((k : ℝ) + σ + 1 / 2) * ((k : ℝ) + σ + 1 / 2 + (j : ℝ)) :=
      ascPochhammer_succ_eval j ((k : ℝ) + σ + 1 / 2)
    have hj_half : (1 / 2 : ℝ) + (j : ℝ) ≠ 0 := by positivity
    have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
    have hchoose' : (k.choose (j + 1) : ℝ) =
        (k.choose j : ℝ) * ((k : ℝ) - (j : ℝ)) / ((j : ℝ) + 1) :=
      eq_div_of_mul_eq hj1_ne hchoose
    simp only [amplitude]
    rw [hq_succ, hp_succ, pow_succ, hchoose']
    field_simp [hq_ne, hj_half, hj1_ne]
    ring
  · rw [amp_of_gt σ j (j + 1) (Nat.lt_succ_self j)]
    ring
  · rw [amp_of_gt σ k (j + 1) (Nat.lt_succ_of_lt hj), amp_of_gt σ k j hj]
    ring

private lemma phi_eval_zero (σ : ℝ) (k : ℕ) : (phi σ k).eval 0 = 1 := by
  simp only [phi, eval_finsetSum, eval_monomial]
  rw [Finset.sum_eq_single 0]
  · simp [amp_zero]
  · intro j _ hj0
    have hpow : (0 : ℝ) ^ (2 * j) = 0 := zero_pow (by omega)
    simp [hpow]
  · intro h0
    exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos k)))

private lemma phi_deriv_eval_zero (σ : ℝ) (k : ℕ) : (phi σ k).derivative.eval 0 = 0 := by
  simp only [phi, derivative_sum, derivative_monomial, eval_finsetSum, eval_monomial]
  refine Finset.sum_eq_zero fun j _ => ?_
  cases j with
  | zero => simp
  | succ j =>
    have hpow : (0 : ℝ) ^ (2 * (j + 1) - 1) = 0 := zero_pow (by omega)
    simp [hpow]

private lemma phi_ode (σ : ℝ) (k : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (phi σ k).derivative.derivative.eval x -
      2 * (σ + 1) * x * (phi σ k).derivative.eval x +
      2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1) * (phi σ k).eval x = 0 := by
  have heval : (phi σ k).eval x =
      ∑ j ∈ Finset.range (k + 1), amplitude σ k j * x ^ (2 * j) := by
    simp [phi, eval_finsetSum, eval_monomial]
  have hderiv : x * (phi σ k).derivative.eval x =
      ∑ j ∈ Finset.range (k + 1), (2 * (j : ℝ)) * amplitude σ k j * x ^ (2 * j) := by
    simp only [phi, derivative_sum, derivative_monomial, eval_finsetSum, eval_monomial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases j with
    | zero => simp
    | succ j =>
      have hpow : x * x ^ (2 * (j + 1) - 1) = x ^ (2 * (j + 1)) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      push_cast
      calc x * (amplitude σ k (j + 1) * (2 * ((j : ℝ) + 1)) * x ^ (2 * (j + 1) - 1))
          = 2 * ((j : ℝ) + 1) * amplitude σ k (j + 1) * (x * x ^ (2 * (j + 1) - 1)) := by ring
        _ = 2 * ((j : ℝ) + 1) * amplitude σ k (j + 1) * x ^ (2 * (j + 1)) := by rw [hpow]
  have hx2d2 : x ^ 2 * (phi σ k).derivative.derivative.eval x =
      ∑ j ∈ Finset.range (k + 1),
        (2 * (j : ℝ)) * (2 * (j : ℝ) - 1) * amplitude σ k j * x ^ (2 * j) := by
    simp only [phi, derivative_sum, derivative_monomial, eval_finsetSum, eval_monomial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases j with
    | zero => simp
    | succ j =>
      have hpow : x ^ 2 * x ^ (2 * (j + 1) - 1 - 1) = x ^ (2 * (j + 1)) := by
        rw [← pow_add]
        congr 1
        omega
      push_cast
      calc x ^ 2 * (amplitude σ k (j + 1) * (2 * ((j : ℝ) + 1)) *
              ((2 * (j + 1) - 1 : ℕ) : ℝ) * x ^ (2 * (j + 1) - 1 - 1))
          = 2 * ((j : ℝ) + 1) * ((2 * (j + 1) - 1 : ℕ) : ℝ) * amplitude σ k (j + 1) *
              (x ^ 2 * x ^ (2 * (j + 1) - 1 - 1)) := by ring
        _ = 2 * ((j : ℝ) + 1) * (2 * ((j : ℝ) + 1) - 1) * amplitude σ k (j + 1) *
              x ^ (2 * (j + 1)) := by
          have hsub : ((2 * (j + 1) - 1 : ℕ) : ℝ) = 2 * ((j : ℝ) + 1) - 1 := by
            rw [Nat.cast_sub (by omega)]
            push_cast
            ring
          rw [hsub, hpow]
  have hd2 : (phi σ k).derivative.derivative.eval x =
      ∑ j ∈ Finset.range k,
        (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) * amplitude σ k (j + 1) * x ^ (2 * j) := by
    simp only [phi, derivative_sum, derivative_monomial, eval_finsetSum, eval_monomial]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, Nat.zero_sub, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub1 : 2 * (j + 1) - 1 - 1 = 2 * j := by omega
    have hsub2 : ((2 * (j + 1) - 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsub1, hsub2]
    push_cast
    ring
  have hcomb : -x ^ 2 * (phi σ k).derivative.derivative.eval x -
      2 * (σ + 1) * x * (phi σ k).derivative.eval x +
      2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1) * (phi σ k).eval x =
      ∑ j ∈ Finset.range k,
        (2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1) - 2 * (j : ℝ) * (2 * (j : ℝ) - 1) -
          4 * (j : ℝ) * (σ + 1)) * amplitude σ k j * x ^ (2 * j) := by
    have h1 : -x ^ 2 * (phi σ k).derivative.derivative.eval x -
        2 * (σ + 1) * x * (phi σ k).derivative.eval x +
        2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1) * (phi σ k).eval x =
        -(x ^ 2 * (phi σ k).derivative.derivative.eval x) -
        2 * (σ + 1) * (x * (phi σ k).derivative.eval x) +
        2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1) * (phi σ k).eval x := by ring
    rw [h1, hx2d2, hderiv, heval]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_range_succ]
    have hlast : -(2 * (k : ℝ) * (2 * (k : ℝ) - 1) * amplitude σ k k * x ^ (2 * k)) -
        2 * (σ + 1) * (2 * (k : ℝ) * amplitude σ k k * x ^ (2 * k)) +
        2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1) * (amplitude σ k k * x ^ (2 * k)) = 0 := by ring
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc (1 - x ^ 2) * (phi σ k).derivative.derivative.eval x -
        2 * (σ + 1) * x * (phi σ k).derivative.eval x +
        2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1) * (phi σ k).eval x
      = (phi σ k).derivative.derivative.eval x +
          (-x ^ 2 * (phi σ k).derivative.derivative.eval x -
            2 * (σ + 1) * x * (phi σ k).derivative.eval x +
            2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1) * (phi σ k).eval x) := by ring
    _ = ∑ j ∈ Finset.range k,
          ((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) * amplitude σ k (j + 1) * x ^ (2 * j) +
            (2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1) - 2 * (j : ℝ) * (2 * (j : ℝ) - 1) -
              4 * (j : ℝ) * (σ + 1)) * amplitude σ k j * x ^ (2 * j)) := by
        rw [hcomb, hd2, Finset.sum_add_distrib]
    _ = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have ha := amp_succ σ k j
        calc (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) * amplitude σ k (j + 1) * x ^ (2 * j) +
              (2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1) - 2 * (j : ℝ) * (2 * (j : ℝ) - 1) -
                4 * (j : ℝ) * (σ + 1)) * amplitude σ k j * x ^ (2 * j)
            = (((2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1)) * amplitude σ k (j + 1) +
                (2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1) - 2 * (j : ℝ) * (2 * (j : ℝ) - 1) -
                  4 * (j : ℝ) * (σ + 1)) * amplitude σ k j) * x ^ (2 * j) := by ring
          _ = 0 := by rw [ha]; ring

private lemma energy_bounds (σ : ℝ) (hσ : 0 < σ) (k : ℕ) (hk : 1 ≤ k) :
    let ω := 2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1)
    let m := Nat.ceil (2 * σ + 1)
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      1 ≤ (phi σ k).eval x ^ 2 + (1 - x ^ 2) / ω * (phi σ k).derivative.eval x ^ 2 ∧
      (1 - x ^ 2) ^ m *
        ((phi σ k).eval x ^ 2 + (1 - x ^ 2) / ω * (phi σ k).derivative.eval x ^ 2) ≤ 1 := by
  intro ω m
  have hω : 0 < ω := by positivity
  have hm_ge : 2 * σ + 1 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  let y := (phi σ k).eval
  let yp := (phi σ k).derivative.eval
  let ypp := (phi σ k).derivative.derivative.eval
  let E : ℝ → ℝ := fun x => y x ^ 2 + (1 - x ^ 2) / ω * yp x ^ 2
  let E' : ℝ → ℝ := fun x => (2 * (2 * σ + 1) * x / ω) * yp x ^ 2
  let G : ℝ → ℝ := fun x => (1 - x ^ 2) ^ m * E x
  let G' : ℝ → ℝ := fun x =>
    2 * x * (1 - x ^ 2) ^ (m - 1) *
      (-(m : ℝ) * y x ^ 2 + ((2 * σ + 1 - (m : ℝ)) * (1 - x ^ 2) / ω) * yp x ^ 2)
  have hE_deriv : ∀ x : ℝ, HasDerivAt E (E' x) x := by
    intro x
    have hy : HasDerivAt y (yp x) x := (phi σ k).hasDerivAt x
    have hyp : HasDerivAt yp (ypp x) x := (phi σ k).derivative.hasDerivAt x
    have h1 : HasDerivAt (fun t => y t ^ 2) (2 * y x * yp x) x :=
      (hy.pow 2).congr_deriv (by ring)
    have h2a : HasDerivAt (fun t => (1 - t ^ 2) / ω) (-2 * x / ω) x := by
      have ht := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).div_const ω
      exact ht.congr_deriv (by simp)
    have h2b : HasDerivAt (fun t => yp t ^ 2) (2 * yp x * ypp x) x :=
      (hyp.pow 2).congr_deriv (by ring)
    refine (h1.add (h2a.mul h2b)).congr_deriv ?_
    have hode := phi_ode σ k x
    have hode' : (1 - x ^ 2) * ypp x = 2 * (σ + 1) * x * yp x - ω * y x := by linarith
    calc 2 * y x * yp x + ((-2 * x / ω) * yp x ^ 2 + (1 - x ^ 2) / ω * (2 * yp x * ypp x))
        = 2 * y x * yp x - 2 * x / ω * yp x ^ 2 + 2 * yp x / ω * ((1 - x ^ 2) * ypp x) := by
          ring
      _ = 2 * y x * yp x - 2 * x / ω * yp x ^ 2 +
            2 * yp x / ω * (2 * (σ + 1) * x * yp x - ω * y x) := by rw [hode']
      _ = E' x := by simp only [E']; field_simp [hω.ne']; ring
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (G' x) x := by
    intro x
    have hpow : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ m)
        ((m : ℝ) * (1 - x ^ 2) ^ (m - 1) * (-2 * x)) x := by
      have ht := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).pow m
      exact ht.congr_deriv (by simp)
    refine (hpow.mul (hE_deriv x)).congr_deriv ?_
    have hm_pow : (1 - x ^ 2) ^ m = (1 - x ^ 2) * (1 - x ^ 2) ^ (m - 1) := by
      calc (1 - x ^ 2) ^ m = (1 - x ^ 2) ^ (m - 1 + 1) := by rw [Nat.sub_add_cancel hm_pos]
        _ = (1 - x ^ 2) * (1 - x ^ 2) ^ (m - 1) := by ring
    calc (m : ℝ) * (1 - x ^ 2) ^ (m - 1) * (-2 * x) * E x + (1 - x ^ 2) ^ m * E' x
        = (m : ℝ) * (1 - x ^ 2) ^ (m - 1) * (-2 * x) * (y x ^ 2 + (1 - x ^ 2) / ω * yp x ^ 2) +
            (1 - x ^ 2) * (1 - x ^ 2) ^ (m - 1) * ((2 * (2 * σ + 1) * x / ω) * yp x ^ 2) := by
          rw [hm_pow]
      _ = G' x := by simp only [G']; field_simp [hω.ne']; ring
  have hE0 : E 0 = 1 := by
    simp [E, y, yp, phi_eval_zero, phi_deriv_eval_zero]
  have hG0 : G 0 = 1 := by
    simp [G, hE0]
  have hE_cont : Continuous E := by fun_prop
  have hG_cont : Continuous G := by fun_prop
  have hE_diff : Differentiable ℝ E := fun x => (hE_deriv x).differentiableAt
  have hG_diff : Differentiable ℝ G := fun x => (hG_deriv x).differentiableAt
  have hE_mono_pos : MonotoneOn E (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hE_cont.continuousOn hE_diff.differentiableOn
    intro x hx
    rw [interior_Ico] at hx
    rw [(hE_deriv x).deriv]
    have hx0 : 0 ≤ x := hx.1.le
    simp only [E']
    positivity
  have hG_anti_pos : AntitoneOn G (Set.Ico 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hG_cont.continuousOn hG_diff.differentiableOn
    intro x hx
    rw [interior_Ico] at hx
    rw [(hG_deriv x).deriv]
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hbr : -(m : ℝ) * y x ^ 2 + ((2 * σ + 1 - (m : ℝ)) * (1 - x ^ 2) / ω) * yp x ^ 2 ≤ 0 := by
      have h1 : -(m : ℝ) * y x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have h2 : ((2 * σ + 1 - (m : ℝ)) * (1 - x ^ 2) / ω) * yp x ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx1) hω.le)
          (sq_nonneg _)
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hbr
  have hE_anti_neg : AntitoneOn E (Set.Ioc (-1) 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0) hE_cont.continuousOn hE_diff.differentiableOn
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hE_deriv x).deriv]
    have hx0 : x ≤ 0 := hx.2.le
    simp only [E']
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hx0) hω.le)
      (sq_nonneg _)
  have hG_mono_neg : MonotoneOn G (Set.Ioc (-1) 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc (-1) 0) hG_cont.continuousOn hG_diff.differentiableOn
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hG_deriv x).deriv]
    have hx0 : x ≤ 0 := hx.2.le
    have hx1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hbr : -(m : ℝ) * y x ^ 2 + ((2 * σ + 1 - (m : ℝ)) * (1 - x ^ 2) / ω) * yp x ^ 2 ≤ 0 := by
      have h1 : -(m : ℝ) * y x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have h2 : ((2 * σ + 1 - (m : ℝ)) * (1 - x ^ 2) / ω) * yp x ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx1) hω.le)
          (sq_nonneg _)
      linarith
    have hpre : 2 * x * (1 - x ^ 2) ^ (m - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hx1 _)
    exact mul_nonneg_of_nonpos_of_nonpos hpre hbr
  intro x hx
  rcases le_or_gt 0 x with hx0 | hx0
  · have hx_mem : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0, hx.2⟩
    have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    have h1 := hE_mono_pos h0_mem hx_mem hx0
    have h2 := hG_anti_pos h0_mem hx_mem hx0
    rw [hE0] at h1
    rw [hG0] at h2
    exact ⟨h1, h2⟩
  · have hx_mem : x ∈ Set.Ioc (-1 : ℝ) 0 := ⟨hx.1, hx0.le⟩
    have h0_mem : (0 : ℝ) ∈ Set.Ioc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
    have h1 := hE_anti_neg hx_mem h0_mem hx0.le
    have h2 := hG_mono_neg hx_mem h0_mem hx0.le
    rw [hE0] at h1
    rw [hG0] at h2
    exact ⟨h1, h2⟩

theorem main_proof : ∀ σ : ℝ, 0 < σ → ∀ a b : ℝ, -1 < a → a < b → b < 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, Even k →
      c ≤ ∫ x in a..b, |(phi σ k).eval x| ^ 2 := by
  intro σ hσ a b ha hab hb
  let m : ℕ := Nat.ceil (2 * σ + 1)
  let r₀ : ℝ := 1 - max (a ^ 2) (b ^ 2)
  have hr₀_pos : 0 < r₀ := by
    have ha2 : a ^ 2 < 1 := by nlinarith [ha, hab, hb]
    have hb2 : b ^ 2 < 1 := by nlinarith [ha, hab, hb]
    dsimp [r₀]
    linarith [max_lt ha2 hb2]
  let M : ℝ := 1 / r₀ ^ m
  have hM_pos : 0 < M := by positivity
  let Cerr : ℝ := (σ * (b - a) + 1) * M / (2 * Real.sqrt r₀)
  let K₀ : ℕ := Nat.ceil (4 * Cerr / (b - a)) + 1
  have hK₀_pos : 1 ≤ K₀ := Nat.le_add_left 1 _
  have hlarge : ∀ k : ℕ, K₀ ≤ k → (b - a) / 4 ≤ ∫ x in a..b, |(phi σ k).eval x| ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := hK₀_pos.trans hk
    let ω : ℝ := 2 * (k : ℝ) * (2 * (k : ℝ) + 2 * σ + 1)
    have hω_pos : 0 < ω := by positivity
    let y := (phi σ k).eval
    let yp := (phi σ k).derivative.eval
    let ypp := (phi σ k).derivative.derivative.eval
    let H : ℝ → ℝ := fun x => (1 - x ^ 2) * y x * yp x
    let H' : ℝ → ℝ := fun x =>
      (1 - x ^ 2) * yp x ^ 2 + 2 * σ * x * y x * yp x - ω * y x ^ 2
    have hH_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt H (H' x) x := by
      intro x _
      have hy : HasDerivAt y (yp x) x := (phi σ k).hasDerivAt x
      have hyp : HasDerivAt yp (ypp x) x := (phi σ k).derivative.hasDerivAt x
      have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
        have ht := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)
        exact ht.congr_deriv (by simp)
      have h1 : HasDerivAt (fun t : ℝ => (1 - t ^ 2) * y t)
          (-2 * x * y x + (1 - x ^ 2) * yp x) x := hsub.mul hy
      refine (h1.mul hyp).congr_deriv ?_
      have hode := phi_ode σ k x
      have hode' : (1 - x ^ 2) * ypp x = 2 * (σ + 1) * x * yp x - ω * y x := by linarith
      calc (-2 * x * y x + (1 - x ^ 2) * yp x) * yp x + (1 - x ^ 2) * y x * ypp x
          = -2 * x * y x * yp x + (1 - x ^ 2) * yp x ^ 2 + y x * ((1 - x ^ 2) * ypp x) := by ring
        _ = -2 * x * y x * yp x + (1 - x ^ 2) * yp x ^ 2 +
              y x * (2 * (σ + 1) * x * yp x - ω * y x) := by rw [hode']
        _ = H' x := by simp only [H']; ring
    have hIcc_bound : ∀ x ∈ Set.Icc a b,
        x ∈ Set.Ioo (-1 : ℝ) 1 ∧ r₀ ≤ 1 - x ^ 2 ∧ 1 - x ^ 2 ≤ 1 ∧ |x| ≤ 1 ∧
          1 ≤ y x ^ 2 + (1 - x ^ 2) / ω * yp x ^ 2 ∧
          |y x * yp x| ≤ M * Real.sqrt (ω / r₀) := by
      intro x hx
      have hx_oo : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_of_lt_of_le ha hx.1, lt_of_le_of_lt hx.2 hb⟩
      have hx2_le : x ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
        have habs : |x| ≤ max |a| |b| := abs_le.mpr
          ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
           by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
        have hsq : x ^ 2 ≤ (max |a| |b|) ^ 2 := by
          calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
            _ ≤ (max |a| |b|) ^ 2 := sq_le_sq' (by linarith [abs_nonneg x]) habs
        rcases le_total |a| |b| with h | h
        · rw [max_eq_right h, sq_abs] at hsq
          exact hsq.trans (le_max_right _ _)
        · rw [max_eq_left h, sq_abs] at hsq
          exact hsq.trans (le_max_left _ _)
      have hr0_le : r₀ ≤ 1 - x ^ 2 := by dsimp [r₀]; linarith
      have h1x2_le : 1 - x ^ 2 ≤ 1 := by linarith [sq_nonneg x]
      have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx_oo.1.le, hx_oo.2.le⟩
      have ⟨hE_ge, hG_le⟩ := energy_bounds σ hσ k hk1 x hx_oo
      have hE_le : y x ^ 2 + (1 - x ^ 2) / ω * yp x ^ 2 ≤ M := by
        have hpow_pos : 0 < (1 - x ^ 2) ^ m := pow_pos (lt_of_lt_of_le hr₀_pos hr0_le) _
        have hpow_ge : r₀ ^ m ≤ (1 - x ^ 2) ^ m := pow_le_pow_left₀ hr₀_pos.le hr0_le m
        have h1 : y x ^ 2 + (1 - x ^ 2) / ω * yp x ^ 2 ≤ 1 / (1 - x ^ 2) ^ m :=
          (le_div_iff₀' hpow_pos).mpr hG_le
        exact h1.trans (one_div_le_one_div_of_le (pow_pos hr₀_pos m) hpow_ge)
      have hy2_le : y x ^ 2 ≤ M := by
        have h2 : 0 ≤ (1 - x ^ 2) / ω * yp x ^ 2 :=
          mul_nonneg (div_nonneg (lt_of_lt_of_le hr₀_pos hr0_le).le hω_pos.le) (sq_nonneg _)
        linarith
      have hyp2_le : yp x ^ 2 ≤ ω * M / r₀ := by
        have h1 : (1 - x ^ 2) / ω * yp x ^ 2 ≤ M := by linarith [sq_nonneg (y x)]
        have h2 : r₀ / ω * yp x ^ 2 ≤ (1 - x ^ 2) / ω * yp x ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr0_le hω_pos.le) (sq_nonneg _)
        have h3 : r₀ / ω * yp x ^ 2 ≤ M := h2.trans h1
        rw [div_mul_eq_mul_div, div_le_iff₀ hω_pos] at h3
        rw [le_div_iff₀ hr₀_pos]
        linarith
      have hprod_sq : (y x * yp x) ^ 2 ≤ (M * Real.sqrt (ω / r₀)) ^ 2 := by
        calc (y x * yp x) ^ 2
            = y x ^ 2 * yp x ^ 2 := by ring
          _ ≤ M * (ω * M / r₀) := mul_le_mul hy2_le hyp2_le (sq_nonneg _) hM_pos.le
          _ = M ^ 2 * (ω / r₀) := by ring
          _ = M ^ 2 * (Real.sqrt (ω / r₀)) ^ 2 := by
              rw [Real.sq_sqrt (div_nonneg hω_pos.le hr₀_pos.le)]
          _ = (M * Real.sqrt (ω / r₀)) ^ 2 := by ring
      have hprod_abs : |y x * yp x| ≤ M * Real.sqrt (ω / r₀) :=
        abs_le.mpr (abs_le_of_sq_le_sq' hprod_sq (by positivity))
      exact ⟨hx_oo, hr0_le, h1x2_le, hx_abs, hE_ge, hprod_abs⟩
    have hint_H : (∫ x in a..b, H' x) = H b - H a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
      exact (Continuous.intervalIntegrable (by fun_prop) a b)
    have hint_E_ge : ω * (b - a) ≤ ∫ x in a..b, (ω * y x ^ 2 + (1 - x ^ 2) * yp x ^ 2) := by
      have h1 : (∫ _ in a..b, ω) = ω * (b - a) := by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← h1]
      apply intervalIntegral.integral_mono_on hab.le
        (Continuous.intervalIntegrable (by fun_prop) a b)
        (Continuous.intervalIntegrable (by fun_prop) a b)
      intro x hx
      have hE := (hIcc_bound x hx).2.2.2.2.1
      have hmul := mul_le_mul_of_nonneg_left hE hω_pos.le
      calc ω = ω * 1 := (mul_one _).symm
        _ ≤ ω * (y x ^ 2 + (1 - x ^ 2) / ω * yp x ^ 2) := hmul
        _ = ω * y x ^ 2 + (1 - x ^ 2) * yp x ^ 2 := by field_simp [hω_pos.ne']
    have hint_id : (∫ x in a..b, (ω * y x ^ 2 + (1 - x ^ 2) * yp x ^ 2)) =
        2 * ω * (∫ x in a..b, y x ^ 2) + (∫ x in a..b, (-2 * σ * x * y x * yp x)) + (H b - H a) := by
      have hfun : (fun x : ℝ => ω * y x ^ 2 + (1 - x ^ 2) * yp x ^ 2) =
          (fun x : ℝ => 2 * ω * y x ^ 2 + (-2 * σ * x * y x * yp x) + H' x) := by
        ext x
        simp only [H']
        ring
      rw [hfun]
      have hc1 : IntervalIntegrable (fun x => 2 * ω * y x ^ 2) volume a b :=
        Continuous.intervalIntegrable (by fun_prop) a b
      have hc2 : IntervalIntegrable (fun x => -2 * σ * x * y x * yp x) volume a b :=
        Continuous.intervalIntegrable (by fun_prop) a b
      have hc3 : IntervalIntegrable H' volume a b :=
        Continuous.intervalIntegrable (by fun_prop) a b
      rw [intervalIntegral.integral_add (hc1.add hc2) hc3,
        intervalIntegral.integral_add hc1 hc2, hint_H]
      have hmul : (∫ x in a..b, 2 * ω * y x ^ 2) = 2 * ω * ∫ x in a..b, y x ^ 2 :=
        intervalIntegral.integral_const_mul _ _
      rw [hmul]
    have hint_mid_le : (∫ x in a..b, (-2 * σ * x * y x * yp x)) ≤
        2 * σ * M * Real.sqrt (ω / r₀) * (b - a) := by
      have hconst : (∫ _ in a..b, 2 * σ * M * Real.sqrt (ω / r₀)) =
          2 * σ * M * Real.sqrt (ω / r₀) * (b - a) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst]
      apply intervalIntegral.integral_mono_on hab.le
        (Continuous.intervalIntegrable (by fun_prop) a b)
        (Continuous.intervalIntegrable (by fun_prop) a b)
      intro x hx
      have hx_b := hIcc_bound x hx
      have h1 : -2 * σ * x * y x * yp x ≤ |2 * σ * x * (y x * yp x)| := by
        calc -2 * σ * x * y x * yp x = -(2 * σ * x * (y x * yp x)) := by ring
          _ ≤ |2 * σ * x * (y x * yp x)| := neg_le_abs _
      calc -2 * σ * x * y x * yp x
          ≤ |2 * σ * x * (y x * yp x)| := h1
        _ = 2 * σ * |x| * |y x * yp x| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * σ)]
        _ ≤ 2 * σ * 1 * (M * Real.sqrt (ω / r₀)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hx_b.2.2.2.1 (by positivity))
              hx_b.2.2.2.2.2 (abs_nonneg _) (by positivity)
        _ = 2 * σ * M * Real.sqrt (ω / r₀) := by ring
    have hHb_le : H b - H a ≤ 2 * M * Real.sqrt (ω / r₀) := by
      have ha_b := hIcc_bound a ⟨le_rfl, hab.le⟩
      have hb_b := hIcc_bound b ⟨hab.le, le_rfl⟩
      have ha_pos : 0 ≤ 1 - a ^ 2 := lt_of_lt_of_le hr₀_pos ha_b.2.1 |>.le
      have hb_pos : 0 ≤ 1 - b ^ 2 := lt_of_lt_of_le hr₀_pos hb_b.2.1 |>.le
      have hHb : H b ≤ M * Real.sqrt (ω / r₀) := by
        calc H b = (1 - b ^ 2) * (y b * yp b) := by simp [H, mul_assoc]
          _ ≤ (1 - b ^ 2) * |y b * yp b| := mul_le_mul_of_nonneg_left (le_abs_self _) hb_pos
          _ ≤ 1 * (M * Real.sqrt (ω / r₀)) :=
              mul_le_mul hb_b.2.2.1 hb_b.2.2.2.2.2 (abs_nonneg _) zero_le_one
          _ = M * Real.sqrt (ω / r₀) := one_mul _
      have hHa : -H a ≤ M * Real.sqrt (ω / r₀) := by
        calc -H a = (1 - a ^ 2) * (-(y a * yp a)) := by simp [H]; ring
          _ ≤ (1 - a ^ 2) * |y a * yp a| := mul_le_mul_of_nonneg_left (neg_le_abs _) ha_pos
          _ ≤ 1 * (M * Real.sqrt (ω / r₀)) :=
              mul_le_mul ha_b.2.2.1 ha_b.2.2.2.2.2 (abs_nonneg _) zero_le_one
          _ = M * Real.sqrt (ω / r₀) := one_mul _
      linarith
    have hcomb_int : ω * (b - a) ≤ 2 * ω * (∫ x in a..b, y x ^ 2) +
        (2 * σ * (b - a) + 2) * M * Real.sqrt (ω / r₀) := by
      linarith
    have herr_le : (2 * σ * (b - a) + 2) * M * Real.sqrt (ω / r₀) ≤ (b - a) / 2 * ω := by
      have hsqrt_rel : Real.sqrt (ω / r₀) / ω = 1 / (Real.sqrt ω * Real.sqrt r₀) := by
        rw [Real.sqrt_div hω_pos.le, div_div]
        have hsq : Real.sqrt ω * Real.sqrt ω = ω := Real.mul_self_sqrt hω_pos.le
        have hne : Real.sqrt ω ≠ 0 := (Real.sqrt_pos.mpr hω_pos).ne'
        field_simp [hne]
        linarith [hsq]
      have hω_lb : (2 * (k : ℝ)) ^ 2 ≤ ω := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        dsimp [ω]
        nlinarith
      have hsqrt_ω_lb : 2 * (k : ℝ) ≤ Real.sqrt ω := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (k : ℝ))]
        exact Real.sqrt_le_sqrt hω_lb
      have hK_le : 4 * Cerr / (b - a) ≤ (k : ℝ) := by
        have h1 : 4 * Cerr / (b - a) ≤ Nat.ceil (4 * Cerr / (b - a)) := Nat.le_ceil _
        have h2 : (Nat.ceil (4 * Cerr / (b - a)) : ℝ) ≤ K₀ := by
          dsimp [K₀]
          push_cast
          linarith
        have h3 : (K₀ : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hCerr_le : Cerr / (k : ℝ) ≤ (b - a) / 4 := by
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
        have hba : 0 < b - a := sub_pos.mpr hab
        rw [div_le_iff₀ hkpos]
        have := (div_le_iff₀ hba).mp hK_le
        linarith
      have hstep : (2 * σ * (b - a) + 2) * M * Real.sqrt (ω / r₀) / ω ≤ (b - a) / 2 := by
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
        calc (2 * σ * (b - a) + 2) * M * Real.sqrt (ω / r₀) / ω
            = (2 * σ * (b - a) + 2) * M * (Real.sqrt (ω / r₀) / ω) := by ring
          _ = (2 * σ * (b - a) + 2) * M * (1 / (Real.sqrt ω * Real.sqrt r₀)) := by rw [hsqrt_rel]
          _ ≤ (2 * σ * (b - a) + 2) * M * (1 / (2 * (k : ℝ) * Real.sqrt r₀)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine one_div_le_one_div_of_le (by positivity) ?_
              exact mul_le_mul_of_nonneg_right hsqrt_ω_lb (Real.sqrt_nonneg _)
          _ = 2 * (Cerr / (k : ℝ)) := by dsimp [Cerr]; ring
          _ ≤ 2 * ((b - a) / 4) := by linarith
          _ = (b - a) / 2 := by ring
      exact (div_le_iff₀ hω_pos).mp hstep
    have hfinal : (b - a) / 2 * ω ≤ 2 * ω * ∫ x in a..b, y x ^ 2 := by linarith
    have hdiv : (b - a) / 4 ≤ ∫ x in a..b, y x ^ 2 := by
      have : (2 * ω) * ((b - a) / 4) ≤ (2 * ω) * ∫ x in a..b, y x ^ 2 := by linarith
      exact le_of_mul_le_mul_left this (by positivity)
    simpa only [sq_abs] using hdiv
  have hsmall : ∀ k : ℕ, 0 < ∫ x in a..b, |(phi σ k).eval x| ^ 2 := by
    intro k
    have hne : phi σ k ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℝ => p.eval 0) h0
      rw [phi_eval_zero, eval_zero] at this
      norm_num at this
    have hinf : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
    have hnot : ∃ x ∈ Set.Ioo a b, (phi σ k).eval x ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsub : Set.Ioo a b ⊆ ↑(phi σ k).roots.toFinset := by
        intro x hx
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
        exact hnone x hx
      exact hinf ((phi σ k).roots.toFinset.finite_toSet.subset hsub)
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hnot
    simpa only [sq_abs] using
      intervalIntegral.integral_pos hab (by fun_prop) (fun x _ => sq_nonneg _)
        ⟨x₀, Set.Ioo_subset_Icc_self hx₀, by positivity⟩
  let S_small := (Finset.range K₀).image (fun k => ∫ x in a..b, |(phi σ k).eval x| ^ 2)
  have hS_ne : S_small.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hK₀_pos)⟩
  let c₀ := S_small.min' hS_ne
  have hc₀_pos : 0 < c₀ := by
    obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S_small hS_ne)
    dsimp [c₀]
    rw [← hk_eq]
    exact hsmall k
  refine ⟨min ((b - a) / 4) c₀, lt_min (by linarith) hc₀_pos, fun k _ => ?_⟩
  rcases le_or_gt K₀ k with hk | hk
  · exact (min_le_left _ _).trans (hlarge k hk)
  · refine (min_le_right _ _).trans ?_
    exact Finset.min'_le S_small _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))

end MO326000

theorem OMA.solution : type_of% @OMA.S_mo_326000.main :=
  MO326000.main_proof
