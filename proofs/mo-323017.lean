import OMAStatements.S_mo_323017
open OMA.S_mo_323017 MeasureTheory
namespace OMA.P_mo_323017

private lemma thueMorse_two_mul (m : ℕ) : thueMorse (2 * m) = thueMorse m := by
  cases m with
  | zero => rfl
  | succ k =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, thueMorse]
    simp [show (2 * k + 1 + 1) % 2 = 0 by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
private lemma thueMorse_two_mul_add_one (m : ℕ) : thueMorse (2 * m + 1) = -thueMorse m := by
  rw [thueMorse]; simp [show (2 * m + 1) / 2 = m by omega]
private lemma thueMorse_sq (n : ℕ) : thueMorse n ^ 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [thueMorse]
    | succ m =>
      rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [show m + 1 = 2 * k by omega, thueMorse_two_mul]; exact ih k (by omega)
      · rw [hk, thueMorse_two_mul_add_one, neg_sq]; exact ih k (by omega)
private lemma abs_thueMorse (n : ℕ) : |thueMorse n| = 1 :=
  (sq_eq_one_iff.mp (by rw [sq_abs]; exact thueMorse_sq n)).resolve_right
    (by linarith [abs_nonneg (thueMorse n)])
private def a (N k : ℕ) : ℝ := ∑ n ∈ Finset.range N, thueMorse n * thueMorse (n + k)
private lemma a_zero (N : ℕ) : a N 0 = N := by simp [a, ← sq, thueMorse_sq]

private lemma a_two_mul_two_mul (M j : ℕ) : a (2 * M) (2 * j) = 2 * a M j := by
  induction M with
  | zero => simp [a]
  | succ M ih =>
    simp only [a, show 2 * (M + 1) = 2 * M + 2 by omega, Finset.sum_range_succ] at ih ⊢
    rw [ih, show 2 * M + 2 * j = 2 * (M + j) by omega, thueMorse_two_mul, thueMorse_two_mul,
      thueMorse_two_mul_add_one, show 2 * M + 1 + 2 * j = 2 * (M + j) + 1 by omega, thueMorse_two_mul_add_one]; ring
private lemma a_two_mul_odd (M j : ℕ) : a (2 * M) (2 * j + 1) = -(a M j + a M (j + 1)) := by
  induction M with
  | zero => simp [a]
  | succ M ih =>
    simp only [a, show 2 * (M + 1) = 2 * M + 2 by omega, Finset.sum_range_succ] at ih ⊢
    rw [ih, show 2 * M + (2 * j + 1) = 2 * (M + j) + 1 by omega,
      show 2 * M + 1 + (2 * j + 1) = 2 * (M + (j + 1)) by omega,
      thueMorse_two_mul, thueMorse_two_mul_add_one, thueMorse_two_mul_add_one, thueMorse_two_mul]; ring
private lemma a_succ_diff (N k : ℕ) : |a (N + 1) k - a N k| = 1 := by
  rw [a, Finset.sum_range_succ]; change |a N k + thueMorse N * thueMorse (N + k) - a N k| = 1
  rw [add_sub_cancel_left, abs_mul, abs_thueMorse, abs_thueMorse, mul_one]
private def stepLen : ℕ → ℕ
  | 0 => 0
  | n + 1 => stepLen ((n + 1) / 2) + 1
private lemma stepLen_two_mul {M : ℕ} (hM : 0 < M) : stepLen (2 * M) = stepLen M + 1 := by
  cases M with | zero => contradiction | succ k =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, stepLen]
    simp [show (2 * k + 1 + 1) / 2 = k + 1 by omega]
private lemma stepLen_two_mul_add_one (M : ℕ) : stepLen (2 * M + 1) = stepLen M + 1 := by
  rw [stepLen]; simp [show (2 * M + 1) / 2 = M by omega]
private lemma two_pow_stepLen {N : ℕ} (hN : 1 ≤ N) : 2 ^ (stepLen N - 1) ≤ N := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le hN with rfl | hn
    · simp [stepLen]
    · cases n with | zero => omega | succ m =>
        have hstep : stepLen (m + 1) = stepLen ((m + 1) / 2) + 1 := by rw [stepLen]
        have hpos : 1 ≤ stepLen ((m + 1) / 2) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (m + 1) / 2 ≠ 0); rw [hk, stepLen]; omega
        rw [hstep, Nat.add_sub_cancel, show stepLen ((m + 1) / 2) = (stepLen ((m + 1) / 2) - 1) + 1 by omega, pow_succ]
        have hih := ih ((m + 1) / 2) (Nat.div_lt_self (by omega) (by decide)) (by omega); omega
private lemma a_one_bound (N : ℕ) : |a N 1 + (N : ℝ) / 3| ≤ 2 * (stepLen N + 1) := by
  induction N using Nat.strong_induction_on with
  | h n ih =>
    have heven : ∀ M : ℕ, M < n → |a (2 * M) 1 + ((2 * M : ℕ) : ℝ) / 3| ≤ 2 * (stepLen M + 1) :=
      fun M hMn => by
        have heq : a (2 * M) 1 + ((2 * M : ℕ) : ℝ) / 3 = -(a M 1 + (M : ℝ) / 3) := by
          have h := a_two_mul_odd M 0
          simp only [mul_zero, zero_add] at h
          rw [h, a_zero]; push_cast; ring
        rw [heq, abs_neg]; exact ih M hMn
    rcases Nat.even_or_odd n with ⟨M, rfl⟩ | ⟨M, rfl⟩
    · rw [← two_mul] at ih ⊢
      cases M with
      | zero => simp [a, stepLen]
      | succ k =>
        refine (heven (k + 1) (by omega)).trans ?_
        rw [stepLen_two_mul (by omega)]; push_cast; linarith
    · have hdiff : |a (2 * M + 1) 1 + ((2 * M + 1 : ℕ) : ℝ) / 3| ≤
          1 + |a (2 * M) 1 + ((2 * M : ℕ) : ℝ) / 3| + 1 / 3 := by
        have h1 : a (2 * M + 1) 1 + ((2 * M + 1 : ℕ) : ℝ) / 3 =
            (a (2 * M + 1) 1 - a (2 * M) 1) + (a (2 * M) 1 + ((2 * M : ℕ) : ℝ) / 3) + 1 / 3 := by
          push_cast; ring
        rw [h1]
        have := abs_add_three (a (2 * M + 1) 1 - a (2 * M) 1)
          (a (2 * M) 1 + ((2 * M : ℕ) : ℝ) / 3) (1 / 3)
        rw [a_succ_diff, show |(1 / 3 : ℝ)| = 1 / 3 by norm_num] at this; linarith
      cases M with
      | zero =>
        have hs1 : stepLen 1 = 1 := by simp [stepLen]
        simp [a, thueMorse, hs1]; norm_num
      | succ k =>
        have hM := heven (k + 1) (by omega)
        rw [stepLen_two_mul_add_one (k + 1)]; push_cast at hdiff hM ⊢; linarith

private lemma stepLen_div_tendsto :
    Filter.Tendsto (fun N : ℕ => (2 * ((stepLen N : ℝ) + 1)) / N) Filter.atTop (nhds 0) := by
  have hsq : ∀ k : ℕ, ((k : ℝ) + 2) ^ 2 ≤ 16 * (2 : ℝ) ^ k := fun k => by
    induction k with
    | zero => norm_num
    | succ k ih =>
      cases k with
      | zero => norm_num
      | succ m =>
        rw [pow_succ (2 : ℝ) (m + 1)]; push_cast at ih ⊢
        nlinarith [ih, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hle : ∀ N : ℕ, 1 ≤ N → (2 * ((stepLen N : ℝ) + 1)) / N ≤ 8 / Real.sqrt N := fun N hN => by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hp : (2 : ℝ) ^ (stepLen N - 1) ≤ N := by exact_mod_cast two_pow_stepLen hN
    have hpos : 1 ≤ stepLen N := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0); rw [stepLen]; omega
    have hstep : ((stepLen N : ℝ) + 1) ^ 2 ≤ 16 * N := by
      rw [show (stepLen N : ℝ) + 1 = ((stepLen N - 1 : ℕ) : ℝ) + 2 by rw [Nat.cast_sub hpos]; ring]
      exact (hsq _).trans (by linarith)
    have hroot : (stepLen N : ℝ) + 1 ≤ 4 * Real.sqrt N := by
      refine (Real.le_sqrt_of_sq_le hstep).trans_eq ?_
      rw [show (16 : ℝ) * N = 4 ^ 2 * N by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [div_le_div_iff₀ hNpos (Real.sqrt_pos.mpr hNpos)]
    calc 2 * ((stepLen N : ℝ) + 1) * Real.sqrt N ≤ 2 * (4 * Real.sqrt N) * Real.sqrt N := by gcongr
      _ = 8 * (Real.sqrt N * Real.sqrt N) := by ring
      _ = 8 * N := by rw [Real.mul_self_sqrt hNpos.le]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun b =>
      ⟨Nat.ceil (max b 0 ^ 2), fun N hN =>
        (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (le_trans (Nat.le_ceil _) (by exact_mod_cast hN)))⟩))
    (Filter.eventually_atTop.mpr ⟨1, fun _ _ => by positivity⟩) (Filter.eventually_atTop.mpr ⟨1, hle⟩)

private lemma exists_gamma (k : ℕ) :
    ∃ γ : ℝ, Filter.Tendsto (fun N : ℕ => a N k / N) Filter.atTop (nhds γ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
    · obtain rfl : k = 0 := by omega
      exact ⟨1, tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨1, fun N hN => by
        have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        rw [a_zero]; field_simp⟩)⟩
    · refine ⟨-1 / 3, ?_⟩
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp stepLen_div_tendsto) ε hε
      refine ⟨max N0 1, fun N hN => ?_⟩
      have hpos : (0 : ℝ) < N := by exact_mod_cast (le_trans (le_max_right _ _) hN)
      have h1 : |a N 1 / N - (-1 / 3)| ≤ (2 * ((stepLen N : ℝ) + 1)) / N := by
        rw [show a N 1 / N - (-1 / 3) = (a N 1 + (N : ℝ) / 3) / N by field_simp; ring,
          abs_div, abs_of_pos hpos]
        exact div_le_div_of_nonneg_right (a_one_bound N) hpos.le
      have h2 := hN0 N (le_trans (le_max_left _ _) hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2; exact h1.trans_lt h2
    · have hhalf : Filter.Tendsto (fun N : ℕ => N / 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun N hN => by omega⟩
      have herr : Filter.Tendsto (fun N : ℕ => (a N k - a (2 * (N / 2)) k) / N) Filter.atTop (nhds 0) := by
        refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
            Filter.Tendsto (fun N : ℕ => (1 : ℝ) / N) Filter.atTop (nhds 0))
        have hpos : (0 : ℝ) < N := by exact_mod_cast hN
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
        refine div_le_div_of_nonneg_right ?_ hpos.le
        rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · rw [show (m + m) / 2 = m by omega, show 2 * m = m + m by omega, sub_self, abs_zero]; exact zero_le_one
        · rw [show (2 * m + 1) / 2 = m by omega, a_succ_diff]
      have hratio : Filter.Tendsto (fun N : ℕ => ((2 * (N / 2) : ℕ) : ℝ) / N) Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun N : ℕ => (((2 * (N / 2) : ℕ) : ℝ) - N) / N) Filter.atTop (nhds 0) := by
          refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
            (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
              Filter.Tendsto (fun N : ℕ => (1 : ℝ) / N) Filter.atTop (nhds 0))
          have hpos : (0 : ℝ) < N := by exact_mod_cast hN
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
          exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by exact_mod_cast (by omega : -(1 : ℤ) ≤ 2 * (N / 2) - N),
            by exact_mod_cast (by omega : (2 * (N / 2) : ℤ) - N ≤ 1)⟩) hpos.le
        simpa using (h1.add_const 1).congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => by
          have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
          push_cast; field_simp; ring⟩)
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨γ, hγ⟩ := ih j (by omega)
        refine ⟨γ, ?_⟩
        have hmain := herr.add ((hγ.comp hhalf).mul hratio); rw [zero_add, mul_one] at hmain
        exact hmain.congr' (Filter.eventually_atTop.mpr ⟨2, fun N hN => by
          dsimp only [Function.comp_apply]; rw [show j + j = 2 * j by omega, a_two_mul_two_mul]
          have hm : ((N / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N / 2 ≠ 0)
          have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
          push_cast; field_simp; ring⟩)
      · obtain ⟨γ0, hγ0⟩ := ih j (by omega); obtain ⟨γ1, hγ1⟩ := ih (j + 1) (by omega)
        refine ⟨-(γ0 + γ1) / 2, ?_⟩
        have hmain := herr.add ((((hγ0.comp hhalf).add (hγ1.comp hhalf)).neg.div_const 2).mul hratio)
        rw [zero_add, mul_one] at hmain
        exact hmain.congr' (Filter.eventually_atTop.mpr ⟨2, fun N hN => by
          dsimp only [Function.comp_apply]; rw [a_two_mul_odd]
          have hm : ((N / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : N / 2 ≠ 0)
          have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
          push_cast; field_simp; ring⟩)

private lemma integral_fourier (k : ℤ) :
    letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∫ q : AddCircle (2 * Real.pi), fourier k q ∂AddCircle.haarAddCircle = if k = 0 then 1 else 0 := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have horth := orthonormal_iff_ite.mp (orthonormal_fourier (T := 2 * Real.pi)) 0 k
  have heq : inner ℂ (fourierLp (T := 2 * Real.pi) 2 0) (fourierLp (T := 2 * Real.pi) 2 k) =
      ∫ q : AddCircle (2 * Real.pi), fourier k q ∂AddCircle.haarAddCircle := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) 2 0, coeFn_fourierLp (T := 2 * Real.pi) 2 k] with q h0 hk
    rw [h0, hk, fourier_zero, RCLike.inner_apply, map_one, mul_one]
  rw [heq] at horth; simpa [eq_comm] using horth

private lemma integral_fourier_muN (N : ℕ) (k : ℤ) :
    letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∫ q : AddCircle (2 * Real.pi), fourier k q ∂(muN N) =
      ((N : ℝ)⁻¹ : ℂ) * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (thueMorse m * thueMorse n : ℂ) * (if (n : ℤ) - m + k = 0 then 1 else 0) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcontS : Continuous (S N) := by unfold S G; fun_prop
  rw [muN, integral_withDensity_eq_integral_toReal_smul hcontS.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hpt : (fun q => (ENNReal.ofReal (S N q)).toReal • fourier k q) =
      fun q => ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (((N : ℝ)⁻¹ : ℂ) * (thueMorse m * thueMorse n : ℂ)) * fourier ((n : ℤ) - m + k) q := by
    ext q
    rw [ENNReal.toReal_ofReal (by unfold S; positivity)]
    have hsq : ((‖G N q‖ ^ 2 : ℝ) : ℂ) = star (G N q) * G N q := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [Complex.real_smul, S, Complex.ofReal_mul, hsq, G]
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hf : fourier (-(m : ℤ)) q * fourier (n : ℤ) q * fourier k q = fourier ((n : ℤ) - m + k) q := by
      rw [← fourier_add, ← fourier_add, show -(m : ℤ) + n + k = n - m + k by ring]
    rw [(fourier_neg).symm, ← hf]; push_cast; ring
  have hint : ∀ (m n : ℕ), Integrable (fun q => (((N : ℝ)⁻¹ : ℂ) * (thueMorse m * thueMorse n : ℂ)) *
      fourier ((n : ℤ) - m + k) q) AddCircle.haarAddCircle := fun m n =>
    (continuous_const.mul (fourier (T := 2 * Real.pi) ((n : ℤ) - m + k)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_int : ∀ (s : Finset ℕ) (F : ℕ → AddCircle (2 * Real.pi) → ℂ),
      (∀ i ∈ s, Integrable (F i) AddCircle.haarAddCircle) →
      Integrable (fun q => ∑ i ∈ s, F i q) AddCircle.haarAddCircle := fun s F hF => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (hF x (Finset.mem_insert_self _ _)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
  have hsum_eq : ∀ (s : Finset ℕ) (F : ℕ → AddCircle (2 * Real.pi) → ℂ),
      (∀ i ∈ s, Integrable (F i) AddCircle.haarAddCircle) →
      ∫ q, ∑ i ∈ s, F i q ∂AddCircle.haarAddCircle = ∑ i ∈ s, ∫ q, F i q ∂AddCircle.haarAddCircle :=
    fun s F hF => by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        simp_rw [Finset.sum_insert hx]
        rw [integral_add (hF x (Finset.mem_insert_self _ _))
            (hsum_int s F fun i hi => hF i (Finset.mem_insert_of_mem hi)),
          ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]
  rw [hpt, hsum_eq (Finset.Icc 1 N) _ (fun m _ => hsum_int (Finset.Icc 1 N) _ (fun n _ => hint m n)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hsum_eq (Finset.Icc 1 N) _ (fun n _ => hint m n), Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [integral_const_mul, integral_fourier, mul_assoc]

private lemma fourier_muN_tendsto (k : ℤ) :
    ∃ γ : ℝ, Filter.Tendsto (fun N => ∫ q, fourier k q ∂(muN N)) Filter.atTop (nhds (γ : ℂ)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨γ, hγ⟩ := exists_gamma k.natAbs
  refine ⟨γ, ?_⟩
  have hbound : ∀ N : ℕ, 1 ≤ N →
      ‖∫ q, fourier k q ∂(muN N) - ((a N k.natAbs / N : ℝ) : ℂ)‖ ≤ ((k.natAbs + 2 : ℕ) : ℝ) / N := by
    intro N hN
    rw [integral_fourier_muN]
    have hcast : ((N : ℝ)⁻¹ : ℂ) * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (thueMorse m * thueMorse n : ℂ) * (if (n : ℤ) - m + k = 0 then (1 : ℂ) else 0)) -
        ((a N k.natAbs / N : ℝ) : ℂ) =
        (((N : ℝ)⁻¹ * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          thueMorse m * thueMorse n * (if (n : ℤ) - m + k = 0 then (1 : ℝ) else 0) - a N k.natAbs) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum,
        apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hsum_eq : ∀ (d : ℕ) (hd : k = (d : ℤ) ∨ k = -(d : ℤ)),
        |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          thueMorse m * thueMorse n * (if (n : ℤ) - m + k = 0 then (1 : ℝ) else 0) - a N d| ≤ (d + 2 : ℝ) := by
      intro d hd
      have hsym : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          thueMorse m * thueMorse n * (if (n : ℤ) - m + k = 0 then (1 : ℝ) else 0)) =
          ∑ m ∈ Finset.Icc 1 N, if m + d ≤ N then thueMorse m * thueMorse (m + d) else 0 := by
        rcases hd with rfl | rfl
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hsum_m : (∑ m ∈ Finset.Icc 1 N, thueMorse m * thueMorse n *
              (if (n : ℤ) - m + (d : ℤ) = 0 then (1 : ℝ) else 0)) =
              ∑ m ∈ Finset.Icc 1 N, if m = n + d then thueMorse m * thueMorse n else 0 :=
            Finset.sum_congr rfl fun m _ => by
              by_cases h : m = n + d
              · subst h; simp
              · have hne : (n : ℤ) - m + (d : ℤ) ≠ 0 := by omega
                rw [if_neg h, if_neg hne, mul_zero]
          rw [hsum_m, Finset.sum_ite_eq']
          by_cases h1 : n + d ∈ Finset.Icc 1 N
          · rw [if_pos h1, if_pos (Finset.mem_Icc.mp h1).2, mul_comm]
          · rw [if_neg h1, if_neg fun hle => h1 (Finset.mem_Icc.mpr ⟨by omega, hle⟩)]
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hsum_n : (∑ n ∈ Finset.Icc 1 N, thueMorse m * thueMorse n *
              (if (n : ℤ) - m + -(d : ℤ) = 0 then (1 : ℝ) else 0)) =
              ∑ n ∈ Finset.Icc 1 N, if n = m + d then thueMorse m * thueMorse n else 0 :=
            Finset.sum_congr rfl fun n _ => by
              by_cases h : n = m + d
              · subst h; simp
              · have hne : (n : ℤ) - m + -(d : ℤ) ≠ 0 := by omega
                rw [if_neg h, if_neg hne, mul_zero]
          rw [hsum_n, Finset.sum_ite_eq']
          by_cases h1 : m + d ∈ Finset.Icc 1 N
          · rw [if_pos h1, if_pos (Finset.mem_Icc.mp h1).2]
          · rw [if_neg h1, if_neg fun hle => h1 (Finset.mem_Icc.mpr ⟨by omega, hle⟩)]
      rw [hsym]
      let D : ℝ := ∑ m ∈ Finset.Icc 1 N, if m + d ≤ N then 0 else thueMorse m * thueMorse (m + d)
      have ha_split : a N d = thueMorse 0 * thueMorse d +
          ∑ m ∈ Finset.Icc 1 N, thueMorse m * thueMorse (m + d) - thueMorse N * thueMorse (N + d) := by
        rw [a, Finset.range_eq_Ico,
          show Finset.Icc 1 N = insert N (Finset.Ico 1 N) by ext m; simp [Finset.mem_Icc, Finset.mem_Ico]; omega,
          Finset.sum_insert (by simp),
          show Finset.Ico 0 N = insert 0 (Finset.Ico 1 N) by ext m; simp [Finset.mem_Ico]; omega,
          Finset.sum_insert (by simp), zero_add]; ring
      have hbd_sum : |D| ≤ d := by
        have hsub : (Finset.Icc 1 N).filter (fun m => ¬ m + d ≤ N) ⊆ Finset.Ioc (N - d) N := by
          intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hm ⊢; omega
        rw [show D = ∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ m + d ≤ N), thueMorse m * thueMorse (m + d) from by
          dsimp only [D]; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun m _ => by split_ifs <;> rfl]
        calc |∑ m ∈ (Finset.Icc 1 N).filter (fun m => ¬ m + d ≤ N), thueMorse m * thueMorse (m + d)|
            ≤ ∑ _m ∈ (Finset.Icc 1 N).filter (fun m => ¬ m + d ≤ N), (1 : ℝ) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => by
                rw [abs_mul, abs_thueMorse, abs_thueMorse, mul_one])
          _ ≤ ∑ _m ∈ Finset.Ioc (N - d) N, (1 : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zero_le_one
          _ = ((Finset.Ioc (N - d) N).card : ℝ) := by simp
          _ ≤ d := by rw [Nat.card_Ioc]; exact_mod_cast (by omega : N - (N - d) ≤ d)
      have hsum_sub : (∑ m ∈ Finset.Icc 1 N, if m + d ≤ N then thueMorse m * thueMorse (m + d) else 0) -
          ∑ m ∈ Finset.Icc 1 N, thueMorse m * thueMorse (m + d) = -D := by
        dsimp only [D]; rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [show (∑ m ∈ Finset.Icc 1 N, if m + d ≤ N then thueMorse m * thueMorse (m + d) else 0) - a N d =
          ((-D) - thueMorse 0 * thueMorse d) + thueMorse N * thueMorse (N + d) by rw [ha_split]; linarith]
      have h1 := abs_add_le ((-D) - thueMorse 0 * thueMorse d) (thueMorse N * thueMorse (N + d))
      have h2 := abs_sub_le (-D) 0 (thueMorse 0 * thueMorse d)
      simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_thueMorse, mul_one] at h1 h2; linarith
    calc (N : ℝ)⁻¹ * |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          thueMorse m * thueMorse n * (if (n : ℤ) - m + k = 0 then (1 : ℝ) else 0) - a N k.natAbs|
        ≤ (N : ℝ)⁻¹ * ((k.natAbs + 2 : ℕ) : ℝ) := by gcongr; exact_mod_cast hsum_eq k.natAbs (Int.natAbs_eq k)
      _ = ((k.natAbs + 2 : ℕ) : ℝ) / N := by ring
  have herr := squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, hbound⟩)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun N : ℕ => ((k.natAbs + 2 : ℕ) : ℝ) / N) Filter.atTop (nhds 0))
  simpa using herr.add ((Complex.continuous_ofReal.continuousAt.tendsto).comp hγ)

lemma muN_isProb {N : ℕ} (hN : 1 ≤ N) : IsProbabilityMeasure (muN N) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  constructor
  have hcontS : Continuous (S N) := by unfold S G; fun_prop
  have hvalC : ∫ q, (1 : ℂ) ∂(muN N) = 1 := by
    have h0 := integral_fourier_muN N 0
    simp only [fourier_zero] at h0; change ∫ q, (1 : ℂ) ∂(muN N) = _ at h0; rw [h0]
    have hsum : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (thueMorse m * thueMorse n : ℂ) * (if (n : ℤ) - m + 0 = 0 then 1 else 0)) = (N : ℂ) := by
      have hpt : ∀ m ∈ Finset.Icc 1 N, (∑ n ∈ Finset.Icc 1 N,
          (thueMorse m * thueMorse n : ℂ) * (if (n : ℤ) - m + 0 = 0 then 1 else 0)) = 1 := fun m hm => by
        rw [Finset.sum_congr rfl fun n _ => show (thueMorse m * thueMorse n : ℂ) *
            (if (n : ℤ) - m + 0 = 0 then 1 else 0) = if n = m then (thueMorse m * thueMorse m : ℂ) else 0 from by
              by_cases h : n = m
              · subst h; simp
              · have hne : (n : ℤ) - m + 0 ≠ 0 := by omega
                rw [if_neg h, if_neg hne, mul_zero],
          Finset.sum_ite_eq', if_pos hm]
        exact_mod_cast (by rw [← sq, thueMorse_sq] : thueMorse m * thueMorse m = 1)
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; simp
    rw [hsum]; have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    push_cast; field_simp
  have hvalR : ∫ q, S N q ∂AddCircle.haarAddCircle = 1 := by
    have h1 : ∫ q, (1 : ℝ) ∂(muN N) = ∫ q, S N q ∂AddCircle.haarAddCircle := by
      rw [muN, integral_withDensity_eq_integral_toReal_smul hcontS.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (by unfold S; positivity), smul_eq_mul, mul_one]
    have h2 : ((∫ q, (1 : ℝ) ∂(muN N) : ℝ) : ℂ) = ∫ q, (1 : ℂ) ∂(muN N) := by simp [integral_const]
    rw [hvalC] at h2; exact_mod_cast h1.symm.trans (by exact_mod_cast h2 : ∫ q, (1 : ℝ) ∂(muN N) = 1)
  rw [muN, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (hcontS.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Filter.Eventually.of_forall fun _ => by unfold S; positivity),
    hvalR, ENNReal.ofReal_one]

private lemma span_fourier_tendsto (p : C(AddCircle (2 * Real.pi), ℂ))
    (hp : p ∈ Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))) :
    ∃ c : ℂ, Filter.Tendsto (fun N => ∫ q, p q ∂(muN N)) Filter.atTop (nhds c) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  induction hp using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; obtain ⟨γ, hγ⟩ := fourier_muN_tendsto k; exact ⟨γ, hγ⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨cx, hcx⟩ := hx; obtain ⟨cy, hcy⟩ := hy; refine ⟨cx + cy, ?_⟩
    refine (hcx.add hcy).congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    have := muN_isProb hN
    exact (integral_add (x.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (y.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  | smul a x _ hx =>
    obtain ⟨cx, hcx⟩ := hx; refine ⟨a * cx, ?_⟩
    exact (hcx.const_mul a).congr fun N => by
      change a * ∫ q, x q ∂(muN N) = ∫ q, (a • x) q ∂(muN N); rw [← smul_eq_mul, ← integral_smul]; rfl

private lemma continuous_C_tendsto (g : C(AddCircle (2 * Real.pi), ℂ)) :
    ∃ L : ℂ, Filter.Tendsto (fun N => ∫ q, g q ∂(muN N)) Filter.atTop (nhds L) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]; intro ε hε
  have hmem : g ∈ (Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hmem (ε / 3) (by positivity)
  rw [dist_eq_norm] at hdist
  obtain ⟨cp, hcp⟩ := span_fourier_tendsto p hp
  obtain ⟨N0, hN0⟩ := Metric.cauchySeq_iff.mp hcp.cauchySeq (ε / 3) (by positivity)
  refine ⟨max N0 1, fun M hM N hN => ?_⟩
  have hdiff_le : ∀ K, 1 ≤ K → ‖∫ q, g q ∂(muN K) - ∫ q, p q ∂(muN K)‖ < ε / 3 := fun K hK => by
    have := muN_isProb hK
    have hg : Integrable g (muN K) := g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hp_int : Integrable p (muN K) := p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hg hp_int]
    calc ‖∫ q, g q - p q ∂(muN K)‖ ≤ ∫ q, ‖(g - p) q‖ ∂(muN K) := norm_integral_le_integral_norm _
      _ ≤ ∫ _q, ‖g - p‖ ∂(muN K) :=
          integral_mono (hg.sub hp_int).norm (integrable_const _) (fun q => ContinuousMap.norm_coe_le_norm (g - p) q)
      _ = ‖g - p‖ := by simp [integral_const]
      _ < ε / 3 := hdist
  have hM1 := hdiff_le M (le_trans (le_max_right _ _) hM)
  have hN1 := hdiff_le N (le_trans (le_max_right _ _) hN)
  have hMN := hN0 M (le_trans (le_max_left _ _) hM) N (le_trans (le_max_left _ _) hN)
  rw [← dist_eq_norm] at hM1 hN1; rw [dist_comm] at hN1
  linarith [dist_triangle (∫ q, g q ∂(muN M)) (∫ q, p q ∂(muN M)) (∫ q, g q ∂(muN N)),
    dist_triangle (∫ q, p q ∂(muN M)) (∫ q, p q ∂(muN N)) (∫ q, g q ∂(muN N))]

lemma continuous_R_tendsto (f : C(AddCircle (2 * Real.pi), ℝ)) :
    ∃ L : ℝ, Filter.Tendsto (fun N => ∫ q, f q ∂(muN N)) Filter.atTop (nhds L) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let g : C(AddCircle (2 * Real.pi), ℂ) := ⟨fun q => Complex.ofRealCLM (f q), Complex.ofRealCLM.continuous.comp f.continuous⟩
  obtain ⟨L, hL⟩ := continuous_C_tendsto g
  refine ⟨L.re, (Complex.continuous_re.continuousAt.tendsto.comp hL).congr'
    (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)⟩
  have := muN_isProb hN
  have hf : Integrable f (muN N) := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ q, Complex.ofRealCLM (f q) ∂(muN N)).re = _
  rw [Complex.ofRealCLM.integral_comp_comm hf]; exact Complex.ofReal_re _

end OMA.P_mo_323017
section
open OMA.P_mo_323017
open scoped CompactlySupported
theorem OMA.solution : type_of% @OMA.S_mo_323017.main := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let val (f : AddCircle (2 * Real.pi) →C_c ℝ) : ℝ := (continuous_R_tendsto f.toContinuousMap).choose
  have hval : ∀ f : AddCircle (2 * Real.pi) →C_c ℝ,
      Filter.Tendsto (fun N => ∫ q, f q ∂(muN N)) Filter.atTop (nhds (val f)) := fun f =>
    (continuous_R_tendsto f.toContinuousMap).choose_spec
  let Λ : (AddCircle (2 * Real.pi) →C_c ℝ) →ₚ[ℝ] ℝ :=
    { toFun := val
      map_add' := fun f g => tendsto_nhds_unique (hval (f + g)) <|
        ((hval f).add (hval g)).congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => by
          have := muN_isProb hN
          exact (integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm⟩)
      map_smul' := fun c f => tendsto_nhds_unique (hval (c • f)) <|
        ((hval f).const_smul c).congr fun N => by
          change c * ∫ q, f q ∂(muN N) = ∫ q, c • f q ∂(muN N); rw [integral_smul, smul_eq_mul]
      monotone' := fun f g hfg => le_of_tendsto_of_tendsto' (hval f) (hval g) fun N => by
        by_cases hN : 1 ≤ N
        · have := muN_isProb hN
          exact integral_mono (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hfg
        · obtain rfl : N = 0 := by omega
          simp [muN, S] }
  let μ0 : Measure (AddCircle (2 * Real.pi)) := RealRMK.rieszMeasure Λ
  have hprob : IsProbabilityMeasure μ0 := by
    constructor
    let o : AddCircle (2 * Real.pi) →C_c ℝ := ⟨1, HasCompactSupport.of_compactSpace 1⟩
    have ho_app : ∀ q, o q = 1 := fun _ => rfl
    have ho : val o = 1 := tendsto_nhds_unique (hval o) <|
      tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨1, fun N hN => by
        have := muN_isProb hN; simp [ho_app, integral_const]⟩)
    have hreal : μ0.real Set.univ = 1 := by
      simpa [ho_app, integral_const] using (RealRMK.integral_rieszMeasure Λ o).trans ho
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at hreal; exact hreal
  let μp : ProbabilityMeasure (AddCircle (2 * Real.pi)) := ⟨μ0, hprob⟩
  refine ⟨μp, fun f => ?_⟩
  let fc : AddCircle (2 * Real.pi) →C_c ℝ := ⟨f, HasCompactSupport.of_compactSpace f⟩
  rw [show ∫ q, f q ∂(μp : Measure (AddCircle (2 * Real.pi))) = val fc from RealRMK.integral_rieszMeasure Λ fc]
  exact hval fc
end
