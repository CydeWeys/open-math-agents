import OMAStatements.S_mo_404933

open OMA.S_mo_404933
open Complex MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

private def U : Set ℂ := {s : ℂ | (1 / 4 : ℝ) < s.re}
private def U₁ : Set ℂ := U \ {(1 : ℂ)}

private lemma U_isOpen : IsOpen U :=
  isOpen_lt continuous_const Complex.continuous_re

private lemma U₁_isOpen : IsOpen U₁ :=
  U_isOpen.sdiff isClosed_singleton

private lemma U_isPreconnected : IsPreconnected U :=
  (convex_halfSpace_re_gt (1 / 4 : ℝ)).isPreconnected

private lemma U₁_isPreconnected : IsPreconnected U₁ := by
  have h2U : (2 : ℂ) ∈ U₁ := ⟨by simp [U]; norm_num, by norm_num⟩
  have h1IU : (1 + Complex.I : ℂ) ∈ U₁ := by
    refine ⟨by simp [U]; norm_num, ?_⟩
    intro h
    have him := congrArg Complex.im h
    simp at him
  have seg_U₁ : ∀ x y : ℂ, x ∈ U → y ∈ U →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ≠ (1 : ℂ)) →
      JoinedIn U₁ x y := by
    intro x y hx hy hne
    refine ⟨⟨⟨fun t => (1 - (t : ℝ)) • x + (t : ℝ) • y, by fun_prop⟩, by simp, by simp⟩,
      fun t => ⟨?_, hne t t.2⟩⟩
    have hx' : (1 / 4 : ℝ) < x.re := hx
    have hy' : (1 / 4 : ℝ) < y.re := hy
    show (1 / 4 : ℝ) < ((1 - (t : ℝ)) • x + (t : ℝ) • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · simp [← ht0]; linarith
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · simp [ht1]; linarith
      · have h1t : 0 < 1 - (t : ℝ) := by linarith
        nlinarith
  have hjoined : ∀ z ∈ U₁, JoinedIn U₁ 2 z := by
    intro z hz
    refine JoinedIn.symm ?_
    have hzU : z ∈ U := hz.1
    have hzne : z ≠ 1 := hz.2
    by_cases him : z.im = 0
    · by_cases hre : 1 < z.re
      · refine seg_U₁ z 2 hzU h2U.1 fun t ht heq => ?_
        have hre_eq := congrArg Complex.re heq
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.re_ofNat, Complex.one_re] at hre_eq
        rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
        · norm_num at hre_eq
        · have h1t : 0 < 1 - t := by linarith
          nlinarith [ht.1]
      · have hz_lt : z.re < 1 := lt_of_le_of_ne (le_of_not_gt hre) fun h =>
          hzne (Complex.ext h him)
        have h1 : JoinedIn U₁ z (1 + Complex.I) := by
          refine seg_U₁ z (1 + Complex.I) hzU h1IU.1 fun t ht heq => ?_
          have him_eq := congrArg Complex.im heq
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.I_im, Complex.one_im, him,
            mul_zero] at him_eq
          rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
          · simp at heq
            exact hzne heq
          · linarith
        have h2 : JoinedIn U₁ (1 + Complex.I) 2 := by
          refine seg_U₁ (1 + Complex.I) 2 h1IU.1 h2U.1 fun t ht heq => ?_
          have him_eq := congrArg Complex.im heq
          simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, Complex.I_im, Complex.one_im,
            Complex.im_ofNat, mul_zero] at him_eq
          rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
          · norm_num at heq
          · linarith
        exact h1.trans h2
    · refine seg_U₁ z 2 hzU h2U.1 fun t ht heq => ?_
      have him_eq := congrArg Complex.im heq
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.im_ofNat, mul_zero,
        Complex.one_im] at him_eq
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · norm_num at heq
      · have h1t : 1 - t ≠ 0 := by linarith
        exact him ((mul_eq_zero.mp him_eq).resolve_left h1t)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B hA hB hU hdisj
  have hwalk : ∀ X Y : Set ℂ, IsOpen X → IsOpen Y → U₁ ⊆ X ∪ Y → U₁ ∩ (X ∩ Y) = ∅ →
      (2 : ℂ) ∈ X → U₁ ⊆ X := by
    intro X Y hX hY hUXY hXY h2X y hy
    obtain ⟨γ, hγ⟩ := hjoined y hy
    have hconn : IsPreconnected (Set.range γ) := (isConnected_range γ.continuous).isPreconnected
    have hsub : Set.range γ ⊆ X ∪ Y := by
      rintro _ ⟨t, rfl⟩
      exact hUXY (hγ t)
    have hdisj' : Set.range γ ∩ (X ∩ Y) = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨t, rfl⟩ hwX hwY
      exact Set.eq_empty_iff_forall_notMem.mp hXY _ ⟨hγ t, hwX, hwY⟩
    rcases (isPreconnected_iff_subset_of_disjoint.mp hconn) X Y hX hY hsub hdisj' with hX' | hY'
    · exact hX' ⟨1, γ.target⟩
    · exfalso
      exact Set.eq_empty_iff_forall_notMem.mp hXY 2 ⟨h2U, h2X, hY' ⟨0, γ.source⟩⟩
  rcases hU h2U with h2A | h2B
  · exact Or.inl (hwalk A B hA hB hU hdisj h2A)
  · refine Or.inr (hwalk B A hB hA (by rw [Set.union_comm]; exact hU) ?_ h2B)
    rw [Set.inter_comm B A]
    exact hdisj

private def Ik (k n : ℕ) (s : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    ((t * (1 - t) / 2 : ℝ) : ℂ) *
      (((-Real.log (n + 1 + t) : ℝ) : ℂ) ^ k) *
      ((n + 1 + t : ℝ) : ℂ) ^ (-(s + 2))

private lemma base_ne_zero (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : ((n + 1 + t : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (by linarith : (0 : ℝ) < n + 1 + t).ne'

private lemma norm_cpow_of_pos {r : ℝ} (hr : 0 < r) (w : ℂ) :
    ‖(r : ℂ) ^ w‖ = r ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hr w

private lemma integrand_hasDerivAt (k n : ℕ) (t : ℝ) (ht : 0 ≤ t) (s : ℂ) :
    HasDerivAt
      (fun z : ℂ => ((t * (1 - t) / 2 : ℝ) : ℂ) *
        (((-Real.log (n + 1 + t) : ℝ) : ℂ) ^ k) *
        ((n + 1 + t : ℝ) : ℂ) ^ (-(z + 2)))
      (((t * (1 - t) / 2 : ℝ) : ℂ) *
        (((-Real.log (n + 1 + t) : ℝ) : ℂ) ^ (k + 1)) *
        ((n + 1 + t : ℝ) : ℂ) ^ (-(s + 2))) s := by
  have hpos : 0 < n + 1 + t := by linarith
  have hne : ((n + 1 + t : ℝ) : ℂ) ≠ 0 := base_ne_zero n t ht
  have hexp : HasDerivAt (fun z : ℂ => ((n + 1 + t : ℝ) : ℂ) ^ (-(z + 2)))
      (((n + 1 + t : ℝ) : ℂ) ^ (-(s + 2)) * Complex.log ((n + 1 + t : ℝ) : ℂ) * (-1)) s := by
    have hinner : HasDerivAt (fun z : ℂ => -(z + 2)) (-1) s := by
      have hid : HasDerivAt (fun z : ℂ => z) 1 s := hasDerivAt_id s
      simpa using (hid.fun_add (hasDerivAt_const s 2)).fun_neg
    exact (HasDerivAt.const_cpow (c := ((n + 1 + t : ℝ) : ℂ)) hinner (Or.inl hne))
  have hmul := hexp.const_mul (((t * (1 - t) / 2 : ℝ) : ℂ) *
    (((-Real.log (n + 1 + t) : ℝ) : ℂ) ^ k))
  refine hmul.congr_deriv ?_
  have hlog : Complex.log ((n + 1 + t : ℝ) : ℂ) = ((Real.log (n + 1 + t) : ℝ) : ℂ) :=
    (Complex.ofReal_log hpos.le).symm
  rw [hlog, pow_succ]
  push_cast
  ring

private lemma log_le_four_rpow {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have hy0 : 0 < y := by linarith
  have h1 : Real.log (y ^ (1 / 4 : ℝ)) ≤ y ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy0 _)
  rw [Real.log_rpow hy0] at h1
  linarith

private lemma majorant_summable (k : ℕ) (hk : k ≤ 2) :
    Summable (fun n : ℕ => (1 / 8 : ℝ) * (Real.log (n + 2 : ℝ)) ^ k *
      (n + 1 : ℝ) ^ (-(9 / 4 : ℝ))) := by
  have hbound : ∀ n : ℕ,
      (1 / 8 : ℝ) * (Real.log (n + 2 : ℝ)) ^ k * (n + 1 : ℝ) ^ (-(9 / 4 : ℝ)) ≤
        8 * (1 / ((n + 1 : ℝ) ^ (7 / 4 : ℝ))) := by
    intro n
    have hn1 : (1 : ℝ) ≤ n + 1 := by linarith
    have hn2 : (1 : ℝ) ≤ n + 2 := by linarith
    have hlog_nn : 0 ≤ Real.log (n + 2 : ℝ) := Real.log_nonneg hn2
    have hlog : Real.log (n + 2 : ℝ) ≤ 4 * (n + 2 : ℝ) ^ (1 / 4 : ℝ) :=
      log_le_four_rpow hn2
    have hpow_le : (Real.log (n + 2 : ℝ)) ^ k ≤ (4 * (n + 2 : ℝ) ^ (1 / 4 : ℝ)) ^ k :=
      pow_le_pow_left₀ hlog_nn hlog k
    have h4k : (4 : ℝ) ^ k ≤ 16 := by
      have : (4 : ℝ) ^ k ≤ 4 ^ 2 := pow_le_pow_right₀ (by norm_num) hk
      norm_num at this ⊢
      exact this
    have hn2_le : (n + 2 : ℝ) ≤ 2 * (n + 1 : ℝ) := by linarith
    have hrpow_k : ((n + 2 : ℝ) ^ (1 / 4 : ℝ)) ^ k ≤ (n + 2 : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n + 2 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.one_le_rpow hn2 (by norm_num)
      calc
        ((n + 2 : ℝ) ^ (1 / 4 : ℝ)) ^ k ≤ ((n + 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_right₀ h1 hk
        _ = (n + 2 : ℝ) ^ ((1 / 4 : ℝ) * 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
        _ = (n + 2 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
    have hrpow_2 : (n + 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (n + 1 : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        (n + 2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * (n + 1 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) hn2_le (by norm_num)
        _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (n + 1 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (by linarith)
        _ ≤ 2 * (n + 1 : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr
          calc
            (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
    have hrpow_comb : (n + 1 : ℝ) ^ (1 / 2 : ℝ) * (n + 1 : ℝ) ^ (-(9 / 4 : ℝ)) =
        1 / ((n + 1 : ℝ) ^ (7 / 4 : ℝ)) := by
      rw [← Real.rpow_add (by linarith), show (1 / 2 : ℝ) + -(9 / 4 : ℝ) = -(7 / 4 : ℝ) by norm_num,
        Real.rpow_neg (by linarith), one_div]
    calc
      (1 / 8 : ℝ) * (Real.log (n + 2 : ℝ)) ^ k * (n + 1 : ℝ) ^ (-(9 / 4 : ℝ))
          ≤ (1 / 8 : ℝ) * ((4 : ℝ) ^ k * ((n + 2 : ℝ) ^ (1 / 4 : ℝ)) ^ k) *
              (n + 1 : ℝ) ^ (-(9 / 4 : ℝ)) := by
            gcongr
            simpa [mul_pow] using hpow_le
      _ ≤ (1 / 8 : ℝ) * (16 * (2 * (n + 1 : ℝ) ^ (1 / 2 : ℝ))) *
            (n + 1 : ℝ) ^ (-(9 / 4 : ℝ)) := by
          gcongr
          exact hrpow_k.trans hrpow_2
      _ = 4 * ((n + 1 : ℝ) ^ (1 / 2 : ℝ) * (n + 1 : ℝ) ^ (-(9 / 4 : ℝ))) := by ring
      _ ≤ 8 * (1 / ((n + 1 : ℝ) ^ (7 / 4 : ℝ))) := by
          rw [hrpow_comb]
          have : (0 : ℝ) ≤ 1 / (n + 1 : ℝ) ^ (7 / 4 : ℝ) := by positivity
          linarith
  have hsum : Summable (fun n : ℕ => 8 * (1 / ((n + 1 : ℝ) ^ (7 / 4 : ℝ)))) := by
    refine Summable.mul_left 8 ?_
    exact_mod_cast (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 7 / 4))
  refine Summable.of_nonneg_of_le (fun n => ?_) hbound hsum
  have h1 : 0 ≤ Real.log (n + 2 : ℝ) := Real.log_nonneg (by linarith)
  positivity

private lemma norm_Ik_le_majorant (k n : ℕ) {s : ℂ} (hs : s ∈ U) :
    ‖Ik k n s‖ ≤ (1 / 8 : ℝ) * (Real.log (n + 2 : ℝ)) ^ k * (n + 1 : ℝ) ^ (-(9 / 4 : ℝ)) := by
  have hs_re : (1 / 4 : ℝ) < s.re := hs
  have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖((t * (1 - t) / 2 : ℝ) : ℂ) *
        (((-Real.log (n + 1 + t) : ℝ) : ℂ) ^ k) *
        ((n + 1 + t : ℝ) : ℂ) ^ (-(s + 2))‖ ≤
        (1 / 8 : ℝ) * (Real.log (n + 2 : ℝ)) ^ k * (n + 1 : ℝ) ^ (-(9 / 4 : ℝ)) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have hpos : 0 < n + 1 + t := by linarith
    have hpoly : ‖((t * (1 - t) / 2 : ℝ) : ℂ)‖ ≤ 1 / 8 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
      nlinarith [sq_nonneg (t - 1 / 2)]
    have hlog : ‖((-Real.log (n + 1 + t) : ℝ) : ℂ) ^ k‖ ≤ (Real.log (n + 2 : ℝ)) ^ k := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonpos (neg_nonpos.mpr (Real.log_nonneg (by linarith))),
        neg_neg]
      exact pow_le_pow_left₀ (Real.log_nonneg (by linarith))
        (Real.log_le_log hpos (by linarith)) k
    have hpow : ‖((n + 1 + t : ℝ) : ℂ) ^ (-(s + 2))‖ ≤ (n + 1 : ℝ) ^ (-(9 / 4 : ℝ)) := by
      rw [norm_cpow_of_pos hpos]
      have hre : (-(s + 2)).re = -(s.re + 2) := by simp
      rw [hre]
      calc
        (n + 1 + t : ℝ) ^ (-(s.re + 2))
            ≤ (n + 1 + t : ℝ) ^ (-(9 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (n + 1 : ℝ) ^ (-(9 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hpoly hlog (by positivity) (by norm_num)) hpow
      (by positivity) (by
        have : 0 ≤ Real.log (n + 2 : ℝ) := Real.log_nonneg (by linarith)
        positivity)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simpa [sub_zero, mul_one, Ik] using hnorm

private lemma Ik_hasDerivAt (k n : ℕ) {s : ℂ} (hs : s ∈ U) :
    HasDerivAt (Ik k n) (Ik (k + 1) n s) s := by
  let F : ℂ → ℝ → ℂ := fun z t =>
    ((t * (1 - t) / 2 : ℝ) : ℂ) *
      (((-Real.log (n + 1 + t) : ℝ) : ℂ) ^ k) *
      ((n + 1 + t : ℝ) : ℂ) ^ (-(z + 2))
  let F' : ℂ → ℝ → ℂ := fun z t =>
    ((t * (1 - t) / 2 : ℝ) : ℂ) *
      (((-Real.log (n + 1 + t) : ℝ) : ℂ) ^ (k + 1)) *
      ((n + 1 + t : ℝ) : ℂ) ^ (-(z + 2))
  have hmeas_fn : ∀ (m : ℕ) (z : ℂ), AEStronglyMeasurable
      (fun t => ((t * (1 - t) / 2 : ℝ) : ℂ) *
        (((-Real.log (n + 1 + t) : ℝ) : ℂ) ^ m) *
        ((n + 1 + t : ℝ) : ℂ) ^ (-(z + 2))) (volume.restrict (Ι 0 1)) := by
    intro m z
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_uIoc
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hpos : 0 < n + 1 + t := by linarith [ht.1]
    refine ((ContinuousAt.mul ?_ ?_).mul ?_).continuousWithinAt
    · exact Complex.continuous_ofReal.continuousAt.comp (by fun_prop)
    · refine ContinuousAt.pow ?_ m
      exact Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_log hpos.ne').comp (by fun_prop)).neg
    · exact ContinuousAt.cpow (Complex.continuous_ofReal.continuousAt.comp (by fun_prop))
        continuousAt_const (by rw [Complex.mem_slitPlane_iff]; left; exact_mod_cast hpos)
  have hF_int : IntervalIntegrable (F s) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (ContinuousOn.integrableOn_Icc (fun t ht => ?_)).mono_set Set.Ioc_subset_Icc_self
    have hpos : 0 < n + 1 + t := by linarith [ht.1]
    refine ((ContinuousAt.mul ?_ ?_).mul ?_).continuousWithinAt
    · exact Complex.continuous_ofReal.continuousAt.comp (by fun_prop)
    · refine ContinuousAt.pow ?_ k
      exact Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_log hpos.ne').comp (by fun_prop)).neg
    · exact ContinuousAt.cpow (Complex.continuous_ofReal.continuousAt.comp (by fun_prop))
        continuousAt_const (by rw [Complex.mem_slitPlane_iff]; left; exact_mod_cast hpos)
  have hbound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ z ∈ U,
      ‖F' z t‖ ≤ (1 / 8 : ℝ) * (Real.log (n + 2 : ℝ)) ^ (k + 1) * (n + 1 : ℝ) ^ (-(9 / 4 : ℝ)) := by
    refine Filter.Eventually.of_forall fun t ht z hz => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hz_re : (1 / 4 : ℝ) < z.re := hz
    have hpos : 0 < n + 1 + t := by linarith [ht.1]
    have hpoly : ‖((t * (1 - t) / 2 : ℝ) : ℂ)‖ ≤ 1 / 8 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [ht.1, ht.2])]
      nlinarith [sq_nonneg (t - 1 / 2)]
    have hlog : ‖((-Real.log (n + 1 + t) : ℝ) : ℂ) ^ (k + 1)‖ ≤
        (Real.log (n + 2 : ℝ)) ^ (k + 1) := by
      rw [norm_pow, Complex.norm_real,
        Real.norm_of_nonpos (neg_nonpos.mpr (Real.log_nonneg (by linarith [ht.1]))), neg_neg]
      exact pow_le_pow_left₀ (Real.log_nonneg (by linarith [ht.1]))
        (Real.log_le_log hpos (by linarith [ht.2])) (k + 1)
    have hpow : ‖((n + 1 + t : ℝ) : ℂ) ^ (-(z + 2))‖ ≤ (n + 1 : ℝ) ^ (-(9 / 4 : ℝ)) := by
      rw [norm_cpow_of_pos hpos]
      have hre : (-(z + 2)).re = -(z.re + 2) := by simp
      rw [hre]
      calc
        (n + 1 + t : ℝ) ^ (-(z.re + 2))
            ≤ (n + 1 + t : ℝ) ^ (-(9 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) (by linarith)
        _ ≤ (n + 1 : ℝ) ^ (-(9 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [ht.1]) (by norm_num)
    dsimp only [F']
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul hpoly hlog (by positivity) (by norm_num)) hpow
      (by positivity) (by
        have : 0 ≤ Real.log (n + 2 : ℝ) := Real.log_nonneg (by linarith)
        positivity)
  have hdiff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ z ∈ U, HasDerivAt (fun w => F w t) (F' z t) z := by
    refine Filter.Eventually.of_forall fun t ht z _ => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact integrand_hasDerivAt k n t ht.1.le z
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (U_isOpen.mem_nhds hs) (Filter.Eventually.of_forall (hmeas_fn k)) hF_int (hmeas_fn (k + 1) s)
    hbound intervalIntegrable_const hdiff).2

private def Jk (k : ℕ) (s : ℂ) : ℂ := ∑' n : ℕ, Ik k n s

private lemma Jk_hasDerivAt {k : ℕ} (hk : k ≤ 1) {s : ℂ} (hs : s ∈ U) :
    HasDerivAt (Jk k) (Jk (k + 1) s) s := by
  have hsum : Summable (fun n : ℕ => Ik k n (2 : ℂ)) := by
    refine Summable.of_norm_bounded (majorant_summable k (by omega)) fun n => ?_
    exact norm_Ik_le_majorant k n (by simp [U]; norm_num)
  exact hasDerivAt_tsum_of_isPreconnected
    (majorant_summable (k + 1) (by omega)) U_isOpen U_isPreconnected
    (fun n z hz => Ik_hasDerivAt k n hz)
    (fun n z hz => norm_Ik_le_majorant (k + 1) n hz)
    (by simp [U]; norm_num : (2 : ℂ) ∈ U) hsum hs

private def zeta0Model (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) + s * (s + 1) * Jk 0 s

private lemma zeta0Model_hasDerivAt {s : ℂ} (hs : s ∈ U) :
    HasDerivAt zeta0Model ((2 * s + 1) * Jk 0 s + s * (s + 1) * Jk 1 s) s := by
  have hid : HasDerivAt (fun z : ℂ => z) 1 s := hasDerivAt_id s
  have h1 : HasDerivAt (fun z : ℂ => z * (z + 1)) (1 * (s + 1) + s * 1) s :=
    hid.fun_mul ((hid.fun_add (hasDerivAt_const s 1)).congr_deriv (by ring))
  have h2 := h1.fun_mul (Jk_hasDerivAt (by norm_num : 0 ≤ 1) hs)
  have h3 := (hasDerivAt_const s (1 / 2 : ℂ)).fun_add h2
  refine h3.congr_deriv ?_
  ring

private lemma zeta0Model_differentiableOn : DifferentiableOn ℂ zeta0Model U :=
  fun _ hs => (zeta0Model_hasDerivAt hs).differentiableAt.differentiableWithinAt

private lemma zeta0Model_deriv {s : ℂ} (hs : s ∈ U) :
    deriv zeta0Model s = (2 * s + 1) * Jk 0 s + s * (s + 1) * Jk 1 s :=
  (zeta0Model_hasDerivAt hs).deriv

private lemma zeta0Model_deriv2 {s : ℂ} (hs : s ∈ U) :
    deriv (deriv zeta0Model) s =
      2 * Jk 0 s + 2 * (2 * s + 1) * Jk 1 s + s * (s + 1) * Jk 2 s := by
  have heq : EqOn (deriv zeta0Model)
      (fun z : ℂ => (2 * z + 1) * Jk 0 z + z * (z + 1) * Jk 1 z) U :=
    fun _ hz => zeta0Model_deriv hz
  have hid : HasDerivAt (fun z : ℂ => z) 1 s := hasDerivAt_id s
  have ha : HasDerivAt (fun z : ℂ => 2 * z + 1) 2 s := by
    have := (hid.const_mul 2).fun_add (hasDerivAt_const s 1)
    simpa using this
  have hb : HasDerivAt (fun z : ℂ => z * (z + 1)) (2 * s + 1) s := by
    have := hid.fun_mul (hid.fun_add (hasDerivAt_const s 1))
    refine this.congr_deriv ?_
    ring
  have hd : HasDerivAt (fun z : ℂ => (2 * z + 1) * Jk 0 z + z * (z + 1) * Jk 1 z)
      (2 * Jk 0 s + 2 * (2 * s + 1) * Jk 1 s + s * (s + 1) * Jk 2 s) s := by
    have h1 := ha.fun_mul (Jk_hasDerivAt (by norm_num : 0 ≤ 1) hs)
    have h2 := hb.fun_mul (Jk_hasDerivAt (by norm_num : 1 ≤ 1) hs)
    refine (h1.fun_add h2).congr_deriv ?_
    ring
  exact (hd.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (U_isOpen.mem_nhds hs))).deriv

private lemma euler_maclaurin_term (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    s * (s + 1) * Ik 0 n s =
      ((1 / 2 : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-s) + (1 / 2 : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) +
      (((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) := by
  have hs1 : s - 1 ≠ 0 := by intro h; have : s = 1 := sub_eq_zero.mp h; rw [this] at hs; simp at hs
  let A : ℝ → ℂ := fun t =>
    (-s / 2) * ((t * (1 - t) : ℝ) : ℂ) * ((n + 1 + t : ℝ) : ℂ) ^ (-(s + 1)) +
    ((t - 1 / 2 : ℝ) : ℂ) * ((n + 1 + t : ℝ) : ℂ) ^ (-s) +
    (s - 1)⁻¹ * ((n + 1 + t : ℝ) : ℂ) ^ (1 - s)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt A (s * (s + 1) * ((t * (1 - t) / 2 : ℝ) : ℂ) *
        ((n + 1 + t : ℝ) : ℂ) ^ (-(s + 2))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < n + 1 + t := by linarith [ht.1]
    have hpow : ∀ w : ℂ, HasDerivAt (fun x : ℝ => ((n + 1 + x : ℝ) : ℂ) ^ w)
        (w * ((n + 1 + t : ℝ) : ℂ) ^ (w - 1)) t := by
      intro w
      have hlin : HasDerivAt (fun x : ℝ => (n : ℝ) + 1 + x) 1 t := by
        simpa using (hasDerivAt_const t ((n : ℝ) + 1)).fun_add (hasDerivAt_id t)
      have hlog : HasDerivAt (fun x : ℝ => Real.log ((n : ℝ) + 1 + x)) (1 / ((n : ℝ) + 1 + t)) t := by
        have hcomp : HasDerivAt (fun x : ℝ => Real.log ((n : ℝ) + 1 + x))
            (((n : ℝ) + 1 + t)⁻¹ * 1) t :=
          (Real.hasDerivAt_log hpos.ne').comp t hlin
        exact hcomp.congr_deriv (by simp [one_div])
      have hlogC : HasDerivAt (fun x : ℝ => ((Real.log ((n : ℝ) + 1 + x) : ℝ) : ℂ))
          (((1 / ((n : ℝ) + 1 + t) : ℝ) : ℂ)) t := by
        have hcomp : HasDerivAt (fun x : ℝ => ((Real.log ((n : ℝ) + 1 + x) : ℝ) : ℂ))
            (Complex.ofRealCLM (1 / ((n : ℝ) + 1 + t))) t :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hlog
        exact hcomp.congr_deriv (by simp)
      have hexp := (hlogC.mul_const w).cexp
      have hev : (fun x : ℝ => Complex.exp (((Real.log ((n : ℝ) + 1 + x) : ℝ) : ℂ) * w)) =ᶠ[𝓝 t]
          (fun x : ℝ => ((n + 1 + x : ℝ) : ℂ) ^ w) := by
        have hopen : {x : ℝ | 0 < (n : ℝ) + 1 + x} ∈ 𝓝 t :=
          (isOpen_lt continuous_const (by fun_prop)).mem_nhds hpos
        filter_upwards [hopen] with x hx
        have hne_x : ((n + 1 + x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
        rw [Complex.cpow_def_of_ne_zero hne_x, ← Complex.ofReal_log hx.le]
      refine (hexp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
      have hne_t : ((n + 1 + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [Complex.ofReal_log hpos.le, ← Complex.cpow_def_of_ne_zero hne_t]
      have hdiv : ((n + 1 + t : ℝ) : ℂ) ^ (w - 1) =
          ((n + 1 + t : ℝ) : ℂ) ^ w * ((n + 1 + t : ℝ) : ℂ)⁻¹ := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ hne_t, Complex.cpow_neg_one]
      rw [hdiv]
      push_cast
      ring
    have hp1 : HasDerivAt (fun x : ℝ => ((x * (1 - x) : ℝ) : ℂ)) (((1 - 2 * t : ℝ) : ℂ)) t := by
      have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have hreal : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * t) t := by
        have := hid.fun_mul ((hasDerivAt_const t 1).fun_sub hid)
        refine this.congr_deriv ?_
        ring
      have hcomp : HasDerivAt (fun x : ℝ => ((x * (1 - x) : ℝ) : ℂ))
          (Complex.ofRealCLM (1 - 2 * t)) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hreal
      exact hcomp.congr_deriv (by simp)
    have hp2 : HasDerivAt (fun x : ℝ => ((x - 1 / 2 : ℝ) : ℂ)) 1 t := by
      have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      have hreal : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 t := by
        simpa using hid.fun_sub (hasDerivAt_const t (1 / 2 : ℝ))
      have hcomp : HasDerivAt (fun x : ℝ => ((x - 1 / 2 : ℝ) : ℂ))
          (Complex.ofRealCLM 1) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hreal
      exact hcomp.congr_deriv (by simp)
    have hterm1 := (hp1.const_mul (-s / 2)).fun_mul (hpow (-(s + 1)))
    have hterm2 := hp2.fun_mul (hpow (-s))
    have hterm3 := (hpow (1 - s)).const_mul (s - 1)⁻¹
    refine ((hterm1.fun_add hterm2).fun_add hterm3).congr_deriv ?_
    have he1 : -(s + 1) - 1 = -(s + 2) := by ring
    have he2 : -s - 1 = -(s + 1) := by ring
    have he3 : 1 - s - 1 = -s := by ring
    rw [he1, he2, he3]
    push_cast
    field_simp [hs1]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => s * (s + 1) * ((t * (1 - t) / 2 : ℝ) : ℂ) *
      ((n + 1 + t : ℝ) : ℂ) ^ (-(s + 2))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (fun t ht => ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < n + 1 + t := by linarith [ht.1]
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const
      (Complex.continuous_ofReal.continuousAt.comp (by fun_prop))) ?_
    exact ContinuousAt.cpow (Complex.continuous_ofReal.continuousAt.comp (by fun_prop))
      continuousAt_const (by rw [Complex.mem_slitPlane_iff]; left; exact_mod_cast hpos)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hmul_int : s * (s + 1) * Ik 0 n s =
      ∫ t in (0 : ℝ)..1, s * (s + 1) * ((t * (1 - t) / 2 : ℝ) : ℂ) *
        ((n + 1 + t : ℝ) : ℂ) ^ (-(s + 2)) := by
    simp only [Ik, pow_zero, mul_one, ← intervalIntegral.integral_const_mul, mul_assoc]
  rw [hmul_int, hftc]
  dsimp only [A]
  push_cast
  have h0_eq : ((n : ℂ) + 1 + 0) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
  have h1_eq : ((n : ℂ) + 1 + 1) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
  rw [h0_eq, h1_eq]
  simp only [Nat.cast_add, Nat.cast_ofNat]
  field_simp [hs1]
  ring

private lemma riemannZeta_sub_eq_zeta0Model :
    EqOn (fun s : ℂ => riemannZeta s - (s - 1)⁻¹) zeta0Model U₁ := by
  have hU_an1 : AnalyticOnNhd ℂ (fun s : ℂ => riemannZeta s - (s - 1)⁻¹) U₁ := by
    have hdiff : DifferentiableOn ℂ (fun w : ℂ => riemannZeta w - (w - 1)⁻¹) U₁ := by
      intro w hw
      have hne : w ≠ 1 := by simpa [U₁] using hw.2
      have hsub_diff : DifferentiableAt ℂ (fun z : ℂ => z - (1 : ℂ)) w :=
        (differentiableAt_id : DifferentiableAt ℂ (fun z : ℂ => z) w).fun_sub
          (differentiableAt_const (1 : ℂ))
      exact ((differentiableAt_riemannZeta hne).sub
        (hsub_diff.inv (sub_ne_zero.mpr hne))).differentiableWithinAt
    exact hdiff.analyticOnNhd U₁_isOpen
  have hU_an2 : AnalyticOnNhd ℂ zeta0Model U₁ :=
    (zeta0Model_differentiableOn.mono Set.sdiff_subset).analyticOnNhd U₁_isOpen
  refine hU_an1.eqOn_of_preconnected_of_eventuallyEq hU_an2 U₁_isPreconnected
    (by simp [U₁, U]; norm_num : (2 : ℂ) ∈ U₁) ?_
  have hopen_re : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  refine Filter.eventuallyEq_of_mem (hopen_re.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)) ?_
  intro s hs
  dsimp only
  have hs_re : (1 : ℝ) < s.re := hs
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs_re]
  have hsum_I : Summable (fun n : ℕ => s * (s + 1) * Ik 0 n s) := by
    refine Summable.mul_left (s * (s + 1)) ?_
    have hsU : s ∈ U := show (1 / 4 : ℝ) < s.re by linarith
    refine Summable.of_norm_bounded (majorant_summable 0 (by norm_num)) fun n => ?_
    exact norm_Ik_le_majorant 0 n hsU
  have hsum_Z : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
    simpa [one_div] using (_root_.summable_nat_add_iff 1).mpr
      (Complex.summable_one_div_nat_cpow.mpr hs_re)
  have htend_I : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, s * (s + 1) * Ik 0 n s)
      atTop (𝓝 (s * (s + 1) * Jk 0 s)) := by
    simpa [Jk, tsum_mul_left] using hsum_I.hasSum.tendsto_sum_nat
  have htend_Z : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s)
      atTop (𝓝 (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s)) :=
    hsum_Z.hasSum.tendsto_sum_nat
  have hsum_eq : ∀ N : ℕ,
      (1 / 2 : ℂ) + ∑ n ∈ Finset.range N, s * (s + 1) * Ik 0 n s =
        (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) - (s - 1)⁻¹ +
        (1 / 2 : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) +
        ((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1) := by
    intro N
    have h1 : ∑ n ∈ Finset.range N, s * (s + 1) * Ik 0 n s =
        (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) -
        (1 / 2 : ℂ) * (1 - ((N + 1 : ℕ) : ℂ) ^ (-s)) +
        (((N + 1 : ℕ) : ℂ) ^ (1 - s) - 1) / (s - 1) := by
      have hterm : ∑ n ∈ Finset.range N, s * (s + 1) * Ik 0 n s =
          ∑ n ∈ Finset.range N,
            (((n + 1 : ℕ) : ℂ) ^ (-s) -
              (1 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) +
              (((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [euler_maclaurin_term n hs_re]
        ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have htel1 : ∑ n ∈ Finset.range N,
          (1 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
          (1 / 2 : ℂ) * (1 - ((N + 1 : ℕ) : ℂ) ^ (-s)) := by
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.sum_range_sub' (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-s)) N
        simpa [Nat.cast_add, add_assoc] using this
      have htel2 : ∑ n ∈ Finset.range N,
          (((n + 2 : ℕ) : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) =
          (((N + 1 : ℕ) : ℂ) ^ (1 - s) - 1) / (s - 1) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        congr 1
        have := Finset.sum_range_sub (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (1 - s)) N
        simpa [Nat.cast_add, add_assoc] using this
      rw [htel1, htel2]
    rw [h1]
    have hpow : ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s) =
        ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.cpow_neg, one_div]
      push_cast
      rfl
    rw [hpow, one_div]
    ring
  have htend_N1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ N : ℕ, ‖((N + 1 : ℕ) : ℂ) ^ (-s)‖ = ((N + 1 : ℝ) ^ s.re)⁻¹ := by
      intro N
      rw [← Complex.ofReal_natCast, norm_cpow_of_pos (by positivity), Complex.neg_re,
        Real.rpow_neg (by positivity)]
      norm_cast
    simp_rw [hnorm]
    exact ((tendsto_rpow_atTop (by linarith : 0 < s.re)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have htend_N2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ N : ℕ, ‖((N + 1 : ℕ) : ℂ) ^ (1 - s)‖ = ((N + 1 : ℝ) ^ (s.re - 1))⁻¹ := by
      intro N
      rw [← Complex.ofReal_natCast, norm_cpow_of_pos (by positivity), Complex.sub_re,
        Complex.one_re, show (1 - s.re : ℝ) = -(s.re - 1) by ring, Real.rpow_neg (by positivity)]
      norm_cast
    simp_rw [hnorm]
    exact ((tendsto_rpow_atTop (by linarith : 0 < s.re - 1)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have hlhs : Tendsto (fun N : ℕ => (1 / 2 : ℂ) + ∑ n ∈ Finset.range N, s * (s + 1) * Ik 0 n s)
      atTop (𝓝 (zeta0Model s)) :=
    tendsto_const_nhds.add htend_I
  have hrhs : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) - (s - 1)⁻¹ +
      (1 / 2 : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) +
      ((N + 1 : ℕ) : ℂ) ^ (1 - s) / (s - 1))
      atTop (𝓝 ((∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s) - (s - 1)⁻¹)) := by
    have hlim := ((htend_Z.sub (tendsto_const_nhds (x := (s - 1)⁻¹))).add
      (htend_N1.const_mul (1 / 2 : ℂ))).add (htend_N2.div_const (s - 1))
    simpa using hlim
  exact (tendsto_nhds_unique (hlhs.congr hsum_eq) hrhs).symm

private lemma tail_integral_bound (k : ℕ) (hk : k ≤ 2) {x : ℝ} (hx : (1 / 4 : ℝ) < x) :
    ∑' n : ℕ, ‖Ik k n (x : ℂ)‖ ≤
      (1 / 8 : ℝ) * (k.factorial : ℝ) / (x + 1) ^ (k + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  have hterm : ∀ n : ℕ, ‖Ik k n (x : ℂ)‖ ≤
      (1 / 8 : ℝ) * ∫ u in (n + 1 : ℝ)..(n + 2 : ℝ), (Real.log u) ^ k * u ^ (-(x + 2)) := by
    intro n
    have hint : IntervalIntegrable
        (fun t : ℝ => ((t * (1 - t) / 2 : ℝ) : ℂ) *
          (((-Real.log (n + 1 + t) : ℝ) : ℂ) ^ k) *
          ((n + 1 + t : ℝ) : ℂ) ^ (-((x : ℂ) + 2))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable (fun t ht => ?_)
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos : 0 < n + 1 + t := by linarith [ht.1]
      refine ((ContinuousAt.mul ?_ ?_).mul ?_).continuousWithinAt
      · exact Complex.continuous_ofReal.continuousAt.comp (by fun_prop)
      · refine ContinuousAt.pow ?_ k
        exact Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_log hpos.ne').comp (by fun_prop)).neg
      · exact ContinuousAt.cpow (Complex.continuous_ofReal.continuousAt.comp (by fun_prop))
          continuousAt_const (by rw [Complex.mem_slitPlane_iff]; left; exact_mod_cast hpos)
    have hnorm_le : ‖Ik k n (x : ℂ)‖ ≤
        ∫ t in (0 : ℝ)..1,
          (1 / 8 : ℝ) * (Real.log (n + 1 + t)) ^ k * (n + 1 + t) ^ (-(x + 2)) := by
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      refine intervalIntegral.integral_mono_on zero_le_one hint.norm ?_ fun t ht => ?_
      · refine ContinuousOn.intervalIntegrable (fun t ht => ?_)
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hpos : 0 < n + 1 + t := by linarith [ht.1]
        refine ContinuousAt.continuousWithinAt ?_
        refine ContinuousAt.mul (ContinuousAt.mul continuousAt_const
          (ContinuousAt.pow ((Real.continuousAt_log hpos.ne').comp (by fun_prop)) k)) ?_
        exact ContinuousAt.rpow_const (by fun_prop) (Or.inl hpos.ne')
      · have hpos : 0 < n + 1 + t := by linarith [ht.1]
        have hpoly : ‖((t * (1 - t) / 2 : ℝ) : ℂ)‖ ≤ 1 / 8 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [ht.1, ht.2])]
          nlinarith [sq_nonneg (t - 1 / 2)]
        have hlog : ‖((-Real.log (n + 1 + t) : ℝ) : ℂ) ^ k‖ =
            (Real.log (n + 1 + t)) ^ k := by
          rw [norm_pow, Complex.norm_real,
            Real.norm_of_nonpos (neg_nonpos.mpr (Real.log_nonneg (by linarith [ht.1]))), neg_neg]
        have hpow : ‖((n + 1 + t : ℝ) : ℂ) ^ (-((x : ℂ) + 2))‖ =
            (n + 1 + t) ^ (-(x + 2)) := by
          rw [norm_cpow_of_pos hpos]
          simp
        rw [norm_mul, norm_mul, hlog, hpow]
        gcongr
        have : 0 ≤ Real.log (n + 1 + t) := Real.log_nonneg (by linarith [ht.1])
        positivity
    refine hnorm_le.trans_eq ?_
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    congr 1
    have := intervalIntegral.integral_comp_add_left
      (fun u : ℝ => (Real.log u) ^ k * u ^ (-(x + 2))) ((n : ℝ) + 1) (a := 0) (b := 1)
    simpa [add_zero, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] using this
  have hsum_Ik : Summable (fun n : ℕ => ‖Ik k n (x : ℂ)‖) :=
    (majorant_summable k hk).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => norm_Ik_le_majorant k n (by dsimp only [U]; simpa using hx))
  have hpartial : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ‖Ik k n (x : ℂ)‖ ≤
        (1 / 8 : ℝ) * ∫ u in (1 : ℝ)..(N + 1 : ℝ), (Real.log u) ^ k * u ^ (-(x + 2)) := by
    intro N
    calc
      ∑ n ∈ Finset.range N, ‖Ik k n (x : ℂ)‖
          ≤ ∑ n ∈ Finset.range N,
              (1 / 8 : ℝ) * ∫ u in (n + 1 : ℝ)..(n + 2 : ℝ), (Real.log u) ^ k * u ^ (-(x + 2)) :=
            Finset.sum_le_sum fun n _ => hterm n
      _ = (1 / 8 : ℝ) * ∑ n ∈ Finset.range N,
            ∫ u in (n + 1 : ℝ)..(n + 2 : ℝ), (Real.log u) ^ k * u ^ (-(x + 2)) := by
          rw [Finset.mul_sum]
      _ = (1 / 8 : ℝ) * ∫ u in (1 : ℝ)..(N + 1 : ℝ), (Real.log u) ^ k * u ^ (-(x + 2)) := by
          congr 1
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih, Nat.cast_add_one]
            rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
            rw [intervalIntegral.integral_add_adjacent_intervals]
            · refine ContinuousOn.intervalIntegrable (fun u hu => ?_)
              rw [Set.uIcc_of_le (by linarith)] at hu
              have hpos : 0 < u := by linarith [hu.1]
              exact ContinuousAt.continuousWithinAt ((ContinuousAt.pow (Real.continuousAt_log hpos.ne') k).mul
                (ContinuousAt.rpow_const continuousAt_id (Or.inl hpos.ne')))
            · refine ContinuousOn.intervalIntegrable (fun u hu => ?_)
              rw [Set.uIcc_of_le (by linarith)] at hu
              have hpos : 0 < u := by linarith [hu.1]
              exact ContinuousAt.continuousWithinAt ((ContinuousAt.pow (Real.continuousAt_log hpos.ne') k).mul
                (ContinuousAt.rpow_const continuousAt_id (Or.inl hpos.ne')))
  have hint_eval : ∀ R : ℝ, 1 ≤ R →
      ∫ u in (1 : ℝ)..R, (Real.log u) ^ k * u ^ (-(x + 2)) ≤
        (k.factorial : ℝ) / (x + 1) ^ (k + 1) := by
    intro R hR
    have hexact : ∀ m : ℕ, m ≤ 2 →
        ∃ P : ℝ → ℝ, (∀ u ∈ Set.uIcc (1 : ℝ) R,
          HasDerivAt P ((Real.log u) ^ m * u ^ (-(x + 2))) u) ∧
          P 1 = -((m.factorial : ℝ) / (x + 1) ^ (m + 1)) ∧ P R ≤ 0 := by
      intro m hm
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
      · refine ⟨fun u => -u ^ (-(x + 1)) / (x + 1), ?_, ?_, ?_⟩
        · intro u hu
          rw [Set.uIcc_of_le hR] at hu
          have hpos : 0 < u := by linarith [hu.1]
          have hd := ((hasDerivAt_id u).rpow_const (Or.inl hpos.ne') (p := -(x + 1))).neg.div_const (x + 1)
          refine hd.congr_deriv ?_
          have : -(x + 1) - 1 = -(x + 2) := by ring
          rw [this]
          simp only [pow_zero, one_mul, id_eq]
          field_simp [hx1.ne']
        · simp [Real.one_rpow, neg_div]
        · have : 0 ≤ R ^ (-(x + 1)) := Real.rpow_nonneg (by linarith) _
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr this) hx1.le
      · refine ⟨fun u => -(Real.log u / (x + 1) + 1 / (x + 1) ^ 2) * u ^ (-(x + 1)), ?_, ?_, ?_⟩
        · intro u hu
          rw [Set.uIcc_of_le hR] at hu
          have hpos : 0 < u := by linarith [hu.1]
          have hlog : HasDerivAt (fun v : ℝ => -(Real.log v / (x + 1) + 1 / (x + 1) ^ 2))
              (-(1 / u / (x + 1))) u := by
            have hd := (((Real.hasDerivAt_log hpos.ne').div_const (x + 1)).fun_add
              (hasDerivAt_const u (1 / (x + 1) ^ 2))).fun_neg
            simpa using hd
          have hpow := (hasDerivAt_id u).rpow_const (Or.inl hpos.ne') (p := -(x + 1))
          refine (hlog.fun_mul hpow).congr_deriv ?_
          have h1 : -(x + 1) - 1 = -(x + 2) := by ring
          have h2 : u ^ (-(x + 1)) / u = u ^ (-(x + 2)) := by
            rw [← Real.rpow_sub_one hpos.ne']
            ring_nf
          rw [h1]
          simp only [id_eq]
          calc
            -(1 / u / (x + 1)) * u ^ (-(x + 1)) +
                -(Real.log u / (x + 1) + 1 / (x + 1) ^ 2) *
                  (1 * -(x + 1) * u ^ (-(x + 2)))
                = -(u ^ (-(x + 1)) / u) / (x + 1) +
                    (Real.log u + 1 / (x + 1)) * u ^ (-(x + 2)) := by
                  field_simp [hx1.ne']
            _ = (Real.log u) ^ 1 * u ^ (-(x + 2)) := by
                  rw [h2, pow_one]
                  ring
        · simp [Real.log_one, Real.one_rpow]
        · have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR
          have hpow_nn : 0 ≤ R ^ (-(x + 1)) := Real.rpow_nonneg (by linarith) _
          have hfac : 0 ≤ Real.log R / (x + 1) + 1 / (x + 1) ^ 2 := by positivity
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hfac) hpow_nn
      · refine ⟨fun u => -((Real.log u) ^ 2 / (x + 1) + 2 * Real.log u / (x + 1) ^ 2 +
            2 / (x + 1) ^ 3) * u ^ (-(x + 1)), ?_, ?_, ?_⟩
        · intro u hu
          rw [Set.uIcc_of_le hR] at hu
          have hpos : 0 < u := by linarith [hu.1]
          have hlog : HasDerivAt (fun v : ℝ =>
              -((Real.log v) ^ 2 / (x + 1) + 2 * Real.log v / (x + 1) ^ 2 + 2 / (x + 1) ^ 3))
              (-(2 * Real.log u / u / (x + 1) + 2 / u / (x + 1) ^ 2)) u := by
            have hd1 := ((Real.hasDerivAt_log hpos.ne').pow 2).div_const (x + 1)
            have hd2 := ((Real.hasDerivAt_log hpos.ne').const_mul 2).div_const ((x + 1) ^ 2)
            have hd := ((hd1.fun_add hd2).fun_add (hasDerivAt_const u (2 / (x + 1) ^ 3))).fun_neg
            refine hd.congr_deriv ?_
            ring
          have hpow : HasDerivAt (fun v : ℝ => v ^ (-(x + 1)))
              ((-(x + 1)) * u ^ (-(x + 2)) * 1) u :=
            (hasDerivAt_id u).rpow_const (Or.inl hpos.ne') (p := -(x + 1)) |>.congr_deriv (by
              have : -(x + 1) - 1 = -(x + 2) := by ring
              rw [this]; simp)
          refine (hlog.fun_mul hpow).congr_deriv ?_
          have h2 : u ^ (-(x + 1)) / u = u ^ (-(x + 2)) := by
            rw [← Real.rpow_sub_one hpos.ne']
            congr 1
            ring
          calc
            -(2 * Real.log u / u / (x + 1) + 2 / u / (x + 1) ^ 2) * u ^ (-(x + 1)) +
                -((Real.log u) ^ 2 / (x + 1) + 2 * Real.log u / (x + 1) ^ 2 + 2 / (x + 1) ^ 3) *
                  ((-(x + 1)) * u ^ (-(x + 2)) * 1)
                = -(2 * Real.log u / (x + 1) + 2 / (x + 1) ^ 2) * (u ^ (-(x + 1)) / u) +
                    ((Real.log u) ^ 2 + 2 * Real.log u / (x + 1) + 2 / (x + 1) ^ 2) *
                      u ^ (-(x + 2)) := by
                  field_simp [hx1.ne']
            _ = (Real.log u) ^ 2 * u ^ (-(x + 2)) := by
                  rw [h2]
                  ring
        · simp [Real.log_one, Real.one_rpow, Nat.factorial]
        · have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR
          have hpow_nn : 0 ≤ R ^ (-(x + 1)) := Real.rpow_nonneg (by linarith) _
          have hfac : 0 ≤ (Real.log R) ^ 2 / (x + 1) + 2 * Real.log R / (x + 1) ^ 2 +
              2 / (x + 1) ^ 3 := by positivity
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hfac) hpow_nn
    obtain ⟨P, hP_deriv, hP1, hPR⟩ := hexact k hk
    have hintR : IntervalIntegrable (fun u : ℝ => (Real.log u) ^ k * u ^ (-(x + 2))) volume 1 R := by
      refine ContinuousOn.intervalIntegrable (fun u hu => ?_)
      rw [Set.uIcc_of_le hR] at hu
      have hpos : 0 < u := by linarith [hu.1]
      exact ContinuousAt.continuousWithinAt ((ContinuousAt.pow (Real.continuousAt_log hpos.ne') k).mul
        (ContinuousAt.rpow_const continuousAt_id (Or.inl hpos.ne')))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv hintR, hP1]
    linarith
  have hbound_N : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖Ik k n (x : ℂ)‖ ≤
      (1 / 8 : ℝ) * (k.factorial : ℝ) / (x + 1) ^ (k + 1) := by
    intro N
    calc
      ∑ n ∈ Finset.range N, ‖Ik k n (x : ℂ)‖
          ≤ (1 / 8 : ℝ) * ∫ u in (1 : ℝ)..(N + 1 : ℝ), (Real.log u) ^ k * u ^ (-(x + 2)) :=
            hpartial N
      _ ≤ (1 / 8 : ℝ) * ((k.factorial : ℝ) / (x + 1) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left (hint_eval (N + 1 : ℝ) (by linarith)) (by norm_num)
      _ = (1 / 8 : ℝ) * (k.factorial : ℝ) / (x + 1) ^ (k + 1) := by ring
  exact le_of_tendsto hsum_Ik.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hbound_N)

private lemma deriv_zeta0Model_norm_lt {x : ℝ} (hx : (1 / 4 : ℝ) < x) :
    ‖deriv zeta0Model (x : ℂ)‖ < 1 / 2 := by
  have hxU : (x : ℂ) ∈ U := by dsimp only [U]; simpa using hx
  rw [zeta0Model_deriv hxU]
  have hJ0 : ‖Jk 0 (x : ℂ)‖ ≤ (1 / 8 : ℝ) / (x + 1) := by
    have h := (norm_tsum_le_tsum_norm (majorant_summable 0 (by norm_num) |>.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => norm_Ik_le_majorant 0 n hxU))).trans
      (tail_integral_bound 0 (by norm_num) hx)
    simpa [Jk] using h
  have hJ1 : ‖Jk 1 (x : ℂ)‖ ≤ (1 / 8 : ℝ) / (x + 1) ^ 2 := by
    have h := (norm_tsum_le_tsum_norm (majorant_summable 1 (by norm_num) |>.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => norm_Ik_le_majorant 1 n hxU))).trans
      (tail_integral_bound 1 (by norm_num) hx)
    simpa [Jk] using h
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hn1 : ‖2 * (x : ℂ) + 1‖ = 2 * x + 1 := by
    rw [show 2 * (x : ℂ) + 1 = ((2 * x + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hn2 : ‖(x : ℂ) * ((x : ℂ) + 1)‖ = x * (x + 1) := by
    rw [show (x : ℂ) * ((x : ℂ) + 1) = ((x * (x + 1) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    ‖(2 * (x : ℂ) + 1) * Jk 0 (x : ℂ) + (x : ℂ) * ((x : ℂ) + 1) * Jk 1 (x : ℂ)‖
        ≤ ‖2 * (x : ℂ) + 1‖ * ‖Jk 0 (x : ℂ)‖ +
            ‖(x : ℂ) * ((x : ℂ) + 1)‖ * ‖Jk 1 (x : ℂ)‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ (2 * x + 1) * ((1 / 8 : ℝ) / (x + 1)) + x * (x + 1) * ((1 / 8 : ℝ) / (x + 1) ^ 2) := by
          rw [hn1, hn2]
          gcongr
    _ = (3 * x + 1) / (8 * (x + 1)) := by
          field_simp [hx1.ne']
          ring
    _ < 1 / 2 := by
          rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
          linarith

private lemma deriv2_zeta0Model_norm_lt {x : ℝ} (hx : (1 / 4 : ℝ) < x) :
    ‖deriv (deriv zeta0Model) (x : ℂ)‖ < 1 / 2 := by
  have hxU : (x : ℂ) ∈ U := by dsimp only [U]; simpa using hx
  rw [zeta0Model_deriv2 hxU]
  have hJ0 : ‖Jk 0 (x : ℂ)‖ ≤ (1 / 8 : ℝ) / (x + 1) := by
    have h := (norm_tsum_le_tsum_norm (majorant_summable 0 (by norm_num) |>.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => norm_Ik_le_majorant 0 n hxU))).trans
      (tail_integral_bound 0 (by norm_num) hx)
    simpa [Jk] using h
  have hJ1 : ‖Jk 1 (x : ℂ)‖ ≤ (1 / 8 : ℝ) / (x + 1) ^ 2 := by
    have h := (norm_tsum_le_tsum_norm (majorant_summable 1 (by norm_num) |>.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => norm_Ik_le_majorant 1 n hxU))).trans
      (tail_integral_bound 1 (by norm_num) hx)
    simpa [Jk] using h
  have hJ2 : ‖Jk 2 (x : ℂ)‖ ≤ (1 / 4 : ℝ) / (x + 1) ^ 3 := by
    have h := (norm_tsum_le_tsum_norm (majorant_summable 2 (by norm_num) |>.of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => norm_Ik_le_majorant 2 n hxU))).trans
      (tail_integral_bound 2 (by norm_num) hx)
    have hfac : (1 / 8 : ℝ) * ((2 : ℕ).factorial : ℝ) / (x + 1) ^ 3 = (1 / 4 : ℝ) / (x + 1) ^ 3 := by
      norm_num [Nat.factorial]
    exact h.trans_eq hfac
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have hn0 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hn1 : ‖2 * (2 * (x : ℂ) + 1)‖ = 2 * (2 * x + 1) := by
    rw [show 2 * (2 * (x : ℂ) + 1) = ((2 * (2 * x + 1) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hn2 : ‖(x : ℂ) * ((x : ℂ) + 1)‖ = x * (x + 1) := by
    rw [show (x : ℂ) * ((x : ℂ) + 1) = ((x * (x + 1) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc
    ‖2 * Jk 0 (x : ℂ) + 2 * (2 * (x : ℂ) + 1) * Jk 1 (x : ℂ) +
        (x : ℂ) * ((x : ℂ) + 1) * Jk 2 (x : ℂ)‖
        ≤ ‖(2 : ℂ)‖ * ‖Jk 0 (x : ℂ)‖ +
            ‖2 * (2 * (x : ℂ) + 1)‖ * ‖Jk 1 (x : ℂ)‖ +
            ‖(x : ℂ) * ((x : ℂ) + 1)‖ * ‖Jk 2 (x : ℂ)‖ := by
          calc
            _ ≤ ‖2 * Jk 0 (x : ℂ) + 2 * (2 * (x : ℂ) + 1) * Jk 1 (x : ℂ)‖ +
                  ‖(x : ℂ) * ((x : ℂ) + 1) * Jk 2 (x : ℂ)‖ := norm_add_le _ _
            _ ≤ ‖(2 : ℂ) * Jk 0 (x : ℂ)‖ + ‖2 * (2 * (x : ℂ) + 1) * Jk 1 (x : ℂ)‖ +
                  ‖(x : ℂ) * ((x : ℂ) + 1) * Jk 2 (x : ℂ)‖ := by
                  gcongr; exact norm_add_le _ _
            _ = _ := by
                  rw [norm_mul, norm_mul, norm_mul, mul_assoc (‖(2 : ℂ)‖)]
                  congr 2
                  rw [← norm_mul]
    _ ≤ 2 * ((1 / 8 : ℝ) / (x + 1)) +
          2 * (2 * x + 1) * ((1 / 8 : ℝ) / (x + 1) ^ 2) +
          x * (x + 1) * ((1 / 4 : ℝ) / (x + 1) ^ 3) := by
          rw [hn0, hn1, hn2]
          gcongr
    _ = (2 * x + 1) / (2 * (x + 1) ^ 2) := by
          field_simp [hx1.ne']
          ring
    _ < 1 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [sq_pos_of_pos hx0]

private lemma round_int_add_of_norm_lt {m : ℤ} {δ : ℝ} (hδ : |δ| < 1 / 2) :
    round ((m : ℝ) + δ) = m := by
  rw [round_eq, Int.floor_eq_iff]
  have h1 := (abs_lt.mp hδ).1
  have h2 := (abs_lt.mp hδ).2
  constructor <;> linarith

private lemma iteratedDeriv1_riemannZeta {z : ℂ} (hz : z ∈ U₁) :
    iteratedDeriv 1 riemannZeta z = -((z - 1)⁻¹) ^ 2 + deriv zeta0Model z := by
  rw [iteratedDeriv_one]
  have heq : EqOn riemannZeta (fun w : ℂ => (w - 1)⁻¹ + zeta0Model w) U₁ := by
    intro w hw
    exact eq_add_of_sub_eq' (riemannZeta_sub_eq_zeta0Model hw)
  have hderiv : deriv riemannZeta z = deriv (fun w : ℂ => (w - 1)⁻¹ + zeta0Model w) z :=
    (heq.eventuallyEq_of_mem (U₁_isOpen.mem_nhds hz)).deriv_eq
  rw [hderiv]
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
  have hinv : HasDerivAt (fun w : ℂ => (w - 1)⁻¹) (-((z - 1)⁻¹) ^ 2) z := by
    have hid : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
    have h1 : HasDerivAt (fun w : ℂ => w - 1) 1 z :=
      (hid.fun_sub (hasDerivAt_const z 1)).congr_deriv (by ring)
    refine h1.inv hsub |>.congr_deriv ?_
    field_simp [hsub]
  have hdz : DifferentiableAt ℂ zeta0Model z :=
    (zeta0Model_hasDerivAt hz.1).differentiableAt
  exact (hinv.fun_add hdz.hasDerivAt).deriv

private lemma iteratedDeriv2_riemannZeta {z : ℂ} (hz : z ∈ U₁) :
    iteratedDeriv 2 riemannZeta z =
      2 * ((z - 1)⁻¹) ^ 3 + deriv (deriv zeta0Model) z := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : EqOn (deriv riemannZeta)
      (fun w : ℂ => -((w - 1)⁻¹) ^ 2 + deriv zeta0Model w) U₁ := by
    intro w hw
    rw [← iteratedDeriv_one]
    exact iteratedDeriv1_riemannZeta hw
  have hderiv : deriv (deriv riemannZeta) z =
      deriv (fun w : ℂ => -((w - 1)⁻¹) ^ 2 + deriv zeta0Model w) z :=
    (heq.eventuallyEq_of_mem (U₁_isOpen.mem_nhds hz)).deriv_eq
  rw [hderiv]
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz.2
  have hinv : HasDerivAt (fun w : ℂ => (w - 1)⁻¹) (-((z - 1)⁻¹) ^ 2) z := by
    have hid : HasDerivAt (fun w : ℂ => w) 1 z := hasDerivAt_id z
    have h1 : HasDerivAt (fun w : ℂ => w - 1) 1 z :=
      (hid.fun_sub (hasDerivAt_const z 1)).congr_deriv (by ring)
    refine h1.inv hsub |>.congr_deriv ?_
    field_simp [hsub]
  have hsq : HasDerivAt (fun w : ℂ => -((w - 1)⁻¹) ^ 2) (2 * ((z - 1)⁻¹) ^ 3) z := by
    refine (hinv.pow 2).fun_neg.congr_deriv ?_
    ring
  have hdz : DifferentiableAt ℂ (deriv zeta0Model) z :=
    (zeta0Model_differentiableOn.analyticOnNhd U_isOpen z hz.1).deriv.differentiableAt
  exact (hsq.fun_add hdz.hasDerivAt).deriv

theorem OMA.solution : type_of% @OMA.S_mo_404933.main := by
  have h1_neg : ∀ B : ℕ, 2 ≤ B →
      round (zetaDeriv 1 (1 - 1 / (B : ℝ))) = -((B : ℤ) ^ 2) := by
    intro B hB
    have hB_pos : (0 : ℝ) < B := by positivity
    have hx_gt : (1 / 4 : ℝ) < 1 - 1 / (B : ℝ) := by
      have : 1 / (B : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hB_pos (by norm_num), one_mul, one_mul]
        exact_mod_cast hB
      linarith
    have hne : ((1 - 1 / (B : ℝ) : ℝ) : ℂ) ≠ 1 := by
      intro h
      have h' : (1 - 1 / (B : ℝ) : ℝ) = 1 := Complex.ofReal_inj.mp h
      have : 1 / (B : ℝ) = 0 := by linarith
      exact (div_ne_zero one_ne_zero hB_pos.ne') this
    have hzU₁ : ((1 - 1 / (B : ℝ) : ℝ) : ℂ) ∈ U₁ := ⟨by dsimp [U]; simpa using hx_gt, hne⟩
    have hinv : (((1 - 1 / (B : ℝ) : ℝ) : ℂ) - 1)⁻¹ = -(B : ℂ) := by
      push_cast
      rw [show (1 : ℂ) - 1 / (B : ℂ) - 1 = -(B : ℂ)⁻¹ by rw [one_div]; ring, inv_neg, inv_inv]
    have hzd : zetaDeriv 1 (1 - 1 / (B : ℝ)) =
        ((-((B : ℤ) ^ 2) : ℤ) : ℝ) +
          (deriv zeta0Model ((1 - 1 / (B : ℝ) : ℝ) : ℂ)).re := by
      unfold zetaDeriv
      rw [iteratedDeriv1_riemannZeta hzU₁, hinv, Complex.add_re]
      rw [show -((-(B : ℂ)) ^ 2) = (((-((B : ℤ) ^ 2) : ℤ) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rw [hzd]
    apply round_int_add_of_norm_lt
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (deriv_zeta0Model_norm_lt hx_gt)
  have h1_pos : ∀ B : ℕ, 2 ≤ B →
      round (zetaDeriv 1 (1 + 1 / (B : ℝ))) = -((B : ℤ) ^ 2) := by
    intro B hB
    have hB_pos : (0 : ℝ) < B := by positivity
    have hx_gt : (1 / 4 : ℝ) < 1 + 1 / (B : ℝ) := by
      have : 0 < 1 / (B : ℝ) := by positivity
      linarith
    have hne : ((1 + 1 / (B : ℝ) : ℝ) : ℂ) ≠ 1 := by
      intro h
      have h' : (1 + 1 / (B : ℝ) : ℝ) = 1 := Complex.ofReal_inj.mp h
      have : 1 / (B : ℝ) = 0 := by linarith
      exact (div_ne_zero one_ne_zero hB_pos.ne') this
    have hzU₁ : ((1 + 1 / (B : ℝ) : ℝ) : ℂ) ∈ U₁ := ⟨by dsimp [U]; simpa using hx_gt, hne⟩
    have hinv : (((1 + 1 / (B : ℝ) : ℝ) : ℂ) - 1)⁻¹ = (B : ℂ) := by
      push_cast
      rw [show (1 : ℂ) + 1 / (B : ℂ) - 1 = (B : ℂ)⁻¹ by rw [one_div]; ring, inv_inv]
    have hzd : zetaDeriv 1 (1 + 1 / (B : ℝ)) =
        ((-((B : ℤ) ^ 2) : ℤ) : ℝ) +
          (deriv zeta0Model ((1 + 1 / (B : ℝ) : ℝ) : ℂ)).re := by
      unfold zetaDeriv
      rw [iteratedDeriv1_riemannZeta hzU₁, hinv, Complex.add_re]
      rw [show -((B : ℂ) ^ 2) = (((-((B : ℤ) ^ 2) : ℤ) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    rw [hzd]
    apply round_int_add_of_norm_lt
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (deriv_zeta0Model_norm_lt hx_gt)
  constructor
  · intro B hB
    rw [h1_neg B hB, h1_pos B hB]
  · intro k hk B hB
    rcases hk with rfl | rfl
    · simpa using h1_neg B hB
    · have hB_pos : (0 : ℝ) < B := by positivity
      have hx_gt : (1 / 4 : ℝ) < 1 - 1 / (B : ℝ) := by
        have : 1 / (B : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hB_pos (by norm_num), one_mul, one_mul]
          exact_mod_cast hB
        linarith
      have hne : ((1 - 1 / (B : ℝ) : ℝ) : ℂ) ≠ 1 := by
        intro h
        have h' : (1 - 1 / (B : ℝ) : ℝ) = 1 := Complex.ofReal_inj.mp h
        have : 1 / (B : ℝ) = 0 := by linarith
        exact (div_ne_zero one_ne_zero hB_pos.ne') this
      have hzU₁ : ((1 - 1 / (B : ℝ) : ℝ) : ℂ) ∈ U₁ := ⟨by dsimp [U]; simpa using hx_gt, hne⟩
      have hinv : (((1 - 1 / (B : ℝ) : ℝ) : ℂ) - 1)⁻¹ = -(B : ℂ) := by
        push_cast
        rw [show (1 : ℂ) - 1 / (B : ℂ) - 1 = -(B : ℂ)⁻¹ by rw [one_div]; ring, inv_neg, inv_inv]
      have hzd : zetaDeriv 2 (1 - 1 / (B : ℝ)) =
          ((-((B : ℤ) ^ (2 + 1) * ((2 : ℕ).factorial : ℤ)) : ℤ) : ℝ) +
            (deriv (deriv zeta0Model) ((1 - 1 / (B : ℝ) : ℝ) : ℂ)).re := by
        unfold zetaDeriv
        rw [iteratedDeriv2_riemannZeta hzU₁, hinv, Complex.add_re]
        rw [show 2 * (-(B : ℂ)) ^ 3 =
            (((-((B : ℤ) ^ (2 + 1) * ((2 : ℕ).factorial : ℤ)) : ℤ) : ℝ) : ℂ) by
              push_cast [Nat.factorial]; ring, Complex.ofReal_re]
      rw [hzd]
      apply round_int_add_of_norm_lt
      exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (deriv2_zeta0Model_norm_lt hx_gt)

end
