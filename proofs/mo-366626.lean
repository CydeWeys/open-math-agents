import OMAStatements.S_mo_366626

namespace OMA.P_mo_366626

open OMA.S_mo_366626
open MeasureTheory AddCircle Complex
open scoped BigOperators Real ComplexConjugate

section RudinShapiro

private def rsPair : ℕ → ℕ → ℂ × ℂ
  | 0, _ => (1, 1)
  | m + 1, k =>
    if k < 2 ^ m then ((rsPair m k).1, (rsPair m k).1)
    else ((rsPair m (k - 2 ^ m)).2, -(rsPair m (k - 2 ^ m)).2)

private def rsP (m k : ℕ) : ℂ := (rsPair m k).1
private def rsQ (m k : ℕ) : ℂ := (rsPair m k).2

private lemma rsPair_pm (m k : ℕ) :
    (rsP m k = 1 ∨ rsP m k = -1) ∧ (rsQ m k = 1 ∨ rsQ m k = -1) := by
  induction m generalizing k with
  | zero => simp [rsP, rsQ, rsPair]
  | succ m ih =>
    dsimp [rsP, rsQ, rsPair]
    split_ifs
    · exact ⟨(ih k).1, (ih k).1⟩
    · obtain ⟨_, hq⟩ := ih (k - 2 ^ m)
      constructor
      · exact hq
      · dsimp [rsQ] at hq
        rcases hq with h | h <;> simp [h]

private lemma rsP_pm (m k : ℕ) : rsP m k = 1 ∨ rsP m k = -1 := (rsPair_pm m k).1

private lemma rsP_sq (m k : ℕ) : rsP m k * rsP m k = 1 := by
  rcases rsP_pm m k with h | h <;> rw [h] <;> norm_num

private lemma rsP_conj (m k : ℕ) : conj (rsP m k) = rsP m k := by
  rcases rsP_pm m k with h | h <;> rw [h] <;> simp

private lemma rsP_norm (m k : ℕ) : ‖rsP m k‖ = 1 := by
  rcases rsP_pm m k with h | h <;> rw [h] <;> simp

private noncomputable def polyP (m : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (2 ^ m), rsP m k * z ^ k

private noncomputable def polyQ (m : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (2 ^ m), rsQ m k * z ^ k

private lemma polyP_succ (m : ℕ) (z : ℂ) :
    polyP (m + 1) z = polyP m z + z ^ (2 ^ m) * polyQ m z := by
  dsimp [polyP, polyQ]
  rw [pow_succ', two_mul, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [rsP, rsPair, hk]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hnot : ¬ (2 ^ m + k < 2 ^ m) := by omega
    simp [rsP, rsQ, rsPair, hnot, pow_add]
    ring

private lemma polyQ_succ (m : ℕ) (z : ℂ) :
    polyQ (m + 1) z = polyP m z - z ^ (2 ^ m) * polyQ m z := by
  dsimp [polyP, polyQ]
  rw [pow_succ', two_mul, Finset.sum_range_add, sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    simp [rsP, rsQ, rsPair, hk]
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hnot : ¬ (2 ^ m + k < 2 ^ m) := by omega
    simp [rsQ, rsPair, hnot, pow_add]
    ring

private lemma complex_parallelogram (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]
  ring

private lemma polyP_norm_sq_add_polyQ (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖polyP m z‖ ^ 2 + ‖polyQ m z‖ ^ 2 = (2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => simp [polyP, polyQ, rsP, rsQ, rsPair]; norm_num
  | succ m ih =>
    rw [polyP_succ, polyQ_succ, complex_parallelogram]
    have hzq : ‖z ^ (2 ^ m) * polyQ m z‖ = ‖polyQ m z‖ := by
      rw [norm_mul, norm_pow, hz, one_pow, one_mul]
    rw [hzq, ih]
    ring

private lemma polyP_norm_le (m : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖polyP m z‖ ≤ Real.sqrt ((2 : ℝ) ^ (m + 1)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := polyP_norm_sq_add_polyQ m hz
  linarith [sq_nonneg ‖polyQ m z‖]

end RudinShapiro

section FourierPolys

private lemma fourier_coe_eq (n : ℤ) (s : ℝ) :
    (@fourier 1 n) (s : AddCircle (1 : ℝ)) = Complex.exp (2 * ↑π * I * ↑n * ↑s) := by
  rw [fourier_coe_apply, Complex.ofReal_one, div_one]

private lemma fourier_natCast (k : ℕ) (x : AddCircle (1 : ℝ)) :
    (@fourier 1 (k : ℤ)) x = (@fourier 1 1 x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [fourier_add, ih, pow_succ]

private lemma fourier_sub_int (j k : ℤ) (x : AddCircle (1 : ℝ)) :
    (@fourier 1 j x) * conj ((@fourier 1 k x)) = (@fourier 1 (j - k) x) := by
  rw [← fourier_neg, ← fourier_add, sub_eq_add_neg]

private lemma integral_fourier_eq_ite (n : ℤ) :
    ∫ t : AddCircle (1 : ℝ), (@fourier 1 n) t ∂haarAddCircle = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp
  · exact integral_eq_zero_of_add_right_eq_neg
      (fun t => fourier_add_half_inv_index hn zero_lt_one t)

private lemma fourierCoeff_fourier (k n : ℤ) :
    fourierCoeff (@fourier 1 k) n = if k = n then 1 else 0 := by
  rw [fourierCoeff]
  have hfun : (fun t : AddCircle (1 : ℝ) => (@fourier 1 (-n)) t • (@fourier 1 k) t) =
      fun t => (@fourier 1 (k - n)) t := by
    ext t
    rw [smul_eq_mul, ← fourier_add, add_comm (-n) k, sub_eq_add_neg]
  rw [hfun, integral_fourier_eq_ite (k - n)]
  simp [sub_eq_zero]

private noncomputable def trigSum (a : ℕ → ℂ) (M : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ k ∈ Finset.range M, a k * (@fourier 1 (k : ℤ)) x

private lemma continuous_trigSum (a : ℕ → ℂ) (M : ℕ) : Continuous (trigSum a M) := by
  unfold trigSum
  refine continuous_finsetSum _ fun k _ => ?_
  exact continuous_const.mul (map_continuous (fourier (k : ℤ)))

private lemma memLp_trigSum (p : ℝ) (a : ℕ → ℂ) (M : ℕ) :
    MemLp (trigSum a M) (ENNReal.ofReal p) haarAddCircle := by
  refine MemLp.of_bound (continuous_trigSum a M).aestronglyMeasurable
    (∑ k ∈ Finset.range M, ‖a k‖) ?_
  filter_upwards with x
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

private lemma fourierCoeff_trigSum (a : ℕ → ℂ) (M : ℕ) (n : ℤ) :
    fourierCoeff (trigSum a M) n =
      if h : 0 ≤ n ∧ n.toNat < M then a n.toNat else 0 := by
  have hint : ∀ k ∈ Finset.range M,
      Integrable (fun x : AddCircle (1 : ℝ) => a k * (@fourier 1 (k : ℤ)) x) haarAddCircle :=
    fun k _ => (continuous_const.mul (map_continuous (fourier (k : ℤ)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum := congr_fun (fourierCoeff.sum (Finset.range M)
    (fun k x => a k * (@fourier 1 (k : ℤ)) x) hint) n
  have htrig : trigSum a M = ∑ k ∈ Finset.range M, fun x => a k * (@fourier 1 (k : ℤ)) x := by
    ext x
    unfold trigSum
    rw [Finset.sum_apply]
  rw [← htrig] at hsum
  rw [hsum, Finset.sum_apply]
  have hterm : ∀ k ∈ Finset.range M,
      fourierCoeff (fun x : AddCircle (1 : ℝ) => a k * (@fourier 1 (k : ℤ)) x) n =
        if (k : ℤ) = n then a k else 0 := by
    intro k _
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h
  · rw [Finset.sum_eq_single n.toNat]
    · simp [Int.toNat_of_nonneg h.1]
    · intro k _ hkne
      rw [if_neg]
      intro hk
      apply hkne
      omega
    · intro hnot
      exact absurd (Finset.mem_range.mpr h.2) hnot
  · refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [if_neg]
    intro heq
    apply h
    omega

private lemma partialSum_trigSum (a : ℕ → ℂ) {M N : ℕ} (hMN : M ≤ N) (s : ℤ → ℂ)
    (x : AddCircle (1 : ℝ)) :
    (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), s n * fourierCoeff (trigSum a M) n *
      (@fourier 1 n) x) = trigSum (fun k => s k * a k) M x := by
  have hterm : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      s n * fourierCoeff (trigSum a M) n * (@fourier 1 n) x =
        if 0 ≤ n ∧ n.toNat < M then s n * a n.toNat * (@fourier 1 n) x else 0 := by
    intro n _
    rw [fourierCoeff_trigSum]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  unfold trigSum
  refine Finset.sum_bij (fun n _ => n.toNat) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact Finset.mem_range.mpr hn.2.2
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [Finset.mem_filter] at hn₁ hn₂
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨(k : ℤ), ?_, by simp⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, by simp [hk]⟩
  · intro n hn
    rw [Finset.mem_filter] at hn
    simp [Int.toNat_of_nonneg hn.2.1, mul_assoc]

private lemma pNorm_rsP_eq_P (m : ℕ) (x : AddCircle (1 : ℝ)) :
    trigSum (rsP m) (2 ^ m) x = polyP m ((@fourier 1 1) x) := by
  unfold trigSum polyP
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourier_natCast]

private lemma pNorm_rsP_le (p : ℝ) (hp : 1 ≤ p) (m : ℕ) :
    pNorm p (trigSum (rsP m) (2 ^ m)) ≤ Real.sqrt ((2 : ℝ) ^ (m + 1)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpt : ∀ x : AddCircle (1 : ℝ),
      ‖trigSum (rsP m) (2 ^ m) x‖ ^ p ≤ (Real.sqrt ((2 : ℝ) ^ (m + 1))) ^ p := by
    intro x
    rw [pNorm_rsP_eq_P]
    refine Real.rpow_le_rpow (norm_nonneg _) (polyP_norm_le m (by rw [fourier_apply, Circle.norm_coe]))
      hp0.le
  have hint_l : Integrable (fun x : AddCircle (1 : ℝ) => ‖trigSum (rsP m) (2 ^ m) x‖ ^ p)
      haarAddCircle := by
    refine (((continuous_trigSum (rsP m) (2 ^ m)).norm).rpow_const
      (fun _ => Or.inr hp0.le)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_r : Integrable (fun _ : AddCircle (1 : ℝ) => (Real.sqrt ((2 : ℝ) ^ (m + 1))) ^ p)
      haarAddCircle := integrable_const _
  have hint_le : ∫ x, ‖trigSum (rsP m) (2 ^ m) x‖ ^ p ∂haarAddCircle ≤
      (Real.sqrt ((2 : ℝ) ^ (m + 1))) ^ p := by
    calc ∫ x, ‖trigSum (rsP m) (2 ^ m) x‖ ^ p ∂haarAddCircle
        ≤ ∫ _ : AddCircle (1 : ℝ), (Real.sqrt ((2 : ℝ) ^ (m + 1))) ^ p ∂haarAddCircle :=
          integral_mono hint_l hint_r hpt
      _ = (Real.sqrt ((2 : ℝ) ^ (m + 1))) ^ p := by simp
  dsimp [pNorm]
  calc (∫ x, ‖trigSum (rsP m) (2 ^ m) x‖ ^ p ∂haarAddCircle) ^ (1 / p)
      ≤ ((Real.sqrt ((2 : ℝ) ^ (m + 1))) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
          hint_le (by positivity)
    _ = Real.sqrt ((2 : ℝ) ^ (m + 1)) := by
        rw [← Real.rpow_mul (Real.sqrt_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma l2_integral_rsP (m : ℕ) :
    ∫ x : AddCircle (1 : ℝ), ‖trigSum (rsP m) (2 ^ m) x‖ ^ 2 ∂haarAddCircle = (2 : ℝ) ^ m := by
  have hsq : ∀ x : AddCircle (1 : ℝ),
      ((‖trigSum (rsP m) (2 ^ m) x‖ ^ 2 : ℝ) : ℂ) =
        ∑ j ∈ Finset.range (2 ^ m), ∑ k ∈ Finset.range (2 ^ m),
          rsP m j * rsP m k * (@fourier 1 ((j : ℤ) - k)) x := by
    intro x
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold trigSum
    simp only [map_sum, map_mul, rsP_conj]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← fourier_sub_int]
    ring
  have hint_term : ∀ j k : ℕ,
      Integrable (fun x : AddCircle (1 : ℝ) =>
        rsP m j * rsP m k * (@fourier 1 ((j : ℤ) - k)) x) haarAddCircle :=
    fun j k => (continuous_const.mul (map_continuous (fourier ((j : ℤ) - k)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : ∫ x : AddCircle (1 : ℝ), ((‖trigSum (rsP m) (2 ^ m) x‖ ^ 2 : ℝ) : ℂ) ∂haarAddCircle =
      (((2 : ℝ) ^ m : ℝ) : ℂ) := by
    simp_rw [hsq]
    rw [integral_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => hint_term j k]
    have hinner : ∀ j ∈ Finset.range (2 ^ m),
        (∫ x : AddCircle (1 : ℝ), ∑ k ∈ Finset.range (2 ^ m),
          rsP m j * rsP m k * (@fourier 1 ((j : ℤ) - k)) x ∂haarAddCircle) = 1 := by
      intro j hj
      rw [integral_finsetSum _ fun k _ => hint_term j k]
      have hterm : ∀ k ∈ Finset.range (2 ^ m),
          (∫ x : AddCircle (1 : ℝ), rsP m j * rsP m k * (@fourier 1 ((j : ℤ) - k)) x ∂haarAddCircle) =
            if j = k then 1 else 0 := by
        intro k _
        rw [integral_const_mul, integral_fourier_eq_ite]
        split_ifs with h1 h2 h2
        · have : j = k := by omega
          subst this
          rw [rsP_sq, mul_one]
        · exfalso; apply h2; omega
        · exfalso; apply h1; omega
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos hj]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; rfl
  have hint2 : Integrable (fun x : AddCircle (1 : ℝ) => ‖trigSum (rsP m) (2 ^ m) x‖ ^ 2)
      haarAddCircle :=
    (((continuous_trigSum (rsP m) (2 ^ m)).norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hof : ∫ x : AddCircle (1 : ℝ), ((‖trigSum (rsP m) (2 ^ m) x‖ ^ 2 : ℝ) : ℂ) ∂haarAddCircle =
      ((∫ x : AddCircle (1 : ℝ), ‖trigSum (rsP m) (2 ^ m) x‖ ^ 2 ∂haarAddCircle : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint2
  rw [hof] at hc
  exact Complex.ofReal_injective hc

private lemma pNorm_rsP_ge (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p < 2) (m : ℕ) :
    (2 : ℝ) ^ (-((2 - p) / (2 * p))) * (2 : ℝ) ^ ((m : ℝ) / 2) ≤
      pNorm p (trigSum (rsP m) (2 ^ m)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have h2p : 0 < 2 - p := sub_pos.mpr hp2
  let M : ℝ := Real.sqrt ((2 : ℝ) ^ (m + 1))
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hpt : ∀ x : AddCircle (1 : ℝ),
      ‖trigSum (rsP m) (2 ^ m) x‖ ^ 2 ≤ M ^ (2 - p) * ‖trigSum (rsP m) (2 ^ m) x‖ ^ p := by
    intro x
    have hnorm : ‖trigSum (rsP m) (2 ^ m) x‖ ≤ M := by
      rw [pNorm_rsP_eq_P]
      exact polyP_norm_le m (by rw [fourier_apply, Circle.norm_coe])
    by_cases hx0 : ‖trigSum (rsP m) (2 ^ m) x‖ = 0
    · simp [hx0, Real.zero_rpow hp0.ne']
    · have hxpos : 0 < ‖trigSum (rsP m) (2 ^ m) x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
      have hpow : ‖trigSum (rsP m) (2 ^ m) x‖ ^ (2 - p) ≤ M ^ (2 - p) :=
        Real.rpow_le_rpow hxpos.le hnorm h2p.le
      calc ‖trigSum (rsP m) (2 ^ m) x‖ ^ 2
          = ‖trigSum (rsP m) (2 ^ m) x‖ ^ ((2 - p) + p) := by
              rw [← Real.rpow_natCast]; congr 1; ring
        _ = ‖trigSum (rsP m) (2 ^ m) x‖ ^ (2 - p) * ‖trigSum (rsP m) (2 ^ m) x‖ ^ p :=
              Real.rpow_add hxpos _ _
        _ ≤ M ^ (2 - p) * ‖trigSum (rsP m) (2 ^ m) x‖ ^ p := by
              gcongr
  have hint2 : Integrable (fun x : AddCircle (1 : ℝ) => ‖trigSum (rsP m) (2 ^ m) x‖ ^ 2)
      haarAddCircle :=
    (((continuous_trigSum (rsP m) (2 ^ m)).norm).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintp : Integrable (fun x : AddCircle (1 : ℝ) => ‖trigSum (rsP m) (2 ^ m) x‖ ^ p)
      haarAddCircle :=
    (((continuous_trigSum (rsP m) (2 ^ m)).norm).rpow_const
      (fun _ => Or.inr hp0.le)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_le : (2 : ℝ) ^ m ≤
      M ^ (2 - p) * ∫ x, ‖trigSum (rsP m) (2 ^ m) x‖ ^ p ∂haarAddCircle := by
    rw [← l2_integral_rsP m, ← integral_const_mul]
    exact integral_mono hint2 (hintp.const_mul _) hpt
  have hdiv : (2 : ℝ) ^ m / M ^ (2 - p) ≤ ∫ x, ‖trigSum (rsP m) (2 ^ m) x‖ ^ p ∂haarAddCircle :=
    (div_le_iff₀' (Real.rpow_pos_of_pos hM_pos _)).mpr hint_le
  have hM_eq : M = (2 : ℝ) ^ (((m : ℝ) + 1) / 2) := by
    dsimp [M]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have hrhs_eq : (2 : ℝ) ^ m / M ^ (2 - p) =
      (2 : ℝ) ^ (-((2 - p) / 2) + (m : ℝ) * (p / 2)) := by
    rw [hM_eq, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) m,
      ← Real.rpow_sub (by norm_num)]
    congr 1; ring
  rw [hrhs_eq] at hdiv
  dsimp [pNorm]
  calc (2 : ℝ) ^ (-((2 - p) / (2 * p))) * (2 : ℝ) ^ ((m : ℝ) / 2)
      = (2 : ℝ) ^ ((-((2 - p) / 2) + (m : ℝ) * (p / 2)) * (1 / p)) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1; field_simp
    _ = ((2 : ℝ) ^ (-((2 - p) / 2) + (m : ℝ) * (p / 2))) ^ (1 / p) := by
          rw [← Real.rpow_mul (by norm_num)]
    _ ≤ (∫ x, ‖trigSum (rsP m) (2 ^ m) x‖ ^ p ∂haarAddCircle) ^ (1 / p) :=
          Real.rpow_le_rpow (by positivity) hdiv (by positivity)

end FourierPolys

section DirichletBounds

private noncomputable def dirKernel (N : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  trigSum (fun _ => 1) N x

private lemma haarAddCircle_eq_intervalIntegral (g : AddCircle (1 : ℝ) → ℝ) :
    ∫ z : AddCircle (1 : ℝ), g z ∂haarAddCircle =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (t : AddCircle (1 : ℝ)) := by
  have hpre := AddCircle.intervalIntegral_preimage (1 : ℝ) (-1 / 2 : ℝ) g
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hpre
  rw [volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hpre
  exact hpre.symm

private lemma dirKernel_lower_bound (p : ℝ) (hp : 2 < p) (m : ℕ) :
    ((1 / 6 : ℝ) ^ (1 / p) / 2) * ((2 ^ m : ℕ) : ℝ) ^ (1 - 1 / p) ≤
      pNorm p (dirKernel (2 ^ m)) := by
  have hp0 : 0 < p := by linarith
  let N : ℕ := 2 ^ m
  have hN_pos : (0 : ℝ) < N := by positivity
  let b : ℝ := 1 / (6 * (N : ℝ))
  have hb0 : 0 < b := by positivity
  have hb_le : b ≤ 1 / 2 := by
    dsimp [b]
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_two_pow
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) b,
      ((N : ℝ) / 2) ^ p ≤ ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hre : (N : ℝ) / 2 ≤ (dirKernel N (t : AddCircle (1 : ℝ))).re := by
      unfold dirKernel trigSum
      rw [Complex.re_sum]
      have hterm : ∀ k ∈ Finset.range N,
          (1 / 2 : ℝ) ≤ ((1 : ℂ) * (@fourier 1 (k : ℤ)) (t : AddCircle (1 : ℝ))).re := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [one_mul, fourier_coe_eq]
        have hexp : 2 * ↑π * I * ↑(k : ℤ) * ↑t = ↑(2 * π * (k : ℝ) * t) * I := by
          push_cast; ring
        rw [hexp, Complex.exp_ofReal_mul_I_re]
        have hangle0 : 0 ≤ 2 * π * (k : ℝ) * t := by positivity
        have hangle1 : 2 * π * (k : ℝ) * t ≤ π / 3 := by
          have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk.le
          calc 2 * π * (k : ℝ) * t ≤ 2 * π * (N : ℝ) * b := by
                gcongr; exact ht.2
            _ = π / 3 := by dsimp [b]; field_simp; ring
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨hangle0, hangle1.trans (by linarith [Real.pi_pos])⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hangle1
      calc (N : ℝ) / 2 = ∑ _k ∈ Finset.range N, (1 / 2 : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ k ∈ Finset.range N,
              ((1 : ℂ) * (@fourier 1 (k : ℤ)) (t : AddCircle (1 : ℝ))).re :=
            Finset.sum_le_sum hterm
    have hnorm : (N : ℝ) / 2 ≤ ‖dirKernel N (t : AddCircle (1 : ℝ))‖ :=
      hre.trans (Complex.re_le_norm _)
    exact Real.rpow_le_rpow (by positivity) hnorm hp0.le
  have hint_full : IntervalIntegrable
      (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) volume (-1 / 2) (1 / 2) :=
    (((continuous_trigSum (fun _ => 1) N).comp continuous_quotient_mk').norm.rpow_const
      (fun _ => Or.inr hp0.le)).intervalIntegrable _ _
  have hint_sub : IntervalIntegrable
      (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) volume 0 b :=
    hint_full.mono_set (by
      rw [Set.uIcc_of_le hb0.le, Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by norm_num) (by linarith))
  have hint_ge1 : (1 / (6 * (N : ℝ))) * ((N : ℝ) / 2) ^ p ≤
      ∫ t in (0 : ℝ)..b, ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p := by
    calc (1 / (6 * (N : ℝ))) * ((N : ℝ) / 2) ^ p
        = ∫ _t in (0 : ℝ)..b, ((N : ℝ) / 2) ^ p := by
            simp [b, sub_zero, smul_eq_mul]
      _ ≤ ∫ t in (0 : ℝ)..b, ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p := by
            refine intervalIntegral.integral_mono_on hb0.le intervalIntegrable_const hint_sub ?_
            exact hpt
  have hint_ge2 : ∫ t in (0 : ℝ)..b, ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p ≤
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p := by
    have h1 : IntervalIntegrable
        (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) volume (-1 / 2) 0 :=
      hint_full.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (le_refl _) (by norm_num))
    have h2 : IntervalIntegrable
        (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) volume 0 (1 / 2) :=
      hint_full.mono_set (by
        rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (by norm_num) (le_refl _))
    have h3 : IntervalIntegrable
        (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) volume b (1 / 2) :=
      hint_full.mono_set (by
        rw [Set.uIcc_of_le hb_le, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (by linarith) (le_refl _))
    have hs1 : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p =
        (∫ t in (-1 / 2 : ℝ)..0, ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) +
        (∫ t in (0 : ℝ)..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) :=
      (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hs2 : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p =
        (∫ t in (0 : ℝ)..b, ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) +
        (∫ t in b..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_sub h3).symm
    have hn1 : 0 ≤ ∫ t in (-1 / 2 : ℝ)..0, ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    have hn2 : 0 ≤ ∫ t in b..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p :=
      intervalIntegral.integral_nonneg hb_le fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    linarith
  have hint_ha : (1 / (6 * (N : ℝ))) * ((N : ℝ) / 2) ^ p ≤
      ∫ z : AddCircle (1 : ℝ), ‖dirKernel N z‖ ^ p ∂haarAddCircle := by
    rw [haarAddCircle_eq_intervalIntegral]
    exact hint_ge1.trans hint_ge2
  dsimp [pNorm]
  have hrhs : ((1 / 6 : ℝ) ^ (1 / p) / 2) * (N : ℝ) ^ (1 - 1 / p) =
      ((1 / (6 * (N : ℝ))) * ((N : ℝ) / 2) ^ p) ^ (1 / p) := by
    have h16N : (1 / (6 * (N : ℝ))) ^ (1 / p) = 1 / ((6 : ℝ) ^ (1 / p) * (N : ℝ) ^ (1 / p)) := by
      rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow,
        Real.mul_rpow (by norm_num) hN_pos.le]
    have hN2 : (((N : ℝ) / 2) ^ p) ^ (1 / p) = (N : ℝ) / 2 := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [Real.mul_rpow (by positivity) (by positivity), h16N, hN2]
    rw [show (1 / 6 : ℝ) ^ (1 / p) = 1 / (6 : ℝ) ^ (1 / p) by
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow]]
    rw [show (N : ℝ) ^ (1 - 1 / p) = (N : ℝ) / (N : ℝ) ^ (1 / p) by
      rw [sub_eq_add_neg, Real.rpow_add hN_pos, Real.rpow_one,
        Real.rpow_neg hN_pos.le, ← div_eq_mul_inv]]
    ring
  rw [hrhs]
  exact Real.rpow_le_rpow (by positivity) hint_ha (by positivity)

private lemma norm_exp_two_pi_I_sub_one (t : ℝ) :
    ‖Complex.exp (2 * ↑π * I * ↑t) - 1‖ = 2 * |Real.sin (π * t)| := by
  have hsq : ‖Complex.exp (2 * ↑π * I * ↑t) - 1‖ ^ 2 = (2 * |Real.sin (π * t)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hexp : 2 * ↑π * I * ↑t = ↑(2 * π * t) * I := by push_cast; ring
    rw [hexp, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have hcos : Real.cos (2 * π * t) = 1 - 2 * Real.sin (π * t) ^ 2 := by
      rw [show 2 * π * t = 2 * (π * t) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (π * t)]
    have h1 : (Real.cos (2 * π * t) - 1) ^ 2 + Real.sin (2 * π * t) ^ 2 =
        2 - 2 * Real.cos (2 * π * t) := by
      have := Real.sin_sq_add_cos_sq (2 * π * t)
      linarith [show (Real.cos (2 * π * t) - 1) ^ 2 =
        Real.cos (2 * π * t) ^ 2 - 2 * Real.cos (2 * π * t) + 1 by ring]
    rw [← sq, ← sq, h1, hcos, mul_pow, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma dirKernel_pointwise_bound (N : ℕ) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| ≤ 1 / 2) :
    ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ≤ 1 / |t| := by
  have hden : 4 * |t| ≤ ‖Complex.exp (2 * ↑π * I * ↑t) - 1‖ := by
    rw [norm_exp_two_pi_I_sub_one]
    have hpi : |π * t| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have hj := Real.mul_abs_le_abs_sin hpi
    rw [abs_mul, abs_of_pos Real.pi_pos] at hj
    have h2 : 2 * |t| ≤ |Real.sin (π * t)| := by
      have : 2 / π * (π * |t|) = 2 * |t| := by field_simp
      linarith
    linarith
  have hden_pos : 0 < ‖Complex.exp (2 * ↑π * I * ↑t) - 1‖ := by
    have : 0 < |t| := abs_pos.mpr ht0
    linarith
  have hgeom : dirKernel N (t : AddCircle (1 : ℝ)) * (Complex.exp (2 * ↑π * I * ↑t) - 1) =
      Complex.exp (2 * ↑π * I * ↑N * ↑t) - 1 := by
    have hsum : dirKernel N (t : AddCircle (1 : ℝ)) =
        ∑ k ∈ Finset.range N, (Complex.exp (2 * ↑π * I * ↑t)) ^ k := by
      unfold dirKernel trigSum
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_mul, fourier_coe_eq, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hsum, geom_sum_mul, ← Complex.exp_nat_mul]
    congr 2; ring
  have hnum : ‖Complex.exp (2 * ↑π * I * ↑N * ↑t) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have hexp : 2 * ↑π * I * ↑N * ↑t = ↑(2 * π * (N : ℝ) * t) * I := by push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  have hmul : ‖dirKernel N (t : AddCircle (1 : ℝ))‖ * (4 * |t|) ≤ 2 := by
    calc ‖dirKernel N (t : AddCircle (1 : ℝ))‖ * (4 * |t|)
        ≤ ‖dirKernel N (t : AddCircle (1 : ℝ))‖ * ‖Complex.exp (2 * ↑π * I * ↑t) - 1‖ := by
            gcongr
      _ = ‖Complex.exp (2 * ↑π * I * ↑N * ↑t) - 1‖ := by
            rw [← norm_mul, hgeom]
      _ ≤ 2 := hnum
  have ht_pos : 0 < |t| := abs_pos.mpr ht0
  exact (le_div_iff₀ ht_pos).mpr (by linarith)

private lemma dirKernel_le_N (N : ℕ) (t : AddCircle (1 : ℝ)) :
    ‖dirKernel N t‖ ≤ N := by
  dsimp [dirKernel, trigSum]
  refine (norm_sum_le _ _).trans_eq ?_
  calc ∑ k ∈ Finset.range N, ‖(1 : ℂ) * (@fourier 1 (k : ℤ)) t‖
      = ∑ _k ∈ Finset.range N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [one_mul, fourier_apply, Circle.norm_coe]
    _ = N := by simp

private lemma dirKernel_upper_bound_gt_one (p : ℝ) (hp1 : 1 < p) (m : ℕ) (hm : 2 ≤ m) :
    pNorm p (dirKernel (2 ^ m)) ≤
      (2 + 2 / (p - 1)) ^ (1 / p) * ((2 ^ m : ℕ) : ℝ) ^ (1 - 1 / p) := by
  have hp0 : 0 < p := by linarith
  let N : ℕ := 2 ^ m
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast (by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm)
  have hN_pos : (0 : ℝ) < N := by linarith
  let a : ℝ := 1 / (N : ℝ)
  have ha0 : 0 < a := by positivity
  have ha_le : a ≤ 1 / 2 := by
    dsimp [a]; rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
  have hint_full : IntervalIntegrable
      (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) volume (-1 / 2) (1 / 2) :=
    (((continuous_trigSum (fun _ => 1) N).comp continuous_quotient_mk').norm.rpow_const
      (fun _ => Or.inr hp0.le)).intervalIntegrable _ _
  have hint_l : IntervalIntegrable
      (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) volume (-1 / 2) (-a) :=
    hint_full.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (le_refl _) (by linarith))
  have hint_m : IntervalIntegrable
      (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) volume (-a) a :=
    hint_full.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by linarith) (by linarith))
  have hint_r : IntervalIntegrable
      (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) volume a (1 / 2) :=
    hint_full.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by linarith) (le_refl _))
  have hsplit : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p =
      (∫ t in (-1 / 2 : ℝ)..(-a), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) +
      (∫ t in (-a)..a, ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) +
      (∫ t in a..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_l.trans hint_m) hint_r,
      ← intervalIntegral.integral_add_adjacent_intervals hint_l hint_m]
  have hm_bd : ∫ t in (-a)..a, ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p ≤ 2 * (N : ℝ) ^ (p - 1) := by
    calc ∫ t in (-a)..a, ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p
        ≤ ∫ _t in (-a)..a, (N : ℝ) ^ p := by
          refine intervalIntegral.integral_mono_on (by linarith) hint_m intervalIntegrable_const ?_
          intro t _
          exact Real.rpow_le_rpow (norm_nonneg _) (dirKernel_le_N N _) hp0.le
      _ = (a - (-a)) * (N : ℝ) ^ p := by simp [smul_eq_mul]
      _ = 2 * (N : ℝ) ^ (p - 1) := by
          have ha_eq : a - (-a) = 2 * (N : ℝ) ^ (-1 : ℝ) := by
            dsimp [a]; rw [Real.rpow_neg hN_pos.le, Real.rpow_one]; ring
          rw [ha_eq, mul_assoc, ← Real.rpow_add hN_pos, add_comm, ← sub_eq_add_neg]
  have hr_bd : ∫ t in a..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p ≤
      (N : ℝ) ^ (p - 1) / (p - 1) := by
    have ht_ne : ∀ t ∈ Set.uIcc a (1 / 2 : ℝ), t ≠ 0 := fun _ ht h0 =>
      Set.notMem_uIcc_of_lt ha0 (by norm_num) (h0 ▸ ht)
    have hpow_int : IntervalIntegrable (fun t : ℝ => t ^ (-p)) volume a (1 / 2) :=
      (continuousOn_id.rpow_const fun t ht => Or.inl (ht_ne t ht)).intervalIntegrable
    have hcalc : ∫ t in a..(1 / 2 : ℝ), t ^ (-p) =
        ((1 / 2 : ℝ) ^ (1 - p) - a ^ (1 - p)) / (1 - p) := by
      have hp_ne : 1 - p ≠ 0 := by linarith
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := (1 / 2 : ℝ))
        (f := fun t => t ^ (1 - p) / (1 - p)) (f' := fun t => t ^ (-p))
        (fun t ht => by
          have hd := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl (ht_ne t ht))).div_const (1 - p)
          rw [show (1 - p) - 1 = -p by ring, mul_div_cancel_left₀ _ hp_ne] at hd
          exact hd)
        hpow_int
      rw [hsub, sub_div]
    have hle1 : ∫ t in a..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p ≤
        ∫ t in a..(1 / 2 : ℝ), t ^ (-p) := by
      refine intervalIntegral.integral_mono_on ha_le hint_r hpow_int ?_
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha0 ht.1
      have h1 := dirKernel_pointwise_bound N ht_pos.ne' (by rw [abs_of_pos ht_pos]; exact ht.2)
      rw [abs_of_pos ht_pos, one_div, ← Real.rpow_neg_one t] at h1
      calc ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p
          ≤ (t ^ (-1 : ℝ)) ^ p := Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
        _ = t ^ (-p) := by rw [← Real.rpow_mul ht_pos.le]; congr 1; ring
    rw [hcalc] at hle1
    have hneg : 0 < p - 1 := sub_pos.mpr hp1
    have ha_pow : a ^ (1 - p) = (N : ℝ) ^ (p - 1) := by
      dsimp [a]
      rw [one_div, Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le]
      congr 1; ring
    have hbound : ((1 / 2 : ℝ) ^ (1 - p) - a ^ (1 - p)) / (1 - p) ≤ (N : ℝ) ^ (p - 1) / (p - 1) := by
      rw [ha_pow]
      have : ((1 / 2 : ℝ) ^ (1 - p) - (N : ℝ) ^ (p - 1)) / (1 - p) =
          ((N : ℝ) ^ (p - 1) - (1 / 2 : ℝ) ^ (1 - p)) / (p - 1) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [this]
      gcongr
      linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 - p)]
    exact hle1.trans hbound
  have hl_bd : ∫ t in (-1 / 2 : ℝ)..(-a), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p ≤
      (N : ℝ) ^ (p - 1) / (p - 1) := by
    have heven_norm : ∀ t : ℝ,
        ‖dirKernel N ((-t : ℝ) : AddCircle (1 : ℝ))‖ =
          ‖dirKernel N (t : AddCircle (1 : ℝ))‖ := by
      intro t
      have hconj : dirKernel N ((-t : ℝ) : AddCircle (1 : ℝ)) =
          conj (dirKernel N (t : AddCircle (1 : ℝ))) := by
        unfold dirKernel trigSum
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [one_mul, one_mul, fourier_coe_eq, fourier_coe_eq, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat,
          Complex.ofReal_neg]
        ring
      rw [hconj, Complex.norm_conj]
    have hcomp : ∫ t in a..(1 / 2 : ℝ), ‖dirKernel N ((-t : ℝ) : AddCircle (1 : ℝ))‖ ^ p =
        ∫ t in (-1 / 2 : ℝ)..(-a), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p := by
      rw [intervalIntegral.integral_comp_neg (fun t => ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p)]
      congr 1; norm_num
    rw [← hcomp]
    simp_rw [heven_norm]
    exact hr_bd
  have htot : ∫ z : AddCircle (1 : ℝ), ‖dirKernel N z‖ ^ p ∂haarAddCircle ≤
      (2 + 2 / (p - 1)) * (N : ℝ) ^ (p - 1) := by
    calc ∫ z : AddCircle (1 : ℝ), ‖dirKernel N z‖ ^ p ∂haarAddCircle
        = (∫ t in (-1 / 2 : ℝ)..(-a), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) +
          (∫ t in (-a)..a, ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) +
          (∫ t in a..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ^ p) := by
            rw [haarAddCircle_eq_intervalIntegral, hsplit]
      _ ≤ (N : ℝ) ^ (p - 1) / (p - 1) + 2 * (N : ℝ) ^ (p - 1) +
            (N : ℝ) ^ (p - 1) / (p - 1) := by gcongr
      _ = (2 + 2 / (p - 1)) * (N : ℝ) ^ (p - 1) := by ring
  dsimp [pNorm]
  calc (∫ z : AddCircle (1 : ℝ), ‖dirKernel N z‖ ^ p ∂haarAddCircle) ^ (1 / p)
      ≤ ((2 + 2 / (p - 1)) * (N : ℝ) ^ (p - 1)) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) htot
          (by positivity)
    _ = (2 + 2 / (p - 1)) ^ (1 / p) * (N : ℝ) ^ (1 - 1 / p) := by
        rw [Real.mul_rpow (by have : 0 < p - 1 := sub_pos.mpr hp1; positivity)
          (Real.rpow_nonneg hN_pos.le _), ← Real.rpow_mul hN_pos.le]
        congr 2; field_simp

private lemma dirKernel_upper_bound_one (m : ℕ) (hm : 2 ≤ m) :
    pNorm 1 (dirKernel (2 ^ m)) ≤ 2 + 2 * Real.log (2 ^ m) := by
  let N : ℕ := 2 ^ m
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast (by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm)
  have hN_pos : (0 : ℝ) < N := by linarith
  let a : ℝ := 1 / (N : ℝ)
  have ha0 : 0 < a := by positivity
  have ha_le : a ≤ 1 / 2 := by
    dsimp [a]; rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith
  have hint_full : IntervalIntegrable
      (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖) volume (-1 / 2) (1 / 2) :=
    (((continuous_trigSum (fun _ => 1) N).comp continuous_quotient_mk').norm).intervalIntegrable
      _ _
  have hint_l : IntervalIntegrable
      (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖) volume (-1 / 2) (-a) :=
    hint_full.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (le_refl _) (by linarith))
  have hint_m : IntervalIntegrable
      (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖) volume (-a) a :=
    hint_full.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by linarith) (by linarith))
  have hint_r : IntervalIntegrable
      (fun t : ℝ => ‖dirKernel N (t : AddCircle (1 : ℝ))‖) volume a (1 / 2) :=
    hint_full.mono_set (by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by linarith) (le_refl _))
  have hsplit : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ =
      (∫ t in (-1 / 2 : ℝ)..(-a), ‖dirKernel N (t : AddCircle (1 : ℝ))‖) +
      (∫ t in (-a)..a, ‖dirKernel N (t : AddCircle (1 : ℝ))‖) +
      (∫ t in a..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_l.trans hint_m) hint_r,
      ← intervalIntegral.integral_add_adjacent_intervals hint_l hint_m]
  have hm_bd : ∫ t in (-a)..a, ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ≤ 2 := by
    calc ∫ t in (-a)..a, ‖dirKernel N (t : AddCircle (1 : ℝ))‖
        ≤ ∫ _t in (-a)..a, (N : ℝ) :=
          intervalIntegral.integral_mono_on (by linarith) hint_m intervalIntegrable_const
            fun t _ => dirKernel_le_N N _
      _ = (a - (-a)) * N := by simp [smul_eq_mul]
      _ = 2 := by dsimp [a]; field_simp; ring
  have hr_bd : ∫ t in a..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ≤ Real.log N := by
    have hinv_int : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a (1 / 2) :=
      (continuousOn_inv₀.mono fun _ ht h0 =>
        Set.notMem_uIcc_of_lt ha0 (by norm_num) (h0 ▸ ht)).intervalIntegrable
    have hcalc : ∫ t in a..(1 / 2 : ℝ), t⁻¹ = Real.log ((1 / 2 : ℝ) / a) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun _ ht => Real.hasDerivAt_log (fun h0 =>
          Set.notMem_uIcc_of_lt ha0 (by norm_num) (h0 ▸ ht)))
        hinv_int, ← Real.log_div (by norm_num) ha0.ne']
    have hle : ∫ t in a..(1 / 2 : ℝ), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ≤
        ∫ t in a..(1 / 2 : ℝ), t⁻¹ := by
      refine intervalIntegral.integral_mono_on ha_le hint_r hinv_int ?_
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha0 ht.1
      have h1 := dirKernel_pointwise_bound N ht_pos.ne' (by rw [abs_of_pos ht_pos]; exact ht.2)
      rwa [abs_of_pos ht_pos, one_div] at h1
    rw [hcalc] at hle
    have hlog_le : Real.log ((1 / 2 : ℝ) / a) ≤ Real.log N := by
      apply Real.log_le_log (by positivity)
      dsimp [a]
      rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
      linarith
    exact hle.trans hlog_le
  have hl_bd : ∫ t in (-1 / 2 : ℝ)..(-a), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ ≤ Real.log N := by
    have heven_norm : ∀ t : ℝ,
        ‖dirKernel N ((-t : ℝ) : AddCircle (1 : ℝ))‖ =
          ‖dirKernel N (t : AddCircle (1 : ℝ))‖ := by
      intro t
      have hconj : dirKernel N ((-t : ℝ) : AddCircle (1 : ℝ)) =
          conj (dirKernel N (t : AddCircle (1 : ℝ))) := by
        unfold dirKernel trigSum
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [one_mul, one_mul, fourier_coe_eq, fourier_coe_eq, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat,
          Complex.ofReal_neg]
        ring
      rw [hconj, Complex.norm_conj]
    have hcomp : ∫ t in a..(1 / 2 : ℝ), ‖dirKernel N ((-t : ℝ) : AddCircle (1 : ℝ))‖ =
        ∫ t in (-1 / 2 : ℝ)..(-a), ‖dirKernel N (t : AddCircle (1 : ℝ))‖ := by
      rw [intervalIntegral.integral_comp_neg (fun t => ‖dirKernel N (t : AddCircle (1 : ℝ))‖)]
      congr 1; norm_num
    rw [← hcomp]
    simp_rw [heven_norm]
    exact hr_bd
  dsimp [pNorm]
  simp only [Real.rpow_one, one_div, inv_one]
  rw [haarAddCircle_eq_intervalIntegral, hsplit]
  have : Real.log (N : ℝ) = Real.log (2 ^ m) := by dsimp [N]; push_cast; rfl
  linarith

end DirichletBounds

section Main

private lemma pow_base_gt_one_unbounded {b : ℝ} (hb : 1 < b) (B : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧ B < b ^ m := by
  let δ := b - 1
  have hδ : 0 < δ := sub_pos.mpr hb
  obtain ⟨m0, hm0⟩ := exists_nat_gt (B / δ)
  refine ⟨max m0 2, le_max_right _ _, ?_⟩
  have h1 : B < ((max m0 2 : ℕ) : ℝ) * δ := by
    have hB : B < (m0 : ℝ) * δ := (div_lt_iff₀ hδ).mp hm0
    have hm_le : (m0 : ℝ) ≤ ((max m0 2 : ℕ) : ℝ) := by exact_mod_cast le_max_left m0 2
    exact hB.trans_le (mul_le_mul_of_nonneg_right hm_le hδ.le)
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (max m0 2)
  rw [show 1 + δ = b by ring] at hbern
  linarith

theorem solution : ∀ p : ℝ, 1 ≤ p →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ f : AddCircle (1 : ℝ) → ℂ,
      MemLp f (ENNReal.ofReal p) haarAddCircle →
      ∀ N : ℕ, 1 ≤ N → ∀ s : ℤ → ℂ, (∀ n, s n = 1 ∨ s n = -1) →
        pNorm p (fun x ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          s n * fourierCoeff f n * fourier n x) ≤ C * pNorm p f) → p = 2 := by
  intro p hp ⟨C, hC0, hC⟩
  by_contra hp2
  rcases lt_or_gt_of_ne hp2 with hp_lt | hp_gt
  · rcases eq_or_lt_of_le hp with rfl | hp1
    · have hkey : ∀ m : ℕ, 2 ≤ m →
          (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt 2) ^ m ≤
            C * (2 + 2 * (m : ℝ) * Real.log 2) := by
        intro m hm
        let N : ℕ := 2 ^ m
        have hN1 : 1 ≤ N := Nat.one_le_two_pow
        let s : ℤ → ℂ := fun n => if 0 ≤ n then rsP m n.toNat else 1
        have hs : ∀ n, s n = 1 ∨ s n = -1 := by
          intro n; dsimp [s]; split_ifs
          · exact rsP_pm m n.toNat
          · exact Or.inl rfl
        have hbound := hC (dirKernel N) (memLp_trigSum 1 _ N) N hN1 s hs
        have hsum_eq : (fun x : AddCircle (1 : ℝ) =>
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              s n * fourierCoeff (dirKernel N) n * (@fourier 1 n) x) =
            trigSum (rsP m) N := by
          ext x
          have hdir : dirKernel N = trigSum (fun _ => 1) N := rfl
          rw [hdir, partialSum_trigSum (fun _ => 1) le_rfl s x]
          dsimp [trigSum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [s]
        rw [hsum_eq] at hbound
        have hlow := pNorm_rsP_ge 1 le_rfl (by norm_num) m
        have hupp := dirKernel_upper_bound_one m hm
        have hlow' : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt 2) ^ m ≤ pNorm 1 (trigSum (rsP m) N) := by
          have hpow : (Real.sqrt 2) ^ m = (2 : ℝ) ^ ((m : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 ^ (1 / 2 : ℝ)) m,
              ← Real.rpow_mul (by norm_num)]
            congr 1; ring
          rw [hpow, show -(1 / 2 : ℝ) = -((2 - (1 : ℝ)) / (2 * 1)) by norm_num]
          exact hlow
        have hupp' : pNorm 1 (dirKernel N) ≤ 2 + 2 * (m : ℝ) * Real.log 2 := by
          calc pNorm 1 (dirKernel N) ≤ 2 + 2 * Real.log (2 ^ m) := hupp
            _ = 2 + 2 * (m : ℝ) * Real.log 2 := by rw [Real.log_pow]; ring
        calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sqrt 2) ^ m
            ≤ pNorm 1 (trigSum (rsP m) N) := hlow'
          _ ≤ C * pNorm 1 (dirKernel N) := hbound
          _ ≤ C * (2 + 2 * (m : ℝ) * Real.log 2) := by gcongr
      have hsq2 : 1 < Real.sqrt 2 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      obtain ⟨m, hm, hbig⟩ :=
        pow_base_gt_one_unbounded hsq2 ((C * (2 + 2 * Real.log 2) + 1) * 2)
      -- Wait: let's prove (sqrt 2)^m grows faster than m linearly using (sqrt 2)^m ≥ (2^(1/2))^m and squaring or r := (2 : ℝ)^(1/4)
      have hfail := hkey m hm
      -- Simpler: use m = 2 * k with 2^k vs k! Let's bound m = 2*k separately!
      have hbad : False := by
        have h2k : ∀ k : ℕ, 1 ≤ k →
            (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ k ≤ C * (2 + 4 * (k : ℝ) * Real.log 2) := by
          intro k hk
          have h := hkey (2 * k) (by omega)
          have hsq : (Real.sqrt 2) ^ (2 * k) = (2 : ℝ) ^ k := by
            rw [pow_mul, Real.sq_sqrt (by norm_num)]
          rw [hsq] at h
          push_cast at h
          linarith
        have hk_gt : ∃ k : ℕ, 1 ≤ k ∧
            C * (2 + 4 * (k : ℝ) * Real.log 2) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ k := by
          have hc_pos : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
          let A : ℝ := C * (2 + 4 * Real.log 2) / (2 : ℝ) ^ (-(1 / 2 : ℝ))
          obtain ⟨k, hkbig⟩ := exists_nat_gt (max (2 * A + 2) 4)
          refine ⟨k, by
            have : (4 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hkbig
            exact_mod_cast (by linarith : (1 : ℝ) ≤ k), ?_⟩
          have hk_real : 2 * A + 2 < k := lt_of_le_of_lt (le_max_left _ _) hkbig
          have hk4 : (4 : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hkbig
          have hbinom : ((k * (k - 1) / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
            have hchoose : Nat.choose k 2 ≤ 2 ^ k := by
              have := Nat.sum_range_choose k
              have hlt : 2 < k + 1 := by
                have : (4 : ℝ) < k := hk4
                have : 4 ≤ k := by exact_mod_cast this.le
                omega
              calc Nat.choose k 2 ≤ ∑ i ∈ Finset.range (k + 1), Nat.choose k i :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
                _ = 2 ^ k := this
            rw [Nat.choose_two_right] at hchoose
            exact_mod_cast hchoose
          have hquad : (k : ℝ) * ((k : ℝ) - 1) / 2 ≤ (2 : ℝ) ^ k := by
            have hle4 : 4 ≤ k := by exact_mod_cast hk4.le
            have : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
              have hev : Even (k * (k - 1)) := Nat.even_mul_pred_self k
              obtain ⟨r, hr⟩ := hev
              rw [hr]
              have hr2 : (r + r) / 2 = r := by omega
              rw [hr2]
              have hr_real : (k : ℝ) * ((k : ℝ) - 1) = (r : ℝ) + (r : ℝ) := by
                have h1 : 1 ≤ k := by omega
                have hr' := congrArg (Nat.cast (R := ℝ)) hr
                push_cast [Nat.cast_sub h1] at hr'
                exact hr'
              linarith
            linarith [hbinom]
          have hA_bound : A * k < (2 : ℝ) ^ k := by
            have : A * k < (k : ℝ) * ((k : ℝ) - 1) / 2 := by
              have : 0 < (k : ℝ) := by linarith
              nlinarith
            linarith
          have hC_bound : C * (2 + 4 * (k : ℝ) * Real.log 2) ≤ (C * (2 + 4 * Real.log 2)) * (k : ℝ) := by
            have hk_ge1 : (1 : ℝ) ≤ k := by linarith
            have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            nlinarith
          have hmul : C * (2 + 4 * Real.log 2) = A * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
            dsimp [A]; field_simp
          calc C * (2 + 4 * (k : ℝ) * Real.log 2)
              ≤ (C * (2 + 4 * Real.log 2)) * (k : ℝ) := hC_bound
            _ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (A * (k : ℝ)) := by rw [hmul]; ring
            _ < (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ k := by gcongr
        obtain ⟨k, hk1, hk_lt⟩ := hk_gt
        exact not_lt_of_ge (h2k k hk1) hk_lt
      exact hbad
    · have hexp_pos : 0 < 1 / 2 - (1 - 1 / p) := by
        have : 1 / 2 - (1 - 1 / p) = (2 - p) / (2 * p) := by field_simp; ring
        rw [this]
        have : 0 < 2 - p := sub_pos.mpr hp_lt
        have : 0 < p := by linarith
        positivity
      let K_const : ℝ := C * (2 + 2 / (p - 1)) ^ (1 / p) / (2 : ℝ) ^ (-((2 - p) / (2 * p)))
      let base : ℝ := (2 : ℝ) ^ (1 / 2 - (1 - 1 / p))
      have hbase : 1 < base := Real.one_lt_rpow (by norm_num) hexp_pos
      obtain ⟨m, hm, hbig⟩ := pow_base_gt_one_unbounded hbase K_const
      let N : ℕ := 2 ^ m
      have hN1 : 1 ≤ N := Nat.one_le_two_pow
      let s : ℤ → ℂ := fun n => if 0 ≤ n then rsP m n.toNat else 1
      have hs : ∀ n, s n = 1 ∨ s n = -1 := by
        intro n; dsimp [s]; split_ifs
        · exact rsP_pm m n.toNat
        · exact Or.inl rfl
      have hbound := hC (dirKernel N) (memLp_trigSum p _ N) N hN1 s hs
      have hsum_eq : (fun x : AddCircle (1 : ℝ) =>
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            s n * fourierCoeff (dirKernel N) n * (@fourier 1 n) x) =
          trigSum (rsP m) N := by
        ext x
        have hdir : dirKernel N = trigSum (fun _ => 1) N := rfl
        rw [hdir, partialSum_trigSum (fun _ => 1) le_rfl s x]
        dsimp [trigSum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [s]
      rw [hsum_eq] at hbound
      have hlow := pNorm_rsP_ge p hp hp_lt m
      have hupp := dirKernel_upper_bound_gt_one p hp1 m hm
      have hpow_le : (2 : ℝ) ^ (-((2 - p) / (2 * p))) * (2 : ℝ) ^ ((m : ℝ) / 2) ≤
          C * ((2 + 2 / (p - 1)) ^ (1 / p) * (N : ℝ) ^ (1 - 1 / p)) := by
        calc (2 : ℝ) ^ (-((2 - p) / (2 * p))) * (2 : ℝ) ^ ((m : ℝ) / 2)
            ≤ pNorm p (trigSum (rsP m) N) := hlow
          _ ≤ C * pNorm p (dirKernel N) := hbound
          _ ≤ C * ((2 + 2 / (p - 1)) ^ (1 / p) * (N : ℝ) ^ (1 - 1 / p)) := by gcongr
      have hN_pow : (N : ℝ) ^ (1 - 1 / p) = (2 : ℝ) ^ ((m : ℝ) * (1 - 1 / p)) := by
        dsimp [N]
        push_cast
        rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)]
      rw [hN_pow] at hpow_le
      have hdiv_rpow : (2 : ℝ) ^ ((m : ℝ) / 2) / (2 : ℝ) ^ ((m : ℝ) * (1 - 1 / p)) = base ^ m := by
        dsimp [base]
        rw [← Real.rpow_sub (by norm_num), ← Real.rpow_natCast base m]
        dsimp [base]
        rw [← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hcontra : base ^ m ≤ K_const := by
        rw [← hdiv_rpow]
        dsimp [K_const]
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)]
        linarith
      exact not_lt_of_ge hcontra hbig
  · have hexp_pos : 0 < (1 - 1 / p) - 1 / 2 := by
      have : (1 - 1 / p) - 1 / 2 = (p - 2) / (2 * p) := by field_simp; ring
      rw [this]
      have : 0 < p - 2 := sub_pos.mpr hp_gt
      have : 0 < p := by linarith
      positivity
    let c0 : ℝ := (1 / 6 : ℝ) ^ (1 / p) / 2
    have hc0 : 0 < c0 := by positivity
    let K_const : ℝ := C * Real.sqrt 2 / c0
    let base : ℝ := (2 : ℝ) ^ ((1 - 1 / p) - 1 / 2)
    have hbase : 1 < base := Real.one_lt_rpow (by norm_num) hexp_pos
    obtain ⟨m, _, hbig⟩ := pow_base_gt_one_unbounded hbase K_const
    let N : ℕ := 2 ^ m
    have hN1 : 1 ≤ N := Nat.one_le_two_pow
    let s : ℤ → ℂ := fun n => if 0 ≤ n then rsP m n.toNat else 1
    have hs : ∀ n, s n = 1 ∨ s n = -1 := by
      intro n; dsimp [s]; split_ifs
      · exact rsP_pm m n.toNat
      · exact Or.inl rfl
    have hbound := hC (trigSum (rsP m) N) (memLp_trigSum p _ N) N hN1 s hs
    have hsum_eq : (fun x : AddCircle (1 : ℝ) =>
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          s n * fourierCoeff (trigSum (rsP m) N) n * (@fourier 1 n) x) =
        dirKernel N := by
      ext x
      rw [partialSum_trigSum (rsP m) le_rfl s x]
      dsimp [dirKernel, trigSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsk : s k = rsP m k := by simp [s]
      rw [hsk, rsP_sq]
    rw [hsum_eq] at hbound
    have hlow := dirKernel_lower_bound p hp_gt m
    have hupp := pNorm_rsP_le p hp m
    have hsqrt_eq : Real.sqrt ((2 : ℝ) ^ (m + 1)) = Real.sqrt 2 * (2 : ℝ) ^ ((m : ℝ) / 2) := by
      rw [pow_succ', Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow ((2 : ℝ) ^ m),
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
        show (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) / 2 by ring]
    have hN_pow : ((2 ^ m : ℕ) : ℝ) ^ (1 - 1 / p) = (2 : ℝ) ^ ((m : ℝ) * (1 - 1 / p)) := by
      push_cast
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num)]
    have hpow_le : c0 * (2 : ℝ) ^ ((m : ℝ) * (1 - 1 / p)) ≤
        C * (Real.sqrt 2 * (2 : ℝ) ^ ((m : ℝ) / 2)) := by
      calc c0 * (2 : ℝ) ^ ((m : ℝ) * (1 - 1 / p))
          = ((1 / 6 : ℝ) ^ (1 / p) / 2) * ((2 ^ m : ℕ) : ℝ) ^ (1 - 1 / p) := by
              rw [hN_pow]
        _ ≤ pNorm p (dirKernel N) := hlow
        _ ≤ C * pNorm p (trigSum (rsP m) N) := hbound
        _ ≤ C * Real.sqrt ((2 : ℝ) ^ (m + 1)) := by dsimp [N]; gcongr
        _ = C * (Real.sqrt 2 * (2 : ℝ) ^ ((m : ℝ) / 2)) := by rw [hsqrt_eq]
    have hdiv_rpow : (2 : ℝ) ^ ((m : ℝ) * (1 - 1 / p)) / (2 : ℝ) ^ ((m : ℝ) / 2) = base ^ m := by
      dsimp [base]
      rw [← Real.rpow_sub (by norm_num), ← Real.rpow_natCast base m]
      dsimp [base]
      rw [← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hcontra : base ^ m ≤ K_const := by
      rw [← hdiv_rpow]
      dsimp [K_const]
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) hc0]
      linarith
    exact not_lt_of_ge hcontra hbig

end Main

end OMA.P_mo_366626

theorem OMA.solution : type_of% @OMA.S_mo_366626.main := OMA.P_mo_366626.solution
