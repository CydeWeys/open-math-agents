import OMAStatements.S_mo_287044

open Filter Topology
open scoped BigOperators

namespace OMA.P287044

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma norm_three : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
  change ‖((3 : ℕ) : ℚ_[3])‖ = (3 : ℝ)⁻¹
  exact Padic.norm_p

private lemma exists_alpha :
    ∃ α : ℤ_[3], α ^ 2 = 7 ∧ ∀ q : ℚ, (α : ℚ_[3]) ≠ (q : ℚ_[3]) := by
  let F : Polynomial ℤ_[3] := Polynomial.X ^ 2 - Polynomial.C 7
  have hF_deriv : F.derivative = 2 * Polynomial.X := by
    simp [F]
    norm_num
  have haeval1 : F.aeval (1 : ℤ_[3]) = -6 := by
    simp [F]
    norm_num
  have hderiv1 : F.derivative.aeval (1 : ℤ_[3]) = 2 := by
    simp [hF_deriv]
  have hnorm_val : ‖F.aeval (1 : ℤ_[3])‖ = (3 : ℝ)⁻¹ := by
    rw [haeval1]
    change ‖((-6 : ℤ) : ℚ_[3])‖ = (3 : ℝ)⁻¹
    have h6 : ((-6 : ℤ) : ℚ_[3]) = (3 : ℚ_[3]) * ((-2 : ℤ) : ℚ_[3]) := by norm_num
    rw [h6, norm_mul, norm_three]
    have h2 : ‖((-2 : ℤ) : ℚ_[3])‖ = 1 := by
      rw [Padic.norm_intCast_eq_one_iff]
      decide
    rw [h2, mul_one]
  have hnorm_deriv : ‖F.derivative.aeval (1 : ℤ_[3])‖ = 1 := by
    rw [hderiv1]
    change ‖((2 : ℕ) : ℚ_[3])‖ = 1
    rw [Padic.norm_natCast_eq_one_iff]
    decide
  have hnorm : ‖F.aeval (1 : ℤ_[3])‖ < ‖F.derivative.aeval (1 : ℤ_[3])‖ ^ 2 := by
    rw [hnorm_val, hnorm_deriv]
    norm_num
  obtain ⟨α, hα, _⟩ := hensels_lemma hnorm
  have hα2 : α ^ 2 = 7 := by
    have hsub : α ^ 2 - 7 = 0 := by simpa [F] using hα
    exact sub_eq_zero.mp hsub
  refine ⟨α, hα2, fun q hq => ?_⟩
  have hq2 : (q ^ 2 : ℚ) = 7 := by
    apply (Padic.coe_inj 3).mp
    calc ((q ^ 2 : ℚ) : ℚ_[3]) = (q : ℚ_[3]) ^ 2 := by norm_cast
      _ = (α : ℚ_[3]) ^ 2 := by rw [hq]
      _ = ((α ^ 2 : ℤ_[3]) : ℚ_[3]) := by push_cast; rfl
      _ = ((7 : ℚ) : ℚ_[3]) := by rw [hα2]; norm_cast
  have hnum : (q.num.natAbs) ^ 2 = 7 * q.den ^ 2 := by
    have hq_rat : (q.num : ℚ) ^ 2 = 7 * (q.den : ℚ) ^ 2 := by
      have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hrat := congr_arg (fun x : ℚ => x * (q.den : ℚ) ^ 2) hq2
      rw [← mul_pow, Rat.mul_den_eq_num] at hrat
      exact hrat
    have h_int : q.num ^ 2 = 7 * (q.den : ℤ) ^ 2 := by exact_mod_cast hq_rat
    have h_abs := congr_arg Int.natAbs h_int
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h_abs
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hne_num : q.num.natAbs ≠ 0 := by
    intro h0
    rw [h0] at hnum
    have : q.den = 0 := by nlinarith
    exact q.den_nz this
  have hval := congr_arg (padicValNat 7) hnum
  rw [padicValNat.pow, padicValNat.mul (by norm_num) (pow_ne_zero 2 q.den_nz),
    padicValNat_self, padicValNat.pow] at hval
  omega

private noncomputable def exp3Term (t : ℤ_[3]) (n : ℕ) : ℚ_[3] :=
  (9 * (t : ℚ_[3])) ^ n / (Nat.factorial n : ℚ_[3])

private lemma norm_exp3Term_le (t : ℤ_[3]) (n : ℕ) :
    ‖exp3Term t n‖ ≤ (3 : ℝ)⁻¹ ^ n := by
  unfold exp3Term
  have hfact_ne : (Nat.factorial n : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [norm_div, norm_pow, norm_mul,
    show (9 : ℚ_[3]) = (3 : ℚ_[3]) ^ 2 by norm_num, norm_pow, norm_three,
    Padic.norm_eq_zpow_neg_valuation hfact_ne, Padic.valuation_natCast]
  have ht_le : ‖(t : ℚ_[3])‖ ≤ 1 := t.2
  have hv_le : padicValNat 3 (Nat.factorial n) ≤ n := padicValNat_factorial_le 3 n
  calc ((3 : ℝ)⁻¹ ^ 2 * ‖(t : ℚ_[3])‖) ^ n / (3 : ℝ) ^ (-(padicValNat 3 (Nat.factorial n) : ℤ))
    _ = ((3 : ℝ) ^ (-2 : ℤ) * ‖(t : ℚ_[3])‖) ^ n * (3 : ℝ) ^ (padicValNat 3 (Nat.factorial n) : ℤ) := by
        rw [div_eq_mul_inv, ← zpow_neg, neg_neg, zpow_neg, zpow_two]
        ring_nf
    _ ≤ ((3 : ℝ) ^ (-2 : ℤ) * 1) ^ n * (3 : ℝ) ^ (padicValNat 3 (Nat.factorial n) : ℤ) := by
        gcongr
    _ = (3 : ℝ) ^ (-2 * (n : ℤ) + (padicValNat 3 (Nat.factorial n) : ℤ)) := by
        rw [mul_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
    _ ≤ (3 : ℝ) ^ (-(n : ℤ)) := by
        refine zpow_le_zpow_right₀ (by norm_num) ?_
        omega
    _ = (3 : ℝ)⁻¹ ^ n := by
        rw [zpow_neg, zpow_natCast, inv_pow]

private lemma norm_exp3Term_tail_le (t : ℤ_[3]) {n : ℕ} (hn : 2 ≤ n) :
    ‖exp3Term t n‖ ≤ (3 : ℝ)⁻¹ * ‖9 * (t : ℚ_[3])‖ := by
  unfold exp3Term
  have hfact_ne : (Nat.factorial n : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : 1 ≤ n := by omega
  have hsplit : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
  rw [norm_div, div_eq_mul_inv]
  conv_lhs => lhs; rw [hsplit, pow_succ', norm_mul]
  rw [mul_assoc, mul_comm (3 : ℝ)⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_pow, norm_mul, show (9 : ℚ_[3]) = (3 : ℚ_[3]) ^ 2 by norm_num, norm_pow, norm_three,
    Padic.norm_eq_zpow_neg_valuation hfact_ne, Padic.valuation_natCast, ← zpow_neg, neg_neg]
  have ht_le : ‖(t : ℚ_[3])‖ ≤ 1 := t.2
  have hv_lt : padicValNat 3 (Nat.factorial n) < n := padicValNat_factorial_lt_of_ne_zero 3 (by omega)
  calc ((3 : ℝ)⁻¹ ^ 2 * ‖(t : ℚ_[3])‖) ^ (n - 1) * (3 : ℝ) ^ (padicValNat 3 (Nat.factorial n) : ℤ)
    _ ≤ ((3 : ℝ)⁻¹ ^ 2 * 1) ^ (n - 1) * (3 : ℝ) ^ (padicValNat 3 (Nat.factorial n) : ℤ) := by
        gcongr
    _ = (3 : ℝ) ^ (-2 * ((n - 1 : ℕ) : ℤ) + (padicValNat 3 (Nat.factorial n) : ℤ)) := by
        rw [mul_one, show (3 : ℝ)⁻¹ ^ 2 = (3 : ℝ) ^ (-2 : ℤ) by norm_num,
          ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
    _ ≤ (3 : ℝ) ^ (-1 : ℤ) := by
        refine zpow_le_zpow_right₀ (by norm_num) ?_
        omega
    _ = (3 : ℝ)⁻¹ := by norm_num

private lemma exp3Term_summable_norm (t : ℤ_[3]) :
    Summable fun n => ‖exp3Term t n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_exp3Term_le t)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma exp3Term_summable (t : ℤ_[3]) :
    Summable (exp3Term t) :=
  (exp3Term_summable_norm t).of_norm

private noncomputable def exp3 (t : ℤ_[3]) : ℚ_[3] :=
  ∑' n : ℕ, exp3Term t n

private lemma exp3_zero : exp3 0 = 1 := by
  unfold exp3
  rw [tsum_eq_single 0]
  · simp [exp3Term]
  · intro n hn
    simp [exp3Term, hn]

private lemma exp3_add (s t : ℤ_[3]) : exp3 (s + t) = exp3 s * exp3 t := by
  unfold exp3
  symm
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (exp3Term_summable_norm s) (exp3Term_summable_norm t)]
  refine tsum_congr fun n => ?_
  have hfact_ne : (Nat.factorial n : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsum : ∑ k ∈ Finset.range (n + 1), exp3Term s k * exp3Term t (n - k) =
      (Nat.factorial n : ℚ_[3])⁻¹ * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ_[3]) * (9 * (s : ℚ_[3])) ^ k * (9 * (t : ℚ_[3])) ^ (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk1 : (Nat.factorial k : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk2 : (Nat.factorial (n - k) : ℚ_[3]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hch : (n.choose k : ℚ_[3]) * (Nat.factorial k : ℚ_[3]) *
        (Nat.factorial (n - k) : ℚ_[3]) = (Nat.factorial n : ℚ_[3]) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    unfold exp3Term
    field_simp [hfact_ne, hk1, hk2]
    rw [← hch]
    ring
  rw [hsum]
  have hbin : ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ_[3]) * (9 * (s : ℚ_[3])) ^ k * (9 * (t : ℚ_[3])) ^ (n - k) =
      (9 * (s : ℚ_[3]) + 9 * (t : ℚ_[3])) ^ n := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hbin]
  unfold exp3Term
  push_cast
  ring_nf

private lemma exp3_nsmul (k : ℕ) (t : ℤ_[3]) :
    exp3 ((k : ℤ_[3]) * t) = (exp3 t) ^ k := by
  induction k with
  | zero => simp [exp3_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, exp3_add, ih, pow_succ]

private lemma exp3_norm_sub_one (t : ℤ_[3]) :
    ‖exp3 t - 1‖ = ‖9 * (t : ℚ_[3])‖ := by
  have hs0 : exp3 t = exp3Term t 0 + ∑' n : ℕ, exp3Term t (n + 1) :=
    (exp3Term_summable t).tsum_eq_zero_add
  have hs1 : ∑' n : ℕ, exp3Term t (n + 1) =
      exp3Term t 1 + ∑' n : ℕ, exp3Term t (n + 2) :=
    ((exp3Term_summable t).comp_injective (add_left_injective 1)).tsum_eq_zero_add
  have h0 : exp3Term t 0 = 1 := by simp [exp3Term]
  have h1 : exp3Term t 1 = 9 * (t : ℚ_[3]) := by simp [exp3Term]
  have hsub : exp3 t - 1 = 9 * (t : ℚ_[3]) + ∑' n : ℕ, exp3Term t (n + 2) := by
    rw [hs0, hs1, h0, h1]
    ring
  rw [hsub]
  by_cases ht : t = 0
  · subst ht
    have htail0 : (∑' n : ℕ, exp3Term 0 (n + 2)) = 0 := by
      simp [exp3Term]
    simp [htail0]
  have h9pos : 0 < ‖9 * (t : ℚ_[3])‖ := by
    refine norm_pos_iff.mpr (mul_ne_zero (by norm_num) ?_)
    intro h0'
    apply ht
    exact Subtype.ext h0'
  have htail_sum : Summable fun n : ℕ => exp3Term t (n + 2) :=
    (exp3Term_summable t).comp_injective (add_left_injective 2)
  have htail_norm : ‖∑' n : ℕ, exp3Term t (n + 2)‖ ≤ (3 : ℝ)⁻¹ * ‖9 * (t : ℚ_[3])‖ := by
    refine le_of_tendsto htail_sum.hasSum.norm (Eventually.of_forall fun F => ?_)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n _ => ?_
    exact norm_exp3Term_tail_le t (by omega)
  have hlt : ‖∑' n : ℕ, exp3Term t (n + 2)‖ < ‖9 * (t : ℚ_[3])‖ :=
    htail_norm.trans_lt (by linarith)
  rw [Padic.add_eq_max_of_ne hlt.ne']
  exact max_eq_left hlt.le

private lemma exp3_norm_eq_one (t : ℤ_[3]) : ‖exp3 t‖ = 1 := by
  have hlt : ‖exp3 t - 1‖ < ‖(1 : ℚ_[3])‖ := by
    rw [exp3_norm_sub_one, norm_one, norm_mul,
      show (9 : ℚ_[3]) = (3 : ℚ_[3]) ^ 2 by norm_num, norm_pow, norm_three]
    have ht_le : ‖(t : ℚ_[3])‖ ≤ 1 := t.2
    calc (3 : ℝ)⁻¹ ^ 2 * ‖(t : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ ^ 2 * 1 := by gcongr
      _ < 1 := by norm_num
  exact (Padic.norm_eq_of_norm_sub_lt_right hlt).trans norm_one

private lemma exp3_ne_zero (t : ℤ_[3]) : exp3 t ≠ 0 := by
  intro h0
  have := exp3_norm_eq_one t
  rw [h0, norm_zero] at this
  norm_num at this

private lemma exp3_eq_one_iff (t : ℤ_[3]) : exp3 t = 1 ↔ t = 0 := by
  constructor
  · intro h
    have hn : ‖exp3 t - 1‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [exp3_norm_sub_one, norm_eq_zero, mul_eq_zero] at hn
    rcases hn with h9 | ht
    · norm_num at h9
    · exact Subtype.ext ht
  · rintro rfl
    exact exp3_zero

private lemma exp3_continuous : Continuous exp3 := by
  refine continuous_tsum (fun n => ?_) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    (fun n t => norm_exp3Term_le t n)
  unfold exp3Term
  exact ((continuous_const.mul continuous_subtype_val).pow n).div_const _

private noncomputable def exp3Unit (t : ℤ_[3]) : ℚ_[3]ˣ :=
  Units.mk0 (exp3 t) (exp3_ne_zero t)

private lemma exp3Unit_zero : exp3Unit 0 = 1 := by
  ext
  exact exp3_zero

private lemma exp3Unit_add (s t : ℤ_[3]) : exp3Unit (s + t) = exp3Unit s * exp3Unit t := by
  ext
  exact exp3_add s t

private lemma exp3Unit_continuous : Continuous exp3Unit := by
  rw [Units.continuous_iff]
  refine ⟨exp3_continuous, ?_⟩
  have hinv : (fun t : ℤ_[3] => ((exp3Unit t)⁻¹ : ℚ_[3]ˣ).val) = fun t => exp3 (-t) := by
    ext t
    have hmul : exp3Unit (-t) * exp3Unit t = 1 := by
      rw [← exp3Unit_add, neg_add_cancel, exp3Unit_zero]
    exact (congr_arg Units.val (eq_inv_of_mul_eq_one_left hmul)).symm
  change Continuous (fun t : ℤ_[3] => ((exp3Unit t)⁻¹ : ℚ_[3]ˣ).val)
  rw [hinv]
  exact exp3_continuous.comp continuous_neg

private lemma eq_zero_of_series_vanish_on_padicInt {A : ℕ → ℚ_[3]}
    (hAsum : Summable fun k => ‖A k‖)
    (hvanish : ∀ t : ℤ_[3], ∑' k : ℕ, A k * (t : ℚ_[3]) ^ k = 0) :
    ∀ k : ℕ, A k = 0 := by
  by_contra hne
  push Not at hne
  classical
  let k₀ := Nat.find hne
  have hk₀ : A k₀ ≠ 0 := Nat.find_spec hne
  have hlt : ∀ k < k₀, A k = 0 := fun k hk => by
    by_contra hk'
    exact Nat.find_min hne hk hk'
  have hpos : 0 < ‖A k₀‖ := norm_pos_iff.mpr hk₀
  let S : ℝ := ∑' j : ℕ, ‖A (k₀ + 1 + j)‖
  have hS_sum : Summable fun j : ℕ => ‖A (k₀ + 1 + j)‖ :=
    hAsum.comp_injective (add_right_injective (k₀ + 1))
  have hp_lt : (3 : ℝ)⁻¹ < 1 := by norm_num
  have hbound : ∀ M : ℕ, 1 ≤ M → ‖A k₀‖ ≤ S * (3 : ℝ)⁻¹ ^ M := by
    intro M hM
    let t : ℤ_[3] := (3 : ℤ_[3]) ^ M
    have ht_coe : (t : ℚ_[3]) = (3 : ℚ_[3]) ^ M := by push_cast [t]; rfl
    have ht_ne : (t : ℚ_[3]) ≠ 0 := by
      rw [ht_coe]
      exact pow_ne_zero M (by norm_num)
    have ht_norm : ‖(t : ℚ_[3])‖ = (3 : ℝ)⁻¹ ^ M := by
      rw [ht_coe, norm_pow, norm_three]
    have hsumm : Summable fun k => A k * (t : ℚ_[3]) ^ k := by
      refine Summable.of_norm_bounded hAsum fun k => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) t.2)
    have hshift : ∑' k : ℕ, A k * (t : ℚ_[3]) ^ k =
        ∑' j : ℕ, A (k₀ + j) * (t : ℚ_[3]) ^ (k₀ + j) := by
      rw [← hsumm.sum_add_tsum_nat_add k₀]
      have h0 : ∑ k ∈ Finset.range k₀, A k * (t : ℚ_[3]) ^ k = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [hlt k (Finset.mem_range.mp hk), zero_mul]
      rw [h0, zero_add]
      refine tsum_congr fun j => by ring_nf
    have hsplit : ∑' j : ℕ, A (k₀ + j) * (t : ℚ_[3]) ^ (k₀ + j) =
        A k₀ * (t : ℚ_[3]) ^ k₀ +
          ∑' j : ℕ, A (k₀ + 1 + j) * (t : ℚ_[3]) ^ (k₀ + 1 + j) := by
      have hsumm' : Summable fun j : ℕ => A (k₀ + j) * (t : ℚ_[3]) ^ (k₀ + j) :=
        hsumm.comp_injective (add_right_injective k₀)
      rw [hsumm'.tsum_eq_zero_add]
      simp [add_assoc, add_comm 1]
    have hzero : A k₀ * (t : ℚ_[3]) ^ k₀ +
        ∑' j : ℕ, A (k₀ + 1 + j) * (t : ℚ_[3]) ^ (k₀ + 1 + j) = 0 := by
      rw [← hsplit, ← hshift]
      exact hvanish t
    have htail_sum : Summable fun j : ℕ => A (k₀ + 1 + j) * (t : ℚ_[3]) ^ (j + 1) := by
      refine Summable.of_norm_bounded hS_sum fun j => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) t.2)
    have hfactor : ∑' j : ℕ, A (k₀ + 1 + j) * (t : ℚ_[3]) ^ (k₀ + 1 + j) =
        (t : ℚ_[3]) ^ k₀ * ∑' j : ℕ, A (k₀ + 1 + j) * (t : ℚ_[3]) ^ (j + 1) := by
      rw [← htail_sum.tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [show k₀ + 1 + j = k₀ + (j + 1) by omega, pow_add]
      ring
    rw [hfactor] at hzero
    have hpow_ne : (t : ℚ_[3]) ^ k₀ ≠ 0 := pow_ne_zero k₀ ht_ne
    have hcancel : A k₀ + ∑' j : ℕ, A (k₀ + 1 + j) * (t : ℚ_[3]) ^ (j + 1) = 0 := by
      apply mul_right_cancel₀ hpow_ne
      linear_combination hzero
    have hA_eq : A k₀ = - ∑' j : ℕ, A (k₀ + 1 + j) * (t : ℚ_[3]) ^ (j + 1) :=
      eq_neg_of_add_eq_zero_left hcancel
    rw [hA_eq, norm_neg]
    refine le_of_tendsto htail_sum.hasSum.norm ?_
    filter_upwards with F
    refine (norm_sum_le F _).trans ?_
    have hF : ∑ j ∈ F, ‖A (k₀ + 1 + j) * (t : ℚ_[3]) ^ (j + 1)‖ ≤
        ∑ j ∈ F, ‖A (k₀ + 1 + j)‖ * (3 : ℝ)⁻¹ ^ M := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_pow, ht_norm, pow_succ']
      have hpow_le : ((3 : ℝ)⁻¹ ^ M) ^ j ≤ 1 :=
        pow_le_one₀ (by positivity) (pow_le_one₀ (by positivity) hp_lt.le)
      calc ‖A (k₀ + 1 + j)‖ * ((3 : ℝ)⁻¹ ^ M * ((3 : ℝ)⁻¹ ^ M) ^ j)
        _ ≤ ‖A (k₀ + 1 + j)‖ * ((3 : ℝ)⁻¹ ^ M * 1) := by gcongr
        _ = ‖A (k₀ + 1 + j)‖ * (3 : ℝ)⁻¹ ^ M := by rw [mul_one]
    refine hF.trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right (hS_sum.sum_le_tsum F (fun _ _ => norm_nonneg _))
      (by positivity)
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  have htend : Tendsto (fun M : ℕ => S * (3 : ℝ)⁻¹ ^ M) atTop (𝓝 (S * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp_lt)
  rw [mul_zero] at htend
  have hle0 : ‖A k₀‖ ≤ 0 := ge_of_tendsto htend (eventually_atTop.mpr ⟨1, hbound⟩)
  linarith

private lemma vandermonde_zero {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (c β : ι → ℚ_[3]) (hβ : ∀ i ∈ S, ∀ j ∈ S, β i = β j → i = j)
    (hsum : ∀ k : ℕ, ∑ i ∈ S, c i * β i ^ k = 0) :
    ∀ i ∈ S, c i = 0 := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a S' ha ih =>
    intro i hi
    have hβ' : ∀ x ∈ S', ∀ y ∈ S', β x = β y → x = y := fun x hx y hy =>
      hβ x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hsum' : ∀ k : ℕ, ∑ x ∈ S', (c x * (β x - β a)) * β x ^ k = 0 := by
      intro k
      have hk1 := hsum (k + 1)
      have hk0 := hsum k
      rw [Finset.sum_insert ha] at hk1 hk0
      have hsum_sub : ∑ x ∈ S', (c x * (β x - β a)) * β x ^ k =
          (c a * β a ^ (k + 1) + ∑ x ∈ S', c x * β x ^ (k + 1)) -
            β a * (c a * β a ^ k + ∑ x ∈ S', c x * β x ^ k) := by
        have hsub : ∑ x ∈ S', c x * (β x - β a) * β x ^ k =
            (∑ x ∈ S', c x * β x ^ (k + 1)) - ∑ x ∈ S', β a * (c x * β x ^ k) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hsub, mul_add, Finset.mul_sum]
        ring
      rw [hsum_sub, hk1, hk0, mul_zero, sub_zero]
    have hc_rest : ∀ x ∈ S', c x = 0 := by
      intro x hx
      have hcx := ih (fun x => c x * (β x - β a)) hβ' hsum' x hx
      rcases mul_eq_zero.mp hcx with h0 | hdiff
      · exact h0
      · exfalso
        apply ha
        have hxa : x = a := hβ x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self a S')
          (sub_eq_zero.mp hdiff)
        rwa [← hxa]
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · have hk0 := hsum 0
      rw [Finset.sum_insert ha, pow_zero, mul_one] at hk0
      have hrest0 : ∑ x ∈ S', c x * β x ^ 0 = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [hc_rest x hx, zero_mul]
      rw [hrest0, add_zero] at hk0
      exact hk0
    · exact hc_rest i hi'

end OMA.P287044

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287044.main) := by
  intro hmain
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨α, hα2, hα_irr⟩ := OMA.P287044.exists_alpha
  let φ : ℤ_[3] → ℚ_[3]ˣ × ℚ_[3]ˣ :=
    fun t => (OMA.P287044.exp3Unit t, OMA.P287044.exp3Unit (α * t))
  let C : Subgroup (ℚ_[3]ˣ × ℚ_[3]ˣ) :=
    { carrier := Set.range φ
      one_mem' := ⟨0, by simp [φ, OMA.P287044.exp3Unit_zero]⟩
      mul_mem' := by
        rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
        refine ⟨s + t, ?_⟩
        ext <;> simp [φ, OMA.P287044.exp3Unit_add, mul_add]
      inv_mem' := by
        rintro _ ⟨t, rfl⟩
        refine ⟨-t, ?_⟩
        refine Prod.ext ?_ ?_
        · apply Units.ext
          have h1 : OMA.P287044.exp3Unit (-t) * OMA.P287044.exp3Unit t = 1 := by
            rw [← OMA.P287044.exp3Unit_add, neg_add_cancel, OMA.P287044.exp3Unit_zero]
          exact congr_arg Units.val (eq_inv_of_mul_eq_one_left h1)
        · apply Units.ext
          have h2 : OMA.P287044.exp3Unit (α * (-t)) * OMA.P287044.exp3Unit (α * t) = 1 := by
            rw [← OMA.P287044.exp3Unit_add, ← mul_add, neg_add_cancel, mul_zero,
              OMA.P287044.exp3Unit_zero]
          exact congr_arg Units.val (eq_inv_of_mul_eq_one_left h2) }
  have hφ_cont : Continuous φ :=
    OMA.P287044.exp3Unit_continuous.prodMk
      (OMA.P287044.exp3Unit_continuous.comp (continuous_const.mul continuous_id))
  have hC_compact : IsCompact (C : Set (ℚ_[3]ˣ × ℚ_[3]ˣ)) :=
    isCompact_range hφ_cont
  have hC_dense : OMA.S_mo_287044.ZariskiDense 3 (C : Set _) := by
    intro f hf
    have hf_eval : ∀ t : ℤ_[3],
        ∑ m ∈ f.support, f.coeff m *
          OMA.P287044.exp3 (((m 0 : ℤ_[3]) + (m 1 : ℤ_[3]) * α) * t) = 0 := by
      intro t
      have ht := hf (φ t) ⟨t, rfl⟩
      rw [f.as_sum, map_sum] at ht
      rw [← ht]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp),
        Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change f.coeff m * (OMA.P287044.exp3 (((m 0 : ℤ_[3]) + (m 1 : ℤ_[3]) * α) * t)) =
        f.coeff m * ((OMA.P287044.exp3 t) ^ (m 0) * (OMA.P287044.exp3 (α * t)) ^ (m 1))
      rw [← OMA.P287044.exp3_nsmul, ← OMA.P287044.exp3_nsmul, ← OMA.P287044.exp3_add, add_mul,
        mul_assoc]
    let β : (Fin 2 →₀ ℕ) → ℤ_[3] := fun m => (m 0 : ℤ_[3]) + (m 1 : ℤ_[3]) * α
    let A : ℕ → ℚ_[3] := fun k =>
      ∑ m ∈ f.support, f.coeff m * ((9 * (β m : ℚ_[3])) ^ k / (Nat.factorial k : ℚ_[3]))
    have hAsum : Summable fun k => ‖A k‖ := by
      have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖A k‖ ≤ M * (3 : ℝ)⁻¹ ^ k := by
        refine ⟨∑ m ∈ f.support, ‖f.coeff m‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
          fun k => ?_⟩
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (OMA.P287044.norm_exp3Term_le (β m) k) (norm_nonneg _)
      obtain ⟨M, _, hMk⟩ := hM
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hMk
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M)
    have hvanish : ∀ t : ℤ_[3], ∑' k : ℕ, A k * (t : ℚ_[3]) ^ k = 0 := by
      intro t
      have hterm_sum : ∀ m ∈ f.support,
          Summable fun k : ℕ => f.coeff m * OMA.P287044.exp3Term (β m * t) k :=
        fun m _ => (OMA.P287044.exp3Term_summable (β m * t)).mul_left _
      have htsum_eq : (∑' k : ℕ, A k * (t : ℚ_[3]) ^ k) =
          ∑ m ∈ f.support, f.coeff m * OMA.P287044.exp3 (β m * t) := by
        calc (∑' k : ℕ, A k * (t : ℚ_[3]) ^ k)
          _ = ∑' k : ℕ, ∑ m ∈ f.support, f.coeff m * OMA.P287044.exp3Term (β m * t) k := by
              refine tsum_congr fun k => ?_
              simp only [A, Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ => ?_
              unfold OMA.P287044.exp3Term
              push_cast
              ring_nf
          _ = ∑ m ∈ f.support, ∑' k : ℕ, f.coeff m * OMA.P287044.exp3Term (β m * t) k :=
              Summable.tsum_finsetSum hterm_sum
          _ = ∑ m ∈ f.support, f.coeff m * OMA.P287044.exp3 (β m * t) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [tsum_mul_left]
              rfl
      rw [htsum_eq]
      exact hf_eval t
    have hA0 := OMA.P287044.eq_zero_of_series_vanish_on_padicInt hAsum hvanish
    have hpow0 : ∀ k : ℕ, ∑ m ∈ f.support, f.coeff m * (β m : ℚ_[3]) ^ k = 0 := by
      intro k
      have hk := hA0 k
      have hfactor : A k = (9 ^ k / (Nat.factorial k : ℚ_[3])) *
          ∑ m ∈ f.support, f.coeff m * (β m : ℚ_[3]) ^ k := by
        simp only [A, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      rw [hfactor, mul_eq_zero] at hk
      rcases hk with h9k | hsum
      · exfalso
        have h9ne : (9 : ℚ_[3]) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        have hfk : (Nat.factorial k : ℚ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        exact div_ne_zero h9ne hfk h9k
      · exact hsum
    have hβ_inj : ∀ m ∈ f.support, ∀ m' ∈ f.support,
        (β m : ℚ_[3]) = (β m' : ℚ_[3]) → m = m' := by
      intro m _ m' _ hbm
      have hbm' : (m 0 : ℚ_[3]) + (m 1 : ℚ_[3]) * (α : ℚ_[3]) =
          (m' 0 : ℚ_[3]) + (m' 1 : ℚ_[3]) * (α : ℚ_[3]) := by
        simpa [β] using hbm
      by_cases h1 : m 1 = m' 1
      · have h0 : (m 0 : ℚ_[3]) = (m' 0 : ℚ_[3]) := by
          rw [h1] at hbm'
          exact add_right_cancel hbm'
        have h0' : m 0 = m' 0 := Nat.cast_injective h0
        ext i
        fin_cases i <;> assumption
      · exfalso
        have hdiff1 : ((m 1 : ℚ) - (m' 1 : ℚ)) ≠ 0 := by
          intro h0
          apply h1
          exact_mod_cast sub_eq_zero.mp h0
        let q : ℚ := ((m' 0 : ℚ) - (m 0 : ℚ)) / ((m 1 : ℚ) - (m' 1 : ℚ))
        apply hα_irr q
        have hcast : ((m 1 : ℚ_[3]) - (m' 1 : ℚ_[3])) * (α : ℚ_[3]) =
            (m' 0 : ℚ_[3]) - (m 0 : ℚ_[3]) := by
          linear_combination hbm'
        have hne3 : (m 1 : ℚ_[3]) - (m' 1 : ℚ_[3]) ≠ 0 := by
          intro h0
          apply hdiff1
          apply (Padic.coe_inj 3).mp
          push_cast
          exact h0
        have hq' : (q : ℚ_[3]) = ((m' 0 : ℚ_[3]) - (m 0 : ℚ_[3])) /
            ((m 1 : ℚ_[3]) - (m' 1 : ℚ_[3])) := by
          simp only [q]
          push_cast
          rfl
        rw [hq', eq_div_iff hne3]
        linear_combination hcast
    have hc0 := OMA.P287044.vandermonde_zero f.support f.coeff (fun m => (β m : ℚ_[3]))
      hβ_inj hpow0
    ext m
    by_cases hm : m ∈ f.support
    · exact hc0 m hm
    · exact MvPolynomial.notMem_support_iff.mp hm
  obtain ⟨U, hU_open, _, hUC⟩ := hmain 3 C hC_compact hC_dense
  have hU_nhds : (U : Set (ℚ_[3]ˣ × ℚ_[3]ˣ)) ∈ 𝓝 (1, 1) :=
    hU_open.mem_nhds U.one_mem
  have h13_ne : ∀ k : ℕ, 1 ≤ k → 1 + (3 : ℚ_[3]) ^ k ≠ 0 := by
    intro k hk h0
    have hnorm1 : ‖(1 : ℚ_[3])‖ = 1 := norm_one
    have hnorm3 : ‖(3 : ℚ_[3]) ^ k‖ < 1 := by
      rw [norm_pow, OMA.P287044.norm_three]
      exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have hsub : ‖1 + (3 : ℚ_[3]) ^ k‖ = 1 := by
      rw [Padic.add_eq_max_of_ne (by rw [hnorm1]; exact hnorm3.ne'), hnorm1]
      exact max_eq_left hnorm3.le
    rw [h0, norm_zero] at hsub
    norm_num at hsub
  let g : ℕ → ℚ_[3]ˣ := fun k =>
    if hk : 1 ≤ k then Units.mk0 (1 + (3 : ℚ_[3]) ^ k) (h13_ne k hk) else 1
  have hg_tend : Tendsto (fun k : ℕ => (g k, (1 : ℚ_[3]ˣ))) atTop (𝓝 (1, 1)) := by
    refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    rw [Units.isEmbedding_val₀.tendsto_nhds_iff]
    have hpow : Tendsto (fun k : ℕ => (3 : ℚ_[3]) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [OMA.P287044.norm_three]; norm_num)
    have hadd : Tendsto (fun k : ℕ => 1 + (3 : ℚ_[3]) ^ k) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hpow
    rw [add_zero] at hadd
    refine hadd.congr' (eventually_atTop.mpr ⟨1, fun k hk => ?_⟩)
    simp [g, hk]
  have hev : ∀ᶠ k : ℕ in atTop, (g k, (1 : ℚ_[3]ˣ)) ∈ (U : Set (ℚ_[3]ˣ × ℚ_[3]ˣ)) :=
    hg_tend hU_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let k := max N 1
  have hk1 : 1 ≤ k := le_max_right N 1
  have hkU : (g k, (1 : ℚ_[3]ˣ)) ∈ (U : Set (ℚ_[3]ˣ × ℚ_[3]ˣ)) := hN k (le_max_left N 1)
  obtain ⟨t, ht⟩ := hUC hkU
  have ht2 : OMA.P287044.exp3 (α * t) = 1 := congr_arg (fun z : ℚ_[3]ˣ × ℚ_[3]ˣ => (z.2 : ℚ_[3])) ht
  have hat0 : α * t = 0 := (OMA.P287044.exp3_eq_one_iff (α * t)).mp ht2
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0] at hα2
    norm_num at hα2
  have ht0 : t = 0 := (mul_eq_zero.mp hat0).resolve_left hα0
  have ht1 : OMA.P287044.exp3 t = (g k : ℚ_[3]) :=
    congr_arg (fun z : ℚ_[3]ˣ × ℚ_[3]ˣ => (z.1 : ℚ_[3])) ht
  rw [ht0, OMA.P287044.exp3_zero] at ht1
  simp only [g, hk1, ↓reduceDIte, Units.val_mk0] at ht1
  have h3k0 : (3 : ℚ_[3]) ^ k = 0 := by linear_combination -ht1
  exact pow_ne_zero k (by norm_num) h3k0
