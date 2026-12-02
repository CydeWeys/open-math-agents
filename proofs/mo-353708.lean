import OMAStatements.S_mo_353708

open OMA.S_mo_353708 Set Filter Topology

private def freq (n : ℕ) : ℕ := 4 ^ ((n + 3) ^ 2)

private noncomputable def sqrtFreq (n : ℕ) : ℝ := (2 : ℝ) ^ ((n + 3) ^ 2)

private lemma sqrtFreq_pos (n : ℕ) : 0 < sqrtFreq n := by
  dsimp only [sqrtFreq]; positivity

private lemma sqrtFreq_sq (n : ℕ) : (sqrtFreq n) ^ 2 = (freq n : ℝ) := by
  simp only [sqrtFreq, freq, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma freq_pos (n : ℕ) : 0 < (freq n : ℝ) := by
  rw [← sqrtFreq_sq]; positivity [sqrtFreq_pos n]

private lemma sqrtFreq_step (n : ℕ) : 128 * sqrtFreq n ≤ sqrtFreq (n + 1) := by
  have hexp : (n + 1 + 3) ^ 2 = (n + 3) ^ 2 + (2 * n + 7) := by ring
  dsimp only [sqrtFreq]
  rw [hexp, pow_add, mul_comm]
  gcongr
  calc (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
    _ ≤ (2 : ℝ) ^ (2 * n + 7) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma sqrtFreq_ge_mul_pow (n k : ℕ) :
    sqrtFreq n * (128 : ℝ) ^ k ≤ sqrtFreq (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
    have h1 := sqrtFreq_step (n + k)
    linarith [mul_le_mul_of_nonneg_right ih (by norm_num : (0 : ℝ) ≤ 128)]

private lemma inv_sqrtFreq_le_geom (n k : ℕ) :
    (sqrtFreq (n + k))⁻¹ ≤ (sqrtFreq n)⁻¹ * ((1 / 128 : ℝ) ^ k) := by
  have h1 := sqrtFreq_ge_mul_pow n k
  have h2 : 0 < sqrtFreq n := sqrtFreq_pos n
  have h3 : 0 < sqrtFreq (n + k) := sqrtFreq_pos (n + k)
  rw [one_div, inv_pow, ← mul_inv]
  exact inv_anti₀ (by positivity) h1

private lemma summable_inv_sqrtFreq_shift (m : ℕ) :
    Summable (fun k => (sqrtFreq (m + k))⁻¹) := by
  refine Summable.of_nonneg_of_le (fun _ => inv_nonneg.mpr (sqrtFreq_pos _).le)
    (fun k => inv_sqrtFreq_le_geom m k) ?_
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma tsum_inv_sqrtFreq_shift_le (m : ℕ) :
    (∑' k : ℕ, (sqrtFreq (m + k))⁻¹) ≤ 2 * (sqrtFreq m)⁻¹ := by
  have hgeom : Summable (fun k : ℕ => (sqrtFreq m)⁻¹ * ((1 / 128 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc (∑' k : ℕ, (sqrtFreq (m + k))⁻¹)
      ≤ ∑' k : ℕ, (sqrtFreq m)⁻¹ * ((1 / 128 : ℝ) ^ k) :=
        (summable_inv_sqrtFreq_shift m).tsum_le_tsum (fun k => inv_sqrtFreq_le_geom m k) hgeom
    _ = (sqrtFreq m)⁻¹ * ∑' k : ℕ, ((1 / 128 : ℝ) ^ k) := tsum_mul_left
    _ = (sqrtFreq m)⁻¹ * (1 - 1 / 128)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ ≤ 2 * (sqrtFreq m)⁻¹ := by
        have := (sqrtFreq_pos m).le
        nlinarith [inv_nonneg.mpr this]

private lemma sum_sqrtFreq_le (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1), sqrtFreq n) ≤ 2 * sqrtFreq m := by
  induction m with
  | zero => simp; linarith [sqrtFreq_pos 0]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep := sqrtFreq_step k
    linarith [sqrtFreq_pos k]

private lemma sum_sqrtFreq_lt_le (m : ℕ) :
    (∑ n ∈ Finset.range m, sqrtFreq n) ≤ (1 / 64) * sqrtFreq m := by
  cases m with
  | zero => simp; positivity [sqrtFreq_pos 0]
  | succ k =>
    have h1 := sum_sqrtFreq_le k
    have h2 := sqrtFreq_step k
    linarith

private noncomputable def term (n : ℕ) (x : ℝ) : ℝ :=
  (sqrtFreq n)⁻¹ * Real.sin (2 * Real.pi * (freq n : ℝ) * x)

private lemma abs_term_le (n : ℕ) (x : ℝ) : |term n x| ≤ (sqrtFreq n)⁻¹ := by
  dsimp only [term]
  rw [abs_mul, abs_of_pos (inv_pos.mpr (sqrtFreq_pos n))]
  calc (sqrtFreq n)⁻¹ * |Real.sin (2 * Real.pi * (freq n : ℝ) * x)|
      ≤ (sqrtFreq n)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (inv_nonneg.mpr (sqrtFreq_pos n).le)
    _ = (sqrtFreq n)⁻¹ := mul_one _

private lemma summable_term (x : ℝ) : Summable (fun n => term n x) := by
  refine Summable.of_norm_bounded (g := fun n => (sqrtFreq n)⁻¹) ?_ (fun n => abs_term_le n x)
  simpa using summable_inv_sqrtFreq_shift 0

private noncomputable def lacF (x : ℝ) : ℝ := ∑' n : ℕ, term n x

private lemma continuous_lacF : Continuous lacF := by
  refine continuous_tsum (fun n => by unfold term; fun_prop)
    (by simpa using summable_inv_sqrtFreq_shift 0) (fun n x => abs_term_le n x)

private lemma abs_term_sub_le_lip (n : ℕ) (x y : ℝ) :
    |term n x - term n y| ≤ 2 * Real.pi * sqrtFreq n * |x - y| := by
  dsimp only [term]
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (sqrtFreq_pos n))]
  have hsin : |Real.sin (2 * Real.pi * (freq n : ℝ) * x) -
      Real.sin (2 * Real.pi * (freq n : ℝ) * y)| ≤
      |2 * Real.pi * (freq n : ℝ) * x - 2 * Real.pi * (freq n : ℝ) * y| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul
      (2 * Real.pi * (freq n : ℝ) * x) (2 * Real.pi * (freq n : ℝ) * y)
  have hsub : 2 * Real.pi * (freq n : ℝ) * x - 2 * Real.pi * (freq n : ℝ) * y =
      2 * Real.pi * (freq n : ℝ) * (x - y) := by ring
  have hpos_coeff : 0 < 2 * Real.pi * (freq n : ℝ) :=
    mul_pos (mul_pos two_pos Real.pi_pos) (freq_pos n)
  rw [hsub, abs_mul, abs_of_pos hpos_coeff] at hsin
  calc (sqrtFreq n)⁻¹ * |Real.sin (2 * Real.pi * (freq n : ℝ) * x) -
        Real.sin (2 * Real.pi * (freq n : ℝ) * y)|
      ≤ (sqrtFreq n)⁻¹ * (2 * Real.pi * (freq n : ℝ) * |x - y|) :=
        mul_le_mul_of_nonneg_left hsin (inv_nonneg.mpr (sqrtFreq_pos n).le)
    _ = 2 * Real.pi * sqrtFreq n * |x - y| := by
        rw [← sqrtFreq_sq]
        have hpos := (sqrtFreq_pos n).ne'
        field_simp

private lemma abs_term_sub_le_two (n : ℕ) (x y : ℝ) :
    |term n x - term n y| ≤ 2 * (sqrtFreq n)⁻¹ := by
  calc |term n x - term n y| ≤ |term n x| + |term n y| := abs_sub _ _
    _ ≤ (sqrtFreq n)⁻¹ + (sqrtFreq n)⁻¹ := add_le_add (abs_term_le n x) (abs_term_le n y)
    _ = 2 * (sqrtFreq n)⁻¹ := by ring

private lemma lacF_sub_eq_sum_add_tsum (m : ℕ) (x y : ℝ) :
    lacF x - lacF y =
      (∑ n ∈ Finset.range m, (term n x - term n y)) +
        ∑' k : ℕ, (term (m + k) x - term (m + k) y) := by
  have hsub : lacF x - lacF y = ∑' n : ℕ, (term n x - term n y) :=
    ((summable_term x).tsum_sub (summable_term y)).symm
  rw [hsub, ← ((summable_term x).sub (summable_term y)).sum_add_tsum_nat_add m]
  congr 1
  exact tsum_congr fun k => by rw [add_comm]

private lemma lacF_inLip : InLip 0 (1 / 2) 0 1 lacF := by
  refine ⟨contDiffOn_zero.mpr continuous_lacF.continuousOn, 4 * Real.pi + 4,
    by positivity [Real.pi_pos], fun x _ y _ => ?_⟩
  simp only [iteratedDerivWithin_zero]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hex : ∃ n : ℕ, 1 / |x - y| < (freq n : ℝ) := by
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / |x - y|)
      refine ⟨n, hn.trans_le ?_⟩
      have h1 : n ≤ (n + 3) ^ 2 := by nlinarith
      have h2 : n ≤ 4 ^ ((n + 3) ^ 2) := h1.trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num)))
      exact_mod_cast h2
    classical
    let m := Nat.find hex
    have hm_gt : 1 / |x - y| < (freq m : ℝ) := Nat.find_spec hex
    have hm_le : ∀ n < m, (freq n : ℝ) ≤ 1 / |x - y| := fun n hn =>
      not_lt.mp (Nat.find_min hex hn)
    have hsplit := lacF_sub_eq_sum_add_tsum m x y
    have hlow : |∑ n ∈ Finset.range m, (term n x - term n y)| ≤ 4 * Real.pi * Real.sqrt |x - y| := by
      cases hm_eq : m with
      | zero => simp; positivity [Real.pi_pos]
      | succ k =>
        rw [hm_eq] at hm_le
        have hk : (freq k : ℝ) ≤ 1 / |x - y| := hm_le k (Nat.lt_succ_self k)
        have hk_sqrt : sqrtFreq k * |x - y| ≤ Real.sqrt |x - y| := by
          rw [← Real.sqrt_sq (mul_nonneg (sqrtFreq_pos k).le hd.le)]
          apply Real.sqrt_le_sqrt
          have hfd : (freq k : ℝ) * |x - y| ≤ 1 := (le_div_iff₀ hd).mp hk
          rw [mul_pow, sqrtFreq_sq]
          nlinarith
        calc |∑ n ∈ Finset.range (k + 1), (term n x - term n y)|
            ≤ ∑ n ∈ Finset.range (k + 1), |term n x - term n y| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.range (k + 1), (2 * Real.pi * sqrtFreq n * |x - y|) :=
              Finset.sum_le_sum fun n _ => abs_term_sub_le_lip n x y
          _ = 2 * Real.pi * |x - y| * ∑ n ∈ Finset.range (k + 1), sqrtFreq n := by
              rw [Finset.mul_sum]; congr 1; ext n; ring
          _ ≤ 2 * Real.pi * |x - y| * (2 * sqrtFreq k) := by
              gcongr; exact sum_sqrtFreq_le k
          _ = 4 * Real.pi * (sqrtFreq k * |x - y|) := by ring
          _ ≤ 4 * Real.pi * Real.sqrt |x - y| := by gcongr
    have hhigh : |∑' k : ℕ, (term (m + k) x - term (m + k) y)| ≤ 4 * Real.sqrt |x - y| := by
      have hsumm : Summable (fun k => 2 * (sqrtFreq (m + k))⁻¹) :=
        (summable_inv_sqrtFreq_shift m).mul_left 2
      have hinv_le : (sqrtFreq m)⁻¹ ≤ Real.sqrt |x - y| := by
        rw [← Real.sqrt_sq (inv_nonneg.mpr (sqrtFreq_pos m).le)]
        apply Real.sqrt_le_sqrt
        rw [inv_pow, sqrtFreq_sq]
        have h1 : 1 < (freq m : ℝ) * |x - y| := (div_lt_iff₀ hd).mp hm_gt
        rw [inv_le_iff_one_le_mul₀ (freq_pos m)]
        linarith
      calc |∑' k : ℕ, (term (m + k) x - term (m + k) y)|
          ≤ ∑' k : ℕ, |term (m + k) x - term (m + k) y| := by
            simpa only [Real.norm_eq_abs] using
              norm_tsum_le_tsum_norm (f := fun k => term (m + k) x - term (m + k) y)
                (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
                  (fun k => by simpa only [Real.norm_eq_abs] using abs_term_sub_le_two (m + k) x y)
                  hsumm)
        _ ≤ ∑' k : ℕ, 2 * (sqrtFreq (m + k))⁻¹ :=
            (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
              (fun k => abs_term_sub_le_two (m + k) x y) hsumm).tsum_le_tsum
              (fun k => abs_term_sub_le_two (m + k) x y) hsumm
        _ = 2 * ∑' k : ℕ, (sqrtFreq (m + k))⁻¹ := tsum_mul_left
        _ ≤ 2 * (2 * (sqrtFreq m)⁻¹) := by gcongr; exact tsum_inv_sqrtFreq_shift_le m
        _ = 4 * (sqrtFreq m)⁻¹ := by ring
        _ ≤ 4 * Real.sqrt |x - y| := by gcongr
    rw [hsplit, ← Real.sqrt_eq_rpow]
    calc |(∑ n ∈ Finset.range m, (term n x - term n y)) +
          ∑' k : ℕ, (term (m + k) x - term (m + k) y)|
        ≤ |∑ n ∈ Finset.range m, (term n x - term n y)| +
          |∑' k : ℕ, (term (m + k) x - term (m + k) y)| := abs_add_le _ _
      _ ≤ 4 * Real.pi * Real.sqrt |x - y| + 4 * Real.sqrt |x - y| := add_le_add hlow hhigh
      _ = (4 * Real.pi + 4) * Real.sqrt |x - y| := by ring

private lemma sin_shift_pos_ge_half (θ : ℝ) :
    (1 / 2 : ℝ) ≤ |Real.sin (θ + Real.pi / 2) - Real.sin θ| ∨
    (1 / 2 : ℝ) ≤ |Real.sin (θ + Real.pi) - Real.sin θ| := by
  rw [Real.sin_add_pi_div_two, Real.sin_add_pi]
  by_cases h : (1 / 4 : ℝ) ≤ |Real.sin θ|
  · right
    have : -Real.sin θ - Real.sin θ = -(2 * Real.sin θ) := by ring
    rw [this, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · left
    push Not at h
    have hcos : (3 / 4 : ℝ) < |Real.cos θ| := by
      have hsq : (3 / 4 : ℝ) ^ 2 < (Real.cos θ) ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq θ
        have h2 : (Real.sin θ) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin θ)]
        linarith
      nlinarith [sq_abs (Real.cos θ), abs_nonneg (Real.cos θ)]
    have htri := abs_sub_abs_le_abs_sub (Real.cos θ) (Real.sin θ)
    linarith

private lemma sin_shift_neg_ge_half (θ : ℝ) :
    (1 / 2 : ℝ) ≤ |Real.sin (θ - Real.pi / 2) - Real.sin θ| ∨
    (1 / 2 : ℝ) ≤ |Real.sin (θ - Real.pi) - Real.sin θ| := by
  rw [Real.sin_sub_pi_div_two, Real.sin_sub_pi]
  by_cases h : (1 / 4 : ℝ) ≤ |Real.sin θ|
  · right
    have : -Real.sin θ - Real.sin θ = -(2 * Real.sin θ) := by ring
    rw [this, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · left
    push Not at h
    have hcos : (3 / 4 : ℝ) < |Real.cos θ| := by
      have hsq : (3 / 4 : ℝ) ^ 2 < (Real.cos θ) ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq θ
        have h2 : (Real.sin θ) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (Real.sin θ)]
        linarith
      nlinarith [sq_abs (Real.cos θ), abs_nonneg (Real.cos θ)]
    have : |-Real.cos θ - Real.sin θ| = |Real.cos θ - (-Real.sin θ)| := by
      rw [← abs_neg]; congr 1; ring
    rw [this]
    have htri := abs_sub_abs_le_abs_sub (Real.cos θ) (-Real.sin θ)
    rw [abs_neg] at htri
    linarith

private lemma lacF_lower_osc (x₀ : ℝ) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    ∃ y ∈ Set.Icc (0 : ℝ) 1,
      1 / (4 * (freq m : ℝ)) ≤ |y - x₀| ∧
      |y - x₀| ≤ 1 / (2 * (freq m : ℝ)) ∧
      (1 / 4) * (sqrtFreq m)⁻¹ ≤ |lacF y - lacF x₀| := by
  have hfm : 4 ≤ (freq m : ℝ) := by
    dsimp only [freq]
    have h1 : 1 ≤ (m + 3) ^ 2 := Nat.one_le_pow 2 (m + 3) (by omega)
    have h2 : 4 ^ 1 ≤ 4 ^ ((m + 3) ^ 2) := Nat.pow_le_pow_right (by norm_num) h1
    exact_mod_cast h2
  have hfpos : 0 < (freq m : ℝ) := by linarith
  have hchoice : ∃ y ∈ Set.Icc (0 : ℝ) 1,
      1 / (4 * (freq m : ℝ)) ≤ |y - x₀| ∧ |y - x₀| ≤ 1 / (2 * (freq m : ℝ)) ∧
      (1 / 2 : ℝ) ≤ |Real.sin (2 * Real.pi * (freq m : ℝ) * y) -
        Real.sin (2 * Real.pi * (freq m : ℝ) * x₀)| := by
    by_cases hhalf : x₀ ≤ 1 / 2
    · rcases sin_shift_pos_ge_half (2 * Real.pi * (freq m : ℝ) * x₀) with h1 | h2
      · refine ⟨x₀ + 1 / (4 * (freq m : ℝ)), ⟨by linarith [hx₀.1, div_pos one_pos (by positivity : 0 < 4 * (freq m : ℝ))],
          by have : 1 / (4 * (freq m : ℝ)) ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
             linarith⟩, ?_, ?_, ?_⟩
        · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        · convert h1 using 3; field_simp; ring
      · refine ⟨x₀ + 1 / (2 * (freq m : ℝ)), ⟨by linarith [hx₀.1, div_pos one_pos (by positivity : 0 < 2 * (freq m : ℝ))],
          by have : 1 / (2 * (freq m : ℝ)) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
             linarith⟩, ?_, ?_, ?_⟩
        · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
        · convert h2 using 3; field_simp
    · push Not at hhalf
      rcases sin_shift_neg_ge_half (2 * Real.pi * (freq m : ℝ) * x₀) with h1 | h2
      · refine ⟨x₀ - 1 / (4 * (freq m : ℝ)), ⟨by
          have : 1 / (4 * (freq m : ℝ)) ≤ 1 / 16 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith, by linarith [hx₀.2, div_pos one_pos (by positivity : 0 < 4 * (freq m : ℝ))]⟩, ?_, ?_, ?_⟩
        · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
        · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        · convert h1 using 3; field_simp; ring
      · refine ⟨x₀ - 1 / (2 * (freq m : ℝ)), ⟨by
          have : 1 / (2 * (freq m : ℝ)) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith, by linarith [hx₀.2, div_pos one_pos (by positivity : 0 < 2 * (freq m : ℝ))]⟩, ?_, ?_, ?_⟩
        · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
        · convert h2 using 3; field_simp
  obtain ⟨y, hyI, hylo, hyhi, hsin⟩ := hchoice
  refine ⟨y, hyI, hylo, hyhi, ?_⟩
  have hsplit := lacF_sub_eq_sum_add_tsum (m + 1) y x₀
  rw [Finset.sum_range_succ] at hsplit
  have hmain : (1 / 2) * (sqrtFreq m)⁻¹ ≤ |term m y - term m x₀| := by
    dsimp only [term]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (sqrtFreq_pos m))]
    nlinarith [inv_pos.mpr (sqrtFreq_pos m)]
  have hlow : |∑ n ∈ Finset.range m, (term n y - term n x₀)| ≤ (1 / 16) * (sqrtFreq m)⁻¹ := by
    have h1 : |∑ n ∈ Finset.range m, (term n y - term n x₀)| ≤
        2 * Real.pi * |y - x₀| * ∑ n ∈ Finset.range m, sqrtFreq n := by
      calc |∑ n ∈ Finset.range m, (term n y - term n x₀)|
          ≤ ∑ n ∈ Finset.range m, |term n y - term n x₀| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range m, (2 * Real.pi * sqrtFreq n * |y - x₀|) :=
            Finset.sum_le_sum fun n _ => abs_term_sub_le_lip n y x₀
        _ = 2 * Real.pi * |y - x₀| * ∑ n ∈ Finset.range m, sqrtFreq n := by
            rw [Finset.mul_sum]; congr 1; ext n; ring
    have h2 : 2 * Real.pi * |y - x₀| * ∑ n ∈ Finset.range m, sqrtFreq n ≤
        2 * Real.pi * (1 / (2 * (freq m : ℝ))) * ((1 / 64) * sqrtFreq m) := by
      have hnonneg : 0 ≤ ∑ n ∈ Finset.range m, sqrtFreq n :=
        Finset.sum_nonneg fun n _ => (sqrtFreq_pos n).le
      calc 2 * Real.pi * |y - x₀| * ∑ n ∈ Finset.range m, sqrtFreq n
          ≤ 2 * Real.pi * (1 / (2 * (freq m : ℝ))) * ∑ n ∈ Finset.range m, sqrtFreq n := by
            gcongr
        _ ≤ 2 * Real.pi * (1 / (2 * (freq m : ℝ))) * ((1 / 64) * sqrtFreq m) := by
            gcongr; exact sum_sqrtFreq_lt_le m
    have h3 : 2 * Real.pi * (1 / (2 * (freq m : ℝ))) * ((1 / 64) * sqrtFreq m) =
        (Real.pi / 64) * (sqrtFreq m)⁻¹ := by
      rw [← sqrtFreq_sq]
      have hpos := (sqrtFreq_pos m).ne'
      field_simp
    have h4 : Real.pi / 64 ≤ 1 / 16 := by linarith [Real.pi_lt_four]
    calc |∑ n ∈ Finset.range m, (term n y - term n x₀)|
        ≤ (Real.pi / 64) * (sqrtFreq m)⁻¹ := h1.trans (h2.trans_eq h3)
      _ ≤ (1 / 16) * (sqrtFreq m)⁻¹ :=
          mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr (sqrtFreq_pos m).le)
  have hhigh : |∑' k : ℕ, (term (m + 1 + k) y - term (m + 1 + k) x₀)| ≤
      (1 / 32) * (sqrtFreq m)⁻¹ := by
    have hsumm : Summable (fun k => 2 * (sqrtFreq (m + 1 + k))⁻¹) :=
      (summable_inv_sqrtFreq_shift (m + 1)).mul_left 2
    have hstep := sqrtFreq_step m
    have hinv : (sqrtFreq (m + 1))⁻¹ ≤ (1 / 128) * (sqrtFreq m)⁻¹ := by
      rw [one_div, ← mul_inv]
      exact inv_anti₀ (by positivity [sqrtFreq_pos m]) hstep
    calc |∑' k : ℕ, (term (m + 1 + k) y - term (m + 1 + k) x₀)|
        ≤ ∑' k : ℕ, |term (m + 1 + k) y - term (m + 1 + k) x₀| := by
          simpa only [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (f := fun k => term (m + 1 + k) y - term (m + 1 + k) x₀)
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
                (fun k => by simpa only [Real.norm_eq_abs] using abs_term_sub_le_two (m + 1 + k) y x₀)
                hsumm)
      _ ≤ ∑' k : ℕ, 2 * (sqrtFreq (m + 1 + k))⁻¹ :=
          (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
            (fun k => abs_term_sub_le_two (m + 1 + k) y x₀) hsumm).tsum_le_tsum
            (fun k => abs_term_sub_le_two (m + 1 + k) y x₀) hsumm
      _ = 2 * ∑' k : ℕ, (sqrtFreq (m + 1 + k))⁻¹ := tsum_mul_left
      _ ≤ 2 * (2 * (sqrtFreq (m + 1))⁻¹) := by gcongr; exact tsum_inv_sqrtFreq_shift_le (m + 1)
      _ ≤ 4 * ((1 / 128) * (sqrtFreq m)⁻¹) := by linarith
      _ = (1 / 32) * (sqrtFreq m)⁻¹ := by ring
  rw [hsplit]
  have htri : |term m y - term m x₀| -
      (|∑ n ∈ Finset.range m, (term n y - term n x₀)| +
        |∑' k : ℕ, (term (m + 1 + k) y - term (m + 1 + k) x₀)|) ≤
      |(∑ n ∈ Finset.range m, (term n y - term n x₀)) + (term m y - term m x₀) +
        ∑' k : ℕ, (term (m + 1 + k) y - term (m + 1 + k) x₀)| := by
    have h1 := abs_sub_abs_le_abs_sub (term m y - term m x₀)
      (-((∑ n ∈ Finset.range m, (term n y - term n x₀)) +
        ∑' k : ℕ, (term (m + 1 + k) y - term (m + 1 + k) x₀)))
    have h2 : term m y - term m x₀ -
        -((∑ n ∈ Finset.range m, (term n y - term n x₀)) +
          ∑' k : ℕ, (term (m + 1 + k) y - term (m + 1 + k) x₀)) =
        (∑ n ∈ Finset.range m, (term n y - term n x₀)) + (term m y - term m x₀) +
          ∑' k : ℕ, (term (m + 1 + k) y - term (m + 1 + k) x₀) := by ring
    rw [h2, abs_neg] at h1
    linarith [abs_add_le (∑ n ∈ Finset.range m, (term n y - term n x₀))
      (∑' k : ℕ, (term (m + 1 + k) y - term (m + 1 + k) x₀))]
  linarith [inv_pos.mpr (sqrtFreq_pos m)]

private lemma lacF_not_inLip_plus (ε : ℝ) (hε : 0 < ε) :
    ¬ InLip 0 (1 / 2 + ε) 0 1 lacF := by
  rintro ⟨_, C, hC, hbound⟩
  have htend : Tendsto (fun m : ℕ => ((freq m : ℝ)⁻¹) ^ ε) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (freq m : ℝ)⁻¹) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      obtain ⟨M, hM⟩ := exists_nat_gt r⁻¹
      refine ⟨M, fun m hm => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr (freq_pos m))]
      have hle : (m : ℝ) ≤ (freq m : ℝ) := by
        have h1 : m ≤ (m + 3) ^ 2 := by nlinarith
        have h2 : m ≤ 4 ^ ((m + 3) ^ 2) := h1.trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num)))
        exact_mod_cast h2
      have hgt : r⁻¹ < (freq m : ℝ) := hM.trans_le ((Nat.cast_le.mpr hm).trans hle)
      exact (inv_lt_comm₀ hr (freq_pos m)).mp hgt
    have h2 : Tendsto (fun t : ℝ => t ^ ε) (𝓝 0) (𝓝 ((0 : ℝ) ^ ε)) :=
      (Real.continuous_rpow_const hε.le).tendsto 0
    rw [Real.zero_rpow hε.ne'] at h2
    exact h2.comp h1
  have hlt : ∃ m : ℕ, C * ((freq m : ℝ)⁻¹) ^ ε < 1 / 4 := by
    have ht : Tendsto (fun m : ℕ => C * ((freq m : ℝ)⁻¹) ^ ε) atTop (𝓝 (C * 0)) :=
      htend.const_mul C
    rw [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨m, hm⟩ := hlt
  obtain ⟨y, hyI, hylo, hyhi, hosc⟩ := lacF_lower_osc 0 ⟨le_rfl, zero_le_one⟩ m
  have hb := hbound y hyI 0 ⟨le_rfl, zero_le_one⟩
  simp only [iteratedDerivWithin_zero] at hb
  have hle_inv : |y - 0| ≤ (freq m : ℝ)⁻¹ :=
    hyhi.trans (by rw [one_div]; exact inv_anti₀ (freq_pos m) (by linarith [freq_pos m]))
  have hrpow_le : |y - 0| ^ (1 / 2 + ε) ≤ ((freq m : ℝ)⁻¹) ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow (abs_nonneg _) hle_inv (by linarith)
  have hrpow_split : ((freq m : ℝ)⁻¹) ^ (1 / 2 + ε) = (sqrtFreq m)⁻¹ * ((freq m : ℝ)⁻¹) ^ ε := by
    rw [Real.rpow_add (inv_pos.mpr (freq_pos m))]
    congr 1
    rw [← Real.sqrt_eq_rpow, ← sqrtFreq_sq, ← inv_pow,
      Real.sqrt_sq (inv_nonneg.mpr (sqrtFreq_pos m).le)]
  have hcontr : (1 / 4) * (sqrtFreq m)⁻¹ ≤ C * ((freq m : ℝ)⁻¹) ^ ε * (sqrtFreq m)⁻¹ := by
    calc (1 / 4) * (sqrtFreq m)⁻¹ ≤ |lacF y - lacF 0| := hosc
      _ ≤ C * |y - 0| ^ (1 / 2 + ε) := hb
      _ ≤ C * ((freq m : ℝ)⁻¹) ^ (1 / 2 + ε) := by gcongr
      _ = C * ((freq m : ℝ)⁻¹) ^ ε * (sqrtFreq m)⁻¹ := by rw [hrpow_split]; ring
  have h1 : (1 / 4 : ℝ) ≤ C * ((freq m : ℝ)⁻¹) ^ ε :=
    le_of_mul_le_mul_right hcontr (inv_pos.mpr (sqrtFreq_pos m))
  linarith

private lemma lacF_not_contDiffAt (x₀ : ℝ) (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    ¬ ContDiffAt ℝ (⊤ : ℕ∞) lacF x₀ := by
  intro hcd
  have hdiff : DifferentiableAt ℝ lacF x₀ := hcd.differentiableAt (by simp)
  let d := deriv lacF x₀
  have hd : HasDerivAt lacF d x₀ := hdiff.hasDerivAt
  have hsl := hd.tendsto_slope_zero
  have hev := (Metric.tendsto_nhds.mp hsl 1 one_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hbound⟩ := hev
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1 / (2 * (freq m : ℝ)) < r ∧ 2 * (|d| + 1) < sqrtFreq m := by
    obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / r) (2 * (|d| + 1)))
    refine ⟨M, ?_, ?_⟩
    · have h1 : (M : ℝ) ≤ (freq M : ℝ) := by
        have ha : M ≤ (M + 3) ^ 2 := by nlinarith
        have hb : M ≤ 4 ^ ((M + 3) ^ 2) := ha.trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num)))
        exact_mod_cast hb
      have h2 : 1 / r < (freq M : ℝ) := (le_max_left _ _).trans_lt (hM.trans_le h1)
      rw [div_lt_iff₀ (by positivity [freq_pos M])]
      have := (div_lt_iff₀ hr).mp h2
      linarith
    · have h1 : (M : ℝ) ≤ sqrtFreq M := by
        dsimp only [sqrtFreq]
        have ha : M ≤ (M + 3) ^ 2 := by nlinarith
        have hb : M ≤ 2 ^ ((M + 3) ^ 2) := ha.trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num)))
        exact_mod_cast hb
      exact (le_max_right _ _).trans_lt (hM.trans_le h1)
  obtain ⟨y, -, hylo, hyhi, hosc⟩ := lacF_lower_osc x₀ hx₀ m
  have hne : y - x₀ ≠ 0 := by
    have : 0 < |y - x₀| := lt_of_lt_of_le (by positivity [freq_pos m]) hylo
    exact abs_pos.mp this
  have hdist : dist (y - x₀) 0 < r := by
    rw [Real.dist_eq, sub_zero]; exact hyhi.trans_lt hm.1
  have hsb := hbound hdist (mem_compl_singleton_iff.mpr hne)
  rw [Real.dist_eq, smul_eq_mul, add_sub_cancel] at hsb
  have hle_d : |(y - x₀)⁻¹ * (lacF y - lacF x₀)| ≤ |d| + 1 := by
    linarith [abs_sub_abs_le_abs_sub ((y - x₀)⁻¹ * (lacF y - lacF x₀)) d]
  rw [abs_mul, abs_inv] at hle_d
  have hmul : |lacF y - lacF x₀| ≤ (|d| + 1) * |y - x₀| := by
    have hpos : 0 < |y - x₀| := abs_pos.mpr hne
    have := mul_le_mul_of_nonneg_right hle_d hpos.le
    rwa [inv_mul_eq_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hpos.ne'] at this
  have hcontr : (1 / 4) * (sqrtFreq m)⁻¹ ≤ (|d| + 1) / (2 * (freq m : ℝ)) := by
    calc (1 / 4) * (sqrtFreq m)⁻¹ ≤ |lacF y - lacF x₀| := hosc
      _ ≤ (|d| + 1) * |y - x₀| := hmul
      _ ≤ (|d| + 1) * (1 / (2 * (freq m : ℝ))) := by gcongr
      _ = (|d| + 1) / (2 * (freq m : ℝ)) := by ring
  rw [← sqrtFreq_sq] at hcontr
  have hpos := sqrtFreq_pos m
  have h2 : (1 / 4 : ℝ) ≤ (|d| + 1) / (2 * sqrtFreq m) := by
    have := mul_le_mul_of_nonneg_right hcontr hpos.le
    rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
    have heq : (|d| + 1) / (2 * sqrtFreq m ^ 2) * sqrtFreq m = (|d| + 1) / (2 * sqrtFreq m) := by
      field_simp
    rwa [heq] at this
  have h3 : (1 / 4 : ℝ) * (2 * sqrtFreq m) ≤ |d| + 1 := (le_div_iff₀ (by positivity)).mp h2
  linarith [hm.2]

/-! ### Piecewise linear hat-function interpolant on `[0, 1]` -/

private noncomputable def hat (N : ℕ) (i : ℕ) (x : ℝ) : ℝ :=
  max 0 (1 - |(N : ℝ) * x - (i : ℝ)|)

private noncomputable def pwLin (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin (N + 1), f ((i : ℝ) / N) * hat N i x

private lemma pwLin_add (N : ℕ) (f₁ f₂ : ℝ → ℝ) (x : ℝ) :
    pwLin N (fun t => f₁ t + f₂ t) x = pwLin N f₁ x + pwLin N f₂ x := by
  simp only [pwLin, add_mul, Finset.sum_add_distrib]

private lemma continuous_pwLin (N : ℕ) (f : ℝ → ℝ) : Continuous (pwLin N f) := by
  unfold pwLin hat
  fun_prop

private lemma pwLin_interp (N : ℕ) (hN : 0 < N) (f : ℝ → ℝ) (j : Fin (N + 1)) :
    pwLin N f ((j : ℝ) / N) = f ((j : ℝ) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  dsimp only [pwLin]
  rw [Finset.sum_eq_single j]
  · simp only [hat, mul_div_cancel₀ _ hNr.ne', sub_self, abs_zero, sub_zero, max_eq_right zero_le_one,
      mul_one]
  · intro i _ hij
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
      by_cases hlt : (i : ℕ) < (j : ℕ)
      · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : (i : ℕ) + 1 ≤ (j : ℕ))
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : (j : ℕ) + 1 ≤ (i : ℕ))
        rw [abs_of_nonpos (by linarith)]; linarith
    have hhat : hat N i ((j : ℝ) / N) = 0 := by
      simp only [hat, mul_div_cancel₀ _ hNr.ne', max_eq_left_iff]; linarith
    rw [hhat, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma pwLin_on_interval (N : ℕ) (hN : 0 < N) (f : ℝ → ℝ) (k : Fin N)
    {x : ℝ} (hx1 : (k : ℝ) / N ≤ x) (hx2 : x ≤ ((k : ℝ) + 1) / N) :
    pwLin N f x =
      (1 - ((N : ℝ) * x - k)) * f ((k : ℝ) / N) +
        ((N : ℝ) * x - k) * f (((k : ℝ) + 1) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkx1 : (k : ℝ) ≤ (N : ℝ) * x := by
    have := (div_le_iff₀ hNr).mp hx1; linarith
  have hkx2 : (N : ℝ) * x ≤ (k : ℝ) + 1 := by
    have := (le_div_iff₀ hNr).mp hx2; linarith
  let k0 : Fin (N + 1) := k.castSucc
  let k1 : Fin (N + 1) := k.succ
  have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; simp [k0, k1] at this
  have hzero : ∀ i : Fin (N + 1), i ≠ k0 → i ≠ k1 → hat N i x = 0 := by
    intro i hi0 hi1
    have hi0' : (i : ℕ) ≠ k.1 := fun h => hi0 (Fin.ext h)
    have hi1' : (i : ℕ) ≠ k.1 + 1 := fun h => hi1 (Fin.ext h)
    simp only [hat, max_eq_left_iff]
    by_cases hlt : (i : ℕ) < k.1
    · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : (i : ℕ) + 1 ≤ k.1)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (k : ℝ) + 2 ≤ i := by exact_mod_cast (by omega : k.1 + 2 ≤ (i : ℕ))
      rw [abs_of_nonpos (by linarith)]; linarith
  dsimp only [pwLin]
  rw [Finset.sum_eq_add k0 k1 hk01 (fun i _ ⟨hi0, hi1⟩ => by rw [hzero i hi0 hi1, mul_zero])
    (fun h => absurd (Finset.mem_univ k0) h) (fun h => absurd (Finset.mem_univ k1) h)]
  have hh0 : hat N k0 x = 1 - ((N : ℝ) * x - k) := by
    simp only [hat, k0, Fin.val_castSucc, abs_of_nonneg (by linarith : 0 ≤ (N : ℝ) * x - k),
      max_eq_right (by linarith : (0 : ℝ) ≤ 1 - ((N : ℝ) * x - k))]
  have hh1 : hat N k1 x = (N : ℝ) * x - k := by
    simp only [hat, k1, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [abs_of_nonpos (by linarith : (N : ℝ) * x - ((k : ℝ) + 1) ≤ 0)]
    have : 1 - -((N : ℝ) * x - ((k : ℝ) + 1)) = (N : ℝ) * x - k := by ring
    rw [this, max_eq_right (by linarith)]
  rw [hh0, hh1]
  simp only [k0, k1, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

private lemma isUniformSpline_pwLin (N : ℕ) (hN : 0 < N) (f : ℝ → ℝ) :
    IsUniformSpline 0 0 1 N f (pwLin N f) := by
  refine ⟨contDiffOn_zero.mpr (continuous_pwLin N f).continuousOn, fun i => ?_, fun k => ?_⟩
  · simpa [zero_add, sub_zero, div_eq_mul_inv] using pwLin_interp N hN f i
  · let a := f ((k : ℝ) / N)
    let b := f (((k : ℝ) + 1) / N)
    let p : Polynomial ℝ :=
      Polynomial.C ((1 + (k : ℝ)) * a - (k : ℝ) * b) +
        Polynomial.C ((N : ℝ) * (b - a)) * Polynomial.X
    refine ⟨p, ?_, fun x hx => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp only [Polynomial.natDegree_C]; omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · simp only [zero_add, sub_zero, mul_one_div] at hx
      rw [pwLin_on_interval N hN f k hx.1 hx.2]
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring

private lemma exists_interval_of_mem_Icc (N : ℕ) (hN : 0 < N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : Fin N, (k : ℝ) / N ≤ x ∧ x ≤ ((k : ℝ) + 1) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases hx1 : x = 1
  · subst hx1
    refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
    · rw [div_le_one hNr]; exact_mod_cast Nat.sub_le N 1
    · have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]; ring
      rw [this, div_self hNr.ne']
  · have hlt : x < 1 := lt_of_le_of_ne hx.2 hx1
    have hfl : Nat.floor (x * N) < N := (Nat.floor_lt (mul_nonneg hx.1 hNr.le)).mpr (by nlinarith)
    refine ⟨⟨Nat.floor (x * N), hfl⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hNr]; exact Nat.floor_le (mul_nonneg hx.1 hNr.le)
    · rw [le_div_iff₀ hNr]; exact (Nat.lt_floor_add_one _).le

private lemma abs_sub_pwLin_le_of_holder (N : ℕ) (hN : 0 < N) (f : ℝ → ℝ)
    {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |f u - f v| ≤ C * |u - v| ^ α)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |f x - pwLin N f x| ≤ C * ((1 : ℝ) / N) ^ α := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨k, hx1, hx2⟩ := exists_interval_of_mem_Icc N hN hx
  rw [pwLin_on_interval N hN f k hx1 hx2]
  let t := (N : ℝ) * x - k
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith [(div_le_iff₀ hNr).mp hx1]
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith [(le_div_iff₀ hNr).mp hx2]
  have haI : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast k.2.le)⟩
  have hbI : ((k : ℝ) + 1) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast k.2)⟩
  have h1 : |x - (k : ℝ) / N| ≤ 1 / N := by
    rw [abs_of_nonneg (by linarith)]
    have : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N := by ring
    linarith
  have h2 : |x - ((k : ℝ) + 1) / N| ≤ 1 / N := by
    rw [abs_of_nonpos (by linarith)]
    have : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N := by ring
    linarith
  have hrew : f x - ((1 - t) * f ((k : ℝ) / N) + t * f (((k : ℝ) + 1) / N)) =
      (1 - t) * (f x - f ((k : ℝ) / N)) + t * (f x - f (((k : ℝ) + 1) / N)) := by ring
  rw [hrew]
  calc |(1 - t) * (f x - f ((k : ℝ) / N)) + t * (f x - f (((k : ℝ) + 1) / N))|
      ≤ |(1 - t) * (f x - f ((k : ℝ) / N))| + |t * (f x - f (((k : ℝ) + 1) / N))| := abs_add_le _ _
    _ = (1 - t) * |f x - f ((k : ℝ) / N)| + t * |f x - f (((k : ℝ) + 1) / N)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ ≤ (1 - t) * (C * |x - (k : ℝ) / N| ^ α) + t * (C * |x - ((k : ℝ) + 1) / N| ^ α) := by
        gcongr
        · exact hf x hx _ haI
        · exact hf x hx _ hbI
    _ ≤ (1 - t) * (C * ((1 : ℝ) / N) ^ α) + t * (C * ((1 : ℝ) / N) ^ α) := by
        gcongr
    _ = C * ((1 : ℝ) / N) ^ α := by ring

private lemma abs_pwLin_le_of_bound (N : ℕ) (hN : 0 < N) (f : ℝ → ℝ) {M : ℝ}
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f u| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |pwLin N f x| ≤ M := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨k, hx1, hx2⟩ := exists_interval_of_mem_Icc N hN hx
  rw [pwLin_on_interval N hN f k hx1 hx2]
  let t := (N : ℝ) * x - k
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith [(div_le_iff₀ hNr).mp hx1]
  have ht1 : t ≤ 1 := by dsimp only [t]; linarith [(le_div_iff₀ hNr).mp hx2]
  have haI : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast k.2.le)⟩
  have hbI : ((k : ℝ) + 1) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hNr).mpr (by exact_mod_cast k.2)⟩
  calc |(1 - t) * f ((k : ℝ) / N) + t * f (((k : ℝ) + 1) / N)|
      ≤ |(1 - t) * f ((k : ℝ) / N)| + |t * f (((k : ℝ) + 1) / N)| := abs_add_le _ _
    _ = (1 - t) * |f ((k : ℝ) / N)| + t * |f (((k : ℝ) + 1) / N)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
    _ ≤ (1 - t) * M + t * M := by gcongr; exact hf _ haI; exact hf _ hbI
    _ = M := by ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353708.main) := by
  intro hmain
  have hinf : {x ∈ Set.Icc (0 : ℝ) 1 | ¬ ContDiffAt ℝ (⊤ : ℕ∞) lacF x}.Infinite := by
    have heq : {x ∈ Set.Icc (0 : ℝ) 1 | ¬ ContDiffAt ℝ (⊤ : ℕ∞) lacF x} = Set.Icc (0 : ℝ) 1 := by
      ext x; exact ⟨fun h => h.1, fun hx => ⟨hx, lacF_not_contDiffAt x hx⟩⟩
    rw [heq]
    exact Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)
  have hupper : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      sSup ((fun x => |lacF x - pwLin N lacF x|) '' Set.Icc 0 1) ≤
        C * ((1 - 0) / (N : ℝ)) ^ ((1 : ℝ) / 2 + (0 : ℕ)) := by
    obtain ⟨_, C, hC, hLip⟩ := lacF_inLip
    refine ⟨C, hC, fun N hN => ?_⟩
    simp only [sub_zero, Nat.cast_zero, add_zero]
    refine csSup_le (Set.Nonempty.image _ ⟨0, left_mem_Icc.mpr zero_le_one⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact abs_sub_pwLin_le_of_holder N hN lacF hC (by norm_num)
      (fun u hu v hv => by simpa [iteratedDerivWithin_zero] using hLip u hu v hv) hx
  obtain ⟨C₁, hC₁, N₀, hlower⟩ := hmain 0 0 1 zero_lt_one (1 / 2) (by norm_num) (by norm_num)
    lacF lacF_inLip lacF_not_inLip_plus hinf (fun N => pwLin N lacF)
    (fun N hN => isUniformSpline_pwLin N hN lacF) hupper
  -- Pick m large enough that N_m >= N_0 and (4 * pi + 4) / 2^(m + 3) < C₁
  obtain ⟨m, hmN, hmC⟩ : ∃ m : ℕ,
      N₀ ≤ 4 ^ ((m + 3) ^ 2 + m + 4) ∧ (4 * Real.pi + 4) / (2 : ℝ) ^ (m + 3) < C₁ := by
    obtain ⟨M, hM⟩ := exists_nat_gt (max (N₀ : ℝ) ((4 * Real.pi + 4) / C₁))
    refine ⟨M, ?_, ?_⟩
    · have h1 : M ≤ (M + 3) ^ 2 + M + 4 := by nlinarith
      have h2 : M ≤ 4 ^ ((M + 3) ^ 2 + M + 4) :=
        h1.trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num)))
      have h3 : (N₀ : ℝ) < (M : ℝ) := (le_max_left _ _).trans_lt hM
      have h4 : N₀ < M := by exact_mod_cast h3
      omega
    · have h1 : (4 * Real.pi + 4) / C₁ < (M : ℝ) := (le_max_right _ _).trans_lt hM
      have h2 : (M : ℝ) ≤ (2 : ℝ) ^ (M + 3) := by
        have : M ≤ 2 ^ (M + 3) :=
          (Nat.le_add_right M 3).trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num)))
        exact_mod_cast this
      have h3 : (4 * Real.pi + 4) / C₁ < (2 : ℝ) ^ (M + 3) := h1.trans_le h2
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hC₁).mp h3
      linarith
  let N := 4 ^ ((m + 3) ^ 2 + m + 4)
  have hN_pos : 0 < N := by positivity
  have hN_sqrt : ((1 : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 2) = ((2 : ℝ) ^ ((m + 3) ^ 2 + m + 4))⁻¹ := by
    rw [← Real.sqrt_eq_rpow]
    have hNeq : (1 : ℝ) / (N : ℝ) = (((2 : ℝ) ^ ((m + 3) ^ 2 + m + 4))⁻¹) ^ 2 := by
      simp only [N, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow]
      congr 1
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hNeq, Real.sqrt_sq (by positivity)]
  have hlow_bound := hlower N hmN hN_pos
  simp only [sub_zero, Nat.cast_zero, add_zero] at hlow_bound
  -- Upper bound on |lacF x - pwLin N lacF x| for all x ∈ [0, 1]
  let S : ℝ → ℝ := fun x => ∑ n ∈ Finset.range (m + 1), term n x
  let T : ℝ → ℝ := fun x => ∑' k : ℕ, term (m + 1 + k) x
  have hST : lacF = fun x => S x + T x := by
    funext x
    dsimp only [lacF, S, T]
    rw [← (summable_term x).sum_add_tsum_nat_add (m + 1)]
    congr 1
    exact tsum_congr fun k => by rw [add_comm]
  have hS_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |S u - S v| ≤ (4 * Real.pi * sqrtFreq m) * |u - v| ^ (1 : ℝ) := by
    intro u _ v _
    rw [Real.rpow_one]
    dsimp only [S]
    rw [← Finset.sum_sub_distrib]
    calc |∑ n ∈ Finset.range (m + 1), (term n u - term n v)|
        ≤ ∑ n ∈ Finset.range (m + 1), |term n u - term n v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range (m + 1), (2 * Real.pi * sqrtFreq n * |u - v|) :=
          Finset.sum_le_sum fun n _ => abs_term_sub_le_lip n u v
      _ = 2 * Real.pi * |u - v| * ∑ n ∈ Finset.range (m + 1), sqrtFreq n := by
          rw [Finset.mul_sum]; congr 1; ext n; ring
      _ ≤ 2 * Real.pi * |u - v| * (2 * sqrtFreq m) := by gcongr; exact sum_sqrtFreq_le m
      _ = 4 * Real.pi * sqrtFreq m * |u - v| := by ring
  have hT_bound : ∀ u ∈ Set.Icc (0 : ℝ) 1, |T u| ≤ 2 * (sqrtFreq (m + 1))⁻¹ := by
    intro u _
    dsimp only [T]
    have hsumm := summable_inv_sqrtFreq_shift (m + 1)
    calc |∑' k : ℕ, term (m + 1 + k) u|
        ≤ ∑' k : ℕ, |term (m + 1 + k) u| := by
          simpa only [Real.norm_eq_abs] using
            norm_tsum_le_tsum_norm (f := fun k => term (m + 1 + k) u)
              (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
                (fun k => by simpa only [Real.norm_eq_abs] using abs_term_le (m + 1 + k) u)
                hsumm)
      _ ≤ ∑' k : ℕ, (sqrtFreq (m + 1 + k))⁻¹ :=
          (Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
            (fun k => abs_term_le (m + 1 + k) u) hsumm).tsum_le_tsum
            (fun k => abs_term_le (m + 1 + k) u) hsumm
      _ ≤ 2 * (sqrtFreq (m + 1))⁻¹ := tsum_inv_sqrtFreq_shift_le (m + 1)
  have hsup_le : sSup ((fun x => |lacF x - pwLin N lacF x|) '' Set.Icc 0 1) ≤
      ((4 * Real.pi + 4) / (2 : ℝ) ^ (m + 3)) * ((1 : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 2) := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, left_mem_Icc.mpr zero_le_one⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [hST, pwLin_add]
    have hS_err : |S x - pwLin N S x| ≤ 4 * Real.pi * sqrtFreq m * ((1 : ℝ) / (N : ℝ)) := by
      simpa using abs_sub_pwLin_le_of_holder N hN_pos S (by positivity [Real.pi_pos, sqrtFreq_pos m])
        one_pos hS_lip hx
    have hT_err : |T x - pwLin N T x| ≤ 4 * (sqrtFreq (m + 1))⁻¹ := by
      have h1 := hT_bound x hx
      have h2 := abs_pwLin_le_of_bound N hN_pos T hT_bound hx
      linarith [abs_sub (T x) (pwLin N T x)]
    have hrew : S x + T x - (pwLin N S x + pwLin N T x) =
        (S x - pwLin N S x) + (T x - pwLin N T x) := by ring
    rw [hrew, hN_sqrt]
    have hS_cmp : 4 * Real.pi * sqrtFreq m * ((1 : ℝ) / (N : ℝ)) ≤
        (4 * Real.pi / (2 : ℝ) ^ (m + 3)) * ((2 : ℝ) ^ ((m + 3) ^ 2 + m + 4))⁻¹ := by
      have hN_pow : (N : ℝ) = (2 : ℝ) ^ (2 * ((m + 3) ^ 2 + m + 4)) := by
        simp only [N, Nat.cast_pow, Nat.cast_ofNat]
        rw [pow_mul]; norm_num
      have heq : sqrtFreq m * ((1 : ℝ) / (N : ℝ)) =
          (1 / (2 : ℝ) ^ (m + 4)) * ((2 : ℝ) ^ ((m + 3) ^ 2 + m + 4))⁻¹ := by
        dsimp only [sqrtFreq]
        rw [hN_pow]
        have hexp : 2 * ((m + 3) ^ 2 + m + 4) =
            (m + 3) ^ 2 + ((m + 4) + ((m + 3) ^ 2 + m + 4)) := by ring
        rw [hexp, pow_add, pow_add]
        field_simp
      rw [mul_assoc, heq]
      have hpow : (2 : ℝ) ^ (m + 3) ≤ (2 : ℝ) ^ (m + 4) :=
        by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
      have hinv : (1 : ℝ) / (2 : ℝ) ^ (m + 4) ≤ 1 / (2 : ℝ) ^ (m + 3) :=
        one_div_le_one_div_of_le (by positivity) hpow
      calc 4 * Real.pi * ((1 / (2 : ℝ) ^ (m + 4)) * ((2 : ℝ) ^ ((m + 3) ^ 2 + m + 4))⁻¹)
          ≤ 4 * Real.pi * ((1 / (2 : ℝ) ^ (m + 3)) * ((2 : ℝ) ^ ((m + 3) ^ 2 + m + 4))⁻¹) := by
            gcongr
        _ = (4 * Real.pi / (2 : ℝ) ^ (m + 3)) * ((2 : ℝ) ^ ((m + 3) ^ 2 + m + 4))⁻¹ := by ring
    have hT_cmp : 4 * (sqrtFreq (m + 1))⁻¹ =
        (4 / (2 : ℝ) ^ (m + 3)) * ((2 : ℝ) ^ ((m + 3) ^ 2 + m + 4))⁻¹ := by
      dsimp only [sqrtFreq]
      have hexp : (m + 1 + 3) ^ 2 = (m + 3) + ((m + 3) ^ 2 + m + 4) := by ring
      rw [hexp, pow_add]
      field_simp
    calc |(S x - pwLin N S x) + (T x - pwLin N T x)|
        ≤ |S x - pwLin N S x| + |T x - pwLin N T x| := abs_add_le _ _
      _ ≤ 4 * Real.pi * sqrtFreq m * ((1 : ℝ) / (N : ℝ)) + 4 * (sqrtFreq (m + 1))⁻¹ :=
          add_le_add hS_err hT_err
      _ ≤ (4 * Real.pi / (2 : ℝ) ^ (m + 3)) * ((2 : ℝ) ^ ((m + 3) ^ 2 + m + 4))⁻¹ +
          (4 / (2 : ℝ) ^ (m + 3)) * ((2 : ℝ) ^ ((m + 3) ^ 2 + m + 4))⁻¹ := by
          linarith [hS_cmp, hT_cmp]
      _ = ((4 * Real.pi + 4) / (2 : ℝ) ^ (m + 3)) * ((2 : ℝ) ^ ((m + 3) ^ 2 + m + 4))⁻¹ := by ring
  have hpos_rpow : 0 < ((1 : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 2) := by
    rw [hN_sqrt]; positivity
  have hcontr : C₁ ≤ (4 * Real.pi + 4) / (2 : ℝ) ^ (m + 3) :=
    le_of_mul_le_mul_right (hlow_bound.trans hsup_le) hpos_rpow
  linarith
