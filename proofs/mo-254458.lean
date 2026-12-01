import OMAStatements.S_mo_254458

open OMA.S_mo_254458

private noncomputable def α : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

private lemma α_pos : 0 < α :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma α_cubed : α ^ 3 = 2 := by
  rw [α, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma cbrt4_eq : (4 : ℝ) ^ ((1 : ℝ) / 3) = α ^ 2 := by
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [h4, α, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num),
    mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]

private lemma α_bounds : (1.25 : ℝ) < α ∧ α < 1.26 := by
  have h1 : (1.25 : ℝ) ^ 3 < α ^ 3 := by
    rw [α_cubed]
    norm_num
  have h2 : α ^ 3 < (1.26 : ℝ) ^ 3 := by
    rw [α_cubed]
    norm_num
  constructor
  · by_contra hle
    have h : α ≤ 1.25 := le_of_not_gt hle
    have hpow : α ^ 3 ≤ (1.25 : ℝ) ^ 3 :=
      pow_le_pow_left₀ α_pos.le h 3
    linarith
  · by_contra hle
    have h : 1.26 ≤ α := le_of_not_gt hle
    have hpow : (1.26 : ℝ) ^ 3 ≤ α ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h 3
    linarith

private def zmul (x y : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (x.1 * y.1 + 2 * x.2.1 * y.2.2 + 2 * x.2.2 * y.2.1,
   x.1 * y.2.1 + x.2.1 * y.1 + 2 * x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

private noncomputable def zval (x : ℤ × ℤ × ℤ) : ℝ :=
  (x.1 : ℝ) + (x.2.1 : ℝ) * α + (x.2.2 : ℝ) * α ^ 2

private def znorm (x : ℤ × ℤ × ℤ) : ℤ :=
  x.1 ^ 3 + 2 * x.2.1 ^ 3 + 4 * x.2.2 ^ 3 - 6 * x.1 * x.2.1 * x.2.2

private lemma zval_zmul (x y : ℤ × ℤ × ℤ) :
    zval (zmul x y) = zval x * zval y := by
  simp only [zval, zmul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring_nf
  have hα4 : α ^ 4 = 2 * α := by
    calc α ^ 4 = α ^ 3 * α := by ring
    _ = 2 * α := by rw [α_cubed]
  rw [α_cubed, hα4]
  ring

private lemma znorm_zmul (x y : ℤ × ℤ × ℤ) :
    znorm (zmul x y) = znorm x * znorm y := by
  simp only [znorm, zmul]
  ring

private lemma zval_quad (x : ℤ × ℤ × ℤ) :
    zval x * (((x.1 : ℝ) - x.2.1 * α) ^ 2 + (x.2.1 * α - x.2.2 * α ^ 2) ^ 2 +
      (x.2.2 * α ^ 2 - x.1) ^ 2) = 2 * (znorm x : ℝ) := by
  simp only [zval, znorm, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring_nf
  have hα6 : α ^ 6 = 4 := by
    calc α ^ 6 = (α ^ 3) ^ 2 := by ring
    _ = 4 := by rw [α_cubed]; norm_num
  rw [α_cubed, hα6]
  ring

private lemma znorm_eq_zero_imp (x : ℤ × ℤ × ℤ) (hx : znorm x = 0) :
    x = (0, 0, 0) := by
  suffices ∀ s : ℕ, ∀ x : ℤ × ℤ × ℤ,
      x.1.natAbs + x.2.1.natAbs + x.2.2.natAbs ≤ s → znorm x = 0 → x = (0, 0, 0) from
    this _ x le_rfl hx
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rintro ⟨a, b, c⟩ hs hnorm
    by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
    · rcases h0 with ⟨rfl, rfl, rfl⟩
      rfl
    · have ha_even : 2 ∣ a := by
        have h2 : (2 : ℤ) ∣ a ^ 3 := by
          have : a ^ 3 = 2 * (-b ^ 3 - 2 * c ^ 3 + 3 * a * b * c) := by
            dsimp only [znorm] at hnorm
            linarith
          exact ⟨_, this⟩
        exact Int.Prime.dvd_pow' (by norm_num) h2
      rcases ha_even with ⟨a', rfl⟩
      have hnorm1 : znorm (b, c, a') = 0 := by
        dsimp only [znorm] at hnorm ⊢
        linarith
      have hb_even : 2 ∣ b := by
        have h2 : (2 : ℤ) ∣ b ^ 3 := by
          have : b ^ 3 = 2 * (-c ^ 3 - 2 * a' ^ 3 + 3 * b * c * a') := by
            dsimp only [znorm] at hnorm1
            linarith
          exact ⟨_, this⟩
        exact Int.Prime.dvd_pow' (by norm_num) h2
      rcases hb_even with ⟨b', rfl⟩
      have hnorm2 : znorm (c, a', b') = 0 := by
        dsimp only [znorm] at hnorm1 ⊢
        linarith
      have hc_even : 2 ∣ c := by
        have h2 : (2 : ℤ) ∣ c ^ 3 := by
          have : c ^ 3 = 2 * (-a' ^ 3 - 2 * b' ^ 3 + 3 * c * a' * b') := by
            dsimp only [znorm] at hnorm2
            linarith
          exact ⟨_, this⟩
        exact Int.Prime.dvd_pow' (by norm_num) h2
      rcases hc_even with ⟨c', rfl⟩
      have hnorm3 : znorm (a', b', c') = 0 := by
        dsimp only [znorm] at hnorm2 ⊢
        linarith
      have hlt_abs : a'.natAbs + b'.natAbs + c'.natAbs <
          (2 * a').natAbs + (2 * b').natAbs + (2 * c').natAbs := by
        simp only [Int.natAbs_mul]
        norm_num
        omega
      have hlt : a'.natAbs + b'.natAbs + c'.natAbs < s := lt_of_lt_of_le hlt_abs hs
      have heq := ih _ hlt (a', b', c') le_rfl hnorm3
      rcases Prod.ext_iff.mp heq with ⟨rfl, hbc⟩
      rcases Prod.ext_iff.mp hbc with ⟨rfl, rfl⟩
      rfl

private def zpowNat (b : ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | k + 1 => zmul b (zpowNat b k)

private lemma zval_zpowNat (b : ℤ × ℤ × ℤ) (k : ℕ) :
    zval (zpowNat b k) = (zval b) ^ k := by
  induction k with
  | zero => simp [zpowNat, zval]
  | succ k ih =>
    simp only [zpowNat, zval_zmul, ih, pow_succ']

private lemma znorm_zpowNat {b : ℤ × ℤ × ℤ} (hb : znorm b = 1) (k : ℕ) :
    znorm (zpowNat b k) = 1 := by
  induction k with
  | zero => simp [zpowNat, znorm]
  | succ k ih =>
    simp only [zpowNat, znorm_zmul, hb, ih, mul_one]

private def u3 : ℤ × ℤ × ℤ := (1, 1, 1)
private def u3inv : ℤ × ℤ × ℤ := (-1, 1, 0)

private def zpow3 : ℤ → ℤ × ℤ × ℤ
  | Int.ofNat n => zpowNat u3 n
  | Int.negSucc n => zpowNat u3inv (n + 1)

private lemma zval_u3_mul_u3inv : zval u3 * zval u3inv = 1 := by
  rw [← zval_zmul]
  have hm : zmul u3 u3inv = (1, 0, 0) := by decide
  rw [hm]
  simp [zval]

private lemma zval_zpow3 (n : ℤ) : zval (zpow3 n) = (zval u3) ^ n := by
  have hinv : zval u3inv = (zval u3)⁻¹ := by
    have h := zval_u3_mul_u3inv
    exact eq_inv_of_mul_eq_one_right h
  cases n with
  | ofNat m =>
    simp only [zpow3, Int.ofNat_eq_natCast, zpow_natCast]
    exact zval_zpowNat u3 m
  | negSucc m =>
    simp only [zpow3, zpow_negSucc, zval_zpowNat, hinv, inv_pow]

private lemma znorm_zpow3 (n : ℤ) : znorm (zpow3 n) = 1 := by
  have hu : znorm u3 = 1 := by decide
  have hui : znorm u3inv = 1 := by decide
  cases n with
  | ofNat m => exact znorm_zpowNat hu m
  | negSucc m => exact znorm_zpowNat hui (m + 1)

private lemma zval_pos_of_znorm_one (x : ℤ × ℤ × ℤ) (hx : znorm x = 1) :
    0 < zval x := by
  have hq := zval_quad x
  rw [hx] at hq
  norm_num at hq
  have hsq : 0 ≤ (((x.1 : ℝ) - x.2.1 * α) ^ 2 + (x.2.1 * α - x.2.2 * α ^ 2) ^ 2 +
      (x.2.2 * α ^ 2 - x.1) ^ 2) := by positivity
  nlinarith

private lemma fundamental_unit_reduce (y : ℤ × ℤ × ℤ) (hnorm : znorm y = 1)
    (hy1 : 1 ≤ zval y) (hyu : zval y < zval u3) :
    y = (1, 0, 0) := by
  rcases y with ⟨a, b, c⟩
  have hα := α_bounds
  have hu_lt : zval u3 < 3.8476 := by
    dsimp only [zval, u3]
    nlinarith [hα.1, hα.2]
  have hq := zval_quad (a, b, c)
  rw [hnorm] at hq
  dsimp only at hq
  norm_num at hq
  have hq_le : ((a : ℝ) - b * α) ^ 2 + (b * α - c * α ^ 2) ^ 2 +
      (c * α ^ 2 - a) ^ 2 ≤ 2 := by
    have hsq : 0 ≤ ((a : ℝ) - b * α) ^ 2 + (b * α - c * α ^ 2) ^ 2 +
        (c * α ^ 2 - a) ^ 2 := by positivity
    nlinarith
  have h1sq : ((a : ℝ) - b * α) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg ((b : ℝ) * α - c * α ^ 2), sq_nonneg ((c : ℝ) * α ^ 2 - a)]
  have h3sq : ((c : ℝ) * α ^ 2 - a) ^ 2 ≤ 2 := by
    nlinarith [sq_nonneg ((a : ℝ) - b * α), sq_nonneg ((b : ℝ) * α - c * α ^ 2)]
  have h1abs : |(a : ℝ) - b * α| < 1.42 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have h3abs : |(c : ℝ) * α ^ 2 - a| < 1.42 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have ha_bounds : 0 ≤ a ∧ a ≤ 2 := by
    have hyu' : zval (a, b, c) < 3.8476 := lt_trans hyu hu_lt
    dsimp only [zval] at hy1 hyu'
    have h1l := (abs_lt.mp h1abs).1
    have h1r := (abs_lt.mp h1abs).2
    have h3l := (abs_lt.mp h3abs).1
    have h3r := (abs_lt.mp h3abs).2
    have ha_real : (-1.84 : ℝ) < 3 * (a : ℝ) ∧ 3 * (a : ℝ) < 6.6876 := by
      constructor <;> linarith
    constructor
    · by_contra h
      have : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
      linarith
    · by_contra h
      have : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 3 ≤ a)
      linarith
  have ha_eq : a = 1 := by
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · exfalso; dsimp only [znorm] at hnorm
      have h2 : (2 : ℤ) ∣ 1 := ⟨b ^ 3 + 2 * c ^ 3, by linarith⟩
      omega
    · rfl
    · exfalso; dsimp only [znorm] at hnorm
      have h2 : (2 : ℤ) ∣ 1 := ⟨4 + b ^ 3 + 2 * c ^ 3 - 6 * b * c, by linarith⟩
      omega
  subst ha_eq
  have hb_bounds : 0 ≤ b ∧ b ≤ 1 := by
    have h1l := (abs_lt.mp h1abs).1
    have h1r := (abs_lt.mp h1abs).2
    have hb_real : (-0.42 : ℝ) < (b : ℝ) * α ∧ (b : ℝ) * α < 2.42 := by
      constructor <;> linarith
    constructor
    · by_contra h
      have hb_le : (b : ℝ) ≤ -1 := by exact_mod_cast (by omega : b ≤ -1)
      nlinarith [hα.1]
    · by_contra h
      have hb_ge : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
      nlinarith [hα.1]
  have hc_bounds : 0 ≤ c ∧ c ≤ 1 := by
    have h3l := (abs_lt.mp h3abs).1
    have h3r := (abs_lt.mp h3abs).2
    have hc_real : (-0.42 : ℝ) < (c : ℝ) * α ^ 2 ∧ (c : ℝ) * α ^ 2 < 2.42 := by
      constructor <;> linarith
    have hα2 : (1.5625 : ℝ) < α ^ 2 := by nlinarith [hα.1]
    constructor
    · by_contra h
      have hc_le : (c : ℝ) ≤ -1 := by exact_mod_cast (by omega : c ≤ -1)
      nlinarith
    · by_contra h
      have hc_ge : (2 : ℝ) ≤ c := by exact_mod_cast (by omega : 2 ≤ c)
      nlinarith
  have hb_cases : b = 0 ∨ b = 1 := by omega
  have hc_cases : c = 0 ∨ c = 1 := by omega
  rcases hb_cases with rfl | rfl <;> rcases hc_cases with rfl | rfl
  · rfl
  · exfalso; revert hnorm; decide
  · exfalso; revert hnorm; decide
  · exfalso
    change zval u3 < zval u3 at hyu
    exact lt_irrefl _ hyu

theorem OMA.solution : type_of% @OMA.S_mo_254458.main := by
  intro a b c
  have hαdef : (2 : ℝ) ^ ((1 : ℝ) / 3) = α := rfl
  have hu3 : zval u3 = 1 + α + α ^ 2 := by simp [zval, u3]
  have hzn : znorm (a, b, c) = a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c := rfl
  have hzv : zval (a, b, c) = (a : ℝ) + b * α + c * α ^ 2 := rfl
  rw [cbrt4_eq, hαdef, ← hzn, ← hzv, ← hu3]
  constructor
  · intro hx
    have hx_pos : 0 < zval (a, b, c) := zval_pos_of_znorm_one (a, b, c) hx
    have hu_gt : 1 < zval u3 := by
      dsimp only [zval, u3]
      norm_num
      nlinarith [α_bounds.1]
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((zval (a, b, c))⁻¹) hu_gt
    have hm1 : 1 ≤ zval (a, b, c) * (zval u3) ^ (m : ℤ) := by
      have h1 : (zval (a, b, c))⁻¹ < (zval u3) ^ m := hm
      have h2 := mul_lt_mul_of_pos_left h1 hx_pos
      rw [mul_inv_cancel₀ hx_pos.ne'] at h2
      simpa [zpow_natCast] using h2.le
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (zval (a, b, c) * (zval u3) ^ (m : ℤ)) hu_gt
    have hex : ∃ k : ℕ, zval (a, b, c) * (zval u3) ^ (m : ℤ) < (zval u3) ^ (k + 1) :=
      ⟨K, lt_trans hK (by
        have : (zval u3) ^ K < (zval u3) ^ K * zval u3 :=
          lt_mul_of_one_lt_right (pow_pos (by linarith) _) hu_gt
        simpa [pow_succ] using this)⟩
    let k := Nat.find hex
    have hk_lt : zval (a, b, c) * (zval u3) ^ (m : ℤ) < (zval u3) ^ (k + 1) :=
      Nat.find_spec hex
    have hk_le : (zval u3) ^ k ≤ zval (a, b, c) * (zval u3) ^ (m : ℤ) := by
      have hmin : ∀ j < k, ¬ (zval (a, b, c) * (zval u3) ^ (m : ℤ) < (zval u3) ^ (j + 1)) :=
        fun j hj => Nat.find_min hex hj
      rcases hk_eq : k with _ | k'
      · simpa using hm1
      · exact le_of_not_gt (hmin k' (by omega))
    let n : ℤ := (k : ℤ) - (m : ℤ)
    have huk_pos : 0 < (zval u3) ^ (k : ℤ) := zpow_pos (by linarith) _
    have hpow_nm : (zval u3) ^ (m : ℤ) * ((zval u3) ^ (k : ℤ))⁻¹ = (zval u3) ^ (-n) := by
      rw [← zpow_neg, ← zpow_add₀ (by linarith)]
      congr 1
      omega
    have hy1 : 1 ≤ zval (a, b, c) * (zval u3) ^ (-n) := by
      have hdiv : 1 ≤ zval (a, b, c) * (zval u3) ^ (m : ℤ) * ((zval u3) ^ (k : ℤ))⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div huk_pos]
        simpa [zpow_natCast] using hk_le
      rw [mul_assoc, hpow_nm] at hdiv
      exact hdiv
    have hyu : zval (a, b, c) * (zval u3) ^ (-n) < zval u3 := by
      have hdiv : zval (a, b, c) * (zval u3) ^ (m : ℤ) * ((zval u3) ^ (k : ℤ))⁻¹ < zval u3 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ huk_pos]
        calc
          zval (a, b, c) * (zval u3) ^ (m : ℤ) < (zval u3) ^ (k + 1) := hk_lt
          _ = zval u3 * (zval u3) ^ (k : ℤ) := by
            rw [pow_succ', zpow_natCast]
      rw [mul_assoc, hpow_nm] at hdiv
      exact hdiv
    let y := zmul (a, b, c) (zpow3 (-n))
    have hy_val : zval y = zval (a, b, c) * (zval u3) ^ (-n) := by
      dsimp only [y]
      rw [zval_zmul, zval_zpow3]
    have hy_norm : znorm y = 1 := by
      dsimp only [y]
      rw [znorm_zmul, hx, znorm_zpow3, mul_one]
    have hy_eq : y = (1, 0, 0) :=
      fundamental_unit_reduce y hy_norm (hy_val ▸ hy1) (hy_val ▸ hyu)
    refine ⟨n, ?_⟩
    have hz1 : zval (a, b, c) * (zval u3) ^ (-n) = 1 := by
      rw [← hy_val, hy_eq]
      simp [zval]
    calc
      zval (a, b, c) = zval (a, b, c) * ((zval u3) ^ (-n) * (zval u3) ^ n) := by
        rw [← zpow_add₀ (by linarith), neg_add_cancel, zpow_zero, mul_one]
      _ = (zval (a, b, c) * (zval u3) ^ (-n)) * (zval u3) ^ n := by ring
      _ = (zval u3) ^ n := by rw [hz1, one_mul]
  · rintro ⟨n, hn⟩
    let p := zpow3 n
    have hp_val : zval p = (zval u3) ^ n := zval_zpow3 n
    let d : ℤ × ℤ × ℤ := (a - p.1, b - p.2.1, c - p.2.2)
    have hd_val : zval d = 0 := by
      have : zval d = zval (a, b, c) - zval p := by
        simp only [d, zval, Int.cast_sub]
        ring
      rw [this, hn, hp_val, sub_self]
    have hd_norm : znorm d = 0 := by
      have hq := zval_quad d
      rw [hd_val, zero_mul] at hq
      have hreal : (znorm d : ℝ) = 0 := by linarith
      exact_mod_cast hreal
    have hd_zero := znorm_eq_zero_imp d hd_norm
    have ha_eq : a = p.1 := by
      have := congrArg Prod.fst hd_zero
      dsimp only [d] at this
      omega
    have hb_eq : b = p.2.1 := by
      have := congrArg (fun q : ℤ × ℤ × ℤ => q.2.1) hd_zero
      dsimp only [d] at this
      omega
    have hc_eq : c = p.2.2 := by
      have := congrArg (fun q : ℤ × ℤ × ℤ => q.2.2) hd_zero
      dsimp only [d] at this
      omega
    have hpeq : (a, b, c) = p := by
      ext <;> assumption
    rw [hpeq]
    exact znorm_zpow3 n
