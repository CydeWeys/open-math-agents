import OMAStatements.S_mo_24517

open OMA.S_mo_24517

private lemma sum_range_id (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (j : ℝ) = (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (j : ℝ) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_weight_const (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) = 0 := by
  have h :
      ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) =
        2 * (∑ j ∈ Finset.range (n + 1), (j : ℝ)) - ∑ _j ∈ Finset.range (n + 1), (n : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h, sum_range_id, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

private lemma sum_weight_id (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * (j : ℝ) =
      (n : ℝ) * (n + 1) * (n + 2) / 6 := by
  have h :
      ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * (j : ℝ) =
        2 * (∑ j ∈ Finset.range (n + 1), (j : ℝ) ^ 2) -
          (n : ℝ) * (∑ j ∈ Finset.range (n + 1), (j : ℝ)) := by
    have h1 :
        ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * (j : ℝ) =
          ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) ^ 2 - (n : ℝ) * (j : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h, sum_range_sq, sum_range_id]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_24517.main := by
  intro a b
  let q : ℕ := a.den
  have hq_pos : 0 < q := a.den_pos
  have hq_real : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  let p : ℤ := a.num
  have ha_eq : (a : ℝ) * q = p := by
    have hq0 : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_ne_zero
    have hrat : a * (a.den : ℚ) = (a.num : ℚ) := by
      conv_lhs => lhs; rw [← Rat.num_div_den a]
      exact div_mul_cancel₀ _ hq0
    exact_mod_cast hrat
  let e : ℕ → ℝ := fun x => (f a b x : ℝ) - ((a : ℝ) * x + b)
  have he_bound : ∀ x, |e x| ≤ 1 / 2 := by
    intro x
    dsimp [e, f]
    rw [abs_sub_comm]
    exact abs_sub_round _
  have he_per : ∀ x, e (x + q) = e x := by
    intro x
    dsimp [e, f]
    have harg : (a : ℝ) * ((x + q : ℕ) : ℝ) + b = ((a : ℝ) * x + b) + (p : ℤ) := by
      push_cast
      rw [mul_add, ha_eq]
      ring
    rw [harg, round_add_intCast]
    push_cast
    linarith
  let μ : ℝ := (∑ i ∈ Finset.range q, e i) / q
  have hμ_bound : |μ| ≤ 1 / 2 := by
    dsimp [μ]
    rw [abs_div, abs_of_pos hq_real, div_le_iff₀ hq_real]
    calc |∑ i ∈ Finset.range q, e i|
        ≤ ∑ i ∈ Finset.range q, |e i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range q, (1 / 2 : ℝ) := Finset.sum_le_sum fun i _ => he_bound i
      _ = 1 / 2 * q := by simp [mul_comm]
  let e' : ℕ → ℝ := fun x => e x - μ
  have he'_bound : ∀ x, |e' x| ≤ 1 := by
    intro x
    calc |e x - μ| ≤ |e x| + |μ| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (he_bound x) hμ_bound
      _ = 1 := by norm_num
  have he'_per : ∀ x, e' (x + q) = e' x := fun x => by dsimp [e']; rw [he_per x]
  have he'_sum_q : ∑ i ∈ Finset.range q, e' i = 0 := by
    dsimp [e', μ]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hq_real.ne', sub_self]
  let E : ℕ → ℝ := fun n => ∑ t ∈ Finset.range n, e' t
  have hE_zero : E 0 = 0 := by simp [E]
  have hE_step : ∀ n, E (n + 1) - E n = e' n := fun n => by
    dsimp [E]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hE_per : ∀ n, E (n + q) = E n := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, hE_zero]
      exact he'_sum_q
    | succ n ih =>
      have h1 : n + 1 + q = (n + q) + 1 := by omega
      rw [h1, show E ((n + q) + 1) = E (n + q) + e' (n + q) by
          dsimp [E]; rw [Finset.sum_range_succ],
        ih, he'_per, show E (n + 1) = E n + e' n by dsimp [E]; rw [Finset.sum_range_succ]]
  have hE_mod : ∀ n, E n = E (n % q) := by
    intro n
    have hmul : ∀ k r, E (r + k * q) = E r := by
      intro k r
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, ← add_assoc, hE_per, ih]
    conv_lhs => rw [← Nat.mod_add_div n q, mul_comm]
    exact hmul (n / q) (n % q)
  have hE_bound : ∀ n, |E n| ≤ q := by
    intro n
    rw [hE_mod n]
    have hlt : n % q < q := Nat.mod_lt n hq_pos
    calc |∑ t ∈ Finset.range (n % q), e' t|
        ≤ ∑ t ∈ Finset.range (n % q), |e' t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range (n % q), (1 : ℝ) := Finset.sum_le_sum fun t _ => he'_bound t
      _ = ((n % q : ℕ) : ℝ) := by simp
      _ ≤ (q : ℝ) := Nat.cast_le.mpr hlt.le
  refine ⟨3 * (q : ℝ), fun n => ?_⟩
  have hS_rev :
      S a b n = ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * (f a b j : ℝ) := by
    dsimp [S]
    rw [← Finset.sum_range_reflect (fun j => (2 * (j : ℝ) - n) * (f a b j : ℝ)) (n + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hidx : n + 1 - 1 - k = n - k := by omega
    rw [hidx, Nat.cast_sub hk']
    ring_nf
  have h_decomp :
      S a b n - (a : ℝ) * n * (n + 1) * (n + 2) / 6 =
        ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * e' j := by
    rw [hS_rev]
    have hf_eq : ∀ j, (f a b j : ℝ) = (a : ℝ) * j + (b + μ) + e' j := fun j => by
      dsimp [e', e]
      ring
    have hsum_split :
        ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * (f a b j : ℝ) =
          (a : ℝ) * (∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * (j : ℝ)) +
            (b + μ) * (∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n)) +
              ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * e' j := by
      have h1 :
          ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * (f a b j : ℝ) =
            ∑ j ∈ Finset.range (n + 1),
              ((a : ℝ) * ((2 * (j : ℝ) - n) * (j : ℝ)) +
                (b + μ) * (2 * (j : ℝ) - n) +
                (2 * (j : ℝ) - n) * e' j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hf_eq j]
        ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum_split, sum_weight_id, sum_weight_const]
    ring
  have h_abel :
      ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * e' j =
        (n : ℝ) * E (n + 1) - 2 * ∑ j ∈ Finset.range n, E (j + 1) := by
    have h1 :
        ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * e' j =
          (∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * E (j + 1)) -
            ∑ j ∈ Finset.range (n + 1), (2 * (j : ℝ) - n) * E j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hE_step j]
      ring
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ', hE_zero]
    have hdiff :
        (∑ j ∈ Finset.range n, (2 * (j : ℝ) - n) * E (j + 1)) -
          ∑ j ∈ Finset.range n, (2 * ((j + 1 : ℕ) : ℝ) - n) * E (j + 1) =
          -(2 * ∑ j ∈ Finset.range n, E (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      calc (∑ j ∈ Finset.range n, ((2 * (j : ℝ) - n) * E (j + 1) -
              (2 * ((j + 1 : ℕ) : ℝ) - n) * E (j + 1)))
          = ∑ j ∈ Finset.range n, ((-2 : ℝ) * E (j + 1)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            push_cast
            ring
        _ = -(2 * ∑ j ∈ Finset.range n, E (j + 1)) := by
            rw [← Finset.mul_sum]
            ring
    have h_last : (2 * (n : ℝ) - n) * E (n + 1) = (n : ℝ) * E (n + 1) := by ring
    rw [h_last]
    linarith
  rw [h_decomp, h_abel]
  calc |(n : ℝ) * E (n + 1) - 2 * ∑ j ∈ Finset.range n, E (j + 1)|
      ≤ |(n : ℝ) * E (n + 1)| + |2 * ∑ j ∈ Finset.range n, E (j + 1)| := abs_sub _ _
    _ = (n : ℝ) * |E (n + 1)| + 2 * |∑ j ∈ Finset.range n, E (j + 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (n : ℝ) * q + 2 * ∑ j ∈ Finset.range n, |E (j + 1)| := by
        refine add_le_add (mul_le_mul_of_nonneg_left (hE_bound (n + 1)) (Nat.cast_nonneg n)) ?_
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (n : ℝ) * q + 2 * ∑ _j ∈ Finset.range n, (q : ℝ) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        exact Finset.sum_le_sum fun j _ => hE_bound (j + 1)
    _ = 3 * (q : ℝ) * n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
