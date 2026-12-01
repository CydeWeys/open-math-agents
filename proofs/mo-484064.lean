import OMAStatements.S_mo_484064

open OMA.S_mo_484064

theorem OMA.solution : type_of% @OMA.S_mo_484064.main := by
  intro p hp
  have hM_ne : 2 ^ p - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ p := Nat.le_self_pow hp.ne_zero 2
    omega
  have hp_dvd : ∀ q ∈ (2 ^ p - 1).primeFactorsList, p ≤ q := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hq_dvd : q ∣ 2 ^ p - 1 := Nat.dvd_of_mem_primeFactorsList hq
    have hq_ne2 : q ≠ 2 := by
      intro h2
      subst h2
      have hdvd2 : 2 ∣ 2 ^ p := dvd_pow_self 2 hp.ne_zero
      have h1 : 2 ∣ 1 := by
        have := Nat.dvd_sub hdvd2 hq_dvd
        rwa [Nat.sub_sub_self (Nat.one_le_pow p 2 (by omega))] at this
      omega
    have h2p_mod : (2 : ZMod q) ^ p = 1 := by
      have : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd
      rw [Nat.cast_sub (Nat.one_le_pow p 2 (by omega)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, sub_eq_zero] at this
      exact this
    have hord_dvd : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one h2p_mod
    have hord_ne1 : orderOf (2 : ZMod q) ≠ 1 := by
      intro h1
      rw [orderOf_eq_one_iff] at h1
      have h10 : ((1 : ℕ) : ZMod q) = 0 := by
        calc ((1 : ℕ) : ZMod q) = (2 : ZMod q) - 1 := by norm_num
        _ = 0 := sub_eq_zero.mpr h1
      exact hq_prime.ne_one (Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 q).mp h10))
    have hord_eq : orderOf (2 : ZMod q) = p :=
      (Nat.dvd_prime hp).mp hord_dvd |>.resolve_left hord_ne1
    have : Fact q.Prime := ⟨hq_prime⟩
    have h2_ne0 : (2 : ZMod q) ≠ 0 := by
      intro h0
      have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
      exact hq_ne2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq_prime.ne_one)
    have hflt : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
    have hp_dvd_q1 : p ∣ q - 1 := hord_eq ▸ orderOf_dvd_of_pow_eq_one hflt
    have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq_prime.one_lt
    have : p ≤ q - 1 := Nat.le_of_dvd hq1_pos hp_dvd_q1
    omega
  have hpow_le : p ^ ArithmeticFunction.cardFactors (2 ^ p - 1) ≤ 2 ^ p - 1 := by
    rw [ArithmeticFunction.cardFactors_apply]
    have hprod : (2 ^ p - 1).primeFactorsList.prod = 2 ^ p - 1 :=
      Nat.prod_primeFactorsList hM_ne
    calc
      p ^ (2 ^ p - 1).primeFactorsList.length
          = ((2 ^ p - 1).primeFactorsList.map (fun _ => p)).prod := by simp
      _ ≤ ((2 ^ p - 1).primeFactorsList.map id).prod := by
          refine List.prod_le_prod' ?_
          intro q hq
          exact hp_dvd q hq
      _ = 2 ^ p - 1 := by simpa using hprod
  have hpow_lt : (p : ℝ) ^ ArithmeticFunction.cardFactors (2 ^ p - 1) < (2 : ℝ) ^ p := by
    have hlt_nat : p ^ ArithmeticFunction.cardFactors (2 ^ p - 1) < 2 ^ p :=
      lt_of_le_of_lt hpow_le (Nat.sub_lt (pow_pos (by omega) p) one_pos)
    exact_mod_cast hlt_nat
  have hpos_lhs : 0 < (p : ℝ) ^ ArithmeticFunction.cardFactors (2 ^ p - 1) :=
    pow_pos (by exact_mod_cast hp.pos) _
  have hlog_lt : Real.log ((p : ℝ) ^ ArithmeticFunction.cardFactors (2 ^ p - 1)) <
      Real.log ((2 : ℝ) ^ p) := Real.log_lt_log hpos_lhs hpow_lt
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hp_pos_r : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlogp_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hmul_lt : (ArithmeticFunction.cardFactors (2 ^ p - 1) : ℝ) * Real.log p < p :=
    lt_trans hlog_lt (by nlinarith)
  exact le_of_lt ((lt_div_iff₀ hlogp_pos).mpr hmul_lt)
