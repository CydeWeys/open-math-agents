import OMAStatements.S_oeis_a388269

open OMA.S_oeis_a388269

theorem OMA.solution : type_of% @OMA.S_oeis_a388269.main := by
  refine ⟨?_, ?_⟩
  · intro k hk hodd
    refine ⟨hodd, ?_⟩
    rcases hk with ⟨hk_pos, m, hm⟩
    set σ := ArithmeticFunction.sigma 1 k
    set τ := (Nat.divisors k).card
    set q : ℚ := (σ : ℚ) / (k : ℚ)
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hq_nonneg : 0 ≤ q := by positivity
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (σ : ℚ) / (k : ℚ) := Rat.num_div_den q
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hcross_q : (q.num : ℚ) * (k : ℚ) = (σ : ℚ) * (q.den : ℚ) :=
      (div_eq_div_iff hden_ne hk_ne).mp hq_eq
    have hcross_z : q.num * (k : ℤ) = (σ : ℤ) * (q.den : ℤ) := by exact_mod_cast hcross_q
    set n : ℕ := q.num.toNat
    have hn_cast : (n : ℤ) = q.num := Int.toNat_of_nonneg hnum_nonneg
    have hcross : n * k = σ * q.den := by
      zify
      rw [hn_cast]
      exact hcross_z
    have hmul : n * k * m = k * τ * q.den := by
      calc
        n * k * m = σ * q.den * m := by rw [hcross]
        _ = σ * m * q.den := by ring
        _ = k * τ * q.den := by rw [hm]
    have hmul' : k * (n * m) = k * (q.den * τ) := by linarith
    have hdiv_eq : n * m = q.den * τ := Nat.eq_of_mul_eq_mul_left hk_pos hmul'
    have hcop : n.Coprime q.den := by
      have hred := q.reduced
      have hnatAbs : q.num.natAbs = n := by
        zify
        rw [hn_cast, abs_of_nonneg hnum_nonneg]
      rwa [hnatAbs] at hred
    have hn_dvd : n ∣ τ := hcop.dvd_of_dvd_mul_left ⟨m, hdiv_eq.symm⟩
    have htau_pos : 0 < τ := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk_pos.ne'⟩
    have hn_le : n ≤ τ := Nat.le_of_dvd htau_pos hn_dvd
    omega
  · intro k hk hodd
    refine ⟨hodd, ?_⟩
    rcases hk with ⟨hk_pos, c, hc⟩
    have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hq_eq : (ArithmeticFunction.sigma 1 k : ℚ) / (k : ℚ) = (c : ℚ) := by
      rw [hc, Nat.cast_mul, mul_div_cancel_left₀ _ hk_ne]
    rw [hq_eq, Rat.num_natCast]
    have hsum : ArithmeticFunction.sigma 1 k ≤ k * (Nat.divisors k).card := by
      rw [ArithmeticFunction.sigma_apply]
      calc
        ∑ d ∈ k.divisors, d ^ 1 = ∑ d ∈ k.divisors, d := by simp
        _ ≤ ∑ _d ∈ k.divisors, k := Finset.sum_le_sum fun d hd =>
          Nat.le_of_dvd hk_pos (Nat.dvd_of_mem_divisors hd)
        _ = (Nat.divisors k).card * k := by simp
        _ = k * (Nat.divisors k).card := mul_comm _ _
    have hc_le : c ≤ (Nat.divisors k).card := by
      rw [hc] at hsum
      exact Nat.le_of_mul_le_mul_left hsum hk_pos
    exact_mod_cast hc_le
