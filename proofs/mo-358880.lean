import OMAStatements.S_mo_358880

private theorem primeCount_unbounded : ∀ M : ℕ, ∃ x : ℕ, M ≤ OMA.S_mo_358880.primeCount x := by
  intro M
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    rcases ih with ⟨x, hx⟩
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (x + 1)
    refine ⟨p, ?_⟩
    have hss : (Finset.range (x + 1)).filter Nat.Prime ⊂ (Finset.range (p + 1)).filter Nat.Prime := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩, ?_⟩
        intro hmem
        have := (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
        omega
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_range] at hq ⊢
        exact ⟨by omega, hq.2⟩
    have hcard : OMA.S_mo_358880.primeCount x < OMA.S_mo_358880.primeCount p :=
      Finset.card_lt_card hss
    omega

private theorem primeCount_mono {x y : ℕ} (hxy : x ≤ y) :
    OMA.S_mo_358880.primeCount x ≤ OMA.S_mo_358880.primeCount y := by
  refine Finset.card_le_card fun q hq => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hq ⊢
  exact ⟨by omega, hq.2⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358880.main) := by
  intro h
  rcases h 1 2 0 (by norm_num) (by norm_num) with ⟨c, hc_pos, hEv⟩
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨X₀, hX₀⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
  have hcM : (1 : ℝ) < c * (M : ℝ) := by
    rwa [div_lt_iff₀' hc_pos] at hM
  obtain ⟨x₁, hx₁⟩ := primeCount_unbounded M
  let x := max x₁ X₀
  have hle_M : (M : ℝ) ≤ (OMA.S_mo_358880.primeCount x : ℝ) := by
    exact_mod_cast hx₁.trans (primeCount_mono (le_max_left x₁ X₀))
  have hhit_le : OMA.S_mo_358880.hitCount 1 2 0 x ≤ 1 := by
    classical
    unfold OMA.S_mo_358880.hitCount
    calc ((Finset.range (x + 1)).filter (OMA.S_mo_358880.HitPrime 1 2 0)).card
        ≤ ({2} : Finset ℕ).card := by
          refine Finset.card_le_card fun p hp => ?_
          rw [Finset.mem_filter] at hp
          rcases hp.2 with ⟨hp_prime, i, _, hi⟩
          simp only [Nat.cast_one, one_mul, Nat.cast_ofNat, add_zero] at hi
          have hdvd : p ∣ 2 ^ i := Int.ofNat_dvd.mp (by simpa using hi)
          have hdvd2 : p ∣ 2 := hp_prime.dvd_of_dvd_pow hdvd
          have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp_prime.ne_one
          simp [hp2]
      _ = 1 := Finset.card_singleton 2
  have hbound := hX₀ x (le_max_right x₁ X₀)
  have hhit_real : (OMA.S_mo_358880.hitCount 1 2 0 x : ℝ) ≤ 1 := by exact_mod_cast hhit_le
  have hcm_le : c * (M : ℝ) ≤ c * (OMA.S_mo_358880.primeCount x : ℝ) :=
    mul_le_mul_of_nonneg_left hle_M hc_pos.le
  linarith
