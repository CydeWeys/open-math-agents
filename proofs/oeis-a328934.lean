import OMAStatements.S_oeis_a328934
import Mathlib

namespace OMA.OeisA328934Proof

open OMA.S_oeis_a328934

private def Np : ℕ := 34594560

private def sigmaProd (t : ℕ) : ℕ :=
  (∑ j ∈ Finset.range 9, (2 ^ j) ^ t) *
  (∑ j ∈ Finset.range 4, (3 ^ j) ^ t) *
  (1 + 5 ^ t) * (1 + 7 ^ t) * (1 + 11 ^ t) * (1 + 13 ^ t)

private lemma sigma_prime_pow_eq (p e t : ℕ) (hp : Nat.Prime p) :
    ArithmeticFunction.sigma t (p ^ e) = ∑ j ∈ Finset.range (e + 1), (p ^ j) ^ t := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigma_Np_eq (t : ℕ) : ArithmeticFunction.sigma t Np = sigmaProd t := by
  have hNp : Np = 2 ^ 8 * 3 ^ 3 * 5 * 7 * 11 * 13 := by norm_num [Np]
  have hm := ArithmeticFunction.isMultiplicative_sigma (k := t)
  have hc1 : Nat.Coprime (2 ^ 8 * 3 ^ 3 * 5 * 7 * 11) 13 := by decide
  have hc2 : Nat.Coprime (2 ^ 8 * 3 ^ 3 * 5 * 7) 11 := by decide
  have hc3 : Nat.Coprime (2 ^ 8 * 3 ^ 3 * 5) 7 := by decide
  have hc4 : Nat.Coprime (2 ^ 8 * 3 ^ 3) 5 := by decide
  have hc5 : Nat.Coprime (2 ^ 8) (3 ^ 3) := by decide
  rw [hNp, hm.map_mul_of_coprime hc1, hm.map_mul_of_coprime hc2,
    hm.map_mul_of_coprime hc3, hm.map_mul_of_coprime hc4, hm.map_mul_of_coprime hc5]
  have h2 := sigma_prime_pow_eq 2 8 t (by decide)
  have h3 := sigma_prime_pow_eq 3 3 t (by decide)
  have h5 : ArithmeticFunction.sigma t 5 = 1 + 5 ^ t := by
    simpa [Finset.sum_range_succ] using sigma_prime_pow_eq 5 1 t (by decide)
  have h7 : ArithmeticFunction.sigma t 7 = 1 + 7 ^ t := by
    simpa [Finset.sum_range_succ] using sigma_prime_pow_eq 7 1 t (by decide)
  have h11 : ArithmeticFunction.sigma t 11 = 1 + 11 ^ t := by
    simpa [Finset.sum_range_succ] using sigma_prime_pow_eq 11 1 t (by decide)
  have h13 : ArithmeticFunction.sigma t 13 = 1 + 13 ^ t := by
    simpa [Finset.sum_range_succ] using sigma_prime_pow_eq 13 1 t (by decide)
  rw [h2, h3, h5, h7, h11, h13]
  rfl

private lemma maxExp_Np : maxExp Np = 8 := by
  have hNp : Np = 2 ^ 8 * 3 ^ 3 * 5 * 7 * 11 * 13 := by norm_num [Np]
  have hpf : Np.primeFactors = {2, 3, 5, 7, 11, 13} := by
    rw [hNp]
    rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num)]
    rw [Nat.primeFactors_pow 2 (by norm_num),
      Nat.primeFactors_pow 3 (by norm_num),
      (by decide : Nat.Prime 2).primeFactors,
      (by decide : Nat.Prime 3).primeFactors,
      (by decide : Nat.Prime 5).primeFactors,
      (by decide : Nat.Prime 7).primeFactors,
      (by decide : Nat.Prime 11).primeFactors,
      (by decide : Nat.Prime 13).primeFactors]
    ext x
    simp
  have hfac : ∀ p : ℕ, Np.factorization p =
      (if p = 2 then 8 else 0) + (if p = 3 then 3 else 0) +
      (if p = 5 then 1 else 0) + (if p = 7 then 1 else 0) +
      (if p = 11 then 1 else 0) + (if p = 13 then 1 else 0) := by
    intro p
    rw [hNp, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num)]
    simp only [Finsupp.coe_add, Pi.add_apply, Nat.factorization_pow, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [(by decide : Nat.Prime 2).factorization, (by decide : Nat.Prime 3).factorization,
      (by decide : Nat.Prime 5).factorization, (by decide : Nat.Prime 7).factorization,
      (by decide : Nat.Prime 11).factorization, (by decide : Nat.Prime 13).factorization]
    simp [Finsupp.single_apply, eq_comm]
  rw [maxExp, hpf]
  simp only [Finset.sup_insert, Finset.sup_singleton, hfac]
  norm_num

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, k, m =>
    if k = 0 then 1 % m
    else
      let half := powModFuel fuel (a * a % m) (k / 2) m
      if k % 2 = 0 then half else a * half % m

private lemma powModFuel_eq (fuel a k m : ℕ) (hk : k < 2 ^ fuel) :
    powModFuel fuel a k m = a ^ k % m := by
  induction fuel generalizing a k with
  | zero =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with hk0 hpar
    · subst hk0; simp
    · have hk2 : k / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hk; omega
      rw [ih (a * a % m) (k / 2) hk2]
      have hmod : (a * a % m) ^ (k / 2) ≡ (a * a) ^ (k / 2) [MOD m] :=
        Nat.ModEq.pow (k / 2) (Nat.mod_modEq (a * a) m)
      have hpow : (a * a) ^ (k / 2) = a ^ k := by
        rw [← sq, ← pow_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpar)]
      rw [hpow] at hmod
      exact hmod
    · have hk2 : k / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hk; omega
      rw [ih (a * a % m) (k / 2) hk2, Nat.mul_mod_mod]
      have hmod : a * (a * a % m) ^ (k / 2) ≡ a * (a * a) ^ (k / 2) [MOD m] :=
        Nat.ModEq.mul_left a (Nat.ModEq.pow (k / 2) (Nat.mod_modEq (a * a) m))
      have hpow : a * (a * a) ^ (k / 2) = a ^ k := by
        rw [← sq, ← pow_mul, ← pow_succ']
        have hodd : 2 * (k / 2) + 1 = k := by omega
        rw [hodd]
      rw [hpow] at hmod
      exact hmod

private def sumPowMod2 (t m : ℕ) : ℕ :=
  (powModFuel 13 1 t m + powModFuel 13 2 t m + powModFuel 13 4 t m + powModFuel 13 8 t m +
    powModFuel 13 16 t m + powModFuel 13 32 t m + powModFuel 13 64 t m +
    powModFuel 13 128 t m + powModFuel 13 256 t m) % m

private def sumPowMod3 (t m : ℕ) : ℕ :=
  (powModFuel 13 1 t m + powModFuel 13 3 t m + powModFuel 13 9 t m + powModFuel 13 27 t m) % m

private def sigmaProdMod (t m : ℕ) : ℕ :=
  (sumPowMod2 t m * sumPowMod3 t m % m *
    ((1 + powModFuel 13 5 t m) % m) % m *
    ((1 + powModFuel 13 7 t m) % m) % m *
    ((1 + powModFuel 13 11 t m) % m) % m *
    ((1 + powModFuel 13 13 t m) % m)) % m

private lemma sumPowMod2_eq (t m : ℕ) (ht : t < 2 ^ 13) :
    sumPowMod2 t m = (∑ j ∈ Finset.range 9, (2 ^ j) ^ t) % m := by
  simp only [sumPowMod2, powModFuel_eq 13 _ t m ht, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  norm_num [Nat.add_mod]

private lemma sumPowMod3_eq (t m : ℕ) (ht : t < 2 ^ 13) :
    sumPowMod3 t m = (∑ j ∈ Finset.range 4, (3 ^ j) ^ t) % m := by
  simp only [sumPowMod3, powModFuel_eq 13 _ t m ht, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  norm_num [Nat.add_mod]

private lemma sigmaProdMod_eq (t m : ℕ) (ht : t < 2 ^ 13) :
    sigmaProdMod t m = sigmaProd t % m := by
  have hmod : sigmaProdMod t m ≡ sigmaProd t [MOD m] := by
    dsimp only [sigmaProdMod, sigmaProd]
    rw [sumPowMod2_eq t m ht, sumPowMod3_eq t m ht, powModFuel_eq 13 5 t m ht,
      powModFuel_eq 13 7 t m ht, powModFuel_eq 13 11 t m ht, powModFuel_eq 13 13 t m ht]
    have h23 : (∑ j ∈ Finset.range 9, (2 ^ j) ^ t) % m *
        ((∑ j ∈ Finset.range 4, (3 ^ j) ^ t) % m) % m ≡
        (∑ j ∈ Finset.range 9, (2 ^ j) ^ t) * (∑ j ∈ Finset.range 4, (3 ^ j) ^ t) [MOD m] :=
      (Nat.mod_modEq _ m).trans ((Nat.mod_modEq _ m).mul (Nat.mod_modEq _ m))
    have h5 : (1 + 5 ^ t % m) % m ≡ 1 + 5 ^ t [MOD m] :=
      (Nat.mod_modEq _ m).trans (Nat.ModEq.add_left 1 (Nat.mod_modEq _ m))
    have h7 : (1 + 7 ^ t % m) % m ≡ 1 + 7 ^ t [MOD m] :=
      (Nat.mod_modEq _ m).trans (Nat.ModEq.add_left 1 (Nat.mod_modEq _ m))
    have h11 : (1 + 11 ^ t % m) % m ≡ 1 + 11 ^ t [MOD m] :=
      (Nat.mod_modEq _ m).trans (Nat.ModEq.add_left 1 (Nat.mod_modEq _ m))
    have h13 : (1 + 13 ^ t % m) % m ≡ 1 + 13 ^ t [MOD m] :=
      (Nat.mod_modEq _ m).trans (Nat.ModEq.add_left 1 (Nat.mod_modEq _ m))
    have s1 := (Nat.mod_modEq _ m).trans (h23.mul h5)
    have s2 := (Nat.mod_modEq _ m).trans (s1.mul h7)
    have s3 := (Nat.mod_modEq _ m).trans (s2.mul h11)
    exact (Nat.mod_modEq _ m).trans (s3.mul h13)
  rw [Nat.ModEq] at hmod
  have hself : sigmaProdMod t m % m = sigmaProdMod t m := by simp [sigmaProdMod]
  rwa [hself] at hmod

private lemma pow_period_prime_pow {q e : ℕ} (hq : Nat.Prime q) (he1 : 1 ≤ e) (he : e ≤ 8)
    (hdvd : q ^ (e - 1) * (q - 1) ∣ 5760) (b t : ℕ) (ht : 8 ≤ t) :
    b ^ (t + 5760) ≡ b ^ t [MOD q ^ e] := by
  by_cases hqb : q ∣ b
  · have h1 : q ^ e ∣ b ^ t :=
      dvd_trans (Nat.pow_dvd_pow q (by omega : e ≤ t)) (pow_dvd_pow_of_dvd hqb t)
    have h2 : q ^ e ∣ b ^ (t + 5760) :=
      dvd_trans (Nat.pow_dvd_pow q (by omega : e ≤ t + 5760)) (pow_dvd_pow_of_dvd hqb (t + 5760))
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd h2, Nat.mod_eq_zero_of_dvd h1]
  · have hcop : Nat.Coprime b (q ^ e) := (hq.coprime_iff_not_dvd.mpr hqb).symm.pow_right e
    have htot := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime_pow hq he1] at htot
    rcases hdvd with ⟨c, hc⟩
    have h5760 : b ^ 5760 ≡ 1 [MOD q ^ e] := by
      rw [hc, pow_mul]
      simpa using htot.pow c
    rw [pow_add]
    simpa using Nat.ModEq.mul_left (b ^ t) h5760

private lemma pow_period_Np (b t : ℕ) (ht : 8 ≤ t) : b ^ (t + 5760) ≡ b ^ t [MOD Np] := by
  have h1 : b ^ (t + 5760) ≡ b ^ t [MOD 2 ^ 8] :=
    pow_period_prime_pow (by decide) (by omega) (by omega) (by decide) b t ht
  have h2 : b ^ (t + 5760) ≡ b ^ t [MOD 3 ^ 3] :=
    pow_period_prime_pow (by decide) (by omega) (by omega) (by decide) b t ht
  have h3 : b ^ (t + 5760) ≡ b ^ t [MOD 5 ^ 1] :=
    pow_period_prime_pow (by decide) (by omega) (by omega) (by decide) b t ht
  have h4 : b ^ (t + 5760) ≡ b ^ t [MOD 7 ^ 1] :=
    pow_period_prime_pow (by decide) (by omega) (by omega) (by decide) b t ht
  have h5 : b ^ (t + 5760) ≡ b ^ t [MOD 11 ^ 1] :=
    pow_period_prime_pow (by decide) (by omega) (by omega) (by decide) b t ht
  have h6 : b ^ (t + 5760) ≡ b ^ t [MOD 13 ^ 1] :=
    pow_period_prime_pow (by decide) (by omega) (by omega) (by decide) b t ht
  have hm12 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2 ^ 8) (3 ^ 3))).mp ⟨h1, h2⟩
  have hm123 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2 ^ 8 * 3 ^ 3) (5 ^ 1))).mp ⟨hm12, h3⟩
  have hm1234 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2 ^ 8 * 3 ^ 3 * 5 ^ 1) (7 ^ 1))).mp ⟨hm123, h4⟩
  have hm12345 := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2 ^ 8 * 3 ^ 3 * 5 ^ 1 * 7 ^ 1) (11 ^ 1))).mp ⟨hm1234, h5⟩
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2 ^ 8 * 3 ^ 3 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1) (13 ^ 1))).mp ⟨hm12345, h6⟩
  simpa [Np] using hm

private lemma sigma_Np_periodic (t : ℕ) (ht : 1 ≤ t) :
    ArithmeticFunction.sigma (t + 5760) Np % Np = ArithmeticFunction.sigma t Np % Np := by
  rw [sigma_Np_eq, sigma_Np_eq]
  by_cases ht8 : 8 ≤ t
  · change sigmaProd (t + 5760) ≡ sigmaProd t [MOD Np]
    refine Nat.ModEq.mul (Nat.ModEq.mul (Nat.ModEq.mul (Nat.ModEq.mul (Nat.ModEq.mul ?_ ?_) ?_) ?_) ?_) ?_
    · refine Nat.ModEq.sum fun j _ => pow_period_Np (2 ^ j) t ht8
    · refine Nat.ModEq.sum fun j _ => pow_period_Np (3 ^ j) t ht8
    · exact Nat.ModEq.add_left 1 (pow_period_Np 5 t ht8)
    · exact Nat.ModEq.add_left 1 (pow_period_Np 7 t ht8)
    · exact Nat.ModEq.add_left 1 (pow_period_Np 11 t ht8)
    · exact Nat.ModEq.add_left 1 (pow_period_Np 13 t ht8)
  · have ht_lt : t < 2 ^ 13 := by omega
    have htL_lt : t + 5760 < 2 ^ 13 := by omega
    rw [← sigmaProdMod_eq (t + 5760) Np htL_lt, ← sigmaProdMod_eq t Np ht_lt]
    interval_cases t <;> decide

private lemma pow_mod_five_eq {b : ℕ} (hb : Nat.Coprime b 5) (p : ℕ) :
    b ^ p % 5 = b ^ (p % 4) % 5 := by
  have h4 : b ^ 4 ≡ 1 [MOD 5] := by
    have h := Nat.ModEq.pow_totient hb
    rwa [Nat.totient_prime (by decide)] at h
  have hp : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
  conv_lhs => rw [hp, pow_add, pow_mul]
  change (b ^ 4) ^ (p / 4) * b ^ (p % 4) ≡ b ^ (p % 4) [MOD 5]
  simpa using Nat.ModEq.mul_right (b ^ (p % 4)) (h4.pow (p / 4))

private lemma sigma_Np_zero_ne (p : ℕ) (hp : 0 < p) :
    ArithmeticFunction.sigma p Np % Np ≠ ArithmeticFunction.sigma 0 Np % Np := by
  intro heq
  have hmod5 : ArithmeticFunction.sigma p Np % 5 = ArithmeticFunction.sigma 0 Np % 5 := by
    have hd : 5 ∣ Np := by norm_num [Np]
    rw [← Nat.mod_mod_of_dvd (ArithmeticFunction.sigma p Np) hd, heq,
      Nat.mod_mod_of_dvd (ArithmeticFunction.sigma 0 Np) hd]
  rw [sigma_Np_eq, sigma_Np_eq] at hmod5
  have hs0 : sigmaProd 0 % 5 = 1 := by decide
  rw [hs0] at hmod5
  let r : ℕ := if p % 4 = 0 then 4 else p % 4
  have hr_pos : 0 < r := by dsimp [r]; split_ifs <;> omega
  have hmod4 : p % 4 = r % 4 := by dsimp [r]; split_ifs <;> omega
  have hpow5_eq : ∀ {b : ℕ}, Nat.Coprime b 5 → b ^ p ≡ b ^ r [MOD 5] := by
    intro b hb
    rw [Nat.ModEq, pow_mod_five_eq hb p, pow_mod_five_eq hb r, hmod4]
  have h5p : 1 + 5 ^ p ≡ 1 + 5 ^ r [MOD 5] := by
    have h1 : 5 ∣ 5 ^ p := dvd_pow_self 5 hp.ne'
    have h2 : 5 ∣ 5 ^ r := dvd_pow_self 5 hr_pos.ne'
    rw [Nat.ModEq]
    conv_lhs => rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h1]
    conv_rhs => rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h2]
  have hsp : sigmaProd p % 5 = sigmaProd r % 5 := by
    change sigmaProd p ≡ sigmaProd r [MOD 5]
    refine Nat.ModEq.mul (Nat.ModEq.mul (Nat.ModEq.mul (Nat.ModEq.mul (Nat.ModEq.mul ?_ ?_) h5p)
      (Nat.ModEq.add_left 1 (hpow5_eq (by decide))))
      (Nat.ModEq.add_left 1 (hpow5_eq (by decide))))
      (Nat.ModEq.add_left 1 (hpow5_eq (by decide)))
    · exact Nat.ModEq.sum fun j _ => hpow5_eq (Nat.Coprime.pow_left j (by decide))
    · exact Nat.ModEq.sum fun j _ => hpow5_eq (Nat.Coprime.pow_left j (by decide))
  rw [hsp] at hmod5
  rcases (by dsimp [r]; split_ifs <;> omega : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with
    hr | hr | hr | hr <;> rw [hr] at hmod5 <;> norm_num [sigmaProd] at hmod5

private lemma preperiod_Np : preperiod Np = 1 := by
  let S : Set ℕ := {m : ℕ | ∃ p : ℕ, 0 < p ∧ ∀ k : ℕ, m ≤ k →
    ArithmeticFunction.sigma (k + p) Np % Np = ArithmeticFunction.sigma k Np % Np}
  have h1S : 1 ∈ S := ⟨5760, by norm_num, fun k hk => sigma_Np_periodic k hk⟩
  have hle : preperiod Np ≤ 1 := Nat.sInf_le h1S
  have hne0 : preperiod Np ≠ 0 := by
    intro h0
    have h0S : 0 ∈ S := h0 ▸ Nat.sInf_mem ⟨1, h1S⟩
    rcases h0S with ⟨p, hp, hfor⟩
    have hz := hfor 0 le_rfl
    rw [zero_add] at hz
    exact sigma_Np_zero_ne p hp hz
  omega

private lemma nth_prime_of_count {p i : ℕ} (hp : Nat.Prime p)
    (hc : ((Finset.range p).filter Nat.Prime).card = i) : Nat.nth Nat.Prime i = p := by
  rw [← hc, ← Nat.count_eq_card_filter_range]
  exact Nat.nth_count hp

private lemma primorialFirst_7 : primorialFirst 7 = 510510 := by
  have hp0 : Nat.nth Nat.Prime 0 = 2 := nth_prime_of_count (by decide) (by decide)
  have hp1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_of_count (by decide) (by decide)
  have hp2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_of_count (by decide) (by decide)
  have hp3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_of_count (by decide) (by decide)
  have hp4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_of_count (by decide) (by decide)
  have hp5 : Nat.nth Nat.Prime 5 = 13 := nth_prime_of_count (by decide) (by decide)
  have hp6 : Nat.nth Nat.Prime 6 = 17 := nth_prime_of_count (by decide) (by decide)
  simp only [primorialFirst, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
    hp0, hp1, hp2, hp3, hp4, hp5, hp6]
  norm_num

theorem disproof : ¬ (type_of% @OMA.S_oeis_a328934.main) := by
  intro hmain
  have h8 := hmain 8 (by norm_num)
  have hmem : Np ∈ {N : ℕ | 1 ≤ N ∧ preperiod N = 1 ∧ maxExp N = 8} :=
    ⟨by norm_num [Np], preperiod_Np, maxExp_Np⟩
  have hle : 2 ^ (8 - 1) * primorialFirst (8 - 1) ≤ Np := h8.2 hmem
  norm_num [primorialFirst_7, Np] at hle

end OMA.OeisA328934Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328934.main) := OMA.OeisA328934Proof.disproof
