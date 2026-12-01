import OMAStatements.S_mo_413105

namespace OMA.P_mo_413105

private lemma eq_pow_of_primeFactors_eq_singleton {n p : ℕ} (hn : 1 < n)
    (h : n.primeFactors = {p}) : ∃ k : ℕ, 1 ≤ k ∧ n = p ^ k := by
  have hn0 : n ≠ 0 := by omega
  have hprod : n = p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    unfold Finsupp.prod
    rw [Nat.support_factorization, h, Finset.prod_singleton]
  refine ⟨n.factorization p, ?_, hprod⟩
  by_contra hk
  have hk0 : n.factorization p = 0 := by omega
  rw [hk0, pow_zero] at hprod
  omega

private lemma three_pow_mod_four (b : ℕ) : 3 ^ b % 4 = if b % 2 = 0 then 1 else 3 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h, Nat.add_mod]

private lemma three_pow_mod_eight (a : ℕ) : 3 ^ a % 8 = 1 ∨ 3 ^ a % 8 = 3 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> simp [h]

private lemma primeFactors_pow_singleton {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    (p ^ k).primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton, ne_eq, pow_eq_zero_iff', hp.ne_zero,
    false_and, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hq, hqp⟩
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
  · intro h
    rw [h]
    exact ⟨hp, dvd_pow_self p (Nat.ne_of_gt hk)⟩

end OMA.P_mo_413105

open OMA.P_mo_413105 in
theorem OMA.solution : type_of% @OMA.S_mo_413105.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn1, hn2, hn3⟩
      obtain ⟨a, ha1, rfl⟩ := eq_pow_of_primeFactors_eq_singleton hn1 hn2
      obtain ⟨b, hb1, hb⟩ := eq_pow_of_primeFactors_eq_singleton (by omega) hn3
      rcases eq_or_lt_of_le ha1 with rfl | ha2
      · left; norm_num
      · right
        have h4 : 4 ∣ 2 ^ a := by
          obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
          rw [pow_add]
          exact ⟨2 ^ a', by ring⟩
        have hmod : 3 ^ b % 4 = 1 := by
          have : 3 ^ b = 2 ^ a + 1 := hb.symm
          omega
        rw [three_pow_mod_four] at hmod
        have hb_even : b % 2 = 0 := by
          by_contra hne
          simp [hne] at hmod
        obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c := ⟨b / 2, by omega⟩
        have hc1 : 1 ≤ c := by omega
        have h3c : 1 ≤ 3 ^ c := Nat.one_le_pow c 3 (by norm_num)
        have hfac : (3 ^ c - 1) * (3 ^ c + 1) = 2 ^ a := by
          zify [h3c]
          have hzb : (3 ^ (2 * c) : ℤ) = (2 ^ a : ℤ) + 1 := by exact_mod_cast hb.symm
          rw [mul_comm 2 c, pow_mul] at hzb
          linarith
        have hdvd1 : (3 ^ c - 1) ∣ 2 ^ a := ⟨3 ^ c + 1, hfac.symm⟩
        have hdvd2 : (3 ^ c + 1) ∣ 2 ^ a := ⟨3 ^ c - 1, by rw [mul_comm, hfac]⟩
        obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd1
        obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
        have hij : 2 ^ j - 2 ^ i = 2 := by omega
        have hi_le : i ≤ 1 := by
          by_contra hi2
          have h4i : 4 ∣ 2 ^ i := by
            obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
            rw [pow_add]
            exact ⟨2 ^ i', by ring⟩
          have hj_gt : i < j := by
            by_contra hji
            have : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          have h4j : 4 ∣ 2 ^ j := by
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
            rw [pow_add]
            exact ⟨2 ^ j', by ring⟩
          omega
        have hc_le : 3 ^ c ≤ 3 := by
          have : 2 ^ i ≤ 2 := Nat.pow_le_pow_right (by norm_num) hi_le
          omega
        have hc_eq : c = 1 := by
          by_contra hc2
          have : 3 ^ 2 ≤ 3 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        subst hc_eq
        omega
    · rintro (rfl | rfl)
      · exact ⟨by norm_num, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors⟩
      · refine ⟨by norm_num, ?_, ?_⟩
        · rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
          exact primeFactors_pow_singleton Nat.prime_two (by norm_num)
        · rw [show (8 + 1 : ℕ) = 3 ^ 2 by norm_num]
          exact primeFactors_pow_singleton Nat.prime_three (by norm_num)
  · ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn1, hn3, hn2⟩
      obtain ⟨a, ha1, rfl⟩ := eq_pow_of_primeFactors_eq_singleton hn1 hn3
      obtain ⟨b, hb1, hb⟩ := eq_pow_of_primeFactors_eq_singleton (by omega) hn2
      have h3a : 3 ≤ 3 ^ a := by
        calc
          3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha1
      rcases (by omega : b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | hb3
      · omega
      · omega
      · have h8 : 8 ∣ 2 ^ b := by
          obtain ⟨b', rfl⟩ : ∃ b', b = b' + 3 := ⟨b - 3, by omega⟩
          rw [pow_add]
          exact ⟨2 ^ b', by ring⟩
        have hmod : 3 ^ a % 8 = 7 := by
          have : 2 ^ b = 3 ^ a + 1 := hb.symm
          omega
        rcases three_pow_mod_eight a with h | h <;> omega
    · rintro rfl
      refine ⟨by norm_num, Nat.prime_three.primeFactors, ?_⟩
      rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num]
      exact primeFactors_pow_singleton Nat.prime_two (by norm_num)
  · intro n hn
    rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
    have hn0 : n ≠ 0 := by omega
    have hn1 : n + 1 ≠ 0 := by omega
    simp only [Nat.prime_two, hn0, hn1, true_and, ne_eq, not_false_eq_true, and_true]
    omega
