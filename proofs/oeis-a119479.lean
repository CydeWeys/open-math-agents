import OMAStatements.S_oeis_a119479

open OMA.S_oeis_a119479 Polynomial

namespace OMA.P_oeis_a119479

/-! ### Section 1: Divisor-count and arithmetic helpers -/

private lemma card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp]
  simp

private lemma factorization_add_one_dvd_card_divisors {n p : ℕ} (hn : n ≠ 0) :
    n.factorization p + 1 ∣ n.divisors.card := by
  by_cases hp : p ∈ n.primeFactors
  · rw [Nat.card_divisors hn]
    exact Finset.dvd_prod_of_mem _ hp
  · have h0 : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    simp [h0]

private lemma odd_card_divisors_imp_isSquare {n : ℕ} (hn : n ≠ 0)
    (hodd : Odd n.divisors.card) : IsSquare n := by
  have heven : ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
    intro p hp
    have hdvd : n.factorization p + 1 ∣ n.divisors.card :=
      factorization_add_one_dvd_card_divisors hn
    obtain ⟨k, hk⟩ := hodd.of_dvd_nat hdvd
    exact ⟨k, by omega⟩
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  have h1 : ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2) * p ^ (n.factorization p / 2) =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add]
    obtain ⟨k, hk⟩ := heven p hp
    have : n.factorization p / 2 + n.factorization p / 2 = n.factorization p := by omega
    rw [this]
  rw [h1, ← Nat.support_factorization n]
  exact (Nat.prod_factorization_pow_eq_self hn).symm

private lemma prime_dvd_card_divisors_mul_sq {n p q : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hq : q.Prime) (hn : n.divisors.card = 6 * p) (hdvd : q ∣ n) (hndvd : ¬ q ^ 2 ∣ n) :
    ∃ X : ℕ, 0 < X ∧ ¬ q ∣ X ∧ n = q * X ^ 2 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    exact hp.ne_zero (by omega)
  obtain ⟨m, rfl⟩ := hdvd
  have hqm : ¬ q ∣ m := by
    intro h
    apply hndvd
    obtain ⟨t, rfl⟩ := h
    exact ⟨t, by ring⟩
  have hcop : q.Coprime m := hq.coprime_iff_not_dvd.mpr hqm
  have hm0 : m ≠ 0 := right_ne_zero_of_mul hn0
  rw [hcop.card_divisors_mul, hq.divisors, Finset.card_pair hq.ne_one.symm] at hn
  have hm_card : m.divisors.card = 3 * p := by omega
  have hm_odd : Odd m.divisors.card := by
    rw [hm_card]
    exact (by decide : Odd 3).mul hp_odd
  obtain ⟨X, hX⟩ := odd_card_divisors_imp_isSquare hm0 hm_odd
  refine ⟨X, ?_, ?_, by rw [hX, sq]⟩
  · by_contra hX0
    have : X = 0 := by omega
    rw [this, mul_zero] at hX
    exact hm0 hX
  · intro hqX
    apply hqm
    rw [hX]
    exact dvd_mul_of_dvd_left hqX X

private lemma primeFactors_card_le_primeFactorsList_card_divisors {n : ℕ} (hn : n ≠ 0) :
    n.primeFactors.card ≤ n.divisors.card.primeFactorsList.length := by
  rw [Nat.card_divisors hn]
  have hpos : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p + 1 := by
    intro p hp
    have h1 : 1 ≤ n.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
    omega
  have hgen : ∀ (S : Finset ℕ), (∀ p ∈ S, 2 ≤ n.factorization p + 1) →
      S.card ≤ (∏ p ∈ S, (n.factorization p + 1)).primeFactorsList.length := by
    intro S
    induction S using Finset.induction with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha]
      have ha2 : 2 ≤ n.factorization a + 1 := hs a (Finset.mem_insert_self a s)
      have hs_pos : ∏ x ∈ s, (n.factorization x + 1) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro x hx
        have := hs x (Finset.mem_insert_of_mem hx)
        omega
      have ha_ne : n.factorization a + 1 ≠ 0 := by omega
      have hlen_mul : ((n.factorization a + 1) * ∏ x ∈ s, (n.factorization x + 1)).primeFactorsList.length =
          (n.factorization a + 1).primeFactorsList.length +
            (∏ x ∈ s, (n.factorization x + 1)).primeFactorsList.length := by
        rw [(Nat.perm_primeFactorsList_mul ha_ne hs_pos).length_eq, List.length_append]
      rw [hlen_mul]
      have ha_len : 1 ≤ (n.factorization a + 1).primeFactorsList.length := by
        rcases List.eq_nil_or_concat (n.factorization a + 1).primeFactorsList with hnil | ⟨l, b, hcons⟩
        · have hprod := Nat.prod_primeFactorsList ha_ne
          rw [hnil, List.prod_nil] at hprod
          omega
        · rw [hcons, List.length_concat]; omega
      have ih' := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
      omega
  exact hgen n.primeFactors hpos

private lemma card_divisors_eq_prime {m p : ℕ} (hp : p.Prime) (hm : m.divisors.card = p) :
    ∃ r : ℕ, r.Prime ∧ m = r ^ (p - 1) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    exact hp.ne_zero hm.symm
  have hcard_le : m.primeFactors.card ≤ 1 := by
    have h := primeFactors_card_le_primeFactorsList_card_divisors hm0
    rw [hm, Nat.primeFactorsList_prime hp] at h
    simpa using h
  have hm1 : m ≠ 1 := by
    rintro rfl
    simp at hm
    exact hp.ne_one hm.symm
  obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd hm1
  have hr_mem : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrm, hm0⟩
  have hpf : m.primeFactors = {r} := by
    have hsub : {r} ⊆ m.primeFactors := Finset.singleton_subset_iff.mpr hr_mem
    exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hcard_le)).symm
  have hm_eq : m = r ^ m.factorization r := by
    have := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton] at this
    exact this.symm
  rw [hm_eq, card_divisors_prime_pow hr] at hm
  refine ⟨r, hr, ?_⟩
  rw [hm_eq]
  congr 1
  omega

private lemma no_sq_between_consecutive (a b : ℕ) (hb : 0 < b) (h : a ^ 2 = b ^ 2 + 1) : False := by
  have h1 : b < a := by nlinarith
  have h2 : a < b + 1 := by nlinarith
  omega

private lemma sq_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    have : (k + k) ^ 2 = 4 * (k * k) := by ring
    omega
  · right
    have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    omega

private lemma sq_mod_three (n : ℕ) : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
  have hq : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  set d := n / 3
  have h3 : n = 3 * d + n % 3 := (Nat.div_add_mod n 3).symm
  rcases hq with h0 | h1 | h2
  · left
    have : n ^ 2 = 3 * (3 * d ^ 2) := by rw [h3, h0]; ring
    omega
  · right
    have : n ^ 2 = 3 * (3 * d ^ 2 + 2 * d) + 1 := by rw [h3, h1]; ring
    omega
  · right
    have : n ^ 2 = 3 * (3 * d ^ 2 + 4 * d + 1) + 1 := by rw [h3, h2]; ring
    omega

private lemma sq_mod_three_of_ndvd {n : ℕ} (h : ¬ 3 ∣ n) : n ^ 2 % 3 = 1 := by
  have hq : n % 3 = 1 ∨ n % 3 = 2 := by omega
  set d := n / 3
  have h3 : n = 3 * d + n % 3 := (Nat.div_add_mod n 3).symm
  rcases hq with h1 | h2
  · have : n ^ 2 = 3 * (3 * d ^ 2 + 2 * d) + 1 := by rw [h3, h1]; ring
    omega
  · have : n ^ 2 = 3 * (3 * d ^ 2 + 4 * d + 1) + 1 := by rw [h3, h2]; ring
    omega

private lemma odd_ge_five_sq_sub_one_has_odd_prime {B : ℕ} (hodd : Odd B) (hB : 5 ≤ B) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ B ^ 2 - 1 := by
  obtain ⟨t, rfl⟩ := hodd
  have hprod : (2 * t + 1) ^ 2 - 1 = 4 * (t * (t + 1)) := by
    zify [show 1 ≤ (2 * t + 1) ^ 2 by nlinarith]
    ring
  have ht : 2 ≤ t := by omega
  rcases Nat.even_or_odd t with ⟨k, hk⟩ | hodd_t
  · have ht_eq : t = 2 * k := by omega
    subst ht_eq
    have hodd_fac : Odd (2 * k + 1) := ⟨k, by ring⟩
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : 2 * k + 1 ≠ 1)
    have hq_odd : Odd q := hodd_fac.of_dvd_nat hqd
    refine ⟨q, hq, hq_odd, ?_⟩
    rw [hprod]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqd _) 4
  · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : t ≠ 1)
    have hq_odd : Odd q := hodd_t.of_dvd_nat hqd
    refine ⟨q, hq, hq_odd, ?_⟩
    rw [hprod]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hqd _) 4

/-! ### Section 2: Upper bound for Part 1 (`runs (2 * p) ≤ 3`, prime `p > 3`) -/

private lemma card_divisors_eq_two_mul_prime_of_mod4_eq_two {k p : ℕ}
    (hp : p.Prime) (hk : k.divisors.card = 2 * p) (hmod : k % 4 = 2) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ k = 2 * r ^ (p - 1) := by
  have h2dvd : 2 ∣ k := by omega
  obtain ⟨m, rfl⟩ := h2dvd
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    omega
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rw [Nat.odd_iff] at hm_odd; omega)
  rw [hcop.card_divisors_mul, Nat.prime_two.divisors, Finset.card_pair (by decide)] at hk
  have hm_card : m.divisors.card = p := by omega
  obtain ⟨r, hr, rfl⟩ := card_divisors_eq_prime hp hm_card
  have hr_odd : Odd r := by
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    have h2r : 2 ∣ r := even_iff_two_dvd.mp hnot
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have : 2 ∣ r ^ (p - 1) := dvd_pow h2r (by omega)
    rw [Nat.odd_iff] at hm_odd
    omega
  exact ⟨r, hr, hr_odd, rfl⟩

private lemma card_divisors_eq_two_mul_prime_of_four_dvd {k p : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (hk : k.divisors.card = 2 * p) (h4 : 4 ∣ k) :
    k = 2 ^ (2 * p - 1) ∨ ∃ q : ℕ, q.Prime ∧ Odd q ∧ k = 2 ^ (p - 1) * q := by
  have hk0 : k ≠ 0 := by
    rintro rfl; simp at hk; exact hp.ne_zero (by omega)
  set e := k.factorization 2 with he_def
  have hv2_ge : 2 ≤ e := by
    have : (2 ^ 2 : ℕ) ∣ k := by simpa using h4
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hk0).mp this
  have hdvd : e + 1 ∣ 2 * p := by
    rw [← hk]
    exact factorization_add_one_dvd_card_divisors hk0
  have hcases : e + 1 = p ∨ e + 1 = 2 * p := by
    by_cases hp_d : p ∣ e + 1
    · obtain ⟨t, ht⟩ := hp_d
      rw [ht] at hdvd
      have ht_dvd : t ∣ 2 := (mul_dvd_mul_iff_right hp.ne_zero).mp (by rwa [mul_comm])
      have ht_pos : 1 ≤ t := by
        rcases eq_or_ne t 0 with rfl | hne
        · simp at ht
        · omega
      have ht_le : t ≤ 2 := Nat.le_of_dvd (by decide) ht_dvd
      interval_cases t
      · left; omega
      · right; omega
    · have hcop : Nat.Coprime (e + 1) p :=
        (hp.coprime_iff_not_dvd.mpr hp_d).symm
      have h2 : e + 1 ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
      have := Nat.le_of_dvd (by decide) h2
      omega
  have hpow : 2 ^ e ∣ k := Nat.ordProj_dvd k 2
  obtain ⟨m, hm⟩ := hpow
  have hm_odd : ¬ 2 ∣ m := by
    intro h2m
    have hpow1 : 2 ^ (e + 1) ∣ k := by
      rw [hm, pow_succ]
      exact mul_dvd_mul_left _ h2m
    have hle : e + 1 ≤ e := (Nat.prime_two.pow_dvd_iff_le_factorization hk0).mp hpow1
    omega
  have hcop : Nat.Coprime (2 ^ e) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd).pow_left _
  have hcard : (e + 1) * m.divisors.card = 2 * p := by
    rw [← hk, hm, hcop.card_divisors_mul, card_divisors_prime_pow Nat.prime_two]
  rcases hcases with h1 | h2
  · right
    have hm2 : m.divisors.card = 2 := by
      rw [h1] at hcard
      have := hp.pos
      nlinarith
    obtain ⟨q, hq, rfl⟩ := card_divisors_eq_prime Nat.prime_two hm2
    simp only [show 2 - 1 = 1 by rfl, pow_one] at hm hm_odd ⊢
    have hq_odd : Odd q := by
      rw [Nat.odd_iff]
      omega
    refine ⟨q, hq, hq_odd, ?_⟩
    rw [hm]
    congr 2
    omega
  · left
    have hm1 : m.divisors.card = 1 := by
      rw [h2] at hcard
      have := hp.pos
      nlinarith
    have hm_eq : m = 1 := (Nat.divisors_card_eq_one_iff m).mp hm1
    rw [hm, hm_eq, mul_one]
    congr 1
    omega

private lemma upper_part1_no_minus_two {p k x : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk_eq : p - 1 = 2 * k) (hk2 : 2 ≤ k)
    (hx1 : 1 ≤ x) (hx : x.divisors.card = 2 * p) (hx2 : (x + 2).divisors.card = 2 * p)
    (hmod : x % 4 = 0) : False := by
  have hmod2 : (x + 2) % 4 = 2 := by omega
  obtain ⟨r, hr, hr_odd, hr_eq⟩ := card_divisors_eq_two_mul_prime_of_mod4_eq_two hp hx2 hmod2
  have h4dvd : 4 ∣ x := by omega
  set a := r ^ k with ha_def
  have ha_odd : Odd a := hr_odd.pow
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    rw [Nat.odd_iff] at hr_odd
    omega
  have ha9 : 9 ≤ a := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ r ^ 2 := Nat.pow_le_pow_left hr3 2
      _ ≤ r ^ k := Nat.pow_le_pow_right (by omega) hk2
  have hsq_eq : r ^ (p - 1) = a ^ 2 := by
    rw [ha_def, hk_eq, mul_comm, pow_mul]
  have hx_eq : x = 2 * (a ^ 2 - 1) := by omega
  rcases card_divisors_eq_two_mul_prime_of_four_dvd hp hp3 hx h4dvd with hpow | ⟨q, hq, hq_odd, hq_eq⟩
  · have h2p : 2 * p - 1 = 4 * k + 1 := by omega
    rw [h2p, pow_succ'] at hpow
    have hsq : a ^ 2 = (2 ^ (2 * k)) ^ 2 + 1 := by
      have h1 : a ^ 2 - 1 = 2 ^ (4 * k) := by omega
      have h2 : 2 ^ (4 * k) = (2 ^ (2 * k)) ^ 2 := by
        rw [show 4 * k = 2 * k * 2 by ring, pow_mul]
      have h3 : 1 ≤ a ^ 2 := by nlinarith [ha9]
      omega
    exact no_sq_between_consecutive a (2 ^ (2 * k)) (by positivity) hsq
  · rw [hk_eq, show 2 * k = (2 * k - 1) + 1 by omega, pow_succ'] at hq_eq
    have hprod : (a - 1) * (a + 1) = 2 ^ (2 * k - 1) * q := by
      have h1 : a ^ 2 - 1 = 2 ^ (2 * k - 1) * q := by
        have : 2 * (a ^ 2 - 1) = 2 * (2 ^ (2 * k - 1) * q) := by linarith
        omega
      have h2 : (a - 1) * (a + 1) = a ^ 2 - 1 := by
        zify [show 1 ≤ a by omega, show 1 ≤ a ^ 2 by nlinarith [ha9]]; ring
      omega
    have hcases_a : a - 1 = 2 ^ (2 * k - 2) ∨ a + 1 = 2 ^ (2 * k - 2) := by
      have h2_a1 : 2 ∣ a - 1 := by rw [Nat.odd_iff] at ha_odd; omega
      have h2_a2 : 2 ∣ a + 1 := by rw [Nat.odd_iff] at ha_odd; omega
      obtain ⟨u, hu⟩ := h2_a1
      obtain ⟨v, hv⟩ := h2_a2
      have huv : u * v = 2 ^ (2 * k - 3) * q := by
        have h1 : 2 ^ (2 * k - 1) = 4 * 2 ^ (2 * k - 3) := by
          rw [show 2 * k - 1 = (2 * k - 3) + 2 by omega, pow_add]; ring
        have h2 : 4 * (u * v) = 4 * (2 ^ (2 * k - 3) * q) := by
          calc 4 * (u * v) = (2 * u) * (2 * v) := by ring
            _ = (a - 1) * (a + 1) := by rw [← hu, ← hv]
            _ = 2 ^ (2 * k - 1) * q := hprod
            _ = 4 * (2 ^ (2 * k - 3) * q) := by rw [h1]; ring
        omega
      have hv_eq : v = u + 1 := by omega
      have hq_dvd : q ∣ u ∨ q ∣ v := hq.dvd_mul.mp ⟨2 ^ (2 * k - 3), by rw [huv, mul_comm]⟩
      have hpow_dvd : 2 ^ (2 * k - 3) ∣ u ∨ 2 ^ (2 * k - 3) ∣ v := by
        rcases Nat.even_or_odd u with ⟨w, hw⟩ | hu_odd
        · left
          have hv_odd : Odd v := ⟨w, by omega⟩
          have hcop_v : Nat.Coprime (2 ^ (2 * k - 3)) v :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.odd_iff] at hv_odd; omega)).pow_left _
          exact hcop_v.dvd_of_dvd_mul_right ⟨q, huv⟩
        · right
          have hcop_u : Nat.Coprime (2 ^ (2 * k - 3)) u :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.odd_iff] at hu_odd; omega)).pow_left _
          exact hcop_u.dvd_of_dvd_mul_left ⟨q, huv⟩
      have hu4 : 4 ≤ u := by omega
      have hv5 : 5 ≤ v := by omega
      have hpos_rhs : 0 < 2 ^ (2 * k - 3) * q := mul_pos (by positivity) hq.pos
      rcases hq_dvd with hqu | hqv <;> rcases hpow_dvd with hpu | hpv
      · have hd : 2 ^ (2 * k - 3) * q ∣ u := by
          have hcop2q : Nat.Coprime (2 ^ (2 * k - 3)) q :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.odd_iff] at hq_odd; omega)).pow_left _
          exact hcop2q.mul_dvd_of_dvd_of_dvd hpu hqu
        have hle : 2 ^ (2 * k - 3) * q ≤ u := Nat.le_of_dvd (by omega) hd
        have : u * v ≤ u * 1 := by omega
        nlinarith [hu4, hv5, this]
      · right
        have hvu : v = 2 ^ (2 * k - 3) := by
          obtain ⟨t, ht⟩ := hpv
          obtain ⟨s, hs⟩ := hqu
          have hst : s * t = 1 := by
            have hmul : (2 ^ (2 * k - 3) * q) * (s * t) = (2 ^ (2 * k - 3) * q) * 1 := by
              calc (2 ^ (2 * k - 3) * q) * (s * t) = (q * s) * (2 ^ (2 * k - 3) * t) := by ring
                _ = u * v := by rw [← hs, ← ht]
                _ = (2 ^ (2 * k - 3) * q) * 1 := by rw [huv, mul_one]
            exact Nat.eq_of_mul_eq_mul_left hpos_rhs hmul
          have ht1 : t = 1 := Nat.eq_one_of_mul_eq_one_left hst
          rw [ht, ht1, mul_one]
        rw [hv, hvu, ← pow_succ']
        congr 1; omega
      · left
        have hu_eq : u = 2 ^ (2 * k - 3) := by
          obtain ⟨t, ht⟩ := hpu
          obtain ⟨s, hs⟩ := hqv
          have hst : t * s = 1 := by
            have hmul : (2 ^ (2 * k - 3) * q) * (t * s) = (2 ^ (2 * k - 3) * q) * 1 := by
              calc (2 ^ (2 * k - 3) * q) * (t * s) = (2 ^ (2 * k - 3) * t) * (q * s) := by ring
                _ = u * v := by rw [← ht, ← hs]
                _ = (2 ^ (2 * k - 3) * q) * 1 := by rw [huv, mul_one]
            exact Nat.eq_of_mul_eq_mul_left hpos_rhs hmul
          have ht1 : t = 1 := Nat.eq_one_of_mul_eq_one_right hst
          rw [ht, ht1, mul_one]
        rw [hu, hu_eq, ← pow_succ']
        congr 1; omega
      · have hd : 2 ^ (2 * k - 3) * q ∣ v := by
          have hcop2q : Nat.Coprime (2 ^ (2 * k - 3)) q :=
            (Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.odd_iff] at hq_odd; omega)).pow_left _
          exact hcop2q.mul_dvd_of_dvd_of_dvd hpv hqv
        have hle : 2 ^ (2 * k - 3) * q ≤ v := Nat.le_of_dvd (by omega) hd
        have : u * v ≤ 1 * v := by omega
        nlinarith [hu4, hv5, this]
    rcases hcases_a with hsub | hadd
    · rcases Nat.even_or_odd k with ⟨j, hj⟩ | hk_odd
      · have hkj : k = 2 * j := by omega
        have hsq : (r ^ j) ^ 2 = (2 ^ (k - 1)) ^ 2 + 1 := by
          have h1 : a = (r ^ j) ^ 2 := by rw [ha_def, hkj, mul_comm, pow_mul]
          have h2 : 2 ^ (2 * k - 2) = (2 ^ (k - 1)) ^ 2 := by
            rw [show 2 * k - 2 = (k - 1) * 2 by omega, pow_mul]
          omega
        exact no_sq_between_consecutive (r ^ j) (2 ^ (k - 1)) (by positivity) hsq
      · set S := ∑ j ∈ Finset.range k, r ^ j
        have hgeom : (r - 1) * S = r ^ k - 1 := by
          have hr1 : 1 ≤ r := by omega
          have hrk1 : 1 ≤ r ^ k := Nat.one_le_pow k r (by omega)
          zify [hr1, hrk1]
          have := geom_sum_mul (r : ℤ) k
          simp only [S, Nat.cast_sum, Nat.cast_pow]
          linarith
        have hS_dvd : S ∣ 2 ^ (2 * k - 2) := ⟨r - 1, by rw [mul_comm S, hgeom, ← ha_def, hsub]⟩
        have hS_odd : Odd S := by
          have hmod2 : S % 2 = (∑ j ∈ Finset.range k, 1) % 2 := by
            rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Nat.odd_iff.mp (hr_odd.pow (n := j))]
          rw [Nat.odd_iff, hmod2, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
          exact Nat.odd_iff.mp hk_odd
        have hS_gt1 : 1 < S := by
          have hk3 : 3 ≤ k := by rw [Nat.odd_iff] at hk_odd; omega
          have h0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
          have h1 : 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
          have hle : r ^ 0 + r ^ 1 ≤ S := by
            have hsub2 : ({0, 1} : Finset ℕ) ⊆ Finset.range k := by
              intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
            calc r ^ 0 + r ^ 1 = ∑ j ∈ ({0, 1} : Finset ℕ), r ^ j := by simp
              _ ≤ S := Finset.sum_le_sum_of_subset hsub2
          simp only [pow_zero, pow_one] at hle
          omega
        obtain ⟨s, hs, hsS⟩ := Nat.exists_prime_and_dvd (by omega : S ≠ 1)
        have hs_odd : Odd s := hS_odd.of_dvd_nat hsS
        have hs2 : s ∣ 2 := hs.dvd_of_dvd_pow (hsS.trans hS_dvd)
        have := Nat.le_of_dvd (by decide) hs2
        rw [Nat.odd_iff] at hs_odd
        have := hs.two_le
        omega
    · by_cases hk2_eq : k = 2
      · rw [hk2_eq] at hadd ha_def
        have : r ^ 2 = 3 := by omega
        nlinarith [hr3, this]
      · have hk3 : 3 ≤ k := by omega
        have hfact : r ^ k = (2 ^ (k - 1) - 1) * (2 ^ (k - 1) + 1) := by
          have hpow2 : 2 ^ (2 * k - 2) = (2 ^ (k - 1)) ^ 2 := by
            rw [show 2 * k - 2 = (k - 1) * 2 by omega, pow_mul]
          have hge1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
          have hge2 : 1 ≤ (2 ^ (k - 1)) ^ 2 := Nat.one_le_pow 2 _ (by omega)
          have hmul : (2 ^ (k - 1) - 1) * (2 ^ (k - 1) + 1) = (2 ^ (k - 1)) ^ 2 - 1 := by
            zify [hge1, hge2]; ring
          omega
        have h1_gt : 1 < 2 ^ (k - 1) - 1 := by
          have : 4 ≤ 2 ^ (k - 1) := calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have h2_gt : 1 < 2 ^ (k - 1) + 1 := by omega
        obtain ⟨s₁, hs₁, hd₁⟩ := Nat.exists_prime_and_dvd (by omega : 2 ^ (k - 1) - 1 ≠ 1)
        obtain ⟨s₂, hs₂, hd₂⟩ := Nat.exists_prime_and_dvd (by omega : 2 ^ (k - 1) + 1 ≠ 1)
        have hr1 : s₁ = r :=
          (Nat.prime_dvd_prime_iff_eq hs₁ hr).mp
            (hs₁.dvd_of_dvd_pow (hd₁.trans ⟨2 ^ (k - 1) + 1, hfact⟩))
        have hr2 : s₂ = r :=
          (Nat.prime_dvd_prime_iff_eq hs₂ hr).mp
            (hs₂.dvd_of_dvd_pow (hd₂.trans ⟨2 ^ (k - 1) - 1, by rw [mul_comm, hfact]⟩))
        rw [hr1] at hd₁
        rw [hr2] at hd₂
        have hdiff : r ∣ 2 := by
          have hsum : (2 ^ (k - 1) - 1) + 2 = 2 ^ (k - 1) + 1 := by
            have : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by decide)
            omega
          exact (Nat.dvd_add_right hd₁).mp (hsum ▸ hd₂)
        have := Nat.le_of_dvd (by decide) hdiff
        omega

private lemma upper_part1 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ∀ L ∈ runs (2 * p), L ≤ 3 := by
  intro L hL
  by_contra hgt
  have h4 : 4 ≤ L := by omega
  obtain ⟨m, hm1, hm⟩ := hL
  have hterm : ∀ i < 4, (m + i).divisors.card = 2 * p := fun i hi => hm i (by omega)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk_eq⟩ : ∃ k, p - 1 = 2 * k := by
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨k, by omega⟩
  have hk2 : 2 ≤ k := by omega
  have no_plus_two : ∀ x, x.divisors.card = 2 * p → (x + 2).divisors.card = 2 * p →
      x % 4 = 2 → False := by
    intro x hx hx2 hmod
    obtain ⟨r, hr, hr_odd, rfl⟩ := card_divisors_eq_two_mul_prime_of_mod4_eq_two hp hx hmod
    have hsq : r ^ (p - 1) % 4 = 1 := by
      rw [hk_eq, pow_mul]
      obtain ⟨t, rfl⟩ := hr_odd
      have : (2 * t + 1) ^ 2 % 4 = 1 := by
        have : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
        omega
      rw [Nat.pow_mod, this]
      simp
    have hmod8 : (2 * r ^ (p - 1) + 2) % 8 = 4 := by omega
    have h4dvd : 4 ∣ 2 * r ^ (p - 1) + 2 := by omega
    have h8ndvd : ¬ 8 ∣ 2 * r ^ (p - 1) + 2 := by omega
    have hne0 : 2 * r ^ (p - 1) + 2 ≠ 0 := by omega
    have hv2 : (2 * r ^ (p - 1) + 2).factorization 2 = 2 := by
      have hge : 2 ≤ (2 * r ^ (p - 1) + 2).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hne0).mp (by simpa using h4dvd)
      have hlt : ¬ 3 ≤ (2 * r ^ (p - 1) + 2).factorization 2 := by
        intro h3
        exact h8ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hne0).mpr h3)
      omega
    have h3dvd : 3 ∣ 2 * p := by
      rw [← hx2, show (3 : ℕ) = (2 * r ^ (p - 1) + 2).factorization 2 + 1 by omega]
      exact factorization_add_one_dvd_card_divisors hne0
    rcases Nat.Prime.dvd_mul (by decide : Nat.Prime 3) |>.mp h3dvd with h32 | h3p
    · omega
    · have := (Nat.dvd_prime hp).mp h3p
      omega
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · exact upper_part1_no_minus_two hp hp3 hk_eq hk2 hm1 (hterm 0 (by omega)) (hterm 2 (by omega)) h0
  · exact no_plus_two (m + 1) (hterm 1 (by omega)) (by simpa [Nat.add_assoc] using hterm 3 (by omega)) (by omega)
  · exact no_plus_two m (hterm 0 (by omega)) (hterm 2 (by omega)) h2
  · exact upper_part1_no_minus_two hp hp3 hk_eq hk2 (by omega) (hterm 1 (by omega))
      (by simpa [Nat.add_assoc] using hterm 3 (by omega)) (by omega)

/-! ### Section 3: Upper bound for Part 2 (`runs (2 * p * q) ≤ 3`, distinct primes `p, q`, `4 < gcd (p - 1) (q - 1)`) -/

private lemma pow5_gt_self : ∀ n : ℕ, 2 ≤ n → n < 5 ^ (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; norm_num
    · have hm2 : 2 ≤ m := by omega
      have hih := ih hm2
      have h1 : 5 ^ (m + 1 - 1) = 5 * 5 ^ (m - 1) := by
        rw [Nat.add_sub_cancel]
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [pow_succ']
      omega

private lemma pow5_ge_two_mul : ∀ n : ℕ, 3 ≤ n → 2 * n ≤ 5 ^ (n - 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 2
    · subst hm; norm_num
    · have hm3 : 3 ≤ m := by omega
      have hih := ih hm3
      have h1 : 5 ^ (m + 1 - 1) = 5 * 5 ^ (m - 1) := by
        rw [Nat.add_sub_cancel]
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [pow_succ']
      omega

private lemma one_add_mul_pow_mod_sq (ℓ d : ℤ) (j : ℕ) :
    (1 + ℓ * d) ^ j ≡ 1 + (j : ℤ) * ℓ * d [ZMOD ℓ ^ 2] := by
  induction j with
  | zero => simp [Int.ModEq]
  | succ m ihm =>
    conv_lhs => rw [pow_succ]
    refine (ihm.mul_right (1 + ℓ * d)).trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨-(m : ℤ) * d ^ 2, ?_⟩
    push_cast; ring

private lemma one_sub_mul_pow_mod_sq (ℓ d : ℤ) (j : ℕ) :
    (1 - ℓ * d) ^ j ≡ 1 - (j : ℤ) * ℓ * d [ZMOD ℓ ^ 2] := by
  have h := one_add_mul_pow_mod_sq ℓ (-d) j
  simpa [sub_eq_add_neg, mul_neg] using h

private lemma alt_sum_odd {ℓ : ℕ} (hℓ : Odd ℓ) :
    ∑ j ∈ Finset.range ℓ, (-1 : ℤ) ^ j = 1 := by
  obtain ⟨u, rfl⟩ := hℓ
  induction u with
  | zero => simp
  | succ m ihm =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ihm]
    have h1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h2 : (-1 : ℤ) ^ (2 * m + 2) = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul]; norm_num
    linarith

private lemma three_odd_primes_dvd_pow_sub_one {A g : ℕ}
    (hA_odd : Odd A) (hA5 : 5 ≤ A) (hg_even : Even g) (hg6 : 6 ≤ g) :
    ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
      Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
      p₁ ∣ A ^ g - 1 ∧ p₂ ∣ A ^ g - 1 ∧ p₃ ∣ A ^ g - 1 := by
  by_cases h8 : 8 ∣ g
  · obtain ⟨t, rfl⟩ := h8
    have ht : 1 ≤ t := by omega
    set B := A ^ t
    have hB_odd : Odd B := hA_odd.pow
    have hB5 : 5 ≤ B := le_trans hA5 (Nat.le_self_pow (by omega) A)
    have hpow : A ^ (8 * t) = B ^ 8 := by rw [mul_comm, pow_mul]
    rw [hpow]
    obtain ⟨p₁, hp₁, hp₁_odd, hd₁⟩ := odd_ge_five_sq_sub_one_has_odd_prime hB_odd hB5
    -- B^2 + 1 = 2 * u2 with u2 odd >= 13
    have hB2_mod : (B ^ 2 + 1) % 4 = 2 := by
      obtain ⟨u, hu⟩ := hB_odd
      have : B ^ 2 + 1 = 4 * (u ^ 2 + u) + 2 := by rw [hu]; ring
      omega
    set u₂ := (B ^ 2 + 1) / 2
    have hu₂_eq : B ^ 2 + 1 = 2 * u₂ := by omega
    have hu₂_odd : Odd u₂ := by rw [Nat.odd_iff]; omega
    have hu₂_gt1 : 1 < u₂ := by nlinarith [hB5, hu₂_eq]
    obtain ⟨p₂, hp₂, hdu₂⟩ := Nat.exists_prime_and_dvd (by omega : u₂ ≠ 1)
    have hp₂_odd : Odd p₂ := hu₂_odd.of_dvd_nat hdu₂
    have hd₂ : p₂ ∣ B ^ 2 + 1 := hdu₂.trans ⟨2, by linarith⟩
    -- B^4 + 1 = 2 * u4 with u4 odd >= 313
    have hB4_mod : (B ^ 4 + 1) % 4 = 2 := by
      obtain ⟨u, hu⟩ := hB_odd.pow (n := 2)
      have : B ^ 4 + 1 = 4 * (u ^ 2 + u) + 2 := by
        calc B ^ 4 + 1 = (B ^ 2) ^ 2 + 1 := by ring
          _ = (2 * u + 1) ^ 2 + 1 := by rw [hu]
          _ = 4 * (u ^ 2 + u) + 2 := by ring
      omega
    set u₄ := (B ^ 4 + 1) / 2
    have hu₄_eq : B ^ 4 + 1 = 2 * u₄ := by omega
    have hu₄_odd : Odd u₄ := by rw [Nat.odd_iff]; omega
    have hB2_ge : 25 ≤ B ^ 2 := by nlinarith [hB5]
    have hB4_ge : 625 ≤ B ^ 4 := by nlinarith [hB2_ge]
    have hu₄_gt1 : 1 < u₄ := by omega
    obtain ⟨p₃, hp₃, hdu₄⟩ := Nat.exists_prime_and_dvd (by omega : u₄ ≠ 1)
    have hp₃_odd : Odd p₃ := hu₄_odd.of_dvd_nat hdu₄
    have hd₃ : p₃ ∣ B ^ 4 + 1 := hdu₄.trans ⟨2, by linarith⟩
    have hfac4 : B ^ 4 - 1 = (B ^ 2 - 1) * (B ^ 2 + 1) := by
      zify [show 1 ≤ B ^ 2 by omega, show 1 ≤ B ^ 4 by omega]; ring
    have hfac8 : B ^ 8 - 1 = (B ^ 4 - 1) * (B ^ 4 + 1) := by
      have hB8_ge : 1 ≤ B ^ 8 := Nat.one_le_pow 8 B (by omega)
      zify [show 1 ≤ B ^ 4 by omega, hB8_ge]; ring
    have hd1_4 : p₁ ∣ B ^ 4 - 1 := hd₁.trans ⟨B ^ 2 + 1, hfac4⟩
    have hd2_4 : p₂ ∣ B ^ 4 - 1 := hd₂.trans ⟨B ^ 2 - 1, by rw [mul_comm, hfac4]⟩
    have hne12 : p₁ ≠ p₂ := by
      rintro rfl
      have hsum : (B ^ 2 - 1) + 2 = B ^ 2 + 1 := by omega
      have h2 := (Nat.dvd_add_right hd₁).mp (hsum ▸ hd₂)
      have := Nat.le_of_dvd (by decide) h2
      have := hp₁.two_le
      rw [Nat.odd_iff] at hp₁_odd; omega
    have hne13 : p₁ ≠ p₃ := by
      rintro rfl
      have hsum : (B ^ 4 - 1) + 2 = B ^ 4 + 1 := by omega
      have h2 := (Nat.dvd_add_right hd1_4).mp (hsum ▸ hd₃)
      have := Nat.le_of_dvd (by decide) h2
      have := hp₁.two_le
      rw [Nat.odd_iff] at hp₁_odd; omega
    have hne23 : p₂ ≠ p₃ := by
      rintro rfl
      have hsum : (B ^ 4 - 1) + 2 = B ^ 4 + 1 := by omega
      have h2 := (Nat.dvd_add_right hd2_4).mp (hsum ▸ hd₃)
      have := Nat.le_of_dvd (by decide) h2
      have := hp₂.two_le
      rw [Nat.odd_iff] at hp₂_odd; omega
    exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp₁_odd, hp₂_odd, hp₃_odd, hne12, hne13, hne23,
      hd1_4.trans ⟨B ^ 4 + 1, hfac8⟩,
      hd2_4.trans ⟨B ^ 4 + 1, hfac8⟩,
      hd₃.trans ⟨B ^ 4 - 1, by rw [mul_comm, hfac8]⟩⟩
  · -- g even, >= 6, not divisible by 8 => g has an odd prime factor l
    obtain ⟨h, rfl⟩ := hg_even
    have hh3 : 3 ≤ h := by omega
    have h4nh : ¬ 4 ∣ h := by omega
    obtain ⟨ℓ, hℓ, hℓ_odd, hℓh⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ℓ ∣ h := by
      rcases Nat.even_or_odd h with ⟨k, rfl⟩ | h_odd
      · have hk_odd : Odd k := by rw [Nat.odd_iff]; omega
        have hk3 : 3 ≤ k := by rw [Nat.odd_iff] at hk_odd; omega
        obtain ⟨ℓ, hℓ, hℓk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
        exact ⟨ℓ, hℓ, hk_odd.of_dvd_nat hℓk, hℓk.trans ⟨2, by ring⟩⟩
      · obtain ⟨ℓ, hℓ, hℓh⟩ := Nat.exists_prime_and_dvd (by omega : h ≠ 1)
        exact ⟨ℓ, hℓ, h_odd.of_dvd_nat hℓh, hℓh⟩
    obtain ⟨t, rfl⟩ := hℓh
    have ht : 1 ≤ t := by
      rcases eq_or_ne t 0 with rfl | hne
      · simp at hh3
      · omega
    have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; rw [Nat.odd_iff] at hℓ_odd; omega
    set B := A ^ t
    have hB_odd : Odd B := hA_odd.pow
    have hB5 : 5 ≤ B := le_trans hA5 (Nat.le_self_pow (by omega) A)
    have hpow : A ^ (ℓ * t + ℓ * t) = B ^ (2 * ℓ) := by
      rw [show ℓ * t + ℓ * t = t * (2 * ℓ) by ring, pow_mul]
    rw [hpow]
    obtain ⟨p₁, hp₁, hp₁_odd, hd₁⟩ := odd_ge_five_sq_sub_one_has_odd_prime hB_odd hB5
    set F₂ := ∑ j ∈ Finset.range ℓ, B ^ j
    have hF₂_mul : (B - 1) * F₂ = B ^ ℓ - 1 := by
      have hB1 : 1 ≤ B := by omega
      have hBl1 : 1 ≤ B ^ ℓ := Nat.one_le_pow ℓ B (by omega)
      zify [hB1, hBl1]
      have := geom_sum_mul (B : ℤ) ℓ
      simp only [F₂, Nat.cast_sum, Nat.cast_pow]
      linarith
    have hF₂_odd : Odd F₂ := by
      have hmod2 : F₂ % 2 = (∑ j ∈ Finset.range ℓ, 1) % 2 := by
        rw [Finset.sum_nat_mod, Finset.sum_nat_mod]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Nat.odd_iff.mp (hB_odd.pow (n := j))]
      rw [Nat.odd_iff, hmod2, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      exact Nat.odd_iff.mp hℓ_odd
    have hF₃_dvd_raw : B + 1 ∣ B ^ ℓ + 1 := by
      have := hℓ_odd.nat_add_dvd_pow_add_pow B 1
      simpa using this
    set F₃ := (B ^ ℓ + 1) / (B + 1)
    have hF₃_mul : (B + 1) * F₃ = B ^ ℓ + 1 := Nat.mul_div_cancel' hF₃_dvd_raw
    have hF₃_int : (F₃ : ℤ) = ∑ j ∈ Finset.range ℓ, (-(B : ℤ)) ^ j := by
      have h1 : (-(B : ℤ) - 1) * (∑ j ∈ Finset.range ℓ, (-(B : ℤ)) ^ j) = (-(B : ℤ)) ^ ℓ - 1 := by
        have := geom_sum_mul (-(B : ℤ)) ℓ
        linarith
      have hneg : (-(B : ℤ)) ^ ℓ = -((B : ℤ) ^ ℓ) := hℓ_odd.neg_pow (B : ℤ)
      rw [hneg] at h1
      have h2 : ((B : ℤ) + 1) * (F₃ : ℤ) = (B : ℤ) ^ ℓ + 1 := by exact_mod_cast hF₃_mul
      have hB1_ne : ((B : ℤ) + 1) ≠ 0 := by omega
      nlinarith [h1, h2, hB1_ne]
    have hF₃_odd : Odd F₃ := by
      have hmod2 : (F₃ : ℤ) % 2 = 1 := by
        rw [hF₃_int]
        have : (∑ j ∈ Finset.range ℓ, (-(B : ℤ)) ^ j) ≡ ∑ j ∈ Finset.range ℓ, (1 : ℤ) [ZMOD 2] := by
          have hstep : ∀ j ∈ Finset.range ℓ, (-(B : ℤ)) ^ j ≡ (1 : ℤ) [ZMOD 2] := by
            intro j _
            have hB1 : -(B : ℤ) ≡ 1 [ZMOD 2] := by
              obtain ⟨u, hu⟩ := hB_odd
              rw [Int.modEq_iff_dvd]
              refine ⟨u + 1, ?_⟩
              have huz : (B : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
              linarith
            simpa using hB1.pow j
          exact Int.ModEq.sum hstep
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
        have hℓm : (ℓ : ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hℓ_odd
        rw [Int.ModEq] at this
        omega
      rw [Nat.odd_iff]
      omega
    have hF₂_gt : ℓ < F₂ := by
      have hmem : ℓ - 1 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
      have hle : B ^ (ℓ - 1) ≤ F₂ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      have h5 : 5 ^ (ℓ - 1) ≤ B ^ (ℓ - 1) := Nat.pow_le_pow_left hB5 _
      have := pow5_gt_self ℓ (by omega)
      omega
    have hF₃_gt : ℓ < F₃ := by
      have hmul_gt : (B + 1) * ℓ < B ^ ℓ + 1 := by
        have h5 : 5 ^ (ℓ - 1) ≤ B ^ (ℓ - 1) := Nat.pow_le_pow_left hB5 _
        have h5_2 : 2 * ℓ ≤ 5 ^ (ℓ - 1) := pow5_ge_two_mul ℓ hℓ3
        have hBl : B ^ ℓ = B * B ^ (ℓ - 1) := by
          conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega]
          rw [pow_succ']
        have h1 : (B + 1) * ℓ < B * (2 * ℓ) := by nlinarith [hB5, hℓ3]
        have h2 : B * (2 * ℓ) ≤ B * B ^ (ℓ - 1) := Nat.mul_le_mul_left B (le_trans h5_2 h5)
        omega
      nlinarith [hF₃_mul, hmul_gt]
    -- Key congruences mod l^2 when l | B - 1 or l | B + 1
    have htri : (ℓ : ℤ) ∣ ∑ j ∈ Finset.range ℓ, (j : ℤ) := by
      have hnat : 2 * (∑ j ∈ Finset.range ℓ, j) = ℓ * (ℓ - 1) := by
        have := Finset.sum_range_id_mul_two ℓ
        linarith
      obtain ⟨u, hu⟩ := hℓ_odd
      have hsum : ∑ j ∈ Finset.range ℓ, j = ℓ * u := by
        have h1 : ℓ - 1 = 2 * u := by omega
        rw [h1] at hnat
        have : 2 * (∑ j ∈ Finset.range ℓ, j) = 2 * (ℓ * u) := by linarith
        omega
      refine ⟨(u : ℤ), ?_⟩
      rw [← Nat.cast_sum, hsum]
      push_cast; ring
    have hF₂_not_sq : ¬ ℓ ^ 2 ∣ F₂ := by
      intro hsq
      have hℓF₂ : ℓ ∣ F₂ := (dvd_pow_self ℓ (by decide : 2 ≠ 0)).trans hsq
      by_cases hB1 : ℓ ∣ B - 1
      · obtain ⟨d, hd⟩ := hB1
        have hB_eq : (B : ℤ) = 1 + (ℓ : ℤ) * (d : ℤ) := by
          have hBge : 1 ≤ B := by omega
          zify [hBge] at hd ⊢; linarith
        have hsum_mod : (F₂ : ℤ) ≡ ∑ j ∈ Finset.range ℓ, (1 + (j : ℤ) * (ℓ : ℤ) * (d : ℤ)) [ZMOD (ℓ : ℤ) ^ 2] := by
          simp only [F₂, Nat.cast_sum, Nat.cast_pow]
          refine Int.ModEq.sum fun j _ => ?_
          rw [hB_eq]
          exact one_add_mul_pow_mod_sq (ℓ : ℤ) (d : ℤ) j
        have hsum_eval : ∑ j ∈ Finset.range ℓ, (1 + (j : ℤ) * (ℓ : ℤ) * (d : ℤ)) =
            (ℓ : ℤ) + (∑ j ∈ Finset.range ℓ, (j : ℤ)) * ((ℓ : ℤ) * (d : ℤ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          congr 1
          simp_rw [mul_assoc, ← Finset.sum_mul]
        obtain ⟨c, hc⟩ := htri
        have hmod_l : (F₂ : ℤ) ≡ (ℓ : ℤ) [ZMOD (ℓ : ℤ) ^ 2] := by
          refine hsum_mod.trans ?_
          rw [hsum_eval, hc, Int.modEq_iff_dvd]
          refine ⟨-(c * (d : ℤ)), by ring⟩
        have h0 : (ℓ : ℤ) ^ 2 ∣ (F₂ : ℤ) := by exact_mod_cast hsq
        have hdiv_l : (ℓ : ℤ) ^ 2 ∣ (ℓ : ℤ) := by
          have hdiff := Int.modEq_iff_dvd.mp hmod_l
          have hsub_eq : (ℓ : ℤ) = (F₂ : ℤ) - ((F₂ : ℤ) - (ℓ : ℤ)) := by ring
          conv_rhs => rw [hsub_eq]
          exact dvd_sub h0 (by simpa [neg_sub] using dvd_neg.mpr hdiff)
        have hle : ℓ ^ 2 ≤ ℓ := Nat.le_of_dvd (by omega) (by exact_mod_cast hdiv_l)
        nlinarith [hℓ3, hle]
      · have hflt : B ^ ℓ ≡ B [MOD ℓ] := by
          have : Fact ℓ.Prime := ⟨hℓ⟩
          have := ZMod.pow_card (B : ZMod ℓ)
          rw [← ZMod.natCast_eq_natCast_iff]
          simpa using this
        have h1 : (B - 1) * F₂ ≡ B - 1 [MOD ℓ] := by
          rw [hF₂_mul]
          have hB1' : 1 ≤ B := by omega
          have hBl1' : 1 ≤ B ^ ℓ := Nat.one_le_pow ℓ B (by omega)
          have : ((B ^ ℓ - 1 : ℕ) : ℤ) ≡ ((B - 1 : ℕ) : ℤ) [ZMOD ℓ] := by
            rw [Int.natCast_sub hBl1', Int.natCast_sub hB1']
            exact (Int.natCast_modEq_iff.mpr hflt).sub_right 1
          exact Int.natCast_modEq_iff.mp this
        have h2 : (B - 1) * F₂ ≡ 0 [MOD ℓ] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hℓF₂ _)
        exact hB1 (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h2))
    have hF₃_not_sq : ¬ ℓ ^ 2 ∣ F₃ := by
      intro hsq
      have hℓF₃ : ℓ ∣ F₃ := (dvd_pow_self ℓ (by decide : 2 ≠ 0)).trans hsq
      by_cases hB1 : ℓ ∣ B + 1
      · obtain ⟨d, hd⟩ := hB1
        have hB_eq : -(B : ℤ) = 1 - (ℓ : ℤ) * (d : ℤ) := by
          zify at hd; linarith
        have hsum_mod : (F₃ : ℤ) ≡ ∑ j ∈ Finset.range ℓ, (1 - (j : ℤ) * (ℓ : ℤ) * (d : ℤ)) [ZMOD (ℓ : ℤ) ^ 2] := by
          rw [hF₃_int]
          refine Int.ModEq.sum fun j _ => ?_
          rw [hB_eq]
          exact one_sub_mul_pow_mod_sq (ℓ : ℤ) (d : ℤ) j
        have hsum_eval : ∑ j ∈ Finset.range ℓ, (1 - (j : ℤ) * (ℓ : ℤ) * (d : ℤ)) =
            (ℓ : ℤ) - (∑ j ∈ Finset.range ℓ, (j : ℤ)) * ((ℓ : ℤ) * (d : ℤ)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          congr 1
          simp_rw [mul_assoc, ← Finset.sum_mul]
        obtain ⟨c, hc⟩ := htri
        have hmod_l : (F₃ : ℤ) ≡ (ℓ : ℤ) [ZMOD (ℓ : ℤ) ^ 2] := by
          refine hsum_mod.trans ?_
          rw [hsum_eval, hc, Int.modEq_iff_dvd]
          refine ⟨c * (d : ℤ), by ring⟩
        have h0 : (ℓ : ℤ) ^ 2 ∣ (F₃ : ℤ) := by exact_mod_cast hsq
        have hdiv_l : (ℓ : ℤ) ^ 2 ∣ (ℓ : ℤ) := by
          have hdiff := Int.modEq_iff_dvd.mp hmod_l
          have hsub_eq : (ℓ : ℤ) = (F₃ : ℤ) - ((F₃ : ℤ) - (ℓ : ℤ)) := by ring
          conv_rhs => rw [hsub_eq]
          exact dvd_sub h0 (by simpa [neg_sub] using dvd_neg.mpr hdiff)
        have hle : ℓ ^ 2 ≤ ℓ := Nat.le_of_dvd (by omega) (by exact_mod_cast hdiv_l)
        nlinarith [hℓ3, hle]
      · have hflt : B ^ ℓ ≡ B [MOD ℓ] := by
          have : Fact ℓ.Prime := ⟨hℓ⟩
          have := ZMod.pow_card (B : ZMod ℓ)
          rw [← ZMod.natCast_eq_natCast_iff]
          simpa using this
        have h1 : (B + 1) * F₃ ≡ B + 1 [MOD ℓ] := by
          rw [hF₃_mul]
          exact hflt.add_right 1
        have h2 : (B + 1) * F₃ ≡ 0 [MOD ℓ] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hℓF₃ _)
        exact hB1 (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h2))
    -- Pick prime p2 | F2 with p2 != l (so p2 ∤ B^2 - 1), and prime p3 | F3 with p3 != l
    have hex_p₂ : ∃ p₂ : ℕ, p₂.Prime ∧ p₂ ≠ ℓ ∧ p₂ ∣ F₂ := by
      by_cases hℓF₂ : ℓ ∣ F₂
      · obtain ⟨u, hu⟩ := hℓF₂
        have hu1 : 1 < u := by
          by_contra hle; push Not at hle
          have h1 : ℓ * u ≤ ℓ * 1 := Nat.mul_le_mul_left ℓ hle
          rw [mul_one, ← hu] at h1; exact not_lt.mpr h1 hF₂_gt
        obtain ⟨p₂, hp₂, hdu⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
        have hne : p₂ ≠ ℓ := by
          rintro rfl
          apply hF₂_not_sq
          rw [hu, sq]
          exact mul_dvd_mul_left p₂ hdu
        exact ⟨p₂, hp₂, hne, hdu.trans ⟨ℓ, by rw [mul_comm, hu]⟩⟩
      · obtain ⟨p₂, hp₂, hdp⟩ := Nat.exists_prime_and_dvd (by omega : F₂ ≠ 1)
        refine ⟨p₂, hp₂, ?_, hdp⟩
        rintro rfl; exact hℓF₂ hdp
    have hex_p₃ : ∃ p₃ : ℕ, p₃.Prime ∧ p₃ ≠ ℓ ∧ p₃ ∣ F₃ := by
      by_cases hℓF₃ : ℓ ∣ F₃
      · obtain ⟨u, hu⟩ := hℓF₃
        have hu1 : 1 < u := by
          by_contra hle; push Not at hle
          have h1 : ℓ * u ≤ ℓ * 1 := Nat.mul_le_mul_left ℓ hle
          rw [mul_one, ← hu] at h1; exact not_lt.mpr h1 hF₃_gt
        obtain ⟨p₃, hp₃, hdu⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
        have hne : p₃ ≠ ℓ := by
          rintro rfl
          apply hF₃_not_sq
          rw [hu, sq]
          exact mul_dvd_mul_left p₃ hdu
        exact ⟨p₃, hp₃, hne, hdu.trans ⟨ℓ, by rw [mul_comm, hu]⟩⟩
      · obtain ⟨p₃, hp₃, hdp⟩ := Nat.exists_prime_and_dvd (by omega : F₃ ≠ 1)
        refine ⟨p₃, hp₃, ?_, hdp⟩
        rintro rfl; exact hℓF₃ hdp
    obtain ⟨p₂, hp₂, hp₂_ne_ℓ, hdp₂⟩ := hex_p₂
    obtain ⟨p₃, hp₃, hp₃_ne_ℓ, hdp₃⟩ := hex_p₃
    have hp₂_odd : Odd p₂ := hF₂_odd.of_dvd_nat hdp₂
    have hp₃_odd : Odd p₃ := hF₃_odd.of_dvd_nat hdp₃
    -- Show p2 ∤ B^2 - 1
    have hfacB : B ^ 2 - 1 = (B - 1) * (B + 1) := by
      have h1 : 1 ≤ B := by omega
      have h2 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B h1
      zify [h1, h2]; ring
    have hp₂_ndvd : ¬ p₂ ∣ B ^ 2 - 1 := by
      intro hd
      rw [hfacB] at hd
      rcases hp₂.dvd_mul.mp hd with hbm | hbp
      · -- p2 | B - 1 => F2 ≡ l (mod p2), so p2 | l
        have hB1 : B ≡ 1 [MOD p₂] := by
          have h1B : 1 ≤ B := by omega
          have hdz : (p₂ : ℤ) ∣ (B : ℤ) - 1 := by
            have h' : (p₂ : ℤ) ∣ ((B - 1 : ℕ) : ℤ) := by exact_mod_cast hbm
            rwa [Nat.cast_sub h1B, Nat.cast_one] at h'
          refine Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ?_)
          have heq : (1 : ℤ) - (B : ℤ) = -((B : ℤ) - 1) := by ring
          rw [Nat.cast_one, heq]; exact dvd_neg.mpr hdz
        have hF2m : F₂ ≡ ℓ [MOD p₂] := by
          have : F₂ ≡ ∑ j ∈ Finset.range ℓ, 1 [MOD p₂] :=
            Nat.ModEq.sum fun j _ => by simpa using hB1.pow j
          simpa using this
        have hp₂_ℓ : p₂ ∣ ℓ := Nat.modEq_zero_iff_dvd.mp (hF2m.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdp₂))
        exact hp₂_ne_ℓ ((Nat.prime_dvd_prime_iff_eq hp₂ hℓ).mp hp₂_ℓ)
      · -- p2 | B + 1 => B ≡ -1 (mod p2) => F2 ≡ 1 (mod p2), impossible
        have hB1 : (B : ℤ) ≡ -1 [ZMOD p₂] := by
          rw [Int.modEq_iff_dvd]
          have hdz : (p₂ : ℤ) ∣ (B : ℤ) + 1 := by exact_mod_cast hbp
          have heq : (-1 : ℤ) - (B : ℤ) = -((B : ℤ) + 1) := by ring
          rw [heq]; exact dvd_neg.mpr hdz
        have hF2m : (F₂ : ℤ) ≡ ∑ j ∈ Finset.range ℓ, (-1 : ℤ) ^ j [ZMOD p₂] := by
          simp only [F₂, Nat.cast_sum, Nat.cast_pow]
          exact Int.ModEq.sum fun j _ => hB1.pow j
        rw [alt_sum_odd hℓ_odd] at hF2m
        have h0 : (F₂ : ℤ) ≡ 0 [ZMOD p₂] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hdp₂)
        have h1 : (p₂ : ℤ) ∣ 1 := Int.modEq_zero_iff_dvd.mp (hF2m.symm.trans h0)
        have h1n : p₂ ∣ 1 := by exact_mod_cast h1
        have := Nat.le_of_dvd (by decide) h1n
        have := hp₂.two_le; omega
    -- Show p3 ∤ B^2 - 1
    have hp₃_ndvd : ¬ p₃ ∣ B ^ 2 - 1 := by
      intro hd
      rw [hfacB] at hd
      rcases hp₃.dvd_mul.mp hd with hbm | hbp
      · -- p3 | B - 1 => -B ≡ -1 (mod p3) => F3 ≡ 1 (mod p3)
        have hB1 : -(B : ℤ) ≡ -1 [ZMOD p₃] := by
          have h1B : 1 ≤ B := by omega
          rw [Int.modEq_iff_dvd]
          have hdz : (p₃ : ℤ) ∣ (B : ℤ) - 1 := by
            have h' : (p₃ : ℤ) ∣ ((B - 1 : ℕ) : ℤ) := by exact_mod_cast hbm
            rwa [Nat.cast_sub h1B, Nat.cast_one] at h'
          have heq : (-1 : ℤ) - -(B : ℤ) = (B : ℤ) - 1 := by ring
          rw [heq]; exact hdz
        have hF3m : (F₃ : ℤ) ≡ ∑ j ∈ Finset.range ℓ, (-1 : ℤ) ^ j [ZMOD p₃] := by
          rw [hF₃_int]
          exact Int.ModEq.sum fun j _ => hB1.pow j
        rw [alt_sum_odd hℓ_odd] at hF3m
        have h0 : (F₃ : ℤ) ≡ 0 [ZMOD p₃] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hdp₃)
        have h1 : (p₃ : ℤ) ∣ 1 := Int.modEq_zero_iff_dvd.mp (hF3m.symm.trans h0)
        have h1n : p₃ ∣ 1 := by exact_mod_cast h1
        have := Nat.le_of_dvd (by decide) h1n
        have := hp₃.two_le; omega
      · -- p3 | B + 1 => -B ≡ 1 (mod p3) => F3 ≡ l (mod p3) => p3 | l
        have hB1 : -(B : ℤ) ≡ 1 [ZMOD p₃] := by
          rw [Int.modEq_iff_dvd]
          have hdz : (p₃ : ℤ) ∣ (B : ℤ) + 1 := by exact_mod_cast hbp
          have heq : (1 : ℤ) - -(B : ℤ) = (B : ℤ) + 1 := by ring
          rw [heq]; exact hdz
        have hF3m : (F₃ : ℤ) ≡ (ℓ : ℤ) [ZMOD p₃] := by
          rw [hF₃_int]
          have := Int.ModEq.sum (s := Finset.range ℓ) fun j _ => by simpa using hB1.pow j
          simpa using this
        have h0 : (F₃ : ℤ) ≡ 0 [ZMOD p₃] := Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hdp₃)
        have hp₃_ℓ : p₃ ∣ ℓ := by
          exact_mod_cast Int.modEq_zero_iff_dvd.mp (hF3m.symm.trans h0)
        exact hp₃_ne_ℓ ((Nat.prime_dvd_prime_iff_eq hp₃ hℓ).mp hp₃_ℓ)
    have hne12 : p₁ ≠ p₂ := fun h => hp₂_ndvd (h ▸ hd₁)
    have hne13 : p₁ ≠ p₃ := fun h => hp₃_ndvd (h ▸ hd₁)
    have hne23 : p₂ ≠ p₃ := by
      rintro rfl
      have hm1 : p₂ ∣ B ^ ℓ - 1 := hdp₂.trans ⟨B - 1, hF₂_mul.symm.trans (mul_comm _ _)⟩
      have hp1 : p₂ ∣ B ^ ℓ + 1 := hdp₃.trans ⟨B + 1, hF₃_mul.symm.trans (mul_comm _ _)⟩
      have hBl1 : 1 ≤ B ^ ℓ := Nat.one_le_pow ℓ B (by omega)
      have hsum : (B ^ ℓ - 1) + 2 = B ^ ℓ + 1 := by omega
      have h2 := (Nat.dvd_add_right hm1).mp (hsum ▸ hp1)
      have := Nat.le_of_dvd (by decide) h2
      have := hp₂.two_le
      rw [Nat.odd_iff] at hp₂_odd; omega
    have hfac2l : B ^ (2 * ℓ) - 1 = (B ^ ℓ - 1) * (B ^ ℓ + 1) := by
      have h1 : B ^ (2 * ℓ) = (B ^ ℓ) ^ 2 := by rw [mul_comm, pow_mul]
      rw [h1]
      have hBl1 : 1 ≤ B ^ ℓ := Nat.one_le_pow ℓ B (by omega)
      have hBl2 : 1 ≤ (B ^ ℓ) ^ 2 := Nat.one_le_pow 2 _ hBl1
      zify [hBl1, hBl2]; ring
    have hd1_2l : p₁ ∣ B ^ (2 * ℓ) - 1 := by
      have hpow_eq : (B ^ 2) ^ ℓ = B ^ (2 * ℓ) := (pow_mul B 2 ℓ).symm
      rw [← hpow_eq]
      exact hd₁.trans (by simpa using Nat.sub_dvd_pow_sub_pow (B ^ 2) 1 ℓ)
    have hd2_2l : p₂ ∣ B ^ (2 * ℓ) - 1 :=
      (hdp₂.trans ⟨B - 1, hF₂_mul.symm.trans (mul_comm _ _)⟩).trans ⟨B ^ ℓ + 1, hfac2l⟩
    have hd3_2l : p₃ ∣ B ^ (2 * ℓ) - 1 :=
      (hdp₃.trans ⟨B + 1, hF₃_mul.symm.trans (mul_comm _ _)⟩).trans ⟨B ^ ℓ - 1, hfac2l.trans (mul_comm _ _)⟩
    exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp₁_odd, hp₂_odd, hp₃_odd, hne12, hne13, hne23,
      hd1_2l, hd2_2l, hd3_2l⟩

private lemma upper_part2 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hg4 : 4 < Nat.gcd (p - 1) (q - 1)) :
    ∀ L ∈ runs (2 * p * q), L ≤ 3 := by
  intro L hL
  by_contra hgt
  obtain ⟨m, hm1, hm⟩ := hL
  have hterm : ∀ i < 4, (m + i).divisors.card = 2 * p * q := fun i hi => hm i (by omega)
  set g := Nat.gcd (p - 1) (q - 1) with hg_def
  have hgp : g ∣ p - 1 := Nat.gcd_dvd_left _ _
  have hgq : g ∣ q - 1 := Nat.gcd_dvd_right _ _
  have hp5 : 5 ≤ p - 1 := le_trans (by omega) (Nat.le_of_dvd (by have := hp.two_le; omega) hgp)
  have hq5 : 5 ≤ q - 1 := le_trans (by omega) (Nat.le_of_dvd (by have := hq.two_le; omega) hgq)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have hg_even : Even g := by
    rw [even_iff_two_dvd]
    exact Nat.dvd_gcd (even_iff_two_dvd.mp (by obtain ⟨u, hu⟩ := hp_odd; exact ⟨u, by omega⟩))
      (even_iff_two_dvd.mp (by obtain ⟨u, hu⟩ := hq_odd; exact ⟨u, by omega⟩))
  have hg6 : 6 ≤ g := by obtain ⟨u, hu⟩ := hg_even; omega
  have h3ndvd : ¬ 3 ∣ 2 * p * q := by
    intro h3
    have h3p : Nat.Prime 3 := by decide
    rcases h3p.dvd_mul.mp h3 with h3_2p | h3q
    · rcases h3p.dvd_mul.mp h3_2p with h32 | h3p'
      · omega
      · have := (Nat.prime_dvd_prime_iff_eq h3p hp).mp h3p'; omega
    · have := (Nat.prime_dvd_prime_iff_eq h3p hq).mp h3q; omega
  -- Helper: k % 4 = 2 and tau(k) = 2*p*q => k = 2 * A^g with A odd >= 5
  have form_mod4_two : ∀ x, x.divisors.card = 2 * p * q → x % 4 = 2 →
      ∃ A : ℕ, Odd A ∧ 5 ≤ A ∧ x = 2 * A ^ g := by
    intro x hx hmod
    have h2dvd : 2 ∣ x := by omega
    obtain ⟨u, rfl⟩ := h2dvd
    have hu_odd : Odd u := by rw [Nat.odd_iff]; omega
    have hcop : Nat.Coprime 2 u :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.odd_iff] at hu_odd; omega)
    rw [hcop.card_divisors_mul, Nat.prime_two.divisors, Finset.card_pair (by decide)] at hx
    have hu_card : u.divisors.card = p * q := by linarith
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp only [Nat.divisors_zero, Finset.card_empty] at hu_card
      have : 0 < p * q := mul_pos hp.pos hq.pos
      omega
    have hg_dvd_fac : ∀ r ∈ u.primeFactors, g ∣ u.factorization r := by
      intro r hr
      have hdvd : u.factorization r + 1 ∣ p * q := by
        rw [← hu_card]; exact factorization_add_one_dvd_card_divisors hu0
      have hge2 : 2 ≤ u.factorization r + 1 := by
        have := Nat.one_le_iff_ne_zero.mpr
          (Finsupp.mem_support_iff.mp (Nat.support_factorization u ▸ hr))
        omega
      have hcases : u.factorization r + 1 = p ∨ u.factorization r + 1 = q ∨
          u.factorization r + 1 = p * q := by
        by_cases hp_d : p ∣ u.factorization r + 1
        · obtain ⟨t, ht⟩ := hp_d
          rw [ht] at hdvd
          have htq : t ∣ q := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
          rcases (Nat.dvd_prime hq).mp htq with rfl | rfl
          · left; omega
          · right; right; omega
        · have hcop_p : Nat.Coprime (u.factorization r + 1) p :=
            (hp.coprime_iff_not_dvd.mpr hp_d).symm
          have hdq : u.factorization r + 1 ∣ q := hcop_p.dvd_of_dvd_mul_left hdvd
          rcases (Nat.dvd_prime hq).mp hdq with h1 | h2
          · omega
          · right; left; exact h2
      rcases hcases with h1 | h2 | h3
      · rw [show u.factorization r = p - 1 by omega]; exact hgp
      · rw [show u.factorization r = q - 1 by omega]; exact hgq
      · have hfac_eq : u.factorization r = (p - 1) * q + (q - 1) := by
          have hp1 : 1 ≤ p := by omega
          have hq1 : 1 ≤ q := by omega
          have hpq1 : 1 ≤ p * q := mul_pos hp.pos hq.pos
          zify [hp1, hq1, hpq1] at h3 ⊢; ring_nf at *; linarith
        rw [hfac_eq]
        exact dvd_add (dvd_mul_of_dvd_left hgp q) hgq
    set A := ∏ r ∈ u.primeFactors, r ^ (u.factorization r / g)
    have hu_eq : u = A ^ g := by
      rw [show A ^ g = ∏ r ∈ u.primeFactors, (r ^ (u.factorization r / g)) ^ g from
        (Finset.prod_pow _ _ _).symm]
      have : ∏ r ∈ u.primeFactors, (r ^ (u.factorization r / g)) ^ g =
          ∏ r ∈ u.primeFactors, r ^ u.factorization r := by
        refine Finset.prod_congr rfl fun r hr => ?_
        rw [← pow_mul, Nat.div_mul_cancel (hg_dvd_fac r hr)]
      rw [this, ← Nat.support_factorization u]
      exact (Nat.prod_factorization_pow_eq_self hu0).symm
    have hA_odd : Odd A := by
      by_contra hnot
      rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hnot
      have h2u : 2 ∣ u := by rw [hu_eq]; exact dvd_pow hnot (by omega)
      rw [Nat.odd_iff] at hu_odd; omega
    have hA5 : 5 ≤ A := by
      by_contra hlt
      have hA_cases : A = 1 ∨ A = 3 := by rw [Nat.odd_iff] at hA_odd; omega
      rcases hA_cases with hA1 | hA3
      · rw [hA1, one_pow] at hu_eq
        rw [hu_eq] at hu_card
        simp at hu_card
        nlinarith [hp.two_le, hq.two_le]
      · rw [hA3] at hu_eq
        rw [hu_eq, card_divisors_prime_pow (by decide : Nat.Prime 3)] at hu_card
        have hg_le : g ≤ p - 1 := Nat.le_of_dvd (by omega) hgp
        have hg_lt : g + 1 ≤ p := by omega
        nlinarith [hp.two_le, hq.two_le, hu_card, hg_lt]
    exact ⟨A, hA_odd, hA5, by rw [hu_eq]⟩
  -- Helper: no x + 2
  have no_plus_two : ∀ x, x.divisors.card = 2 * p * q → (x + 2).divisors.card = 2 * p * q →
      x % 4 = 2 → False := by
    intro x hx hx2 hmod
    obtain ⟨A, hA_odd, _, rfl⟩ := form_mod4_two x hx hmod
    obtain ⟨h, hg_h⟩ := hg_even
    have hsq : A ^ g % 4 = 1 := by
      rw [hg_h, show h + h = 2 * h by ring, pow_mul]
      obtain ⟨t, rfl⟩ := hA_odd
      have : (2 * t + 1) ^ 2 % 4 = 1 := by
        have : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
        omega
      rw [Nat.pow_mod, this]; simp
    have hne0 : 2 * A ^ g + 2 ≠ 0 := by omega
    have hv2 : (2 * A ^ g + 2).factorization 2 = 2 := by
      have hge : 2 ≤ (2 * A ^ g + 2).factorization 2 :=
        (Nat.prime_two.pow_dvd_iff_le_factorization hne0).mp (by omega)
      have hlt : ¬ 3 ≤ (2 * A ^ g + 2).factorization 2 := by
        intro h3
        have : 8 ∣ 2 * A ^ g + 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization hne0).mpr h3
        omega
      omega
    have h3 : 3 ∣ 2 * p * q := by
      rw [← hx2, show (3 : ℕ) = (2 * A ^ g + 2).factorization 2 + 1 by omega]
      exact factorization_add_one_dvd_card_divisors hne0
    exact h3ndvd h3
  -- Helper: no x - 2
  have no_minus_two : ∀ x, 1 ≤ x → x.divisors.card = 2 * p * q → (x + 2).divisors.card = 2 * p * q →
      x % 4 = 0 → False := by
    intro x hx1 hx hx2 hmod
    obtain ⟨A, hA_odd, hA5, hA_eq⟩ := form_mod4_two (x + 2) hx2 (by omega)
    have hx_eq : x = 2 * (A ^ g - 1) := by omega
    obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hp₁_odd, hp₂_odd, hp₃_odd, h12, h13, h23, hd₁, hd₂, hd₃⟩ :=
      three_odd_primes_dvd_pow_sub_one hA_odd hA5 hg_even hg6
    have hx0 : x ≠ 0 := by omega
    have hsub : ({2, p₁, p₂, p₃} : Finset ℕ) ⊆ x.primeFactors := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hx0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp₁, by rw [hx_eq]; exact dvd_mul_of_dvd_right hd₁ 2, hx0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp₂, by rw [hx_eq]; exact dvd_mul_of_dvd_right hd₂ 2, hx0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp₃, by rw [hx_eq]; exact dvd_mul_of_dvd_right hd₃ 2, hx0⟩
    have h2ne1 : 2 ≠ p₁ := by rintro rfl; exact (by decide : ¬ Odd 2) hp₁_odd
    have h2ne2 : 2 ≠ p₂ := by rintro rfl; exact (by decide : ¬ Odd 2) hp₂_odd
    have h2ne3 : 2 ≠ p₃ := by rintro rfl; exact (by decide : ¬ Odd 2) hp₃_odd
    have hcard4 : ({2, p₁, p₂, p₃} : Finset ℕ).card = 4 := by
      simp [h2ne1, h2ne2, h2ne3, h12, h13, h23]
    have hle3 : x.primeFactors.card ≤ 3 := by
      have h := primeFactors_card_le_primeFactorsList_card_divisors hx0
      rw [hx] at h
      have hlen : (2 * p * q).primeFactorsList.length = 3 := by
        have h2p0 : 2 * p ≠ 0 := mul_ne_zero (by decide) hp.ne_zero
        rw [(Nat.perm_primeFactorsList_mul h2p0 hq.ne_zero).length_eq, List.length_append,
          (Nat.perm_primeFactorsList_mul (by decide : 2 ≠ 0) hp.ne_zero).length_eq, List.length_append,
          Nat.primeFactorsList_prime Nat.prime_two,
          Nat.primeFactorsList_prime hp,
          Nat.primeFactorsList_prime hq]
        simp
      omega
    have hge4 : 4 ≤ x.primeFactors.card := hcard4 ▸ Finset.card_le_card hsub
    omega
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · exact no_minus_two m hm1 (hterm 0 (by omega)) (hterm 2 (by omega)) h0
  · exact no_plus_two (m + 1) (hterm 1 (by omega))
      (by simpa [Nat.add_assoc] using hterm 3 (by omega)) (by omega)
  · exact no_plus_two m (hterm 0 (by omega)) (hterm 2 (by omega)) h2
  · exact no_minus_two (m + 1) (by omega) (hterm 1 (by omega))
      (by simpa [Nat.add_assoc] using hterm 3 (by omega)) (by omega)

/-! ### Section 4: Upper bound for Part 3 (`runs (6 * p) ≤ 5`, odd prime `p`) -/

private lemma pell_32_congruences :
    ∀ X Y : ℕ, 0 < X → 0 < Y → 3 * Y ^ 2 = 2 * X ^ 2 + 1 →
      ((X % 5 = 1 ∨ X % 5 = 4) ∧ (Y % 5 = 1 ∨ Y % 5 = 4)) ∧
      (((X % 27 = 1 ∨ X % 27 = 26) ∧ (Y % 9 = 1 ∨ Y % 9 = 8)) ∨
       ((X % 27 = 11 ∨ X % 27 = 16) ∧ Y % 9 = 0)) := by
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    intro Y hX hY heq
    by_cases hX1 : X = 1
    · subst hX1
      have hY1 : Y = 1 := by nlinarith
      subst hY1
      omega
    · have hX4 : 4 ≤ X := by
        by_contra hlt
        interval_cases X
        · omega
        · have hY2 : Y ^ 2 = 3 := by omega
          by_cases hY1 : Y ≤ 1 <;> nlinarith [hY2]
        · omega
      have h5X_gt : 6 * Y < 5 * X := by nlinarith
      have h5Y_gt : 4 * X < 5 * Y := by nlinarith
      have hY_lt : Y < X := by nlinarith
      set X' := 5 * X - 6 * Y
      set Y' := 5 * Y - 4 * X
      have hX'_pos : 0 < X' := by omega
      have hY'_pos : 0 < Y' := by omega
      have hX'_lt : X' < X := by omega
      have hrecX : X = 5 * X' + 6 * Y' := by omega
      have hrecY : Y = 4 * X' + 5 * Y' := by omega
      have heq' : 3 * Y' ^ 2 = 2 * X' ^ 2 + 1 := by
        zify [show 6 * Y ≤ 5 * X by omega, show 4 * X ≤ 5 * Y by omega] at heq ⊢
        nlinarith
      obtain ⟨⟨h5X', h5Y'⟩, h27'⟩ := ih X' hX'_lt Y' hX'_pos hY'_pos heq'
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · rcases h27' with ⟨hX27, hY9⟩ | ⟨hX27, hY9⟩
        · rcases hX27 with h1 | h26 <;> rcases hY9 with hy1 | hy8
          · right; omega
          · left; omega
          · left; omega
          · right; omega
        · left; omega

private lemma no_three_large_factors_dvd_six_prime {p a b c : ℕ}
    (hp : p.Prime) (ha : 5 ≤ a) (hb : 4 ≤ b) (hc : 2 ≤ c) (hdvd : a * b * c ∣ 6 * p) : False := by
  by_cases hp3 : p ≤ 3
  · have hle : a * b * c ≤ 6 * p := Nat.le_of_dvd (mul_pos (by decide) hp.pos) hdvd
    have h40 : 40 ≤ a * b * c := by
      have : 20 ≤ a * b := Nat.mul_le_mul ha hb
      exact le_trans (by norm_num : 40 ≤ 20 * 2) (Nat.mul_le_mul this hc)
    omega
  · have hp_ndvd6 : ¬ p ∣ 6 := by
      intro h
      have hle := Nat.le_of_dvd (by decide) h
      interval_cases p
      · exact absurd hp (by decide)
      · exact absurd h (by decide)
      · exact absurd hp (by decide)
    have hnot_both : ¬ (p ∣ a ∧ p ∣ b) := by
      rintro ⟨hpa, hpb⟩
      have hp2 : p * p ∣ 6 * p := (mul_dvd_mul hpa hpb).trans ((dvd_mul_right (a * b) c).trans hdvd)
      have : p ∣ 6 := (mul_dvd_mul_iff_right hp.ne_zero).mp hp2
      exact hp_ndvd6 this
    have step : ∀ x y : ℕ, 4 ≤ x → 4 ≤ y → ¬ p ∣ x → x * y * c ∣ 6 * p → False := by
      intro x y hx hy hpx hxyc
      have hcop : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hpx).symm
      have hx6 : x ∣ 6 := hcop.dvd_of_dvd_mul_right ((dvd_mul_right x _).trans (by rwa [mul_assoc] at hxyc))
      have hx_le : x ≤ 6 := Nat.le_of_dvd (by decide) hx6
      have hx_eq : x = 6 := by
        interval_cases x
        · norm_num at hx6
        · norm_num at hx6
        · rfl
      rw [hx_eq, mul_assoc] at hxyc
      have hyc_p : y * c ∣ p := (mul_dvd_mul_iff_left (by decide : 6 ≠ 0)).mp hxyc
      rcases (Nat.dvd_prime hp).mp hyc_p with h1 | heq
      · nlinarith
      · have hy_p : y ∣ p := ⟨c, heq.symm⟩
        rcases (Nat.dvd_prime hp).mp hy_p with h1 | rfl
        · omega
        · nlinarith
    by_cases hpa : p ∣ a
    · have hpb : ¬ p ∣ b := fun h => hnot_both ⟨hpa, h⟩
      exact step b a hb (by omega) hpb (by rw [mul_comm b a]; exact hdvd)
    · exact step a b (by omega) hb hpa hdvd

private lemma sq_sub_one_dvd27_of_pell {X : ℕ} (hX : 1 ≤ X)
    (hX27 : X % 27 = 1 ∨ X % 27 = 26 ∨ X % 27 = 11 ∨ X % 27 = 16)
    (h9 : (X ^ 2 - 1) % 9 = 0) : 27 ∣ X ^ 2 - 1 := by
  have hX2_ge1 : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX
  set q27 := X / 27
  have hX27_div : X = 27 * q27 + X % 27 := (Nat.div_add_mod X 27).symm
  rcases hX27 with h1 | h26 | h11 | h16
  · have : X ^ 2 - 1 = 27 * (27 * q27 ^ 2 + 2 * q27) := by
      zify [hX2_ge1]; rw [hX27_div, h1]; push_cast; ring
    omega
  · have : X ^ 2 - 1 = 27 * (27 * q27 ^ 2 + 52 * q27 + 25) := by
      zify [hX2_ge1]; rw [hX27_div, h26]; push_cast; ring
    omega
  · exfalso
    have : X ^ 2 - 1 = 9 * (81 * q27 ^ 2 + 66 * q27 + 13) + 3 := by
      zify [hX2_ge1]; rw [hX27_div, h11]; push_cast; ring
    omega
  · exfalso
    have : X ^ 2 - 1 = 9 * (81 * q27 ^ 2 + 96 * q27 + 28) + 3 := by
      zify [hX2_ge1]; rw [hX27_div, h16]; push_cast; ring
    omega

private lemma sq_sub_one_dvd5 {X : ℕ} (hX : 1 ≤ X) (hX5 : X % 5 = 1 ∨ X % 5 = 4) :
    5 ∣ X ^ 2 - 1 := by
  have hX2_ge1 : 1 ≤ X ^ 2 := Nat.one_le_pow 2 X hX
  set q5 := X / 5
  have hX5_div : X = 5 * q5 + X % 5 := (Nat.div_add_mod X 5).symm
  rcases hX5 with h1 | h4
  · have : X ^ 2 - 1 = 5 * (5 * q5 ^ 2 + 2 * q5) := by
      zify [hX2_ge1]; rw [hX5_div, h1]; push_cast; ring
    omega
  · have : X ^ 2 - 1 = 5 * (5 * q5 ^ 2 + 8 * q5 + 3) := by
      zify [hX2_ge1]; rw [hX5_div, h4]; push_cast; ring
    omega

private lemma upper_part3_contradiction {p u0 : ℕ} (hp : p.Prime) (hu0_ne0 : u0 ≠ 0)
    (hu0_card : u0.divisors.card = 6 * p) (h16_u0 : 16 ∣ u0) (h27_u0 : 27 ∣ u0) (h5_u0 : 5 ∣ u0) :
    False := by
  have hv2 : 4 ≤ u0.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hu0_ne0).mp (by simpa using h16_u0)
  have hv3 : 3 ≤ u0.factorization 3 :=
    ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hu0_ne0).mp (by simpa using h27_u0)
  have hv5 : 1 ≤ u0.factorization 5 :=
    ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hu0_ne0).mp (by simpa using h5_u0)
  have hsub : ({2, 3, 5} : Finset ℕ) ⊆ u0.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (by decide : 2 ∣ 16).trans h16_u0, hu0_ne0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, (by decide : 3 ∣ 27).trans h27_u0, hu0_ne0⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide, h5_u0, hu0_ne0⟩
  have hdvd_prod : (u0.factorization 2 + 1) * (u0.factorization 3 + 1) *
      (u0.factorization 5 + 1) ∣ 6 * p := by
    have h := Finset.prod_dvd_prod_of_subset ({2, 3, 5} : Finset ℕ) u0.primeFactors
      (fun r => u0.factorization r + 1) hsub
    rw [← Nat.card_divisors hu0_ne0, hu0_card] at h
    simpa [Finset.prod_insert, mul_assoc] using h
  exact no_three_large_factors_dvd_six_prime hp (by omega) (by omega) (by omega) hdvd_prod

private lemma upper_part3_core {p : ℕ} (u0 : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hu0_pos : 1 ≤ u0) (hu0_mod4 : u0 % 4 = 0)
    (hu5 : ∀ i < 5, (u0 + i).divisors.card = 6 * p)
    (hextra : (1 ≤ u0 - 1 ∧ (u0 - 1).divisors.card = 6 * p) ∨ (u0 + 5).divisors.card = 6 * p) :
    False := by
  have hmod2 : (u0 + 2) % 4 = 2 := by omega
  obtain ⟨X, hX_pos, hX_odd_ndvd, hX_eq⟩ := prime_dvd_card_divisors_mul_sq hp hp_odd Nat.prime_two
    (hu5 2 (by omega)) (by omega) (by omega)
  have hX_odd : Odd X := by rw [Nat.odd_iff]; omega
  have hu0_eq : u0 = 2 * (X ^ 2 - 1) := by omega
  by_cases h3X : 3 ∣ X
  · obtain ⟨Z, rfl⟩ := h3X
    have hZsq : (3 * Z) ^ 2 = 9 * Z ^ 2 := by ring
    rcases hextra with ⟨_, hm1_card⟩ | hp5_card
    · have hm1_eq : u0 - 1 = 18 * Z ^ 2 - 3 := by rw [hZsq] at hX_eq; omega
      have hZ1 : 1 ≤ Z := by omega
      have hZ2_1 : 1 ≤ Z ^ 2 := Nat.one_le_pow 2 Z hZ1
      have h3dvd : 3 ∣ u0 - 1 := by omega
      have h9ndvd : ¬ 3 ^ 2 ∣ u0 - 1 := by omega
      obtain ⟨Y, _, _, hY⟩ := prime_dvd_card_divisors_mul_sq hp hp_odd (by decide : Nat.Prime 3)
        hm1_card h3dvd h9ndvd
      have hYsq : Y ^ 2 = 6 * Z ^ 2 - 1 := by omega
      have hmod3 : Y ^ 2 % 3 = 2 := by omega
      rcases sq_mod_three Y with h0 | h1 <;> omega
    · have hp5_eq : u0 + 5 = 18 * Z ^ 2 + 3 := by rw [hZsq] at hX_eq; omega
      have h3dvd : 3 ∣ u0 + 5 := by omega
      have h9ndvd : ¬ 3 ^ 2 ∣ u0 + 5 := by omega
      obtain ⟨Y, _, _, hY⟩ := prime_dvd_card_divisors_mul_sq hp hp_odd (by decide : Nat.Prime 3)
        hp5_card h3dvd h9ndvd
      have hmod4 : (3 * Y ^ 2) % 4 = 1 := by omega
      rcases sq_mod_four Y with h0 | h1 <;> omega
  · have hX2_mod3 : X ^ 2 % 3 = 1 := sq_mod_three_of_ndvd h3X
    have h3_u0 : 3 ∣ u0 := by omega
    have h9_u0 : 9 ∣ u0 := by
      by_contra h9n
      obtain ⟨W, hW_pos, hW3, hW_eq⟩ := prime_dvd_card_divisors_mul_sq hp hp_odd
        (by decide : Nat.Prime 3) (hu5 0 (by omega)) h3_u0 (by simpa using h9n)
      have hW2_mod3 : W ^ 2 % 3 = 1 := sq_mod_three_of_ndvd hW3
      have h3_u3 : 3 ∣ u0 + 3 := by omega
      have h9_u3 : ¬ 3 ^ 2 ∣ u0 + 3 := by omega
      obtain ⟨Y, hY_pos, _, hY_eq⟩ := prime_dvd_card_divisors_mul_sq hp hp_odd
        (by decide : Nat.Prime 3) (hu5 3 (by omega)) h3_u3 h9_u3
      have : Y ^ 2 = W ^ 2 + 1 := by omega
      exact no_sq_between_consecutive Y W hW_pos this
    have h3_u3 : 3 ∣ u0 + 3 := by omega
    have h9_u3 : ¬ 3 ^ 2 ∣ u0 + 3 := by omega
    obtain ⟨Y, hY_pos, _, hY_eq⟩ := prime_dvd_card_divisors_mul_sq hp hp_odd
      (by decide : Nat.Prime 3) (hu5 3 (by omega)) h3_u3 h9_u3
    have hpell : 3 * Y ^ 2 = 2 * X ^ 2 + 1 := by omega
    obtain ⟨⟨hX5, _⟩, hX27⟩ := pell_32_congruences X Y hX_pos hY_pos hpell
    have h27_u0 : 27 ∣ u0 := by
      have h27X : 27 ∣ X ^ 2 - 1 :=
        sq_sub_one_dvd27_of_pell hX_pos
          (by rcases hX27 with ⟨h1 | h26, _⟩ | ⟨h11 | h16, _⟩ <;> tauto) (by omega)
      rw [hu0_eq]; exact dvd_mul_of_dvd_right h27X 2
    have h5_u0 : 5 ∣ u0 := by
      rw [hu0_eq]; exact dvd_mul_of_dvd_right (sq_sub_one_dvd5 hX_pos hX5) 2
    have h16_u0 : 16 ∣ u0 := by
      obtain ⟨t, rfl⟩ := hX_odd
      have hsq : 1 ≤ (2 * t + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      have h1 : (2 * t + 1) ^ 2 - 1 = 4 * (t * (t + 1)) := by zify [hsq]; ring
      have heven : 2 ∣ t * (t + 1) := by
        rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (2 * k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      obtain ⟨w, hw⟩ := heven
      exact ⟨w, by rw [hu0_eq, h1, hw]; ring⟩
    exact upper_part3_contradiction hp (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hu0_pos))
      (by simpa using hu5 0 (by decide)) h16_u0 h27_u0 h5_u0

private lemma upper_part3 {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    ∀ L ∈ runs (6 * p), L ≤ 5 := by
  intro L hL
  by_contra hgt
  obtain ⟨m, hm1, hm⟩ := hL
  have hterm : ∀ i < 6, (m + i).divisors.card = 6 * p := fun i hi => hm i (by omega)
  have no_two_v2_one : ∀ x, x.divisors.card = 6 * p → (x + 4).divisors.card = 6 * p →
      x % 4 = 2 → False := by
    intro x hx hx4 hmod
    obtain ⟨X, _, _, hX⟩ := prime_dvd_card_divisors_mul_sq hp hp_odd Nat.prime_two hx
      (by omega) (by omega)
    obtain ⟨Y, _, _, hY⟩ := prime_dvd_card_divisors_mul_sq hp hp_odd Nat.prime_two hx4
      (by omega) (by omega)
    have hdiff : Y ^ 2 = X ^ 2 + 2 := by omega
    rcases sq_mod_four X with h1 | h1 <;> rcases sq_mod_four Y with h2 | h2 <;> omega
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · exact upper_part3_core m hp hp_odd hm1 h0 (fun i hi => hterm i (by omega)) (Or.inr (hterm 5 (by omega)))
  · exact no_two_v2_one (m + 1) (hterm 1 (by omega))
      (by simpa [Nat.add_assoc] using hterm 5 (by omega)) (by omega)
  · exact no_two_v2_one m (hterm 0 (by omega)) (hterm 4 (by omega)) h2
  · exact upper_part3_core (m + 1) hp hp_odd (by omega) (by omega)
      (fun i hi => by rw [Nat.add_assoc, Nat.add_comm 1 i]; exact hterm (i + 1) (by omega))
      (Or.inl ⟨by omega, by simpa using hterm 0 (by omega)⟩)

/-! ### Section 5: Upper bound for Part 4 (`runs n ≤ 7`, `4 ∣ n`, `¬ 3 ∣ n`) -/

private lemma upper_part4 {n : ℕ} (hn3 : ¬ 3 ∣ n) : ∀ L ∈ runs n, L ≤ 7 := by
  intro L hL
  by_contra hgt
  obtain ⟨m, hm1, hm⟩ := hL
  set i := (12 - m % 8) % 8
  have hi : i < 8 := Nat.mod_lt _ (by decide)
  have hmod8 : (m + i) % 8 = 4 := by omega
  have hne0 : m + i ≠ 0 := by omega
  have hv2 : (m + i).factorization 2 = 2 := by
    have hge : 2 ≤ (m + i).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hne0).mp (by omega)
    have hlt : ¬ 3 ≤ (m + i).factorization 2 := by
      intro h3
      have : 8 ∣ m + i := (Nat.prime_two.pow_dvd_iff_le_factorization hne0).mpr h3
      omega
    omega
  have h3dvd : 3 ∣ n := by
    rw [← hm i (by omega), show (3 : ℕ) = (m + i).factorization 2 + 1 by omega]
    exact factorization_add_one_dvd_card_divisors hne0
  exact hn3 h3dvd

/-! ### Section 6: CRT, irreducibility, and Hypothesis H lower-bound machinery -/

private lemma exists_crt_list :
    ∀ (l : List (ℕ × ℕ)),
      l.Pairwise (fun a b => Nat.Coprime a.1 b.1) →
      ∃ c : ℕ, ∀ p ∈ l, c ≡ p.2 [MOD p.1]
  | [], _ => ⟨0, by simp⟩
  | (m, r) :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨c', hc'⟩ := exists_crt_list rest hpw.2
    have hcop : Nat.Coprime m (rest.map Prod.fst).prod := by
      refine Nat.coprime_list_prod_right_iff.mpr ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      exact hpw.1 q hq
    let res := Nat.chineseRemainder hcop r c'
    refine ⟨res.1, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact res.2.1
    · have hdvd : q.1 ∣ (rest.map Prod.fst).prod :=
        List.dvd_prod (List.mem_map.mpr ⟨q, hq', rfl⟩)
      exact (res.2.2.of_dvd hdvd).trans (hc' q hq')

private lemma natDegree_C_mul_X_le {R : Type*} [Semiring R] (b : R) :
    (C b * X).natDegree ≤ 1 := by
  calc (C b * X).natDegree ≤ (C b).natDegree + X.natDegree := Polynomial.natDegree_mul_le
    _ ≤ 0 + 1 := Nat.add_le_add (by simp) Polynomial.natDegree_X_le
    _ = 1 := rfl

private lemma natDegree_linear_eq_one {R : Type*} [Semiring R] [Nontrivial R] [NoZeroDivisors R]
    {a : R} (ha : a ≠ 0) (b : R) : (C a * X + C b).natDegree = 1 := by
  have h1 : (C a * X).natDegree = 1 := by
    simpa [pow_one] using Polynomial.natDegree_C_mul_X_pow 1 a ha
  have h2 : (C b).natDegree < (C a * X).natDegree := by simp [h1]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]

private lemma linear_poly_irreducible {a b : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a b) :
    Irreducible (C (a : ℤ) * X + C (b : ℤ)) ∧
      0 < (C (a : ℤ) * X + C (b : ℤ)).leadingCoeff := by
  set f : Polynomial ℤ := C (a : ℤ) * X + C (b : ℤ)
  have ha0 : (a : ℤ) ≠ 0 := by positivity
  have hdeg : f.natDegree = 1 := natDegree_linear_eq_one ha0 (b : ℤ)
  have hlc : f.leadingCoeff = (a : ℤ) := by
    rw [Polynomial.leadingCoeff, hdeg]
    simp [f]
  have hprim : f.IsPrimitive := by
    refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr => ?_
    have h1 : r ∣ f.coeff 1 := by
      obtain ⟨g, hg⟩ := hr
      rw [hg, Polynomial.coeff_C_mul]
      exact dvd_mul_right r _
    have h0 : r ∣ f.coeff 0 := by
      obtain ⟨g, hg⟩ := hr
      rw [hg, Polynomial.coeff_C_mul]
      exact dvd_mul_right r _
    simp [f] at h1 h0
    have hna : r.natAbs ∣ a := Int.natCast_dvd.mp (Int.natAbs_dvd.mpr h1)
    have hnb : r.natAbs ∣ b := Int.natCast_dvd.mp (Int.natAbs_dvd.mpr h0)
    have hg : r.natAbs ∣ Nat.gcd a b := Nat.dvd_gcd hna hnb
    rw [hcop.gcd_eq_one] at hg
    have h1' : r.natAbs = 1 := Nat.eq_one_of_dvd_one hg
    exact Int.isUnit_iff_natAbs_eq.mpr h1'
  have hirr_rat : Irreducible (f.map (Int.castRingHom ℚ)) := by
    apply Polynomial.irreducible_of_degree_eq_one
    have hmap : f.map (Int.castRingHom ℚ) = C (a : ℚ) * X + C (b : ℚ) := by
      simp [f]
    rw [hmap]
    have hnd : (C (a : ℚ) * X + C (b : ℚ)).natDegree = 1 :=
      natDegree_linear_eq_one (by positivity : (a : ℚ) ≠ 0) (b : ℚ)
    have hne : (C (a : ℚ) * X + C (b : ℚ)) ≠ 0 := by
      intro h0; rw [h0] at hnd; simp at hnd
    rw [Polynomial.degree_eq_natDegree hne, hnd]; rfl
  refine ⟨(Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr hirr_rat,
    by rw [hlc]; positivity⟩

private lemma quadratic_poly_irreducible {a b d : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a d)
    (hno_root : ∀ r : ℚ, (a : ℚ) * r ^ 2 + (b : ℚ) * r + (d : ℚ) ≠ 0) :
    Irreducible (C (a : ℤ) * X ^ 2 + C (b : ℤ) * X + C (d : ℤ)) ∧
      0 < (C (a : ℤ) * X ^ 2 + C (b : ℤ) * X + C (d : ℤ)).leadingCoeff := by
  set f : Polynomial ℤ := C (a : ℤ) * X ^ 2 + C (b : ℤ) * X + C (d : ℤ)
  have ha0 : (a : ℤ) ≠ 0 := by positivity
  have hdeg : f.natDegree = 2 := by
    have h1 : (C (a : ℤ) * X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul_X_pow 2 (a : ℤ) ha0]
    have h2 : (C (b : ℤ) * X + C (d : ℤ)).natDegree < 2 := by
      calc (C (b : ℤ) * X + C (d : ℤ)).natDegree
          ≤ max (C (b : ℤ) * X).natDegree (C (d : ℤ)).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (natDegree_C_mul_X_le _) (by simp)
        _ < 2 := by decide
    have hf' : f = C (a : ℤ) * X ^ 2 + (C (b : ℤ) * X + C (d : ℤ)) := by simp [f, add_assoc]
    rw [hf', Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hlc : f.leadingCoeff = (a : ℤ) := by
    rw [Polynomial.leadingCoeff, hdeg]
    simp [f, Polynomial.coeff_X_pow]
  have hprim : f.IsPrimitive := by
    refine Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr fun r hr => ?_
    have h2 : r ∣ f.coeff 2 := by
      obtain ⟨g, hg⟩ := hr; rw [hg, Polynomial.coeff_C_mul]; exact dvd_mul_right r _
    have h0 : r ∣ f.coeff 0 := by
      obtain ⟨g, hg⟩ := hr; rw [hg, Polynomial.coeff_C_mul]; exact dvd_mul_right r _
    simp [f, Polynomial.coeff_X_pow] at h2 h0
    have hna : r.natAbs ∣ a := Int.natCast_dvd.mp (Int.natAbs_dvd.mpr h2)
    have hnd : r.natAbs ∣ d := Int.natCast_dvd.mp (Int.natAbs_dvd.mpr h0)
    have hg : r.natAbs ∣ Nat.gcd a d := Nat.dvd_gcd hna hnd
    rw [hcop.gcd_eq_one] at hg
    exact Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_one_of_dvd_one hg)
  have hirr_rat : Irreducible (f.map (Int.castRingHom ℚ)) := by
    set fq := f.map (Int.castRingHom ℚ)
    have hfq : fq = C (a : ℚ) * X ^ 2 + C (b : ℚ) * X + C (d : ℚ) := by simp [fq, f]
    have hfq_deg : fq.natDegree = 2 := by
      have h1 : (C (a : ℚ) * X ^ 2).natDegree = 2 :=
        Polynomial.natDegree_C_mul_X_pow 2 (a : ℚ) (by positivity)
      have h2 : (C (b : ℚ) * X + C (d : ℚ)).natDegree < 2 := by
        calc (C (b : ℚ) * X + C (d : ℚ)).natDegree
            ≤ max (C (b : ℚ) * X).natDegree (C (d : ℚ)).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ max 1 0 := max_le_max (natDegree_C_mul_X_le _) (by simp)
          _ < 2 := by decide
      have hfq' : fq = C (a : ℚ) * X ^ 2 + (C (b : ℚ) * X + C (d : ℚ)) := by rw [hfq, add_assoc]
      rw [hfq', Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
    have hfq0 : fq ≠ 0 := by
      intro h0; rw [h0] at hfq_deg; simp at hfq_deg
    refine ⟨?_, ?_⟩
    · intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro g h hgh
      have hg0 : g ≠ 0 := left_ne_zero_of_mul (hgh ▸ hfq0)
      have hh0 : h ≠ 0 := right_ne_zero_of_mul (hgh ▸ hfq0)
      have hsum : g.natDegree + h.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hfq_deg]
      by_cases hg_deg : g.natDegree = 0
      · left
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          ((Polynomial.degree_eq_natDegree hg0).trans (by simp [hg_deg]))
      · by_cases hh_deg : h.natDegree = 0
        · right
          exact Polynomial.isUnit_iff_degree_eq_zero.mpr
            ((Polynomial.degree_eq_natDegree hh0).trans (by simp [hh_deg]))
        · exfalso
          have hg1 : g.natDegree = 1 := by omega
          have hdeg_g : g.degree = 1 := (Polynomial.degree_eq_natDegree hg0).trans (by simp [hg1])
          obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one hdeg_g
          have hfr : fq.eval r = 0 := by rw [hgh, Polynomial.eval_mul, hr, zero_mul]
          rw [hfq] at hfr
          simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at hfr
          exact hno_root r hfr
  refine ⟨(Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mpr hirr_rat,
    by rw [hlc]; positivity⟩

/-- Unified linear lower-bound theorem using Schinzel's Hypothesis H. -/
private lemma linear_run_of_hypothesisH (hH : HypothesisH) {L N M c : ℕ}
    (hL : 1 ≤ L) (hM : 0 < M) (D : Fin L → ℕ)
    (hD_pos : ∀ i, 0 < D i)
    (hD_tau : ∀ i, (D i).divisors.card * 2 = N)
    (hD_dvd_M : ∀ i, D i ∣ M)
    (hD_dvd_c : ∀ i, D i ∣ c + i.val)
    (hcop : ∀ i, Nat.Coprime (M / D i) ((c + i.val) / D i))
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ L → ∀ i : Fin L, ¬ p ∣ (c + i.val) / D i) :
    L ∈ runs N := by
  let A : Fin L → ℕ := fun i => M / D i
  let B : Fin L → ℕ := fun i => (c + i.val) / D i
  let f : Fin L → Polynomial ℤ := fun i => C (A i : ℤ) * X + C (B i : ℤ)
  have hA_pos : ∀ i, 0 < A i := fun i => Nat.div_pos (Nat.le_of_dvd hM (hD_dvd_M i)) (hD_pos i)
  have hirr : ∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff :=
    fun i => linear_poly_irreducible (hA_pos i) (hcop i)
  have hadm : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (f i).eval m := by
    intro p hp
    by_cases hpL : p ≤ L
    · refine ⟨0, ?_⟩
      intro hdvd
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      obtain ⟨i, _, hi⟩ := (hp_int.dvd_finsetProd_iff _).mp hdvd
      have hBi : (f i).eval 0 = (B i : ℤ) := by simp [f]
      rw [hBi] at hi
      exact hsmall p hp hpL i (Int.natCast_dvd_natCast.mp hi)
    · have : Fact p.Prime := ⟨hp⟩
      let g : Fin L → Polynomial (ZMod p) := fun i => (f i).map (Int.castRingHom (ZMod p))
      have hg_ne : ∀ i, g i ≠ 0 := by
        intro i h0
        have hc1 : (g i).coeff 1 = 0 := by rw [h0]; simp
        have hc0 : (g i).coeff 0 = 0 := by rw [h0]; simp
        have hc1' : (A i : ZMod p) = 0 := by simpa [g, f] using hc1
        have hc0' : (B i : ZMod p) = 0 := by simpa [g, f] using hc0
        have hpA : p ∣ A i := (ZMod.natCast_eq_zero_iff (A i) p).mp hc1'
        have hpB : p ∣ B i := (ZMod.natCast_eq_zero_iff (B i) p).mp hc0'
        have h1 : p ∣ Nat.gcd (A i) (B i) := Nat.dvd_gcd hpA hpB
        rw [(hcop i).gcd_eq_one] at h1
        have := Nat.le_of_dvd (by decide) h1
        have := hp.two_le; omega
      have hg_deg : ∀ i, (g i).natDegree ≤ 1 := by
        intro i
        calc (g i).natDegree ≤ (f i).natDegree := Polynomial.natDegree_map_le
          _ ≤ 1 := by
            have ha0 : (A i : ℤ) ≠ 0 := by have := hA_pos i; positivity
            rw [natDegree_linear_eq_one ha0 (B i : ℤ)]
      let bad : Finset (ZMod p) := Finset.univ.biUnion fun i => (g i).roots.toFinset
      have hbad_card : bad.card < Fintype.card (ZMod p) := by
        calc bad.card ≤ ∑ i : Fin L, ((g i).roots.toFinset).card := Finset.card_biUnion_le
          _ ≤ ∑ i : Fin L, (g i).roots.card :=
            Finset.sum_le_sum fun i _ => Multiset.toFinset_card_le _
          _ ≤ ∑ i : Fin L, (g i).natDegree :=
            Finset.sum_le_sum fun i _ => Polynomial.card_roots' _
          _ ≤ ∑ _i : Fin L, 1 := Finset.sum_le_sum fun i _ => hg_deg i
          _ = L := by simp
          _ < p := by omega
          _ = Fintype.card (ZMod p) := (ZMod.card p).symm
      have hne_univ : bad ≠ Finset.univ := by
        intro heq
        rw [heq, Finset.card_univ] at hbad_card
        exact lt_irrefl _ hbad_card
      obtain ⟨x, hx⟩ : ∃ x : ZMod p, x ∉ bad := by
        by_contra hall
        push Not at hall
        apply hne_univ
        ext y; simp [hall y]
      refine ⟨(x.val : ℤ), ?_⟩
      intro hdvd
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      obtain ⟨i, _, hi⟩ := (hp_int.dvd_finsetProd_iff _).mp hdvd
      have heval0 : (((f i).eval (x.val : ℤ) : ℤ) : ZMod p) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact hi
      have hroot : (g i).eval x = 0 := by
        have hmap : (g i).eval (Int.castRingHom (ZMod p) (x.val : ℤ)) =
            Int.castRingHom (ZMod p) ((f i).eval (x.val : ℤ)) :=
          Polynomial.eval_map_apply (Int.castRingHom (ZMod p)) (x.val : ℤ)
        simp only [eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val] at hmap
        rw [hmap, heval0]
      apply hx
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hg_ne i)).mpr hroot)⟩
  have hinf := hH L f hirr hadm
  let bound := Finset.univ.sup D + 1
  obtain ⟨x, hx_mem, hx_gt⟩ := hinf.exists_gt bound
  refine ⟨M * x + c, by nlinarith, ?_⟩
  intro i hi
  let j : Fin L := ⟨i, hi⟩
  have hx_j := hx_mem j
  have hval : (f j).eval (x : ℤ) = ((A j * x + B j : ℕ) : ℤ) := by
    simp [f]
  have hq_prime : (A j * x + B j).Prime := by
    have := hx_j.2
    rw [hval, Int.natAbs_natCast] at this
    exact this
  have hq_gt : D j < A j * x + B j := by
    have hDle : D j ≤ Finset.univ.sup D := Finset.le_sup (Finset.mem_univ j)
    have hx_le : x ≤ A j * x := Nat.le_mul_of_pos_left x (hA_pos j)
    omega
  have hcop_q : Nat.Coprime (D j) (A j * x + B j) :=
    (hq_prime.coprime_iff_not_dvd.mpr (fun hd =>
      not_lt_of_ge (Nat.le_of_dvd (hD_pos j) hd) hq_gt)).symm
  have hmul_eq : M * x + c + i = D j * (A j * x + B j) := by
    have h1 : D j * A j = M := Nat.mul_div_cancel' (hD_dvd_M j)
    have h2 : D j * B j = c + i := Nat.mul_div_cancel' (hD_dvd_c j)
    calc M * x + c + i = M * x + (c + i) := by ring
      _ = (D j * A j) * x + D j * B j := by rw [h1, h2]
      _ = D j * (A j * x + B j) := by ring
  rw [hmul_eq, hcop_q.card_divisors_mul, hq_prime.divisors,
    Finset.card_pair hq_prime.ne_one.symm, hD_tau j]

/-! ### Section 7: Lower bounds for Parts 1, 2, and 4 -/

private lemma lower_two_mul_ge_two (hH : HypothesisH) {k : ℕ} (hk : 2 ≤ k) :
    3 ∈ runs (2 * k) := by
  let C : Fin 3 → ℕ := fun i => match i.val with
    | 0 => 3 ^ (k - 1) | 1 => 2 ^ (k - 1) | _ => 5 ^ (k - 1)
  let M : ℕ := 2 ^ k * 3 ^ k * 5 ^ k
  have hpw : [(2 ^ k, 2 ^ (k - 1) - 1), (3 ^ k, 3 ^ (k - 1)), (5 ^ k, 5 ^ (k - 1) - 2)].Pairwise
      (fun a b => Nat.Coprime a.1 b.1) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, forall_false, implies_true]
    exact ⟨⟨(by decide : Nat.Coprime 2 3).pow k k, (by decide : Nat.Coprime 2 5).pow k k⟩,
      (by decide : Nat.Coprime 3 5).pow k k⟩
  obtain ⟨c, hc⟩ := exists_crt_list _ hpw
  have hc2 : c ≡ 2 ^ (k - 1) - 1 [MOD 2 ^ k] := hc (2 ^ k, 2 ^ (k - 1) - 1) (by simp)
  have hc3 : c ≡ 3 ^ (k - 1) [MOD 3 ^ k] := hc (3 ^ k, 3 ^ (k - 1)) (by simp)
  have hc5 : c ≡ 5 ^ (k - 1) - 2 [MOD 5 ^ k] := hc (5 ^ k, 5 ^ (k - 1) - 2) (by simp)
  have h2_ge : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3_ge : 3 ≤ 3 ^ (k - 1) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h5_ge : 5 ≤ 5 ^ (k - 1) := by
    calc 5 = 5 ^ 1 := by norm_num
      _ ≤ 5 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ']
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ']
  have h5k : 5 ^ k = 5 * 5 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ']
  -- Exact valuations of c + i at 2, 3, 5
  have hmod2 : (c + 1) % 2 ^ k = 2 ^ (k - 1) := by
    have h := hc2.add_right 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (k - 1))] at h
    rw [Nat.ModEq] at h
    rw [h, Nat.mod_eq_of_lt (by omega)]
  have hmod3 : c % 3 ^ k = 3 ^ (k - 1) := by
    rw [Nat.ModEq] at hc3
    rw [hc3, Nat.mod_eq_of_lt (by omega)]
  have hmod5 : (c + 2) % 5 ^ k = 5 ^ (k - 1) := by
    have h := hc5.add_right 2
    rw [Nat.sub_add_cancel (by omega : 2 ≤ 5 ^ (k - 1))] at h
    rw [Nat.ModEq] at h
    rw [h, Nat.mod_eq_of_lt (by omega)]
  -- Divisibility of c + i by C i
  have hC_dvd_c : ∀ i : Fin 3, C i ∣ c + i.val := by
    intro i; fin_cases i
    · change 3 ^ (k - 1) ∣ c + 0
      exact Nat.dvd_of_mod_eq_zero (by
        have := Nat.mod_mod_of_dvd c (show 3 ^ (k - 1) ∣ 3 ^ k from ⟨3, by linarith⟩)
        rw [hmod3] at this; simpa using this.symm)
    · change 2 ^ (k - 1) ∣ c + 1
      exact Nat.dvd_of_mod_eq_zero (by
        have := Nat.mod_mod_of_dvd (c + 1) (show 2 ^ (k - 1) ∣ 2 ^ k from ⟨2, by linarith⟩)
        rw [hmod2] at this; simpa using this.symm)
    · change 5 ^ (k - 1) ∣ c + 2
      exact Nat.dvd_of_mod_eq_zero (by
        have := Nat.mod_mod_of_dvd (c + 2) (show 5 ^ (k - 1) ∣ 5 ^ k from ⟨5, by linarith⟩)
        rw [hmod5] at this; simpa using this.symm)
  -- Non-divisibility of (c + i) / C i by 2, 3, 5
  have hndvd_235 : ∀ r ∈ ({2, 3, 5} : Finset ℕ), ∀ i : Fin 3, ¬ r ∣ (c + i.val) / C i := by
    intro r hr i
    have hmul : C i * ((c + i.val) / C i) = c + i.val := Nat.mul_div_cancel' (hC_dvd_c i)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> fin_cases i
    · intro h; have h2c : 2 ∣ c := h.trans ⟨3 ^ (k - 1), hmul.symm.trans (mul_comm _ _)⟩
      have h2m : (c + 1) % 2 = 0 := by
        have := Nat.mod_mod_of_dvd (c + 1) (show 2 ∣ 2 ^ k from dvd_pow_self 2 (by omega))
        rw [hmod2] at this
        have h2d : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (n := k - 1) (by omega)
        rw [Nat.dvd_iff_mod_eq_zero.mp h2d] at this; exact this.symm
      omega
    · change 2 ^ (k - 1) * ((c + 1) / 2 ^ (k - 1)) = c + 1 at hmul
      change ¬ 2 ∣ (c + 1) / 2 ^ (k - 1)
      intro h
      have h2k_d : 2 ^ k ∣ c + 1 := by
        rw [← hmul, h2k, mul_comm]; exact mul_dvd_mul (dvd_refl _) h
      have := Nat.dvd_iff_mod_eq_zero.mp h2k_d; omega
    · intro h; have h2c2 : 2 ∣ c + 2 := h.trans ⟨5 ^ (k - 1), hmul.symm.trans (mul_comm _ _)⟩
      have h2m : (c + 1) % 2 = 0 := by
        have := Nat.mod_mod_of_dvd (c + 1) (show 2 ∣ 2 ^ k from dvd_pow_self 2 (by omega))
        rw [hmod2] at this
        have h2d : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (n := k - 1) (by omega)
        rw [Nat.dvd_iff_mod_eq_zero.mp h2d] at this; exact this.symm
      omega
    · change 3 ^ (k - 1) * (c / 3 ^ (k - 1)) = c at hmul
      change ¬ 3 ∣ c / 3 ^ (k - 1)
      intro h
      have h3k_d : 3 ^ k ∣ c := by
        rw [← hmul, h3k, mul_comm]; exact mul_dvd_mul (dvd_refl _) h
      have := Nat.dvd_iff_mod_eq_zero.mp h3k_d; omega
    · intro h; have h3c1 : 3 ∣ c + 1 := h.trans ⟨2 ^ (k - 1), hmul.symm.trans (mul_comm _ _)⟩
      have h3m : c % 3 = 0 := by
        have := Nat.mod_mod_of_dvd c (show 3 ∣ 3 ^ k from dvd_pow_self 3 (by omega))
        rw [hmod3] at this
        rw [Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 (n := k - 1) (by omega))] at this; exact this.symm
      omega
    · intro h; have h3c2 : 3 ∣ c + 2 := h.trans ⟨5 ^ (k - 1), hmul.symm.trans (mul_comm _ _)⟩
      have h3m : c % 3 = 0 := by
        have := Nat.mod_mod_of_dvd c (show 3 ∣ 3 ^ k from dvd_pow_self 3 (by omega))
        rw [hmod3] at this
        rw [Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 (n := k - 1) (by omega))] at this; exact this.symm
      omega
    · intro h; have h5c : 5 ∣ c := h.trans ⟨3 ^ (k - 1), hmul.symm.trans (mul_comm _ _)⟩
      have h5m : (c + 2) % 5 = 0 := by
        have := Nat.mod_mod_of_dvd (c + 2) (show 5 ∣ 5 ^ k from dvd_pow_self 5 (by omega))
        rw [hmod5] at this
        rw [Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 5 (n := k - 1) (by omega))] at this; exact this.symm
      omega
    · intro h; have h5c1 : 5 ∣ c + 1 := h.trans ⟨2 ^ (k - 1), hmul.symm.trans (mul_comm _ _)⟩
      have h5m : (c + 2) % 5 = 0 := by
        have := Nat.mod_mod_of_dvd (c + 2) (show 5 ∣ 5 ^ k from dvd_pow_self 5 (by omega))
        rw [hmod5] at this
        rw [Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 5 (n := k - 1) (by omega))] at this; exact this.symm
      omega
    · change 5 ^ (k - 1) * ((c + 2) / 5 ^ (k - 1)) = c + 2 at hmul
      change ¬ 5 ∣ (c + 2) / 5 ^ (k - 1)
      intro h
      have h5k_d : 5 ^ k ∣ c + 2 := by
        rw [← hmul, h5k, mul_comm]; exact mul_dvd_mul (dvd_refl _) h
      have := Nat.dvd_iff_mod_eq_zero.mp h5k_d; omega
  have hC_dvd_M : ∀ i : Fin 3, C i ∣ M := by
    intro i; fin_cases i
    · exact (pow_dvd_pow 3 (by omega : k - 1 ≤ k)).trans ⟨2 ^ k * 5 ^ k, by ring⟩
    · exact (pow_dvd_pow 2 (by omega : k - 1 ≤ k)).trans ⟨3 ^ k * 5 ^ k, by ring⟩
    · exact (pow_dvd_pow 5 (by omega : k - 1 ≤ k)).trans ⟨2 ^ k * 3 ^ k, by ring⟩
  refine linear_run_of_hypothesisH hH (by decide) (by positivity) C ?_ ?_ hC_dvd_M hC_dvd_c ?_ ?_
  · intro i; fin_cases i <;> dsimp [C] <;> positivity
  · intro i; fin_cases i
    · change (3 ^ (k - 1)).divisors.card * 2 = 2 * k
      rw [card_divisors_prime_pow (by decide : Nat.Prime 3)]; omega
    · change (2 ^ (k - 1)).divisors.card * 2 = 2 * k
      rw [card_divisors_prime_pow (by decide : Nat.Prime 2)]; omega
    · change (5 ^ (k - 1)).divisors.card * 2 = 2 * k
      rw [card_divisors_prime_pow (by decide : Nat.Prime 5)]; omega
  · intro i
    refine Nat.coprime_of_dvd fun r hr hrm hrb => ?_
    have hrM : r ∣ M := hrm.trans (Nat.div_dvd_of_dvd (hC_dvd_M i))
    have hmem : r ∈ ({2, 3, 5} : Finset ℕ) := by
      rcases hr.dvd_mul.mp hrM with h23 | h5
      · rcases hr.dvd_mul.mp h23 with h2 | h3
        · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2); simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h3); simp [this]
      · have := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h5); simp [this]
    exact hndvd_235 r hmem i hrb
  · intro p hp hp3 i
    have hmem : p ∈ ({2, 3, 5} : Finset ℕ) := by
      have := hp.two_le; interval_cases p <;> simp
    exact hndvd_235 p hmem i

/-- Helper for checking exact prime valuation of `c + i` from a CRT congruence. -/
private lemma exact_val_of_modEq {c i r e E rem : ℕ} (_hr : r.Prime) (he : e < E)
    (hmod : c ≡ rem [MOD r ^ E])
    (hdvd_rem : r ^ e ∣ rem + i) (hndvd_rem : ¬ r ^ (e + 1) ∣ rem + i) :
    r ^ e ∣ c + i ∧ ¬ r ^ (e + 1) ∣ c + i := by
  have h1 : c + i ≡ rem + i [MOD r ^ E] := hmod.add_right i
  have hre : r ^ e ∣ r ^ E := pow_dvd_pow r (by omega)
  have hre1 : r ^ (e + 1) ∣ r ^ E := pow_dvd_pow r (by omega)
  constructor
  · exact (h1.of_dvd hre).dvd_iff (dvd_refl _) |>.mpr hdvd_rem
  · intro h
    exact hndvd_rem (((h1.of_dvd hre1).dvd_iff (dvd_refl _)).mp h)

private lemma lower_part4_eight (hH : HypothesisH) : 7 ∈ runs 8 := by
  let C : Fin 7 → ℕ := fun i => match i.val with
    | 0 => 7 ^ 3 | 1 => 2 * 11 | 2 => 3 ^ 3 | 3 => 2 ^ 3
    | 4 => 5 ^ 3 | 5 => 2 * 3 | _ => 13 ^ 3
  let M : ℕ := 2 ^ 4 * 3 ^ 4 * 5 ^ 4 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4
  let l : List (ℕ × ℕ) :=
    [(2 ^ 4, 5), (3 ^ 4, 25), (5 ^ 4, 121), (7 ^ 4, 343), (11 ^ 2, 10), (13 ^ 4, 2191)]
  have hpw : l.Pairwise (fun a b => Nat.Coprime a.1 b.1) := by decide
  obtain ⟨c, hc⟩ := exists_crt_list l hpw
  have hc2 : c ≡ 5 [MOD 2 ^ 4] := hc (2 ^ 4, 5) (by simp [l])
  have hc3 : c ≡ 25 [MOD 3 ^ 4] := hc (3 ^ 4, 25) (by simp [l])
  have hc5 : c ≡ 121 [MOD 5 ^ 4] := hc (5 ^ 4, 121) (by simp [l])
  have hc7 : c ≡ 343 [MOD 7 ^ 4] := hc (7 ^ 4, 343) (by simp [l])
  have hc11 : c ≡ 10 [MOD 11 ^ 2] := hc (11 ^ 2, 10) (by simp [l])
  have hc13 : c ≡ 2191 [MOD 13 ^ 4] := hc (13 ^ 4, 2191) (by simp [l])
  have hC_dvd_c : ∀ i : Fin 7, C i ∣ c + i.val := by
    intro i; fin_cases i <;> dsimp [C]
    · exact (exact_val_of_modEq (i := 0) (e := 3) (by decide) (by omega) hc7 (by decide) (by decide)).1
    · exact (by decide : Nat.Coprime 2 11).mul_dvd_of_dvd_of_dvd
        (by simpa using (exact_val_of_modEq (i := 1) (e := 1) (by decide) (by omega) hc2 (by decide) (by decide)).1)
        (by simpa using (exact_val_of_modEq (i := 1) (e := 1) (by decide) (by omega) hc11 (by decide) (by decide)).1)
    · exact (exact_val_of_modEq (i := 2) (e := 3) (by decide) (by omega) hc3 (by decide) (by decide)).1
    · exact (exact_val_of_modEq (i := 3) (e := 3) (by decide) (by omega) hc2 (by decide) (by decide)).1
    · exact (exact_val_of_modEq (i := 4) (e := 3) (by decide) (by omega) hc5 (by decide) (by decide)).1
    · exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd
        (by simpa using (exact_val_of_modEq (i := 5) (e := 1) (by decide) (by omega) hc2 (by decide) (by decide)).1)
        (by simpa using (exact_val_of_modEq (i := 5) (e := 1) (by decide) (by omega) hc3 (by decide) (by decide)).1)
    · exact (exact_val_of_modEq (i := 6) (e := 3) (by decide) (by omega) hc13 (by decide) (by decide)).1
  have hndvd_small : ∀ r ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), ∀ i : Fin 7,
      ¬ r ∣ (c + i.val) / C i := by
    intro r hr i hdiv
    have hmul : C i * ((c + i.val) / C i) = c + i.val := Nat.mul_div_cancel' (hC_dvd_c i)
    have hstep : ∀ {e E rem : ℕ}, r.Prime → e < E → c ≡ rem [MOD r ^ E] →
        r ^ e ∣ C i → r ^ e ∣ rem + i.val → ¬ r ^ (e + 1) ∣ rem + i.val → False := by
      intro e E rem hr' he hmod hreC hd hnd
      have hre1 : r ^ (e + 1) ∣ c + i.val := by
        rw [← hmul, pow_succ]
        exact mul_dvd_mul hreC hdiv
      exact (exact_val_of_modEq hr' he hmod hd hnd).2 hre1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i
    · exact hstep (by decide) (e := 0) (by omega) hc2 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 1) (by omega) hc2 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc2 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 3) (by omega) hc2 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc2 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 1) (by omega) hc2 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc2 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc3 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc3 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 3) (by omega) hc3 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc3 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc3 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 1) (by omega) hc3 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc3 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc5 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc5 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc5 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc5 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 3) (by omega) hc5 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc5 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc5 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 3) (by omega) hc7 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc7 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc7 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc7 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc7 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc7 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc7 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc11 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 1) (by omega) hc11 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc11 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc11 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc11 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc11 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc11 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc13 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc13 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc13 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc13 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc13 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 0) (by omega) hc13 (by decide) (by decide) (by decide)
    · exact hstep (by decide) (e := 3) (by omega) hc13 (by decide) (by decide) (by decide)
  have hC_dvd_M : ∀ i : Fin 7, C i ∣ M := by
    intro i; fin_cases i <;> dsimp [C, M]
    · exact (pow_dvd_pow 7 (by decide : 3 ≤ 4)).trans ⟨2 ^ 4 * 3 ^ 4 * 5 ^ 4 * 11 ^ 2 * 13 ^ 4, by ring⟩
    · exact (by decide : 2 * 11 ∣ 2 ^ 4 * 3 ^ 4 * 5 ^ 4 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4)
    · exact (pow_dvd_pow 3 (by decide : 3 ≤ 4)).trans ⟨2 ^ 4 * 5 ^ 4 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4, by ring⟩
    · exact (pow_dvd_pow 2 (by decide : 3 ≤ 4)).trans ⟨3 ^ 4 * 5 ^ 4 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4, by ring⟩
    · exact (pow_dvd_pow 5 (by decide : 3 ≤ 4)).trans ⟨2 ^ 4 * 3 ^ 4 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4, by ring⟩
    · exact (by decide : 2 * 3 ∣ 2 ^ 4 * 3 ^ 4 * 5 ^ 4 * 7 ^ 4 * 11 ^ 2 * 13 ^ 4)
    · exact (pow_dvd_pow 13 (by decide : 3 ≤ 4)).trans ⟨2 ^ 4 * 3 ^ 4 * 5 ^ 4 * 7 ^ 4 * 11 ^ 2, by ring⟩
  refine linear_run_of_hypothesisH hH (by decide) (by positivity) C ?_ ?_ hC_dvd_M hC_dvd_c ?_ ?_
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i
    · change (7 ^ 3).divisors.card * 2 = 8; rw [card_divisors_prime_pow (by decide : Nat.Prime 7)]
    · change (2 * 11).divisors.card * 2 = 8; rw [(by decide : Nat.Coprime 2 11).card_divisors_mul]; decide
    · change (3 ^ 3).divisors.card * 2 = 8; rw [card_divisors_prime_pow (by decide : Nat.Prime 3)]
    · change (2 ^ 3).divisors.card * 2 = 8; rw [card_divisors_prime_pow (by decide : Nat.Prime 2)]
    · change (5 ^ 3).divisors.card * 2 = 8; rw [card_divisors_prime_pow (by decide : Nat.Prime 5)]
    · change (2 * 3).divisors.card * 2 = 8; rw [(by decide : Nat.Coprime 2 3).card_divisors_mul]; decide
    · change (13 ^ 3).divisors.card * 2 = 8; rw [card_divisors_prime_pow (by decide : Nat.Prime 13)]
  · intro i
    refine Nat.coprime_of_dvd fun r hr hrm hrb => ?_
    have hrM : r ∣ M := hrm.trans (Nat.div_dvd_of_dvd (hC_dvd_M i))
    have hmem : r ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
      rcases hr.dvd_mul.mp hrM with h1 | h13
      · rcases hr.dvd_mul.mp h1 with h2 | h11
        · rcases hr.dvd_mul.mp h2 with h3 | h7
          · rcases hr.dvd_mul.mp h3 with h4 | h5
            · rcases hr.dvd_mul.mp h4 with h2' | h3'
              · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h2')]
              · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h3')]
            · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h5)]
          · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h7)]
        · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow h11)]
      · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 13)).mp (hr.dvd_of_dvd_pow h13)]
    exact hndvd_small r hmem i hrb
  · intro p hp hp7 i
    have hmem : p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
      have := hp.two_le
      interval_cases p
      · simp
      · simp
      · exact absurd hp (by decide)
      · simp
      · exact absurd hp (by decide)
      · simp
    exact hndvd_small p hmem i

/-- Helper: `r ^ k + d` has exact `r`-adic valuation `0` or `e` when `d` is small. -/
private lemma exact_val_pow_sub_add {r E k j i : ℕ} (hr : r.Prime) (hk : 1 ≤ k) (_hE : k < E)
    (hj : j < r ^ k) (hji : j ≤ i) :
    (i = j → r ^ k ∣ (r ^ k - j) + i ∧ ¬ r ^ (k + 1) ∣ (r ^ k - j) + i) ∧
    (i ≠ j → ¬ r ∣ (i - j) → ¬ r ∣ (r ^ k - j) + i) := by
  have hsub : (r ^ k - j) + i = r ^ k + (i - j) := by omega
  constructor
  · rintro rfl
    rw [hsub, Nat.sub_self, add_zero]
    refine ⟨dvd_refl _, fun h => ?_⟩
    have hle := Nat.le_of_dvd (pow_pos hr.pos k) h
    rw [pow_succ] at hle
    have := hr.two_le
    nlinarith [pow_pos hr.pos k]
  · intro _ hndvd hdvd
    rw [hsub] at hdvd
    exact hndvd ((Nat.dvd_add_right (dvd_pow_self r (by omega))).mp hdvd)

private lemma exact_val_pow_sub_add_lt {r k j i : ℕ} (_hr : r.Prime) (hk : 1 ≤ k)
    (hj : j < r ^ k) (hij : i < j) (hndvd : ¬ r ∣ (j - i)) :
    ¬ r ∣ (r ^ k - j) + i := by
  intro hdvd
  have hsum : (r ^ k - j) + i + (j - i) = r ^ k := by omega
  have hrk : r ∣ r ^ k := dvd_pow_self r (by omega)
  exact hndvd ((Nat.dvd_add_right hdvd).mp (hsum.symm ▸ hrk))

private lemma lower_part4_ge_four (hH : HypothesisH) {t : ℕ} (ht : 4 ≤ t) :
    7 ∈ runs (4 * t) := by
  let C : Fin 7 → ℕ := fun i => match i.val with
    | 0 => 3 ^ (2 * t - 1) | 1 => 2 * 11 ^ (t - 1) | 2 => 5 ^ (2 * t - 1)
    | 3 => 2 ^ (t - 1) * 3 | 4 => 7 ^ (2 * t - 1) | 5 => 2 * 13 ^ (t - 1)
    | _ => 3 * 17 ^ (t - 1)
  let M : ℕ := 2 ^ t * 3 ^ (2 * t) * 5 ^ (2 * t) * 7 ^ (2 * t) * 11 ^ t * 13 ^ t * 17 ^ t
  let l : List (ℕ × ℕ) :=
    [(2 ^ t, 2 ^ (t - 1) - 3),
     (3 ^ (2 * t), 3 ^ (2 * t - 1)),
     (5 ^ (2 * t), 5 ^ (2 * t - 1) - 2),
     (7 ^ (2 * t), 7 ^ (2 * t - 1) - 4),
     (11 ^ t, 11 ^ (t - 1) - 1),
     (13 ^ t, 13 ^ (t - 1) - 5),
     (17 ^ t, 17 ^ (t - 1) - 6)]
  have hpw : l.Pairwise (fun a b => Nat.Coprime a.1 b.1) := by
    simp only [l, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, forall_false, implies_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      exact Nat.Coprime.pow _ _ (by decide)
  obtain ⟨c, hc⟩ := exists_crt_list l hpw
  have hc2 : c ≡ 2 ^ (t - 1) - 3 [MOD 2 ^ t] := hc (2 ^ t, 2 ^ (t - 1) - 3) (by simp [l])
  have hc3 : c ≡ 3 ^ (2 * t - 1) [MOD 3 ^ (2 * t)] := hc (3 ^ (2 * t), 3 ^ (2 * t - 1)) (by simp [l])
  have hc5 : c ≡ 5 ^ (2 * t - 1) - 2 [MOD 5 ^ (2 * t)] := hc (5 ^ (2 * t), 5 ^ (2 * t - 1) - 2) (by simp [l])
  have hc7 : c ≡ 7 ^ (2 * t - 1) - 4 [MOD 7 ^ (2 * t)] := hc (7 ^ (2 * t), 7 ^ (2 * t - 1) - 4) (by simp [l])
  have hc11 : c ≡ 11 ^ (t - 1) - 1 [MOD 11 ^ t] := hc (11 ^ t, 11 ^ (t - 1) - 1) (by simp [l])
  have hc13 : c ≡ 13 ^ (t - 1) - 5 [MOD 13 ^ t] := hc (13 ^ t, 13 ^ (t - 1) - 5) (by simp [l])
  have hc17 : c ≡ 17 ^ (t - 1) - 6 [MOD 17 ^ t] := hc (17 ^ t, 17 ^ (t - 1) - 6) (by simp [l])
  have h2_ge : 8 ≤ 2 ^ (t - 1) :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3_ge : 27 ≤ 3 ^ (2 * t - 1) :=
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ (2 * t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h5_ge : 25 ≤ 5 ^ (2 * t - 1) :=
    calc 25 = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ (2 * t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h7_ge : 49 ≤ 7 ^ (2 * t - 1) :=
    calc 49 = 7 ^ 2 := by norm_num
      _ ≤ 7 ^ (2 * t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h11_ge : 11 ≤ 11 ^ (t - 1) :=
    calc 11 = 11 ^ 1 := by norm_num
      _ ≤ 11 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h13_ge : 13 ≤ 13 ^ (t - 1) :=
    calc 13 = 13 ^ 1 := by norm_num
      _ ≤ 13 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h17_ge : 17 ≤ 17 ^ (t - 1) :=
    calc 17 = 17 ^ 1 := by norm_num
      _ ≤ 17 ^ (t - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4_dvd_2t1 : 4 ∣ 2 ^ (t - 1) :=
    (show 4 = 2 ^ 2 by norm_num) ▸ pow_dvd_pow 2 (by omega)
  have h9_dvd_3t1 : 9 ∣ 3 ^ (2 * t - 1) :=
    (show 9 = 3 ^ 2 by norm_num) ▸ pow_dvd_pow 3 (by omega)
  -- Exact valuations at each of the 7 primes for all i < 7
  have hv2_0 : ¬ 2 ∣ c + 0 := (exact_val_of_modEq Nat.prime_two (e := 0) (by omega) hc2 (by simp)
    (by rw [pow_one]; obtain ⟨w, hw⟩ := h4_dvd_2t1; omega)).2
  have hv2_1 : 2 ^ 1 ∣ c + 1 ∧ ¬ 2 ^ 2 ∣ c + 1 :=
    exact_val_of_modEq Nat.prime_two (by omega) hc2
      (by obtain ⟨w, hw⟩ := h4_dvd_2t1; omega) (by obtain ⟨w, hw⟩ := h4_dvd_2t1; omega)
  have hv2_2 : ¬ 2 ∣ c + 2 := (exact_val_of_modEq Nat.prime_two (e := 0) (by omega) hc2 (by simp)
    (by rw [pow_one]; obtain ⟨w, hw⟩ := h4_dvd_2t1; omega)).2
  have hv2_3 : 2 ^ (t - 1) ∣ c + 3 ∧ ¬ 2 ^ t ∣ c + 3 := by
    have h := (exact_val_pow_sub_add Nat.prime_two (by omega) (by omega : t - 1 < t)
      (by omega : 3 < 2 ^ (t - 1)) (le_refl 3)).1 rfl
    rw [show (t - 1) + 1 = t by omega] at h
    simpa [show (t - 1) + 1 = t by omega] using
      exact_val_of_modEq Nat.prime_two (e := t - 1) (by omega) hc2 h.1 (by simpa [show (t - 1) + 1 = t by omega] using h.2)
  have hv2_4 : ¬ 2 ∣ c + 4 := (exact_val_of_modEq Nat.prime_two (e := 0) (by omega) hc2 (by simp)
    (by rw [pow_one]; obtain ⟨w, hw⟩ := h4_dvd_2t1; omega)).2
  have hv2_5 : 2 ^ 1 ∣ c + 5 ∧ ¬ 2 ^ 2 ∣ c + 5 :=
    exact_val_of_modEq Nat.prime_two (by omega) hc2
      (by obtain ⟨w, hw⟩ := h4_dvd_2t1; omega) (by obtain ⟨w, hw⟩ := h4_dvd_2t1; omega)
  have hv2_6 : ¬ 2 ∣ c + 6 := (exact_val_of_modEq Nat.prime_two (e := 0) (by omega) hc2 (by simp)
    (by rw [pow_one]; obtain ⟨w, hw⟩ := h4_dvd_2t1; omega)).2
  have hv3_0 : 3 ^ (2 * t - 1) ∣ c + 0 ∧ ¬ 3 ^ (2 * t) ∣ c + 0 := by
    have h := (exact_val_pow_sub_add (by decide : Nat.Prime 3) (by omega)
      (by omega : 2 * t - 1 < 2 * t) (by omega : 0 < 3 ^ (2 * t - 1)) (le_refl 0)).1 rfl
    simp only [Nat.sub_zero] at h
    simpa [show (2 * t - 1) + 1 = 2 * t by omega] using
      exact_val_of_modEq (by decide : Nat.Prime 3) (e := 2 * t - 1) (by omega) hc3 h.1 h.2
  have hv3_1 : ¬ 3 ∣ c + 1 := (exact_val_of_modEq (by decide : Nat.Prime 3) (e := 0) (by omega) hc3
    (by simp) (by rw [pow_one]; obtain ⟨w, hw⟩ := h9_dvd_3t1; omega)).2
  have hv3_2 : ¬ 3 ∣ c + 2 := (exact_val_of_modEq (by decide : Nat.Prime 3) (e := 0) (by omega) hc3
    (by simp) (by rw [pow_one]; obtain ⟨w, hw⟩ := h9_dvd_3t1; omega)).2
  have hv3_3 : 3 ^ 1 ∣ c + 3 ∧ ¬ 3 ^ 2 ∣ c + 3 :=
    exact_val_of_modEq (by decide : Nat.Prime 3) (by omega) hc3
      (by obtain ⟨w, hw⟩ := h9_dvd_3t1; omega) (by obtain ⟨w, hw⟩ := h9_dvd_3t1; omega)
  have hv3_4 : ¬ 3 ∣ c + 4 := (exact_val_of_modEq (by decide : Nat.Prime 3) (e := 0) (by omega) hc3
    (by simp) (by rw [pow_one]; obtain ⟨w, hw⟩ := h9_dvd_3t1; omega)).2
  have hv3_5 : ¬ 3 ∣ c + 5 := (exact_val_of_modEq (by decide : Nat.Prime 3) (e := 0) (by omega) hc3
    (by simp) (by rw [pow_one]; obtain ⟨w, hw⟩ := h9_dvd_3t1; omega)).2
  have hv3_6 : 3 ^ 1 ∣ c + 6 ∧ ¬ 3 ^ 2 ∣ c + 6 :=
    exact_val_of_modEq (by decide : Nat.Prime 3) (by omega) hc3
      (by obtain ⟨w, hw⟩ := h9_dvd_3t1; omega) (by obtain ⟨w, hw⟩ := h9_dvd_3t1; omega)
  -- Helper for single-hit primes 5, 7, 11, 13, 17
  have single_hit : ∀ {r k j : ℕ}, r.Prime → 1 ≤ k → j < r ^ k →
      c ≡ r ^ k - j [MOD r ^ (k + 1)] →
      (r ^ k ∣ c + j ∧ ¬ r ^ (k + 1) ∣ c + j) ∧
      (∀ i < 7, i ≠ j → (j ≤ i → ¬ r ∣ i - j) → (i < j → ¬ r ∣ j - i) → ¬ r ∣ c + i) := by
    intro r k j hr hk hj hmod
    constructor
    · have h := (exact_val_pow_sub_add hr hk (by omega : k < k + 1) hj (le_refl j)).1 rfl
      exact exact_val_of_modEq hr (by omega) hmod h.1 h.2
    · intro i _ hne hge hlt
      by_cases hij : j ≤ i
      · have hnd := (exact_val_pow_sub_add hr hk (by omega : k < k + 1) hj hij).2 hne (hge hij)
        simpa using (exact_val_of_modEq hr (e := 0) (by omega) hmod (by simp) (by simpa using hnd)).2
      · have hnd := exact_val_pow_sub_add_lt hr hk hj (by omega) (hlt (by omega))
        simpa using (exact_val_of_modEq hr (e := 0) (by omega) hmod (by simp) (by simpa using hnd)).2
  have hv5 := single_hit (by decide : Nat.Prime 5) (k := 2 * t - 1) (j := 2) (by omega) (by omega)
    (by simpa [show (2 * t - 1) + 1 = 2 * t by omega] using hc5)
  have hv7 := single_hit (by decide : Nat.Prime 7) (k := 2 * t - 1) (j := 4) (by omega) (by omega)
    (by simpa [show (2 * t - 1) + 1 = 2 * t by omega] using hc7)
  have hv11 := single_hit (by decide : Nat.Prime 11) (k := t - 1) (j := 1) (by omega) (by omega)
    (by simpa [show (t - 1) + 1 = t by omega] using hc11)
  have hv13 := single_hit (by decide : Nat.Prime 13) (k := t - 1) (j := 5) (by omega) (by omega)
    (by simpa [show (t - 1) + 1 = t by omega] using hc13)
  have hv17 := single_hit (by decide : Nat.Prime 17) (k := t - 1) (j := 6) (by omega) (by omega)
    (by simpa [show (t - 1) + 1 = t by omega] using hc17)
  have hC_dvd_c : ∀ i : Fin 7, C i ∣ c + i.val := by
    intro i; fin_cases i <;> dsimp [C]
    · exact hv3_0.1
    · exact ((by decide : Nat.Coprime 2 11).pow_right _).mul_dvd_of_dvd_of_dvd
        (by simpa using hv2_1.1) hv11.1.1
    · exact hv5.1.1
    · exact ((by decide : Nat.Coprime 2 3).pow_left _).mul_dvd_of_dvd_of_dvd
        hv2_3.1 (by simpa using hv3_3.1)
    · exact hv7.1.1
    · exact ((by decide : Nat.Coprime 2 13).pow_right _).mul_dvd_of_dvd_of_dvd
        (by simpa using hv2_5.1) hv13.1.1
    · exact ((by decide : Nat.Coprime 3 17).pow_right _).mul_dvd_of_dvd_of_dvd
        (by simpa using hv3_6.1) hv17.1.1
  have hndvd_small : ∀ r ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), ∀ i : Fin 7,
      ¬ r ∣ (c + i.val) / C i := by
    intro r hr i hdiv
    have hmul : C i * ((c + i.val) / C i) = c + i.val := Nat.mul_div_cancel' (hC_dvd_c i)
    have hstep : ∀ {e : ℕ}, r ^ e ∣ C i → ¬ r ^ (e + 1) ∣ c + i.val → False := by
      intro e hreC hnd
      apply hnd
      rw [← hmul, pow_succ]
      exact mul_dvd_mul hreC hdiv
    have hstep0 : ¬ r ∣ c + i.val → False := fun hnd => hnd (hdiv.trans ⟨C i, by linarith⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases i
    · exact hstep0 hv2_0
    · exact hstep (e := 1) (by simp [C]) hv2_1.2
    · exact hstep0 hv2_2
    · exact hstep (e := t - 1) (by simp [C]) (by simpa [show (t - 1) + 1 = t by omega] using hv2_3.2)
    · exact hstep0 hv2_4
    · exact hstep (e := 1) (by simp [C]) hv2_5.2
    · exact hstep0 hv2_6
    · exact hstep (e := 2 * t - 1) (by simp [C]) (by simpa [show (2 * t - 1) + 1 = 2 * t by omega] using hv3_0.2)
    · exact hstep0 hv3_1
    · exact hstep0 hv3_2
    · exact hstep (e := 1) (by simp [C]) hv3_3.2
    · exact hstep0 hv3_4
    · exact hstep0 hv3_5
    · exact hstep (e := 1) (by simp [C]) hv3_6.2
    · exact hstep0 (hv5.2 0 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv5.2 1 (by omega) (by decide) (by omega) (by decide))
    · exact hstep (e := 2 * t - 1) (by simp [C]) hv5.1.2
    · exact hstep0 (hv5.2 3 (by omega) (by decide) (by decide) (by omega))
    · exact hstep0 (hv5.2 4 (by omega) (by decide) (by decide) (by omega))
    · exact hstep0 (hv5.2 5 (by omega) (by decide) (by decide) (by omega))
    · exact hstep0 (hv5.2 6 (by omega) (by decide) (by decide) (by omega))
    · exact hstep0 (hv7.2 0 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv7.2 1 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv7.2 2 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv7.2 3 (by omega) (by decide) (by omega) (by decide))
    · exact hstep (e := 2 * t - 1) (by simp [C]) hv7.1.2
    · exact hstep0 (hv7.2 5 (by omega) (by decide) (by decide) (by omega))
    · exact hstep0 (hv7.2 6 (by omega) (by decide) (by decide) (by omega))
    · exact hstep0 (hv11.2 0 (by omega) (by decide) (by omega) (by decide))
    · exact hstep (e := t - 1) (by simp [C]) hv11.1.2
    · exact hstep0 (hv11.2 2 (by omega) (by decide) (by decide) (by omega))
    · exact hstep0 (hv11.2 3 (by omega) (by decide) (by decide) (by omega))
    · exact hstep0 (hv11.2 4 (by omega) (by decide) (by decide) (by omega))
    · exact hstep0 (hv11.2 5 (by omega) (by decide) (by decide) (by omega))
    · exact hstep0 (hv11.2 6 (by omega) (by decide) (by decide) (by omega))
    · exact hstep0 (hv13.2 0 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv13.2 1 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv13.2 2 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv13.2 3 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv13.2 4 (by omega) (by decide) (by omega) (by decide))
    · exact hstep (e := t - 1) (by simp [C]) hv13.1.2
    · exact hstep0 (hv13.2 6 (by omega) (by decide) (by decide) (by omega))
    · exact hstep0 (hv17.2 0 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv17.2 1 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv17.2 2 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv17.2 3 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv17.2 4 (by omega) (by decide) (by omega) (by decide))
    · exact hstep0 (hv17.2 5 (by omega) (by decide) (by omega) (by decide))
    · exact hstep (e := t - 1) (by simp [C]) hv17.1.2
  have hC_dvd_M : ∀ i : Fin 7, C i ∣ M := by
    intro i; fin_cases i <;> dsimp [C, M]
    · exact (pow_dvd_pow 3 (by omega : 2 * t - 1 ≤ 2 * t)).trans
        ⟨2 ^ t * 5 ^ (2 * t) * 7 ^ (2 * t) * 11 ^ t * 13 ^ t * 17 ^ t, by ring⟩
    · exact (mul_dvd_mul (dvd_pow_self 2 (n := t) (by omega)) (pow_dvd_pow 11 (by omega : t - 1 ≤ t))).trans
        ⟨3 ^ (2 * t) * 5 ^ (2 * t) * 7 ^ (2 * t) * 13 ^ t * 17 ^ t, by ring⟩
    · exact (pow_dvd_pow 5 (by omega : 2 * t - 1 ≤ 2 * t)).trans
        ⟨2 ^ t * 3 ^ (2 * t) * 7 ^ (2 * t) * 11 ^ t * 13 ^ t * 17 ^ t, by ring⟩
    · exact (mul_dvd_mul (pow_dvd_pow 2 (by omega : t - 1 ≤ t)) (dvd_pow_self 3 (n := 2 * t) (by omega))).trans
        ⟨5 ^ (2 * t) * 7 ^ (2 * t) * 11 ^ t * 13 ^ t * 17 ^ t, by ring⟩
    · exact (pow_dvd_pow 7 (by omega : 2 * t - 1 ≤ 2 * t)).trans
        ⟨2 ^ t * 3 ^ (2 * t) * 5 ^ (2 * t) * 11 ^ t * 13 ^ t * 17 ^ t, by ring⟩
    · exact (mul_dvd_mul (dvd_pow_self 2 (n := t) (by omega)) (pow_dvd_pow 13 (by omega : t - 1 ≤ t))).trans
        ⟨3 ^ (2 * t) * 5 ^ (2 * t) * 7 ^ (2 * t) * 11 ^ t * 17 ^ t, by ring⟩
    · exact (mul_dvd_mul (dvd_pow_self 3 (n := 2 * t) (by omega)) (pow_dvd_pow 17 (by omega : t - 1 ≤ t))).trans
        ⟨2 ^ t * 5 ^ (2 * t) * 7 ^ (2 * t) * 11 ^ t * 13 ^ t, by ring⟩
  refine linear_run_of_hypothesisH hH (by decide) (by positivity) C ?_ ?_ hC_dvd_M hC_dvd_c ?_ ?_
  · intro i; fin_cases i <;> simp [C] <;> positivity
  · intro i; fin_cases i
    · change (3 ^ (2 * t - 1)).divisors.card * 2 = 4 * t
      rw [card_divisors_prime_pow (by decide : Nat.Prime 3)]; omega
    · change (2 * 11 ^ (t - 1)).divisors.card * 2 = 4 * t
      rw [((by decide : Nat.Coprime 2 11).pow_right _).card_divisors_mul,
        (by decide : (2 : ℕ).divisors.card = 2), card_divisors_prime_pow (by decide : Nat.Prime 11)]; omega
    · change (5 ^ (2 * t - 1)).divisors.card * 2 = 4 * t
      rw [card_divisors_prime_pow (by decide : Nat.Prime 5)]; omega
    · change (2 ^ (t - 1) * 3).divisors.card * 2 = 4 * t
      rw [((by decide : Nat.Coprime 2 3).pow_left _).card_divisors_mul,
        card_divisors_prime_pow (by decide : Nat.Prime 2), (by decide : (3 : ℕ).divisors.card = 2)]; omega
    · change (7 ^ (2 * t - 1)).divisors.card * 2 = 4 * t
      rw [card_divisors_prime_pow (by decide : Nat.Prime 7)]; omega
    · change (2 * 13 ^ (t - 1)).divisors.card * 2 = 4 * t
      rw [((by decide : Nat.Coprime 2 13).pow_right _).card_divisors_mul,
        (by decide : (2 : ℕ).divisors.card = 2), card_divisors_prime_pow (by decide : Nat.Prime 13)]; omega
    · change (3 * 17 ^ (t - 1)).divisors.card * 2 = 4 * t
      rw [((by decide : Nat.Coprime 3 17).pow_right _).card_divisors_mul,
        (by decide : (3 : ℕ).divisors.card = 2), card_divisors_prime_pow (by decide : Nat.Prime 17)]; omega
  · intro i
    refine Nat.coprime_of_dvd fun r hr hrm hrb => ?_
    have hrM : r ∣ M := hrm.trans (Nat.div_dvd_of_dvd (hC_dvd_M i))
    have hmem : r ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) := by
      rcases hr.dvd_mul.mp hrM with h1 | h17
      · rcases hr.dvd_mul.mp h1 with h2 | h13
        · rcases hr.dvd_mul.mp h2 with h3 | h11
          · rcases hr.dvd_mul.mp h3 with h4 | h7
            · rcases hr.dvd_mul.mp h4 with h5 | h5'
              · rcases hr.dvd_mul.mp h5 with h2' | h3'
                · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h2')]
                · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h3')]
              · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h5')]
            · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h7)]
          · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow h11)]
        · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 13)).mp (hr.dvd_of_dvd_pow h13)]
      · simp [(Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 17)).mp (hr.dvd_of_dvd_pow h17)]
    exact hndvd_small r hmem i hrb
  · intro p hp hp7 i
    have hmem : p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) := by
      have := hp.two_le
      interval_cases p
      · simp
      · simp
      · exact absurd hp (by decide)
      · simp
      · exact absurd hp (by decide)
      · simp
    exact hndvd_small p hmem i

/-! ### Section 8: Lower bound for Part 3 (`5 ∈ runs (6 * p)`, odd prime `p`) -/

/-- Hensel lifting for `α * u^2 + β ≡ 0 (mod r^e)` with exact valuation `e`. -/
private lemma hensel_quad_exact {r : ℕ} (hr : r.Prime) (α β : ℤ) {u₀ : ℕ}
    (hdiv0 : (r : ℤ) ∣ α * (u₀ : ℤ) ^ 2 + β)
    (hderiv : ¬ (r : ℤ) ∣ 2 * α * (u₀ : ℤ)) (e : ℕ) (he : 1 ≤ e) :
    ∃ u : ℕ, u ≡ u₀ [MOD r] ∧
      (r : ℤ) ^ e ∣ α * (u : ℤ) ^ 2 + β ∧
      ¬ (r : ℤ) ^ (e + 1) ∣ α * (u : ℤ) ^ 2 + β := by
  -- First lift to exact divisibility by r^e (maybe also r^(e+1))
  have lift_ge : ∀ k : ℕ, 1 ≤ k → ∃ u : ℕ, u ≡ u₀ [MOD r] ∧ (r : ℤ) ^ k ∣ α * (u : ℤ) ^ 2 + β := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; exact ⟨u₀, Nat.ModEq.refl _, by simpa using hdiv0⟩
      · obtain ⟨u, hu_mod, hu_div⟩ := ih (by omega)
        obtain ⟨q, hq⟩ := hu_div
        have hu_deriv : ¬ (r : ℤ) ∣ 2 * α * (u : ℤ) := by
          intro h
          apply hderiv
          have hmod_z : (u : ℤ) ≡ (u₀ : ℤ) [ZMOD r] := Int.natCast_modEq_iff.mpr hu_mod
          have h1 : 2 * α * (u : ℤ) ≡ 2 * α * (u₀ : ℤ) [ZMOD r] := hmod_z.mul_left _
          exact Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr h))
        -- Solve 2 * α * u * t + q ≡ 0 (mod r) using ZMod r
        have : Fact r.Prime := ⟨hr⟩
        let dZ : ZMod r := ((2 * α * (u : ℤ)) : ℤ)
        have hunit : dZ ≠ 0 := by
          intro hz
          exact hu_deriv ((ZMod.intCast_zmod_eq_zero_iff_dvd (2 * α * (u : ℤ)) r).mp hz)
        let tz : ZMod r := -(q : ZMod r) * dZ⁻¹
        let t : ℕ := tz.val
        refine ⟨u + t * r ^ m, ?_, ?_⟩
        · have hrm : r ∣ r ^ m := dvd_pow_self r (by omega)
          have : u + t * r ^ m ≡ u [MOD r] := by
            rw [Nat.modEq_iff_dvd]
            exact ⟨-(t * (r ^ m / r) : ℤ), by
              have hdiv : r * (r ^ m / r) = r ^ m := Nat.mul_div_cancel' hrm
              push_cast; nlinarith⟩
          exact this.trans hu_mod
        · have hkey : ((q + 2 * α * (u : ℤ) * (t : ℤ) : ℤ) : ZMod r) = 0 := by
            have hcast : ((q + 2 * α * (u : ℤ) * (t : ℤ) : ℤ) : ZMod r) =
                (q : ZMod r) + dZ * tz := by
              simp only [dZ, t, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
            rw [hcast]
            simp only [tz]
            calc (q : ZMod r) + dZ * (-(q : ZMod r) * dZ⁻¹)
                = (q : ZMod r) - (q : ZMod r) * (dZ * dZ⁻¹) := by ring
              _ = (q : ZMod r) - (q : ZMod r) * 1 := by rw [mul_inv_cancel₀ hunit]
              _ = 0 := by ring
          have hdvd_r : (r : ℤ) ∣ q + 2 * α * (u : ℤ) * (t : ℤ) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hkey
          obtain ⟨s, hs⟩ := hdvd_r
          have hexp : α * ((u + t * r ^ m : ℕ) : ℤ) ^ 2 + β =
              (r : ℤ) ^ (m + 1) * (s + α * (t : ℤ) ^ 2 * (r : ℤ) ^ (m - 1)) := by
            have hm1 : (r : ℤ) ^ m * (r : ℤ) ^ m = (r : ℤ) ^ (m + 1) * (r : ℤ) ^ (m - 1) := by
              rw [← pow_add, ← pow_add]
              congr 1; omega
            push_cast
            calc α * ((u : ℤ) + (t : ℤ) * (r : ℤ) ^ m) ^ 2 + β
                = (α * (u : ℤ) ^ 2 + β) + 2 * α * (u : ℤ) * (t : ℤ) * (r : ℤ) ^ m +
                    α * (t : ℤ) ^ 2 * ((r : ℤ) ^ m * (r : ℤ) ^ m) := by ring
              _ = (r : ℤ) ^ m * (q + 2 * α * (u : ℤ) * (t : ℤ)) +
                    α * (t : ℤ) ^ 2 * ((r : ℤ) ^ (m + 1) * (r : ℤ) ^ (m - 1)) := by
                  rw [hq, hm1]; ring
              _ = (r : ℤ) ^ m * ((r : ℤ) * s) +
                    α * (t : ℤ) ^ 2 * ((r : ℤ) ^ (m + 1) * (r : ℤ) ^ (m - 1)) := by rw [hs]
              _ = (r : ℤ) ^ (m + 1) * (s + α * (t : ℤ) ^ 2 * (r : ℤ) ^ (m - 1)) := by
                  rw [pow_succ]; ring
          exact ⟨_, hexp⟩
  obtain ⟨u, hu_mod, hu_div⟩ := lift_ge e he
  by_cases hnot : ¬ (r : ℤ) ^ (e + 1) ∣ α * (u : ℤ) ^ 2 + β
  · exact ⟨u, hu_mod, hu_div, hnot⟩
  · push Not at hnot
    -- Shift u by r^e to get exact valuation e
    obtain ⟨q, hq⟩ := hnot
    have hu_deriv : ¬ (r : ℤ) ∣ 2 * α * (u : ℤ) := by
      intro h
      apply hderiv
      have hmod_z : (u : ℤ) ≡ (u₀ : ℤ) [ZMOD r] := Int.natCast_modEq_iff.mpr hu_mod
      have h1 : 2 * α * (u : ℤ) ≡ 2 * α * (u₀ : ℤ) [ZMOD r] := hmod_z.mul_left _
      exact Int.modEq_zero_iff_dvd.mp (h1.symm.trans (Int.modEq_zero_iff_dvd.mpr h))
    refine ⟨u + r ^ e, ?_, ?_, ?_⟩
    · have hre : r ∣ r ^ e := dvd_pow_self r (by omega)
      have : u + r ^ e ≡ u [MOD r] := by
        rw [Nat.modEq_iff_dvd]
        exact ⟨-((r ^ e / r : ℕ) : ℤ), by
          have := Nat.mul_div_cancel' hre; push_cast; nlinarith⟩
      exact this.trans hu_mod
    · have hexp : α * ((u + r ^ e : ℕ) : ℤ) ^ 2 + β =
          (r : ℤ) ^ e * ((r : ℤ) * q + 2 * α * (u : ℤ) + α * (r : ℤ) ^ e) := by
        push_cast
        calc α * ((u : ℤ) + (r : ℤ) ^ e) ^ 2 + β
            = (α * (u : ℤ) ^ 2 + β) + 2 * α * (u : ℤ) * (r : ℤ) ^ e +
                α * ((r : ℤ) ^ e * (r : ℤ) ^ e) := by ring
          _ = (r : ℤ) ^ (e + 1) * q + 2 * α * (u : ℤ) * (r : ℤ) ^ e +
                α * ((r : ℤ) ^ e * (r : ℤ) ^ e) := by rw [hq]
          _ = (r : ℤ) ^ e * ((r : ℤ) * q + 2 * α * (u : ℤ) + α * (r : ℤ) ^ e) := by
              rw [pow_succ]; ring
      exact ⟨_, hexp⟩
    · intro hdiv1
      have hexp : α * ((u + r ^ e : ℕ) : ℤ) ^ 2 + β =
          (r : ℤ) ^ e * ((r : ℤ) * q + 2 * α * (u : ℤ) + α * (r : ℤ) ^ e) := by
        push_cast
        calc α * ((u : ℤ) + (r : ℤ) ^ e) ^ 2 + β
            = (α * (u : ℤ) ^ 2 + β) + 2 * α * (u : ℤ) * (r : ℤ) ^ e +
                α * ((r : ℤ) ^ e * (r : ℤ) ^ e) := by ring
          _ = (r : ℤ) ^ (e + 1) * q + 2 * α * (u : ℤ) * (r : ℤ) ^ e +
                α * ((r : ℤ) ^ e * (r : ℤ) ^ e) := by rw [hq]
          _ = (r : ℤ) ^ e * ((r : ℤ) * q + 2 * α * (u : ℤ) + α * (r : ℤ) ^ e) := by
              rw [pow_succ]; ring
      rw [hexp, pow_succ] at hdiv1
      have hr_ne0 : (r : ℤ) ^ e ≠ 0 := by have := hr.ne_zero; positivity
      have hdvd_r : (r : ℤ) ∣ (r : ℤ) * q + 2 * α * (u : ℤ) + α * (r : ℤ) ^ e :=
        (mul_dvd_mul_iff_left hr_ne0).mp hdiv1
      have hre : (r : ℤ) ∣ α * (r : ℤ) ^ e := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) α
      have h1 : (r : ℤ) ∣ (r : ℤ) * q + 2 * α * (u : ℤ) := (dvd_add_left hre).mp hdvd_r
      have h2 : (r : ℤ) ∣ 2 * α * (u : ℤ) := (dvd_add_right (dvd_mul_right _ _)).mp h1
      exact hu_deriv h2

private lemma two_not_rat_sq (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have h1 : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hrat : (r.num : ℚ) = r * (r.den : ℚ) := by
      have hnd := Rat.num_div_den r
      calc (r.num : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * (r.den : ℚ) := (div_mul_cancel₀ _ hden).symm
        _ = r * (r.den : ℚ) := by rw [hnd]
    calc (r.num : ℚ) ^ 2 = (r * (r.den : ℚ)) ^ 2 := by rw [hrat]
      _ = r ^ 2 * (r.den : ℚ) ^ 2 := by ring
      _ = 2 * (r.den : ℚ) ^ 2 := by rw [h]
  have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
    have hint : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast h1
    have h2 : (r.num.natAbs : ℤ) ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]; exact hint
    exact_mod_cast h2
  have h2num : 2 ∣ r.num.natAbs :=
    Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨r.den ^ 2, hnat⟩
  have ⟨k, hk⟩ := h2num
  rw [hk] at hnat
  have h2den : 2 ∣ r.den :=
    Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨k ^ 2, by nlinarith⟩
  have hg := Nat.dvd_gcd h2num h2den
  rw [r.reduced] at hg
  omega

private lemma quad_eval_mod_eq {r e E c u : ℕ} {α β : ℤ} (he : e < E)
    (hmod : c ≡ u [MOD r ^ E])
    (hdvd : (r : ℤ) ^ e ∣ α * (u : ℤ) ^ 2 + β)
    (hndvd : ¬ (r : ℤ) ^ (e + 1) ∣ α * (u : ℤ) ^ 2 + β) :
    (r : ℤ) ^ e ∣ α * (c : ℤ) ^ 2 + β ∧ ¬ (r : ℤ) ^ (e + 1) ∣ α * (c : ℤ) ^ 2 + β := by
  have hcz : (c : ℤ) ≡ (u : ℤ) [ZMOD (r : ℤ) ^ E] := by
    simpa using Int.natCast_modEq_iff.mpr hmod
  have hval : α * (c : ℤ) ^ 2 + β ≡ α * (u : ℤ) ^ 2 + β [ZMOD (r : ℤ) ^ E] :=
    ((hcz.pow 2).mul_left α).add_right β
  have hre : (r : ℤ) ^ e ∣ (r : ℤ) ^ E := pow_dvd_pow (r : ℤ) (by omega)
  have hre1 : (r : ℤ) ^ (e + 1) ∣ (r : ℤ) ^ E := pow_dvd_pow (r : ℤ) (by omega)
  constructor
  · exact Int.modEq_zero_iff_dvd.mp ((hval.of_dvd hre).trans (Int.modEq_zero_iff_dvd.mpr hdvd))
  · intro h
    exact hndvd (Int.modEq_zero_iff_dvd.mp
      ((hval.of_dvd hre1).symm.trans (Int.modEq_zero_iff_dvd.mpr h)))

private lemma quad_eval_ndvd_of_mod {r E c u : ℕ} {α β : ℤ} (hE : 1 ≤ E)
    (hmod : c ≡ u [MOD r ^ E])
    (hndvd : ¬ (r : ℤ) ∣ α * (u : ℤ) ^ 2 + β) :
    ¬ (r : ℤ) ∣ α * (c : ℤ) ^ 2 + β := by
  have h := (quad_eval_mod_eq (e := 0) (by omega) hmod (by simp) (by simpa using hndvd)).2
  simpa using h

private lemma lower_part3_crt {p k : ℕ} (hp3 : 3 ≤ p) (hk_eq : p - 1 = 2 * k) :
    ∃ c : ℕ, 1 ≤ c ∧
      (17 ^ (p - 1) * 23 ^ 2 ∣ 2 * c ^ 2 - 1) ∧
      (11 ^ k ∣ c) ∧
      (3 ^ 2 * 19 ^ (p - 1) ∣ 2 * c ^ 2 + 1) ∧
      (2 * 13 ^ (p - 1) ∣ c ^ 2 + 1) ∧
      (5 ^ 2 * 29 ^ (p - 1) ∣ 2 * c ^ 2 + 3) ∧
      (∀ r ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ),
        ¬ r ∣ (2 * c ^ 2 - 1) / (17 ^ (p - 1) * 23 ^ 2) ∧
        ¬ r ∣ c / 11 ^ k ∧
        ¬ r ∣ (2 * c ^ 2 + 1) / (3 ^ 2 * 19 ^ (p - 1)) ∧
        ¬ r ∣ (c ^ 2 + 1) / (2 * 13 ^ (p - 1)) ∧
        ¬ r ∣ (2 * c ^ 2 + 3) / (5 ^ 2 * 29 ^ (p - 1))) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨u17, hu17_mod, hu17_dvd, hu17_ndvd⟩ :=
    hensel_quad_exact (by decide : Nat.Prime 17) 2 (-1) (u₀ := 3) (by decide) (by decide) (p - 1) (by omega)
  obtain ⟨u23, hu23_mod, hu23_dvd, hu23_ndvd⟩ :=
    hensel_quad_exact (by decide : Nat.Prime 23) 2 (-1) (u₀ := 9) (by decide) (by decide) 2 (by omega)
  obtain ⟨u19, hu19_mod, hu19_dvd, hu19_ndvd⟩ :=
    hensel_quad_exact (by decide : Nat.Prime 19) 2 1 (u₀ := 3) (by decide) (by decide) (p - 1) (by omega)
  obtain ⟨u13, hu13_mod, hu13_dvd, hu13_ndvd⟩ :=
    hensel_quad_exact (by decide : Nat.Prime 13) 1 1 (u₀ := 5) (by decide) (by decide) (p - 1) (by omega)
  obtain ⟨u29, hu29_mod, hu29_dvd, hu29_ndvd⟩ :=
    hensel_quad_exact (by decide : Nat.Prime 29) 2 3 (u₀ := 10) (by decide) (by decide) (p - 1) (by omega)
  let l : List (ℕ × ℕ) :=
    [(2 ^ 2, 1), (3 ^ 3, 2), (5 ^ 3, 6), (7 ^ 1, 1), (11 ^ (k + 1), 11 ^ k),
     (13 ^ p, u13), (17 ^ p, u17), (19 ^ p, u19), (23 ^ 3, u23), (29 ^ p, u29)]
  have hpw : l.Pairwise (fun a b => Nat.Coprime a.1 b.1) := by
    simp only [l, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, forall_false, implies_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_⟩,
      ⟨?_, ?_⟩, ?_⟩ <;> exact Nat.Coprime.pow _ _ (by decide)
  obtain ⟨c, hc⟩ := exists_crt_list l hpw
  have hc2 : c ≡ 1 [MOD 2 ^ 2] := hc (2 ^ 2, 1) (by simp [l])
  have hc3 : c ≡ 2 [MOD 3 ^ 3] := hc (3 ^ 3, 2) (by simp [l])
  have hc5 : c ≡ 6 [MOD 5 ^ 3] := hc (5 ^ 3, 6) (by simp [l])
  have hc7 : c ≡ 1 [MOD 7 ^ 1] := hc (7 ^ 1, 1) (by simp [l])
  have hc11 : c ≡ 11 ^ k [MOD 11 ^ (k + 1)] := hc (11 ^ (k + 1), 11 ^ k) (by simp [l])
  have hc13 : c ≡ u13 [MOD 13 ^ p] := hc (13 ^ p, u13) (by simp [l])
  have hc17 : c ≡ u17 [MOD 17 ^ p] := hc (17 ^ p, u17) (by simp [l])
  have hc19 : c ≡ u19 [MOD 19 ^ p] := hc (19 ^ p, u19) (by simp [l])
  have hc23 : c ≡ u23 [MOD 23 ^ 3] := hc (23 ^ 3, u23) (by simp [l])
  have hc29 : c ≡ u29 [MOD 29 ^ p] := hc (29 ^ p, u29) (by simp [l])
  have hc_pos : 1 ≤ c := by
    have : c % 4 = 1 := hc2
    omega
  have hmod11 : c ≡ 0 [MOD 11 ^ 1] := by
    have h1 : c ≡ 11 ^ k [MOD 11] := hc11.of_dvd (dvd_pow_self 11 (by omega))
    exact h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 11 (by omega)))
  have hmod13 : c ≡ 5 [MOD 13 ^ 1] :=
    (hc13.of_dvd (dvd_pow_self 13 (by omega))).trans hu13_mod
  have hmod17 : c ≡ 3 [MOD 17 ^ 1] :=
    (hc17.of_dvd (dvd_pow_self 17 (by omega))).trans hu17_mod
  have hmod19 : c ≡ 3 [MOD 19 ^ 1] :=
    (hc19.of_dvd (dvd_pow_self 19 (by omega))).trans hu19_mod
  have hmod23 : c ≡ 9 [MOD 23 ^ 1] :=
    (hc23.of_dvd (dvd_pow_self 23 (by omega))).trans hu23_mod
  have hmod29 : c ≡ 10 [MOD 29 ^ 1] :=
    (hc29.of_dvd (dvd_pow_self 29 (by omega))).trans hu29_mod
  let C0 : ℕ := 17 ^ (p - 1) * 23 ^ 2
  let C1 : ℕ := 11 ^ k
  let C2 : ℕ := 3 ^ 2 * 19 ^ (p - 1)
  let C3 : ℕ := 2 * 13 ^ (p - 1)
  let C4 : ℕ := 5 ^ 2 * 29 ^ (p - 1)
  have hc2_ge1 : 1 ≤ c ^ 2 := Nat.one_le_pow 2 c hc_pos
  have hV0_z : ((2 * c ^ 2 - 1 : ℕ) : ℤ) = 2 * (c : ℤ) ^ 2 + (-1) := by
    rw [Int.natCast_sub (by omega)]; push_cast; ring
  have hV2_z : ((2 * c ^ 2 + 1 : ℕ) : ℤ) = 2 * (c : ℤ) ^ 2 + 1 := by push_cast; ring
  have hV3_z : ((c ^ 2 + 1 : ℕ) : ℤ) = 1 * (c : ℤ) ^ 2 + 1 := by push_cast; ring
  have hV4_z : ((2 * c ^ 2 + 3 : ℕ) : ℤ) = 2 * (c : ℤ) ^ 2 + 3 := by push_cast; ring
  have hC0_dvd : C0 ∣ 2 * c ^ 2 - 1 := by
    have h17 := (quad_eval_mod_eq (by omega) hc17 hu17_dvd hu17_ndvd).1
    have h23 := (quad_eval_mod_eq (by omega) hc23 hu23_dvd hu23_ndvd).1
    rw [← hV0_z] at h17 h23
    exact ((by decide : Nat.Coprime 17 23).pow _ _).mul_dvd_of_dvd_of_dvd
      (by exact_mod_cast h17) (by exact_mod_cast h23)
  have hC1_dvd : C1 ∣ c := by
    have h := hc11.of_dvd (pow_dvd_pow 11 (by omega : k ≤ k + 1))
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hC1_ndvd : ¬ 11 ^ (k + 1) ∣ c := by
    intro h
    have h0 := hc11.symm.trans (Nat.modEq_zero_iff_dvd.mpr h)
    have hd := Nat.modEq_zero_iff_dvd.mp h0
    have hle := Nat.le_of_dvd (by positivity) hd
    rw [pow_succ] at hle
    nlinarith [pow_pos (by decide : 0 < 11) k]
  have hC2_dvd : C2 ∣ 2 * c ^ 2 + 1 := by
    have h3 := (quad_eval_mod_eq (r := 3) (e := 2) (E := 3) (α := 2) (β := 1) (by omega) hc3
      (by decide) (by decide)).1
    have h19 := (quad_eval_mod_eq (by omega) hc19 hu19_dvd hu19_ndvd).1
    rw [← hV2_z] at h3 h19
    exact ((by decide : Nat.Coprime 3 19).pow _ _).mul_dvd_of_dvd_of_dvd
      (by exact_mod_cast h3) (by exact_mod_cast h19)
  have hC3_dvd : C3 ∣ c ^ 2 + 1 := by
    have h2 := (quad_eval_mod_eq (r := 2) (e := 1) (E := 2) (α := 1) (β := 1) (by omega) hc2
      (by decide) (by decide)).1
    have h13 := (quad_eval_mod_eq (by omega) hc13 hu13_dvd hu13_ndvd).1
    rw [← hV3_z] at h2 h13
    exact ((by decide : Nat.Coprime 2 13).pow_right _).mul_dvd_of_dvd_of_dvd
      (by simpa using (show (2 : ℕ) ^ 1 ∣ c ^ 2 + 1 by exact_mod_cast h2)) (by exact_mod_cast h13)
  have hC4_dvd : C4 ∣ 2 * c ^ 2 + 3 := by
    have h5 := (quad_eval_mod_eq (r := 5) (e := 2) (E := 3) (α := 2) (β := 3) (by omega) hc5
      (by decide) (by decide)).1
    have h29 := (quad_eval_mod_eq (by omega) hc29 hu29_dvd hu29_ndvd).1
    rw [← hV4_z] at h5 h29
    exact ((by decide : Nat.Coprime 5 29).pow _ _).mul_dvd_of_dvd_of_dvd
      (by exact_mod_cast h5) (by exact_mod_cast h29)
  let d0 := (2 * c ^ 2 - 1) / C0
  let d1 := c / C1
  let d2 := (2 * c ^ 2 + 1) / C2
  let d3 := (c ^ 2 + 1) / C3
  let d4 := (2 * c ^ 2 + 3) / C4
  let P10 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}
  have hndvd_d0 : ∀ r ∈ P10, ¬ r ∣ d0 := by
    intro r hr hd
    have hmul : C0 * d0 = 2 * c ^ 2 - 1 := Nat.mul_div_cancel' hC0_dvd
    have hdV : (r : ℤ) ∣ 2 * (c : ℤ) ^ 2 + (-1) := by
      rw [← hV0_z]; exact_mod_cast hd.trans ⟨C0, hmul.symm.trans (mul_comm _ _)⟩
    simp only [P10, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact quad_eval_ndvd_of_mod (by omega) hc2 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hc3 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hc5 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hc7 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod11 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod13 (by decide) hdV
    · have hpow_n : 17 ^ (p - 1 + 1) ∣ 2 * c ^ 2 - 1 := by
        rw [← hmul, pow_succ]; exact mul_dvd_mul (dvd_mul_right (17 ^ (p - 1)) _) hd
      have hpow : (17 : ℤ) ^ (p - 1 + 1) ∣ 2 * (c : ℤ) ^ 2 + (-1) := by
        rw [← hV0_z]; exact_mod_cast hpow_n
      exact (quad_eval_mod_eq (by omega) hc17 hu17_dvd hu17_ndvd).2 hpow
    · exact quad_eval_ndvd_of_mod (by omega) hmod19 (by decide) hdV
    · have hpow_n : 23 ^ 3 ∣ 2 * c ^ 2 - 1 := by
        rw [← hmul, show (23 : ℕ) ^ 3 = 23 ^ 2 * 23 by ring]
        exact mul_dvd_mul (dvd_mul_left (23 ^ 2) _) hd
      have hpow : (23 : ℤ) ^ 3 ∣ 2 * (c : ℤ) ^ 2 + (-1) := by
        rw [← hV0_z]; exact_mod_cast hpow_n
      exact (quad_eval_mod_eq (by omega) hc23 hu23_dvd hu23_ndvd).2 hpow
    · exact quad_eval_ndvd_of_mod (by omega) hmod29 (by decide) hdV
  have hndvd_d1 : ∀ r ∈ P10, ¬ r ∣ d1 := by
    intro r hr hd
    have hmul : C1 * d1 = c := Nat.mul_div_cancel' hC1_dvd
    have hdc : r ∣ c := hd.trans ⟨C1, hmul.symm.trans (mul_comm _ _)⟩
    have hstep : ∀ {E u : ℕ}, 1 ≤ E → c ≡ u [MOD r ^ E] → ¬ r ∣ u → False := by
      intro E u hE hmod hnu
      exact hnu (Nat.modEq_zero_iff_dvd.mp
        ((hmod.of_dvd (dvd_pow_self r (by omega))).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdc)))
    simp only [P10, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hstep (by omega) hc2 (by decide)
    · exact hstep (by omega) hc3 (by decide)
    · exact hstep (by omega) hc5 (by decide)
    · exact hstep (by omega) hc7 (by decide)
    · apply hC1_ndvd; rw [← hmul, pow_succ]; exact mul_dvd_mul (dvd_refl _) hd
    · exact hstep (by omega) hmod13 (by decide)
    · exact hstep (by omega) hmod17 (by decide)
    · exact hstep (by omega) hmod19 (by decide)
    · exact hstep (by omega) hmod23 (by decide)
    · exact hstep (by omega) hmod29 (by decide)
  have hndvd_d2 : ∀ r ∈ P10, ¬ r ∣ d2 := by
    intro r hr hd
    have hmul : C2 * d2 = 2 * c ^ 2 + 1 := Nat.mul_div_cancel' hC2_dvd
    have hdV : (r : ℤ) ∣ 2 * (c : ℤ) ^ 2 + 1 := by
      rw [← hV2_z]; exact_mod_cast hd.trans ⟨C2, hmul.symm.trans (mul_comm _ _)⟩
    simp only [P10, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact quad_eval_ndvd_of_mod (by omega) hc2 (by decide) hdV
    · have hpow_n : 3 ^ 3 ∣ 2 * c ^ 2 + 1 := by
        rw [← hmul, show (3 : ℕ) ^ 3 = 3 ^ 2 * 3 by ring]
        exact mul_dvd_mul (dvd_mul_right (3 ^ 2) _) hd
      have hpow : (3 : ℤ) ^ 3 ∣ 2 * (c : ℤ) ^ 2 + 1 := by
        rw [← hV2_z]; exact_mod_cast hpow_n
      exact (quad_eval_mod_eq (r := 3) (e := 2) (E := 3) (α := 2) (β := 1) (by omega) hc3
        (by decide) (by decide)).2 hpow
    · exact quad_eval_ndvd_of_mod (by omega) hc5 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hc7 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod11 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod13 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod17 (by decide) hdV
    · have hpow_n : 19 ^ (p - 1 + 1) ∣ 2 * c ^ 2 + 1 := by
        rw [← hmul, pow_succ]; exact mul_dvd_mul (dvd_mul_left (19 ^ (p - 1)) _) hd
      have hpow : (19 : ℤ) ^ (p - 1 + 1) ∣ 2 * (c : ℤ) ^ 2 + 1 := by
        rw [← hV2_z]; exact_mod_cast hpow_n
      exact (quad_eval_mod_eq (by omega) hc19 hu19_dvd hu19_ndvd).2 hpow
    · exact quad_eval_ndvd_of_mod (by omega) hmod23 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod29 (by decide) hdV
  have hndvd_d3 : ∀ r ∈ P10, ¬ r ∣ d3 := by
    intro r hr hd
    have hmul : C3 * d3 = c ^ 2 + 1 := Nat.mul_div_cancel' hC3_dvd
    have hdV : (r : ℤ) ∣ 1 * (c : ℤ) ^ 2 + 1 := by
      rw [← hV3_z]; exact_mod_cast hd.trans ⟨C3, hmul.symm.trans (mul_comm _ _)⟩
    simp only [P10, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hpow_n : 2 ^ 2 ∣ c ^ 2 + 1 := by
        rw [← hmul, sq]; exact mul_dvd_mul (dvd_mul_right 2 _) hd
      have hpow : (2 : ℤ) ^ 2 ∣ 1 * (c : ℤ) ^ 2 + 1 := by
        rw [← hV3_z]; exact_mod_cast hpow_n
      exact (quad_eval_mod_eq (r := 2) (e := 1) (E := 2) (α := 1) (β := 1) (by omega) hc2
        (by decide) (by decide)).2 hpow
    · exact quad_eval_ndvd_of_mod (by omega) hc3 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hc5 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hc7 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod11 (by decide) hdV
    · have hpow_n : 13 ^ (p - 1 + 1) ∣ c ^ 2 + 1 := by
        rw [← hmul, pow_succ]; exact mul_dvd_mul (dvd_mul_left (13 ^ (p - 1)) _) hd
      have hpow : (13 : ℤ) ^ (p - 1 + 1) ∣ 1 * (c : ℤ) ^ 2 + 1 := by
        rw [← hV3_z]; exact_mod_cast hpow_n
      exact (quad_eval_mod_eq (by omega) hc13 hu13_dvd hu13_ndvd).2 hpow
    · exact quad_eval_ndvd_of_mod (by omega) hmod17 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod19 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod23 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod29 (by decide) hdV
  have hndvd_d4 : ∀ r ∈ P10, ¬ r ∣ d4 := by
    intro r hr hd
    have hmul : C4 * d4 = 2 * c ^ 2 + 3 := Nat.mul_div_cancel' hC4_dvd
    have hdV : (r : ℤ) ∣ 2 * (c : ℤ) ^ 2 + 3 := by
      rw [← hV4_z]; exact_mod_cast hd.trans ⟨C4, hmul.symm.trans (mul_comm _ _)⟩
    simp only [P10, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact quad_eval_ndvd_of_mod (by omega) hc2 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hc3 (by decide) hdV
    · have hpow_n : 5 ^ 3 ∣ 2 * c ^ 2 + 3 := by
        rw [← hmul, show (5 : ℕ) ^ 3 = 5 ^ 2 * 5 by ring]
        exact mul_dvd_mul (dvd_mul_right (5 ^ 2) _) hd
      have hpow : (5 : ℤ) ^ 3 ∣ 2 * (c : ℤ) ^ 2 + 3 := by
        rw [← hV4_z]; exact_mod_cast hpow_n
      exact (quad_eval_mod_eq (r := 5) (e := 2) (E := 3) (α := 2) (β := 3) (by omega) hc5
        (by decide) (by decide)).2 hpow
    · exact quad_eval_ndvd_of_mod (by omega) hc7 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod11 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod13 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod17 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod19 (by decide) hdV
    · exact quad_eval_ndvd_of_mod (by omega) hmod23 (by decide) hdV
    · have hpow_n : 29 ^ (p - 1 + 1) ∣ 2 * c ^ 2 + 3 := by
        rw [← hmul, pow_succ]; exact mul_dvd_mul (dvd_mul_left (29 ^ (p - 1)) _) hd
      have hpow : (29 : ℤ) ^ (p - 1 + 1) ∣ 2 * (c : ℤ) ^ 2 + 3 := by
        rw [← hV4_z]; exact_mod_cast hpow_n
      exact (quad_eval_mod_eq (by omega) hc29 hu29_dvd hu29_ndvd).2 hpow
  exact ⟨c, hc_pos, hC0_dvd, hC1_dvd, hC2_dvd, hC3_dvd, hC4_dvd,
    fun r hr => ⟨hndvd_d0 r hr, hndvd_d1 r hr, hndvd_d2 r hr, hndvd_d3 r hr, hndvd_d4 r hr⟩⟩

private lemma lower_part3_apply_H (hH : HypothesisH)
    {a0 b0 d0 a1 d1 a2 b2 d2 a3 b3 d3 a4 b4 d4 : ℕ}
    (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4)
    (hcop0 : Nat.Coprime a0 d0) (hcop1 : Nat.Coprime a1 d1) (hcop2 : Nat.Coprime a2 d2)
    (hcop3 : Nat.Coprime a3 d3) (hcop4 : Nat.Coprime a4 d4)
    (hno0 : ∀ r : ℚ, (a0 : ℚ) * r ^ 2 + (b0 : ℚ) * r + (d0 : ℚ) ≠ 0)
    (hno2 : ∀ r : ℚ, (a2 : ℚ) * r ^ 2 + (b2 : ℚ) * r + (d2 : ℚ) ≠ 0)
    (hno3 : ∀ r : ℚ, (a3 : ℚ) * r ^ 2 + (b3 : ℚ) * r + (d3 : ℚ) ≠ 0)
    (hno4 : ∀ r : ℚ, (a4 : ℚ) * r ^ 2 + (b4 : ℚ) * r + (d4 : ℚ) ≠ 0)
    (hndvd_le9 : ∀ r : ℕ, r.Prime → r ≤ 9 →
      ¬ r ∣ d0 ∧ ¬ r ∣ d1 ∧ ¬ r ∣ d2 ∧ ¬ r ∣ d3 ∧ ¬ r ∣ d4) :
    ∃ x : ℕ, 29 < x ∧
      (a0 * x ^ 2 + b0 * x + d0).Prime ∧
      (a1 * x + d1).Prime ∧
      (a2 * x ^ 2 + b2 * x + d2).Prime ∧
      (a3 * x ^ 2 + b3 * x + d3).Prime ∧
      (a4 * x ^ 2 + b4 * x + d4).Prime := by
  let f : Fin 5 → Polynomial ℤ := fun i => match i.val with
    | 0 => C (a0 : ℤ) * X ^ 2 + C (b0 : ℤ) * X + C (d0 : ℤ)
    | 1 => C (a1 : ℤ) * X + C (d1 : ℤ)
    | 2 => C (a2 : ℤ) * X ^ 2 + C (b2 : ℤ) * X + C (d2 : ℤ)
    | 3 => C (a3 : ℤ) * X ^ 2 + C (b3 : ℤ) * X + C (d3 : ℤ)
    | _ => C (a4 : ℤ) * X ^ 2 + C (b4 : ℤ) * X + C (d4 : ℤ)
  have hirr : ∀ i : Fin 5, Irreducible (f i) ∧ 0 < (f i).leadingCoeff := by
    intro i; fin_cases i <;> dsimp [f]
    · exact quadratic_poly_irreducible ha0 hcop0 hno0
    · exact linear_poly_irreducible ha1 hcop1
    · exact quadratic_poly_irreducible ha2 hcop2 hno2
    · exact quadratic_poly_irreducible ha3 hcop3 hno3
    · exact quadratic_poly_irreducible ha4 hcop4 hno4
  have hadm : ∀ r : ℕ, r.Prime → ∃ m : ℤ, ¬ (r : ℤ) ∣ ∏ i : Fin 5, (f i).eval m := by
    intro r hr
    by_cases hr10 : r ≤ 9
    · obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := hndvd_le9 r hr hr10
      refine ⟨0, ?_⟩
      intro hdvd
      have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
      obtain ⟨i, _, hi⟩ := (hr_int.dvd_finsetProd_iff _).mp hdvd
      fin_cases i <;> dsimp [f] at hi <;> simp only [eval_add, eval_mul, eval_C, eval_pow,
        eval_X, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hi
      · exact hd0 (Int.natCast_dvd_natCast.mp hi)
      · exact hd1 (Int.natCast_dvd_natCast.mp hi)
      · exact hd2 (Int.natCast_dvd_natCast.mp hi)
      · exact hd3 (Int.natCast_dvd_natCast.mp hi)
      · exact hd4 (Int.natCast_dvd_natCast.mp hi)
    · have : Fact r.Prime := ⟨hr⟩
      let g : Fin 5 → Polynomial (ZMod r) := fun i => (f i).map (Int.castRingHom (ZMod r))
      have hg_ne : ∀ i : Fin 5, g i ≠ 0 := by
        intro i h0
        have hstep_q : ∀ {a b d : ℕ}, Nat.Coprime a d →
            (C (a : ℤ) * X ^ 2 + C (b : ℤ) * X + C (d : ℤ)).map (Int.castRingHom (ZMod r)) = 0 → False := by
          intro a b d hcop hzero
          have hc2 : ((C (a : ℤ) * X ^ 2 + C (b : ℤ) * X + C (d : ℤ)).map (Int.castRingHom (ZMod r))).coeff 2 = 0 := by
            rw [hzero]; simp
          have hc0 : ((C (a : ℤ) * X ^ 2 + C (b : ℤ) * X + C (d : ℤ)).map (Int.castRingHom (ZMod r))).coeff 0 = 0 := by
            rw [hzero]; simp
          have hc2' : (a : ZMod r) = 0 := by simpa [Polynomial.coeff_X_pow] using hc2
          have hc0' : (d : ZMod r) = 0 := by simpa [Polynomial.coeff_X_pow] using hc0
          have hra : r ∣ a := (ZMod.natCast_eq_zero_iff a r).mp hc2'
          have hrd : r ∣ d := (ZMod.natCast_eq_zero_iff d r).mp hc0'
          have hg := Nat.dvd_gcd hra hrd
          rw [hcop.gcd_eq_one] at hg
          have := Nat.le_of_dvd (by decide) hg; have := hr.two_le; omega
        fin_cases i <;> dsimp [g, f] at h0
        · exact hstep_q hcop0 h0
        · change (C (a1 : ℤ) * X + C (d1 : ℤ)).map (Int.castRingHom (ZMod r)) = 0 at h0
          have hc1 : ((C (a1 : ℤ) * X + C (d1 : ℤ)).map (Int.castRingHom (ZMod r))).coeff 1 = 0 := by rw [h0]; simp
          have hc0 : ((C (a1 : ℤ) * X + C (d1 : ℤ)).map (Int.castRingHom (ZMod r))).coeff 0 = 0 := by rw [h0]; simp
          have hc1' : (a1 : ZMod r) = 0 := by simpa using hc1
          have hc0' : (d1 : ZMod r) = 0 := by simpa using hc0
          have hg := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a1 r).mp hc1')
            ((ZMod.natCast_eq_zero_iff d1 r).mp hc0')
          rw [hcop1.gcd_eq_one] at hg
          have := Nat.le_of_dvd (by decide) hg; have := hr.two_le; omega
        · exact hstep_q hcop2 h0
        · exact hstep_q hcop3 h0
        · exact hstep_q hcop4 h0
      let degB : Fin 5 → ℕ := fun i => match i.val with | 1 => 1 | _ => 2
      have hg_deg : ∀ i : Fin 5, (g i).natDegree ≤ degB i := by
        have hquad_le : ∀ (a b d : ℕ),
            ((C (a : ℤ) * X ^ 2 + C (b : ℤ) * X + C (d : ℤ)).map (Int.castRingHom (ZMod r))).natDegree ≤ 2 := by
          intro a b d
          calc _ ≤ (C (a : ℤ) * X ^ 2 + C (b : ℤ) * X + C (d : ℤ)).natDegree := Polynomial.natDegree_map_le
            _ ≤ max (C (a : ℤ) * X ^ 2 + C (b : ℤ) * X).natDegree (C (d : ℤ)).natDegree := Polynomial.natDegree_add_le _ _
            _ ≤ max (max (C (a : ℤ) * X ^ 2).natDegree (C (b : ℤ) * X).natDegree) 0 :=
              max_le_max (Polynomial.natDegree_add_le _ _) (by simp)
            _ ≤ max (max 2 1) 0 :=
              max_le_max (max_le_max (Polynomial.natDegree_C_mul_X_pow_le _ _) (natDegree_C_mul_X_le _)) (le_refl 0)
            _ = 2 := by decide
        intro i; fin_cases i <;> dsimp [g, f, degB]
        · exact hquad_le a0 b0 d0
        · calc _ ≤ (C (a1 : ℤ) * X + C (d1 : ℤ)).natDegree := Polynomial.natDegree_map_le
            _ ≤ max (C (a1 : ℤ) * X).natDegree (C (d1 : ℤ)).natDegree := Polynomial.natDegree_add_le _ _
            _ ≤ max 1 0 := max_le_max (natDegree_C_mul_X_le _) (by simp)
            _ = 1 := by decide
        · exact hquad_le a2 b2 d2
        · exact hquad_le a3 b3 d3
        · exact hquad_le a4 b4 d4
      let bad : Finset (ZMod r) := Finset.univ.biUnion fun i => (g i).roots.toFinset
      have hbad_card : bad.card < Fintype.card (ZMod r) := by
        calc bad.card ≤ ∑ i : Fin 5, ((g i).roots.toFinset).card := Finset.card_biUnion_le
          _ ≤ ∑ i : Fin 5, (g i).roots.card :=
            Finset.sum_le_sum fun i _ => Multiset.toFinset_card_le _
          _ ≤ ∑ i : Fin 5, (g i).natDegree :=
            Finset.sum_le_sum fun i _ => Polynomial.card_roots' _
          _ ≤ ∑ i : Fin 5, degB i := Finset.sum_le_sum fun i _ => hg_deg i
          _ = 9 := by decide
          _ < r := by omega
          _ = Fintype.card (ZMod r) := (ZMod.card r).symm
      have hne_univ : bad ≠ Finset.univ := by
        intro heq; rw [heq, Finset.card_univ] at hbad_card; exact lt_irrefl _ hbad_card
      obtain ⟨x, hx⟩ : ∃ x : ZMod r, x ∉ bad := by
        by_contra hall; push Not at hall; apply hne_univ; ext y; simp [hall y]
      refine ⟨(x.val : ℤ), ?_⟩
      intro hdvd
      have hr_int : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
      obtain ⟨i, _, hi⟩ := (hr_int.dvd_finsetProd_iff _).mp hdvd
      have heval0 : (((f i).eval (x.val : ℤ) : ℤ) : ZMod r) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hi
      have hroot : (g i).eval x = 0 := by
        have hmap : (g i).eval (Int.castRingHom (ZMod r) (x.val : ℤ)) =
            Int.castRingHom (ZMod r) ((f i).eval (x.val : ℤ)) :=
          Polynomial.eval_map_apply (Int.castRingHom (ZMod r)) (x.val : ℤ)
        simp only [eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val] at hmap
        rw [hmap, heval0]
      exact hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hg_ne i)).mpr hroot)⟩)
  have hinf := hH 5 f hirr hadm
  obtain ⟨x, hx_mem, hx_gt⟩ := hinf.exists_gt 29
  refine ⟨x, hx_gt, ?_, ?_, ?_, ?_, ?_⟩
  · have := (hx_mem 0).2
    have hv : (f 0).eval (x : ℤ) = ((a0 * x ^ 2 + b0 * x + d0 : ℕ) : ℤ) := by dsimp [f]; simp
    rw [hv, Int.natAbs_natCast] at this; exact this
  · have := (hx_mem 1).2
    have hv : (f 1).eval (x : ℤ) = ((a1 * x + d1 : ℕ) : ℤ) := by dsimp [f]; simp
    rw [hv, Int.natAbs_natCast] at this; exact this
  · have := (hx_mem 2).2
    have hv : (f 2).eval (x : ℤ) = ((a2 * x ^ 2 + b2 * x + d2 : ℕ) : ℤ) := by dsimp [f]; simp
    rw [hv, Int.natAbs_natCast] at this; exact this
  · have := (hx_mem 3).2
    have hv : (f 3).eval (x : ℤ) = ((a3 * x ^ 2 + b3 * x + d3 : ℕ) : ℤ) := by dsimp [f]; simp
    rw [hv, Int.natAbs_natCast] at this; exact this
  · have := (hx_mem 4).2
    have hv : (f 4).eval (x : ℤ) = ((a4 * x ^ 2 + b4 * x + d4 : ℕ) : ℤ) := by dsimp [f]; simp
    rw [hv, Int.natAbs_natCast] at this; exact this

private lemma quad_mul_rat {α C M c d : ℕ} {β : ℚ} (hCM : C ∣ M)
    (hCd : (C : ℚ) * (d : ℚ) = (α : ℚ) * (c : ℚ) ^ 2 + β) (r : ℚ) :
    (C : ℚ) * (((α * M * (M / C) : ℕ) : ℚ) * r ^ 2 + (((2 * α) * (M / C) * c : ℕ) : ℚ) * r + (d : ℚ)) =
      (α : ℚ) * ((M : ℚ) * r + (c : ℚ)) ^ 2 + β := by
  have hMC : (C : ℚ) * ((M / C : ℕ) : ℚ) = (M : ℚ) := by exact_mod_cast Nat.mul_div_cancel' hCM
  push_cast
  linear_combination ((α : ℚ) * (M : ℚ) * r ^ 2 + 2 * (α : ℚ) * (c : ℚ) * r) * hMC + hCd

private lemma quad_mul_nat {α β C M c d x : ℕ} (hCM : C ∣ M) (hCd : C * d = α * c ^ 2 + β) :
    α * (M * x + c) ^ 2 + β = C * (α * M * (M / C) * x ^ 2 + (2 * α) * (M / C) * c * x + d) := by
  have hMC : C * (M / C) = M := Nat.mul_div_cancel' hCM
  calc α * (M * x + c) ^ 2 + β
      = α * M * M * x ^ 2 + 2 * α * M * c * x + (α * c ^ 2 + β) := by ring
    _ = α * M * (C * (M / C)) * x ^ 2 + 2 * α * (C * (M / C)) * c * x + C * d := by rw [hMC, hCd]
    _ = C * (α * M * (M / C) * x ^ 2 + (2 * α) * (M / C) * c * x + d) := by ring

private lemma quad_mul_nat_sub1 {C M c d x : ℕ} (hc1 : 1 ≤ c) (hCM : C ∣ M)
    (hCd : C * d = 2 * c ^ 2 - 1) :
    2 * (M * x + c) ^ 2 - 1 = C * (2 * M * (M / C) * x ^ 2 + 4 * (M / C) * c * x + d) := by
  have hMC : C * (M / C) = M := Nat.mul_div_cancel' hCM
  have hc2 : 1 ≤ 2 * c ^ 2 := le_trans (Nat.one_le_pow 2 c hc1) (Nat.le_mul_of_pos_left _ (by decide))
  have hsum : 2 * (M * x + c) ^ 2 =
      C * (2 * M * (M / C) * x ^ 2 + 4 * (M / C) * c * x) + 2 * c ^ 2 := by
    calc 2 * (M * x + c) ^ 2
        = 2 * M * M * x ^ 2 + 4 * M * c * x + 2 * c ^ 2 := by ring
      _ = 2 * M * (C * (M / C)) * x ^ 2 + 4 * (C * (M / C)) * c * x + 2 * c ^ 2 := by rw [hMC]
      _ = C * (2 * M * (M / C) * x ^ 2 + 4 * (M / C) * c * x) + 2 * c ^ 2 := by ring
  calc 2 * (M * x + c) ^ 2 - 1
      = C * (2 * M * (M / C) * x ^ 2 + 4 * (M / C) * c * x) + (2 * c ^ 2 - 1) := by
          rw [hsum, Nat.add_sub_assoc hc2]
    _ = C * (2 * M * (M / C) * x ^ 2 + 4 * (M / C) * c * x) + C * d := by rw [hCd]
    _ = C * (2 * M * (M / C) * x ^ 2 + 4 * (M / C) * c * x + d) := by ring

private lemma lower_part3_finish {p u q0 q1 q2 q3 q4 : ℕ} (hp3 : 3 ≤ p) (hu_pos : 1 ≤ u)
    (hq0_p : q0.Prime) (hq1_p : q1.Prime) (hq2_p : q2.Prime) (hq3_p : q3.Prime) (hq4_p : q4.Prime)
    (hq0_gt : 29 < q0) (hq1_gt : 29 < q1) (hq2_gt : 29 < q2) (hq3_gt : 29 < q3) (hq4_gt : 29 < q4)
    (hm0_eq : 2 * u ^ 2 - 1 = 17 ^ (p - 1) * 23 ^ 2 * q0)
    (hm1_eq : 2 * u ^ 2 = 2 * 11 ^ (p - 1) * q1 ^ 2)
    (hm2_eq : 2 * u ^ 2 + 1 = 3 ^ 2 * 19 ^ (p - 1) * q2)
    (hm3_eq : 2 * u ^ 2 + 2 = 4 * 13 ^ (p - 1) * q3)
    (hm4_eq : 2 * u ^ 2 + 3 = 5 ^ 2 * 29 ^ (p - 1) * q4) :
    5 ∈ runs (6 * p) := by
  have cop_gt29 : ∀ {q r : ℕ}, q.Prime → 29 < q → r.Prime → r ≤ 29 → Nat.Coprime r q := by
    intro q r hqp hq29 hrp hr29
    exact (hrp.coprime_iff_not_dvd.mpr fun h => by
      have := (Nat.prime_dvd_prime_iff_eq hrp hqp).mp h; omega)
  have hu2_pos : 1 ≤ u ^ 2 := Nat.one_le_pow 2 u hu_pos
  refine ⟨2 * u ^ 2 - 1, by omega, ?_⟩
  intro i hi
  interval_cases i
  · rw [add_zero, hm0_eq]
    have hcop_q : Nat.Coprime (17 ^ (p - 1) * 23 ^ 2) q0 :=
      ((cop_gt29 hq0_p hq0_gt (by decide) (by decide)).pow_left _).mul_left
        ((cop_gt29 hq0_p hq0_gt (by decide) (by decide)).pow_left _)
    rw [hcop_q.card_divisors_mul,
      ((by decide : Nat.Coprime 17 23).pow _ _).card_divisors_mul,
      card_divisors_prime_pow (by decide : Nat.Prime 17),
      card_divisors_prime_pow (by decide : Nat.Prime 23),
      hq0_p.divisors, Finset.card_pair hq0_p.ne_one.symm]
    omega
  · have hadd : 2 * u ^ 2 - 1 + 1 = 2 * u ^ 2 := by omega
    rw [hadd, hm1_eq]
    have hcop_q : Nat.Coprime (2 * 11 ^ (p - 1)) (q1 ^ 2) :=
      ((cop_gt29 hq1_p hq1_gt Nat.prime_two (by decide)).mul_left
        ((cop_gt29 hq1_p hq1_gt (by decide) (by decide)).pow_left _)).pow_right _
    rw [hcop_q.card_divisors_mul,
      ((by decide : Nat.Coprime 2 11).pow_right _).card_divisors_mul,
      (by decide : (2 : ℕ).divisors.card = 2),
      card_divisors_prime_pow (by decide : Nat.Prime 11),
      card_divisors_prime_pow hq1_p]
    omega
  · have hadd : 2 * u ^ 2 - 1 + 2 = 2 * u ^ 2 + 1 := by omega
    rw [hadd, hm2_eq]
    have hcop_q : Nat.Coprime (3 ^ 2 * 19 ^ (p - 1)) q2 :=
      ((cop_gt29 hq2_p hq2_gt (by decide) (by decide)).pow_left _).mul_left
        ((cop_gt29 hq2_p hq2_gt (by decide) (by decide)).pow_left _)
    rw [hcop_q.card_divisors_mul,
      ((by decide : Nat.Coprime 3 19).pow _ _).card_divisors_mul,
      card_divisors_prime_pow (by decide : Nat.Prime 3),
      card_divisors_prime_pow (by decide : Nat.Prime 19),
      hq2_p.divisors, Finset.card_pair hq2_p.ne_one.symm]
    omega
  · have hadd : 2 * u ^ 2 - 1 + 3 = 2 * u ^ 2 + 2 := by omega
    rw [hadd, hm3_eq]
    have hcop_q : Nat.Coprime (4 * 13 ^ (p - 1)) q3 :=
      ((cop_gt29 hq3_p hq3_gt Nat.prime_two (by decide)).pow_left 2).mul_left
        ((cop_gt29 hq3_p hq3_gt (by decide) (by decide)).pow_left _)
    rw [hcop_q.card_divisors_mul,
      ((by decide : Nat.Coprime 4 13).pow_right _).card_divisors_mul,
      (by decide : (4 : ℕ).divisors.card = 3),
      card_divisors_prime_pow (by decide : Nat.Prime 13),
      hq3_p.divisors, Finset.card_pair hq3_p.ne_one.symm]
    omega
  · have hadd : 2 * u ^ 2 - 1 + 4 = 2 * u ^ 2 + 3 := by omega
    rw [hadd, hm4_eq]
    have hcop_q : Nat.Coprime (5 ^ 2 * 29 ^ (p - 1)) q4 :=
      ((cop_gt29 hq4_p hq4_gt (by decide) (by decide)).pow_left _).mul_left
        ((cop_gt29 hq4_p hq4_gt (by decide) (by decide)).pow_left _)
    rw [hcop_q.card_divisors_mul,
      ((by decide : Nat.Coprime 5 29).pow _ _).card_divisors_mul,
      card_divisors_prime_pow (by decide : Nat.Prime 5),
      card_divisors_prime_pow (by decide : Nat.Prime 29),
      hq4_p.divisors, Finset.card_pair hq4_p.ne_one.symm]
    omega

private lemma lower_part3 (hH : HypothesisH) {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    5 ∈ runs (6 * p) := by
  obtain ⟨k, hk_eq⟩ : ∃ k, p - 1 = 2 * k := by
    obtain ⟨k, hk⟩ := hp_odd; exact ⟨k, by omega⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; rw [Nat.odd_iff] at hp_odd; omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨c, hc_pos, hC0_dvd, hC1_dvd, hC2_dvd, hC3_dvd, hC4_dvd, hndvd_all⟩ :=
    lower_part3_crt hp3 hk_eq
  let M : ℕ := 2 ^ 2 * 3 ^ 3 * 5 ^ 3 * 7 * 11 ^ (k + 1) * 13 ^ p * 17 ^ p * 19 ^ p * 23 ^ 3 * 29 ^ p
  let C0 : ℕ := 17 ^ (p - 1) * 23 ^ 2
  let C1 : ℕ := 11 ^ k
  let C2 : ℕ := 3 ^ 2 * 19 ^ (p - 1)
  let C3 : ℕ := 2 * 13 ^ (p - 1)
  let C4 : ℕ := 5 ^ 2 * 29 ^ (p - 1)
  have hM_pos : 0 < M := by positivity
  have hC0_M : C0 ∣ M := (mul_dvd_mul (pow_dvd_pow 17 (by omega : p - 1 ≤ p))
    (pow_dvd_pow 23 (by decide : 2 ≤ 3))).trans
    ⟨2 ^ 2 * 3 ^ 3 * 5 ^ 3 * 7 * 11 ^ (k + 1) * 13 ^ p * 19 ^ p * 29 ^ p, by ring⟩
  have hC1_M : C1 ∣ M := (pow_dvd_pow 11 (by omega : k ≤ k + 1)).trans
    ⟨2 ^ 2 * 3 ^ 3 * 5 ^ 3 * 7 * 13 ^ p * 17 ^ p * 19 ^ p * 23 ^ 3 * 29 ^ p, by ring⟩
  have hC2_M : C2 ∣ M := (mul_dvd_mul (pow_dvd_pow 3 (by decide : 2 ≤ 3))
    (pow_dvd_pow 19 (by omega : p - 1 ≤ p))).trans
    ⟨2 ^ 2 * 5 ^ 3 * 7 * 11 ^ (k + 1) * 13 ^ p * 17 ^ p * 23 ^ 3 * 29 ^ p, by ring⟩
  have hC3_M : C3 ∣ M := (mul_dvd_mul (by decide : 2 ∣ 2 ^ 2)
    (pow_dvd_pow 13 (by omega : p - 1 ≤ p))).trans
    ⟨3 ^ 3 * 5 ^ 3 * 7 * 11 ^ (k + 1) * 17 ^ p * 19 ^ p * 23 ^ 3 * 29 ^ p, by ring⟩
  have hC4_M : C4 ∣ M := (mul_dvd_mul (pow_dvd_pow 5 (by decide : 2 ≤ 3))
    (pow_dvd_pow 29 (by omega : p - 1 ≤ p))).trans
    ⟨2 ^ 2 * 3 ^ 3 * 7 * 11 ^ (k + 1) * 13 ^ p * 17 ^ p * 19 ^ p * 23 ^ 3, by ring⟩
  let a0 := 2 * M * (M / C0)
  let b0 := 4 * (M / C0) * c
  let d0 := (2 * c ^ 2 - 1) / C0
  let a1 := M / C1
  let d1 := c / C1
  let a2 := 2 * M * (M / C2)
  let b2 := 4 * (M / C2) * c
  let d2 := (2 * c ^ 2 + 1) / C2
  let a3 := M * (M / C3)
  let b3 := 2 * (M / C3) * c
  let d3 := (c ^ 2 + 1) / C3
  let a4 := 2 * M * (M / C4)
  let b4 := 4 * (M / C4) * c
  let d4 := (2 * c ^ 2 + 3) / C4
  let P10 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29}
  have hndvd_d0 : ∀ r ∈ P10, ¬ r ∣ d0 := fun r hr => (hndvd_all r hr).1
  have hndvd_d1 : ∀ r ∈ P10, ¬ r ∣ d1 := fun r hr => (hndvd_all r hr).2.1
  have hndvd_d2 : ∀ r ∈ P10, ¬ r ∣ d2 := fun r hr => (hndvd_all r hr).2.2.1
  have hndvd_d3 : ∀ r ∈ P10, ¬ r ∣ d3 := fun r hr => (hndvd_all r hr).2.2.2.1
  have hndvd_d4 : ∀ r ∈ P10, ¬ r ∣ d4 := fun r hr => (hndvd_all r hr).2.2.2.2
  -- Helper: any prime dividing M is in P10
  have hprime_M : ∀ r : ℕ, r.Prime → r ∣ M → r ∈ P10 := by
    intro r hr hM
    rcases hr.dvd_mul.mp hM with h1 | h29
    · rcases hr.dvd_mul.mp h1 with h2 | h23
      · rcases hr.dvd_mul.mp h2 with h3 | h19
        · rcases hr.dvd_mul.mp h3 with h4 | h17
          · rcases hr.dvd_mul.mp h4 with h5 | h13
            · rcases hr.dvd_mul.mp h5 with h6 | h11
              · rcases hr.dvd_mul.mp h6 with h7 | h7'
                · rcases hr.dvd_mul.mp h7 with h8 | h5'
                  · rcases hr.dvd_mul.mp h8 with h2' | h3'
                    · simp [P10, (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h2')]
                    · simp [P10, (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h3')]
                  · simp [P10, (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h5')]
                · simp [P10, (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 7)).mp h7']
              · simp [P10, (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow h11)]
            · simp [P10, (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 13)).mp (hr.dvd_of_dvd_pow h13)]
          · simp [P10, (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 17)).mp (hr.dvd_of_dvd_pow h17)]
        · simp [P10, (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 19)).mp (hr.dvd_of_dvd_pow h19)]
      · simp [P10, (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 23)).mp (hr.dvd_of_dvd_pow h23)]
    · simp [P10, (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 29)).mp (hr.dvd_of_dvd_pow h29)]
  have hcop_of_ndvd : ∀ {a d : ℕ}, (∀ r : ℕ, r.Prime → r ∣ a → r ∈ P10) →
      (∀ r ∈ P10, ¬ r ∣ d) → Nat.Coprime a d := by
    intro a d ha hd
    exact Nat.coprime_of_dvd fun r hr hra hrd => hd r (ha r hr hra) hrd
  have hprime_2MM : ∀ {C : ℕ}, C ∣ M → ∀ r : ℕ, r.Prime → r ∣ 2 * M * (M / C) → r ∈ P10 := by
    intro C hCM r hr hdiv
    rcases hr.dvd_mul.mp hdiv with h2M | hMC
    · rcases hr.dvd_mul.mp h2M with h2 | hM'
      · simp [P10, (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2]
      · exact hprime_M r hr hM'
    · exact hprime_M r hr (hMC.trans (Nat.div_dvd_of_dvd hCM))
  have hprime_MM : ∀ {C : ℕ}, C ∣ M → ∀ r : ℕ, r.Prime → r ∣ M * (M / C) → r ∈ P10 := by
    intro C hCM r hr hdiv
    rcases hr.dvd_mul.mp hdiv with hM' | hMC
    · exact hprime_M r hr hM'
    · exact hprime_M r hr (hMC.trans (Nat.div_dvd_of_dvd hCM))
  have hcop0 : Nat.Coprime a0 d0 := hcop_of_ndvd (hprime_2MM hC0_M) hndvd_d0
  have hcop1 : Nat.Coprime a1 d1 :=
    hcop_of_ndvd (fun r hr h => hprime_M r hr (h.trans (Nat.div_dvd_of_dvd hC1_M))) hndvd_d1
  have hcop2 : Nat.Coprime a2 d2 := hcop_of_ndvd (hprime_2MM hC2_M) hndvd_d2
  have hcop3 : Nat.Coprime a3 d3 := hcop_of_ndvd (hprime_MM hC3_M) hndvd_d3
  have hcop4 : Nat.Coprime a4 d4 := hcop_of_ndvd (hprime_2MM hC4_M) hndvd_d4
  -- Positivity of leading coeffs
  have ha0_pos : 0 < a0 := mul_pos (by positivity) (Nat.div_pos (Nat.le_of_dvd hM_pos hC0_M) (by positivity))
  have ha1_pos : 0 < a1 := Nat.div_pos (Nat.le_of_dvd hM_pos hC1_M) (by positivity)
  have ha2_pos : 0 < a2 := mul_pos (by positivity) (Nat.div_pos (Nat.le_of_dvd hM_pos hC2_M) (by positivity))
  have ha3_pos : 0 < a3 := mul_pos hM_pos (Nat.div_pos (Nat.le_of_dvd hM_pos hC3_M) (by positivity))
  have ha4_pos : 0 < a4 := mul_pos (by positivity) (Nat.div_pos (Nat.le_of_dvd hM_pos hC4_M) (by positivity))
  -- Polynomial evaluation identities in ℚ (for irreducibility)
  have hno0 : ∀ r : ℚ, (a0 : ℚ) * r ^ 2 + (b0 : ℚ) * r + (d0 : ℚ) ≠ 0 := fun r hr => by
    have hdC : (C0 : ℚ) * (d0 : ℚ) = ((2 : ℕ) : ℚ) * (c : ℚ) ^ 2 + (-1) := by
      have h1 : 1 ≤ 2 * c ^ 2 := le_trans (Nat.one_le_pow 2 c hc_pos) (Nat.le_mul_of_pos_left _ (by decide))
      have hsub : ((2 * c ^ 2 - 1 : ℕ) : ℚ) = 2 * (c : ℚ) ^ 2 - 1 := by rw [Nat.cast_sub h1]; push_cast; ring
      have hnat : (C0 : ℚ) * (d0 : ℚ) = ((2 * c ^ 2 - 1 : ℕ) : ℚ) := by exact_mod_cast Nat.mul_div_cancel' hC0_dvd
      push_cast; linarith
    have h0 := quad_mul_rat (α := 2) (β := -1) hC0_M hdC r
    change (C0 : ℚ) * ((a0 : ℚ) * r ^ 2 + (b0 : ℚ) * r + (d0 : ℚ)) = _ at h0
    rw [hr, mul_zero] at h0
    norm_num at h0
    exact two_not_rat_sq _ (by nlinarith : (2 * ((M : ℚ) * r + (c : ℚ))) ^ 2 = 2)
  have hno2 : ∀ r : ℚ, (a2 : ℚ) * r ^ 2 + (b2 : ℚ) * r + (d2 : ℚ) ≠ 0 := fun r hr => by
    have hdC : (C2 : ℚ) * (d2 : ℚ) = ((2 : ℕ) : ℚ) * (c : ℚ) ^ 2 + 1 := by exact_mod_cast Nat.mul_div_cancel' hC2_dvd
    have h0 := quad_mul_rat (α := 2) (β := 1) hC2_M hdC r
    change (C2 : ℚ) * ((a2 : ℚ) * r ^ 2 + (b2 : ℚ) * r + (d2 : ℚ)) = _ at h0
    rw [hr, mul_zero] at h0
    norm_num at h0
    nlinarith [sq_nonneg ((M : ℚ) * r + (c : ℚ))]
  have hno3 : ∀ r : ℚ, (a3 : ℚ) * r ^ 2 + (b3 : ℚ) * r + (d3 : ℚ) ≠ 0 := fun r hr => by
    have hdC : (C3 : ℚ) * (d3 : ℚ) = ((1 : ℕ) : ℚ) * (c : ℚ) ^ 2 + 1 := by
      have : (C3 : ℚ) * (d3 : ℚ) = (c : ℚ) ^ 2 + 1 := by exact_mod_cast Nat.mul_div_cancel' hC3_dvd
      push_cast; linarith
    have h0 := quad_mul_rat (α := 1) (β := 1) hC3_M hdC r
    have ha3_eq : 1 * M * (M / C3) = a3 := by dsimp only [a3]; ring
    have hb3_eq : (2 * 1) * (M / C3) * c = b3 := by dsimp only [b3]
    rw [ha3_eq, hb3_eq, hr, mul_zero] at h0
    norm_num at h0
    nlinarith [sq_nonneg ((M : ℚ) * r + (c : ℚ))]
  have hno4 : ∀ r : ℚ, (a4 : ℚ) * r ^ 2 + (b4 : ℚ) * r + (d4 : ℚ) ≠ 0 := fun r hr => by
    have hdC : (C4 : ℚ) * (d4 : ℚ) = ((2 : ℕ) : ℚ) * (c : ℚ) ^ 2 + 3 := by exact_mod_cast Nat.mul_div_cancel' hC4_dvd
    have h0 := quad_mul_rat (α := 2) (β := 3) hC4_M hdC r
    change (C4 : ℚ) * ((a4 : ℚ) * r ^ 2 + (b4 : ℚ) * r + (d4 : ℚ)) = _ at h0
    rw [hr, mul_zero] at h0
    norm_num at h0
    nlinarith [sq_nonneg ((M : ℚ) * r + (c : ℚ))]
  have hndvd_le9 : ∀ r : ℕ, r.Prime → r ≤ 9 →
      ¬ r ∣ d0 ∧ ¬ r ∣ d1 ∧ ¬ r ∣ d2 ∧ ¬ r ∣ d3 ∧ ¬ r ∣ d4 := by
    intro r hr hr9
    have hrP : r ∈ P10 := by
      have := hr.two_le
      interval_cases r
      · simp [P10]
      · simp [P10]
      · exact absurd hr (by decide)
      · simp [P10]
      · exact absurd hr (by decide)
      · simp [P10]
      · exact absurd hr (by decide)
      · exact absurd hr (by decide)
    exact hndvd_all r hrP
  obtain ⟨x, hx_gt, hq0_p, hq1_p, hq2_p, hq3_p, hq4_p⟩ :=
    lower_part3_apply_H hH ha0_pos ha1_pos ha2_pos ha3_pos ha4_pos
      hcop0 hcop1 hcop2 hcop3 hcop4 hno0 hno2 hno3 hno4 hndvd_le9
  set u := M * x + c
  have hu_pos : 1 ≤ u := le_trans hc_pos (Nat.le_add_left c (M * x))
  have hu2_pos : 1 ≤ u ^ 2 := Nat.one_le_pow 2 u hu_pos
  set q0 := a0 * x ^ 2 + b0 * x + d0
  set q1 := a1 * x + d1
  set q2 := a2 * x ^ 2 + b2 * x + d2
  set q3 := a3 * x ^ 2 + b3 * x + d3
  set q4 := a4 * x ^ 2 + b4 * x + d4
  have hx2_gt : 29 < x ^ 2 := by
    calc 29 < x := hx_gt
      _ = x * 1 := (mul_one x).symm
      _ ≤ x * x := Nat.mul_le_mul_left x (le_trans (by decide : 1 ≤ 29) (le_of_lt hx_gt))
      _ = x ^ 2 := (sq x).symm
  have hq0_gt : 29 < q0 :=
    lt_of_lt_of_le hx2_gt (le_trans (Nat.le_mul_of_pos_left _ ha0_pos)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hq1_gt : 29 < q1 :=
    lt_of_lt_of_le hx_gt (le_trans (Nat.le_mul_of_pos_left _ ha1_pos) (Nat.le_add_right _ _))
  have hq2_gt : 29 < q2 :=
    lt_of_lt_of_le hx2_gt (le_trans (Nat.le_mul_of_pos_left _ ha2_pos)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hq3_gt : 29 < q3 :=
    lt_of_lt_of_le hx2_gt (le_trans (Nat.le_mul_of_pos_left _ ha3_pos)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hq4_gt : 29 < q4 :=
    lt_of_lt_of_le hx2_gt (le_trans (Nat.le_mul_of_pos_left _ ha4_pos)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  -- Exact factorizations of 2*u^2 - 1 .. 2*u^2 + 3 in ℕ
  have hm0_eq : 2 * u ^ 2 - 1 = C0 * q0 :=
    quad_mul_nat_sub1 hc_pos hC0_M (Nat.mul_div_cancel' hC0_dvd)
  have hm1_eq : 2 * u ^ 2 = 2 * 11 ^ (p - 1) * q1 ^ 2 := by
    have hu_eq : u = C1 * q1 := by
      have h1 : C1 * a1 = M := Nat.mul_div_cancel' hC1_M
      have h2 : C1 * d1 = c := Nat.mul_div_cancel' hC1_dvd
      calc u = (C1 * a1) * x + C1 * d1 := by rw [h1, h2]
        _ = C1 * q1 := by dsimp only [q1]; ring
    rw [hu_eq, mul_pow]
    have hC1_sq : C1 ^ 2 = 11 ^ (p - 1) := by
      simp only [C1, ← pow_mul, hk_eq, mul_comm]
    rw [hC1_sq]; ring
  have hm2_eq : 2 * u ^ 2 + 1 = C2 * q2 :=
    quad_mul_nat (α := 2) (β := 1) hC2_M (Nat.mul_div_cancel' hC2_dvd)
  have hm3_eq : 2 * u ^ 2 + 2 = 4 * 13 ^ (p - 1) * q3 := by
    have hu2 := quad_mul_nat (α := 1) (β := 1) (x := x) hC3_M (by simpa using Nat.mul_div_cancel' hC3_dvd)
    have hq3_eq' : 1 * M * (M / C3) * x ^ 2 + 2 * 1 * (M / C3) * c * x + d3 = q3 := by
      dsimp only [q3, a3, b3]; ring
    rw [one_mul, hq3_eq'] at hu2
    calc 2 * u ^ 2 + 2 = 2 * (u ^ 2 + 1) := by ring
      _ = 2 * (C3 * q3) := by rw [hu2]
      _ = 4 * 13 ^ (p - 1) * q3 := by dsimp only [C3]; ring
  have hm4_eq : 2 * u ^ 2 + 3 = C4 * q4 :=
    quad_mul_nat (α := 2) (β := 3) hC4_M (Nat.mul_div_cancel' hC4_dvd)
  exact lower_part3_finish hp3 hu_pos hq0_p hq1_p hq2_p hq3_p hq4_p
    hq0_gt hq1_gt hq2_gt hq3_gt hq4_gt hm0_eq hm1_eq hm2_eq hm3_eq hm4_eq

end OMA.P_oeis_a119479

theorem OMA.solution : type_of% @OMA.S_oeis_a119479.main := by
  intro hH
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp hp3
    exact ⟨OMA.P_oeis_a119479.lower_two_mul_ge_two hH hp.two_le,
      OMA.P_oeis_a119479.upper_part1 hp hp3⟩
  · intro p q hp hq hpq hg4
    have h2 : 2 ≤ p * q := by nlinarith [hp.two_le, hq.two_le]
    have hlow : 3 ∈ OMA.S_oeis_a119479.runs (2 * p * q) := by
      simpa [mul_assoc] using OMA.P_oeis_a119479.lower_two_mul_ge_two hH h2
    exact ⟨hlow, OMA.P_oeis_a119479.upper_part2 hp hq hpq hg4⟩
  · intro p hp hp_odd
    exact ⟨OMA.P_oeis_a119479.lower_part3 hH hp hp_odd,
      OMA.P_oeis_a119479.upper_part3 hp hp_odd⟩
  · intro n hn4 h4dvd hn3
    obtain ⟨t, rfl⟩ := h4dvd
    have ht2 : 2 ≤ t := by omega
    have ht_ne3 : t ≠ 3 := by rintro rfl; exact hn3 (by decide)
    have hlow : 7 ∈ OMA.S_oeis_a119479.runs (4 * t) := by
      by_cases ht2' : t = 2
      · subst ht2'; exact OMA.P_oeis_a119479.lower_part4_eight hH
      · exact OMA.P_oeis_a119479.lower_part4_ge_four hH (by omega)
    exact ⟨hlow, OMA.P_oeis_a119479.upper_part4 hn3⟩
