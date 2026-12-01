import OMAStatements.S_oeis_a273379

open OMA.S_oeis_a273379

namespace OeisA273379Proof

private lemma card_divisors_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma card_divisors_mul_of_coprime {a b : ℕ} (hcop : a.Coprime b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun xy _ => xy.1 * xy.2) ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Nat.mem_divisors] at hxy ⊢
    exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1, mul_ne_zero ha hb⟩
  · rintro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
    dsimp only at heq
    simp only [Finset.mem_product, Nat.mem_divisors] at h1 h2
    have hcop1 : x1.Coprime y2 := hcop.coprime_dvd_left h1.1.1 |>.coprime_dvd_right h2.2.1
    have hcop2 : x2.Coprime y1 := hcop.coprime_dvd_left h2.1.1 |>.coprime_dvd_right h1.2.1
    have hx12 : x1 ∣ x2 := hcop1.dvd_of_dvd_mul_right ⟨y1, heq.symm⟩
    have hx21 : x2 ∣ x1 := hcop2.dvd_of_dvd_mul_right ⟨y2, heq⟩
    have hx : x1 = x2 := Nat.dvd_antisymm hx12 hx21
    have hx0 : x1 ≠ 0 := ne_zero_of_dvd_ne_zero ha h1.1.1
    have hy : y1 = y2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx0) (by simpa [hx] using heq)
    exact Prod.ext hx hy
  · intro d hd
    simp only [Nat.mem_divisors] at hd
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hd.1
    exact ⟨(x, y), by simp [Nat.mem_divisors, hx, hy, ha, hb], rfl⟩

private def prodPow : List ℕ → List ℕ → ℕ
  | [], _ => 1
  | _, [] => 1
  | p :: ps, e :: es => p ^ e * prodPow ps es

private def prodDiv : List ℕ → ℕ
  | [] => 1
  | e :: es => (e + 1) * prodDiv es

private def NonInc : ℕ → List ℕ → Prop
  | _, [] => True
  | max_e, e :: es => e ≤ max_e ∧ NonInc e es

private lemma prodPow_pos (ps es : List ℕ) (hps : ∀ p ∈ ps, 0 < p) : 0 < prodPow ps es := by
  induction ps generalizing es with
  | nil => simp [prodPow]
  | cons p ps ih =>
    cases es with
    | nil => simp [prodPow]
    | cons e es =>
      simp only [prodPow]
      exact Nat.mul_pos (Nat.pow_pos (hps p (by simp))) (ih es (fun q hq => hps q (by simp [hq])))

private lemma nonInc_zero_eq (ps es : List ℕ) (hlen : es.length = ps.length) (hni : NonInc 0 es) :
    prodPow ps es = 1 ∧ prodDiv es = 1 := by
  induction ps generalizing es with
  | nil =>
    cases es with
    | nil => simp [prodPow, prodDiv]
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      rcases hni with ⟨he0, hni'⟩
      have he : e = 0 := Nat.eq_zero_of_le_zero he0
      subst he
      obtain ⟨h1, h2⟩ := ih es (by simpa using hlen) hni'
      simp [prodPow, prodDiv, h1, h2]

private def checkLoop (checkRest : ℕ → ℕ → ℕ → Bool) (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, e, cur_n, cur_d =>
      if 107442720 ≤ cur_n then true else checkRest e cur_n (cur_d * (e + 1))
  | rem + 1, e, cur_n, cur_d =>
      if 107442720 ≤ cur_n then true
      else checkRest e cur_n (cur_d * (e + 1)) &&
           checkLoop checkRest p rem (e + 1) (cur_n * p) cur_d

private def checkAll : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, cur_n, cur_d => decide (107442720 ≤ cur_n ∨ cur_d ≤ 768)
  | _, 0, cur_n, cur_d => decide (107442720 ≤ cur_n ∨ cur_d ≤ 768)
  | p :: ps, max_e + 1, cur_n, cur_d =>
      checkLoop (checkAll ps) p (max_e + 1) 0 cur_n cur_d

private lemma checkLoop_sound (ps : List ℕ) (hps : ∀ q ∈ ps, 0 < q)
    (checkRest : ℕ → ℕ → ℕ → Bool)
    (hrest : ∀ e' cur_n' cur_d', checkRest e' cur_n' cur_d' = true →
      ∀ es, es.length = ps.length → NonInc e' es →
        cur_n' * prodPow ps es < 107442720 → cur_d' * prodDiv es ≤ 768)
    (p : ℕ) (hp : 0 < p) (rem : ℕ) :
    ∀ e cur_n cur_d, checkLoop checkRest p rem e cur_n cur_d = true →
      ∀ k ≤ rem, ∀ es, es.length = ps.length → NonInc (e + k) es →
        cur_n * p ^ k * prodPow ps es < 107442720 →
          cur_d * (e + k + 1) * prodDiv es ≤ 768 := by
  induction rem with
  | zero =>
    intro e cur_n cur_d hchk k hk es hlen hni hlt
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have hpp : 0 < prodPow ps es := prodPow_pos ps es hps
    have hnot : ¬ 107442720 ≤ cur_n := by
      intro hge
      have : cur_n ≤ cur_n * p ^ 0 * prodPow ps es := by
        simpa using Nat.le_mul_of_pos_right cur_n hpp
      omega
    simp only [checkLoop, hnot, ↓reduceIte] at hchk
    exact hrest e cur_n (cur_d * (e + 1)) hchk es hlen (by simpa using hni) (by simpa using hlt)
  | succ rem ih =>
    intro e cur_n cur_d hchk k hk es hlen hni hlt
    have hpp : 0 < prodPow ps es := prodPow_pos ps es hps
    have hnot : ¬ 107442720 ≤ cur_n := by
      intro hge
      have hpos : 0 < p ^ k * prodPow ps es := Nat.mul_pos (Nat.pow_pos hp) hpp
      have : cur_n ≤ cur_n * p ^ k * prodPow ps es := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_right cur_n hpos
      omega
    simp only [checkLoop, hnot, ↓reduceIte, Bool.and_eq_true] at hchk
    cases k with
    | zero =>
      exact hrest e cur_n (cur_d * (e + 1)) hchk.1 es hlen (by simpa using hni) (by simpa using hlt)
    | succ k' =>
      have hk' : k' ≤ rem := Nat.le_of_succ_le_succ hk
      have hni' : NonInc (e + 1 + k') es := by
        convert hni using 1
        omega
      have hlt' : cur_n * p * p ^ k' * prodPow ps es < 107442720 := by
        have hpow : p ^ (k' + 1) = p * p ^ k' := by rw [pow_succ, mul_comm]
        rw [hpow, ← mul_assoc] at hlt
        exact hlt
      have hres := ih (e + 1) (cur_n * p) cur_d hchk.2 k' hk' es hlen hni' hlt'
      convert hres using 2
      ring

private lemma checkAll_sound (ps : List ℕ) (hps : ∀ q ∈ ps, 0 < q) :
    ∀ max_e cur_n cur_d, checkAll ps max_e cur_n cur_d = true →
      ∀ es, es.length = ps.length → NonInc max_e es →
        cur_n * prodPow ps es < 107442720 → cur_d * prodDiv es ≤ 768 := by
  induction ps with
  | nil =>
    intro max_e cur_n cur_d hchk es hlen _ hlt
    cases es with
    | nil =>
      simp only [checkAll, decide_eq_true_eq] at hchk
      simp only [prodPow, mul_one] at hlt
      simp only [prodDiv, mul_one]
      omega
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    intro max_e cur_n cur_d hchk es hlen hni hlt
    cases max_e with
    | zero =>
      simp only [checkAll, decide_eq_true_eq] at hchk
      obtain ⟨h1, h2⟩ := nonInc_zero_eq (p :: ps) es hlen hni
      rw [h1, mul_one] at hlt
      rw [h2, mul_one]
      omega
    | succ max_e =>
      cases es with
      | nil => simp at hlen
      | cons e es =>
        simp only [checkAll] at hchk
        have hps' : ∀ q ∈ ps, 0 < q := fun q hq => hps q (by simp [hq])
        have hp : 0 < p := hps p (by simp)
        rcases hni with ⟨he_le, hni'⟩
        have hres := checkLoop_sound ps hps' (checkAll ps) (ih hps') p hp (max_e + 1)
          0 cur_n cur_d hchk e he_le es (by simpa using hlen) (by simpa using hni')
          (by simpa [prodPow, mul_assoc] using hlt)
        simpa [prodDiv, mul_assoc] using hres

private lemma checkAll_ok : checkAll [2, 3, 5, 7, 11, 13, 17, 19] 26 1 1 = true := by
  decide

private lemma card_divisors_107442720 : (107442720 : ℕ).divisors.card = 768 := by
  have hfac : (107442720 : ℕ) = 2 ^ 5 * (3 ^ 3 * (5 ^ 1 * (7 ^ 1 * (11 ^ 1 * (17 ^ 1 * 19 ^ 1))))) := by
    norm_num
  rw [hfac]
  rw [card_divisors_mul_of_coprime (by norm_num)]
  rw [card_divisors_mul_of_coprime (by norm_num)]
  rw [card_divisors_mul_of_coprime (by norm_num)]
  rw [card_divisors_mul_of_coprime (by norm_num)]
  rw [card_divisors_mul_of_coprime (by norm_num)]
  rw [card_divisors_mul_of_coprime (by norm_num)]
  rw [card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num),
      card_divisors_prime_pow (by norm_num)]

private lemma coprime_pow_mul_div {m p q : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    let a := m.factorization p
    let b := m.factorization q
    let r := m / (p ^ a * q ^ b)
    m = r * (p ^ a * q ^ b) ∧ r.Coprime p ∧ r.Coprime q := by
  intro a b r
  have hpa : p ^ a ∣ m := Nat.ordProj_dvd m p
  have hqb : q ^ b ∣ m := Nat.ordProj_dvd m q
  have hcop_pq : (p ^ a).Coprime (q ^ b) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow a b
  have hdvd : p ^ a * q ^ b ∣ m := hcop_pq.mul_dvd_of_dvd_of_dvd hpa hqb
  have hmr : m = r * (p ^ a * q ^ b) := (Nat.div_mul_cancel hdvd).symm
  have hrp : r.Coprime p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hpr
    obtain ⟨t, ht⟩ := hpr
    have hpa1 : p ^ (a + 1) ∣ m := by
      refine ⟨t * q ^ b, ?_⟩
      rw [hmr, ht, pow_succ]
      ring
    have hle := (hp.pow_dvd_iff_le_factorization hm).mp hpa1
    omega
  have hrq : r.Coprime q := by
    rw [Nat.coprime_comm]
    refine hq.coprime_iff_not_dvd.mpr ?_
    intro hqr
    obtain ⟨t, ht⟩ := hqr
    have hqb1 : q ^ (b + 1) ∣ m := by
      refine ⟨t * p ^ a, ?_⟩
      rw [hmr, ht, pow_succ]
      ring
    have hle := (hq.pow_dvd_iff_le_factorization hm).mp hqb1
    omega
  exact ⟨hmr, hrp, hrq⟩

private lemma prime_mem_small {p : ℕ} (hp : p.Prime) (hle : p ≤ 19) :
    p ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by
  interval_cases p <;> first | decide | exact absurd hp (by norm_num)

private lemma prime_dvd_le_19_of_val_ge {m : ℕ} (hm_pos : 0 < m) (hm_lt : m < 107442720)
    (hval_ge : ∀ p q : ℕ, p.Prime → q.Prime → p < q → m.factorization q ≤ m.factorization p) :
    ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 19 := by
  have hm0 : m ≠ 0 := hm_pos.ne'
  intro p hp hpm
  by_contra hgt
  push Not at hgt
  have hp1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hpm
  have hdvd_small : ∀ s : ℕ, s.Prime → s ≤ 19 → s ∣ m := by
    intro s hs hs19
    have hle := hval_ge s p hs hp (by omega)
    exact (hs.dvd_iff_one_le_factorization hm0).mpr (le_trans hp1 hle)
  have h2 : 2 ∣ m := hdvd_small 2 (by norm_num) (by norm_num)
  have h3 : 3 ∣ m := hdvd_small 3 (by norm_num) (by norm_num)
  have h5 : 5 ∣ m := hdvd_small 5 (by norm_num) (by norm_num)
  have h7 : 7 ∣ m := hdvd_small 7 (by norm_num) (by norm_num)
  have h11 : 11 ∣ m := hdvd_small 11 (by norm_num) (by norm_num)
  have h13 : 13 ∣ m := hdvd_small 13 (by norm_num) (by norm_num)
  have h17 : 17 ∣ m := hdvd_small 17 (by norm_num) (by norm_num)
  have h19 : 19 ∣ m := hdvd_small 19 (by norm_num) (by norm_num)
  have hprod_small : 9699690 ∣ m := by
    have cp : ∀ {a b : ℕ}, a.Prime → b.Prime → a ≠ b → a.Coprime b :=
      fun ha hb hne => (Nat.coprime_primes ha hb).mpr hne
    have h23 : 2 * 3 ∣ m := (cp (by norm_num) (by norm_num) (by norm_num)).mul_dvd_of_dvd_of_dvd h2 h3
    have h235 : 2 * 3 * 5 ∣ m :=
      ((cp (by norm_num) (by norm_num) (by norm_num)).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_dvd_of_dvd_of_dvd h23 h5
    have h2357 : 2 * 3 * 5 * 7 ∣ m :=
      (((cp (by norm_num) (by norm_num) (by norm_num)).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_dvd_of_dvd_of_dvd h235 h7
    have h235711 : 2 * 3 * 5 * 7 * 11 ∣ m :=
      ((((cp (by norm_num) (by norm_num) (by norm_num)).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_dvd_of_dvd_of_dvd h2357 h11
    have h23571113 : 2 * 3 * 5 * 7 * 11 * 13 ∣ m :=
      (((((cp (by norm_num) (by norm_num) (by norm_num)).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_dvd_of_dvd_of_dvd h235711 h13
    have h2357111317 : 2 * 3 * 5 * 7 * 11 * 13 * 17 ∣ m :=
      ((((((cp (by norm_num) (by norm_num) (by norm_num)).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_dvd_of_dvd_of_dvd h23571113 h17
    have h235711131719 : 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 ∣ m :=
      (((((((cp (by norm_num) (by norm_num) (by norm_num)).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_left
        (cp (by norm_num) (by norm_num) (by norm_num))).mul_dvd_of_dvd_of_dvd h2357111317 h19
    simpa only [show 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 = 9699690 by norm_num] using h235711131719
  have hcop_p : (9699690 : ℕ).Coprime p := by
    rw [Nat.coprime_comm]
    refine hp.coprime_iff_not_dvd.mpr ?_
    intro hp9
    have hfac9 : (9699690 : ℕ) = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 := by norm_num
    rw [hfac9] at hp9
    have hcases : p ∣ 2 ∨ p ∣ 3 ∨ p ∣ 5 ∨ p ∣ 7 ∨ p ∣ 11 ∨ p ∣ 13 ∨ p ∣ 17 ∨ p ∣ 19 := by
      rcases hp.dvd_mul.mp hp9 with h1 | h19'
      · rcases hp.dvd_mul.mp h1 with h2' | h17'
        · rcases hp.dvd_mul.mp h2' with h3' | h13'
          · rcases hp.dvd_mul.mp h3' with h4' | h11'
            · rcases hp.dvd_mul.mp h4' with h5' | h7'
              · rcases hp.dvd_mul.mp h5' with h6' | h5''
                · rcases hp.dvd_mul.mp h6' with h2'' | h3''
                  · exact Or.inl h2''
                  · exact Or.inr (Or.inl h3'')
                · exact Or.inr (Or.inr (Or.inl h5''))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h7')))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11'))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h13')))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h17'))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h19'))))))
    have hle19 : p ≤ 19 := by
      rcases hcases with hd | hd | hd | hd | hd | hd | hd | hd
      · exact le_trans (Nat.le_of_dvd (by decide) hd) (by decide)
      · exact le_trans (Nat.le_of_dvd (by decide) hd) (by decide)
      · exact le_trans (Nat.le_of_dvd (by decide) hd) (by decide)
      · exact le_trans (Nat.le_of_dvd (by decide) hd) (by decide)
      · exact le_trans (Nat.le_of_dvd (by decide) hd) (by decide)
      · exact le_trans (Nat.le_of_dvd (by decide) hd) (by decide)
      · exact le_trans (Nat.le_of_dvd (by decide) hd) (by decide)
      · exact Nat.le_of_dvd (by decide) hd
    exact absurd hle19 (not_le_of_gt hgt)
  have hbig : 9699690 * p ∣ m := hcop_p.mul_dvd_of_dvd_of_dvd hprod_small hpm
  have hle_m : 9699690 * p ≤ m := Nat.le_of_dvd hm_pos hbig
  have h20 : 9699690 * 20 ≤ 9699690 * p := Nat.mul_le_mul_left 9699690 hgt
  have hconst : 107442720 ≤ 9699690 * 20 := by norm_num
  exact absurd (le_trans (le_trans hconst h20) hle_m) (not_le_of_gt hm_lt)

private lemma largelyComposite_107442720 : LargelyComposite 107442720 := by
  refine ⟨by norm_num, ?_⟩
  rw [card_divisors_107442720]
  by_contra h
  push Not at h
  have hex : ∃ m : ℕ, 0 < m ∧ m < 107442720 ∧ 768 < m.divisors.card := by
    obtain ⟨m, hm1, hm2, hm3⟩ := h
    exact ⟨m, hm1, hm2, hm3⟩
  classical
  obtain ⟨m, hm_pos, hm_lt, hm_card, hm_min⟩ :
      ∃ m : ℕ, 0 < m ∧ m < 107442720 ∧ 768 < m.divisors.card ∧
        ∀ m' < m, ¬ (0 < m' ∧ m' < 107442720 ∧ 768 < m'.divisors.card) :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1, (Nat.find_spec hex).2.2,
      fun m' hm' => Nat.find_min hex hm'⟩
  have hm0 : m ≠ 0 := hm_pos.ne'
  have hval_ge : ∀ p q : ℕ, p.Prime → q.Prime → p < q → m.factorization q ≤ m.factorization p := by
    intro p q hp hq hpq
    by_contra hlt
    push Not at hlt
    set a := m.factorization p
    set b := m.factorization q
    set r := m / (p ^ a * q ^ b)
    obtain ⟨hmr, hrp, hrq⟩ := coprime_pow_mul_div hm0 hp hq (ne_of_lt hpq)
    change m = r * (p ^ a * q ^ b) at hmr
    change r.Coprime p at hrp
    change r.Coprime q at hrq
    have hr_pos : 0 < r := by
      by_contra hr0
      have hr_eq : r = 0 := Nat.eq_zero_of_not_pos hr0
      rw [hr_eq, zero_mul] at hmr
      exact hm0 hmr
    let m' := r * (p ^ b * q ^ a)
    have hm'_pos : 0 < m' :=
      Nat.mul_pos hr_pos (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos))
    have hswap_lt : p ^ b * q ^ a < p ^ a * q ^ b := by
      have hb : b = a + (b - a) := by omega
      have hba : 0 < b - a := by omega
      have h1 : p ^ b * q ^ a = (p ^ a * q ^ a) * p ^ (b - a) := by
        conv_lhs => rw [hb, pow_add]
        ring
      have h2 : p ^ a * q ^ b = (p ^ a * q ^ a) * q ^ (b - a) := by
        conv_lhs => rw [hb, pow_add]
        ring
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpq (by omega))
        (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.pow_pos hq.pos))
    have hm'_lt_m : m' < m := by
      change r * (p ^ b * q ^ a) < m
      rw [hmr]
      exact Nat.mul_lt_mul_of_pos_left hswap_lt hr_pos
    have hcop_pq1 : (p ^ a).Coprime (q ^ b) :=
      ((Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)).pow a b
    have hcop_pq2 : (p ^ b).Coprime (q ^ a) :=
      ((Nat.coprime_primes hp hq).mpr (ne_of_lt hpq)).pow b a
    have hcop_r1 : r.Coprime (p ^ a * q ^ b) := (hrp.pow_right a).mul_right (hrq.pow_right b)
    have hcop_r2 : r.Coprime (p ^ b * q ^ a) := (hrp.pow_right b).mul_right (hrq.pow_right a)
    have hcard_eq : m'.divisors.card = m.divisors.card := by
      change (r * (p ^ b * q ^ a)).divisors.card = m.divisors.card
      conv_rhs => rw [hmr]
      rw [card_divisors_mul_of_coprime hcop_r2, card_divisors_mul_of_coprime hcop_r1,
          card_divisors_mul_of_coprime hcop_pq2, card_divisors_mul_of_coprime hcop_pq1,
          card_divisors_prime_pow hp, card_divisors_prime_pow hq,
          card_divisors_prime_pow hp, card_divisors_prime_pow hq]
      ring
    exact hm_min m' hm'_lt_m ⟨hm'_pos, lt_trans hm'_lt_m hm_lt, hcard_eq ▸ hm_card⟩
  have hprime_le : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 19 :=
    prime_dvd_le_19_of_val_ge hm_pos hm_lt hval_ge
  set e0 := m.factorization 2
  set e1 := m.factorization 3
  set e2 := m.factorization 5
  set e3 := m.factorization 7
  set e4 := m.factorization 11
  set e5 := m.factorization 13
  set e6 := m.factorization 17
  set e7 := m.factorization 19
  have hsupp : m.factorization.support ⊆ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by
    intro p hp
    have hpm : p.Prime ∧ p ∣ m := by
      have hp' := Nat.mem_primeFactors.mp (by simpa [Nat.support_factorization] using hp)
      exact ⟨hp'.1, hp'.2.1⟩
    exact prime_mem_small hpm.1 (hprime_le p hpm.1 hpm.2)
  have hm_eq : m = 2 ^ e0 * (3 ^ e1 * (5 ^ e2 * (7 ^ e3 * (11 ^ e4 * (13 ^ e5 * (17 ^ e6 * 19 ^ e7)))))) := by
    have hprod := Nat.prod_factorization_pow_eq_self hm0
    rw [← hprod]
    rw [Finsupp.prod_of_support_subset m.factorization hsupp (fun a b => a ^ b) (fun _ _ => pow_zero _)]
    simp [e0, e1, e2, e3, e4, e5, e6, e7]
  have hcop_pow : ∀ {p q : ℕ} (hp : p.Prime) (hq : q.Prime), p ≠ q → ∀ a b : ℕ, (p ^ a).Coprime (q ^ b) :=
    fun hp hq hne a b => ((Nat.coprime_primes hp hq).mpr hne).pow a b
  have hm_card_eq :
      m.divisors.card =
        (e0 + 1) * ((e1 + 1) * ((e2 + 1) * ((e3 + 1) * ((e4 + 1) * ((e5 + 1) * ((e6 + 1) * (e7 + 1))))))) := by
    rw [hm_eq]
    have hc6 : (17 ^ e6).Coprime (19 ^ e7) := hcop_pow (by norm_num) (by norm_num) (by norm_num) e6 e7
    have hc5 : (13 ^ e5).Coprime (17 ^ e6 * 19 ^ e7) :=
      (hcop_pow (by norm_num) (by norm_num) (by norm_num) e5 e6).mul_right
        (hcop_pow (by norm_num) (by norm_num) (by norm_num) e5 e7)
    have hc4 : (11 ^ e4).Coprime (13 ^ e5 * (17 ^ e6 * 19 ^ e7)) :=
      (hcop_pow (by norm_num) (by norm_num) (by norm_num) e4 e5).mul_right
        ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e4 e6).mul_right
          (hcop_pow (by norm_num) (by norm_num) (by norm_num) e4 e7))
    have hc3 : (7 ^ e3).Coprime (11 ^ e4 * (13 ^ e5 * (17 ^ e6 * 19 ^ e7))) :=
      (hcop_pow (by norm_num) (by norm_num) (by norm_num) e3 e4).mul_right
        ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e3 e5).mul_right
          ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e3 e6).mul_right
            (hcop_pow (by norm_num) (by norm_num) (by norm_num) e3 e7)))
    have hc2 : (5 ^ e2).Coprime (7 ^ e3 * (11 ^ e4 * (13 ^ e5 * (17 ^ e6 * 19 ^ e7)))) :=
      (hcop_pow (by norm_num) (by norm_num) (by norm_num) e2 e3).mul_right
        ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e2 e4).mul_right
          ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e2 e5).mul_right
            ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e2 e6).mul_right
              (hcop_pow (by norm_num) (by norm_num) (by norm_num) e2 e7))))
    have hc1 : (3 ^ e1).Coprime (5 ^ e2 * (7 ^ e3 * (11 ^ e4 * (13 ^ e5 * (17 ^ e6 * 19 ^ e7))))) :=
      (hcop_pow (by norm_num) (by norm_num) (by norm_num) e1 e2).mul_right
        ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e1 e3).mul_right
          ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e1 e4).mul_right
            ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e1 e5).mul_right
              ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e1 e6).mul_right
                (hcop_pow (by norm_num) (by norm_num) (by norm_num) e1 e7)))))
    have hc0 : (2 ^ e0).Coprime (3 ^ e1 * (5 ^ e2 * (7 ^ e3 * (11 ^ e4 * (13 ^ e5 * (17 ^ e6 * 19 ^ e7)))))) :=
      (hcop_pow (by norm_num) (by norm_num) (by norm_num) e0 e1).mul_right
        ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e0 e2).mul_right
          ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e0 e3).mul_right
            ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e0 e4).mul_right
              ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e0 e5).mul_right
                ((hcop_pow (by norm_num) (by norm_num) (by norm_num) e0 e6).mul_right
                  (hcop_pow (by norm_num) (by norm_num) (by norm_num) e0 e7))))))
    rw [card_divisors_mul_of_coprime hc0,
        card_divisors_mul_of_coprime hc1,
        card_divisors_mul_of_coprime hc2,
        card_divisors_mul_of_coprime hc3,
        card_divisors_mul_of_coprime hc4,
        card_divisors_mul_of_coprime hc5,
        card_divisors_mul_of_coprime hc6,
        card_divisors_prime_pow (by norm_num),
        card_divisors_prime_pow (by norm_num),
        card_divisors_prime_pow (by norm_num),
        card_divisors_prime_pow (by norm_num),
        card_divisors_prime_pow (by norm_num),
        card_divisors_prime_pow (by norm_num),
        card_divisors_prime_pow (by norm_num),
        card_divisors_prime_pow (by norm_num)]
  have he0_le : e0 ≤ 26 := by
    by_contra hgt
    push Not at hgt
    have h2pow : 2 ^ 27 ≤ 2 ^ e0 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2dvd : 2 ^ e0 ∣ m := Nat.ordProj_dvd m 2
    have h2le : 2 ^ e0 ≤ m := Nat.le_of_dvd hm_pos h2dvd
    omega
  have hni : NonInc 26 [e0, e1, e2, e3, e4, e5, e6, e7] := by
    refine ⟨he0_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · exact hval_ge 2 3 (by norm_num) (by norm_num) (by norm_num)
    · exact hval_ge 3 5 (by norm_num) (by norm_num) (by norm_num)
    · exact hval_ge 5 7 (by norm_num) (by norm_num) (by norm_num)
    · exact hval_ge 7 11 (by norm_num) (by norm_num) (by norm_num)
    · exact hval_ge 11 13 (by norm_num) (by norm_num) (by norm_num)
    · exact hval_ge 13 17 (by norm_num) (by norm_num) (by norm_num)
    · exact hval_ge 17 19 (by norm_num) (by norm_num) (by norm_num)
  have hbound := checkAll_sound [2, 3, 5, 7, 11, 13, 17, 19] (by decide) 26 1 1 checkAll_ok
    [e0, e1, e2, e3, e4, e5, e6, e7] rfl hni
    (by
      have hpp : prodPow [2, 3, 5, 7, 11, 13, 17, 19] [e0, e1, e2, e3, e4, e5, e6, e7] = m := by
        rw [hm_eq]
        simp [prodPow]
      simpa [hpp] using hm_lt)
  have hpd : prodDiv [e0, e1, e2, e3, e4, e5, e6, e7] = m.divisors.card := by
    rw [hm_card_eq]
    simp [prodDiv]
  rw [one_mul, hpd] at hbound
  omega

private lemma consecutivePrimes_13_17 : ConsecutivePrimes 13 17 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro t ht h1 h2
  interval_cases t <;> norm_num at ht

private lemma consecutivePrimes_17_19 : ConsecutivePrimes 17 19 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  intro t ht h1 h2
  have h18 : t = 18 := by omega
  subst h18
  norm_num at ht

private lemma prime_dvd_107442720_le_19 (t : ℕ) (ht : t.Prime) (hdvd : t ∣ 107442720) :
    t ≤ 19 := by
  have hfac : (107442720 : ℕ) = 2 ^ 5 * 3 ^ 3 * 5 * 7 * 11 * 17 * 19 := by norm_num
  rw [hfac] at hdvd
  rcases ht.dvd_mul.mp hdvd with h1 | h19
  · rcases ht.dvd_mul.mp h1 with h2 | h17
    · rcases ht.dvd_mul.mp h2 with h3 | h11
      · rcases ht.dvd_mul.mp h3 with h4 | h7
        · rcases ht.dvd_mul.mp h4 with h5 | h5'
          · rcases ht.dvd_mul.mp h5 with h2p | h3p
            · have := ht.dvd_of_dvd_pow h2p
              exact le_trans (Nat.le_of_dvd (by norm_num) this) (by norm_num)
            · have := ht.dvd_of_dvd_pow h3p
              exact le_trans (Nat.le_of_dvd (by norm_num) this) (by norm_num)
          · exact le_trans (Nat.le_of_dvd (by norm_num) h5') (by norm_num)
        · exact le_trans (Nat.le_of_dvd (by norm_num) h7) (by norm_num)
      · exact le_trans (Nat.le_of_dvd (by norm_num) h11) (by norm_num)
    · exact le_trans (Nat.le_of_dvd (by norm_num) h17) (by norm_num)
  · exact Nat.le_of_dvd (by norm_num) h19

end OeisA273379Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a273379.main := by
  refine ⟨107442720, 13, 17, 19, OeisA273379Proof.largelyComposite_107442720,
    OeisA273379Proof.consecutivePrimes_13_17, OeisA273379Proof.consecutivePrimes_17_19,
    by norm_num, by norm_num, by norm_num, OeisA273379Proof.prime_dvd_107442720_le_19⟩
