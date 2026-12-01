import OMAStatements.S_oeis_a036820

namespace OMA.P_oeis_a036820

open Finset Polynomial
open scoped PowerSeries PowerSeries.WithPiTopology
open OMA.S_oeis_a036820

/-- `∏ j ∈ Icc 1 n, (1 - Q ^ j)`. -/
def qFac {R : Type*} [CommRing R] (Q : R) (n : ℕ) : R :=
  ∏ j ∈ Icc 1 n, (1 - Q ^ j)

lemma qFac_zero {R : Type*} [CommRing R] (Q : R) : qFac Q 0 = 1 := by
  simp [qFac]

lemma qFac_succ {R : Type*} [CommRing R] (Q : R) (n : ℕ) :
    qFac Q (n + 1) = qFac Q n * (1 - Q ^ (n + 1)) := by
  rw [qFac, qFac, Finset.prod_Icc_succ_top (by omega)]

lemma qFac_split {R : Type*} [CommRing R] (Q : R) {a b : ℕ} (hab : a ≤ b) :
    qFac Q a * ∏ j ∈ Icc (a + 1) b, (1 - Q ^ j) = qFac Q b := by
  unfold qFac
  rw [← prod_union]
  · congr 1
    ext j
    simp only [mem_union, mem_Icc]
    omega
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [mem_Icc] at hj1 hj2
    omega

/-- `q`-binomial polynomial defined by the `q`-Pascal recurrence. -/
def qBinom {R : Type*} [CommRing R] (Q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | M + 1, r + 1 => qBinom Q M (r + 1) + Q ^ (M - r) * qBinom Q M r

lemma qBinom_of_lt {R : Type*} [CommRing R] (Q : R) :
    ∀ M r : ℕ, M < r → qBinom Q M r = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | M + 1, 0, h => by omega
  | M + 1, r + 1, h => by
      simp only [qBinom, qBinom_of_lt Q M (r + 1) (by omega), qBinom_of_lt Q M r (by omega),
        mul_zero, add_zero]

lemma qBinom_self {R : Type*} [CommRing R] (Q : R) :
    ∀ M : ℕ, qBinom Q M M = 1
  | 0 => rfl
  | M + 1 => by
      simp [qBinom, qBinom_of_lt Q M (M + 1) (by omega), qBinom_self Q M]

lemma qBinom_mul_qFac {R : Type*} [CommRing R] (Q : R) :
    ∀ M r : ℕ, r ≤ M → qBinom Q M r * qFac Q r * qFac Q (M - r) = qFac Q M
  | 0, 0, _ => by simp [qBinom, qFac]
  | 0, r + 1, h => by omega
  | M + 1, 0, _ => by simp [qBinom, qFac]
  | M + 1, r + 1, h => by
      rcases eq_or_lt_of_le h with h_eq | h_lt
      · have hr : r = M := by omega
        subst hr
        simp [qBinom_self, qFac_zero]
      · have h1 : qBinom Q M (r + 1) * qFac Q (r + 1) * qFac Q (M - (r + 1)) = qFac Q M :=
          qBinom_mul_qFac Q M (r + 1) (by omega)
        have h2 : qBinom Q M r * qFac Q r * qFac Q (M - r) = qFac Q M :=
          qBinom_mul_qFac Q M r (by omega)
        have hm1 : M + 1 - (r + 1) = (M - (r + 1)) + 1 := by omega
        have hm2 : (M - (r + 1)) + 1 = M - r := by omega
        have hexp : M - r + (r + 1) = M + 1 := by omega
        calc
          qBinom Q (M + 1) (r + 1) * qFac Q (r + 1) * qFac Q (M + 1 - (r + 1))
              = (qBinom Q M (r + 1) + Q ^ (M - r) * qBinom Q M r) *
                  qFac Q (r + 1) * qFac Q (M - r) := by
                simp only [qBinom, hm1, hm2]
          _ = (qBinom Q M (r + 1) * qFac Q (r + 1) * qFac Q (M - (r + 1))) * (1 - Q ^ (M - r)) +
                Q ^ (M - r) * (qBinom Q M r * qFac Q r * qFac Q (M - r)) * (1 - Q ^ (r + 1)) := by
                rw [show qFac Q (M - r) = qFac Q (M - (r + 1)) * (1 - Q ^ (M - r)) by
                    rw [← hm2, qFac_succ],
                  show qFac Q (r + 1) = qFac Q r * (1 - Q ^ (r + 1)) from qFac_succ Q r]
                ring
          _ = qFac Q M * (1 - Q ^ (M - r)) + Q ^ (M - r) * qFac Q M * (1 - Q ^ (r + 1)) := by
                rw [h1, h2]
          _ = qFac Q M * (1 - Q ^ (M - r) + Q ^ (M - r) - Q ^ (M - r + (r + 1))) := by
                rw [pow_add]; ring
          _ = qFac Q (M + 1) := by
                rw [hexp, qFac_succ]; ring

lemma qBinom_theorem {R : Type*} [CommRing R] (A B Q : R) (M : ℕ) :
    ∏ m ∈ range M, (A - B * Q ^ m) =
      ∑ r ∈ range (M + 1),
        (-1) ^ r * Q ^ (r * (r - 1) / 2) * qBinom Q M r * A ^ (M - r) * B ^ r := by
  induction M with
  | zero => simp [qBinom]
  | succ M ih =>
      rw [prod_range_succ, ih]
      have split_mul :
          (∑ r ∈ range (M + 1),
            (-1) ^ r * Q ^ (r * (r - 1) / 2) * qBinom Q M r * A ^ (M - r) * B ^ r) *
            (A - B * Q ^ M) =
          (∑ r ∈ range (M + 1),
            (-1) ^ r * Q ^ (r * (r - 1) / 2) * qBinom Q M r * A ^ (M + 1 - r) * B ^ r) -
          (∑ r ∈ range (M + 1),
            (-1) ^ r * Q ^ (r * (r - 1) / 2 + M) * qBinom Q M r * A ^ (M - r) * B ^ (r + 1)) := by
        rw [mul_sub, sum_mul, sum_mul]
        congr 1
        · refine sum_congr rfl fun r hr => ?_
          rw [mem_range] at hr
          have hMr : M - r + 1 = M + 1 - r := by omega
          rw [← hMr, pow_succ]
          ring
        · refine sum_congr rfl fun r _ => ?_
          rw [pow_add, pow_succ]
          ring
      rw [split_mul]
      have s1 :
          (∑ r ∈ range (M + 1),
            (-1) ^ r * Q ^ (r * (r - 1) / 2) * qBinom Q M r * A ^ (M + 1 - r) * B ^ r) =
          ∑ r ∈ range (M + 2),
            (-1) ^ r * Q ^ (r * (r - 1) / 2) * qBinom Q M r * A ^ (M + 1 - r) * B ^ r := by
        rw [sum_range_succ _ (M + 1), qBinom_of_lt Q M (M + 1) (by omega)]
        simp
      have s2 :
          (∑ r ∈ range (M + 1),
            (-1) ^ r * Q ^ (r * (r - 1) / 2 + M) * qBinom Q M r * A ^ (M - r) * B ^ (r + 1)) =
          ∑ r ∈ range (M + 2),
            if r = 0 then 0 else
              - ((-1) ^ r * Q ^ (r * (r - 1) / 2 + (M - (r - 1))) *
                qBinom Q M (r - 1) * A ^ (M + 1 - r) * B ^ r) := by
        rw [sum_range_succ' _ (M + 1)]
        simp only [↓reduceIte, add_zero]
        refine sum_congr rfl fun r hr => ?_
        rw [mem_range] at hr
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have hexp : (r + 1) * r / 2 + (M - r) = r * (r - 1) / 2 + M := by
          have htri : (r + 1) * r / 2 = r * (r - 1) / 2 + r := by
            rcases r with _ | r
            · simp
            · rw [Nat.succ_sub_one]
              have : (r + 1 + 1) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
              rw [this, Nat.add_mul_div_left _ _ (by omega)]
          omega
        have hsub : M + 1 - (r + 1) = M - r := by omega
        rw [hexp, hsub, pow_succ (-1 : R) r]
        ring
      rw [s1, s2, ← sum_sub_distrib]
      refine sum_congr rfl fun r hr => ?_
      rw [mem_range] at hr
      rcases r with _ | r
      · simp [qBinom]
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, qBinom, sub_neg_eq_add]
        rw [pow_add]
        ring

lemma qFac_X_pow_five_ne_zero (n : ℕ) : qFac ((X : ℤ[X]) ^ 5) n ≠ 0 := by
  have hev1 (m : ℕ) : eval 0 (qFac ((X : ℤ[X]) ^ 5) m) = 1 := by
    induction m with
    | zero => simp [qFac_zero]
    | succ m ih =>
        rw [qFac_succ, eval_mul, ih, eval_sub, eval_one, eval_pow, eval_pow, eval_X]
        simp
  intro h
  have hev := congrArg (eval 0) h
  rw [hev1 n, eval_zero] at hev
  exact one_ne_zero hev

lemma qFac_mul_qBinom_X_pow_five (N r : ℕ) (hr : r ≤ 2 * N) :
    qFac ((X : ℤ[X]) ^ 5) N * qBinom ((X : ℤ[X]) ^ 5) (2 * N) r =
      (∏ j ∈ Icc (min r (2 * N - r) + 1) N, (1 - (X : ℤ[X]) ^ (5 * j))) *
        (∏ j ∈ Icc (max r (2 * N - r) + 1) (2 * N), (1 - (X : ℤ[X]) ^ (5 * j))) := by
  set Q : ℤ[X] := X ^ 5
  have hq : ∀ j : ℕ, 1 - Q ^ j = 1 - (X : ℤ[X]) ^ (5 * j) := fun j => by
    simp [Q, pow_mul]
  simp_rw [← hq]
  set m := min r (2 * N - r)
  set M' := max r (2 * N - r)
  have hmN : m ≤ N := by omega
  have hM'2N : M' ≤ 2 * N := by omega
  have hne : qFac Q r * qFac Q (2 * N - r) ≠ 0 :=
    mul_ne_zero (qFac_X_pow_five_ne_zero r) (qFac_X_pow_five_ne_zero (2 * N - r))
  apply mul_right_cancel₀ hne
  have hleft :
      qFac Q N * qBinom Q (2 * N) r * (qFac Q r * qFac Q (2 * N - r)) =
        qFac Q N * qFac Q (2 * N) := by
    calc
      qFac Q N * qBinom Q (2 * N) r * (qFac Q r * qFac Q (2 * N - r))
          = qFac Q N * (qBinom Q (2 * N) r * qFac Q r * qFac Q (2 * N - r)) := by ring
      _ = qFac Q N * qFac Q (2 * N) := by rw [qBinom_mul_qFac Q (2 * N) r hr]
  have hfac_mm : qFac Q m * qFac Q M' = qFac Q r * qFac Q (2 * N - r) := by
    rcases le_total r (2 * N - r) with h | h
    · simp [m, M', min_eq_left h, max_eq_right h]
    · simp [m, M', min_eq_right h, max_eq_left h, mul_comm]
  rw [hleft, ← hfac_mm]
  calc
    qFac Q N * qFac Q (2 * N)
        = (qFac Q m * ∏ j ∈ Icc (m + 1) N, (1 - Q ^ j)) *
            (qFac Q M' * ∏ j ∈ Icc (M' + 1) (2 * N), (1 - Q ^ j)) := by
          rw [qFac_split Q hmN, qFac_split Q hM'2N]
    _ = (∏ j ∈ Icc (m + 1) N, (1 - Q ^ j)) *
          (∏ j ∈ Icc (M' + 1) (2 * N), (1 - Q ^ j)) * (qFac Q m * qFac Q M') := by ring

lemma sum_five_mul_add_one (N : ℕ) :
    2 * (∑ k ∈ range N, (5 * k + 1)) = 5 * N * N - 3 * N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [sum_range_succ, mul_add, ih]
      have hle1 : 3 * N ≤ 5 * N * N := by rcases N with _ | n <;> [simp; nlinarith]
      have hle2 : 3 * (N + 1) ≤ 5 * (N + 1) * (N + 1) := by nlinarith
      zify [hle1, hle2]
      ring

lemma lhs_reindexed (N : ℕ) :
    ∏ m ∈ range (2 * N), ((X : ℤ[X]) ^ (5 * N) - X * (X ^ 5) ^ m) =
      (-1) ^ N * X ^ ((15 * N * N - 3 * N) / 2) *
        ∏ k ∈ range N, ((1 - (X : ℤ[X]) ^ (5 * k + 1)) * (1 - (X : ℤ[X]) ^ (5 * k + 4))) := by
  rw [show 2 * N = N + N by omega, prod_range_add]
  have h1 :
      ∏ k ∈ range N, ((X : ℤ[X]) ^ (5 * N) - X * (X ^ 5) ^ k) =
        (-1) ^ N * X ^ (∑ k ∈ range N, (5 * k + 1)) *
          ∏ k ∈ range N, (1 - (X : ℤ[X]) ^ (5 * k + 4)) := by
    have hreflect :
        ∏ k ∈ range N, ((X : ℤ[X]) ^ (5 * N) - X * (X ^ 5) ^ k) =
          ∏ k ∈ range N, ((X : ℤ[X]) ^ (5 * N) - X * (X ^ 5) ^ (N - 1 - k)) :=
      (prod_range_reflect (fun k => (X : ℤ[X]) ^ (5 * N) - X * (X ^ 5) ^ k) N).symm
    rw [hreflect]
    have hterm : ∀ k ∈ range N,
        (X : ℤ[X]) ^ (5 * N) - X * (X ^ 5) ^ (N - 1 - k) =
          ((-1 : ℤ[X]) * X ^ (5 * (N - 1 - k) + 1)) * (1 - X ^ (5 * k + 4)) := by
      intro k hk
      rw [mem_range] at hk
      have hexp : 5 * (N - 1 - k) + 1 + (5 * k + 4) = 5 * N := by omega
      calc
        (X : ℤ[X]) ^ (5 * N) - X * (X ^ 5) ^ (N - 1 - k)
            = X ^ (5 * (N - 1 - k) + 1 + (5 * k + 4)) - X ^ (5 * (N - 1 - k) + 1) := by
              rw [hexp, ← pow_mul, ← pow_succ']
        _ = ((-1 : ℤ[X]) * X ^ (5 * (N - 1 - k) + 1)) * (1 - X ^ (5 * k + 4)) := by
              rw [pow_add]; ring
    rw [prod_congr rfl hterm, prod_mul_distrib, prod_mul_distrib, prod_const, card_range,
      prod_pow_eq_pow_sum]
    have hsum_ref :
        ∑ k ∈ range N, (5 * (N - 1 - k) + 1) = ∑ k ∈ range N, (5 * k + 1) :=
      sum_range_reflect (fun k => 5 * k + 1) N
    rw [hsum_ref]
  have h2 :
      ∏ k ∈ range N, ((X : ℤ[X]) ^ (5 * N) - X * (X ^ 5) ^ (N + k)) =
        X ^ (5 * N * N) * ∏ k ∈ range N, (1 - (X : ℤ[X]) ^ (5 * k + 1)) := by
    have hterm : ∀ k ∈ range N,
        (X : ℤ[X]) ^ (5 * N) - X * (X ^ 5) ^ (N + k) =
          X ^ (5 * N) * (1 - X ^ (5 * k + 1)) := by
      intro k _
      have hexp : 5 * N + (5 * k + 1) = 5 * (N + k) + 1 := by omega
      calc
        (X : ℤ[X]) ^ (5 * N) - X * (X ^ 5) ^ (N + k)
            = X ^ (5 * N) - X ^ (5 * (N + k) + 1) := by
              rw [← pow_mul, ← pow_succ']
        _ = X ^ (5 * N) * (1 - X ^ (5 * k + 1)) := by
              rw [← hexp, pow_add]; ring
    rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, card_range, ← pow_mul]
  rw [h1, h2, prod_mul_distrib]
  have hexp_tot :
      ∑ k ∈ range N, (5 * k + 1) + 5 * N * N = (15 * N * N - 3 * N) / 2 := by
    have hs := sum_five_mul_add_one N
    have hle1 : 3 * N ≤ 5 * N * N := by rcases N with _ | n <;> [simp; nlinarith]
    have hle2 : 3 * N ≤ 15 * N * N := by rcases N with _ | n <;> [simp; nlinarith]
    have h2eq : 2 * (∑ k ∈ range N, (5 * k + 1) + 5 * N * N) = 15 * N * N - 3 * N := by
      zify [hle2]
      zify [hle1] at hs
      linarith
    omega
  rw [← hexp_tot, pow_add]
  ring

lemma negOnePow_natCast_eq (n : ℕ) : (Int.negOnePow (n : ℤ) : ℤ) = (-1 : ℤ) ^ n := by
  rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
  · have he : Even (n : ℤ) := ⟨t, by omega⟩
    rw [Int.negOnePow_even _ he, Units.val_one]
    have hn : Even n := ⟨t, by omega⟩
    exact (Even.neg_one_pow hn).symm
  · have ho : Odd (n : ℤ) := ⟨t, by omega⟩
    rw [Int.negOnePow_odd _ ho, Units.val_neg, Units.val_one]
    have hn : Odd n := ⟨t, by omega⟩
    exact (Odd.neg_one_pow hn).symm

lemma qBinom_pentagonal_poly (N : ℕ) :
    qFac ((X : ℤ[X]) ^ 5) N *
        ∏ k ∈ range N, ((1 - (X : ℤ[X]) ^ (5 * k + 1)) * (1 - (X : ℤ[X]) ^ (5 * k + 4))) =
      ∑ k ∈ Icc (-(N : ℤ)) N,
        C (Int.negOnePow k : ℤ) * X ^ (k * (5 * k - 3) / 2).toNat *
          (∏ j ∈ Icc (N - k.natAbs + 1) N, (1 - (X : ℤ[X]) ^ (5 * j))) *
          (∏ j ∈ Icc (N + k.natAbs + 1) (2 * N), (1 - (X : ℤ[X]) ^ (5 * j))) := by
  have hthm := qBinom_theorem ((X : ℤ[X]) ^ (5 * N)) X (X ^ 5) (2 * N)
  have hlhs := congrArg (fun p => qFac ((X : ℤ[X]) ^ 5) N * p) hthm
  rw [lhs_reindexed N] at hlhs
  have hne : (-1 : ℤ[X]) ^ N * X ^ ((15 * N * N - 3 * N) / 2) ≠ 0 := by
    apply mul_ne_zero
    · exact pow_ne_zero N (neg_ne_zero.mpr one_ne_zero)
    · exact pow_ne_zero _ X_ne_zero
  apply mul_left_cancel₀ hne
  have hlhs' :
      ((-1 : ℤ[X]) ^ N * X ^ ((15 * N * N - 3 * N) / 2)) *
        (qFac ((X : ℤ[X]) ^ 5) N *
          ∏ k ∈ range N, ((1 - (X : ℤ[X]) ^ (5 * k + 1)) * (1 - (X : ℤ[X]) ^ (5 * k + 4)))) =
        qFac ((X : ℤ[X]) ^ 5) N *
          ((-1 : ℤ[X]) ^ N * X ^ ((15 * N * N - 3 * N) / 2) *
            ∏ k ∈ range N, ((1 - (X : ℤ[X]) ^ (5 * k + 1)) * (1 - (X : ℤ[X]) ^ (5 * k + 4)))) := by
    ring
  rw [hlhs', hlhs, mul_sum, mul_sum]
  refine sum_bij (fun r _ => (r : ℤ) - N) ?_ ?_ ?_ ?_
  · intro r hr
    rw [mem_range] at hr
    rw [mem_Icc]
    omega
  · intro r1 _ r2 _ h
    omega
  · intro k hk
    rw [mem_Icc] at hk
    refine ⟨(k + N).toNat, ?_, ?_⟩
    · rw [mem_range]
      omega
    · omega
  · intro r hr
    rw [mem_range] at hr
    have hr_le : r ≤ 2 * N := by omega
    set k : ℤ := (r : ℤ) - N
    have hk_def : k = (r : ℤ) - N := rfl
    have hmin : min r (2 * N - r) = N - k.natAbs := by omega
    have hmax : max r (2 * N - r) = N + k.natAbs := by omega
    have hsgn : (-1 : ℤ[X]) ^ r = (-1 : ℤ[X]) ^ N * C (Int.negOnePow k : ℤ) := by
      have hkN : (r : ℤ) = (N : ℤ) + k := by omega
      have heq : (-1 : ℤ) ^ r = (-1 : ℤ) ^ N * (Int.negOnePow k : ℤ) := by
        rw [← negOnePow_natCast_eq r, ← negOnePow_natCast_eq N, hkN, Int.negOnePow_add,
          Units.val_mul]
      have hcast := congrArg (C : ℤ →+* ℤ[X]) heq
      simpa using hcast
    have hexp_nn : 0 ≤ k * (5 * k - 3) := by
      rcases le_or_gt k 0 with hk0 | hk0
      · exact mul_nonneg_of_nonpos_of_nonpos hk0 (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have hexp_even : 2 ∣ k * (5 * k - 3) := by
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨m * (5 * k - 3), ?_⟩
        rw [hm]; ring
      · refine ⟨k * (5 * m + 1), ?_⟩
        rw [hm]; ring
    have htri_even : 2 ∣ r * (r - 1) := by
      rcases Nat.even_or_odd r with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨m * (r - 1), ?_⟩
        rw [hm]; ring
      · have : r - 1 = 2 * m := by omega
        refine ⟨r * m, ?_⟩
        rw [this]; ring
    have hN_even : 2 ∣ 15 * N * N - 3 * N := by
      have hle1 : 3 * N ≤ 15 * N * N := by rcases N with _ | n <;> [simp; nlinarith]
      rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hle2 : 3 * m ≤ 30 * m * m := by rcases m with _ | m <;> [simp; nlinarith]
        refine ⟨30 * m * m - 3 * m, ?_⟩
        zify [hle1, hle2]
        rw [show (N : ℤ) = 2 * m by omega]
        ring
      · refine ⟨30 * m * m + 27 * m + 6, ?_⟩
        zify [hle1]
        rw [show (N : ℤ) = 2 * m + 1 by omega]
        ring
    have hexp :
        5 * (r * (r - 1) / 2) + 5 * N * (2 * N - r) + r =
          (15 * N * N - 3 * N) / 2 + (k * (5 * k - 3) / 2).toNat := by
      have hle_N : 3 * N ≤ 15 * N * N := by rcases N with _ | n <;> [simp; nlinarith]
      have hk_div_nn : 0 ≤ k * (5 * k - 3) / 2 := Int.ediv_nonneg hexp_nn (by omega)
      have h1_nat : 2 * (r * (r - 1) / 2) = r * (r - 1) := by
        obtain ⟨t, ht⟩ := htri_even
        omega
      have h2_nat : 2 * ((15 * N * N - 3 * N) / 2) = 15 * N * N - 3 * N := by
        obtain ⟨t, ht⟩ := hN_even
        omega
      have h3 : 2 * (k * (5 * k - 3) / 2) = k * (5 * k - 3) := by
        obtain ⟨t, ht⟩ := hexp_even
        omega
      have h1_z : (2 : ℤ) * ↑(r * (r - 1) / 2) = (r : ℤ) * ((r : ℤ) - 1) := by
        rcases r with _ | r
        · simp
        · have hsub : r + 1 - 1 = r := rfl
          have h1n := h1_nat
          rw [hsub] at h1n ⊢
          zify at h1n ⊢
          linarith
      have h2_z : (2 : ℤ) * ↑((15 * N * N - 3 * N) / 2) = 15 * (N : ℤ) * N - 3 * N := by
        zify [hle_N] at h2_nat ⊢
        exact h2_nat
      have h_toNat : ((k * (5 * k - 3) / 2).toNat : ℤ) = k * (5 * k - 3) / 2 :=
        Int.toNat_of_nonneg hk_div_nn
      have h2_eq :
          2 * (5 * ((r * (r - 1) / 2 : ℕ) : ℤ) + 5 * (N : ℤ) * ((2 * N - r : ℕ) : ℤ) + (r : ℤ)) =
            2 * (((15 * N * N - 3 * N) / 2 : ℕ) : ℤ) + 2 * (k * (5 * k - 3) / 2) := by
        calc
          2 * (5 * ((r * (r - 1) / 2 : ℕ) : ℤ) + 5 * (N : ℤ) * ((2 * N - r : ℕ) : ℤ) + (r : ℤ))
              = 5 * (2 * ((r * (r - 1) / 2 : ℕ) : ℤ)) + 10 * (N : ℤ) * ((2 * N - r : ℕ) : ℤ) +
                  2 * (r : ℤ) := by ring
          _ = 5 * ((r : ℤ) * ((r : ℤ) - 1)) + 10 * (N : ℤ) * ((2 * N - r : ℕ) : ℤ) +
                  2 * (r : ℤ) := by rw [h1_z]
          _ = (15 * (N : ℤ) * N - 3 * N) + k * (5 * k - 3) := by
                zify [hr_le]; rw [hk_def]; ring
          _ = 2 * (((15 * N * N - 3 * N) / 2 : ℕ) : ℤ) + 2 * (k * (5 * k - 3) / 2) := by
                rw [← h2_z]; congr 1; exact h3.symm
      have h2_nat_eq :
          2 * (5 * (r * (r - 1) / 2) + 5 * N * (2 * N - r) + r) =
            2 * ((15 * N * N - 3 * N) / 2 + (k * (5 * k - 3) / 2).toNat) := by
        have hz : ((2 * (5 * (r * (r - 1) / 2) + 5 * N * (2 * N - r) + r) : ℕ) : ℤ) =
            ((2 * ((15 * N * N - 3 * N) / 2 + (k * (5 * k - 3) / 2).toNat) : ℕ) : ℤ) := by
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, h_toNat]
          linarith [h2_eq]
        exact Int.ofNat.inj hz
      omega
    have hqbin := qFac_mul_qBinom_X_pow_five N r hr_le
    rw [hmin, hmax] at hqbin
    calc
      qFac (X ^ 5) N *
          ((-1) ^ r * (X ^ 5) ^ (r * (r - 1) / 2) * qBinom (X ^ 5) (2 * N) r *
            (X ^ (5 * N)) ^ (2 * N - r) * X ^ r)
          = (-1) ^ r * X ^ (5 * (r * (r - 1) / 2) + 5 * N * (2 * N - r) + r) *
              (qFac (X ^ 5) N * qBinom (X ^ 5) (2 * N) r) := by
            rw [← pow_mul, ← pow_mul, pow_add, pow_add]
            ring
      _ = ((-1) ^ N * X ^ ((15 * N * N - 3 * N) / 2)) *
            (C (Int.negOnePow k : ℤ) * X ^ (k * (5 * k - 3) / 2).toNat *
              (∏ j ∈ Icc (N - k.natAbs + 1) N, (1 - X ^ (5 * j))) *
              (∏ j ∈ Icc (N + k.natAbs + 1) (2 * N), (1 - X ^ (5 * j)))) := by
            rw [hqbin, hsgn, hexp, pow_add]
            ring

lemma coeff_prod_eq_one_of_lt {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ[X]) (d : ℕ)
    (hf : ∀ i ∈ s, ∀ e < d, (f i).coeff e = (1 : ℤ[X]).coeff e) :
    ∀ e < d, (∏ i ∈ s, f i).coeff e = (1 : ℤ[X]).coeff e := by
  induction s using Finset.induction_on with
  | empty => intro e _; simp
  | @insert a s ha ih =>
      intro e he
      rw [prod_insert ha, coeff_mul]
      have ih' : ∀ e' < d, (∏ i ∈ s, f i).coeff e' = (1 : ℤ[X]).coeff e' :=
        ih (fun i hi => hf i (mem_insert_of_mem hi))
      have ha' := hf a (mem_insert_self a s)
      rcases e with _ | e
      · simp [ha' 0 he, ih' 0 he]
      · rw [coeff_one, if_neg (Nat.succ_ne_zero e)]
        apply sum_eq_zero
        intro p hp
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        have hp1 : p.1 < d := by omega
        have hp2 : p.2 < d := by omega
        rw [ha' p.1 hp1, ih' p.2 hp2, coeff_one, coeff_one]
        split_ifs with h1 h2
        · omega
        · simp
        · simp
        · simp

lemma coeff_one_sub_X_pow_eq_one_of_lt {m e : ℕ} (_hm : 0 < m) (he : e < m) :
    (1 - (X : ℤ[X]) ^ m).coeff e = (1 : ℤ[X]).coeff e := by
  rw [coeff_sub, coeff_X_pow, if_neg (by omega), sub_zero]

lemma lhs_coeff_eq_hept (N d : ℕ) (hd : d ≤ 5 * N) :
    (qFac ((X : ℤ[X]) ^ 5) N *
        ∏ k ∈ range N, ((1 - (X : ℤ[X]) ^ (5 * k + 1)) * (1 - (X : ℤ[X]) ^ (5 * k + 4)))).coeff d =
      (∑ k ∈ Icc (-(N : ℤ)) N,
        C (Int.negOnePow k : ℤ) * X ^ (k * (5 * k - 3) / 2).toNat).coeff d := by
  rw [qBinom_pentagonal_poly N, finsetSum_coeff, finsetSum_coeff]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Icc] at hk
  set e_k := (k * (5 * k - 3) / 2).toNat
  set P_k : ℤ[X] :=
    (∏ j ∈ Icc (N - k.natAbs + 1) N, (1 - (X : ℤ[X]) ^ (5 * j))) *
      (∏ j ∈ Icc (N + k.natAbs + 1) (2 * N), (1 - (X : ℤ[X]) ^ (5 * j)))
  have hbound : 5 * N < e_k + 5 * (N - k.natAbs + 1) := by
    set m := k.natAbs
    have hmN : m ≤ N := by omega
    have hquad : 5 * (m : ℤ) * m + 8 ≥ 13 * m := by
      rcases m with _ | _ | _ | m
      · norm_num
      · norm_num
      · norm_num
      · push_cast; nlinarith
    have hm_sq : (m : ℤ) * m = k * k := by
      rcases le_or_gt 0 k with hk0 | hk0
      · have : (m : ℤ) = k := by omega
        rw [this]
      · have : (m : ℤ) = -k := by omega
        rw [this]; ring
    have hk_eq : k * (5 * k - 3) ≥ 5 * (m : ℤ) * m - 3 * m := by
      have hm_ge1 : (m : ℤ) ≥ k := by omega
      have hm_ge2 : (m : ℤ) ≥ -k := by omega
      nlinarith
    have hk_nn : 0 ≤ k * (5 * k - 3) := by
      rcases le_or_gt k 0 with h | h <;> nlinarith
    have hk_even : 2 ∣ k * (5 * k - 3) := by
      rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
      · refine ⟨t * (5 * k - 3), ?_⟩
        rw [ht]; ring
      · refine ⟨k * (5 * t + 1), ?_⟩
        rw [ht]; ring
    have hek : (e_k : ℤ) = k * (5 * k - 3) / 2 :=
      Int.toNat_of_nonneg (Int.ediv_nonneg hk_nn (by omega))
    have hek2 : 2 * (e_k : ℤ) = k * (5 * k - 3) := by
      obtain ⟨t, ht⟩ := hk_even
      rw [hek]
      omega
    zify [hmN]
    linarith
  have hP_coeff : ∀ e < 5 * (N - k.natAbs + 1), P_k.coeff e = (1 : ℤ[X]).coeff e := by
    intro e he
    rw [coeff_mul]
    have hP1 : ∀ e' < 5 * (N - k.natAbs + 1),
        (∏ j ∈ Icc (N - k.natAbs + 1) N, (1 - (X : ℤ[X]) ^ (5 * j))).coeff e' =
          (1 : ℤ[X]).coeff e' :=
      coeff_prod_eq_one_of_lt _ _ _ fun j hj e' he' => by
        rw [mem_Icc] at hj
        exact coeff_one_sub_X_pow_eq_one_of_lt (by omega) (by omega)
    have hP2 : ∀ e' < 5 * (N - k.natAbs + 1),
        (∏ j ∈ Icc (N + k.natAbs + 1) (2 * N), (1 - (X : ℤ[X]) ^ (5 * j))).coeff e' =
          (1 : ℤ[X]).coeff e' :=
      coeff_prod_eq_one_of_lt _ _ _ fun j hj e' he' => by
        rw [mem_Icc] at hj
        exact coeff_one_sub_X_pow_eq_one_of_lt (by omega) (by omega)
    rcases e with _ | e
    · simp [hP1 0 he, hP2 0 he]
    · rw [coeff_one, if_neg (Nat.succ_ne_zero e)]
      apply sum_eq_zero
      intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [hP1 p.1 (by omega), hP2 p.2 (by omega), coeff_one, coeff_one]
      split_ifs with ha hb
      · omega
      · simp
      · simp
      · simp
  have hmul :
      (C (Int.negOnePow k : ℤ) * X ^ e_k *
          (∏ j ∈ Icc (N - k.natAbs + 1) N, (1 - (X : ℤ[X]) ^ (5 * j))) *
          (∏ j ∈ Icc (N + k.natAbs + 1) (2 * N), (1 - (X : ℤ[X]) ^ (5 * j)))).coeff d =
        (C (Int.negOnePow k : ℤ) * (X ^ e_k * P_k)).coeff d := by
    congr 1
    ring
  rw [hmul, coeff_C_mul, coeff_C_mul]
  congr 1
  rw [coeff_X_pow_mul', coeff_X_pow]
  split_ifs with hde hde2
  · rw [hP_coeff (d - e_k) (by omega), coeff_one, if_pos (by omega)]
  · rw [hP_coeff (d - e_k) (by omega), coeff_one, if_neg (by omega)]
  · omega
  · rfl

lemma prod_F_eq_lhs (N : ℕ) :
    ∏ i ∈ range (5 * N),
      (if (i + 1) % 5 ≠ 2 ∧ (i + 1) % 5 ≠ 3 then 1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1) else 1) =
      ((qFac ((X : ℤ[X]) ^ 5) N *
        ∏ k ∈ range N, ((1 - (X : ℤ[X]) ^ (5 * k + 1)) * (1 - (X : ℤ[X]) ^ (5 * k + 4))) : ℤ[X]) :
        PowerSeries ℤ) := by
  induction N with
  | zero => simp [qFac_zero]
  | succ N ih =>
      rw [show 5 * (N + 1) = 5 * N + 5 by omega, prod_range_add, ih]
      have h5 :
          ∏ x ∈ range 5,
            (if (5 * N + x + 1) % 5 ≠ 2 ∧ (5 * N + x + 1) % 5 ≠ 3 then
              1 - (PowerSeries.X : PowerSeries ℤ) ^ (5 * N + x + 1) else 1) =
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ (5 * N + 1)) *
              (1 - (PowerSeries.X : PowerSeries ℤ) ^ (5 * N + 4)) *
              (1 - (PowerSeries.X : PowerSeries ℤ) ^ (5 * (N + 1))) := by
        rw [prod_range_succ, prod_range_succ, prod_range_succ, prod_range_succ, prod_range_succ,
          prod_range_zero, one_mul]
        rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
          if_pos (by omega)]
        simp only [mul_one, add_zero]
        have h5N : 5 * N + 4 + 1 = 5 * (N + 1) := by omega
        have h5N3 : 5 * N + 3 + 1 = 5 * N + 4 := by omega
        rw [h5N, h5N3]
      rw [h5]
      push_cast [qFac_succ, prod_range_succ, ← pow_mul]
      ring

lemma k_le_hept {k : ℕ} (hk : 1 ≤ k) : k ≤ hept k := by
  unfold hept
  split_ifs with h
  · set m := (k + 1) / 2
    have hm : 1 ≤ m := by omega
    have hk_eq : k = 2 * m - 1 := by omega
    have hquad : 2 * (2 * m - 1) ≤ m * (5 * m - 3) := by
      zify [show 1 ≤ 2 * m by omega, show 3 ≤ 5 * m by omega]
      nlinarith
    omega
  · set m := k / 2
    have hm : 1 ≤ m := by omega
    have hk_eq : k = 2 * m := by omega
    have hquad : 2 * (2 * m) ≤ m * (5 * m + 3) := by nlinarith
    omega

lemma hept_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ hept k :=
  le_trans hk (k_le_hept hk)

lemma hept_odd (m : ℕ) (hm : 1 ≤ m) :
    hept (2 * m - 1) = ((m : ℤ) * (5 * m - 3) / 2).toNat := by
  have hmod : (2 * m - 1) % 2 = 1 := by omega
  have hdiv : (2 * m - 1 + 1) / 2 = m := by omega
  rw [hept, if_pos hmod, hdiv]
  have hle : 3 ≤ 5 * m := by omega
  have hnn : 0 ≤ (m : ℤ) * (5 * m - 3) / 2 := Int.ediv_nonneg (by nlinarith) (by omega)
  zify [hle, hnn]
  have h2 : 2 * ((m : ℤ) * (5 * m - 3) / 2) = m * (5 * m - 3) := by
    rcases Int.even_or_odd (m : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have : (m : ℤ) * (5 * m - 3) = 2 * (t * (5 * m - 3)) := by rw [ht]; ring
      omega
    · have : (m : ℤ) * (5 * m - 3) = 2 * (m * (5 * t + 1)) := by rw [ht]; ring
      omega
  omega

lemma hept_even (m : ℕ) (hm : 1 ≤ m) :
    hept (2 * m) = ((- (m : ℤ)) * (5 * (- (m : ℤ)) - 3) / 2).toNat := by
  have hmod : (2 * m) % 2 ≠ 1 := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  rw [hept, if_neg hmod, hdiv]
  have hnum : (-(m : ℤ)) * (5 * -(m : ℤ) - 3) = (m : ℤ) * (5 * m + 3) := by ring
  rw [hnum]
  have hnn : 0 ≤ (m : ℤ) * (5 * m + 3) / 2 := Int.ediv_nonneg (by nlinarith) (by omega)
  zify [hnn]
  have h2 : 2 * ((m : ℤ) * (5 * m + 3) / 2) = m * (5 * m + 3) := by
    rcases Int.even_or_odd (m : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have : (m : ℤ) * (5 * m + 3) = 2 * (t * (5 * m + 3)) := by rw [ht]; ring
      omega
    · have : (m : ℤ) * (5 * m + 3) = 2 * (m * (5 * t + 4)) := by rw [ht]; ring
      omega
  omega

lemma negOnePow_pos_eq_neg_sgn (m : ℕ) (hm : 1 ≤ m) :
    (Int.negOnePow (m : ℤ) : ℤ) = - sgn (2 * m - 1) := by
  unfold sgn
  have hsub : 2 * m - 1 - 1 = 2 * (m - 1) := by omega
  rw [hsub]
  rcases Nat.even_or_odd (m - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hmod : 2 * (m - 1) % 4 < 2 := by omega
    have hm_odd : Odd (m : ℤ) := ⟨t, by omega⟩
    rw [Int.negOnePow_odd _ hm_odd]
    simp [hmod]
  · have hmod : ¬ (2 * (m - 1) % 4 < 2) := by omega
    have hm_even : Even (m : ℤ) := ⟨t + 1, by omega⟩
    rw [Int.negOnePow_even _ hm_even]
    simp [hmod]

lemma negOnePow_neg_eq_neg_sgn (m : ℕ) (hm : 1 ≤ m) :
    (Int.negOnePow (-(m : ℤ)) : ℤ) = - sgn (2 * m) := by
  unfold sgn
  have hsub : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
  rw [hsub]
  rcases Nat.even_or_odd (m - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hmod : (2 * (m - 1) + 1) % 4 < 2 := by omega
    have hm_odd : Odd (-(m : ℤ)) := ⟨-(t + 1), by omega⟩
    rw [Int.negOnePow_odd _ hm_odd]
    simp [hmod]
  · have hmod : ¬ ((2 * (m - 1) + 1) % 4 < 2) := by omega
    have hm_even : Even (-(m : ℤ)) := ⟨-(t + 1), by omega⟩
    rw [Int.negOnePow_even _ hm_even]
    simp [hmod]

lemma sum_hept_poly_eq (N : ℕ) :
    (∑ k ∈ Icc (-(N : ℤ)) N,
      C (Int.negOnePow k : ℤ) * X ^ (k * (5 * k - 3) / 2).toNat) =
      1 - ∑ k ∈ Icc 1 (2 * N), C (sgn k) * (X : ℤ[X]) ^ hept k := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hIcc :
          Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) =
            insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Icc (-(N : ℤ)) N)) := by
        ext k
        simp only [mem_Icc, mem_insert]
        omega
      have h1 : -((N + 1 : ℕ) : ℤ) ∉ insert ((N + 1 : ℕ) : ℤ) (Icc (-(N : ℤ)) N) := by
        simp only [mem_insert, mem_Icc]
        omega
      have h2 : ((N + 1 : ℕ) : ℤ) ∉ Icc (-(N : ℤ)) N := by
        simp only [mem_Icc]
        omega
      rw [hIcc, sum_insert h1, sum_insert h2, ih]
      have hIcc2 :
          Icc 1 (2 * (N + 1)) = insert (2 * N + 2) (insert (2 * N + 1) (Icc 1 (2 * N))) := by
        ext k
        simp only [mem_Icc, mem_insert]
        omega
      have h21 : 2 * N + 2 ∉ insert (2 * N + 1) (Icc 1 (2 * N)) := by
        simp only [mem_insert, mem_Icc]
        omega
      have h22 : 2 * N + 1 ∉ Icc 1 (2 * N) := by
        simp only [mem_Icc]
        omega
      rw [hIcc2, sum_insert h21, sum_insert h22]
      have h_odd := hept_odd (N + 1) (by omega)
      have h_even := hept_even (N + 1) (by omega)
      have hs_odd := negOnePow_pos_eq_neg_sgn (N + 1) (by omega)
      have hs_even := negOnePow_neg_eq_neg_sgn (N + 1) (by omega)
      rw [show 2 * (N + 1) - 1 = 2 * N + 1 by omega] at h_odd hs_odd
      rw [show 2 * (N + 1) = 2 * N + 2 by omega] at h_even hs_even
      rw [← h_odd, ← h_even, hs_odd, hs_even]
      simp only [map_neg]
      ring

lemma part1 (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = rowSum n := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let cond : ℕ → Prop := fun i => i % 5 ≠ 2 ∧ i % 5 ≠ 3
  let g : ℕ → PowerSeries ℤ := fun i =>
    if cond (i + 1) then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * j) else 1
  let F : ℕ → PowerSeries ℤ := fun i =>
    if cond (i + 1) then 1 - (PowerSeries.X : PowerSeries ℤ) ^ (i + 1) else 1
  have ha_eq :
      (PowerSeries.mk fun d => (a d : ℤ)) =
        PowerSeries.mk fun d => (#(Nat.Partition.restricted d cond) : ℤ) := rfl
  have hg : HasProd g (PowerSeries.mk fun d => (a d : ℤ)) := by
    rw [ha_eq]
    exact Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ cond
  rw [HasProd, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hg
  have hev : ∀ᶠ s in Filter.atTop, ∀ d ≤ n,
      PowerSeries.coeff d (∏ i ∈ s, g i) = (a d : ℤ) := by
    have h_ev : ∀ d : ℕ, ∀ᶠ s in Filter.atTop,
        PowerSeries.coeff d (∏ i ∈ s, g i) = (a d : ℤ) := fun d => by
      have hd := hg d
      rw [nhds_discrete] at hd
      simpa using hd (Set.mem_singleton ((PowerSeries.coeff d) (PowerSeries.mk fun d => (a d : ℤ))))
    have h_range : ∀ m : ℕ, ∀ᶠ s in Filter.atTop, ∀ d ≤ m,
        PowerSeries.coeff d (∏ i ∈ s, g i) = (a d : ℤ) := by
      intro m
      induction m with
      | zero => exact (h_ev 0).mono fun s hs d hd => by rw [show d = 0 by omega]; exact hs
      | succ m ih =>
          refine (ih.and (h_ev (m + 1))).mono fun s ⟨hs1, hs2⟩ d hd => ?_
          rcases eq_or_lt_of_le hd with rfl | hlt
          · exact hs2
          · exact hs1 d (by omega)
    exact h_range n
  rw [Filter.eventually_atTop] at hev
  obtain ⟨s0, hs0⟩ := hev
  set N := n + 1 + s0.sup id
  have hsub : s0 ⊆ range (5 * N) := by
    intro i hi
    rw [mem_range]
    have hle : i ≤ s0.sup id := le_sup (f := id) hi
    omega
  have hG_coeff : ∀ d ≤ n, PowerSeries.coeff d (∏ i ∈ range (5 * N), g i) = (a d : ℤ) :=
    fun d hd => hs0 (range (5 * N)) hsub d hd
  have hGF : (∏ i ∈ range (5 * N), g i) * (∏ i ∈ range (5 * N), F i) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    dsimp only [g, F]
    split_ifs with hc
    · simp_rw [pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
    · exact mul_one 1
  have hF_eq := prod_F_eq_lhs N
  have hF_coeff : ∀ d ≤ n,
      PowerSeries.coeff d (∏ i ∈ range (5 * N), F i) =
        (1 - ∑ k ∈ Icc 1 (2 * N), C (sgn k) * (X : ℤ[X]) ^ hept k).coeff d := by
    intro d hd
    rw [hF_eq, Polynomial.coeff_coe, lhs_coeff_eq_hept N d (by omega), sum_hept_poly_eq N]
  have h0 : PowerSeries.coeff n ((∏ i ∈ range (5 * N), g i) * (∏ i ∈ range (5 * N), F i)) = 0 := by
    rw [hGF, PowerSeries.coeff_one, if_neg (by omega)]
  rw [PowerSeries.coeff_mul] at h0
  have hsum_eq :
      ∑ p ∈ antidiagonal n,
        PowerSeries.coeff p.1 (∏ i ∈ range (5 * N), g i) *
          PowerSeries.coeff p.2 (∏ i ∈ range (5 * N), F i) =
        (a n : ℤ) - rowSum n := by
    have hterm :
        ∀ p ∈ antidiagonal n,
          PowerSeries.coeff p.1 (∏ i ∈ range (5 * N), g i) *
            PowerSeries.coeff p.2 (∏ i ∈ range (5 * N), F i) =
            (a p.1 : ℤ) * ((1 : ℤ[X]).coeff p.2 -
              ∑ k ∈ Icc 1 (2 * N), if p.2 = hept k then sgn k else 0) := by
      intro p hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rw [hG_coeff p.1 (by omega), hF_coeff p.2 (by omega)]
      congr 1
      rw [coeff_sub, finsetSum_coeff]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs <;> simp
    rw [sum_congr rfl hterm]
    simp_rw [mul_sub, sum_sub_distrib]
    have hfirst :
        ∑ p ∈ antidiagonal n, (a p.1 : ℤ) * (1 : ℤ[X]).coeff p.2 = (a n : ℤ) := by
      rw [sum_eq_single (n, 0)]
      · simp
      · intro p hp hne
        rw [HasAntidiagonal.mem_antidiagonal] at hp
        have hp2 : p.2 ≠ 0 := by
          intro h
          apply hne
          ext <;> omega
        simp [coeff_one, hp2]
      · intro h
        exfalso
        apply h
        simp
    have hsecond :
        ∑ p ∈ antidiagonal n, (a p.1 : ℤ) *
            ∑ k ∈ Icc 1 (2 * N), (if p.2 = hept k then sgn k else 0) =
          rowSum n := by
      simp_rw [mul_sum]
      rw [sum_comm]
      have hinner :
          ∀ k ∈ Icc 1 (2 * N),
            ∑ p ∈ antidiagonal n, (a p.1 : ℤ) * (if p.2 = hept k then sgn k else 0) =
              if hept k ≤ n then sgn k * (a (n - hept k) : ℤ) else 0 := by
        intro k _
        split_ifs with hk
        · rw [sum_eq_single (n - hept k, hept k)]
          · simp [mul_comm]
          · intro p hp hne
            rw [HasAntidiagonal.mem_antidiagonal] at hp
            have hne2 : p.2 ≠ hept k := by
              intro h
              apply hne
              ext <;> omega
            simp [hne2]
          · intro h
            exfalso
            apply h
            rw [HasAntidiagonal.mem_antidiagonal]
            omega
        · apply sum_eq_zero
          intro p hp
          rw [HasAntidiagonal.mem_antidiagonal] at hp
          have hne2 : p.2 ≠ hept k := by omega
          simp [hne2]
      rw [sum_congr rfl hinner, ← sum_filter]
      unfold rowSum
      refine sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨hk1, _⟩, hk_le⟩
        exact ⟨⟨hk1, le_trans (k_le_hept hk1) hk_le⟩, hk_le⟩
      · rintro ⟨⟨hk1, hkn⟩, hk_le⟩
        exact ⟨⟨hk1, by omega⟩, hk_le⟩
    rw [hfirst, hsecond]
  linarith

end OMA.P_oeis_a036820

theorem OMA.solution : type_of% @OMA.S_oeis_a036820.main := by
  refine ⟨OMA.P_oeis_a036820.part1, ?_⟩
  intro T hT0 hTrec n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _ | n
      · rw [hT0]
        unfold OMA.S_oeis_a036820.a
        have hcard :
            ((Finset.univ : Finset (Nat.Partition 0)).filter
              (fun p => ∀ i ∈ p.parts, i % 5 ≠ 2 ∧ i % 5 ≠ 3)).card = 1 := by
          rw [Finset.card_eq_one]
          refine ⟨default, ?_⟩
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro _; exact Subsingleton.elim p default
          · rintro rfl; simp
        rw [hcard]
        rfl
      · rw [hTrec (n + 1) (by omega), OMA.P_oeis_a036820.part1 (n + 1) (by omega)]
        unfold OMA.S_oeis_a036820.rowSum
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        have hpos : 1 ≤ OMA.S_oeis_a036820.hept k := OMA.P_oeis_a036820.hept_pos hk.1.1
        rw [ih (n + 1 - OMA.S_oeis_a036820.hept k) (by omega)]
