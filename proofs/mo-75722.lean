import OMAStatements.S_mo_75722

private def sumPowInt (p q : ℤ) : ℕ → ℤ
  | 0 => 1
  | m + 1 => p ^ (m + 1) + q * sumPowInt p q m

private lemma sumPowInt_eq (p q : ℤ) : ∀ m : ℕ,
    (sumPowInt p q m : ℚ) = ∑ i ∈ Finset.range (m + 1), (p : ℚ) ^ i * (q : ℚ) ^ (m - i)
  | 0 => by simp [sumPowInt]
  | m + 1 => by
    rw [sumPowInt, Finset.sum_range_succ]
    have ih := sumPowInt_eq p q m
    push_cast [ih, Finset.mul_sum]
    have hcongr : (∑ x ∈ Finset.range (m + 1), (q : ℚ) * ((p : ℚ) ^ x * (q : ℚ) ^ (m - x))) =
        ∑ x ∈ Finset.range (m + 1), (p : ℚ) ^ x * (q : ℚ) ^ (m + 1 - x) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]
      ring
    rw [hcongr, Nat.sub_self, pow_zero, mul_one]
    ring

private def lhsSumInt (p q : ℤ) : ℕ → ℤ
  | 0 => sumPowInt p q 0
  | n + 1 => sumPowInt p q (n + 1) - lhsSumInt p q n

private lemma lhsSumInt_eq (p q : ℤ) : ∀ n : ℕ,
    (lhsSumInt p q n : ℚ) = ∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ j *
      ∑ i ∈ Finset.range (n - j + 1), (p : ℚ) ^ i * (q : ℚ) ^ (n - j - i)
  | 0 => by simp [lhsSumInt, sumPowInt]
  | n + 1 => by
    rw [lhsSumInt, Finset.sum_range_succ']
    have ih := lhsSumInt_eq p q n
    push_cast [ih]
    have hs0 : (sumPowInt p q (n + 1) : ℚ) =
        (-1 : ℚ) ^ 0 * ∑ i ∈ Finset.range (n + 1 + 1), (p : ℚ) ^ i * (q : ℚ) ^ (n + 1 - i) := by
      rw [sumPowInt_eq]
      simp
    have hcongr : (∑ x ∈ Finset.range (n + 1), (-1 : ℚ) ^ (x + 1) *
        ∑ i ∈ Finset.range (n - x + 1), (p : ℚ) ^ i * (q : ℚ) ^ (n - x - i)) =
        -(∑ x ∈ Finset.range (n + 1), (-1 : ℚ) ^ x *
          ∑ i ∈ Finset.range (n - x + 1), (p : ℚ) ^ i * (q : ℚ) ^ (n - x - i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [pow_succ]
    rw [hs0, hcongr]
    ring

private def rhsSumAux (p q n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rhsSumAux p q n k + Nat.choose p (k + 1) * Nat.choose q (n - k + 1)

private lemma mul_choose_pred (m k : ℕ) (hm : 1 ≤ m) :
    m * Nat.choose (m - 1) k = (k + 1) * Nat.choose m (k + 1) := by
  have h := Nat.add_one_mul_choose_eq (m - 1) k
  rw [Nat.sub_add_cancel hm] at h
  simpa [mul_comm] using h

private lemma rhsSumAux_eq (p q n : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) : ∀ k : ℕ,
    (rhsSumAux p q n k : ℚ) = ((p : ℚ) * (q : ℚ)) * ∑ i ∈ Finset.range k,
      ((Nat.choose (p - 1) i : ℚ) / ((i : ℚ) + 1)) *
      ((Nat.choose (q - 1) (n - i) : ℚ) / (((n - i : ℕ) : ℚ) + 1))
  | 0 => by simp [rhsSumAux]
  | k + 1 => by
    rw [rhsSumAux, Finset.sum_range_succ, mul_add]
    have ih := rhsSumAux_eq p q n hp hq k
    push_cast [ih]
    have hp_id : (p : ℚ) * ((Nat.choose (p - 1) k : ℚ) / ((k : ℚ) + 1)) = (Nat.choose p (k + 1) : ℚ) := by
      have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
      rw [mul_div_assoc', div_eq_iff hk]
      exact_mod_cast (by simpa [mul_comm] using mul_choose_pred p k hp)
    have hq_id : (q : ℚ) * ((Nat.choose (q - 1) (n - k) : ℚ) / (((n - k : ℕ) : ℚ) + 1)) =
        (Nat.choose q (n - k + 1) : ℚ) := by
      have hnk : (((n - k : ℕ) : ℚ) + 1) ≠ 0 := by positivity
      rw [mul_div_assoc', div_eq_iff hnk]
      exact_mod_cast (by simpa [mul_comm] using mul_choose_pred q (n - k) hq)
    have hterm : ((p : ℚ) * (q : ℚ)) *
        (((Nat.choose (p - 1) k : ℚ) / ((k : ℚ) + 1)) *
          ((Nat.choose (q - 1) (n - k) : ℚ) / (((n - k : ℕ) : ℚ) + 1))) =
        (Nat.choose p (k + 1) : ℚ) * (Nat.choose q (n - k + 1) : ℚ) := by
      calc
        ((p : ℚ) * (q : ℚ)) *
            (((Nat.choose (p - 1) k : ℚ) / ((k : ℚ) + 1)) *
              ((Nat.choose (q - 1) (n - k) : ℚ) / (((n - k : ℕ) : ℚ) + 1)))
          = ((p : ℚ) * ((Nat.choose (p - 1) k : ℚ) / ((k : ℚ) + 1))) *
              ((q : ℚ) * ((Nat.choose (q - 1) (n - k) : ℚ) / (((n - k : ℕ) : ℚ) + 1))) := by ring
        _ = (Nat.choose p (k + 1) : ℚ) * (Nat.choose q (n - k + 1) : ℚ) := by rw [hp_id, hq_id]
    rw [hterm]

private lemma stirling2_two_pos : ∀ n : ℕ, 0 < OMA.S_mo_75722.stirling2 (n + 2) 2
  | 0 => by decide
  | n + 1 => by
    have ih := stirling2_two_pos n
    rw [show (n + 1 + 2 : ℕ) = (n + 2) + 1 by omega, show (2 : ℕ) = 1 + 1 by rfl,
      OMA.S_mo_75722.stirling2]
    change 0 < 2 * OMA.S_mo_75722.stirling2 (n + 2) 2 + OMA.S_mo_75722.stirling2 (n + 2) 1
    omega

private def lhsInt (n p q : ℕ) : ℤ :=
  (p : ℤ) * (q : ℤ) * lhsSumInt ((p : ℤ) - 1) ((q : ℤ) - 1) n - (-1 : ℤ) ^ n

private lemma lhsInt_eq (n p q : ℕ) :
    (lhsInt n p q : ℚ) = OMA.S_mo_75722.lhs n p q := by
  rw [lhsInt, OMA.S_mo_75722.lhs]
  push_cast [lhsSumInt_eq]
  rfl

private def checkOne (n p q : ℕ) : Bool :=
  decide ((2 * (OMA.S_mo_75722.stirling2 (n + 2) 2 : ℤ)) * lhsInt n p q ≥
    ((Nat.choose (n + 1) n * Nat.factorial (n + 2) : ℕ) : ℤ) * (rhsSumAux p q n (n + 1) : ℤ))

private def allFrom (lo : ℕ) : ℕ → (ℕ → Bool) → Bool
  | 0, f => f lo
  | k + 1, f => f lo && allFrom (lo + 1) k f

private lemma allFrom_true {lo : ℕ} : ∀ {k : ℕ} {f : ℕ → Bool},
    allFrom lo k f = true → ∀ x : ℕ, lo ≤ x → x ≤ lo + k → f x = true
  | 0, f, h, x, hx1, hx2 => by
    rw [show x = lo by omega]
    exact h
  | k + 1, f, h, x, hx1, hx2 => by
    rw [allFrom, Bool.and_eq_true] at h
    by_cases hx : x = lo
    · subst hx
      exact h.1
    · exact allFrom_true h.2 x (by omega) (by omega)

private lemma allCheck :
    allFrom 3 7 (fun n => allFrom 1 11 (fun p => allFrom 1 11 (fun q => checkOne n p q))) = true := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_75722.main := by
  intro n hn p hp q hq
  simp only [Finset.mem_Icc] at hn hp hq
  have hn' := allFrom_true allCheck n hn.1 (by omega)
  have hp' := allFrom_true hn' p hp.1 (by omega)
  have hq' := allFrom_true hp' q hq.1 (by omega)
  simp only [checkOne, decide_eq_true_eq] at hq'
  have hq'' : ((2 * (OMA.S_mo_75722.stirling2 (n + 2) 2 : ℤ)) * lhsInt n p q : ℚ) ≥
      (((Nat.choose (n + 1) n * Nat.factorial (n + 2) : ℕ) : ℤ) * (rhsSumAux p q n (n + 1) : ℤ) : ℚ) := by
    exact_mod_cast hq'
  have hst : (0 : ℚ) < (OMA.S_mo_75722.stirling2 (n + 2) 2 : ℚ) := by
    exact_mod_cast stirling2_two_pos n
  rw [OMA.S_mo_75722.rhs, OMA.S_mo_75722.A]
  have hrhs := rhsSumAux_eq p q n hp.1 hq.1 (n + 1)
  have hchoose : Nat.choose (n + 2 - 1) n = Nat.choose (n + 1) n := rfl
  have hfac2 : (Nat.factorial 2 : ℚ) = 2 := by norm_num
  have hden : (0 : ℚ) < 2 * (OMA.S_mo_75722.stirling2 (n + 2) 2 : ℚ) := by positivity
  calc
    OMA.S_mo_75722.lhs n p q = (lhsInt n p q : ℚ) := (lhsInt_eq n p q).symm
    _ ≥ (((Nat.choose (n + 1) n * Nat.factorial (n + 2) : ℕ) : ℚ) * (rhsSumAux p q n (n + 1) : ℚ)) /
          (2 * (OMA.S_mo_75722.stirling2 (n + 2) 2 : ℚ)) := by
      rw [ge_iff_le, div_le_iff₀ hden]
      push_cast at hq'' ⊢
      linarith
    _ = ((Nat.choose (n + 2 - 1) n : ℚ) * (Nat.factorial (n + 2) : ℚ)) /
          ((Nat.factorial 2 : ℚ) * (OMA.S_mo_75722.stirling2 (n + 2) 2 : ℚ)) *
          ((p : ℚ) * (q : ℚ)) *
          ∑ i ∈ Finset.range (n + 1),
            ((Nat.choose (p - 1) i : ℚ) / ((i : ℚ) + 1)) *
            ((Nat.choose (q - 1) (n - i) : ℚ) / (((n - i : ℕ) : ℚ) + 1)) := by
      rw [mul_assoc _ ((p : ℚ) * (q : ℚ)), ← hrhs, hchoose, hfac2]
      push_cast
      ring
