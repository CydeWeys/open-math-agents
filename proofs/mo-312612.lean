import OMAStatements.S_mo_312612
import Mathlib

open OMA.S_mo_312612

private def cov (n : ℕ) (t : Fin n → ZMod 3) : Finset (Fin n → ZMod 3) :=
  Finset.univ.filter (fun x => ∀ i, x i - t i = 0 ∨ x i - t i = 1)

private lemma mem_cov_iff {n : ℕ} (t x : Fin n → ZMod 3) :
    x ∈ cov n t ↔ ∀ i, t i ∈ ({x i, x i - 1} : Finset (ZMod 3)) := by
  simp only [cov, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine forall_congr' fun i => ?_
  have h : ∀ a b : ZMod 3, (a - b = 0 ∨ a - b = 1) ↔ (b = a ∨ b = a - 1) := by decide
  exact h (x i) (t i)

private lemma card_cov_preimage {n : ℕ} (x : Fin n → ZMod 3) :
    (Finset.univ.filter (fun t => x ∈ cov n t)).card = 2 ^ n := by
  have hsub : Finset.univ.filter (fun t => x ∈ cov n t) =
      Fintype.piFinset (fun i => ({x i, x i - 1} : Finset (ZMod 3))) := by
    ext t
    simp [mem_cov_iff]
  rw [hsub, Fintype.card_piFinset]
  have hcard : ∀ i : Fin n, ({x i, x i - 1} : Finset (ZMod 3)).card = 2 := by
    intro i
    have hne : ∀ a : ZMod 3, a ≠ a - 1 := by decide
    exact Finset.card_pair (hne (x i))
  simp [hcard]

private lemma greedy_step (n : ℕ) (R : Finset (Fin n → ZMod 3)) :
    ∃ t : Fin n → ZMod 3,
      ((R \ cov n t).card : ℝ) ≤ (R.card : ℝ) * (1 - (2 / 3 : ℝ) ^ n) := by
  have hex : ∃ t : Fin n → ZMod 3, R.card * 2 ^ n ≤ (R ∩ cov n t).card * 3 ^ n := by
    by_contra! hlt
    have hsum_lt :
        (∑ t : Fin n → ZMod 3, (R ∩ cov n t).card * 3 ^ n) <
          ∑ _t : Fin n → ZMod 3, R.card * 2 ^ n :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hlt t)
    have hsum_eq : ∑ t : Fin n → ZMod 3, (R ∩ cov n t).card = R.card * 2 ^ n := by
      calc
        ∑ t : Fin n → ZMod 3, (R ∩ cov n t).card
            = ∑ t : Fin n → ZMod 3, ∑ x ∈ R, (if x ∈ cov n t then 1 else 0) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
        _ = ∑ x ∈ R, ∑ t : Fin n → ZMod 3, (if x ∈ cov n t then 1 else 0) :=
              Finset.sum_comm
        _ = ∑ _x ∈ R, 2 ^ n := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.card_filter, card_cov_preimage]
        _ = R.card * 2 ^ n := by simp
    have hcard_univ : (Finset.univ : Finset (Fin n → ZMod 3)).card = 3 ^ n := by
      simp [ZMod.card]
    rw [← Finset.sum_mul, hsum_eq, Finset.sum_const, hcard_univ, smul_eq_mul,
      mul_comm (3 ^ n)] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ?_⟩
  have hsplit : (R \ cov n t).card + (R ∩ cov n t).card = R.card :=
    Finset.card_sdiff_add_card_inter R (cov n t)
  have hreal : (R.card : ℝ) * (2 / 3 : ℝ) ^ n ≤ ((R ∩ cov n t).card : ℝ) := by
    have ht' : ((R.card : ℝ) * 2 ^ n) ≤ ((R ∩ cov n t).card : ℝ) * 3 ^ n := by exact_mod_cast ht
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    rw [div_pow, mul_div_assoc', div_le_iff₀ h3]
    exact ht'
  have hsplitR : ((R \ cov n t).card : ℝ) + ((R ∩ cov n t).card : ℝ) = (R.card : ℝ) := by
    exact_mod_cast hsplit
  linarith

private def uncovered (n : ℕ) (T : Finset (Fin n → ZMod 3)) : Finset (Fin n → ZMod 3) :=
  Finset.univ.filter (fun x => ¬ ∃ t ∈ T, x ∈ cov n t)

private lemma uncovered_empty (n : ℕ) : (uncovered n ∅).card = 3 ^ n := by
  simp [uncovered, ZMod.card]

private lemma uncovered_insert (n : ℕ) (t : Fin n → ZMod 3) (T : Finset (Fin n → ZMod 3)) :
    uncovered n (insert t T) = uncovered n T \ cov n t := by
  ext x
  simp only [uncovered, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_sdiff, exists_eq_or_imp, not_or]
  tauto

private lemma greedy_iter (n : ℕ) :
    ∀ k : ℕ, ∃ T : Finset (Fin n → ZMod 3),
      T.card ≤ k ∧ ((uncovered n T).card : ℝ) ≤ (3 : ℝ) ^ n * (1 - (2 / 3 : ℝ) ^ n) ^ k
  | 0 => by
    refine ⟨∅, le_rfl, ?_⟩
    simp [uncovered_empty]
  | k + 1 => by
    obtain ⟨T, hTc, hTu⟩ := greedy_iter n k
    obtain ⟨t, ht⟩ := greedy_step n (uncovered n T)
    refine ⟨insert t T, (Finset.card_insert_le t T).trans (by omega), ?_⟩
    rw [uncovered_insert]
    have hnonneg : 0 ≤ 1 - (2 / 3 : ℝ) ^ n := by
      have : (2 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    calc
      ((uncovered n T \ cov n t).card : ℝ)
          ≤ ((uncovered n T).card : ℝ) * (1 - (2 / 3 : ℝ) ^ n) := ht
      _ ≤ ((3 : ℝ) ^ n * (1 - (2 / 3 : ℝ) ^ n) ^ k) * (1 - (2 / 3 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right hTu hnonneg
      _ = (3 : ℝ) ^ n * (1 - (2 / 3 : ℝ) ^ n) ^ (k + 1) := by ring

private lemma small_cover (n : ℕ) :
    ∃ T : Finset (Fin n → ZMod 3), Covers n T ∧ T.card ≤ 2 ^ n := by
  let S : Finset (ZMod 3) := {0, 2}
  let T : Finset (Fin n → ZMod 3) := Fintype.piFinset (fun _ : Fin n => S)
  refine ⟨T, ?_, ?_⟩
  · intro x
    let t : Fin n → ZMod 3 := fun i => if x i = 2 then 2 else 0
    refine ⟨t, ?_, ?_⟩
    · simp only [T, Fintype.mem_piFinset, S, Finset.mem_insert, Finset.mem_singleton]
      intro i
      dsimp [t]
      split_ifs <;> simp
    · intro i
      have h : ∀ a : ZMod 3, a - (if a = 2 then 2 else 0) = 0 ∨ a - (if a = 2 then 2 else 0) = 1 := by
        decide
      exact h (x i)
  · simp only [T, Fintype.card_piFinset]
    have hS : S.card = 2 := by decide
    simp [hS]

private lemma exp_neg_seven_tenths_le_half : Real.exp (-(7 / 10 : ℝ)) ≤ 1 / 2 := by
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (by linarith [Real.exp_one_gt_d9])
  have h2 : (2 : ℝ) ^ 10 ≤ Real.exp 7 := by
    calc
      (2 : ℝ) ^ 10 = 1024 := by norm_num
      _ ≤ (2.7 : ℝ) ^ 7 := by norm_num
      _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h1 7
      _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2 : ℝ) ≤ Real.exp (7 / 10 : ℝ) := by
    by_contra! hlt
    have hpow : (Real.exp (7 / 10 : ℝ)) ^ 10 < (2 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    have heq : (10 : ℕ) * (7 / 10 : ℝ) = 7 := by norm_num
    rw [heq] at hpow
    linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num
  exact h3

theorem OMA.solution : type_of% @OMA.S_mo_312612.main := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  rcases hn with ⟨hn2, hn20⟩
  by_cases hn4 : n ≤ 4
  · obtain ⟨T, hcov, hcard⟩ := small_cover n
    refine ⟨T, hcov, ?_⟩
    have hT : (T.card : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hcard
    refine hT.trans ?_
    interval_cases n <;> norm_num
  · have hn5 : 5 ≤ n := by omega
    let k : ℕ := Nat.ceil ((7 / 10 : ℝ) * (n : ℝ) * (3 / 2 : ℝ) ^ n)
    obtain ⟨T, hTc, hTu⟩ := greedy_iter n k
    refine ⟨T ∪ uncovered n T, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ uncovered n T
      · refine ⟨x, Finset.mem_union_right _ hx, fun i => by simp⟩
      · simp only [uncovered, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
        obtain ⟨t, ht, hxt⟩ := hx
        refine ⟨t, Finset.mem_union_left _ ht, ?_⟩
        simpa [cov] using hxt
    · have huncov : ((uncovered n T).card : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
        have h1sub : 1 - (2 / 3 : ℝ) ^ n ≤ Real.exp (-((2 / 3 : ℝ) ^ n)) := by
          linarith [Real.add_one_le_exp (-((2 / 3 : ℝ) ^ n))]
        have hnonneg : 0 ≤ 1 - (2 / 3 : ℝ) ^ n := by
          have : (2 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        have hpow : (1 - (2 / 3 : ℝ) ^ n) ^ k ≤ Real.exp (-((k : ℝ) * (2 / 3 : ℝ) ^ n)) := by
          calc
            (1 - (2 / 3 : ℝ) ^ n) ^ k ≤ (Real.exp (-((2 / 3 : ℝ) ^ n))) ^ k :=
              pow_le_pow_left₀ hnonneg h1sub k
            _ = Real.exp ((k : ℝ) * -((2 / 3 : ℝ) ^ n)) := by rw [← Real.exp_nat_mul]
            _ = Real.exp (-((k : ℝ) * (2 / 3 : ℝ) ^ n)) := by ring_nf
        have hk : (7 / 10 : ℝ) * (n : ℝ) ≤ (k : ℝ) * (2 / 3 : ℝ) ^ n := by
          have hceil : (7 / 10 : ℝ) * (n : ℝ) * (3 / 2 : ℝ) ^ n ≤ (k : ℝ) := Nat.le_ceil _
          have hmul : ((7 / 10 : ℝ) * (n : ℝ) * (3 / 2 : ℝ) ^ n) * (2 / 3 : ℝ) ^ n ≤
              (k : ℝ) * (2 / 3 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hceil (by positivity)
          have hcancel : (3 / 2 : ℝ) ^ n * (2 / 3 : ℝ) ^ n = 1 := by
            rw [← mul_pow]
            norm_num
          rwa [mul_assoc, hcancel, mul_one] at hmul
        have hexp : Real.exp (-((k : ℝ) * (2 / 3 : ℝ) ^ n)) ≤ (1 / 2 : ℝ) ^ n := by
          calc
            Real.exp (-((k : ℝ) * (2 / 3 : ℝ) ^ n))
                ≤ Real.exp (-((7 / 10 : ℝ) * (n : ℝ))) :=
                    Real.exp_le_exp.mpr (by linarith)
            _ = Real.exp ((n : ℝ) * -(7 / 10 : ℝ)) := by ring_nf
            _ = (Real.exp (-(7 / 10 : ℝ))) ^ n := by rw [Real.exp_nat_mul]
            _ ≤ (1 / 2 : ℝ) ^ n :=
                  pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_seven_tenths_le_half n
        calc
          ((uncovered n T).card : ℝ) ≤ (3 : ℝ) ^ n * (1 - (2 / 3 : ℝ) ^ n) ^ k := hTu
          _ ≤ (3 : ℝ) ^ n * Real.exp (-((k : ℝ) * (2 / 3 : ℝ) ^ n)) :=
                mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ (3 : ℝ) ^ n * (1 / 2 : ℝ) ^ n :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (3 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      have hk_upper : (k : ℝ) < (7 / 10 : ℝ) * (n : ℝ) * (3 / 2 : ℝ) ^ n + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hcard_union : ((T ∪ uncovered n T).card : ℝ) ≤ (T.card : ℝ) + ((uncovered n T).card : ℝ) := by
        exact_mod_cast Finset.card_union_le T (uncovered n T)
      have hn_real : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
      have hpow5 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ n := by
        have h1 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 5 := by norm_num
        have h2 : (3 / 2 : ℝ) ^ 5 ≤ (3 / 2 : ℝ) ^ n :=
          pow_le_pow_right₀ (by norm_num) hn5
        linarith
      have hfin : (7 / 10 : ℝ) * (n : ℝ) * (3 / 2 : ℝ) ^ n + 1 + (3 / 2 : ℝ) ^ n ≤
          (n : ℝ) * (3 / 2 : ℝ) ^ n := by
        have h310 : 1 ≤ ((3 / 10 : ℝ) * (n : ℝ) - 1) * (3 / 2 : ℝ) ^ n := by
          have ha : (1 / 2 : ℝ) ≤ (3 / 10 : ℝ) * (n : ℝ) - 1 := by linarith
          calc
            (1 : ℝ) = (1 / 2 : ℝ) * 2 := by norm_num
            _ ≤ ((3 / 10 : ℝ) * (n : ℝ) - 1) * (3 / 2 : ℝ) ^ n :=
                  mul_le_mul ha hpow5 (by norm_num) (by linarith)
        linarith [show ((3 / 10 : ℝ) * (n : ℝ) - 1) * (3 / 2 : ℝ) ^ n =
            (3 / 10 : ℝ) * (n : ℝ) * (3 / 2 : ℝ) ^ n - (3 / 2 : ℝ) ^ n by ring]
      have hTcR : (T.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hTc
      linarith
