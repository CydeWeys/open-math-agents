import OMAStatements.S_oeis_a168317

namespace OMA.S_oeis_a168317.Proof

private lemma tab_length (m : ℕ) : (tab m).length = m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [tab, ih]

private lemma tab_getD (m k : ℕ) (hk : k ≤ m) : (tab m).getD k 0 = a k := by
  induction m generalizing k with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    rfl
  | succ m ih =>
    by_cases hkm : k ≤ m
    · have hlen : k < (tab m).length := by rw [tab_length]; omega
      simp only [tab, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      exact ih k hkm
    · have hkeq : k = m + 1 := by omega
      subst hkeq
      rfl

private lemma a_succ (m : ℕ) : a (m + 1) = ∑ k ∈ Finset.range (m + 1), T m k * a k := by
  have h1 : a (m + 1) = (tab (m + 1)).getD (m + 1) 0 := rfl
  rw [h1, tab]
  have hlen : (tab m).length = m + 1 := tab_length m
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [← List.getD_eq_getElem?_getD, tab_getD m k (by omega)]

private def S (j : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc ((j + 1) / 2) j, a k

private lemma sum_B_mul (j m : ℕ) (hjm : j ≤ m) :
    ∑ k ∈ Finset.range (m + 1), B j k * a k = S j := by
  have hsub : Finset.Icc ((j + 1) / 2) j ⊆ Finset.range (m + 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    simp [B, hk.1, hk.2]
  · intro k _ hkn
    rw [Finset.mem_Icc] at hkn
    simp [B, hkn]

private lemma a_succ_eq_sum_S (m : ℕ) :
    a (m + 1) = ∑ j ∈ Finset.Icc ((m + 1) / 2) m, S j := by
  rw [a_succ]
  simp_rw [T, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsub : Finset.Icc ((m + 1) / 2) m ⊆ Finset.range (m + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hBj : B m j = 1 := by simp [B, hj.1, hj.2]
    simp_rw [mul_assoc, hBj, one_mul]
    exact sum_B_mul j m hj.2
  · intro j _ hjn
    rw [Finset.mem_Icc] at hjn
    have hBj : B m j = 0 := by simp [B, hjn]
    simp [hBj]

private lemma a_even_succ (n : ℕ) (hn : 1 ≤ n) : a (2 * n + 1) = a (2 * n) + S (2 * n) := by
  have h1 := a_succ_eq_sum_S (2 * n)
  have h2 := a_succ_eq_sum_S (2 * n - 1)
  have heq : 2 * n - 1 + 1 = 2 * n := by omega
  rw [heq] at h2
  have hd1 : (2 * n + 1) / 2 = n := by omega
  have hd2 : (2 * n) / 2 = n := by omega
  rw [hd1] at h1
  rw [hd2] at h2
  rw [h1, h2]
  have hins : Finset.Icc n (2 * n) = insert (2 * n) (Finset.Icc n (2 * n - 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hins, Finset.sum_insert (by simp; omega), add_comm]

private lemma a_odd_succ (n : ℕ) :
    a (2 * n + 2) + S n = a (2 * n + 1) + S (2 * n + 1) := by
  have h1 := a_succ_eq_sum_S (2 * n + 1)
  have h2 := a_succ_eq_sum_S (2 * n)
  have hd1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  have hd2 : (2 * n + 1) / 2 = n := by omega
  rw [hd1] at h1
  rw [hd2] at h2
  rw [h1, h2]
  have hins1 : Finset.Icc n (2 * n + 1) = insert n (Finset.Icc (n + 1) (2 * n + 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hins2 : Finset.Icc n (2 * n + 1) = insert (2 * n + 1) (Finset.Icc n (2 * n)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hs1 := Finset.sum_insert (f := S) (a := n) (s := Finset.Icc (n + 1) (2 * n + 1)) (by simp)
  have hs2 := Finset.sum_insert (f := S) (a := 2 * n + 1) (s := Finset.Icc n (2 * n)) (by simp)
  rw [← hins1] at hs1
  rw [← hins2] at hs2
  linarith

private lemma S_odd_eq (n : ℕ) : S (2 * n + 1) + a n = S (2 * n) + a (2 * n + 1) := by
  dsimp [S]
  have hd1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  have hd2 : (2 * n + 1) / 2 = n := by omega
  rw [hd1, hd2]
  have hins1 : Finset.Icc n (2 * n + 1) = insert n (Finset.Icc (n + 1) (2 * n + 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hins2 : Finset.Icc n (2 * n + 1) = insert (2 * n + 1) (Finset.Icc n (2 * n)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hs1 := Finset.sum_insert (f := a) (a := n) (s := Finset.Icc (n + 1) (2 * n + 1)) (by simp)
  have hs2 := Finset.sum_insert (f := a) (a := 2 * n + 1) (s := Finset.Icc n (2 * n)) (by simp)
  rw [← hins1] at hs1
  rw [← hins2] at hs2
  linarith

private lemma S_even_succ (n : ℕ) : S (2 * n + 2) = S (2 * n + 1) + a (2 * n + 2) := by
  dsimp [S]
  have hd1 : (2 * n + 2 + 1) / 2 = n + 1 := by omega
  have hd2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  rw [hd1, hd2]
  have hins : Finset.Icc (n + 1) (2 * n + 2) = insert (2 * n + 2) (Finset.Icc (n + 1) (2 * n + 1)) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hins, Finset.sum_insert (by simp), add_comm]

private lemma rec_even (n : ℕ) (hn : 1 ≤ n) :
    (a (2 * n + 2) : ℤ) = 3 * a (2 * n + 1) - a (2 * n) - a n - S n := by
  have h1 := congrArg (Nat.cast (R := ℤ)) (a_odd_succ n)
  have h2 := congrArg (Nat.cast (R := ℤ)) (a_even_succ n hn)
  have h3 := congrArg (Nat.cast (R := ℤ)) (S_odd_eq n)
  push_cast at h1 h2 h3
  linarith

private lemma rec_odd (n : ℕ) :
    (a (2 * n + 3) : ℤ) = 3 * a (2 * n + 2) - a (2 * n + 1) + S n := by
  have h1 := congrArg (Nat.cast (R := ℤ)) (a_even_succ (n + 1) (by omega))
  have h2 := congrArg (Nat.cast (R := ℤ)) (S_even_succ n)
  have h3 := congrArg (Nat.cast (R := ℤ)) (a_odd_succ n)
  have heq1 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  have heq2 : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [heq1, heq2] at h1
  push_cast at h1 h2 h3
  linarith

private lemma a_vals :
    a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 3 ∧ a 4 = 6 ∧ a 5 = 16 ∧ S 0 = 1 ∧ S 1 = 1 ∧ S 2 = 2 := by
  decide

private lemma a_bounds : ∀ k : ℕ, 2 ≤ k → 2 * a k ≤ a (k + 1) ∧ a (k + 1) ≤ 3 * a k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | rfl | hk5
    · have := a_vals; simp only [Nat.reduceAdd] at *; omega
    · have := a_vals; simp only [Nat.reduceAdd] at *; omega
    · have := a_vals; simp only [Nat.reduceAdd] at *; omega
    · have hS_le : ∀ m : ℕ, 2 ≤ m → m ≤ k → S m ≤ 2 * a m := by
        intro m hm2 hmk
        induction m using Nat.strong_induction_on with
        | h m ihm =>
          rcases (by omega : m = 2 ∨ 3 ≤ m) with rfl | hm3
          · have := a_vals; omega
          · rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
              have heq_m : r' + 1 + (r' + 1) = 2 * r' + 2 := by omega
              rw [heq_m] at hm2 hmk hm3 ⊢
              have hev := S_even_succ r'
              have hprev := ihm (2 * r' + 1) (by omega) (by omega) (by omega)
              have hstep := (ih (2 * r' + 1) (by omega) (by omega)).1
              have heq1 : 2 * r' + 1 + 1 = 2 * r' + 2 := by omega
              rw [heq1] at hstep
              omega
            · have hodd := S_odd_eq r
              have hprev := ihm (2 * r) (by omega) (by omega) (by omega)
              have hstep := (ih (2 * r) (by omega) (by omega)).1
              omega
      have hpow : ∀ m j : ℕ, 2 ≤ m → m + j ≤ k → 2 ^ j * a m ≤ a (m + j) := by
        intro m j hm hmj
        induction j with
        | zero => simp
        | succ j ihj =>
          have h1 := ihj (by omega)
          have h2 := (ih (m + j) (by omega) (by omega)).1
          have heq : m + (j + 1) = m + j + 1 := by omega
          rw [heq, pow_succ']
          nlinarith
      rcases Nat.even_or_odd (k + 1) with ⟨n', hk1⟩ | ⟨n', hk1⟩
      · obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
        have hk_eq : k = 2 * n + 1 := by omega
        subst hk_eq
        have hn2 : 2 ≤ n := by omega
        have hrec := rec_even n (by omega)
        have hprev := ih (2 * n) (by omega) (by omega)
        have hSn := hS_le n hn2 (by omega)
        have hpow_n := hpow n n hn2 (by omega)
        have heq_nn : n + n = 2 * n := by omega
        rw [heq_nn] at hpow_n
        have h2n : 4 ≤ 2 ^ n := by
          have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn2
          omega
        have han_le : a n + S n ≤ a (2 * n) := by
          have : 4 * a n ≤ 2 ^ n * a n := Nat.mul_le_mul_right (a n) h2n
          omega
        have hadd : 2 * n + 1 + 1 = 2 * n + 2 := by omega
        rw [hadd]
        zify at hprev han_le ⊢
        constructor <;> linarith
      · obtain ⟨n, rfl⟩ : ∃ n, n' = n + 1 := ⟨n' - 1, by omega⟩
        have hk_eq : k = 2 * n + 2 := by omega
        subst hk_eq
        have hn2 : 2 ≤ n := by omega
        have hrec := rec_odd n
        have hprev := ih (2 * n + 1) (by omega) (by omega)
        have heq1 : 2 * n + 1 + 1 = 2 * n + 2 := by omega
        rw [heq1] at hprev
        have hSn := hS_le n hn2 (by omega)
        have hpow_n := hpow n (n + 1) hn2 (by omega)
        have heq_nn : n + (n + 1) = 2 * n + 1 := by omega
        rw [heq_nn] at hpow_n
        have h2n : 4 ≤ 2 ^ (n + 1) := by
          have : 2 ^ 2 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hSn_le : S n ≤ a (2 * n + 1) := by
          have : 4 * a n ≤ 2 ^ (n + 1) * a n := Nat.mul_le_mul_right (a n) h2n
          omega
        have hadd : 2 * n + 2 + 1 = 2 * n + 3 := by omega
        rw [hadd]
        zify at hprev hSn_le hSn ⊢
        constructor <;> linarith

private lemma S_le_two_mul_a (n : ℕ) (hn : 2 ≤ n) : S n ≤ 2 * a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (by omega : n = 2 ∨ 3 ≤ n) with rfl | hn3
    · have := a_vals; omega
    · rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have heq_n : r' + 1 + (r' + 1) = 2 * r' + 2 := by omega
        rw [heq_n] at hn hn3 ⊢
        have hev := S_even_succ r'
        have hprev := ih (2 * r' + 1) (by omega) (by omega)
        have hstep := (a_bounds (2 * r' + 1) (by omega)).1
        have heq1 : 2 * r' + 1 + 1 = 2 * r' + 2 := by omega
        rw [heq1] at hstep
        omega
      · have hodd := S_odd_eq r
        have hprev := ih (2 * r) (by omega) (by omega)
        have hstep := (a_bounds (2 * r) (by omega)).1
        omega

private lemma a_pow_le (m j : ℕ) (hm : 2 ≤ m) : 2 ^ j * a m ≤ a (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := (a_bounds (m + j) (by omega)).1
    have heq : m + (j + 1) = m + j + 1 := by omega
    rw [heq, pow_succ']
    nlinarith

private lemma a_pos (m : ℕ) : 0 < a m := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2
  · have := a_vals; omega
  · have := a_vals; omega
  · have h := a_pow_le 2 (m - 2) (le_refl 2)
    have heq : 2 + (m - 2) = m := by omega
    rw [heq] at h
    have ha2 : a 2 = 1 := a_vals.2.2.1
    have hp : 0 < 2 ^ (m - 2) := Nat.pow_pos (by omega)
    rw [ha2, mul_one] at h
    exact lt_of_lt_of_le hp h

private lemma a_half_bound (m : ℕ) (hm : 4 ≤ m) :
    (a (m / 2) + S (m / 2) : ℝ) / a m ≤ 3 / (2 : ℝ) ^ (m / 2) := by
  have hm2 : 2 ≤ m / 2 := by omega
  have hS := S_le_two_mul_a (m / 2) hm2
  have hpow := a_pow_le (m / 2) (m - m / 2) hm2
  have heq : m / 2 + (m - m / 2) = m := by omega
  rw [heq] at hpow
  have hpow2 : 2 ^ (m / 2) ≤ 2 ^ (m - m / 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : 2 ^ (m / 2) * a (m / 2) ≤ a m :=
    le_trans (Nat.mul_le_mul_right (a (m / 2)) hpow2) hpow
  have hle : a (m / 2) + S (m / 2) ≤ 3 * a (m / 2) := by omega
  have ham_pos : (0 : ℝ) < a m := Nat.cast_pos.mpr (a_pos m)
  have han_pos : (0 : ℝ) < a (m / 2) := Nat.cast_pos.mpr (a_pos (m / 2))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m / 2) := by positivity
  rw [div_le_div_iff₀ ham_pos hpow_pos]
  have hleR : (a (m / 2) + S (m / 2) : ℝ) ≤ 3 * a (m / 2) := by exact_mod_cast hle
  have hmulR : (2 : ℝ) ^ (m / 2) * a (m / 2) ≤ a m := by exact_mod_cast hmul
  nlinarith

private lemma tendsto_of_contraction {u ε : ℕ → ℝ} (hu_nonneg : ∀ m, 0 ≤ u m)
    (hstep : ∀ m, 4 ≤ m → u (m + 1) ≤ (1 / 4 : ℝ) * u m + ε m)
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hε ⊢
  intro δ hδ
  obtain ⟨M₀, hM₀⟩ := hε (δ / 2) (by linarith)
  set M := max M₀ 4
  have hbound : ∀ k : ℕ, u (M + k) ≤ (1 / 4 : ℝ) ^ k * u M + (2 / 3 : ℝ) * δ := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero, one_mul]
      linarith
    | succ k ih =>
      have h1 := hstep (M + k) (by omega)
      have h2 := hM₀ (M + k) (by omega)
      rw [Real.dist_eq, sub_zero] at h2
      have hε_le : ε (M + k) ≤ δ / 2 := le_trans (le_abs_self _) (le_of_lt h2)
      have hadd : M + (k + 1) = M + k + 1 := by omega
      rw [hadd, pow_succ']
      linarith
  have htend : Filter.Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ k * u M) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.mul_const (u M)
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend (δ / 3) (by linarith)
  refine ⟨M + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = M + k := ⟨n - M, by omega⟩
  have hkK : K ≤ k := by omega
  have h1 := hbound k
  have h2 := hK k hkK
  rw [Real.dist_eq, sub_zero] at h2
  have h3 : (1 / 4 : ℝ) ^ k * u M < δ / 3 := lt_of_le_of_lt (le_abs_self _) h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nonneg (M + k))]
  linarith

lemma solve :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) Filter.atTop
      (nhds (((1 + Real.sqrt 5) / 2) ^ 2)) := by
  let r : ℝ := ((1 + Real.sqrt 5) / 2) ^ 2
  have hr_eq : r = (3 + Real.sqrt 5) / 2 := by
    dsimp [r]
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hr_sq : r ^ 2 = 3 * r - 1 := by
    rw [hr_eq]
    have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hr_pos : 0 < r := by
    rw [hr_eq]
    have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have h3r_gt : 2 < r := by
    rw [hr_eq]
    have hs : 1 < Real.sqrt 5 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h3r_inv : 0 ≤ 3 - r ∧ 3 - r < 1 / 2 := by
    rw [hr_eq]
    have hs1 : 2 < Real.sqrt 5 := by
      have : (2 : ℝ) = Real.sqrt 4 := by norm_num
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs2 : Real.sqrt 5 < 3 := by
      have : (3 : ℝ) = Real.sqrt 9 := by norm_num
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    constructor <;> linarith
  let e : ℕ → ℝ := fun m => (a (m + 1) : ℝ) - r * a m
  let u : ℕ → ℝ := fun m => |e m| / a m
  let ε : ℕ → ℝ := fun m => 3 / (2 : ℝ) ^ (m / 2)
  have hu_step : ∀ m : ℕ, 4 ≤ m → u (m + 1) ≤ (1 / 4 : ℝ) * u m + ε m := by
    intro m hm4
    have hrec_err : |(a (m + 2) : ℝ) - 3 * a (m + 1) + a m| ≤ a (m / 2) + S (m / 2) := by
      rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have heq_m : n + n = 2 * n := by omega
        rw [heq_m] at hm4 ⊢
        have hn2 : 2 ≤ n := by omega
        have hrec := congrArg (Int.cast (R := ℝ)) (rec_even n (by omega))
        have hdiv : (2 * n) / 2 = n := by omega
        rw [hdiv]
        push_cast at hrec
        have hdiff : (a (2 * n + 2) : ℝ) - 3 * a (2 * n + 1) + a (2 * n) = -((a n : ℝ) + S n) := by
          linarith
        rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
      · have hrec := congrArg (Int.cast (R := ℝ)) (rec_odd n)
        have hdiv : (2 * n + 1) / 2 = n := by omega
        rw [hdiv]
        push_cast at hrec
        have heq3 : 2 * n + 1 + 2 = 2 * n + 3 := by omega
        have heq2 : 2 * n + 1 + 1 = 2 * n + 2 := by omega
        rw [heq3, heq2]
        have hdiff : (a (2 * n + 3) : ℝ) - 3 * a (2 * n + 2) + a (2 * n + 1) = S n := by
          linarith
        rw [hdiff, abs_of_nonneg (by positivity)]
        linarith [show (0 : ℝ) ≤ a n from Nat.cast_nonneg _]
    have he_succ : e (m + 1) = (3 - r) * e m + ((a (m + 2) : ℝ) - 3 * a (m + 1) + a m) := by
      dsimp [e]
      have h1 : (3 - r) * ((a (m + 1) : ℝ) - r * a m) + ((a (m + 2) : ℝ) - 3 * a (m + 1) + a m) =
          (a (m + 2) : ℝ) - r * a (m + 1) + (r ^ 2 - 3 * r + 1) * a m := by ring
      rw [h1, hr_sq]
      ring
    have ham_pos : (0 : ℝ) < a m := Nat.cast_pos.mpr (a_pos m)
    have ham1_pos : (0 : ℝ) < a (m + 1) := Nat.cast_pos.mpr (a_pos (m + 1))
    have h2am : 2 * (a m : ℝ) ≤ a (m + 1) := by
      exact_mod_cast (a_bounds m (by omega)).1
    have hhalf := a_half_bound m hm4
    have hdiv_step : (a (m / 2) + S (m / 2) : ℝ) / a (m + 1) ≤ ε m := by
      refine le_trans (div_le_div_of_nonneg_left (by positivity) ham_pos (by linarith)) hhalf
    have hu_nonneg : 0 ≤ u m := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    calc
      u (m + 1) = |e (m + 1)| / a (m + 1) := rfl
      _ ≤ ((3 - r) * |e m| + |(a (m + 2) : ℝ) - 3 * a (m + 1) + a m|) / a (m + 1) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt ham1_pos)
        rw [he_succ]
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_of_nonneg h3r_inv.1]
      _ = (3 - r) * ((a m : ℝ) / a (m + 1)) * u m +
          |(a (m + 2) : ℝ) - 3 * a (m + 1) + a m| / a (m + 1) := by
        dsimp [u]
        field_simp [ham_pos.ne', ham1_pos.ne']
      _ ≤ (1 / 4 : ℝ) * u m + ε m := by
        refine add_le_add ?_ (le_trans (div_le_div_of_nonneg_right hrec_err (le_of_lt ham1_pos)) hdiv_step)
        have hfrac : (a m : ℝ) / a (m + 1) ≤ 1 / 2 := by
          rw [div_le_iff₀ ham1_pos]
          linarith
        have hcoeff : (3 - r) * ((a m : ℝ) / a (m + 1)) ≤ 1 / 4 := by
          nlinarith [h3r_inv.1, h3r_inv.2]
        exact mul_le_mul_of_nonneg_right hcoeff hu_nonneg
  have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ (m / 2)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine h0.comp ?_
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨2 * b, fun m hm => by omega⟩
    have hmul : Filter.Tendsto (fun m : ℕ => 3 * ((1 / 2 : ℝ) ^ (m / 2))) Filter.atTop (nhds (3 * 0)) :=
      hpow.const_mul 3
    rw [mul_zero] at hmul
    refine hmul.congr fun m => ?_
    dsimp [ε]
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds 0) :=
    tendsto_of_contraction (fun m => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) hu_step hε_tend
  rw [Metric.tendsto_atTop] at hu_tend ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := hu_tend δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))] at h1
  have han_pos : (0 : ℝ) < a n := Nat.cast_pos.mpr (a_pos n)
  rw [Real.dist_eq]
  have hdiff : (a (n + 1) : ℝ) / a n - r = e n / a n := by
    dsimp [e]
    field_simp [han_pos.ne']
  rw [hdiff, abs_div, abs_of_pos han_pos]
  exact h1

end OMA.S_oeis_a168317.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a168317.main :=
  OMA.S_oeis_a168317.Proof.solve
