import OMAStatements.S_mo_510424

open OMA.S_mo_510424

section Helpers

private lemma choose_le_choose_of_le_half {N j : ℕ} (hj : 2 * j + 1 ≤ N) :
    N.choose j ≤ N.choose (j + 1) := by
  have hjN : j ≤ N := by omega
  have hj1N : j + 1 ≤ N := by omega
  have h1 := Nat.choose_mul_factorial_mul_factorial hjN
  have h2 := Nat.choose_mul_factorial_mul_factorial hj1N
  have hfac1 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
  have hfac2 : (N - j).factorial = (N - j) * (N - (j + 1)).factorial := by
    have : N - j = (N - (j + 1)) + 1 := by omega
    rw [this, Nat.factorial_succ]
  have hpos : 0 < j.factorial * (N - (j + 1)).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have heq : N.choose (j + 1) * (j + 1) * (j.factorial * (N - (j + 1)).factorial) =
      N.choose j * (N - j) * (j.factorial * (N - (j + 1)).factorial) := by
    calc N.choose (j + 1) * (j + 1) * (j.factorial * (N - (j + 1)).factorial)
        = N.choose (j + 1) * ((j + 1) * j.factorial) * (N - (j + 1)).factorial := by ring
      _ = N.choose (j + 1) * (j + 1).factorial * (N - (j + 1)).factorial := by rw [hfac1]
      _ = N.factorial := h2
      _ = N.choose j * j.factorial * (N - j).factorial := h1.symm
      _ = N.choose j * j.factorial * ((N - j) * (N - (j + 1)).factorial) := by rw [hfac2]
      _ = N.choose j * (N - j) * (j.factorial * (N - (j + 1)).factorial) := by ring
  have hrec : N.choose (j + 1) * (j + 1) = N.choose j * (N - j) :=
    Nat.eq_of_mul_eq_mul_right hpos heq
  have hle : N.choose j * (j + 1) ≤ N.choose j * (N - j) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [← hrec] at hle
  exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos j)

private lemma choose_two_le {N k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ N - 2) :
    N.choose 2 ≤ N.choose k := by
  suffices ∀ j, 2 ≤ j → 2 * j ≤ N → N.choose 2 ≤ N.choose j by
    by_cases hk_half : 2 * k ≤ N
    · exact this k hk1 hk_half
    · have hkN : k ≤ N := by omega
      rw [← Nat.choose_symm hkN]
      exact this (N - k) (by omega) (by omega)
  intro j hj1 hj2
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hj1 with h2 | hgt
    · cases h2; exact le_rfl
    · have hj2' : 2 * j + 1 ≤ N := by omega
      exact (ih (by omega) (by omega)).trans (choose_le_choose_of_le_half hj2')

private lemma sum_choose_even_odd (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ (Finset.range (N + 1)).filter Even, (N.choose k : ℝ)) = (2 : ℝ) ^ (N - 1) ∧
    (∑ k ∈ (Finset.range (N + 1)).filter Odd, (N.choose k : ℝ)) = (2 : ℝ) ^ (N - 1) := by
  have hadd : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) = (2 : ℝ) ^ N := by
    have h := add_pow (1 : ℝ) 1 N
    simp only [one_add_one_eq_two, one_pow, mul_one, one_mul] at h
    simpa [Nat.cast_sum] using h.symm
  have hsub : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (-1 : ℝ) ^ k = 0 := by
    have h := add_pow (-1 : ℝ) (1 : ℝ) N
    have h0 : (-1 : ℝ) + (1 : ℝ) = 0 := by norm_num
    rw [h0, zero_pow (by omega)] at h
    have h' : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (-1 : ℝ) ^ k =
        ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * (1 : ℝ) ^ (N - k) * (N.choose k : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
    rw [h']
    exact h.symm
  have hdisj : Disjoint ((Finset.range (N + 1)).filter Even)
      ((Finset.range (N + 1)).filter Odd) :=
    Finset.disjoint_filter.mpr fun k _ he ho => (Nat.not_odd_iff_even.mpr he) ho
  have hunion : (Finset.range (N + 1)).filter Even ∪ (Finset.range (N + 1)).filter Odd =
      Finset.range (N + 1) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hk
      rcases Nat.even_or_odd k with he | ho
      · exact Or.inl ⟨hk, he⟩
      · exact Or.inr ⟨hk, ho⟩
  have hsplit1 :
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) =
        (∑ k ∈ (Finset.range (N + 1)).filter Even, (N.choose k : ℝ)) +
        (∑ k ∈ (Finset.range (N + 1)).filter Odd, (N.choose k : ℝ)) := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
  have hsplit2 :
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * (-1 : ℝ) ^ k =
        (∑ k ∈ (Finset.range (N + 1)).filter Even, (N.choose k : ℝ)) -
        (∑ k ∈ (Finset.range (N + 1)).filter Odd, (N.choose k : ℝ)) := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
    have hev : ∑ k ∈ (Finset.range (N + 1)).filter Even, (N.choose k : ℝ) * (-1 : ℝ) ^ k =
        ∑ k ∈ (Finset.range (N + 1)).filter Even, (N.choose k : ℝ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2.neg_one_pow, mul_one]
    have hod : ∑ k ∈ (Finset.range (N + 1)).filter Odd, (N.choose k : ℝ) * (-1 : ℝ) ^ k =
        -∑ k ∈ (Finset.range (N + 1)).filter Odd, (N.choose k : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2.neg_one_pow, mul_neg_one]
    rw [hev, hod, sub_eq_add_neg]
  have h2pow : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
    cases N with
    | zero => omega
    | succ n => simp [pow_succ']
  rw [hsplit1] at hadd
  rw [hsplit2] at hsub
  constructor <;> linarith

private lemma pow_bound_11 : ∀ n : ℕ, 11 ≤ n → 4 * (1 + n) < 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h4k : 4 < 2 ^ k := by
      have : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    calc 4 * (1 + (k + 1)) = 4 * (1 + k) + 4 := by ring
      _ < 2 ^ k + 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_510424.main := by
  refine ⟨1 / 4, 2, by norm_num, by norm_num, ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro M₀
  let M := M₀ + 1
  let m := M + 5
  let N := 2 * m + 1
  let x := N + 1
  refine ⟨M, ?_, by omega⟩
  refine ⟨by omega, N, x, by omega, by omega, ?_⟩
  let φfun : Fin (N + 1) → Fin (N + 1) := fun i =>
    ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
      have hi : i.val < 2 * m + 2 := i.isLt
      split_ifs with h <;> omega⟩
  have hφ_inv : Function.Involutive φfun := by
    intro i
    ext
    dsimp [φfun]
    split_ifs with h1 h2 <;> omega
  let φ : Equiv.Perm (Fin (N + 1)) := hφ_inv.toPerm φfun
  let K : Finset (Fin (N + 1)) :=
    Finset.univ.filter fun i : Fin (N + 1) => Even i.val ∧ 2 ≤ i.val ∧ i.val ≤ N - 3
  refine ⟨φ, K, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro k hk himg
    rw [Finset.mem_image] at himg
    rcases himg with ⟨j, hj, hjk⟩
    have hk_even : Even k.val := (Finset.mem_filter.mp hk).2.1
    have hj_even : Even j.val := (Finset.mem_filter.mp hj).2.1
    have hj_mod : j.val % 2 = 0 := Nat.even_iff.mp hj_even
    have hk_mod : k.val % 2 = 0 := Nat.even_iff.mp hk_even
    have hval : k.val = j.val + 1 := by
      have := congrArg Fin.val hjk
      dsimp [φ, Function.Involutive.toPerm, φfun] at this
      rw [if_pos hj_mod] at this
      exact this.symm
    omega
  · have hN1 : 1 ≤ N := by omega
    obtain ⟨h_even, h_odd⟩ := sum_choose_even_odd N hN1
    have hK_sum :
        (∑ k ∈ K, (N.choose k.val : ℝ)) = (2 : ℝ) ^ (N - 1) - (1 + (N : ℝ)) := by
      have h_eq : (∑ k ∈ K, (N.choose k.val : ℝ)) + (N.choose 0 : ℝ) + (N.choose (N - 1) : ℝ) =
          ∑ j ∈ (Finset.range (N + 1)).filter Even, (N.choose j : ℝ) := by
        have hK_img :
            K.image Fin.val =
              ((Finset.range (N + 1)).filter Even).filter (fun j => j ≠ 0 ∧ j ≠ N - 1) := by
          ext j
          simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨i, ⟨hi_e, hi2, hi3⟩, rfl⟩
            exact ⟨⟨i.isLt, hi_e⟩, by omega, by omega⟩
          · rintro ⟨⟨hjN, hj_e⟩, hj0, hjN1⟩
            refine ⟨⟨j, hjN⟩, ⟨hj_e, ?_, ?_⟩, rfl⟩
            · obtain ⟨t, ht⟩ := hj_e
              dsimp [N, m, M] at *; omega
            · obtain ⟨t, ht⟩ := hj_e
              dsimp [N, m, M] at *; omega
        have hsum_img :
            ∑ k ∈ K, (N.choose k.val : ℝ) =
              ∑ j ∈ K.image Fin.val, (N.choose j : ℝ) := by
          symm
          exact Finset.sum_image (fun a _ b _ hab => Fin.ext hab)
        rw [hsum_img, hK_img]
        have h0_mem : 0 ∈ (Finset.range (N + 1)).filter Even := by
          simp [Finset.mem_filter, Finset.mem_range]
        have hN1_mem : N - 1 ∈ (Finset.range (N + 1)).filter Even := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, ⟨m, by omega⟩⟩
        have h0_ne : (0 : ℕ) ≠ N - 1 := by omega
        have hsplit :
            ∑ j ∈ (Finset.range (N + 1)).filter Even, (N.choose j : ℝ) =
              (∑ j ∈ ((Finset.range (N + 1)).filter Even).filter
                (fun j => j ≠ 0 ∧ j ≠ N - 1), (N.choose j : ℝ)) +
              (N.choose 0 : ℝ) + (N.choose (N - 1) : ℝ) := by
          have hunion :
              ((Finset.range (N + 1)).filter Even).filter (fun j => j ≠ 0 ∧ j ≠ N - 1) ∪
                {0, N - 1} = (Finset.range (N + 1)).filter Even := by
            ext j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro (h | (rfl | rfl))
              · exact h.1
              · exact Finset.mem_filter.mp h0_mem
              · exact Finset.mem_filter.mp hN1_mem
            · intro hj
              by_cases h0 : j = 0
              · exact Or.inr (Or.inl h0)
              · by_cases h1 : j = N - 1
                · exact Or.inr (Or.inr h1)
                · exact Or.inl ⟨hj, h0, h1⟩
          have hdisj :
              Disjoint (((Finset.range (N + 1)).filter Even).filter (fun j => j ≠ 0 ∧ j ≠ N - 1))
                {0, N - 1} := by
            rw [Finset.disjoint_right]
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            simp only [Finset.mem_filter, not_and]
            intro _ h0 h1
            rcases hj with rfl | rfl <;> contradiction
          conv_lhs => rw [← hunion]
          rw [Finset.sum_union hdisj, Finset.sum_pair h0_ne]
          ring
        linarith
      rw [h_even] at h_eq
      have hc0 : (N.choose 0 : ℝ) = 1 := by simp
      have hcN1_nat : N.choose (N - 1) = N := by
        rw [← Nat.choose_symm (by omega : N - 1 ≤ N)]
        have : N - (N - 1) = 1 := by omega
        rw [this, Nat.choose_one_right]
      have hcN1 : (N.choose (N - 1) : ℝ) = N := by exact_mod_cast hcN1_nat
      linarith
    have hKimg_sum :
        (∑ k ∈ K.image φ, (N.choose k.val : ℝ)) = (2 : ℝ) ^ (N - 1) - (1 + (N : ℝ)) := by
      have h_eq : (∑ k ∈ K.image φ, (N.choose k.val : ℝ)) + (N.choose 1 : ℝ) + (N.choose N : ℝ) =
          ∑ j ∈ (Finset.range (N + 1)).filter Odd, (N.choose j : ℝ) := by
        have hK_img :
            (K.image φ).image Fin.val =
              ((Finset.range (N + 1)).filter Odd).filter (fun j => j ≠ 1 ∧ j ≠ N) := by
          ext j
          simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨k, ⟨i, ⟨hi_e, hi2, hi3⟩, rfl⟩, rfl⟩
            have hi_mod : i.val % 2 = 0 := Nat.even_iff.mp hi_e
            have hval : (φ i).val = i.val + 1 := by
              dsimp [φ, Function.Involutive.toPerm, φfun]
              rw [if_pos hi_mod]
            rw [hval]
            refine ⟨⟨by omega, ?_⟩, by omega, by omega⟩
            obtain ⟨t, ht⟩ := hi_e
            exact ⟨t, by omega⟩
          · rintro ⟨⟨hjN, hj_o⟩, hj1, hjNN⟩
            have hj_ge3 : 3 ≤ j := by
              obtain ⟨t, ht⟩ := hj_o
              dsimp [N, m, M] at *; omega
            have hj_le : j ≤ N - 2 := by
              obtain ⟨t, ht⟩ := hj_o
              dsimp [N, m, M] at *; omega
            let i : Fin (N + 1) := ⟨j - 1, by omega⟩
            have hi_mem : Even i.val ∧ 2 ≤ i.val ∧ i.val ≤ N - 3 := by
              dsimp [i]
              obtain ⟨t, ht⟩ := hj_o
              exact ⟨⟨t, by omega⟩, by omega, by omega⟩
            refine ⟨φ i, ⟨i, hi_mem, rfl⟩, ?_⟩
            have hi_mod : i.val % 2 = 0 := Nat.even_iff.mp hi_mem.1
            dsimp [φ, Function.Involutive.toPerm, φfun, i]
            rw [if_pos hi_mod]
            omega
        have hsum_img :
            ∑ k ∈ K.image φ, (N.choose k.val : ℝ) =
              ∑ j ∈ (K.image φ).image Fin.val, (N.choose j : ℝ) := by
          symm
          exact Finset.sum_image (fun a _ b _ hab => Fin.ext hab)
        rw [hsum_img, hK_img]
        have h1_mem : 1 ∈ (Finset.range (N + 1)).filter Odd := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, odd_one⟩
        have hN_mem : N ∈ (Finset.range (N + 1)).filter Odd := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, ⟨m, by omega⟩⟩
        have h1_ne : (1 : ℕ) ≠ N := by omega
        have hsplit :
            ∑ j ∈ (Finset.range (N + 1)).filter Odd, (N.choose j : ℝ) =
              (∑ j ∈ ((Finset.range (N + 1)).filter Odd).filter (fun j => j ≠ 1 ∧ j ≠ N),
                (N.choose j : ℝ)) + (N.choose 1 : ℝ) + (N.choose N : ℝ) := by
          have hunion :
              ((Finset.range (N + 1)).filter Odd).filter (fun j => j ≠ 1 ∧ j ≠ N) ∪ {1, N} =
                (Finset.range (N + 1)).filter Odd := by
            ext j
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro (h | (rfl | rfl))
              · exact h.1
              · exact Finset.mem_filter.mp h1_mem
              · exact Finset.mem_filter.mp hN_mem
            · intro hj
              by_cases h1 : j = 1
              · exact Or.inr (Or.inl h1)
              · by_cases hN : j = N
                · exact Or.inr (Or.inr hN)
                · exact Or.inl ⟨hj, h1, hN⟩
          have hdisj :
              Disjoint (((Finset.range (N + 1)).filter Odd).filter (fun j => j ≠ 1 ∧ j ≠ N))
                {1, N} := by
            rw [Finset.disjoint_right]
            intro j hj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            simp only [Finset.mem_filter, not_and]
            intro _ h1 hN
            rcases hj with rfl | rfl <;> contradiction
          conv_lhs => rw [← hunion]
          rw [Finset.sum_union hdisj, Finset.sum_pair h1_ne]
          ring
        linarith
      rw [h_odd] at h_eq
      have hc1 : (N.choose 1 : ℝ) = N := by simp
      have hcN : (N.choose N : ℝ) = 1 := by simp
      linarith
    have hmass1 : (1 / 4 : ℝ) < mass N K := by
      unfold mass
      rw [hK_sum]
      have h2N : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
        cases h : N with
        | zero => omega
        | succ n => simp [pow_succ']
      have hpow_bound : 4 * (1 + (N : ℝ)) < (2 : ℝ) ^ N := by
        exact_mod_cast pow_bound_11 N (by dsimp [N, m, M]; omega)
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
      linarith
    have hmass2 : (1 / 4 : ℝ) < mass N (K.image φ) := by
      unfold mass
      rw [hKimg_sum]
      have : mass N K = ((2 : ℝ) ^ (N - 1) - (1 + (N : ℝ))) / (2 : ℝ) ^ N := by
        unfold mass; rw [hK_sum]
      linarith
    exact lt_min hmass1 hmass2
  · intro k hk
    have hk_mem := (Finset.mem_filter.mp hk).2
    have hk_even : Even k.val := hk_mem.1
    have hk_ge2 : 2 ≤ k.val := hk_mem.2.1
    have hk_le3 : k.val ≤ N - 3 := hk_mem.2.2
    have hk_mod : k.val % 2 = 0 := Nat.even_iff.mp hk_even
    have hφ_val : (φ k).val = k.val + 1 := by
      dsimp [φ, Function.Involutive.toPerm, φfun]
      rw [if_pos hk_mod]
    have hchoose2 : x < N.choose 2 := by
      rw [Nat.choose_two_right]
      have hN11 : 11 ≤ N := by dsimp [N, m, M]; omega
      have hmul : 2 * (N + 1) < N * (N - 1) := by
        have hsub : (N - 1) + 1 = N := Nat.sub_add_cancel (by omega)
        have hge : 10 ≤ N - 1 := by omega
        nlinarith
      have hdvd : 2 ∣ N * (N - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self N)
      have hdiv : 2 * (N * (N - 1) / 2) = N * (N - 1) := Nat.mul_div_cancel' hdvd
      have hlt : 2 * x < 2 * (N * (N - 1) / 2) := by
        dsimp [x]; linarith
      exact Nat.lt_of_mul_lt_mul_left hlt
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le hchoose2 (choose_two_le hk_ge2 (by omega))
    · rw [hφ_val]
      exact lt_of_lt_of_le hchoose2 (choose_two_le (by omega) (by omega))
    · rw [hφ_val]
      push_cast
      norm_num
    · refine ⟨-1, -1, by norm_num, by norm_num, by norm_num, ?_⟩
      have hr1 : (0 : ℝ) ≤ (remainder N k.val M x : ℝ) := Nat.cast_nonneg _
      have hr2 : (0 : ℝ) ≤ (remainder N (φ k).val M x : ℝ) := Nat.cast_nonneg _
      push_cast
      linarith
