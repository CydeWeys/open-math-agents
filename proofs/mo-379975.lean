import OMAStatements.S_mo_379975

open MvPolynomial

private lemma isHomogeneous_sum_fermat {F : Type*} [Field F] (d n : ℕ) :
    (∑ i : Fin (n + 1), X (R := F) i ^ d).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_X F i).pow d

private lemma isHomogeneous_gabber {F : Type*} [Field F] (d n : ℕ) (hd : 1 ≤ d) :
    (X (R := F) (Fin.last n) ^ d +
      ∑ i : Fin n, X (R := F) i.castSucc ^ (d - 1) * X (R := F) i.succ).IsHomogeneous d := by
  apply IsHomogeneous.add
  · simpa using (isHomogeneous_X F _).pow d
  · apply IsHomogeneous.sum
    intro i _
    have h1 : (X (R := F) i.castSucc ^ (d - 1)).IsHomogeneous (d - 1) := by
      simpa using (isHomogeneous_X F _).pow (d - 1)
    have h2 : (X (R := F) i.succ).IsHomogeneous 1 := isHomogeneous_X F _
    have hmul := h1.mul h2
    rwa [Nat.sub_add_cancel hd] at hmul

theorem OMA.solution : type_of% @OMA.S_mo_379975.main := by
  intro F _ p hp hchar d n hd hn
  by_cases hpd : p ∣ d
  · -- Case 1: p ∣ d (Gabber's polynomial)
    have hp_ge2 : 2 ≤ p := hp.out.two_le
    have hd_ge2 : 2 ≤ d := le_trans hp_ge2 (Nat.le_of_dvd hd hpd)
    have hd_ge1 : 1 ≤ d := le_trans (by norm_num) hd_ge2
    have hcast_d : (d : F) = 0 := (CharP.cast_eq_zero_iff F p d).mpr hpd
    have hcast_d1 : ((d - 1 : ℕ) : F) = -1 := by
      have h1 : ((d - 1 : ℕ) : F) + 1 = (d : F) := by
        rw [← Nat.cast_one (R := F), ← Nat.cast_add, Nat.sub_add_cancel hd_ge1]
      rw [hcast_d] at h1
      exact eq_neg_of_add_eq_zero_left h1
    dsimp only
    rw [if_pos hpd]
    refine ⟨?_, isHomogeneous_gabber d n hd_ge1, ?_⟩
    · -- P ≠ 0
      intro h0
      let e : Fin (n + 1) → F := fun i => if i = Fin.last n then 1 else 0
      have heval := congrArg (eval e) h0
      rw [map_zero, map_add, map_pow, eval_X] at heval
      simp only [e, ↓reduceIte, one_pow] at heval
      have hsum0 : eval e (∑ i : Fin n, X (R := F) i.castSucc ^ (d - 1) * X (R := F) i.succ) = 0 := by
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro i _
        rw [map_mul, map_pow, eval_X, eval_X]
        have hne : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
        simp only [e, if_neg hne]
        rw [zero_pow (by omega), zero_mul]
      rw [hsum0, add_zero] at heval
      exact one_ne_zero heval
    · -- Jacobian criterion
      intro x hx hPx
      by_contra hderiv
      push Not at hderiv
      let φ := algebraMap F (AlgebraicClosure F)
      have hcast_d_alg : ((d : ℕ) : AlgebraicClosure F) = 0 := by
        rw [← map_natCast φ d, hcast_d, map_zero]
      have hcast_d1_alg : ((d - 1 : ℕ) : AlgebraicClosure F) = -1 := by
        rw [← map_natCast φ (d - 1), hcast_d1, map_neg, map_one]
      have hderiv_eval : ∀ k : Fin (n + 1),
          ∑ i : Fin n,
            ((if i.castSucc = k then -(x i.castSucc ^ (d - 2) * x i.succ) else 0) +
             (if i.succ = k then x i.castSucc ^ (d - 1) else 0)) = 0 := by
        intro k
        have hk := hderiv k
        rw [map_add, pderiv_pow, pderiv_X, eval₂_add, eval₂_mul, eval₂_mul, eval₂_natCast,
          hcast_d_alg, zero_mul, zero_mul, zero_add] at hk
        rw [map_sum, eval₂_sum] at hk
        convert hk using 2 with i _
        simp only [pderiv_mul, pderiv_pow, pderiv_X, eval₂_add, eval₂_mul, eval₂_pow, eval₂_natCast,
          hcast_d1_alg, eval₂_X]
        have hdm : d - 1 - 1 = d - 2 := by omega
        rw [hdm]
        by_cases h1 : i.castSucc = k <;> by_cases h2 : i.succ = k
        · exfalso
          have : i.castSucc < i.succ := Fin.castSucc_lt_succ
          rw [h1, h2] at this
          exact lt_irrefl _ this
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      have hx_last : x ⟨n - 1, by omega⟩ = 0 := by
        have hlast := hderiv_eval (Fin.last n)
        have hsum : (∑ i : Fin n,
            ((if i.castSucc = Fin.last n then -(x i.castSucc ^ (d - 2) * x i.succ) else 0) +
             (if i.succ = Fin.last n then x i.castSucc ^ (d - 1) else 0))) =
            x ⟨n - 1, by omega⟩ ^ (d - 1) := by
          rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
          · have h1 : (⟨n - 1, by omega⟩ : Fin n).castSucc ≠ Fin.last n :=
              (Fin.castSucc_lt_last _).ne
            have h2 : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := by
              ext; simp only [Fin.val_succ, Fin.val_last]; omega
            rw [if_neg h1, if_pos h2, zero_add]
            rfl
          · intro i _ hi
            have h1 : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
            have h2 : i.succ ≠ Fin.last n := by
              intro heq
              apply hi
              rw [Fin.ext_iff, Fin.val_succ, Fin.val_last] at heq
              exact Fin.ext (by change i.val = n - 1; omega)
            simp [h1, h2]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hsum] at hlast
        exact eq_zero_of_pow_eq_zero hlast
      have hderiv_castSucc : ∀ j : Fin n,
          -(x j.castSucc ^ (d - 2) * x j.succ) +
            (if hj : 0 < j.val then x ⟨j.val - 1, by omega⟩ ^ (d - 1) else 0) = 0 := by
        intro j
        have hj_eq := hderiv_eval j.castSucc
        rw [Finset.sum_add_distrib] at hj_eq
        have hsum1 : (∑ i : Fin n, if i.castSucc = j.castSucc then
            -(x i.castSucc ^ (d - 2) * x i.succ) else 0) =
            -(x j.castSucc ^ (d - 2) * x j.succ) := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hi
            have : i.castSucc ≠ j.castSucc := fun heq => hi (Fin.castSucc_inj.mp heq)
            simp [this]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        have hsum2 : (∑ i : Fin n, if i.succ = j.castSucc then x i.castSucc ^ (d - 1) else 0) =
            if hj : 0 < j.val then x ⟨j.val - 1, by omega⟩ ^ (d - 1) else 0 := by
          split_ifs with hj
          · rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
            · have heq : (⟨j.val - 1, by omega⟩ : Fin n).succ = j.castSucc := by
                ext; simp only [Fin.val_succ, Fin.val_castSucc]; omega
              simp [heq]
            · intro i _ hi
              have hne : i.succ ≠ j.castSucc := by
                intro heq
                apply hi
                rw [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at heq
                exact Fin.ext (by change i.val = j.val - 1; omega)
              simp [hne]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          · apply Finset.sum_eq_zero
            intro i _
            have hne : i.succ ≠ j.castSucc := by
              intro heq
              rw [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc] at heq
              omega
            simp [hne]
        rw [hsum1, hsum2] at hj_eq
        exact hj_eq
      have hx_all_zero : ∀ k : Fin (n + 1), x k = 0 := by
        by_cases hd3 : 3 ≤ d
        · -- Subcase d ≥ 3: downward induction from n - 1 to 0, then x (last n) = 0 from P(x) = 0
          have hx_init : ∀ m : ℕ, m < n → ∀ k : Fin (n + 1), k.val = n - 1 - m → x k = 0 := by
            intro m
            induction m with
            | zero =>
              intro _ k hk
              have hkeq : k = ⟨n - 1, by omega⟩ := by ext; omega
              rw [hkeq]
              exact hx_last
            | succ m ih =>
              intro hm k hk
              let j : Fin n := ⟨n - 1 - m, by omega⟩
              have hjpos : 0 < j.val := by dsimp [j]; omega
              have hdc := hderiv_castSucc j
              rw [dif_pos hjpos] at hdc
              have hprev : x j.castSucc = 0 := ih (by omega) j.castSucc rfl
              rw [hprev, zero_pow (by omega), zero_mul, neg_zero, zero_add] at hdc
              have hpre : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = k := by
                ext; dsimp [j]; omega
              rw [hpre] at hdc
              exact eq_zero_of_pow_eq_zero hdc
          have hx_lt : ∀ k : Fin (n + 1), k.val < n → x k = 0 := by
            intro k hk
            exact hx_init (n - 1 - k.val) (by omega) k (by omega)
          have hx_last_n : x (Fin.last n) = 0 := by
            rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_sum] at hPx
            have hsum0 : (∑ i : Fin n, eval₂ φ x (X (R := F) i.castSucc ^ (d - 1) * X (R := F) i.succ)) = 0 := by
              apply Finset.sum_eq_zero
              intro i _
              rw [eval₂_mul, eval₂_pow, eval₂_X, eval₂_X]
              rw [hx_lt i.castSucc i.isLt, zero_pow (by omega), zero_mul]
            rw [hsum0, add_zero] at hPx
            exact eq_zero_of_pow_eq_zero hPx
          intro k
          rcases lt_or_eq_of_le (Fin.is_le k) with hk | hk
          · exact hx_lt k hk
          · convert hx_last_n
            ext; exact hk
        · -- Subcase d = 2 (hence p = 2)
          have hd2 : d = 2 := by omega
          subst hd2
          have h21 : (2 : ℕ) - 1 = 1 := rfl
          -- First, all odd indices < n are 0 by upward induction
          have hx_odd : ∀ m : ℕ, 2 * m + 1 < n → ∀ k : Fin (n + 1), k.val = 2 * m + 1 → x k = 0 := by
            intro m
            induction m with
            | zero =>
              intro h1 k hk
              have hdc := hderiv_castSucc ⟨0, by omega⟩
              rw [dif_neg (by simp)] at hdc
              simp only [Nat.sub_self, pow_zero, one_mul, add_zero, neg_eq_zero] at hdc
              have hkeq : (⟨0, by omega⟩ : Fin n).succ = k := by ext; dsimp; omega
              rw [hkeq] at hdc
              exact hdc
            | succ m ih =>
              intro hm k hk
              let j : Fin n := ⟨2 * m + 2, by omega⟩
              have hjpos : 0 < j.val := by dsimp [j]; omega
              have hdc := hderiv_castSucc j
              rw [dif_pos hjpos] at hdc
              simp only [Nat.sub_self, pow_zero, one_mul] at hdc
              have hprev : x ⟨j.val - 1, by omega⟩ = 0 :=
                ih (by omega) ⟨j.val - 1, by omega⟩ rfl
              rw [hprev, h21, pow_one, add_zero, neg_eq_zero] at hdc
              have hkeq : j.succ = k := by ext; dsimp [j]; omega
              rw [hkeq] at hdc
              exact hdc
          -- Next, every term x i.castSucc * x i.succ = 0 in P(x) = 0, so x (Fin.last n) = 0
          have hx_last_n : x (Fin.last n) = 0 := by
            rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_sum] at hPx
            have hsum0 : (∑ i : Fin n, eval₂ φ x (X (R := F) i.castSucc ^ (2 - 1) * X (R := F) i.succ)) = 0 := by
              apply Finset.sum_eq_zero
              intro i _
              rw [eval₂_mul, eval₂_pow, eval₂_X, eval₂_X, h21, pow_one]
              have hi_lt : i.val < n := i.isLt
              by_cases h_even : i.val % 2 = 0
              · by_cases h_last : i.val + 1 = n
                · have hi_eq : (i.castSucc : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by
                    ext; dsimp; omega
                  rw [hi_eq, hx_last, zero_mul]
                · have his0 : x i.succ = 0 :=
                    hx_odd (i.val / 2) (by omega) i.succ (by dsimp; omega)
                  rw [his0, mul_zero]
              · have hic0 : x i.castSucc = 0 :=
                  hx_odd (i.val / 2) (by omega) i.castSucc (by dsimp; omega)
                rw [hic0, zero_mul]
            rw [hsum0, add_zero] at hPx
            exact eq_zero_of_pow_eq_zero hPx
          -- Now prove all k ≤ n have x k = 0 by strong downward induction on n - k
          have hx_down : ∀ r : ℕ, ∀ k : Fin (n + 1), n - k.val = r → x k = 0 := by
            intro r
            induction r using Nat.strong_induction_on with
            | h r ih =>
              intro k hr
              rcases eq_or_lt_of_le (Fin.is_le k) with hkn | hkn
              · convert hx_last_n; ext; exact hkn
              · have hk_lt : k.val < n := hkn
                by_cases h_odd : k.val % 2 = 1
                · have hkm : k.val = 2 * (k.val / 2) + 1 := by omega
                  exact hx_odd (k.val / 2) (by omega) k hkm
                · by_cases h_last : k.val + 1 = n
                  · have hk_eq : k = ⟨n - 1, by omega⟩ := Fin.ext (by change k.val = n - 1; omega)
                    rw [hk_eq, hx_last]
                  · let j : Fin n := ⟨k.val + 1, by omega⟩
                    have hjpos : 0 < j.val := by dsimp [j]; omega
                    have hdc := hderiv_castSucc j
                    rw [dif_pos hjpos] at hdc
                    simp only [Nat.sub_self, pow_zero, one_mul] at hdc
                    have hj_succ_eq : x j.succ = 0 := by
                      apply ih (n - j.succ.val) (by dsimp [j]; omega) j.succ rfl
                    rw [hj_succ_eq, neg_zero, zero_add, h21, pow_one] at hdc
                    have hpre_eq : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = k :=
                      Fin.ext (Nat.add_sub_cancel k.val 1)
                    rw [hpre_eq] at hdc
                    exact hdc
          intro k
          exact hx_down (n - k.val) k rfl
      exact hx (funext hx_all_zero)
  · -- Case 2: ¬ (p ∣ d) (Fermat polynomial)
    dsimp only
    rw [if_neg hpd]
    refine ⟨?_, isHomogeneous_sum_fermat d n, ?_⟩
    · -- P ≠ 0
      intro h0
      let e : Fin (n + 1) → F := fun i => if i = 0 then 1 else 0
      have heval := congrArg (eval e) h0
      rw [map_zero, map_sum] at heval
      have hsum : (∑ i : Fin (n + 1), eval e (X (R := F) i ^ d)) = 1 := by
        rw [Finset.sum_eq_single 0]
        · rw [map_pow, eval_X]
          simp [e]
        · intro i _ hi
          rw [map_pow, eval_X]
          simp [e, hi, zero_pow hd.ne']
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum] at heval
      exact one_ne_zero heval
    · -- Jacobian criterion
      intro x hx _
      have hex : ∃ j : Fin (n + 1), x j ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hx (funext h0)
      rcases hex with ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [map_sum]
      have hsum : (∑ i : Fin (n + 1), pderiv j (X (R := F) i ^ d)) =
          (d : MvPolynomial (Fin (n + 1)) F) * X j ^ (d - 1) := by
        rw [Finset.sum_eq_single j]
        · rw [pderiv_pow, pderiv_X_self, mul_one]
        · intro i _ hi
          rw [pderiv_pow, pderiv_X_of_ne hi, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hsum, eval₂_mul, eval₂_natCast, eval₂_pow, eval₂_X]
      have hd_ne : (d : F) ≠ 0 := by
        intro h0
        exact hpd ((CharP.cast_eq_zero_iff F p d).mp h0)
      have hd_alg : ((d : ℕ) : AlgebraicClosure F) ≠ 0 := by
        rw [← map_natCast (algebraMap F (AlgebraicClosure F)) d]
        simpa using (RingHom.injective (algebraMap F (AlgebraicClosure F))).ne hd_ne
      exact mul_ne_zero hd_alg (pow_ne_zero _ hj)
