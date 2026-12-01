import OMAStatements.S_mo_338246

open OMA.S_mo_338246

private lemma eval_zero_or_pos (e : Expr) :
    (∀ n ≥ 1, e.eval n = 0) ∨ (∀ n ≥ 1, 1 ≤ e.eval n) := by
  induction e with
  | zero => exact Or.inl fun _ _ => rfl
  | one => exact Or.inr fun _ _ => le_rfl
  | input => exact Or.inr fun _ hn => hn
  | add x y ihx ihy =>
    rcases ihx with hx | hx <;> rcases ihy with hy | hy
    · exact Or.inl fun n hn => by simp [Expr.eval, hx n hn, hy n hn]
    · exact Or.inr fun n hn => by simpa [Expr.eval, hx n hn] using hy n hn
    · exact Or.inr fun n hn => by simpa [Expr.eval, hy n hn] using hx n hn
    · exact Or.inr fun n hn => by simp [Expr.eval]; have := hx n hn; omega
  | mul x y ihx ihy =>
    rcases ihx with hx | hx <;> rcases ihy with hy | hy
    · exact Or.inl fun n hn => by simp [Expr.eval, hx n hn]
    · exact Or.inl fun n hn => by simp [Expr.eval, hx n hn]
    · exact Or.inl fun n hn => by simp [Expr.eval, hy n hn]
    · exact Or.inr fun n hn => by simp [Expr.eval]; exact Nat.mul_pos (hx n hn) (hy n hn)
  | pow x y ihx ihy =>
    rcases ihx with hx | hx <;> rcases ihy with hy | hy
    · exact Or.inr fun n hn => by simp [Expr.eval, hx n hn, hy n hn]
    · exact Or.inl fun n hn => by
        simp only [Expr.eval, hx n hn]
        exact zero_pow (Nat.ne_of_gt (hy n hn))
    · exact Or.inr fun n hn => by simp [Expr.eval, hy n hn]
    · exact Or.inr fun n hn => by
        simp only [Expr.eval]
        exact Nat.one_le_pow _ _ (hx n hn)

private lemma two_pow_ge_sq : ∀ n ≥ 4, n ^ 2 ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left h1 _
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private lemma eight_mul_le_two_pow : ∀ k ≥ 10, 8 * k ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc 8 * (m + 1) ≤ 2 * (8 * m) := by omega
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

private lemma linear_or_sq (e : Expr) :
    (∃ a b : ℕ, ∀ n ≥ 1, e.eval n = a * n + b) ∨
    (∃ C : ℕ, ∀ n ≥ C, n ^ 2 ≤ e.eval n) := by
  induction e with
  | zero => exact Or.inl ⟨0, 0, fun _ _ => by simp [Expr.eval]⟩
  | one => exact Or.inl ⟨0, 1, fun _ _ => by simp [Expr.eval]⟩
  | input => exact Or.inl ⟨1, 0, fun _ _ => by simp [Expr.eval]⟩
  | add x y ihx ihy =>
    rcases ihx with ⟨a₁, b₁, hx⟩ | ⟨C₁, hx⟩
    · rcases ihy with ⟨a₂, b₂, hy⟩ | ⟨C₂, hy⟩
      · refine Or.inl ⟨a₁ + a₂, b₁ + b₂, fun n hn => ?_⟩
        simp only [Expr.eval, hx n hn, hy n hn]; ring
      · exact Or.inr ⟨C₂, fun n hn => le_add_of_le_right (hy n hn)⟩
    · exact Or.inr ⟨C₁, fun n hn => le_add_of_le_left (hx n hn)⟩
  | mul x y ihx ihy =>
    rcases ihx with ⟨a₁, b₁, hx⟩ | ⟨C₁, hx⟩
    · rcases ihy with ⟨a₂, b₂, hy⟩ | ⟨C₂, hy⟩
      · by_cases ha₁ : a₁ = 0
        · subst ha₁
          refine Or.inl ⟨b₁ * a₂, b₁ * b₂, fun n hn => ?_⟩
          simp only [Expr.eval, hx n hn, hy n hn]; ring
        · by_cases ha₂ : a₂ = 0
          · subst ha₂
            refine Or.inl ⟨a₁ * b₂, b₁ * b₂, fun n hn => ?_⟩
            simp only [Expr.eval, hx n hn, hy n hn]; ring
          · refine Or.inr ⟨1, fun n hn => ?_⟩
            have ha₁' : 1 ≤ a₁ := Nat.pos_of_ne_zero ha₁
            have ha₂' : 1 ≤ a₂ := Nat.pos_of_ne_zero ha₂
            have hxn : n ≤ x.eval n := by rw [hx n hn]; nlinarith
            have hyn : n ≤ y.eval n := by rw [hy n hn]; nlinarith
            simpa only [Expr.eval, sq] using Nat.mul_le_mul hxn hyn
      · by_cases hzero : a₁ = 0 ∧ b₁ = 0
        · rcases hzero with ⟨rfl, rfl⟩
          exact Or.inl ⟨0, 0, fun n hn => by simp [Expr.eval, hx n hn]⟩
        · refine Or.inr ⟨max C₂ 1, fun n hn => ?_⟩
          have hn₁ : 1 ≤ n := le_trans (le_max_right _ _) hn
          have hxn : 1 ≤ x.eval n := by
            rw [hx n hn₁]
            rcases Nat.eq_zero_or_pos a₁ with ha | ha
            · have hb : 1 ≤ b₁ := by omega
              omega
            · nlinarith
          have hyn : n ^ 2 ≤ y.eval n := hy n (le_trans (le_max_left _ _) hn)
          calc n ^ 2 = 1 * n ^ 2 := (one_mul _).symm
            _ ≤ x.eval n * y.eval n := Nat.mul_le_mul hxn hyn
    · rcases ihy with ⟨a₂, b₂, hy⟩ | ⟨C₂, hy⟩
      · by_cases hzero : a₂ = 0 ∧ b₂ = 0
        · rcases hzero with ⟨rfl, rfl⟩
          exact Or.inl ⟨0, 0, fun n hn => by simp [Expr.eval, hy n hn]⟩
        · refine Or.inr ⟨max C₁ 1, fun n hn => ?_⟩
          have hn₁ : 1 ≤ n := le_trans (le_max_right _ _) hn
          have hyn : 1 ≤ y.eval n := by
            rw [hy n hn₁]
            rcases Nat.eq_zero_or_pos a₂ with ha | ha
            · have hb : 1 ≤ b₂ := by omega
              omega
            · nlinarith
          have hxn : n ^ 2 ≤ x.eval n := hx n (le_trans (le_max_left _ _) hn)
          calc n ^ 2 = n ^ 2 * 1 := (mul_one _).symm
            _ ≤ x.eval n * y.eval n := Nat.mul_le_mul hxn hyn
      · refine Or.inr ⟨max C₁ (max C₂ 1), fun n hn => ?_⟩
        have hn₁ : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
        have hxn : n ^ 2 ≤ x.eval n := hx n (le_trans (le_max_left _ _) hn)
        have hyn : 1 ≤ y.eval n :=
          le_trans (one_le_pow₀ hn₁) (hy n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)))
        calc n ^ 2 = n ^ 2 * 1 := (mul_one _).symm
          _ ≤ x.eval n * y.eval n := Nat.mul_le_mul hxn hyn
  | pow x y ihx ihy =>
    have hy_ge : (∃ c : ℕ, ∀ n ≥ 1, y.eval n = c) ∨ (∃ Cy : ℕ, ∀ n ≥ Cy, n ≤ y.eval n) := by
      rcases ihy with ⟨a₂, b₂, hy⟩ | ⟨C₂, hy⟩
      · by_cases ha₂ : a₂ = 0
        · subst ha₂
          exact Or.inl ⟨b₂, fun n hn => by simp [hy n hn]⟩
        · have ha₂' : 1 ≤ a₂ := Nat.pos_of_ne_zero ha₂
          exact Or.inr ⟨1, fun n hn => by rw [hy n hn]; nlinarith⟩
      · exact Or.inr ⟨max C₂ 1, fun n hn => by
          have hn₁ : 1 ≤ n := le_trans (le_max_right _ _) hn
          have hsq := hy n (le_trans (le_max_left _ _) hn)
          nlinarith⟩
    rcases ihx with ⟨a₁, b₁, hx⟩ | ⟨C₁, hx⟩
    · by_cases ha₁ : a₁ = 0
      · subst ha₁
        rcases b₁ with _ | _ | b₁'
        · rcases eval_zero_or_pos y with hy0 | hypos
          · exact Or.inl ⟨0, 1, fun n hn => by simp [Expr.eval, hx n hn, hy0 n hn]⟩
          · exact Or.inl ⟨0, 0, fun n hn => by
              simp only [Expr.eval, hx n hn, zero_mul, zero_add]
              exact zero_pow (Nat.ne_of_gt (hypos n hn))⟩
        · exact Or.inl ⟨0, 1, fun n hn => by simp [Expr.eval, hx n hn]⟩
        · rcases hy_ge with ⟨c, hyc⟩ | ⟨Cy, hyc⟩
          · exact Or.inl ⟨0, (b₁' + 2) ^ c, fun n hn => by simp [Expr.eval, hx n hn, hyc n hn]⟩
          · refine Or.inr ⟨max Cy 4, fun n hn => ?_⟩
            have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
            have hny : n ≤ y.eval n := hyc n (le_trans (le_max_left _ _) hn)
            have hxb : 2 ≤ x.eval n := by rw [hx n (by omega)]; omega
            calc n ^ 2 ≤ 2 ^ n := two_pow_ge_sq n hn4
              _ ≤ 2 ^ y.eval n := Nat.pow_le_pow_right (by norm_num) hny
              _ ≤ x.eval n ^ y.eval n := Nat.pow_le_pow_left hxb _
      · have ha₁' : 1 ≤ a₁ := Nat.pos_of_ne_zero ha₁
        rcases hy_ge with ⟨c, hyc⟩ | ⟨Cy, hyc⟩
        · rcases c with _ | _ | c'
          · exact Or.inl ⟨0, 1, fun n hn => by simp [Expr.eval, hyc n hn]⟩
          · exact Or.inl ⟨a₁, b₁, fun n hn => by simp [Expr.eval, hx n hn, hyc n hn]⟩
          · refine Or.inr ⟨1, fun n hn => ?_⟩
            have hxn : n ≤ x.eval n := by rw [hx n hn]; nlinarith
            calc n ^ 2 ≤ x.eval n ^ 2 := Nat.pow_le_pow_left hxn 2
              _ ≤ x.eval n ^ (c' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
              _ = x.eval n ^ y.eval n := by rw [hyc n hn]
        · refine Or.inr ⟨max Cy 2, fun n hn => ?_⟩
          have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
          have hxn : n ≤ x.eval n := by rw [hx n (by omega)]; nlinarith
          have hyn : 2 ≤ y.eval n := hn2.trans (hyc n (le_trans (le_max_left _ _) hn))
          calc n ^ 2 ≤ x.eval n ^ 2 := Nat.pow_le_pow_left hxn 2
            _ ≤ x.eval n ^ y.eval n := Nat.pow_le_pow_right (by omega) hyn
    · rcases hy_ge with ⟨c, hyc⟩ | ⟨Cy, hyc⟩
      · rcases c with _ | c'
        · exact Or.inl ⟨0, 1, fun n hn => by simp [Expr.eval, hyc n hn]⟩
        · refine Or.inr ⟨max C₁ 1, fun n hn => ?_⟩
          have hn₁ : 1 ≤ n := le_trans (le_max_right _ _) hn
          have hxn : n ^ 2 ≤ x.eval n := hx n (le_trans (le_max_left _ _) hn)
          calc n ^ 2 ≤ x.eval n ^ 1 := by simp [hxn]
            _ ≤ x.eval n ^ (c' + 1) := Nat.pow_le_pow_right (by nlinarith) (by omega)
            _ = x.eval n ^ y.eval n := by rw [hyc n hn₁]
      · refine Or.inr ⟨max C₁ (max Cy 1), fun n hn => ?_⟩
        have hn₁ : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
        have hxn : n ^ 2 ≤ x.eval n := hx n (le_trans (le_max_left _ _) hn)
        have hyn : 1 ≤ y.eval n := hn₁.trans (hyc n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)))
        calc n ^ 2 ≤ x.eval n ^ 1 := by simp [hxn]
          _ ≤ x.eval n ^ y.eval n := Nat.pow_le_pow_right (by nlinarith) hyn

private lemma pi_ge_contradiction (C k N : ℕ) (hk10 : 10 ≤ k) (hCk : C ≤ k)
    (hN : N = 2 ^ (2 * k)) (hcard : Nat.primeCounting N ≤ C + 2 ^ k + 1) : False := by
  have hcheb := Chebyshev.pi_ge N
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log (N : ℝ) = (2 * (k : ℝ)) * Real.log 2 := by
    rw [hN, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ (2 * (k : ℝ) + 1) * Real.log 2 := by
    have hnat : N + 1 ≤ 2 ^ (2 * k + 1) := by
      have : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by norm_num)
      rw [hN, pow_succ]; omega
    have hle : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * k + 1) := by
      exact_mod_cast hnat
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    calc Real.log ((N : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (2 * k + 1)) := Real.log_le_log hN1_pos hle
      _ = (2 * (k : ℝ) + 1) * Real.log 2 := by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    rw [hlogN]; exact mul_pos h2k_pos hlog2_pos
  have hcard_real : (Nat.primeCounting N : ℝ) ≤ (C : ℝ) + (2 ^ k : ℕ) + 1 := by
    have h1 : (Nat.primeCounting N : ℝ) ≤ ((C + 2 ^ k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hpi_real : ((N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1)) / Real.log (N : ℝ) ≤
      (C : ℝ) + (2 ^ k : ℕ) + 1 := hcheb.trans hcard_real
  have hmul_real : (N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1) ≤
      ((C : ℝ) + (2 ^ k : ℕ) + 1) * Real.log (N : ℝ) :=
    (div_le_iff₀ hlogN_pos).mp hpi_real
  have hbound_real : ((N : ℝ) - (2 * (k : ℝ) + 1)) * Real.log 2 ≤
      (((C : ℝ) + (2 ^ k : ℕ) + 1) * (2 * (k : ℝ))) * Real.log 2 := by
    rw [hlogN] at hmul_real
    linarith [hlogN1]
  have hdiv_log2 : (N : ℝ) - (2 * (k : ℝ) + 1) ≤ ((C : ℝ) + (2 ^ k : ℕ) + 1) * (2 * (k : ℝ)) :=
    le_of_mul_le_mul_right hbound_real hlog2_pos
  have hnat_le : N ≤ (C + 2 ^ k + 1) * (2 * k) + (2 * k + 1) := by
    have : (N : ℝ) ≤ (((C + 2 ^ k + 1) * (2 * k) + (2 * k + 1) : ℕ) : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith [hdiv_log2]
    exact_mod_cast this
  have h8k := eight_mul_le_two_pow k hk10
  have hCk2 : C + 1 ≤ 2 ^ k := by omega
  have h2k1 : 2 * k + 1 ≤ 2 * k * 2 ^ k := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have hsq2k : N = 2 ^ k * 2 ^ k := by rw [hN, ← pow_add]; congr 1; omega
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_338246.main := by
  rintro ⟨e, extras, hextras, hrange⟩
  rcases linear_or_sq e with ⟨a, b, hlin⟩ | ⟨C, hsq⟩
  · by_cases ha : a = 0
    · subst ha
      have hfin : (Set.range e.eval).Finite := by
        refine (Set.Finite.insert (e.eval 0) (Set.finite_singleton b)).subset ?_
        rintro _ ⟨n, rfl⟩
        rcases n with _ | n'
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (by simp [hlin (n' + 1) (by omega)])
      have hprimes_sub : {p : ℕ | p.Prime} ⊆ Set.range e.eval := by
        rw [hrange]; exact Set.subset_union_left
      exact Nat.infinite_setOfPred_prime (hfin.subset hprimes_sub)
    · have hcomp_inf : Set.Infinite {m : ℕ | m ∈ Set.range e.eval ∧ ¬m.Prime} := by
        by_cases hab : a + b ≤ 1
        · have ha1 : a = 1 := by omega
          have hb0 : b = 0 := by omega
          subst ha1; subst hb0
          refine Set.infinite_of_injective_forall_mem
            (f := fun k : ℕ => 2 * (k + 2))
            (fun k₁ k₂ h => by dsimp only at h; omega) ?_
          intro k
          refine ⟨⟨2 * (k + 2), by rw [hlin (2 * (k + 2)) (by omega)]; ring⟩, ?_⟩
          intro hp
          have h2dvd : 2 ∣ 2 * (k + 2) := ⟨k + 2, rfl⟩
          rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h2 | h2 <;> omega
        · refine Set.infinite_of_injective_forall_mem
            (f := fun k : ℕ => e.eval (1 + (k + 1) * (a + b))) ?_ ?_
          · intro k₁ k₂ h
            dsimp only at h
            rw [hlin _ (by omega), hlin _ (by omega)] at h
            have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
            have h1 : (k₁ + 1) * (a + b) = (k₂ + 1) * (a + b) := by nlinarith
            have h2 := mul_right_cancel₀ (by omega : a + b ≠ 0) h1
            omega
          · intro k
            refine ⟨⟨1 + (k + 1) * (a + b), rfl⟩, ?_⟩
            rw [hlin _ (by omega)]
            have hfac : a * (1 + (k + 1) * (a + b)) + b = (a + b) * (1 + a * (k + 1)) := by ring
            rw [hfac]
            intro hp
            have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha
            have hab2 : 2 ≤ a + b := by omega
            have hfac2 : 2 ≤ 1 + a * (k + 1) := by nlinarith
            rcases (Nat.Prime.dvd_mul hp).mp (dvd_refl _) with hdvd | hdvd
            · have hle := Nat.le_of_dvd (by omega) hdvd
              nlinarith
            · have hle := Nat.le_of_dvd (by positivity) hdvd
              nlinarith
      have hsub : {m : ℕ | m ∈ Set.range e.eval ∧ ¬m.Prime} ⊆ extras := by
        intro m ⟨hmr, hnp⟩
        rw [hrange] at hmr
        rcases hmr with hp | he
        · exact absurd hp hnp
        · exact he
      exact hcomp_inf (hextras.subset hsub)
  · set k := C + 10 with hk_def
    have hk10 : 10 ≤ k := by omega
    set N := 2 ^ (2 * k) with hN_def
    have hprime_card : Nat.primeCounting N ≤ C + 2 ^ k + 1 := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      let M := max C (2 ^ k + 1)
      have hsub : Nat.primesLE N ⊆ (Finset.range M).image e.eval := by
        intro p hp
        simp only [Nat.mem_primesLE] at hp
        rcases hp with ⟨hp_le, hp_prime⟩
        have hpr : p ∈ Set.range e.eval := by
          rw [hrange]; exact Set.mem_union_left _ hp_prime
        rcases hpr with ⟨n, rfl⟩
        refine Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr ?_, rfl⟩
        by_contra hn
        have hnM : M ≤ n := not_lt.mp hn
        have hnC : C ≤ n := le_trans (le_max_left _ _) hnM
        have hnk : 2 ^ k + 1 ≤ n := le_trans (le_max_right _ _) hnM
        have heval := hsq n hnC
        have hpow : N < n ^ 2 := by
          have h1 : (2 ^ k) ^ 2 = 2 ^ (2 * k) := by ring
          have h2 : (2 ^ k) ^ 2 < n ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
          rw [hN_def, ← h1]
          exact h2
        omega
      calc (Nat.primesLE N).card ≤ ((Finset.range M).image e.eval).card := Finset.card_le_card hsub
        _ ≤ (Finset.range M).card := Finset.card_image_le
        _ = M := Finset.card_range M
        _ ≤ C + 2 ^ k + 1 := by
          dsimp only [M]
          exact max_le (Nat.le_trans (Nat.le_add_right C (2 ^ k)) (Nat.le_add_right _ 1))
            (by rw [add_assoc]; exact Nat.le_add_left (2 ^ k + 1) C)
    exact pi_ge_contradiction C k N hk10 (by omega) hN_def hprime_card
