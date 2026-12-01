import OMAStatements.S_mo_156128

open OMA.S_mo_156128

private def coprimeFast (ps : List ℕ) (x : ℕ) : Bool :=
  ps.all (fun p => !(Nat.beq (x % p) 0))

private lemma coprimeFast_iff (ps : List ℕ) (hps : ∀ p ∈ ps, Nat.Prime p) (x : ℕ) :
    coprimeFast ps x = true ↔ Nat.Coprime x ps.prod := by
  induction ps with
  | nil => simp [coprimeFast]
  | cons p ps ih =>
    simp only [coprimeFast, List.all_cons, Bool.and_eq_true, Bool.not_eq_true', List.prod_cons]
    have hp : Nat.Prime p := hps p (by simp)
    have hps' : ∀ q ∈ ps, Nat.Prime q := fun q hq => hps q (by simp [hq])
    have hcop_iff : Nat.Coprime x (p * ps.prod) ↔ Nat.Coprime x p ∧ Nat.Coprime x ps.prod :=
      ⟨fun h => ⟨Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right p ps.prod) h,
                 Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left ps.prod p) h⟩,
        fun ⟨h1, h2⟩ => Nat.Coprime.mul_right h1 h2⟩
    have hmod : ((x % p).beq 0 = false) ↔ x % p ≠ 0 := by
      cases h : (x % p).beq 0
      · simp only [true_iff]; intro h0; rw [h0] at h; contradiction
      · simp only [Bool.true_eq_false, false_iff, not_not]; exact Nat.beq_eq.mp h
    rw [hcop_iff, ← ih hps', Nat.coprime_comm, hp.coprime_iff_not_dvd,
      Nat.dvd_iff_mod_eq_zero, hmod]
    rfl

private def stepDev (P phi target : ℕ) (ps : List ℕ) (x : ℕ) (st : ℕ × Bool × Bool) :
    ℕ × Bool × Bool :=
  let c' := if coprimeFast ps x then st.1 + 1 else st.1
  let lhs := P * c'
  let rhs := x * phi + target
  (c', st.2.1 && Nat.ble lhs rhs, st.2.2 || Nat.beq lhs rhs)

private def goSmall (P phi target : ℕ) (ps : List ℕ) :
    ℕ → ℕ × Bool × Bool → ℕ → ℕ × Bool × Bool
  | _, st, 0 => st
  | x, st, m + 1 => goSmall P phi target ps (x + 1) (stepDev P phi target ps x st) m

private lemma cnt_succ {P x : ℕ} (hx : 1 ≤ x) :
    cnt P x = if Nat.Coprime x P then cnt P (x - 1) + 1 else cnt P (x - 1) := by
  dsimp [cnt]
  have hIcc : Finset.Icc 1 x = insert x (Finset.Icc 1 (x - 1)) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hx_not : x ∉ Finset.Icc 1 (x - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simpa [Finset.mem_filter] using fun h1 _ => hx_not h1
  · rfl

private def StateInv (P target : ℕ) (x : ℕ) (st : ℕ × Bool × Bool) : Prop :=
  1 ≤ x ∧
  st.1 = cnt P (x - 1) ∧
  (st.2.1 = true → ∀ y ∈ Finset.Icc 1 (x - 1), dev P y ≤ (target : ℤ)) ∧
  (st.2.2 = true → ∃ y ∈ Finset.Icc 1 (x - 1), dev P y = (target : ℤ))

private lemma stepDev_inv (P target : ℕ) (ps : List ℕ) (hprod : ps.prod = P)
    (hps : ∀ p ∈ ps, Nat.Prime p) (x : ℕ) (st : ℕ × Bool × Bool)
    (hinv : StateInv P target x st) :
    StateInv P target (x + 1) (stepDev P (Nat.totient P) target ps x st) := by
  rcases hinv with ⟨hx, hc, hok, hhit⟩
  dsimp [stepDev]
  have hcop : coprimeFast ps x = true ↔ Nat.Coprime x P := by
    rw [← hprod]
    exact coprimeFast_iff ps hps x
  have hc' : (if coprimeFast ps x then st.1 + 1 else st.1) = cnt P x := by
    rw [cnt_succ hx, hc]
    by_cases h : coprimeFast ps x = true
    · rw [if_pos h, if_pos (hcop.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hcop.mpr h'))]
  set c' := if coprimeFast ps x then st.1 + 1 else st.1
  have hdev_le : P * c' ≤ x * Nat.totient P + target → dev P x ≤ (target : ℤ) := by
    intro hle
    dsimp [dev]
    rw [← hc']
    have hz : ((P * c' : ℕ) : ℤ) ≤ ((x * Nat.totient P + target : ℕ) : ℤ) := Int.ofNat_le.mpr hle
    push_cast at hz
    linarith
  have hdev_eq : P * c' = x * Nat.totient P + target → dev P x = (target : ℤ) := by
    intro heq
    dsimp [dev]
    rw [← hc']
    have hz : ((P * c' : ℕ) : ℤ) = ((x * Nat.totient P + target : ℕ) : ℤ) := congrArg Nat.cast heq
    push_cast at hz
    linarith
  refine ⟨by omega, ?_, ?_, ?_⟩
  · exact hc'
  · intro h_and y hy
    simp only [Bool.and_eq_true, Nat.ble_eq] at h_and
    rw [Finset.mem_Icc] at hy
    by_cases hyx : y = x
    · subst hyx; exact hdev_le h_and.2
    · exact hok h_and.1 y (Finset.mem_Icc.mpr ⟨hy.1, by omega⟩)
  · intro h_or
    simp only [Bool.or_eq_true, Nat.beq_eq] at h_or
    rcases h_or with h1 | h2
    · rcases hhit h1 with ⟨y, hy, hy_eq⟩
      rw [Finset.mem_Icc] at hy
      exact ⟨y, Finset.mem_Icc.mpr ⟨hy.1, by omega⟩, hy_eq⟩
    · exact ⟨x, Finset.mem_Icc.mpr ⟨hx, le_rfl⟩, hdev_eq h2⟩

private lemma goSmall_inv (P target : ℕ) (ps : List ℕ) (hprod : ps.prod = P)
    (hps : ∀ p ∈ ps, Nat.Prime p) (m x : ℕ) (st : ℕ × Bool × Bool)
    (hinv : StateInv P target x st) :
    StateInv P target (x + m) (goSmall P (Nat.totient P) target ps x st m) := by
  induction m generalizing x st with
  | zero => simpa [goSmall] using hinv
  | succ m ih =>
    have h1 := ih (x + 1) (stepDev P (Nat.totient P) target ps x st)
      (stepDev_inv P target ps hprod hps x st hinv)
    have hidx : x + 1 + m = x + (m + 1) := by omega
    rw [hidx] at h1
    simpa [goSmall] using h1

private lemma check_fast (P phi target : ℕ) (ps : List ℕ) (hprod : ps.prod = P)
    (hps : ∀ p ∈ ps, Nat.Prime p) (hP : 1 ≤ P) (hphi : Nat.totient P = phi)
    (hres :
      let st := goSmall P phi target ps 1 (0, true, false) (P - 1)
      st.2.1 && st.2.2 = true) :
    (∃ x ∈ Finset.Icc 1 (P - 1), dev P x = (target : ℤ)) ∧
      (∀ x ∈ Finset.Icc 1 (P - 1), dev P x ≤ (target : ℤ)) := by
  rw [← hphi] at hres
  dsimp only at hres
  have hinit : StateInv P target 1 (0, true, false) :=
    ⟨le_rfl, by simp [cnt], fun _ y hy => by simp only [Finset.mem_Icc] at hy; omega, by simp⟩
  have hinv := goSmall_inv P target ps hprod hps (P - 1) 1 _ hinit
  have hidx : 1 + (P - 1) - 1 = P - 1 := by omega
  rcases hinv with ⟨_, _, hok, hhit⟩
  rw [hidx] at hok hhit
  cases h1 : (goSmall P (Nat.totient P) target ps 1 (0, true, false) (P - 1)).2.1 <;>
    cases h2 : (goSmall P (Nat.totient P) target ps 1 (0, true, false) (P - 1)).2.2 <;>
    simp_all

private lemma totient_2 : Nat.totient 2 = 1 := by decide
private lemma totient_6 : Nat.totient 6 = 2 := by decide
private lemma totient_30 : Nat.totient 30 = 8 := by decide
private lemma totient_210 : Nat.totient 210 = 48 := by decide
private lemma totient_2310 : Nat.totient 2310 = 480 := by
  have h1 : Nat.totient (2 * 3 * 5 * 7 * 11) =
      Nat.totient 2 * Nat.totient 3 * Nat.totient 5 * Nat.totient 7 * Nat.totient 11 := by
    rw [Nat.totient_mul (by decide), Nat.totient_mul (by decide),
        Nat.totient_mul (by decide), Nat.totient_mul (by decide)]
  norm_num at h1
  rw [h1]
  decide

theorem OMA.solution : type_of% @OMA.S_mo_156128.main := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · have hp : primorial 2 = 2 := by decide
    rw [hp]
    exact check_fast 2 1 1 [2] (by decide) (by decide) (by omega) totient_2 (by decide +kernel)
  · have hp : primorial 3 = 6 := by decide
    rw [hp]
    exact check_fast 6 2 4 [2, 3] (by decide) (by decide) (by omega) totient_6 (by decide +kernel)
  · have hp : primorial 5 = 30 := by decide
    rw [hp]
    exact check_fast 30 8 28 [2, 3, 5] (by decide) (by decide) (by omega) totient_30 (by decide +kernel)
  · have hp : primorial 7 = 210 := by decide
    rw [hp]
    exact check_fast 210 48 318 [2, 3, 5, 7] (by decide) (by decide) (by omega) totient_210
      (by decide +kernel)
  · have hp : primorial 11 = 2310 := by decide
    rw [hp]
    exact check_fast 2310 480 5820 [2, 3, 5, 7, 11] (by decide) (by decide) (by omega) totient_2310
      (by decide +kernel)
