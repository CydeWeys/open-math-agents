import OMAStatements.S_oeis_a063909

open OMA.S_oeis_a063909

private lemma target_props {p : ℕ} (hp : target p) :
    5 ≤ p ∧ p % 2 = 1 ∧ p % 3 = 2 ∧ p % 6 = 5 ∧ p % 7 ≠ 6 := by
  rcases hp with ⟨hp1, hp2⟩
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have h4 : p ≤ 4 := by omega
    interval_cases p
    · exact absurd hp1 (by decide)
    · exact absurd hp1 (by decide)
    · exact absurd hp2 (by decide)
    · exact absurd hp2 (by decide)
    · exact absurd hp1 (by decide)
  have hp_odd : p % 2 = 1 := by
    rcases hp1.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hp_mod3 : p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.dvd_prime hp1).mp hd with h | h <;> omega
    have h1 : p % 3 ≠ 1 := by
      intro h1
      have hd : 3 ∣ 2 * p - 5 := by omega
      rcases (Nat.dvd_prime hp2).mp hd with h | h <;> omega
    omega
  have hp_mod6 : p % 6 = 5 := by omega
  have hp_mod7 : p % 7 ≠ 6 := by
    intro h6
    have hd : 7 ∣ 2 * p - 5 := by omega
    rcases (Nat.dvd_prime hp2).mp hd with h | h <;> omega
  exact ⟨hp5, hp_odd, hp_mod3, hp_mod6, hp_mod7⟩

private lemma below_congr {P Q : ℕ → Prop} (h : ∀ x, P x ↔ Q x) (x : ℕ) :
    below P x = below Q x := by
  classical
  ext y
  simp only [below, Finset.mem_filter, Finset.mem_range, h]

private lemma read_congr {P Q : ℕ → Prop} {o₁ s₁ o₂ s₂ : ℕ}
    (h : ∀ x, P x ↔ Q x) (ho₁ : o₁ = s₁) (ho₂ : o₂ = s₂) :
    read P o₁ s₁ = read Q o₂ s₂ := by
  funext n x
  unfold OMA.S_oeis_a063909.read
  rw [ho₁, ho₂, below_congr h]
  simp only [h, Nat.add_right_cancel_iff]

private lemma occurs_read {P : ℕ → Prop} {o s : ℕ} (ho : o = s) (x : ℕ) :
    occurs (read P o s) x ↔ P x := by
  constructor
  · rintro ⟨n, hP, _⟩
    exact hP
  · intro hP
    refine ⟨(below P x).card, hP, by omega⟩

private lemma occurs_mapValues_read {P : ℕ → Prop} {f : ℕ → ℕ} (x : ℕ) :
    occurs (mapValues f (read P 1 1)) x ↔ ∃ y, P y ∧ f y = x := by
  constructor
  · rintro ⟨n, y, ⟨hPy, _⟩, rfl⟩
    exact ⟨y, hPy, rfl⟩
  · rintro ⟨y, hPy, rfl⟩
    exact ⟨(below P y).card, y, ⟨hPy, rfl⟩, rfl⟩

private lemma mapValues_read_eq {P Q : ℕ → Prop} {f : ℕ → ℕ}
    (hmono : ∀ x y, P x → P y → (x < y ↔ f x < f y))
    (hiff : ∀ x, Q x ↔ ∃ y, P y ∧ f y = x) :
    mapValues f (read P 1 1) = read Q 1 1 := by
  have hcard_eq : ∀ y, P y → (below P y).card = (below Q (f y)).card := by
    intro y hPy
    classical
    refine Finset.card_bij (fun z _ => f z) ?_ ?_ ?_
    · intro z hz
      simp only [below, Finset.mem_filter, Finset.mem_range] at hz ⊢
      exact ⟨(hmono z y hz.2 hPy).mp hz.1, (hiff (f z)).mpr ⟨z, hz.2, rfl⟩⟩
    · intro z₁ hz₁ z₂ hz₂ hfz
      simp only [below, Finset.mem_filter, Finset.mem_range] at hz₁ hz₂
      rcases lt_trichotomy z₁ z₂ with h | rfl | h
      · exact absurd hfz ((hmono z₁ z₂ hz₁.2 hz₂.2).mp h).ne
      · rfl
      · exact absurd hfz.symm ((hmono z₂ z₁ hz₂.2 hz₁.2).mp h).ne
    · intro w hw
      simp only [below, Finset.mem_filter, Finset.mem_range] at hw
      obtain ⟨z, hPz, rfl⟩ := (hiff w).mp hw.2
      refine ⟨z, ?_, rfl⟩
      simp only [below, Finset.mem_filter, Finset.mem_range]
      exact ⟨(hmono z y hPz hPy).mpr hw.1, hPz⟩
  funext n x
  apply propext
  constructor
  · rintro ⟨y, ⟨hPy, hn⟩, rfl⟩
    refine ⟨(hiff (f y)).mpr ⟨y, hPy, rfl⟩, ?_⟩
    have := hcard_eq y hPy
    omega
  · rintro ⟨hQx, hn⟩
    obtain ⟨y, hPy, rfl⟩ := (hiff x).mp hQx
    refine ⟨y, ⟨hPy, ?_⟩, rfl⟩
    have := hcard_eq y hPy
    omega

private lemma cubePrimes_of_target {a p : ℕ} (hp : target p) : cubePrimes a p := by
  have ⟨hp5, _, hp3, _, _⟩ := target_props hp
  refine ⟨hp.1, ?_⟩
  have : Fact p.Prime := ⟨hp.1⟩
  by_cases ha : (a : ZMod p) = 0
  · refine ⟨0, by simp [ha]⟩
  · refine ⟨(a : ZMod p) ^ ((2 * p - 1) / 3), ?_⟩
    rw [← pow_mul]
    have h3 : ((2 * p - 1) / 3) * 3 = 2 * p - 1 := by omega
    have h2p : 2 * p - 1 = (p - 1) * 2 + 1 := by omega
    rw [h3, h2p, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]

theorem OMA.solution : type_of% @OMA.S_oeis_a063909.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Eq 1: A = mapValues (fun q => (q+5)/2) (read a145471 1 1)
    symm
    refine mapValues_read_eq ?_ ?_
    · intro x y ⟨_, p₁, hp₁, _⟩ ⟨_, p₂, hp₂, _⟩
      constructor <;> intro h <;> omega
    · intro p
      constructor
      · intro hp
        have ⟨hp5, _, _, _, _⟩ := target_props hp
        refine ⟨2 * p - 5, ⟨hp.2, p, by omega, hp.1⟩, by omega⟩
      · rintro ⟨q, ⟨hq, p', hp', hpp'⟩, rfl⟩
        have hq5 : q + 5 = 2 * p' := hp'.symm
        have hp_eq : (q + 5) / 2 = p' := by omega
        rw [hp_eq]
        have hq2 : 2 ≤ q := hq.two_le
        have hp5 : 5 ≤ p' := by
          by_contra hlt
          have h4 : p' ≤ 4 := by omega
          interval_cases p'
          · omega
          · omega
          · omega
          · omega
          · exact absurd hpp' (by decide)
        have hq_eq : q = 2 * p' - 5 := by omega
        exact ⟨hpp', hq_eq ▸ hq⟩
  · -- Eq 2: A = mapValues (fun k => 6*k+5) (read a145487 1 1)
    symm
    refine mapValues_read_eq ?_ ?_
    · intro x y _ _
      constructor <;> intro h <;> omega
    · intro p
      constructor
      · intro hp
        have ⟨hp5, _, _, hp6, _⟩ := target_props hp
        refine ⟨p / 6, ?_, by omega⟩
        simp only [a145487]
        have h1 : 6 * (p / 6) + 5 = p := by omega
        have h2 : 12 * (p / 6) + 5 = 2 * p - 5 := by omega
        rw [h1, h2]
        exact hp
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        refine ⟨hk1, ?_⟩
        have h2 : 2 * (6 * k + 5) - 5 = 12 * k + 5 := by omega
        rw [h2]
        exact hk2
  · -- Eq 3: A = selectPrimes oddInput
    refine read_congr (fun p => ?_) rfl rfl
    rw [oddInput, occurs_read rfl]
    constructor
    · intro hp
      exact ⟨hp.1, (target_props hp).2.1, hp.2⟩
    · rintro ⟨hp1, _, hp2⟩
      exact ⟨hp1, hp2⟩
  · -- Eq 4: A = selectPrimes (mapValues (· + 2) (read a119681 1 1))
    refine read_congr (fun p => ?_) rfl rfl
    rw [occurs_mapValues_read]
    constructor
    · intro hp
      have ⟨hp5, hp_odd, _, _, _⟩ := target_props hp
      refine ⟨hp.1, p - 2, ⟨by omega, ?_⟩, by omega⟩
      have h2 : 2 * (p - 2) - 1 = 2 * p - 5 := by omega
      rw [h2]
      exact hp.2
    · rintro ⟨hp1, u, ⟨hu1, hu2⟩, rfl⟩
      refine ⟨hp1, ?_⟩
      have h2 : 2 * (u + 2) - 5 = 2 * u - 1 := by omega
      rw [h2]
      exact hu2
  · -- Eq 5: A = selectPrimes (mapValues (2 * · + 3) (read a005098 1 1))
    refine read_congr (fun p => ?_) rfl rfl
    rw [occurs_mapValues_read]
    constructor
    · intro hp
      have ⟨hp5, hp_odd, _, _, _⟩ := target_props hp
      refine ⟨hp.1, (p - 3) / 2, ?_, by omega⟩
      simp only [a005098]
      have h2 : 4 * ((p - 3) / 2) + 1 = 2 * p - 5 := by omega
      rw [h2]
      exact hp.2
    · rintro ⟨hp1, k, hk, rfl⟩
      refine ⟨hp1, ?_⟩
      have h2 : 2 * (2 * k + 3) - 5 = 4 * k + 1 := by omega
      rw [h2]
      exact hk
  · -- Eq 6: A = selectPrimes (mapValues (fun q => (q+5)/2) (read a002144 1 1))
    refine read_congr (fun p => ?_) rfl rfl
    rw [occurs_mapValues_read]
    constructor
    · intro hp
      have ⟨hp5, hp_odd, _, _, _⟩ := target_props hp
      refine ⟨hp.1, 2 * p - 5, ⟨hp.2, by omega⟩, by omega⟩
    · rintro ⟨hp1, q, ⟨hq1, hq4⟩, rfl⟩
      refine ⟨hp1, ?_⟩
      have h2 : 2 * ((q + 5) / 2) - 5 = q := by omega
      rw [h2]
      exact hq1
  · -- Eq 7: A = intersect oddInput (read a042988 0 0)
    refine read_congr (fun p => ?_) rfl rfl
    rw [oddInput, occurs_read rfl, occurs_read rfl]
    constructor
    · intro hp
      have ⟨_, hp_odd, _, _, hp7⟩ := target_props hp
      exact ⟨⟨hp_odd, hp.2⟩, ⟨hp.1, hp7⟩⟩
    · rintro ⟨⟨_, hp2⟩, ⟨hp1, _⟩⟩
      exact ⟨hp1, hp2⟩
  · -- Eq 8: A = intersect (read a003627 1 1) oddInput
    refine read_congr (fun p => ?_) rfl rfl
    rw [oddInput, occurs_read rfl, occurs_read rfl]
    constructor
    · intro hp
      have ⟨_, hp_odd, hp3, _, _⟩ := target_props hp
      exact ⟨⟨hp.1, hp3⟩, ⟨hp_odd, hp.2⟩⟩
    · rintro ⟨⟨hp1, _⟩, ⟨_, hp2⟩⟩
      exact ⟨hp1, hp2⟩
  · -- Eq 9: A = intersect (read a007528 1 1) oddInput
    refine read_congr (fun p => ?_) rfl rfl
    rw [oddInput, occurs_read rfl, occurs_read rfl]
    constructor
    · intro hp
      have ⟨_, hp_odd, _, hp6, _⟩ := target_props hp
      exact ⟨⟨hp.1, hp6⟩, ⟨hp_odd, hp.2⟩⟩
    · rintro ⟨⟨hp1, _⟩, ⟨_, hp2⟩⟩
      exact ⟨hp1, hp2⟩
  · -- Eq 10: ∀ a ∈ parameters, A = intersect (read (cubePrimes a) 1 1) oddInput
    intro a _
    refine read_congr (fun p => ?_) rfl rfl
    rw [oddInput, occurs_read rfl, occurs_read rfl]
    constructor
    · intro hp
      exact ⟨cubePrimes_of_target hp, (target_props hp).2.1, hp.2⟩
    · rintro ⟨⟨hp1, _⟩, ⟨_, hp2⟩⟩
      exact ⟨hp1, hp2⟩
