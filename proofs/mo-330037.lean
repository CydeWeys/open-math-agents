import OMAStatements.S_mo_330037

open OMA.S_mo_330037

private lemma two_pow_three_pow_spec :
    ∀ k : ℕ, ∃ c : ℤ, ¬ ((3 : ℤ) ∣ c) ∧
      ((3 : ℤ) ^ (k + 2)) ∣ ((2 : ℤ) ^ (2 * 3 ^ k) - (1 + c * (3 : ℤ) ^ (k + 1)))
  | 0 => ⟨1, by decide, ⟨0, by norm_num⟩⟩
  | k + 1 => by
    obtain ⟨c, hc, q, hq⟩ := two_pow_three_pow_spec k
    have hpow : (2 : ℤ) ^ (2 * 3 ^ k) = 1 + (c + 3 * q) * (3 : ℤ) ^ (k + 1) := by
      linear_combination hq
    refine ⟨c + 3 * q, fun hd => hc (by omega), ?_⟩
    have hexp : (2 : ℤ) ^ (2 * 3 ^ (k + 1)) = ((2 : ℤ) ^ (2 * 3 ^ k)) ^ 3 := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hexp, hpow]
    refine ⟨(c + 3 * q) ^ 2 * (3 : ℤ) ^ k + (c + 3 * q) ^ 3 * (3 : ℤ) ^ (2 * k), ?_⟩
    ring

private lemma zmod3_two_pow_odd : ∀ k : ℕ, (2 : ZMod 3) ^ (3 ^ k) = 2
  | 0 => by decide
  | k + 1 => by
    rw [pow_succ, pow_mul, zmod3_two_pow_odd k]
    decide

private lemma unitResidue_two_generates (u : (PadicInt 3)ˣ)
    (hu : (u : PadicInt 3) = (2 : PadicInt 3)) :
    ∀ n : ℕ, 0 < n → Subgroup.zpowers (unitResidue 3 n u) = ⊤ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set a := unitResidue 3 (k + 1) u
  have ha_val : (a : ZMod (3 ^ (k + 1))) = (2 : ZMod (3 ^ (k + 1))) := by
    change PadicInt.toZModPow (k + 1) (u : PadicInt 3) = _
    rw [hu, map_ofNat]
  have ha_pow_iff : ∀ m : ℕ, a ^ m = 1 ↔ ((3 : ℤ) ^ (k + 1)) ∣ ((2 : ℤ) ^ m - 1) := by
    intro m
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, ha_val]
    have h2c : (2 : ZMod (3 ^ (k + 1))) ^ m = (((2 : ℤ) ^ m : ℤ) : ZMod (3 ^ (k + 1))) := by
      push_cast; rfl
    have h1c : (1 : ZMod (3 ^ (k + 1))) = ((1 : ℤ) : ZMod (3 ^ (k + 1))) := by norm_cast
    rw [h2c, h1c, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd, dvd_sub_comm]
    norm_cast
  have hord_dvd : orderOf a ∣ 2 * 3 ^ k := by
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [ha_pow_iff]
    obtain ⟨c, -, q, hq⟩ := two_pow_three_pow_spec k
    refine ⟨c + 3 * q, ?_⟩
    linear_combination hq
  have hnot_odd : ¬ (a ^ (3 ^ k) = 1) := by
    intro h
    have h1 : (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero k)) (ZMod 3))
        (a ^ (3 ^ k) : (ZMod (3 ^ (k + 1)))ˣ) = 1 := by
      rw [h, Units.val_one, map_one]
    rw [Units.val_pow_eq_pow_val, map_pow, ha_val, map_ofNat, zmod3_two_pow_odd] at h1
    have hval := congrArg ZMod.val h1
    change ZMod.val ((2 : ℕ) : ZMod 3) = ZMod.val (1 : ZMod 3) at hval
    rw [ZMod.val_natCast, ZMod.val_one] at hval
    norm_num at hval
  have hord_eq : orderOf a = 2 * 3 ^ k := by
    by_contra hne
    have hlt : orderOf a < 2 * 3 ^ k := lt_of_le_of_ne (Nat.le_of_dvd (by positivity) hord_dvd) hne
    by_cases h2 : 2 ∣ orderOf a
    · obtain ⟨m, hm⟩ := h2
      have hm_dvd : m ∣ 3 ^ k := by
        rw [hm] at hord_dvd
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hord_dvd
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).1 hm_dvd
      have hj_lt : j < k := by
        by_contra hj_ge
        have : j = k := by omega
        subst this
        omega
      have hk_pos : 1 ≤ k := by omega
      have hdiv : orderOf a ∣ 2 * 3 ^ (k - 1) := by
        rw [hm]
        exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (by omega))
      have hpow1 : a ^ (2 * 3 ^ (k - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.1 hdiv
      rw [ha_pow_iff] at hpow1
      obtain ⟨c, hc, q, hq⟩ := two_pow_three_pow_spec (k - 1)
      have hsub : k - 1 + 1 = k := by omega
      have hsub2 : k - 1 + 2 = k + 1 := by omega
      rw [hsub, hsub2] at hq
      obtain ⟨r, hr⟩ := hpow1
      have h3c : (3 : ℤ) ∣ c := by
        refine ⟨r - q, ?_⟩
        have hmul : c * (3 : ℤ) ^ k = (3 * (r - q)) * (3 : ℤ) ^ k := by
          rw [pow_succ'] at hq hr
          linear_combination hr - hq
        have h3k_ne : (3 : ℤ) ^ k ≠ 0 := by positivity
        exact mul_right_cancel₀ h3k_ne hmul
      exact hc h3c
    · have hcop : Nat.Coprime (orderOf a) 2 :=
        Nat.coprime_comm.1 ((by decide : Nat.Prime 2).coprime_iff_not_dvd.2 h2)
      have hdvd : orderOf a ∣ 3 ^ k := hcop.dvd_of_dvd_mul_left hord_dvd
      exact hnot_odd (orderOf_dvd_iff_pow_eq_one.1 hdvd)
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, hord_eq, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow (by decide : Nat.Prime 3) hn]
  simp [mul_comm]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330037.main) := by
  intro hmain
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2u : IsUnit (2 : PadicInt 3) :=
    PadicInt.isUnit_iff.2 (PadicInt.norm_intCast_eq_one_iff.2 (by decide))
  set u : (PadicInt 3)ˣ := h2u.unit
  have hu : (u : PadicInt 3) = (2 : PadicInt 3) := rfl
  rcases hmain 3 2 u hu (unitResidue_two_generates u hu) with hunit | hunit
  · let proj : CompletedGroupAlgebra 3 →+* Layer 3 1 :=
      { toFun := fun f => f.1 1
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let eval : Layer 3 1 →+* ZMod 3 :=
      MonoidAlgebra.liftNCRingHom (PadicInt.toZModPow 1)
        (Units.coeHom (ZMod 3)) (fun _ _ => Commute.all _ _)
    have h0 : eval (proj ((2 : CompletedGroupAlgebra 3) - sigma 3 u)) = 0 := by
      simp only [map_sub, map_ofNat]
      have hs : eval (proj (sigma 3 u)) = (2 : ZMod 3) := by
        change eval (MonoidAlgebra.single (unitResidue 3 1 u) 1) = (2 : ZMod 3)
        rw [MonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
        change PadicInt.toZModPow 1 (u : PadicInt 3) = (2 : ZMod 3)
        rw [hu, map_ofNat]
      rw [hs, sub_self]
    have hu0 : IsUnit (0 : ZMod 3) := by
      rw [← h0]
      exact (hunit.map proj).map eval
    exact not_isUnit_zero hu0
  · let proj : CompletedGroupAlgebra 3 →+* Layer 3 1 :=
      { toFun := fun f => f.1 1
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let aug : Layer 3 1 →+* ZMod 3 :=
      MonoidAlgebra.liftNCRingHom (PadicInt.toZModPow 1) 1 (fun _ _ => Commute.all _ _)
    have h0 : aug (proj (1 - sigma 3 u)) = 0 := by
      simp only [map_sub, map_one]
      have hs : aug (proj (sigma 3 u)) = 1 := by
        change aug (MonoidAlgebra.single (unitResidue 3 1 u) 1) = 1
        rw [MonoidAlgebra.liftNCRingHom_single, map_one, MonoidHom.one_apply, mul_one]
      rw [hs, sub_self]
    have hu0 : IsUnit (0 : ZMod 3) := by
      rw [← h0]
      exact (hunit.map proj).map aug
    exact not_isUnit_zero hu0
