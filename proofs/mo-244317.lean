import OMAStatements.S_mo_244317

theorem OMA.solution : type_of% @OMA.S_mo_244317.main := by
  intro p y hp hp8 hr a ha
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hprime : ∀ q : ℕ, q.Prime → q < y → IsSquare ((q : ℕ) : ZMod p) := by
    intro q hq hqy
    by_cases hq2 : q = 2
    · subst hq2
      simpa using (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inl hp8)
    · haveI : Fact q.Prime := ⟨hq⟩
      have hpq : p % q = 1 := hr q hq hq2 hqy
      have hsq : IsSquare (p : ZMod q) := by
        rw [← ZMod.natCast_mod, hpq, Nat.cast_one]
        exact IsSquare.one
      exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hq2).mpr hsq
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rcases lt_trichotomy a 1 with ha0 | rfl | ha1
    · obtain rfl : a = 0 := by omega
      exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · have hq : a.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd : a.minFac ∣ a := Nat.minFac_dvd a
      have hle : a.minFac ≤ a := Nat.minFac_le (by omega)
      have hdiv_lt : a / a.minFac < a := Nat.div_lt_self (by omega) hq.one_lt
      have h1 : IsSquare ((a.minFac : ℕ) : ZMod p) := hprime a.minFac hq (lt_of_le_of_lt hle ha)
      have h2 : IsSquare ((a / a.minFac : ℕ) : ZMod p) := ih (a / a.minFac) hdiv_lt (lt_trans hdiv_lt ha)
      have heq : a = a.minFac * (a / a.minFac) := (Nat.mul_div_cancel' hdvd).symm
      rw [heq, Nat.cast_mul]
      exact h1.mul h2
