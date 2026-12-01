import OMAStatements.S_mo_511838

namespace OMA.S_mo_511838.Proof

private lemma sumOf_12 (c : ℕ → ℕ) :
    (27720 : ℚ) * sumOf c 12 =
      ((3960 * c 7 + 7 * (1980 * c 2 + 1320 * c 3 + 990 * c 4 + 792 * c 5 + 660 * c 6 +
        495 * c 8 + 440 * c 9 + 396 * c 10 + 360 * c 11 + 330 * c 12) : ℕ) : ℚ) := by
  dsimp [sumOf]
  have hIcc : Finset.Icc 2 12 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [hIcc]
  simp
  ring

private lemma mod_lb (a m M c q r : ℕ) (hm : 0 < m) (hM : M = a * c + m * q)
    (hmod : ∀ x < m, (a * x) % m = M % m → r ≤ x) : r ≤ c := by
  have hc : (a * (c % m)) % m = M % m := by
    rw [hM, Nat.add_mul_mod_self_left, Nat.mul_mod, Nat.mod_mod_of_dvd _ (dvd_refl m), ← Nat.mul_mod]
  exact le_trans (hmod (c % m) (Nat.mod_lt c hm) hc) (Nat.mod_le c m)

private lemma no_bad_M (c7 c5 c8 c9 c10 c11 M q11 q5 q3 : ℕ)
    (hlt : 3960 * c7 + 7 * M < 27720)
    (hgt : 27713 < 3960 * c7 + 7 * M)
    (hq11 : M = 360 * c11 + 11 * q11)
    (hq5 : M = 792 * c5 + 396 * c10 + 5 * q5)
    (hq3 : M = 440 * c9 + 3 * q3)
    (hlb : 360 * c11 + 495 * c8 + 792 * c5 + 396 * c10 + 440 * c9 ≤ M) : False := by
  have hc7 : c7 ≤ 6 := by clear hq11 hq5 hq3 hlb; omega
  have hq5' : M = 396 * (2 * c5 + c10) + 5 * q5 := by linarith
  interval_cases c7
  · omega
  · have hM : M = 3394 := by clear hq11 hq5 hq5' hq3 hlb; omega
    subst hM
    have h1 := mod_lb 360 11 3394 c11 q11 9 (by decide) hq11 (by decide)
    have h2 := mod_lb 396 5 3394 (2 * c5 + c10) q5 4 (by decide) hq5' (by decide)
    have h3 := mod_lb 440 3 3394 c9 q3 2 (by decide) hq3 (by decide)
    omega
  · have hM : M = 2828 := by clear hq11 hq5 hq5' hq3 hlb; omega
    subst hM
    have h1 := mod_lb 360 11 2828 c11 q11 7 (by decide) hq11 (by decide)
    have h2 := mod_lb 396 5 2828 (2 * c5 + c10) q5 3 (by decide) hq5' (by decide)
    have h3 := mod_lb 440 3 2828 c9 q3 1 (by decide) hq3 (by decide)
    omega
  · have hM : M = 2262 := by clear hq11 hq5 hq5' hq3 hlb; omega
    subst hM
    have h1 := mod_lb 360 11 2262 c11 q11 5 (by decide) hq11 (by decide)
    have h2 := mod_lb 396 5 2262 (2 * c5 + c10) q5 2 (by decide) hq5' (by decide)
    omega
  · have hM : M = 1697 := by clear hq11 hq5 hq5' hq3 hlb; omega
    subst hM
    have h1 := mod_lb 360 11 1697 c11 q11 10 (by decide) hq11 (by decide)
    omega
  · have hM : M = 1131 := by clear hq11 hq5 hq5' hq3 hlb; omega
    subst hM
    have h1 := mod_lb 360 11 1131 c11 q11 8 (by decide) hq11 (by decide)
    omega
  · have hM : M = 565 := by clear hq11 hq5 hq5' hq3 hlb; omega
    subst hM
    have h1 := mod_lb 360 11 565 c11 q11 6 (by decide) hq11 (by decide)
    omega

lemma solve :
    sumOf best 12 = 3959 / 3960 ∧
      ∀ c : ℕ → ℕ, sumOf c 12 < 1 → sumOf c 12 ≤ 3959 / 3960 := by
  constructor
  · have h := sumOf_12 best
    have hbest :
        3960 * best 7 + 7 * (1980 * best 2 + 1320 * best 3 + 990 * best 4 + 792 * best 5 +
        660 * best 6 + 495 * best 8 + 440 * best 9 + 396 * best 10 + 360 * best 11 +
        330 * best 12) = 27713 := by
      decide
    rw [hbest] at h
    norm_num at h
    linarith
  · intro c hc
    have h := sumOf_12 c
    set M : ℕ :=
      1980 * c 2 + 1320 * c 3 + 990 * c 4 + 792 * c 5 + 660 * c 6 +
      495 * c 8 + 440 * c 9 + 396 * c 10 + 360 * c 11 + 330 * c 12
    have hlt : 3960 * c 7 + 7 * M < 27720 := by
      have h1 : (27720 : ℚ) * sumOf c 12 < 27720 := by linarith
      rw [h] at h1
      exact_mod_cast h1
    suffices hle : 3960 * c 7 + 7 * M ≤ 27713 by
      have hleQ : ((3960 * c 7 + 7 * M : ℕ) : ℚ) ≤ 27713 := by exact_mod_cast hle
      rw [← h] at hleQ
      linarith
    by_contra hgt
    have hgt' : 27713 < 3960 * c 7 + 7 * M := Nat.lt_of_not_le hgt
    exact no_bad_M (c 7) (c 5) (c 8) (c 9) (c 10) (c 11) M
      (180 * c 2 + 120 * c 3 + 90 * c 4 + 72 * c 5 + 60 * c 6 + 45 * c 8 + 40 * c 9 + 36 * c 10 + 30 * c 12)
      (396 * c 2 + 264 * c 3 + 198 * c 4 + 132 * c 6 + 99 * c 8 + 88 * c 9 + 72 * c 11 + 66 * c 12)
      (660 * c 2 + 440 * c 3 + 330 * c 4 + 264 * c 5 + 220 * c 6 + 165 * c 8 + 132 * c 10 + 120 * c 11 + 110 * c 12)
      hlt hgt'
      (by dsimp [M]; omega)
      (by dsimp [M]; omega)
      (by dsimp [M]; omega)
      (by dsimp [M]; omega)

end OMA.S_mo_511838.Proof

theorem OMA.solution : type_of% @OMA.S_mo_511838.main :=
  OMA.S_mo_511838.Proof.solve
