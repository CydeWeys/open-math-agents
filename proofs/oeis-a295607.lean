import OMAStatements.S_oeis_a295607
import Mathlib

open OMA.S_oeis_a295607

private def coverPairs : List (ℕ × ℕ) :=
  [(5, 4), (7, 3), (9, 6), (13, 12), (17, 8), (19, 18), (37, 36), (73, 9), (109, 36), (241, 24),
    (433, 72)]

private lemma coverPairs_props :
    ∀ p ∈ coverPairs,
      1 < p.1 ∧ p.2 ∣ 72 ∧ stride % p.1 = 0 ∧ (2 ^ p.2) % p.1 = 1 ∧
      ∀ t ∈ List.range p.2, t ≠ 0 → (2 ^ t) % p.1 ≠ 1 := by
  decide

private lemma coverPairs_cover :
    ∀ r ∈ List.range' 3 72,
      ∃ p ∈ coverPairs, (2 ^ r + start) % p.1 = 0 ∧ (2 ^ r + start - 1) % p.2 ≠ 0 := by
  decide

private lemma pow_two_mod_72 {k : ℕ} (hk : 3 ≤ k) :
    2 ^ k ≡ 2 ^ ((k - 3) % 72 + 3) [MOD 72] := by
  let q := (k - 3) / 72
  let r := (k - 3) % 72 + 3
  have hkr : k = 72 * q + r := by
    dsimp [q, r]
    omega
  have hr3 : 3 ≤ r := by dsimp [r]; omega
  rw [hkr, pow_add, pow_mul]
  have h72 : (2 ^ 72) ^ q ≡ 1 [MOD 9] := by
    simpa using (show 2 ^ 72 ≡ 1 [MOD 9] by decide).pow q
  have h9 : 9 ∣ 2 ^ r * (2 ^ 72) ^ q - 2 ^ r := by
    have hmul : 2 ^ r * (2 ^ 72) ^ q ≡ 2 ^ r * 1 [MOD 9] := Nat.ModEq.mul_left (2 ^ r) h72
    rw [mul_one] at hmul
    exact (Nat.modEq_iff_dvd' (by
      calc 2 ^ r = 2 ^ r * 1 := (mul_one _).symm
      _ ≤ 2 ^ r * (2 ^ 72) ^ q := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by decide)))).1 hmul.symm
  have h8 : 8 ∣ 2 ^ r * (2 ^ 72) ^ q - 2 ^ r := by
    have hpow : 8 ∣ 2 ^ r := by
      rw [show r = 3 + (r - 3) by omega, pow_add]
      exact dvd_mul_right 8 _
    rw [← Nat.mul_sub_one]
    exact dvd_mul_of_dvd_left hpow _
  have h72_dvd : 72 ∣ 2 ^ r * (2 ^ 72) ^ q - 2 ^ r :=
    (show Nat.Coprime 8 9 by decide).mul_dvd_of_dvd_of_dvd h8 h9
  have hle : 2 ^ r ≤ 2 ^ r * (2 ^ 72) ^ q :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  rw [mul_comm]
  rw [show (72 * q + r - 3) % 72 + 3 = r by dsimp [r]; omega]
  exact ((Nat.modEq_iff_dvd' hle).2 h72_dvd).symm

private lemma main_prog (i : ℕ) :
    Odd (start + stride * i) ∧
      ∀ n : ℕ, BaseTwoPseudoprime n → offset n ≠ start + stride * i := by
  refine ⟨?_, ?_⟩
  · have hstart : Odd start := by decide
    have hstride : Even stride := by decide
    exact hstart.add_even (hstride.mul_right i)
  · intro n ⟨hn1, _, hfermat⟩ hoff
    let k := Nat.log 2 n
    have hkn_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hn_eq : n = 2 ^ k + (start + stride * i) := by
      have : offset n = n - 2 ^ k := rfl
      omega
    have hk_ge3 : 3 ≤ k := by
      have hpow : 8 < 2 ^ k := by
        have hstart_gt : 8 < start := by decide
        have : start + stride * i < 2 ^ k := by
          rw [pow_succ, mul_two] at hn_lt
          omega
        omega
      by_contra hlt
      have hk2 : k ≤ 2 := by omega
      have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hk2
      omega
    let q := (k - 3) / 72
    let r := (k - 3) % 72 + 3
    have hkr : k = 72 * q + r := by dsimp [q, r]; omega
    have hr_mem : r ∈ List.range' 3 72 := by
      rw [List.mem_range']
      exact ⟨(k - 3) % 72, Nat.mod_lt _ (by decide), by simp [r, Nat.add_comm]⟩
    obtain ⟨⟨m, o⟩, hp_mem, hm_div, ho_ndiv⟩ := coverPairs_cover r hr_mem
    obtain ⟨hm1, ho72, hstride_m, h2o_m, hord_min⟩ := coverPairs_props ⟨m, o⟩ hp_mem
    have h2o_mod : 2 ^ o ≡ 1 [MOD m] := by
      rw [Nat.ModEq, h2o_m, Nat.mod_eq_of_lt hm1]
    have h2k_m : 2 ^ k ≡ 2 ^ r [MOD m] := by
      obtain ⟨t, ht⟩ := ho72
      rw [hkr, ht, mul_assoc, pow_add, pow_mul]
      have hpow : (2 ^ o) ^ (t * q) ≡ 1 [MOD m] := by
        simpa using h2o_mod.pow (t * q)
      simpa using hpow.mul_right (2 ^ r)
    have hstride_mod_m : stride ≡ 0 [MOD m] := by
      rw [Nat.ModEq, hstride_m, Nat.zero_mod]
    have hn_mod_m : n ≡ 2 ^ r + start [MOD m] := by
      rw [hn_eq]
      have hsi : start + stride * i ≡ start [MOD m] := by
        simpa using (hstride_mod_m.mul_right i).add_left start
      exact h2k_m.add hsi
    have hm_dvd_n : m ∣ n := by
      rw [Nat.dvd_iff_mod_eq_zero]
      exact Eq.trans hn_mod_m hm_div
    have hfermat_m : 2 ^ (n - 1) ≡ 1 [MOD m] := hfermat.of_dvd hm_dvd_n
    have ho_pos : 0 < o := Nat.pos_of_dvd_of_pos ho72 (by decide)
    have h2k_72 : 2 ^ k ≡ 2 ^ r [MOD 72] := pow_two_mod_72 hk_ge3
    have hstride_72 : stride ≡ 0 [MOD 72] := by decide
    have hn1_72 : n - 1 ≡ 2 ^ r + start - 1 [MOD 72] := by
      have hstart_ge1 : 1 ≤ start := by decide
      have hpow_r : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
      have hpow_k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have h1 : n - 1 = 2 ^ k + (start - 1) + stride * i := by omega
      have h2 : 2 ^ r + start - 1 = 2 ^ r + (start - 1) := by omega
      rw [h1, h2]
      have hsi : stride * i ≡ 0 [MOD 72] := by simpa using hstride_72.mul_right i
      simpa using (h2k_72.add_right (start - 1)).add hsi
    have hn1_o : n - 1 ≡ 2 ^ r + start - 1 [MOD o] := hn1_72.of_dvd ho72
    let t := (n - 1) % o
    have ht_lt : t < o := Nat.mod_lt _ ho_pos
    have ht_ne : t ≠ 0 := by
      have : t = (2 ^ r + start - 1) % o := hn1_o
      rw [this]
      exact ho_ndiv
    have h2t_mod : 2 ^ t ≡ 1 [MOD m] := by
      have hdiv : n - 1 = o * ((n - 1) / o) + t := (Nat.div_add_mod (n - 1) o).symm
      rw [hdiv, pow_add, pow_mul] at hfermat_m
      have hpow : (2 ^ o) ^ ((n - 1) / o) ≡ 1 [MOD m] := by
        simpa using h2o_mod.pow ((n - 1) / o)
      have hmul : (2 ^ o) ^ ((n - 1) / o) * 2 ^ t ≡ 1 * 2 ^ t [MOD m] := hpow.mul_right (2 ^ t)
      rw [one_mul] at hmul
      exact hmul.symm.trans hfermat_m
    have h2t_eq1 : (2 ^ t) % m = 1 := by
      change (2 ^ t) % m = 1 % m at h2t_mod
      rwa [Nat.mod_eq_of_lt hm1] at h2t_mod
    exact hord_min t (List.mem_range.2 ht_lt) ht_ne h2t_eq1

theorem OMA.solution : type_of% @OMA.S_oeis_a295607.main := by
  refine ⟨main_prog, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun i : ℕ => start + stride * i) ?_ ?_
  · intro i j hij
    have hstride : 0 < stride := by decide
    nlinarith
  · intro i
    have hstart : 0 < start := by decide
    refine ⟨by omega, (main_prog i).1, (main_prog i).2⟩
