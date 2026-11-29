import OMAStatements.S_oeis_a373738
import Mathlib.Tactic

namespace OMA.Proof_oeis_a373738

open OMA.S_oeis_a373738

private lemma sum_range_succ_id (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_succ_sq (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (i : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_linear_lb (X : ℕ) (v : ℝ) (hv0 : (X : ℝ) ≤ v) (hv1 : v ≤ (X : ℝ) + 1) :
    (v ^ 2 + v) / 2 ≤ ∑ x ∈ Finset.range (X + 1), (v - (x : ℝ)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_range_succ_id]
  set e : ℝ := v - (X : ℝ)
  have hv_eq : v = (X : ℝ) + e := by simp [e]
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 1 := by linarith
  rw [hv_eq]
  push_cast
  have hid : ((X : ℝ) + 1) * ((X : ℝ) + e) - (X : ℝ) * ((X : ℝ) + 1) / 2 -
      (((X : ℝ) + e) ^ 2 + ((X : ℝ) + e)) / 2 = e * (1 - e) / 2 := by ring
  linarith [mul_nonneg he0 (sub_nonneg.mpr he1)]

private lemma sum_sq_lb (X : ℕ) (v : ℝ) (hv0 : (X : ℝ) ≤ v) (hv1 : v ≤ (X : ℝ) + 1) :
    v ^ 3 / 3 + v ^ 2 / 2 - v / 12 ≤ ∑ x ∈ Finset.range (X + 1), (v - (x : ℝ)) ^ 2 := by
  have hsq : ∀ x : ℕ, (v - (x : ℝ)) ^ 2 = v ^ 2 - 2 * v * (x : ℝ) + (x : ℝ) ^ 2 := fun x => by ring
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sum_range_succ_id, sum_range_succ_sq]
  set e : ℝ := v - (X : ℝ)
  have hv_eq : v = (X : ℝ) + e := by simp [e]
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 1 := by linarith
  have hX0 : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  rw [hv_eq]
  push_cast
  have hid : 12 * (((X : ℝ) + 1) * ((X : ℝ) + e) ^ 2 -
        2 * ((X : ℝ) + e) * ((X : ℝ) * ((X : ℝ) + 1) / 2) +
        (X : ℝ) * ((X : ℝ) + 1) * (2 * (X : ℝ) + 1) / 6 -
        (((X : ℝ) + e) ^ 3 / 3 + ((X : ℝ) + e) ^ 2 / 2 - ((X : ℝ) + e) / 12)) =
      3 * (X : ℝ) + e + 2 * e ^ 2 * (3 - 2 * e) := by ring
  have hpos : 0 ≤ 3 * (X : ℝ) + e + 2 * e ^ 2 * (3 - 2 * e) := by
    have h32 : 0 ≤ 3 - 2 * e := by linarith
    positivity
  linarith

private lemma smoothCount_two_eq (d : ℕ) (hd : 1 ≤ d) :
    smoothCount [2] d = Nat.log 2 d + 1 := by
  dsimp [smoothCount]
  have h1 : ∀ z ∈ Finset.range (Nat.log 2 d + 1),
      (if d / 2 ^ z = 0 then 0 else 1) = 1 := by
    intro z hz
    rw [Finset.mem_range] at hz
    have hpow_le : 2 ^ z ≤ d :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.lt_succ_iff.mp hz))
        (Nat.pow_log_le_self 2 (by omega))
    have hdiv_pos : 0 < d / 2 ^ z := Nat.div_pos hpow_le (by positivity)
    rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma disproof_proof : ¬ (∀ ps : List ℕ, ps.Nodup → (∀ p ∈ ps, Nat.Prime p) → 2 ≤ ps.length →
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → k.primeFactors = ps.toFinset →
      (smoothCount ps k : ℤ) = ⌊volume ps k⌋) := by
  intro hmain
  have hnodup : ([5, 3, 2] : List ℕ).Nodup := by decide
  have hprime : ∀ p ∈ ([5, 3, 2] : List ℕ), Nat.Prime p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hlen : 2 ≤ ([5, 3, 2] : List ℕ).length := by decide
  obtain ⟨N, hN⟩ := hmain [5, 3, 2] hnodup hprime hlen
  let m : ℕ := max N 30
  have hm30 : 30 ≤ m := le_max_right N 30
  have hmN : N ≤ m := le_max_left N 30
  let k : ℕ := 30 ^ m
  have hk_ge : N ≤ k := by
    have hpow : m < 30 ^ m := Nat.lt_pow_self (by decide : 1 < 30)
    omega
  have hk_pf : k.primeFactors = ([5, 3, 2] : List ℕ).toFinset := by
    dsimp [k]
    rw [Nat.primeFactors_pow 30 (by omega)]
    have h30 : (30 : ℕ) = 5 * (3 * 2) := by norm_num
    rw [h30, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide)]
    rw [(by norm_num : Nat.Prime 5).primeFactors,
      (by norm_num : Nat.Prime 3).primeFactors,
      (by norm_num : Nat.Prime 2).primeFactors]
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert]
    tauto
  have heq : (smoothCount [5, 3, 2] k : ℤ) = ⌊volume [5, 3, 2] k⌋ := hN k hk_ge hk_pf
  have hle_vol : (smoothCount [5, 3, 2] k : ℝ) ≤ volume [5, 3, 2] k := by
    have h1 : ((⌊volume [5, 3, 2] k⌋ : ℤ) : ℝ) ≤ volume [5, 3, 2] k := Int.floor_le _
    exact_mod_cast (heq ▸ h1)
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  set l2 : ℝ := Real.log 2
  set l3 : ℝ := Real.log 3
  set l5 : ℝ := Real.log 5
  set L : ℝ := Real.log (k : ℝ)
  have hl2_pos : 0 < l2 := Real.log_pos (by norm_num)
  have hl3_pos : 0 < l3 := Real.log_pos (by norm_num)
  have hl5_pos : 0 < l5 := Real.log_pos (by norm_num)
  have hl2_lt_l3 : l2 < l3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hl3_lt_l5 : l3 < l5 := Real.log_lt_log (by norm_num) (by norm_num)
  have hL_eq : L = (m : ℝ) * (l2 + l3 + l5) := by
    dsimp [L, k]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    have h30 : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [h30, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hL_ge : 30 * l5 ≤ L := by
    rw [hL_eq]
    have hm_real : (30 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm30
    nlinarith
  have hsc_expand : (smoothCount [5, 3, 2] k : ℝ) =
      ∑ x ∈ Finset.range (Nat.log 5 k + 1),
        ∑ y ∈ Finset.range (Nat.log 3 (k / 5 ^ x) + 1),
          ((Nat.log 2 (k / (5 ^ x * 3 ^ y)) + 1 : ℕ) : ℝ) := by
    change ((∑ x ∈ Finset.range (Nat.log 5 k + 1),
      ∑ y ∈ Finset.range (Nat.log 3 (k / 5 ^ x) + 1),
        smoothCount [2] (k / 5 ^ x / 3 ^ y) : ℕ) : ℝ) = _
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_range] at hx hy
    have h5le : 5 ^ x ≤ k :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.lt_succ_iff.mp hx))
        (Nat.pow_log_le_self 5 hk_pos.ne')
    have hk5_pos : 0 < k / 5 ^ x := Nat.div_pos h5le (by positivity)
    have h3le : 3 ^ y ≤ k / 5 ^ x :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.lt_succ_iff.mp hy))
        (Nat.pow_log_le_self 3 hk5_pos.ne')
    have h53le : 5 ^ x * 3 ^ y ≤ k := by
      have h1 : 3 ^ y * 5 ^ x ≤ (k / 5 ^ x) * 5 ^ x := Nat.mul_le_mul_right _ h3le
      have h2 : (k / 5 ^ x) * 5 ^ x ≤ k := Nat.div_mul_le_self k (5 ^ x)
      linarith [mul_comm (5 ^ x) (3 ^ y)]
    rw [Nat.div_div_eq_div_mul, smoothCount_two_eq _ (Nat.div_pos h53le (by positivity))]
  have hterm_gt : ∀ x ∈ Finset.range (Nat.log 5 k + 1),
      ∀ y ∈ Finset.range (Nat.log 3 (k / 5 ^ x) + 1),
        (L - (x : ℝ) * l5 - (y : ℝ) * l3) / l2 <
          ((Nat.log 2 (k / (5 ^ x * 3 ^ y)) + 1 : ℕ) : ℝ) := by
    intro x _ y _
    have hlt_pow : k < (5 ^ x * 3 ^ y) * 2 ^ (Nat.log 2 (k / (5 ^ x * 3 ^ y)) + 1) := by
      rw [mul_comm, ← Nat.div_lt_iff_lt_mul (by positivity : 0 < 5 ^ x * 3 ^ y)]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
    have hlt_real : (k : ℝ) < ((5 : ℝ) ^ x * (3 : ℝ) ^ y) *
        (2 : ℝ) ^ (Nat.log 2 (k / (5 ^ x * 3 ^ y)) + 1) := by
      exact_mod_cast hlt_pow
    have hlog := Real.log_lt_log hk_real_pos hlt_real
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    rw [div_lt_iff₀ hl2_pos]
    push_cast at hlog ⊢
    linarith
  have hinner_lb : ∀ x ∈ Finset.range (Nat.log 5 k + 1),
      (L - (x : ℝ) * l5) ^ 2 / (2 * l2 * l3) + (L - (x : ℝ) * l5) / (2 * l2) ≤
        ∑ y ∈ Finset.range (Nat.log 3 (k / 5 ^ x) + 1),
          ((Nat.log 2 (k / (5 ^ x * 3 ^ y)) + 1 : ℕ) : ℝ) := by
    intro x hx
    have hx_mem : x ∈ Finset.range (Nat.log 5 k + 1) := hx
    rw [Finset.mem_range] at hx
    have h5le : 5 ^ x ≤ k :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.lt_succ_iff.mp hx))
        (Nat.pow_log_le_self 5 hk_pos.ne')
    have hk5_pos : 0 < k / 5 ^ x := Nat.div_pos h5le (by positivity)
    let Y := Nat.log 3 (k / 5 ^ x)
    have hlo : 5 ^ x * 3 ^ Y ≤ k := by
      have h3 : 3 ^ Y ≤ k / 5 ^ x := Nat.pow_log_le_self 3 hk5_pos.ne'
      have h1 : 3 ^ Y * 5 ^ x ≤ (k / 5 ^ x) * 5 ^ x := Nat.mul_le_mul_right _ h3
      linarith [Nat.div_mul_le_self k (5 ^ x), mul_comm (5 ^ x) (3 ^ Y)]
    have hhi : k < 5 ^ x * 3 ^ (Y + 1) := by
      rw [mul_comm, ← Nat.div_lt_iff_lt_mul (by positivity : 0 < 5 ^ x)]
      exact Nat.lt_pow_succ_log_self (by decide : 1 < 3) _
    have hlo_r : (5 : ℝ) ^ x * (3 : ℝ) ^ Y ≤ (k : ℝ) := by exact_mod_cast hlo
    have hhi_r : (k : ℝ) < (5 : ℝ) ^ x * (3 : ℝ) ^ (Y + 1) := by exact_mod_cast hhi
    have hlog_lo := Real.log_le_log (by positivity) hlo_r
    have hlog_hi := Real.log_lt_log hk_real_pos hhi_r
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog_lo hlog_hi
    set u : ℝ := (L - (x : ℝ) * l5) / l3
    have hu0 : (Y : ℝ) ≤ u := by
      rw [le_div_iff₀ hl3_pos]
      linarith
    have hu1 : u ≤ (Y : ℝ) + 1 := by
      rw [div_le_iff₀ hl3_pos]
      push_cast at hlog_hi
      linarith
    have hlin := sum_linear_lb Y u hu0 hu1
    have hrew : ∑ y ∈ Finset.range (Y + 1), (L - (x : ℝ) * l5 - (y : ℝ) * l3) / l2 =
        (l3 / l2) * ∑ y ∈ Finset.range (Y + 1), (u - (y : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp [u]
      field_simp
    have hsum_strict : ∑ y ∈ Finset.range (Y + 1), (L - (x : ℝ) * l5 - (y : ℝ) * l3) / l2 <
        ∑ y ∈ Finset.range (Y + 1), ((Nat.log 2 (k / (5 ^ x * 3 ^ y)) + 1 : ℕ) : ℝ) :=
      Finset.sum_lt_sum (fun y hy => le_of_lt (hterm_gt x hx_mem y hy))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos Y), hterm_gt x hx_mem 0 (Finset.mem_range.mpr (Nat.succ_pos Y))⟩
    have hmul_lb : (L - (x : ℝ) * l5) ^ 2 / (2 * l2 * l3) + (L - (x : ℝ) * l5) / (2 * l2) ≤
        (l3 / l2) * ((u ^ 2 + u) / 2) := by
      dsimp [u]
      apply le_of_eq
      field_simp
    calc (L - (x : ℝ) * l5) ^ 2 / (2 * l2 * l3) + (L - (x : ℝ) * l5) / (2 * l2)
        ≤ (l3 / l2) * ((u ^ 2 + u) / 2) := hmul_lb
      _ ≤ (l3 / l2) * ∑ y ∈ Finset.range (Y + 1), (u - (y : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = ∑ y ∈ Finset.range (Y + 1), (L - (x : ℝ) * l5 - (y : ℝ) * l3) / l2 := hrew.symm
      _ ≤ ∑ y ∈ Finset.range (Y + 1), ((Nat.log 2 (k / (5 ^ x * 3 ^ y)) + 1 : ℕ) : ℝ) :=
          le_of_lt hsum_strict
  let X := Nat.log 5 k
  have hX_lo : (5 : ℝ) ^ X ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 5 hk_pos.ne'
  have hX_hi : (k : ℝ) < (5 : ℝ) ^ (X + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 5) k
  have hlogX_lo := Real.log_le_log (by positivity) hX_lo
  have hlogX_hi := Real.log_lt_log hk_real_pos hX_hi
  rw [Real.log_pow] at hlogX_lo hlogX_hi
  set v : ℝ := L / l5
  have hv0 : (X : ℝ) ≤ v := by
    rw [le_div_iff₀ hl5_pos]
    linarith
  have hv1 : v ≤ (X : ℝ) + 1 := by
    rw [div_le_iff₀ hl5_pos]
    push_cast at hlogX_hi
    linarith
  have houter_lb : (l5 ^ 2 / (2 * l2 * l3)) * (v ^ 3 / 3 + v ^ 2 / 2 - v / 12) +
      (l5 / (2 * l2)) * ((v ^ 2 + v) / 2) ≤ (smoothCount [5, 3, 2] k : ℝ) := by
    have hsum_ge : ∑ x ∈ Finset.range (X + 1),
          ((L - (x : ℝ) * l5) ^ 2 / (2 * l2 * l3) + (L - (x : ℝ) * l5) / (2 * l2)) ≤
        (smoothCount [5, 3, 2] k : ℝ) := by
      rw [hsc_expand]
      exact Finset.sum_le_sum fun x hx => hinner_lb x hx
    have hrew_outer : ∑ x ∈ Finset.range (X + 1),
          ((L - (x : ℝ) * l5) ^ 2 / (2 * l2 * l3) + (L - (x : ℝ) * l5) / (2 * l2)) =
        (l5 ^ 2 / (2 * l2 * l3)) * ∑ x ∈ Finset.range (X + 1), (v - (x : ℝ)) ^ 2 +
        (l5 / (2 * l2)) * ∑ x ∈ Finset.range (X + 1), (v - (x : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => ?_) (Finset.sum_congr rfl fun x _ => ?_)
      · dsimp [v]; field_simp
      · dsimp [v]; field_simp
    have hsq := sum_sq_lb X v hv0 hv1
    have hlin := sum_linear_lb X v hv0 hv1
    have hmul1 : (l5 ^ 2 / (2 * l2 * l3)) * (v ^ 3 / 3 + v ^ 2 / 2 - v / 12) ≤
        (l5 ^ 2 / (2 * l2 * l3)) * ∑ x ∈ Finset.range (X + 1), (v - (x : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hmul2 : (l5 / (2 * l2)) * ((v ^ 2 + v) / 2) ≤
        (l5 / (2 * l2)) * ∑ x ∈ Finset.range (X + 1), (v - (x : ℝ)) :=
      mul_le_mul_of_nonneg_left hlin (by positivity)
    linarith [hrew_outer]
  have hvol_lt_lb : volume [5, 3, 2] k <
      (l5 ^ 2 / (2 * l2 * l3)) * (v ^ 3 / 3 + v ^ 2 / 2 - v / 12) +
      (l5 / (2 * l2)) * ((v ^ 2 + v) / 2) := by
    have hvol_eq : volume [5, 3, 2] k =
        (1 + L / l5) * (1 + L / l3) * (1 + L / l2) / 6 := by
      dsimp [volume, l2, l3, l5, L]
      norm_num [List.prod_cons, List.prod_nil]
      ring
    have h5lt8 : l5 < 3 * l2 := by
      have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 5) (by norm_num : (5 : ℝ) < 2 ^ 3)
      rw [Real.log_pow] at hlog
      push_cast at hlog
      exact hlog
    have h8lt15 : 3 * l2 < l3 + l5 := by
      have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 3) (by norm_num : (2 : ℝ) ^ 3 < 3 * 5)
      rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at hlog
      push_cast at hlog
      exact hlog
    have hcoef_L2 : l5 / 3 < l5 + l3 - 2 * l2 := by linarith
    rw [hvol_eq]
    have hdenom_pos : 0 < 12 * l2 * l3 * l5 := by positivity
    rw [← sub_pos]
    have hdiff_id : 12 * l2 * l3 * l5 *
        ((l5 ^ 2 / (2 * l2 * l3)) * (v ^ 3 / 3 + v ^ 2 / 2 - v / 12) +
          (l5 / (2 * l2)) * ((v ^ 2 + v) / 2) -
          (1 + L / l5) * (1 + L / l3) * (1 + L / l2) / 6) =
        (l5 + l3 - 2 * l2) * L ^ 2 + l3 * l5 * L -
          (2 * l5 * l2 + 2 * l3 * l2 + l5 ^ 2 / 2) * L - 2 * l2 * l3 * l5 := by
      dsimp [v]
      field_simp
      ring
    have hneg_L : 2 * l5 * l2 + 2 * l3 * l2 + l5 ^ 2 / 2 < 5 * l5 ^ 2 := by
      nlinarith
    have hneg_c : 2 * l2 * l3 * l5 < 2 * l5 ^ 3 := by
      have h23 : l2 * l3 < l5 * l5 :=
        mul_lt_mul (lt_trans hl2_lt_l3 hl3_lt_l5) (le_of_lt hl3_lt_l5) hl3_pos (le_of_lt hl5_pos)
      have h235 : l2 * l3 * l5 < l5 ^ 3 := by
        have := mul_lt_mul_of_pos_right h23 hl5_pos
        linarith [show l5 * l5 * l5 = l5 ^ 3 by ring]
      linarith
    have hL_pos : 0 < L := by linarith
    have hpos_L2 : 10 * l5 ^ 2 * L < (l5 + l3 - 2 * l2) * L ^ 2 := by
      have h1 : (l5 / 3) * L ^ 2 < (l5 + l3 - 2 * l2) * L ^ 2 :=
        mul_lt_mul_of_pos_right hcoef_L2 (sq_pos_of_pos hL_pos)
      have h2 : (l5 / 3) * (30 * l5 * L) ≤ (l5 / 3) * (L * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL_ge hL_pos.le) (by positivity)
      linarith [show (l5 / 3) * (30 * l5 * L) = 10 * l5 ^ 2 * L by ring,
        show (l5 / 3) * (L * L) = (l5 / 3) * L ^ 2 by ring]
    have hneg_L_mul : (2 * l5 * l2 + 2 * l3 * l2 + l5 ^ 2 / 2) * L < 5 * l5 ^ 2 * L :=
      mul_lt_mul_of_pos_right hneg_L hL_pos
    have hl5_cubed : 2 * l5 ^ 3 < 5 * l5 ^ 2 * L := by
      have h1 : (5 * l5 ^ 2) * (30 * l5) ≤ (5 * l5 ^ 2) * L :=
        mul_le_mul_of_nonneg_left hL_ge (by positivity)
      have hl5_cu_pos : 0 < l5 ^ 3 := by positivity
      linarith [show (5 * l5 ^ 2) * (30 * l5) = 150 * l5 ^ 3 by ring,
        show (5 * l5 ^ 2) * L = 5 * l5 ^ 2 * L by ring]
    have hl3_l5_L : 0 < l3 * l5 * L := by positivity
    have hpos_rhs : 0 < (l5 + l3 - 2 * l2) * L ^ 2 + l3 * l5 * L -
        (2 * l5 * l2 + 2 * l3 * l2 + l5 ^ 2 / 2) * L - 2 * l2 * l3 * l5 := by
      linarith
    rw [← hdiff_id] at hpos_rhs
    exact (mul_pos_iff_of_pos_left hdenom_pos).mp hpos_rhs
  linarith

end OMA.Proof_oeis_a373738

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373738.main) :=
  OMA.Proof_oeis_a373738.disproof_proof
