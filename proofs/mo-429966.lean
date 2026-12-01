import OMAStatements.S_mo_429966

namespace OMA.Mo429966

open Filter MeasureTheory
open scoped Topology

noncomputable section

def g (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

lemma norm_g (t : ℝ) : ‖g t‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
  simp [g, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma norm_g_sub_le (u v : ℝ) : ‖g u - g v‖ ≤ 4 * Real.pi * |u - v| := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, Fin.sum_univ_two, g, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc : |Real.cos (2 * Real.pi * u) - Real.cos (2 * Real.pi * v)| ≤ 2 * Real.pi * |u - v| := by
    calc |Real.cos (2 * Real.pi * u) - Real.cos (2 * Real.pi * v)|
        ≤ |2 * Real.pi * u - 2 * Real.pi * v| := Real.abs_cos_sub_cos_le _ _
      _ = 2 * Real.pi * |u - v| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have hs : |Real.sin (2 * Real.pi * u) - Real.sin (2 * Real.pi * v)| ≤ 2 * Real.pi * |u - v| := by
    calc |Real.sin (2 * Real.pi * u) - Real.sin (2 * Real.pi * v)|
        ≤ |2 * Real.pi * u - 2 * Real.pi * v| := Real.abs_sin_sub_sin_le _ _
      _ = 2 * Real.pi * |u - v| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  have hc2 : (Real.cos (2 * Real.pi * u) - Real.cos (2 * Real.pi * v)) ^ 2 ≤
      (2 * Real.pi * |u - v|) ^ 2 := by
    rw [← sq_abs (Real.cos _ - Real.cos _)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.cos (2 * Real.pi * u) - Real.cos (2 * Real.pi * v)), hc]) hc
  have hs2 : (Real.sin (2 * Real.pi * u) - Real.sin (2 * Real.pi * v)) ^ 2 ≤
      (2 * Real.pi * |u - v|) ^ 2 := by
    rw [← sq_abs (Real.sin _ - Real.sin _)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (2 * Real.pi * u) - Real.sin (2 * Real.pi * v)), hs]) hs
  nlinarith

lemma one_le_norm_g_quarter (t : ℝ) : 1 ≤ ‖g (t + 1 / 4) - g t‖ := by
  rw [← sq_le_sq₀ zero_le_one (norm_nonneg _), one_pow, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply, Fin.sum_univ_two, g, Matrix.cons_val_zero, Matrix.cons_val_one]
  have harg : 2 * Real.pi * (t + 1 / 4) = 2 * Real.pi * t + Real.pi / 2 := by ring
  rw [harg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t)]

def term (x : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) ^ (4 ^ k) • g ((2 : ℝ) ^ (2 * 4 ^ k) * x)

lemma norm_term (x : ℝ) (k : ℕ) : ‖term x k‖ = (1 / 2 : ℝ) ^ (4 ^ k) := by
  simp [term, norm_smul, norm_g]

lemma le_four_pow (k : ℕ) : k ≤ 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    omega

lemma summable_geom_four : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (4 ^ k)) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_four_pow k)

lemma summable_term (x : ℝ) : Summable (term x) :=
  Summable.of_norm_bounded summable_geom_four fun k => (norm_term x k).le

def f (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑' k : ℕ, term x k

lemma sum_two_pow_four_le (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ (4 ^ j) ≤ 2 * (2 : ℝ) ^ (4 ^ k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hpow : 4 ^ k + 3 ≤ 4 ^ (k + 1) := by
      have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      rw [pow_succ']
      omega
    have hle : (2 : ℝ) ^ (4 ^ k + 3) ≤ (2 : ℝ) ^ (4 ^ (k + 1)) :=
      pow_le_pow_right₀ (by norm_num) hpow
    have h2 : (2 : ℝ) ^ (4 ^ k + 3) = 8 * (2 : ℝ) ^ (4 ^ k) := by
      rw [pow_add]
      ring
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (4 ^ k) := by positivity
    linarith

private lemma exp_tail_ineq {a b m' : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm' : m' ≤ b) :
    a + (m' + 1) ≤ 4 * b * a := by
  have h1 : m' + 1 ≤ 3 * b := by omega
  have h2 : m' + 1 ≤ 3 * b * a := h1.trans (Nat.le_mul_of_pos_right _ ha)
  calc a + (m' + 1) ≤ a + 3 * b * a := Nat.add_le_add_left h2 a
    _ = (1 + 3 * b) * a := by ring
    _ ≤ (4 * b) * a := Nat.mul_le_mul_right a (by omega)

private lemma tail_exp_le (k m : ℕ) : 4 ^ k + m ≤ 4 ^ (m + k) := by
  cases m with
  | zero => simp
  | succ m' =>
    rw [Nat.succ_add, pow_succ', pow_add, ← mul_assoc]
    exact exp_tail_ineq (Nat.one_le_pow k 4 (by decide)) (Nat.one_le_pow m' 4 (by decide))
      (le_four_pow m')

private lemma tail_term_le (k m : ℕ) :
    (1 / 2 : ℝ) ^ (4 ^ (m + k)) ≤ (1 / 2 : ℝ) ^ (4 ^ k) * (1 / 2 : ℝ) ^ m := by
  rw [← pow_add]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (tail_exp_le k m)

lemma tsum_tail_le (k : ℕ) :
    (∑' m : ℕ, (1 / 2 : ℝ) ^ (4 ^ (m + k))) ≤ 2 * (1 / 2 : ℝ) ^ (4 ^ k) := by
  have hs2 : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (4 ^ k) * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left _
  have hs1 : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (4 ^ (m + k))) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (tail_term_le k) hs2
  have hgeom : (∑' m : ℕ, (1 / 2 : ℝ) ^ m) = 2 := by
    rw [tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
    norm_num
  have hle_sum : (∑' m : ℕ, (1 / 2 : ℝ) ^ (4 ^ (m + k))) ≤
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (4 ^ k) * (1 / 2 : ℝ) ^ m :=
    hs1.tsum_le_tsum (tail_term_le k) hs2
  rw [tsum_mul_left, hgeom] at hle_sum
  linarith [hle_sum]

lemma norm_term_sub_le (x y : ℝ) (k : ℕ) :
    ‖term x k - term y k‖ ≤ 4 * Real.pi * (2 : ℝ) ^ (4 ^ k) * |x - y| := by
  have h1 : term x k - term y k =
      (1 / 2 : ℝ) ^ (4 ^ k) • (g ((2 : ℝ) ^ (2 * 4 ^ k) * x) - g ((2 : ℝ) ^ (2 * 4 ^ k) * y)) := by
    simp [term, smul_sub]
  have hpow : (1 / 2 : ℝ) ^ (4 ^ k) * (2 : ℝ) ^ (2 * 4 ^ k) = (2 : ℝ) ^ (4 ^ k) := by
    rw [two_mul, pow_add, ← mul_assoc, one_div, inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) ^ (4 ^ k) * ‖g ((2 : ℝ) ^ (2 * 4 ^ k) * x) - g ((2 : ℝ) ^ (2 * 4 ^ k) * y)‖
      ≤ (1 / 2 : ℝ) ^ (4 ^ k) * (4 * Real.pi * |(2 : ℝ) ^ (2 * 4 ^ k) * x - (2 : ℝ) ^ (2 * 4 ^ k) * y|) := by
        gcongr; exact norm_g_sub_le _ _
    _ = (1 / 2 : ℝ) ^ (4 ^ k) * (4 * Real.pi * ((2 : ℝ) ^ (2 * 4 ^ k) * |x - y|)) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    _ = 4 * Real.pi * ((1 / 2 : ℝ) ^ (4 ^ k) * (2 : ℝ) ^ (2 * 4 ^ k)) * |x - y| := by ring
    _ = 4 * Real.pi * (2 : ℝ) ^ (4 ^ k) * |x - y| := by rw [hpow]

lemma norm_term_sub_le_two (x y : ℝ) (k : ℕ) :
    ‖term x k - term y k‖ ≤ 2 * (1 / 2 : ℝ) ^ (4 ^ k) := by
  calc ‖term x k - term y k‖ ≤ ‖term x k‖ + ‖term y k‖ := norm_sub_le _ _
    _ = 2 * (1 / 2 : ℝ) ^ (4 ^ k) := by rw [norm_term, norm_term]; ring

lemma rpow_half_pow_two (n : ℕ) : ((1 / 2 : ℝ) ^ (2 * n)) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ n := by
  rw [mul_comm 2 n, pow_mul, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]

lemma holder_bound : ∀ x y : ℝ, x ≠ y →
    OMA.S_mo_429966.quotient (1 / 2) f x y ≤ 8 * Real.pi + 4 := by
  intro x y hxy
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  set h := |x - y|
  have hh : 0 < h := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hdiff : f x - f y = ∑' k : ℕ, (term x k - term y k) :=
    ((summable_term x).tsum_sub (summable_term y)).symm
  have hs_diff : Summable (fun k : ℕ => term x k - term y k) :=
    (summable_term x).sub (summable_term y)
  have hsplit_le : ∀ N : ℕ, ‖f x - f y‖ ≤
      (∑ j ∈ Finset.range N, ‖term x j - term y j‖) + 4 * (1 / 2 : ℝ) ^ (4 ^ N) := by
    intro N
    rw [hdiff, ← hs_diff.sum_add_tsum_nat_add N]
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
    have hs_shift : Summable (fun m : ℕ => term x (m + N) - term y (m + N)) :=
      (summable_nat_add_iff N).mpr hs_diff
    have hs_bd : Summable (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ (4 ^ (m + N))) :=
      ((summable_nat_add_iff N).mpr summable_geom_four).mul_left 2
    calc ‖∑' m : ℕ, (term x (m + N) - term y (m + N))‖
        ≤ ∑' m : ℕ, ‖term x (m + N) - term y (m + N)‖ := norm_tsum_le_tsum_norm hs_shift.norm
      _ ≤ ∑' m : ℕ, 2 * (1 / 2 : ℝ) ^ (4 ^ (m + N)) :=
          hs_shift.norm.tsum_le_tsum (fun m => norm_term_sub_le_two x y (m + N)) hs_bd
      _ = 2 * ∑' m : ℕ, (1 / 2 : ℝ) ^ (4 ^ (m + N)) := tsum_mul_left
      _ ≤ 2 * (2 * (1 / 2 : ℝ) ^ (4 ^ N)) := by gcongr; exact tsum_tail_le N
      _ = 4 * (1 / 2 : ℝ) ^ (4 ^ N) := by ring
  by_cases hh1 : 1 ≤ h
  · have hnorm0 := hsplit_le 0
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one] at hnorm0
    have hrpow : 1 ≤ h ^ (1 / 2 : ℝ) := Real.one_le_rpow hh1 (by norm_num)
    rw [OMA.S_mo_429966.quotient, div_le_iff₀ (Real.rpow_pos_of_pos hh _)]
    calc ‖f x - f y‖ ≤ 4 * (1 / 2 : ℝ) := hnorm0
      _ = 2 := by norm_num
      _ ≤ (8 * Real.pi + 4) * 1 := by linarith
      _ ≤ (8 * Real.pi + 4) * h ^ (1 / 2 : ℝ) := by gcongr
  · push Not at hh1
    have hex : ∃ k : ℕ, 1 < (2 : ℝ) ^ (2 * 4 ^ k) * h := by
      have ht : Tendsto (fun k : ℕ => (2 : ℝ) ^ (2 * 4 ^ k) * h) atTop atTop := by
        refine Tendsto.atTop_mul_const hh ?_
        refine tendsto_pow_atTop_atTop_of_one_lt (by norm_num) |>.comp ?_
        refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
        norm_cast
        have := le_four_pow k
        omega
      exact (ht.eventually_gt_atTop 1).exists
    classical
    let N := Nat.find hex
    have hN : 1 < (2 : ℝ) ^ (2 * 4 ^ N) * h := Nat.find_spec hex
    have hN_sqrt : (1 / 2 : ℝ) ^ (4 ^ N) < h ^ (1 / 2 : ℝ) := by
      have hsq : ((1 / 2 : ℝ) ^ (4 ^ N)) ^ 2 < (h ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast (h ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hh.le]
        norm_num
        rw [← pow_mul, mul_comm (4 ^ N) 2, one_div, inv_pow, inv_lt_iff_one_lt_mul₀ (by positivity)]
        simpa [mul_comm] using hN
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (4 ^ N), Real.rpow_nonneg hh.le (1 / 2 : ℝ)]
    cases hNeq : N with
    | zero =>
      rw [hNeq] at hN_sqrt
      have hnorm := hsplit_le 0
      simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hnorm
      rw [OMA.S_mo_429966.quotient, div_le_iff₀ (Real.rpow_pos_of_pos hh _)]
      calc ‖f x - f y‖ ≤ 4 * (1 / 2 : ℝ) ^ (4 ^ 0) := hnorm
        _ ≤ 4 * h ^ (1 / 2 : ℝ) := by gcongr
        _ ≤ (8 * Real.pi + 4) * h ^ (1 / 2 : ℝ) := by
          gcongr; linarith [Real.rpow_nonneg hh.le (1 / 2 : ℝ)]
    | succ K =>
      rw [hNeq] at hN_sqrt
      have hK_le : (2 : ℝ) ^ (2 * 4 ^ K) * h ≤ 1 := by
        by_contra hgt
        push Not at hgt
        exact Nat.find_min hex (show K < N by rw [hNeq]; exact Nat.lt_succ_self K) hgt
      have hK_sqrt : (2 : ℝ) ^ (4 ^ K) * h ^ (1 / 2 : ℝ) ≤ 1 := by
        have hsq : ((2 : ℝ) ^ (4 ^ K) * h ^ (1 / 2 : ℝ)) ^ 2 ≤ 1 ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (h ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hh.le]
          norm_num
          rw [← pow_mul, mul_comm (4 ^ K) 2]
          exact hK_le
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (4 ^ K), Real.rpow_nonneg hh.le (1 / 2 : ℝ)]
      have hnorm := hsplit_le (K + 1)
      have hsum_hd : (∑ j ∈ Finset.range (K + 1), ‖term x j - term y j‖) ≤
          8 * Real.pi * h ^ (1 / 2 : ℝ) := by
        calc (∑ j ∈ Finset.range (K + 1), ‖term x j - term y j‖)
            ≤ ∑ j ∈ Finset.range (K + 1), 4 * Real.pi * (2 : ℝ) ^ (4 ^ j) * h :=
              Finset.sum_le_sum fun j _ => norm_term_sub_le x y j
          _ = 4 * Real.pi * h * ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ (4 ^ j) := by
              rw [Finset.mul_sum]; congr 1; ext j; ring
          _ ≤ 4 * Real.pi * h * (2 * (2 : ℝ) ^ (4 ^ K)) := by
              gcongr; exact sum_two_pow_four_le K
          _ = 8 * Real.pi * ((2 : ℝ) ^ (4 ^ K) * h ^ (1 / 2 : ℝ)) * h ^ (1 / 2 : ℝ) := by
              have hhsq : h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) = h := by
                rw [← Real.rpow_add hh]; norm_num
              calc 4 * Real.pi * h * (2 * (2 : ℝ) ^ (4 ^ K))
                  = 8 * Real.pi * ((2 : ℝ) ^ (4 ^ K) * (h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ))) := by
                    rw [hhsq]; ring
                _ = 8 * Real.pi * ((2 : ℝ) ^ (4 ^ K) * h ^ (1 / 2 : ℝ)) * h ^ (1 / 2 : ℝ) := by ring
          _ ≤ 8 * Real.pi * 1 * h ^ (1 / 2 : ℝ) := by gcongr
          _ = 8 * Real.pi * h ^ (1 / 2 : ℝ) := by ring
      rw [OMA.S_mo_429966.quotient, div_le_iff₀ (Real.rpow_pos_of_pos hh _)]
      calc ‖f x - f y‖ ≤ (∑ j ∈ Finset.range (K + 1), ‖term x j - term y j‖) +
              4 * (1 / 2 : ℝ) ^ (4 ^ (K + 1)) := hnorm
        _ ≤ 8 * Real.pi * h ^ (1 / 2 : ℝ) + 4 * h ^ (1 / 2 : ℝ) := by gcongr
        _ = (8 * Real.pi + 4) * h ^ (1 / 2 : ℝ) := by ring

lemma tendsto_inv_pow_four : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (4 ^ k)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => by positivity) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_four_pow k)

noncomputable def dz (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (6 * 4 ^ k)

lemma dz_pos (k : ℕ) : 0 < dz k := by dsimp [dz]; positivity

noncomputable def dy (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (2 * 4 ^ k + 2)

lemma dy_pos (k : ℕ) : 0 < dy k := by dsimp [dy]; positivity

lemma liminf_le_half (x : ℝ) :
    liminf (OMA.S_mo_429966.quotient (1 / 2) f x) (𝓝[≠] x) ≤ 1 / 2 := by
  have hb_ge : IsBoundedUnder (· ≥ ·) (𝓝[≠] x) (OMA.S_mo_429966.quotient (1 / 2) f x) :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun y =>
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))⟩
  let z : ℕ → ℝ := fun k => x + dz k
  have hzt : Tendsto z atTop (𝓝[≠] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun k => ne_of_gt (lt_add_of_pos_right x (dz_pos k))⟩
    have h0 : Tendsto dz atTop (𝓝 0) := by
      refine squeeze_zero (fun k => (dz_pos k).le) (fun k => ?_) tendsto_inv_pow_four
      dsimp [dz]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    simpa [z] using tendsto_const_nhds.add h0
  have hq_le : ∀ k : ℕ,
      OMA.S_mo_429966.quotient (1 / 2) f x (z k) ≤ (8 * Real.pi + 4) * (1 / 2 : ℝ) ^ (4 ^ k) := by
    intro k
    have hdiff : f x - f (z k) = ∑' j : ℕ, (term x j - term (z k) j) :=
      ((summable_term x).tsum_sub (summable_term (z k))).symm
    have hs_diff : Summable (fun j : ℕ => term x j - term (z k) j) :=
      (summable_term x).sub (summable_term (z k))
    have hnorm : ‖f x - f (z k)‖ ≤
        8 * Real.pi * dz k * (2 : ℝ) ^ (4 ^ k) + 4 * (1 / 2 : ℝ) ^ (4 ^ (k + 1)) := by
      rw [hdiff, ← hs_diff.sum_add_tsum_nat_add (k + 1)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖∑ j ∈ Finset.range (k + 1), (term x j - term (z k) j)‖
            ≤ ∑ j ∈ Finset.range (k + 1), ‖term x j - term (z k) j‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (k + 1), 4 * Real.pi * (2 : ℝ) ^ (4 ^ j) * |x - z k| :=
            Finset.sum_le_sum fun j _ => norm_term_sub_le x (z k) j
          _ = 4 * Real.pi * dz k * ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ (4 ^ j) := by
            have hxz : |x - z k| = dz k := by
              rw [show x - z k = -dz k by simp [z], abs_neg, abs_of_pos (dz_pos k)]
            rw [hxz, Finset.mul_sum]
            congr 1; ext j; ring
          _ ≤ 4 * Real.pi * dz k * (2 * (2 : ℝ) ^ (4 ^ k)) := by
            refine mul_le_mul_of_nonneg_left (sum_two_pow_four_le k) ?_
            exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (dz_pos k).le
          _ = 8 * Real.pi * dz k * (2 : ℝ) ^ (4 ^ k) := by ring
      · have hs_shift : Summable (fun m : ℕ => term x (m + (k + 1)) - term (z k) (m + (k + 1))) :=
          (summable_nat_add_iff (k + 1)).mpr hs_diff
        have hs_bd : Summable (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ (4 ^ (m + (k + 1)))) :=
          ((summable_nat_add_iff (k + 1)).mpr summable_geom_four).mul_left 2
        calc ‖∑' m : ℕ, (term x (m + (k + 1)) - term (z k) (m + (k + 1)))‖
            ≤ ∑' m : ℕ, ‖term x (m + (k + 1)) - term (z k) (m + (k + 1))‖ :=
              norm_tsum_le_tsum_norm hs_shift.norm
          _ ≤ ∑' m : ℕ, 2 * (1 / 2 : ℝ) ^ (4 ^ (m + (k + 1))) :=
              hs_shift.norm.tsum_le_tsum (fun m => norm_term_sub_le_two x (z k) (m + (k + 1))) hs_bd
          _ = 2 * ∑' m : ℕ, (1 / 2 : ℝ) ^ (4 ^ (m + (k + 1))) := tsum_mul_left
          _ ≤ 2 * (2 * (1 / 2 : ℝ) ^ (4 ^ (k + 1))) :=
              mul_le_mul_of_nonneg_left (tsum_tail_le (k + 1)) (by norm_num)
          _ = 4 * (1 / 2 : ℝ) ^ (4 ^ (k + 1)) := by ring
    set p : ℝ := (1 / 2 : ℝ) ^ (4 ^ k)
    set q : ℝ := (1 / 2 : ℝ) ^ (3 * 4 ^ k)
    have hp : 0 < p := by dsimp [p]; positivity
    have hq : 0 < q := by dsimp [q]; positivity
    have hdenom : |x - z k| ^ (1 / 2 : ℝ) = q := by
      have hxz : |x - z k| = (1 / 2 : ℝ) ^ (2 * (3 * 4 ^ k)) := by
        rw [show x - z k = -dz k by simp [z], abs_neg, abs_of_pos (dz_pos k)]
        dsimp [dz]
        rw [show 6 * 4 ^ k = 2 * (3 * 4 ^ k) by ring]
      rw [hxz, rpow_half_pow_two]
    rw [OMA.S_mo_429966.quotient, hdenom, div_le_iff₀ hq]
    have hA : 8 * Real.pi * dz k * (2 : ℝ) ^ (4 ^ k) ≤ 8 * Real.pi * p * q := by
      have hinv : (2 : ℝ) ^ (4 ^ k) * p = 1 := by
        dsimp [p]; rw [← mul_pow]; norm_num
      have hmul : dz k * (2 : ℝ) ^ (4 ^ k) = p * q * p := by
        set c := 4 ^ k
        dsimp [dz, p, q]
        calc (1 / 2 : ℝ) ^ (6 * c) * (2 : ℝ) ^ c
            = (1 / 2 : ℝ) ^ (5 * c) * ((1 / 2 : ℝ) ^ c * (2 : ℝ) ^ c) := by
              rw [show 6 * c = 5 * c + c by omega, pow_add]; ring
          _ = (1 / 2 : ℝ) ^ (5 * c) * 1 := by
              rw [mul_comm ((1 / 2 : ℝ) ^ c)]; dsimp [p] at hinv; rw [hinv]
          _ = (1 / 2 : ℝ) ^ c * (1 / 2 : ℝ) ^ (3 * c) * (1 / 2 : ℝ) ^ c := by
              rw [mul_one, ← pow_add, ← pow_add, show c + 3 * c + c = 5 * c by omega]
      have hp1 : p ≤ 1 := by dsimp [p]; exact pow_le_one₀ (by positivity) (by norm_num)
      have hnonneg : 0 ≤ 8 * Real.pi * p * q :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hp.le) hq.le
      calc 8 * Real.pi * dz k * (2 : ℝ) ^ (4 ^ k)
          = 8 * Real.pi * (dz k * (2 : ℝ) ^ (4 ^ k)) := by ring
        _ = (8 * Real.pi * p * q) * p := by rw [hmul]; ring
        _ ≤ (8 * Real.pi * p * q) * 1 := mul_le_mul_of_nonneg_left hp1 hnonneg
        _ = 8 * Real.pi * p * q := mul_one _
    have hB : 4 * (1 / 2 : ℝ) ^ (4 ^ (k + 1)) = 4 * p * q := by
      have h4 : 4 ^ (k + 1) = 4 ^ k + 3 * 4 ^ k := by rw [pow_succ']; ring
      dsimp [p, q]
      rw [h4, pow_add]; ring
    calc ‖f x - f (z k)‖
        ≤ 8 * Real.pi * dz k * (2 : ℝ) ^ (4 ^ k) + 4 * (1 / 2 : ℝ) ^ (4 ^ (k + 1)) := hnorm
      _ ≤ 8 * Real.pi * p * q + 4 * p * q := by rw [hB]; exact add_le_add hA le_rfl
      _ = (8 * Real.pi + 4) * p * q := by ring
  have hev : ∀ᶠ k in atTop, OMA.S_mo_429966.quotient (1 / 2) f x (z k) ≤ 1 / 2 := by
    have ht : Tendsto (fun k : ℕ => (8 * Real.pi + 4) * (1 / 2 : ℝ) ^ (4 ^ k)) atTop (𝓝 0) := by
      simpa using tendsto_inv_pow_four.const_mul (8 * Real.pi + 4)
    exact (ht.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun k hk =>
      (hq_le k).trans hk
  exact liminf_le_of_frequently_le (hzt.frequently hev.frequently) hb_ge

noncomputable def ypt (x : ℝ) (k : ℕ) : ℝ := x + dy k

private lemma one_le_limsup_main (x : ℝ) (k : ℕ) :
    (1 / 2 : ℝ) ^ (4 ^ k) ≤ ‖term (ypt x k) k - term x k‖ := by
  have heq : (2 : ℝ) ^ (2 * 4 ^ k) * ypt x k = (2 : ℝ) ^ (2 * 4 ^ k) * x + 1 / 4 := by
    have hinv2 : (2 : ℝ) ^ (2 * 4 ^ k) * (1 / 2 : ℝ) ^ (2 * 4 ^ k) = 1 := by
      rw [← mul_pow]; norm_num
    dsimp [ypt, dy]
    rw [mul_add, pow_add _ (2 * 4 ^ k) 2, ← mul_assoc, hinv2, one_mul]
    norm_num
  have hsub : term (ypt x k) k - term x k =
      (1 / 2 : ℝ) ^ (4 ^ k) • (g ((2 : ℝ) ^ (2 * 4 ^ k) * x + 1 / 4) -
        g ((2 : ℝ) ^ (2 * 4 ^ k) * x)) := by
    simp [term, heq, smul_sub]
  rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) ^ (4 ^ k)
      = (1 / 2 : ℝ) ^ (4 ^ k) * 1 := (mul_one _).symm
    _ ≤ (1 / 2 : ℝ) ^ (4 ^ k) * ‖g ((2 : ℝ) ^ (2 * 4 ^ k) * x + 1 / 4) -
          g ((2 : ℝ) ^ (2 * 4 ^ k) * x)‖ :=
      mul_le_mul_of_nonneg_left (one_le_norm_g_quarter _) (by positivity)

private lemma one_le_limsup_head (x : ℝ) (m : ℕ) :
    ‖∑ j ∈ Finset.range (m + 1), (term (ypt x (m + 1)) j - term x j)‖ ≤
      4 * Real.pi * (1 / 2 : ℝ) ^ (4 ^ m) * (1 / 2 : ℝ) ^ (4 ^ (m + 1)) := by
  have hhead : ‖∑ j ∈ Finset.range (m + 1), (term (ypt x (m + 1)) j - term x j)‖ ≤
      8 * Real.pi * dy (m + 1) * (2 : ℝ) ^ (4 ^ m) := by
    calc ‖∑ j ∈ Finset.range (m + 1), (term (ypt x (m + 1)) j - term x j)‖
        ≤ ∑ j ∈ Finset.range (m + 1), ‖term (ypt x (m + 1)) j - term x j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (m + 1), 4 * Real.pi * (2 : ℝ) ^ (4 ^ j) * |ypt x (m + 1) - x| :=
        Finset.sum_le_sum fun j _ => norm_term_sub_le (ypt x (m + 1)) x j
      _ = 4 * Real.pi * dy (m + 1) * ∑ j ∈ Finset.range (m + 1), (2 : ℝ) ^ (4 ^ j) := by
        have hyx : |ypt x (m + 1) - x| = dy (m + 1) := by
          rw [show ypt x (m + 1) - x = dy (m + 1) by simp [ypt], abs_of_pos (dy_pos (m + 1))]
        rw [hyx, Finset.mul_sum]; congr 1; ext j; ring
      _ ≤ 4 * Real.pi * dy (m + 1) * (2 * (2 : ℝ) ^ (4 ^ m)) := by
        refine mul_le_mul_of_nonneg_left (sum_two_pow_four_le m) ?_
        exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (dy_pos (m + 1)).le
      _ = 8 * Real.pi * dy (m + 1) * (2 : ℝ) ^ (4 ^ m) := by ring
  obtain ⟨pk, hpk_eq⟩ : ∃ pk : ℝ, pk = (1 / 2 : ℝ) ^ (4 ^ (m + 1)) := ⟨_, rfl⟩
  obtain ⟨pm, hpm_eq⟩ : ∃ pm : ℝ, pm = (1 / 2 : ℝ) ^ (4 ^ m) := ⟨_, rfl⟩
  have hpk : 0 < pk := by rw [hpk_eq]; positivity
  have h4k : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ']
  have hinv : (1 / 2 : ℝ) ^ (4 ^ m) * (2 : ℝ) ^ (4 ^ m) = 1 := by
    rw [← mul_pow]; norm_num
  have hmul : dy (m + 1) * (2 : ℝ) ^ (4 ^ m) =
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (3 * 4 ^ m) * pk := by
    obtain ⟨c, hc_eq⟩ : ∃ c : ℕ, c = 4 ^ m := ⟨4 ^ m, rfl⟩
    have hck : 4 ^ (m + 1) = 4 * c := by rw [h4k, hc_eq]
    rw [hpk_eq, ← hc_eq]
    dsimp [dy]
    calc (1 / 2 : ℝ) ^ (2 * 4 ^ (m + 1) + 2) * (2 : ℝ) ^ c
        = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (8 * c) * (2 : ℝ) ^ c := by
            rw [hck, pow_add]; norm_num; ring
      _ = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (3 * c) * (1 / 2 : ℝ) ^ (4 * c)) *
            ((1 / 2 : ℝ) ^ c * (2 : ℝ) ^ c) := by
            rw [show 8 * c = 3 * c + 4 * c + c by omega, pow_add, pow_add]
            ring
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (3 * c) * (1 / 2 : ℝ) ^ (4 ^ (m + 1)) := by
            rw [← hc_eq] at hinv; rw [hinv, mul_one, hck, mul_assoc]
  have hpow_le : (1 / 2 : ℝ) ^ (3 * 4 ^ m) ≤ pm := by
    rw [hpm_eq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hpi2 : 2 * Real.pi * pk ≤ 4 * Real.pi * pk :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) hpk.le
  have hhead2 : 8 * Real.pi * dy (m + 1) * (2 : ℝ) ^ (4 ^ m) ≤ 4 * Real.pi * pm * pk := by
    calc 8 * Real.pi * dy (m + 1) * (2 : ℝ) ^ (4 ^ m)
        = 8 * Real.pi * (dy (m + 1) * (2 : ℝ) ^ (4 ^ m)) := by ring
      _ = (2 * Real.pi * pk) * (1 / 2 : ℝ) ^ (3 * 4 ^ m) := by rw [hmul]; ring
      _ ≤ (4 * Real.pi * pk) * pm :=
          mul_le_mul hpi2 hpow_le (by positivity)
            (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hpk.le)
      _ = 4 * Real.pi * pm * pk := by ring
  rw [← hpm_eq, ← hpk_eq]
  exact hhead.trans hhead2

private lemma one_le_limsup_tail (x : ℝ) (m : ℕ) :
    ‖∑' j : ℕ, (term (ypt x (m + 1)) (j + (m + 2)) - term x (j + (m + 2)))‖ ≤
      4 * (1 / 2 : ℝ) ^ (4 ^ m) * (1 / 2 : ℝ) ^ (4 ^ (m + 1)) := by
  have hs_diff : Summable (fun j : ℕ => term (ypt x (m + 1)) j - term x j) :=
    (summable_term (ypt x (m + 1))).sub (summable_term x)
  have hs_shift : Summable (fun j : ℕ => term (ypt x (m + 1)) (j + (m + 2)) - term x (j + (m + 2))) :=
    (summable_nat_add_iff (m + 2)).mpr hs_diff
  have hs_bd : Summable (fun j : ℕ => 2 * (1 / 2 : ℝ) ^ (4 ^ (j + (m + 2)))) :=
    ((summable_nat_add_iff (m + 2)).mpr summable_geom_four).mul_left 2
  have htail : ‖∑' j : ℕ, (term (ypt x (m + 1)) (j + (m + 2)) - term x (j + (m + 2)))‖ ≤
      4 * (1 / 2 : ℝ) ^ (4 ^ (m + 2)) := by
    calc ‖∑' j : ℕ, (term (ypt x (m + 1)) (j + (m + 2)) - term x (j + (m + 2)))‖
        ≤ ∑' j : ℕ, ‖term (ypt x (m + 1)) (j + (m + 2)) - term x (j + (m + 2))‖ :=
          norm_tsum_le_tsum_norm hs_shift.norm
      _ ≤ ∑' j : ℕ, 2 * (1 / 2 : ℝ) ^ (4 ^ (j + (m + 2))) :=
          hs_shift.norm.tsum_le_tsum (fun j => norm_term_sub_le_two (ypt x (m + 1)) x (j + (m + 2))) hs_bd
      _ = 2 * ∑' j : ℕ, (1 / 2 : ℝ) ^ (4 ^ (j + (m + 2))) := tsum_mul_left
      _ ≤ 2 * (2 * (1 / 2 : ℝ) ^ (4 ^ (m + 2))) :=
          mul_le_mul_of_nonneg_left (tsum_tail_le (m + 2)) (by norm_num)
      _ = 4 * (1 / 2 : ℝ) ^ (4 ^ (m + 2)) := by ring
  have hpow_le : (1 / 2 : ℝ) ^ (4 ^ (m + 2)) ≤ (1 / 2 : ℝ) ^ (4 ^ m) * (1 / 2 : ℝ) ^ (4 ^ (m + 1)) := by
    rw [← pow_add]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    have h4k : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ']
    have h4k1 : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by rw [pow_succ']
    omega
  calc ‖∑' j : ℕ, (term (ypt x (m + 1)) (j + (m + 2)) - term x (j + (m + 2)))‖
      ≤ 4 * (1 / 2 : ℝ) ^ (4 ^ (m + 2)) := htail
    _ ≤ 4 * ((1 / 2 : ℝ) ^ (4 ^ m) * (1 / 2 : ℝ) ^ (4 ^ (m + 1))) :=
        mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    _ = 4 * (1 / 2 : ℝ) ^ (4 ^ m) * (1 / 2 : ℝ) ^ (4 ^ (m + 1)) := by ring

private lemma one_le_limsup_step (x : ℝ) (m : ℕ) :
    2 - (8 * Real.pi + 8) * (1 / 2 : ℝ) ^ (4 ^ m) ≤
      OMA.S_mo_429966.quotient (1 / 2) f x (ypt x (m + 1)) := by
  have hdiff : f (ypt x (m + 1)) - f x = ∑' j : ℕ, (term (ypt x (m + 1)) j - term x j) :=
    ((summable_term (ypt x (m + 1))).tsum_sub (summable_term x)).symm
  have hs_diff : Summable (fun j : ℕ => term (ypt x (m + 1)) j - term x j) :=
    (summable_term (ypt x (m + 1))).sub (summable_term x)
  have hsplit : f (ypt x (m + 1)) - f x =
      (term (ypt x (m + 1)) (m + 1) - term x (m + 1)) +
      ((∑ j ∈ Finset.range (m + 1), (term (ypt x (m + 1)) j - term x j)) +
       ∑' j : ℕ, (term (ypt x (m + 1)) (j + (m + 2)) - term x (j + (m + 2)))) := by
    rw [hdiff, ← hs_diff.sum_add_tsum_nat_add (m + 2), Finset.sum_range_succ]
    abel
  obtain ⟨pk, hpk_eq⟩ : ∃ pk : ℝ, pk = (1 / 2 : ℝ) ^ (4 ^ (m + 1)) := ⟨_, rfl⟩
  obtain ⟨pm, hpm_eq⟩ : ∃ pm : ℝ, pm = (1 / 2 : ℝ) ^ (4 ^ m) := ⟨_, rfl⟩
  have hpk : 0 < pk := by rw [hpk_eq]; positivity
  have hmain : pk ≤ ‖term (ypt x (m + 1)) (m + 1) - term x (m + 1)‖ := by
    rw [hpk_eq]; exact one_le_limsup_main x (m + 1)
  have hhead : ‖∑ j ∈ Finset.range (m + 1), (term (ypt x (m + 1)) j - term x j)‖ ≤
      4 * Real.pi * pm * pk := by
    rw [hpm_eq, hpk_eq]; exact one_le_limsup_head x m
  have htail : ‖∑' j : ℕ, (term (ypt x (m + 1)) (j + (m + 2)) - term x (j + (m + 2)))‖ ≤
      4 * pm * pk := by
    rw [hpm_eq, hpk_eq]; exact one_le_limsup_tail x m
  have htri := norm_sub_le_norm_add (term (ypt x (m + 1)) (m + 1) - term x (m + 1))
    ((∑ j ∈ Finset.range (m + 1), (term (ypt x (m + 1)) j - term x j)) +
     ∑' j : ℕ, (term (ypt x (m + 1)) (j + (m + 2)) - term x (j + (m + 2))))
  have hadd := norm_add_le
    (∑ j ∈ Finset.range (m + 1), (term (ypt x (m + 1)) j - term x j))
    (∑' j : ℕ, (term (ypt x (m + 1)) (j + (m + 2)) - term x (j + (m + 2))))
  have hnorm_ge : pk - 4 * Real.pi * pm * pk - 4 * pm * pk ≤ ‖f x - f (ypt x (m + 1))‖ := by
    calc pk - 4 * Real.pi * pm * pk - 4 * pm * pk
        = pk - (4 * Real.pi * pm * pk + 4 * pm * pk) := by ring
      _ ≤ ‖term (ypt x (m + 1)) (m + 1) - term x (m + 1)‖ -
            ‖(∑ j ∈ Finset.range (m + 1), (term (ypt x (m + 1)) j - term x j)) +
             ∑' j : ℕ, (term (ypt x (m + 1)) (j + (m + 2)) - term x (j + (m + 2)))‖ :=
          sub_le_sub hmain (hadd.trans (add_le_add hhead htail))
      _ ≤ ‖f (ypt x (m + 1)) - f x‖ := by rw [hsplit]; exact htri
      _ = ‖f x - f (ypt x (m + 1))‖ := norm_sub_rev _ _
  have hdenom : |x - ypt x (m + 1)| ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) * pk := by
    have hxy : |x - ypt x (m + 1)| = (1 / 2 : ℝ) ^ (2 * (4 ^ (m + 1) + 1)) := by
      rw [show x - ypt x (m + 1) = -dy (m + 1) by dsimp [ypt]; ring, abs_neg,
        abs_of_pos (dy_pos (m + 1))]
      dsimp [dy]
      rw [show 2 * (4 ^ (m + 1) + 1) = 2 * 4 ^ (m + 1) + 2 by ring]
    rw [hxy, rpow_half_pow_two, pow_succ', hpk_eq]
  rw [OMA.S_mo_429966.quotient, hdenom, le_div_iff₀ (mul_pos (by norm_num) hpk), ← hpm_eq]
  calc (2 - (8 * Real.pi + 8) * pm) * ((1 / 2 : ℝ) * pk)
      = pk - 4 * Real.pi * pm * pk - 4 * pm * pk := by ring
    _ ≤ ‖f x - f (ypt x (m + 1))‖ := hnorm_ge

lemma one_le_limsup (x : ℝ) :
    1 ≤ limsup (OMA.S_mo_429966.quotient (1 / 2) f x) (𝓝[≠] x) := by
  have hb_le : IsBoundedUnder (· ≤ ·) (𝓝[≠] x) (OMA.S_mo_429966.quotient (1 / 2) f x) :=
    ⟨8 * Real.pi + 4, eventually_map.mpr (eventually_nhdsWithin_of_forall fun y hy =>
      holder_bound x y (Ne.symm hy))⟩
  have hyt : Tendsto (ypt x) atTop (𝓝[≠] x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun k => ne_of_gt (lt_add_of_pos_right x (dy_pos k))⟩
    have h0 : Tendsto dy atTop (𝓝 0) := by
      refine squeeze_zero (fun k => (dy_pos k).le) (fun k => ?_) tendsto_inv_pow_four
      dsimp [dy]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hfun : ypt x = fun k => x + dy k := rfl
    rw [hfun]
    simpa using tendsto_const_nhds.add h0
  have hev : ∀ᶠ m in atTop, 1 ≤ OMA.S_mo_429966.quotient (1 / 2) f x (ypt x (m + 1)) := by
    have ht : Tendsto (fun m : ℕ => (8 * Real.pi + 8) * (1 / 2 : ℝ) ^ (4 ^ m)) atTop (𝓝 0) := by
      simpa using tendsto_inv_pow_four.const_mul (8 * Real.pi + 8)
    exact (ht.eventually_le_const (by norm_num : (0 : ℝ) < 1)).mono fun m hm =>
      (by linarith : (1 : ℝ) ≤ 2 - (8 * Real.pi + 8) * (1 / 2 : ℝ) ^ (4 ^ m)).trans
        (one_le_limsup_step x m)
  exact le_limsup_of_frequently_le ((hyt.comp (tendsto_add_atTop_nat 1)).frequently hev.frequently) hb_le

lemma liminf_lt_limsup_all (x : ℝ) :
    liminf (OMA.S_mo_429966.quotient (1 / 2) f x) (𝓝[≠] x) <
      limsup (OMA.S_mo_429966.quotient (1 / 2) f x) (𝓝[≠] x) :=
  (liminf_le_half x).trans_lt (lt_of_lt_of_le (by norm_num) (one_le_limsup x))

end

end OMA.Mo429966

theorem OMA.solution : type_of% @OMA.S_mo_429966.main := by
  refine ⟨2, 1 / 2, OMA.Mo429966.f, by decide, by norm_num, by norm_num, ?_, ?_⟩
  · exact ⟨8 * Real.pi + 4, OMA.Mo429966.holder_bound⟩
  · have huniv : {x : ℝ | Filter.liminf (OMA.S_mo_429966.quotient (1 / 2) OMA.Mo429966.f x)
        (nhdsWithin x {x}ᶜ) <
      Filter.limsup (OMA.S_mo_429966.quotient (1 / 2) OMA.Mo429966.f x)
        (nhdsWithin x {x}ᶜ)} = Set.univ :=
      Set.eq_univ_iff_forall.mpr OMA.Mo429966.liminf_lt_limsup_all
    rw [huniv]
    have h01 : (0 : ENNReal) < MeasureTheory.volume (Set.Icc (0 : ℝ) 1) := by simp
    exact lt_of_lt_of_le h01 (MeasureTheory.measure_mono (Set.subset_univ _))
