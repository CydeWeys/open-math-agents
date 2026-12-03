import OMAStatements.S_mo_473307

open OMA.S_mo_473307

namespace OMA.P_mo_473307

/-! ### Part 1: Rapidly growing sequence and Liouville number -/

private def nSeq : ℕ → ℕ
  | 0 => 4
  | k + 1 => 2 * (nSeq k) ^ (k + 3)

private lemma nSeq_ge_four : ∀ k : ℕ, 4 ≤ nSeq k
  | 0 => le_rfl
  | k + 1 => by
      have hk := nSeq_ge_four k
      have h1 : 4 ≤ (nSeq k) ^ (k + 3) :=
        le_trans hk (Nat.le_self_pow (by omega) _)
      dsimp [nSeq]
      omega

private lemma nSeq_pos (k : ℕ) : 0 < nSeq k :=
  lt_of_lt_of_le (by omega) (nSeq_ge_four k)

private lemma nSeq_pos_real (k : ℕ) : (0 : ℝ) < (nSeq k : ℝ) :=
  Nat.cast_pos.2 (nSeq_pos k)

private lemma two_mul_nSeq_dvd_succ (k : ℕ) : 2 * nSeq k ∣ nSeq (k + 1) := by
  refine ⟨(nSeq k) ^ (k + 2), ?_⟩
  dsimp [nSeq]
  ring

private lemma two_mul_nSeq_dvd_of_lt {m k : ℕ} (h : m < k) : 2 * nSeq m ∣ nSeq k := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 h) with rfl | hlt
      · exact two_mul_nSeq_dvd_succ m
      · exact dvd_trans (ih hlt) (dvd_of_mul_left_dvd (two_mul_nSeq_dvd_succ k))

private lemma nSeq_dvd_of_le {m k : ℕ} (h : m ≤ k) : nSeq m ∣ nSeq k := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact dvd_rfl
  · exact dvd_of_mul_left_dvd (two_mul_nSeq_dvd_of_lt hlt)

private lemma two_mul_nSeq_le_succ (k : ℕ) : 2 * nSeq k ≤ nSeq (k + 1) :=
  Nat.le_of_dvd (nSeq_pos (k + 1)) (two_mul_nSeq_dvd_succ k)

private lemma nSeq_le_of_le {m k : ℕ} (h : m ≤ k) : nSeq m ≤ nSeq k :=
  Nat.le_of_dvd (nSeq_pos k) (nSeq_dvd_of_le h)

private lemma two_pow_mul_nSeq_le (k j : ℕ) : 2 ^ j * nSeq k ≤ nSeq (k + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
      calc
        2 ^ (j + 1) * nSeq k = 2 * (2 ^ j * nSeq k) := by ring
        _ ≤ 2 * nSeq (k + j) := Nat.mul_le_mul_left 2 ih
        _ ≤ nSeq (k + j + 1) := two_mul_nSeq_le_succ (k + j)

private lemma two_pow_le_nSeq (k : ℕ) : 2 ^ (k + 2) ≤ nSeq k := by
  have h := two_pow_mul_nSeq_le 0 k
  simpa [nSeq, pow_add] using h

private lemma summable_two_inv_pow : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) :=
  summable_geometric_of_lt_one (by positivity) (by norm_num)

private lemma summable_inv_nSeq : Summable (fun j : ℕ => ((nSeq j : ℝ))⁻¹) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) summable_two_inv_pow
  have h1 : (2 : ℝ) ^ j ≤ (nSeq j : ℝ) := by
    have hnat : 2 ^ j ≤ nSeq j := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (two_pow_le_nSeq j)
    exact_mod_cast hnat
  calc
    ((nSeq j : ℝ))⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := inv_anti₀ (by positivity) h1
    _ = (2 : ℝ)⁻¹ ^ j := by rw [inv_pow]

private noncomputable def α : ℝ := ∑' j : ℕ, ((nSeq j : ℝ))⁻¹

private noncomputable def alphaTail (k : ℕ) : ℝ := ∑' j : ℕ, ((nSeq (k + 1 + j) : ℝ))⁻¹

private def nSeqAlphaInt (k : ℕ) : ℕ := ∑ j ∈ Finset.range (k + 1), nSeq k / nSeq j

private lemma summable_alphaTail (k : ℕ) : Summable (fun j : ℕ => ((nSeq (k + 1 + j) : ℝ))⁻¹) := by
  simpa [Nat.add_comm] using (summable_nat_add_iff (k + 1)).2 summable_inv_nSeq

private lemma nSeq_mul_alpha_eq (k : ℕ) :
    (nSeq k : ℝ) * α = (nSeqAlphaInt k : ℝ) + (nSeq k : ℝ) * alphaTail k := by
  have hsplit : α = (∑ j ∈ Finset.range (k + 1), ((nSeq j : ℝ))⁻¹) + alphaTail k := by
    have h := summable_inv_nSeq.sum_add_tsum_nat_add (k + 1)
    simpa [α, alphaTail, Nat.add_comm] using h.symm
  rw [hsplit, mul_add, Finset.mul_sum]
  congr 1
  unfold nSeqAlphaInt
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hdvd : nSeq j ∣ nSeq k := nSeq_dvd_of_le hle
  have hpos : (nSeq j : ℝ) ≠ 0 := (nSeq_pos_real j).ne'
  rw [Nat.cast_div hdvd hpos, div_eq_mul_inv]

private lemma alphaTail_pos (k : ℕ) : 0 < alphaTail k := by
  have h0 : ((nSeq (k + 1 + 0) : ℝ))⁻¹ ≤ alphaTail k :=
    (summable_alphaTail k).le_tsum 0 (fun j _ => by positivity)
  exact lt_of_lt_of_le (inv_pos.2 (nSeq_pos_real (k + 1))) h0

private lemma nSeq_mul_alphaTail_le (k : ℕ) :
    (nSeq k : ℝ) * alphaTail k ≤ ((nSeq k : ℝ) ^ (k + 2))⁻¹ := by
  have htail : alphaTail k ≤ 2 * ((nSeq (k + 1) : ℝ))⁻¹ := by
    have hle : alphaTail k ≤ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ j * ((nSeq (k + 1) : ℝ))⁻¹ := by
      refine Summable.tsum_le_tsum (fun j => ?_) (summable_alphaTail k)
        (summable_two_inv_pow.mul_right _)
      have hnat : 2 ^ j * nSeq (k + 1) ≤ nSeq (k + 1 + j) := two_pow_mul_nSeq_le (k + 1) j
      have hreal : (2 : ℝ) ^ j * (nSeq (k + 1) : ℝ) ≤ (nSeq (k + 1 + j) : ℝ) := by
        exact_mod_cast hnat
      calc
        ((nSeq (k + 1 + j) : ℝ))⁻¹ ≤ ((2 : ℝ) ^ j * (nSeq (k + 1) : ℝ))⁻¹ :=
          inv_anti₀ (mul_pos (by positivity) (nSeq_pos_real (k + 1))) hreal
        _ = (2 : ℝ)⁻¹ ^ j * ((nSeq (k + 1) : ℝ))⁻¹ := by rw [mul_inv, inv_pow]
    have hgeom : (∑' j : ℕ, (2 : ℝ)⁻¹ ^ j * ((nSeq (k + 1) : ℝ))⁻¹) =
        2 * ((nSeq (k + 1) : ℝ))⁻¹ := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    linarith
  have hstep : (nSeq k : ℝ) * (2 * ((nSeq (k + 1) : ℝ))⁻¹) = ((nSeq k : ℝ) ^ (k + 2))⁻¹ := by
    have hnk : (nSeq k : ℝ) ≠ 0 := (nSeq_pos_real k).ne'
    have hsucc : (nSeq (k + 1) : ℝ) = 2 * (nSeq k : ℝ) ^ (k + 3) := by
      simp [nSeq]
    rw [hsucc]
    field_simp [hnk]
    ring
  calc
    (nSeq k : ℝ) * alphaTail k ≤ (nSeq k : ℝ) * (2 * ((nSeq (k + 1) : ℝ))⁻¹) :=
      mul_le_mul_of_nonneg_left htail (nSeq_pos_real k).le
    _ = ((nSeq k : ℝ) ^ (k + 2))⁻¹ := hstep

private lemma nat_mul_alpha_ne_int {m : ℕ} (hm : 0 < m) (z : ℤ) :
    (m : ℝ) * α ≠ (z : ℝ) := by
  intro heq
  have hm_lt : m < nSeq m := by
    have hpow : m < 2 ^ (m + 2) := lt_trans (Nat.lt_two_pow_self)
      (Nat.pow_lt_pow_right (by omega) (by omega))
    exact lt_of_lt_of_le hpow (two_pow_le_nSeq m)
  have h1 : (m : ℝ) * ((nSeq m : ℝ) * alphaTail m) =
      ((nSeq m : ℤ) * z - (m : ℤ) * (nSeqAlphaInt m : ℤ) : ℤ) := by
    have hmul : (nSeq m : ℝ) * ((m : ℝ) * α) = (nSeq m : ℝ) * (z : ℝ) := by rw [heq]
    have h2 := nSeq_mul_alpha_eq m
    push_cast
    linear_combination hmul - (m : ℝ) * h2
  set d : ℤ := (nSeq m : ℤ) * z - (m : ℤ) * (nSeqAlphaInt m : ℤ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    rw [← h1]
    exact mul_pos (Nat.cast_pos.2 hm) (mul_pos (nSeq_pos_real m) (alphaTail_pos m))
  have hd_lt_one : (d : ℝ) < 1 := by
    rw [← h1]
    have hbound := nSeq_mul_alphaTail_le m
    have hpow_le : (nSeq m : ℝ) ≤ (nSeq m : ℝ) ^ (m + 2) := by
      have h1' : (1 : ℝ) ≤ (nSeq m : ℝ) := by exact_mod_cast le_trans (by omega) (nSeq_ge_four m)
      exact le_self_pow₀ h1' (by omega)
    have hinv : ((nSeq m : ℝ) ^ (m + 2))⁻¹ ≤ ((nSeq m : ℝ))⁻¹ :=
      inv_anti₀ (nSeq_pos_real m) hpow_le
    calc
      (m : ℝ) * ((nSeq m : ℝ) * alphaTail m) ≤ (m : ℝ) * ((nSeq m : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (le_trans hbound hinv) (Nat.cast_nonneg m)
      _ < (nSeq m : ℝ) * ((nSeq m : ℝ))⁻¹ := by
        exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 hm_lt) (inv_pos.2 (nSeq_pos_real m))
      _ = 1 := mul_inv_cancel₀ (nSeq_pos_real m).ne'
  have hd_ge_one : (1 : ℤ) ≤ d := Int.cast_pos.1 hd_pos
  have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge_one
  linarith

/-! ### Part 2: Nowhere-differentiable 1-periodic continuous function ψ -/

private noncomputable def ψTerm (k : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ k * Real.cos (2 * Real.pi * (nSeq k : ℝ) * t)

private noncomputable def ψ (t : ℝ) : ℝ := ∑' k : ℕ, ψTerm k t

private lemma norm_ψTerm_le (k : ℕ) (t : ℝ) : ‖ψTerm k t‖ ≤ (2 : ℝ)⁻¹ ^ k := by
  rw [ψTerm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private lemma summable_ψTerm (t : ℝ) : Summable (fun k : ℕ => ψTerm k t) :=
  Summable.of_norm_bounded summable_two_inv_pow (fun k => norm_ψTerm_le k t)

private lemma abs_cos_sub_cos_le_abs (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.cos)
    (fun z _ => Real.differentiableAt_cos)
    (fun z _ => by rw [Real.deriv_cos, norm_neg, Real.norm_eq_abs]; exact Real.abs_sin_le_one z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

private lemma not_differentiableAt_ψ (t : ℝ) : ¬ DifferentiableAt ℝ ψ t := by
  intro hdiff
  set L : ℝ := deriv ψ t
  have hL : HasDerivAt ψ L t := hdiff.hasDerivAt
  have hev := (hasDerivAt_iff_isLittleO.1 hL).bound zero_lt_one
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδpos, hδ⟩
  set R : ℕ := max (Nat.ceil (|L| + 1) + 1) (Nat.ceil (1 / δ) + 1)
  set m : ℕ := R + 1
  set M : ℝ := (nSeq m : ℝ)
  have hMpos : 0 < M := nSeq_pos_real m
  set p : ℤ := ⌊2 * M * t⌋
  set a : ℝ := (p : ℝ) / (2 * M)
  set b : ℝ := ((p : ℝ) + 1) / (2 * M)
  have ha_le : a ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    have := Int.floor_le (2 * M * t)
    linarith
  have ht_lt_b : t < b := by
    rw [lt_div_iff₀ (by positivity)]
    have := Int.lt_floor_add_one (2 * M * t)
    linarith
  have hba : b - a = (2 * M)⁻¹ := by
    dsimp [a, b]
    field_simp [hMpos.ne']
    ring
  have hba_pos : 0 < b - a := by rw [hba]; positivity
  have hba_lt_δ : b - a < δ := by
    have hR_le : (1 / δ) < (R : ℝ) := by
      have h1 : Nat.ceil (1 / δ) + 1 ≤ R := le_max_right _ _
      have h2 : (Nat.ceil (1 / δ) : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_succ_le h1
      exact lt_of_le_of_lt (Nat.le_ceil _) h2
    have hRM : (R : ℝ) < 2 * M := by
      have h1 : R < 2 ^ (m + 2) := lt_trans Nat.lt_two_pow_self
        (Nat.pow_lt_pow_right (by omega) (by omega))
      have h2 : R < nSeq m := lt_of_lt_of_le h1 (two_pow_le_nSeq m)
      have h3 : (R : ℝ) < M := Nat.cast_lt.2 h2
      linarith
    have h1 : 1 / δ < 2 * M := lt_trans hR_le hRM
    rw [hba, inv_lt_iff_one_lt_mul₀ (by positivity)]
    have h2 : 1 < δ * (2 * M) := by
      have := (div_lt_iff₀ hδpos).1 h1
      linarith
    linarith
  have hupper : |ψ b - ψ a| ≤ (|L| + 1) * (b - a) := by
    have ha_dist : dist a t < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    have hb_dist : dist b t < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    have hda := hδ ha_dist
    have hdb := hδ hb_dist
    simp only [Real.norm_eq_abs, one_mul, smul_eq_mul] at hda hdb
    have htri : |ψ b - ψ a - (b - a) * L| ≤ b - a := by
      have hsub : ψ b - ψ a - (b - a) * L =
          (ψ b - ψ t - (b - t) * L) - (ψ a - ψ t - (a - t) * L) := by ring
      rw [hsub]
      calc
        |(ψ b - ψ t - (b - t) * L) - (ψ a - ψ t - (a - t) * L)|
            ≤ |ψ b - ψ t - (b - t) * L| + |ψ a - ψ t - (a - t) * L| := abs_sub _ _
        _ ≤ |b - t| + |a - t| := add_le_add hdb hda
        _ = (b - t) + (t - a) := by
          rw [abs_of_pos (by linarith), abs_of_nonpos (by linarith)]
          ring
        _ = b - a := by ring
    calc
      |ψ b - ψ a| = |(ψ b - ψ a - (b - a) * L) + (b - a) * L| := by ring_nf
      _ ≤ |ψ b - ψ a - (b - a) * L| + |(b - a) * L| := abs_add_le _ _
      _ ≤ (b - a) + (b - a) * |L| := by
        rw [abs_mul, abs_of_pos hba_pos]
        linarith [htri]
      _ = (|L| + 1) * (b - a) := by ring
  have hsplit : ψ b - ψ a = ∑ k ∈ Finset.range (m + 1), (ψTerm k b - ψTerm k a) := by
    have hdiff_sum : ψ b - ψ a = ∑' k : ℕ, (ψTerm k b - ψTerm k a) :=
      ((summable_ψTerm b).tsum_sub (summable_ψTerm a)).symm
    have hs : Summable (fun k : ℕ => ψTerm k b - ψTerm k a) :=
      (summable_ψTerm b).sub (summable_ψTerm a)
    rw [hdiff_sum, ← hs.sum_add_tsum_nat_add (m + 1)]
    have htail_zero : (∑' j : ℕ, (ψTerm (j + (m + 1)) b - ψTerm (j + (m + 1)) a)) = 0 := by
      have hfun0 : (fun j : ℕ => ψTerm (j + (m + 1)) b - ψTerm (j + (m + 1)) a) = 0 := by
        funext j
        have hlt : m < j + (m + 1) := by omega
        rcases two_mul_nSeq_dvd_of_lt hlt with ⟨q, hq⟩
        have hq_real : (nSeq (j + (m + 1)) : ℝ) = (2 * M) * (q : ℝ) := by
          dsimp [M]
          exact_mod_cast hq
        have harg_b : 2 * Real.pi * (nSeq (j + (m + 1)) : ℝ) * b =
            0 + ((p + 1) * (q : ℤ) : ℤ) * (2 * Real.pi) := by
          rw [hq_real]
          dsimp [b]
          push_cast
          field_simp [hMpos.ne']
          ring
        have harg_a : 2 * Real.pi * (nSeq (j + (m + 1)) : ℝ) * a =
            0 + (p * (q : ℤ) : ℤ) * (2 * Real.pi) := by
          rw [hq_real]
          dsimp [a]
          push_cast
          field_simp [hMpos.ne']
          ring
        dsimp [ψTerm]
        rw [harg_b, harg_a, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, sub_self]
      rw [hfun0]
      exact tsum_zero
    rw [htail_zero, add_zero]
  rw [Finset.sum_range_succ] at hsplit
  have hm_term : |ψTerm m b - ψTerm m a| = 2 * (2 : ℝ)⁻¹ ^ m := by
    have harg_a : 2 * Real.pi * (nSeq m : ℝ) * a = (p : ℝ) * Real.pi := by
      dsimp [a, M]
      field_simp [(nSeq_pos_real m).ne']
    have harg_b : 2 * Real.pi * (nSeq m : ℝ) * b = ((p + 1 : ℤ) : ℝ) * Real.pi := by
      dsimp [b, M]
      push_cast
      field_simp [(nSeq_pos_real m).ne']
    dsimp [ψTerm]
    rw [harg_a, harg_b, Real.cos_int_mul_pi, Real.cos_int_mul_pi, zpow_add_one₀ (by norm_num)]
    have hfac : (2 : ℝ)⁻¹ ^ m * ((-1 : ℝ) ^ p * (-1 : ℝ)) - (2 : ℝ)⁻¹ ^ m * (-1 : ℝ) ^ p =
        -(2 * (2 : ℝ)⁻¹ ^ m) * (-1 : ℝ) ^ p := by ring
    rw [hfac, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
  have hprev_bound : |∑ k ∈ Finset.range m, (ψTerm k b - ψTerm k a)| ≤
      (m : ℝ) * (2 * Real.pi) * (nSeq R : ℝ) * (b - a) := by
    calc
      |∑ k ∈ Finset.range m, (ψTerm k b - ψTerm k a)|
          ≤ ∑ k ∈ Finset.range m, |ψTerm k b - ψTerm k a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range m, (2 * Real.pi * (nSeq R : ℝ) * (b - a)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkle : k ≤ R := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have hnk_le : (nSeq k : ℝ) ≤ (nSeq R : ℝ) := by exact_mod_cast nSeq_le_of_le hkle
        have h2pow : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        dsimp [ψTerm]
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        have hcos : |Real.cos (2 * Real.pi * (nSeq k : ℝ) * b) -
            Real.cos (2 * Real.pi * (nSeq k : ℝ) * a)| ≤
            2 * Real.pi * (nSeq k : ℝ) * (b - a) := by
          have h1 := abs_cos_sub_cos_le_abs (2 * Real.pi * (nSeq k : ℝ) * b)
            (2 * Real.pi * (nSeq k : ℝ) * a)
          have h2 : 2 * Real.pi * (nSeq k : ℝ) * b - 2 * Real.pi * (nSeq k : ℝ) * a =
              2 * Real.pi * (nSeq k : ℝ) * (b - a) := by ring
          rw [h2, abs_of_pos (mul_pos (mul_pos (by positivity) (nSeq_pos_real k)) hba_pos)] at h1
          exact h1
        calc
          (2 : ℝ)⁻¹ ^ k * |Real.cos (2 * Real.pi * (nSeq k : ℝ) * b) -
              Real.cos (2 * Real.pi * (nSeq k : ℝ) * a)|
              ≤ 1 * (2 * Real.pi * (nSeq k : ℝ) * (b - a)) :=
            mul_le_mul h2pow hcos (abs_nonneg _) zero_le_one
          _ ≤ 2 * Real.pi * (nSeq R : ℝ) * (b - a) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnk_le (by positivity)) hba_pos.le
      _ = (m : ℝ) * (2 * Real.pi) * (nSeq R : ℝ) * (b - a) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  have hlower : (4 * (2 : ℝ)⁻¹ ^ m * M - (m : ℝ) * (2 * Real.pi) * (nSeq R : ℝ)) * (b - a) ≤
      |ψ b - ψ a| := by
    have h2 : 2 * (2 : ℝ)⁻¹ ^ m = (4 * (2 : ℝ)⁻¹ ^ m * M) * (b - a) := by
      rw [hba]
      field_simp [hMpos.ne']
      ring
    have htri : |ψTerm m b - ψTerm m a| - |∑ k ∈ Finset.range m, (ψTerm k b - ψTerm k a)| ≤
        |ψ b - ψ a| := by
      rw [hsplit]
      have h1 := abs_sub_abs_le_abs_add (ψTerm m b - ψTerm m a)
        (∑ k ∈ Finset.range m, (ψTerm k b - ψTerm k a))
      rw [add_comm] at h1
      linarith
    linarith [hm_term, hprev_bound, h2]
  have hgap : (R : ℝ) ≤ 4 * (2 : ℝ)⁻¹ ^ m * M - (m : ℝ) * (2 * Real.pi) * (nSeq R : ℝ) := by
    have hNR : (4 : ℝ) ≤ (nSeq R : ℝ) := by exact_mod_cast nSeq_ge_four R
    have hM_eq : M = 2 * (nSeq R : ℝ) ^ (R + 3) := by
      dsimp [M, m, nSeq]
      push_cast
      ring
    have hfirst : 64 * (2 : ℝ) ^ R * (nSeq R : ℝ) ≤ 4 * (2 : ℝ)⁻¹ ^ m * M := by
      rw [hM_eq]
      have hpow_ge : (2 : ℝ) ^ R ≤ ((nSeq R : ℝ) / 2) ^ R :=
        pow_le_pow_left₀ (by positivity) (by linarith) R
      have hsq : 16 ≤ (nSeq R : ℝ) ^ 2 := by nlinarith
      have hrew : 4 * (2 : ℝ)⁻¹ ^ (R + 1) * (2 * (nSeq R : ℝ) ^ (R + 3)) =
          4 * ((nSeq R : ℝ) / 2) ^ R * (nSeq R : ℝ) ^ 2 * (nSeq R : ℝ) := by
        rw [div_pow, inv_pow, pow_succ, pow_add]
        field_simp
      dsimp [m]
      rw [hrew]
      have h16 : (4 : ℝ) * (2 : ℝ) ^ R * 16 ≤ 4 * ((nSeq R : ℝ) / 2) ^ R * (nSeq R : ℝ) ^ 2 := by
        have h1 : 4 * (2 : ℝ) ^ R ≤ 4 * ((nSeq R : ℝ) / 2) ^ R := by linarith
        exact mul_le_mul h1 hsq (by norm_num) (by positivity)
      have hmul := mul_le_mul_of_nonneg_right h16 (nSeq_pos_real R).le
      linarith
    have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ R := by
      have hnat : R + 1 ≤ 2 ^ R := Nat.succ_le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have hsecond : (m : ℝ) * (2 * Real.pi) * (nSeq R : ℝ) ≤ 8 * (2 : ℝ) ^ R * (nSeq R : ℝ) := by
      have h1 : (m : ℝ) * (2 * Real.pi) ≤ (2 : ℝ) ^ R * 8 :=
        mul_le_mul hm_le_pow hpi (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (nSeq_pos_real R).le
      linarith
    have hR_le_pow : (R : ℝ) ≤ (2 : ℝ) ^ R := by
      have hnat : R ≤ 2 ^ R := le_of_lt Nat.lt_two_pow_self
      exact_mod_cast hnat
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)) R]
  have hL_lt_R : |L| + 1 < (R : ℝ) := by
    have h1 : Nat.ceil (|L| + 1) + 1 ≤ R := le_max_left _ _
    have h2 : (Nat.ceil (|L| + 1) : ℝ) < (R : ℝ) := by exact_mod_cast Nat.lt_of_succ_le h1
    exact lt_of_le_of_lt (Nat.le_ceil _) h2
  have hcontra : (R : ℝ) * (b - a) ≤ (|L| + 1) * (b - a) :=
    le_trans (mul_le_mul_of_nonneg_right hgap hba_pos.le) (le_trans hlower hupper)
  have hR_le_L : (R : ℝ) ≤ |L| + 1 := le_of_mul_le_mul_right hcontra hba_pos
  linarith

/-! ### Part 3: Smooth coboundary φ(t) = ψ(t + α) - ψ(t) -/

private noncomputable def φ (t : ℝ) : ℝ := ψ (t + α) - ψ t

private noncomputable def φDerivTerm (m k : ℕ) (t : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ k * (2 * Real.pi * (nSeq k : ℝ)) ^ m *
    (Real.cos (2 * Real.pi * (nSeq k : ℝ) * (t + α) + (m : ℝ) * (Real.pi / 2)) -
     Real.cos (2 * Real.pi * (nSeq k : ℝ) * t + (m : ℝ) * (Real.pi / 2)))

private noncomputable def φDeriv (m : ℕ) (t : ℝ) : ℝ := ∑' k : ℕ, φDerivTerm m k t

private noncomputable def φBound (m k : ℕ) : ℝ :=
  (2 * Real.pi) ^ (m + 1) * (2 : ℝ)⁻¹ ^ k * ((nSeq k : ℝ) ^ m / (nSeq k : ℝ) ^ (k + 2))

private lemma norm_φDerivTerm_le (m k : ℕ) (t : ℝ) :
    ‖φDerivTerm m k t‖ ≤ φBound m k := by
  have hshift : 2 * Real.pi * (nSeq k : ℝ) * (t + α) + (m : ℝ) * (Real.pi / 2) =
      (2 * Real.pi * (nSeq k : ℝ) * t + (m : ℝ) * (Real.pi / 2) +
        2 * Real.pi * ((nSeq k : ℝ) * alphaTail k)) +
      (nSeqAlphaInt k : ℕ) * (2 * Real.pi) := by
    have hmul := nSeq_mul_alpha_eq k
    linear_combination 2 * Real.pi * hmul
  rw [φDerivTerm, hshift, Real.cos_add_nat_mul_two_pi, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hcos : |Real.cos (2 * Real.pi * (nSeq k : ℝ) * t + (m : ℝ) * (Real.pi / 2) +
        2 * Real.pi * ((nSeq k : ℝ) * alphaTail k)) -
      Real.cos (2 * Real.pi * (nSeq k : ℝ) * t + (m : ℝ) * (Real.pi / 2))| ≤
      2 * Real.pi * ((nSeq k : ℝ) ^ (k + 2))⁻¹ := by
    have h1 := abs_cos_sub_cos_le_abs
      (2 * Real.pi * (nSeq k : ℝ) * t + (m : ℝ) * (Real.pi / 2) +
        2 * Real.pi * ((nSeq k : ℝ) * alphaTail k))
      (2 * Real.pi * (nSeq k : ℝ) * t + (m : ℝ) * (Real.pi / 2))
    have h2 : (2 * Real.pi * (nSeq k : ℝ) * t + (m : ℝ) * (Real.pi / 2) +
        2 * Real.pi * ((nSeq k : ℝ) * alphaTail k)) -
      (2 * Real.pi * (nSeq k : ℝ) * t + (m : ℝ) * (Real.pi / 2)) =
        2 * Real.pi * ((nSeq k : ℝ) * alphaTail k) := by ring
    rw [h2, abs_of_pos (mul_pos (by positivity) (mul_pos (nSeq_pos_real k) (alphaTail_pos k)))] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left (nSeq_mul_alphaTail_le k) (by positivity))
  calc
    (2 : ℝ)⁻¹ ^ k * (2 * Real.pi * (nSeq k : ℝ)) ^ m *
        |Real.cos (2 * Real.pi * (nSeq k : ℝ) * t + (m : ℝ) * (Real.pi / 2) +
          2 * Real.pi * ((nSeq k : ℝ) * alphaTail k)) -
         Real.cos (2 * Real.pi * (nSeq k : ℝ) * t + (m : ℝ) * (Real.pi / 2))|
        ≤ (2 : ℝ)⁻¹ ^ k * (2 * Real.pi * (nSeq k : ℝ)) ^ m *
          (2 * Real.pi * ((nSeq k : ℝ) ^ (k + 2))⁻¹) :=
      mul_le_mul_of_nonneg_left hcos (by positivity)
    _ = φBound m k := by
      dsimp [φBound]
      rw [mul_pow, pow_succ, div_eq_mul_inv]
      ring

private lemma summable_φBound (m : ℕ) : Summable (φBound m) := by
  have hs : Summable (fun k : ℕ => (2 * Real.pi) ^ (m + 1) * (2 : ℝ)⁻¹ ^ k) :=
    summable_two_inv_pow.mul_left _
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [Filter.eventually_ge_atTop m] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [φBound]; positivity)]
  dsimp [φBound]
  have h1 : (1 : ℝ) ≤ (nSeq k : ℝ) := by exact_mod_cast le_trans (by omega) (nSeq_ge_four k)
  have hpow : (nSeq k : ℝ) ^ m ≤ (nSeq k : ℝ) ^ (k + 2) :=
    pow_le_pow_right₀ h1 (by omega)
  have hdiv : (nSeq k : ℝ) ^ m / (nSeq k : ℝ) ^ (k + 2) ≤ 1 :=
    (div_le_one (by positivity)).2 hpow
  exact mul_le_of_le_one_right (by positivity) hdiv

private lemma summable_φDerivTerm (m : ℕ) (t : ℝ) : Summable (fun k => φDerivTerm m k t) :=
  Summable.of_norm_bounded (summable_φBound m) (fun k => norm_φDerivTerm_le m k t)

private lemma φDeriv_zero : φDeriv 0 = φ := by
  funext t
  dsimp [φDeriv, φ, ψ]
  rw [← (summable_ψTerm (t + α)).tsum_sub (summable_ψTerm t)]
  refine tsum_congr fun k => ?_
  dsimp [φDerivTerm, ψTerm]
  ring

private lemma hasDerivAt_cos_linear (c θ t : ℝ) :
    HasDerivAt (fun x => Real.cos (c * x + θ)) (c * Real.cos (c * t + (θ + Real.pi / 2))) t := by
  have hlin : HasDerivAt (fun x => c * x + θ) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).add_const θ
  have hcomp : HasDerivAt (Real.cos ∘ fun x => c * x + θ) (-Real.sin (c * t + θ) * c) t :=
    (Real.hasDerivAt_cos (c * t + θ)).comp t hlin
  have hval : -Real.sin (c * t + θ) * c = c * Real.cos (c * t + (θ + Real.pi / 2)) := by
    rw [← add_assoc, Real.cos_add_pi_div_two]
    ring
  rw [hval] at hcomp
  exact hcomp

private lemma hasDerivAt_φDerivTerm (m k : ℕ) (t : ℝ) :
    HasDerivAt (φDerivTerm m k) (φDerivTerm (m + 1) k t) t := by
  set c : ℝ := 2 * Real.pi * (nSeq k : ℝ)
  set θ : ℝ := (m : ℝ) * (Real.pi / 2)
  have h1 : HasDerivAt (fun x => Real.cos (c * x + (c * α + θ)))
      (c * Real.cos (c * t + ((c * α + θ) + Real.pi / 2))) t :=
    hasDerivAt_cos_linear c (c * α + θ) t
  have h2 : HasDerivAt (fun x => Real.cos (c * x + θ))
      (c * Real.cos (c * t + (θ + Real.pi / 2))) t :=
    hasDerivAt_cos_linear c θ t
  have hsub := (h1.sub h2).const_mul ((2 : ℝ)⁻¹ ^ k * c ^ m)
  have hfun : (fun y => (2 : ℝ)⁻¹ ^ k * c ^ m *
      ((fun x => Real.cos (c * x + (c * α + θ))) - fun x => Real.cos (c * x + θ)) y) =
      φDerivTerm m k := by
    funext x
    dsimp [φDerivTerm, c, θ]
    ring_nf
  have hder : (2 : ℝ)⁻¹ ^ k * c ^ m *
      (c * Real.cos (c * t + (c * α + θ + Real.pi / 2)) -
       c * Real.cos (c * t + (θ + Real.pi / 2))) = φDerivTerm (m + 1) k t := by
    dsimp [φDerivTerm, c, θ]
    push_cast
    rw [pow_succ]
    have ha1 : 2 * Real.pi * (nSeq k : ℝ) * (t + α) + ((m : ℝ) + 1) * (Real.pi / 2) =
        2 * Real.pi * (nSeq k : ℝ) * t +
          (2 * Real.pi * (nSeq k : ℝ) * α + (m : ℝ) * (Real.pi / 2) + Real.pi / 2) := by ring
    have ha2 : 2 * Real.pi * (nSeq k : ℝ) * t + ((m : ℝ) + 1) * (Real.pi / 2) =
        2 * Real.pi * (nSeq k : ℝ) * t + ((m : ℝ) * (Real.pi / 2) + Real.pi / 2) := by ring
    rw [ha1, ha2]
    ring
  rw [hfun, hder] at hsub
  exact hsub

private lemma hasDerivAt_φDeriv (m : ℕ) (t : ℝ) :
    HasDerivAt (φDeriv m) (φDeriv (m + 1) t) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsum : ∀ h : ℝ, h⁻¹ • (φDeriv m (t + h) - φDeriv m t) =
      ∑' k : ℕ, h⁻¹ • (φDerivTerm m k (t + h) - φDerivTerm m k t) := by
    intro h
    change h⁻¹ * (∑' k : ℕ, φDerivTerm m k (t + h) - ∑' k : ℕ, φDerivTerm m k t) =
      ∑' k : ℕ, h⁻¹ * (φDerivTerm m k (t + h) - φDerivTerm m k t)
    rw [← (summable_φDerivTerm m (t + h)).tsum_sub (summable_φDerivTerm m t), ← tsum_mul_left]
  simp_rw [hsum]
  refine tendsto_tsum_of_dominated_convergence (summable_φBound (m + 1)) (fun k => ?_) ?_
  · exact hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_φDerivTerm m k t)
  · filter_upwards [self_mem_nhdsWithin] with h hh k
    have hhne : h ≠ 0 := hh
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := φDerivTerm m k)
      (fun x _ => (hasDerivAt_φDerivTerm m k x).differentiableAt)
      (fun x _ => by
        rw [(hasDerivAt_φDerivTerm m k x).deriv]
        exact norm_φDerivTerm_le (m + 1) k x)
      convex_univ (Set.mem_univ t) (Set.mem_univ (t + h))
    rw [add_sub_cancel_left] at hmvt
    rw [norm_smul, norm_inv]
    calc
      ‖h‖⁻¹ * ‖φDerivTerm m k (t + h) - φDerivTerm m k t‖
          ≤ ‖h‖⁻¹ * (φBound (m + 1) k * ‖h‖) :=
        mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 (norm_nonneg h))
      _ = φBound (m + 1) k := by
        field_simp [norm_ne_zero_iff.2 hhne]

private lemma contDiff_nat_φDeriv : ∀ (n m : ℕ), ContDiff ℝ (n : ℕ) (φDeriv m)
  | 0, m => contDiff_zero.2 (continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_φDeriv m t).continuousAt)
  | n + 1, m => by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hasDerivAt_φDeriv m t).differentiableAt, fun h => by simp at h, ?_⟩
      have hderiv : deriv (φDeriv m) = φDeriv (m + 1) := by
        funext t
        exact (hasDerivAt_φDeriv m t).deriv
      rw [hderiv]
      exact contDiff_nat_φDeriv n (m + 1)

private lemma contDiff_φ : ContDiff ℝ (⊤ : ℕ∞) φ := by
  rw [← φDeriv_zero]
  exact contDiff_infty.2 fun n => contDiff_nat_φDeriv n 0

/-! ### Part 4: Lifting to ℂ \ {0}, smooth diffeomorphisms, homeomorphism, and dense orbits -/

private noncomputable def circleMap (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

private lemma norm_circleMap (t : ℝ) : ‖circleMap t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma circleMap_ne_zero (t : ℝ) : circleMap t ≠ 0 :=
  Complex.exp_ne_zero _

private lemma circleMap_add (s t : ℝ) : circleMap (s + t) = circleMap s * circleMap t := by
  dsimp [circleMap]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma circleMap_add_int (t : ℝ) (z : ℤ) : circleMap (t + z) = circleMap t := by
  rw [circleMap_add]
  have hz : circleMap (z : ℝ) = 1 := by
    dsimp [circleMap]
    have h1 : ((2 * Real.pi * (z : ℝ) : ℝ) : ℂ) * Complex.I =
        (z : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  rw [hz, mul_one]

private lemma circleMap_pow (t : ℝ) (n : ℕ) : (circleMap t) ^ n = circleMap ((n : ℝ) * t) := by
  dsimp [circleMap]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma norm_circleMap_sub_le (x y : ℝ) :
    ‖circleMap x - circleMap y‖ ≤ 4 * Real.pi * |x - y| := by
  have hcos : |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)| ≤
      2 * Real.pi * |x - y| := by
    have h1 := abs_cos_sub_cos_le_abs (2 * Real.pi * x) (2 * Real.pi * y)
    have h2 : 2 * Real.pi * x - 2 * Real.pi * y = 2 * Real.pi * (x - y) := by ring
    rwa [h2, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)] at h1
  have hsin : |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)| ≤
      2 * Real.pi * |x - y| := by
    rw [← Real.cos_sub_pi_div_two (2 * Real.pi * x), ← Real.cos_sub_pi_div_two (2 * Real.pi * y)]
    have h1 := abs_cos_sub_cos_le_abs (2 * Real.pi * x - Real.pi / 2)
      (2 * Real.pi * y - Real.pi / 2)
    have h2 : (2 * Real.pi * x - Real.pi / 2) - (2 * Real.pi * y - Real.pi / 2) =
        2 * Real.pi * (x - y) := by ring
    rwa [h2, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)] at h1
  have hsplit : circleMap x - circleMap y =
      ((Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y) : ℝ) : ℂ) * Complex.I := by
    dsimp [circleMap]
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    push_cast
    ring
  rw [hsplit]
  calc
    ‖((Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y) : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y) : ℝ) : ℂ)‖ +
          ‖((Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y) : ℝ) : ℂ) * Complex.I‖ :=
      norm_add_le _ _
    _ = |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)| +
        |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * Real.pi * |x - y| + 2 * Real.pi * |x - y| := add_le_add hcos hsin
    _ = 4 * Real.pi * |x - y| := by ring

private noncomputable def ΨTerm (k : ℕ) (z : ℂ) : ℝ :=
  (2 : ℝ)⁻¹ ^ k * (((z / (‖z‖ : ℂ)) ^ nSeq k).re)

private noncomputable def Ψ (z : ℂ) : ℝ := ∑' k : ℕ, ΨTerm k z

private lemma norm_unit_div_le (z : ℂ) : ‖z / (‖z‖ : ℂ)‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.2 hz),
      div_self (norm_ne_zero_iff.2 hz)]

private lemma norm_ΨTerm_le (k : ℕ) (z : ℂ) : ‖ΨTerm k z‖ ≤ (2 : ℝ)⁻¹ ^ k := by
  rw [ΨTerm, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)]
  have hre : |((z / (‖z‖ : ℂ)) ^ nSeq k).re| ≤ 1 := by
    calc
      |((z / (‖z‖ : ℂ)) ^ nSeq k).re| ≤ ‖(z / (‖z‖ : ℂ)) ^ nSeq k‖ := Complex.abs_re_le_norm _
      _ = ‖z / (‖z‖ : ℂ)‖ ^ nSeq k := norm_pow _ _
      _ ≤ 1 ^ nSeq k := pow_le_pow_left₀ (norm_nonneg _) (norm_unit_div_le z) _
      _ = 1 := one_pow _
  exact mul_le_of_le_one_right (by positivity) hre

private lemma continuous_Ψ_sub : Continuous (fun z : PuncturedPlane => Ψ z.1) := by
  refine continuous_tsum (fun k => ?_) summable_two_inv_pow (fun k z => norm_ΨTerm_le k z.1)
  have hne : ∀ z : PuncturedPlane, ((‖z.1‖ : ℝ) : ℂ) ≠ 0 := fun z =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)
  have hdiv : Continuous (fun z : PuncturedPlane => z.1 / ((‖z.1‖ : ℝ) : ℂ)) :=
    continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm) hne
  exact continuous_const.mul (Complex.continuous_re.comp (hdiv.pow (nSeq k)))

private lemma Ψ_pos_mul {c : ℝ} (hc : 0 < c) (z : ℂ) : Ψ ((c : ℂ) * z) = Ψ z := by
  dsimp [Ψ]
  refine tsum_congr fun k => ?_
  dsimp [ΨTerm]
  have hnorm : ‖(c : ℂ) * z‖ = c * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hdiv : ((c : ℂ) * z) / (‖(c : ℂ) * z‖ : ℂ) = z / (‖z‖ : ℂ) := by
    rw [hnorm, Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc.ne')]
  rw [hdiv]

private lemma Ψ_of_unit_eq_circleMap {z : ℂ} {t : ℝ} (h : z / (‖z‖ : ℂ) = circleMap t) :
    Ψ z = ψ t := by
  dsimp [Ψ, ψ]
  refine tsum_congr fun k => ?_
  dsimp [ΨTerm, ψTerm]
  rw [h, circleMap_pow]
  dsimp [circleMap]
  rw [Complex.exp_ofReal_mul_I_re]
  ring_nf

private noncomputable def rot : ℂ := circleMap α

private lemma norm_rot : ‖rot‖ = 1 := norm_circleMap α

private lemma rot_ne_zero : rot ≠ 0 := circleMap_ne_zero α

private noncomputable def Φ (z : ℂ) : ℝ := Ψ (rot * z) - Ψ z

private lemma Φ_pos_mul {c : ℝ} (hc : 0 < c) (z : ℂ) : Φ ((c : ℂ) * z) = Φ z := by
  dsimp [Φ]
  have hcomm : rot * ((c : ℂ) * z) = (c : ℂ) * (rot * z) := by ring
  rw [hcomm, Ψ_pos_mul hc, Ψ_pos_mul hc]

private lemma Φ_of_unit_eq_circleMap {z : ℂ} {t : ℝ} (h : z / (‖z‖ : ℂ) = circleMap t) :
    Φ z = φ t := by
  dsimp [Φ, φ]
  have hrot : (rot * z) / (‖rot * z‖ : ℂ) = circleMap (t + α) := by
    rw [norm_mul, norm_rot, one_mul, mul_div_assoc, h]
    dsimp [rot]
    rw [circleMap_add, mul_comm]
  rw [Ψ_of_unit_eq_circleMap hrot, Ψ_of_unit_eq_circleMap h]

private lemma unit_eq_exp_arctan {w : ℂ} (hw : 0 < w.re) :
    w / (‖w‖ : ℂ) = Complex.exp ((Real.arctan (w.im / w.re) : ℝ) * Complex.I) := by
  have hwne : w ≠ 0 := fun h => by simp [h] at hw
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.2 hwne
  have hsqrt : w.re * Real.sqrt (1 + (w.im / w.re) ^ 2) = ‖w‖ := by
    have h2 : w.re ^ 2 * (1 + (w.im / w.re) ^ 2) = Complex.normSq w := by
      rw [Complex.normSq_apply]
      field_simp [hw.ne']
    calc
      w.re * Real.sqrt (1 + (w.im / w.re) ^ 2)
          = Real.sqrt (w.re ^ 2) * Real.sqrt (1 + (w.im / w.re) ^ 2) := by
            rw [Real.sqrt_sq hw.le]
      _ = Real.sqrt (w.re ^ 2 * (1 + (w.im / w.re) ^ 2)) :=
            (Real.sqrt_mul (sq_nonneg w.re) _).symm
      _ = Real.sqrt (Complex.normSq w) := by rw [h2]
      _ = ‖w‖ := by rw [Complex.norm_def]
  have hsqrt_eq : Real.sqrt (1 + (w.im / w.re) ^ 2) = ‖w‖ / w.re := by
    rw [eq_div_iff hw.ne']
    linarith
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_arctan, Complex.div_ofReal_re, hsqrt_eq]
    field_simp [hnorm_pos.ne', hw.ne']
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arctan, Complex.div_ofReal_im, hsqrt_eq]
    field_simp [hnorm_pos.ne', hw.ne']

private noncomputable def localAngle (z₀ z : ℂ) : ℝ :=
  Complex.arg z₀ / (2 * Real.pi) + Real.arctan ((z / z₀).im / (z / z₀).re) / (2 * Real.pi)

private lemma unit_eq_circleMap_localAngle {z₀ z : ℂ} (hz₀ : z₀ ≠ 0) (hre : 0 < (z / z₀).re) :
    z / (‖z‖ : ℂ) = circleMap (localAngle z₀ z) := by
  have hz_ne : z ≠ 0 := by
    intro hz
    simp [hz] at hre
  have hz₀_unit : z₀ / (‖z₀‖ : ℂ) = circleMap (Complex.arg z₀ / (2 * Real.pi)) := by
    have harg := Complex.norm_mul_exp_arg_mul_I z₀
    have hnorm0 : ((‖z₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz₀)
    have hdiv : z₀ / (‖z₀‖ : ℂ) = Complex.exp ((Complex.arg z₀ : ℝ) * Complex.I) := by
      rw [div_eq_iff hnorm0, mul_comm, harg]
    rw [hdiv]
    dsimp [circleMap]
    congr 2
    field_simp [Real.pi_ne_zero]
  have hw_unit : (z / z₀) / (‖z / z₀‖ : ℂ) =
      circleMap (Real.arctan ((z / z₀).im / (z / z₀).re) / (2 * Real.pi)) := by
    rw [unit_eq_exp_arctan hre]
    dsimp [circleMap]
    congr 2
    field_simp [Real.pi_ne_zero]
  have hprod : z / (‖z‖ : ℂ) = (z₀ / (‖z₀‖ : ℂ)) * ((z / z₀) / (‖z / z₀‖ : ℂ)) := by
    rw [norm_div, Complex.ofReal_div]
    have hnorm0 : ((‖z₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz₀)
    have hnormz : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz_ne)
    field_simp [hz₀, hnorm0, hnormz]
  rw [hprod, hz₀_unit, hw_unit, ← circleMap_add]
  rfl

private lemma contDiff_arctan : ContDiff ℝ (⊤ : ℕ∞) Real.arctan := by
  have hderiv : deriv Real.arctan = fun x : ℝ => 1 / (1 + x ^ 2) := by
    funext x
    exact (Real.hasDerivAt_arctan x).deriv
  have hinv : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => 1 / (1 + x ^ 2)) :=
    contDiff_const.div (contDiff_const.add (contDiff_id.pow 2)) fun x => by positivity
  refine contDiff_infty.2 fun n => ?_
  cases n with
  | zero => exact contDiff_zero.2 Real.continuous_arctan
  | succ n =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨fun x => (Real.hasDerivAt_arctan x).differentiableAt, fun h => by simp at h,
        by rw [hderiv]; exact hinv.of_le (WithTop.coe_le_coe.2 le_top)⟩

private lemma contDiffAt_localAngle {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (localAngle z₀) z₀ := by
  have hdivz : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => z / z₀) := by
    simpa [div_eq_mul_inv] using (contDiff_id.mul contDiff_const)
  have him : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => (z / z₀).im) :=
    Complex.imCLM.contDiff.comp hdivz
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ => (z / z₀).re) :=
    Complex.reCLM.contDiff.comp hdivz
  have hre0 : (z₀ / z₀).re ≠ 0 := by simp [div_self hz₀]
  have hq : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℂ => (z / z₀).im / (z / z₀).re) z₀ :=
    him.contDiffAt.div hre.contDiffAt hre0
  exact contDiffAt_const.add ((contDiff_arctan.contDiffAt.comp z₀ hq).div_const _)

private lemma contDiffAt_Φ {z₀ : ℂ} (hz₀ : z₀ ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) Φ z₀ := by
  have hopen : IsOpen { z : ℂ | 0 < (z / z₀).re } :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.div_const z₀))
  have hmem : z₀ ∈ { z : ℂ | 0 < (z / z₀).re } := by simp [div_self hz₀]
  have heq : Φ =ᶠ[nhds z₀] (fun z => φ (localAngle z₀ z)) := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact Φ_of_unit_eq_circleMap (unit_eq_circleMap_localAngle hz₀ hz)
  exact (contDiff_φ.contDiffAt.comp z₀ (contDiffAt_localAngle hz₀)).congr_of_eventuallyEq heq

private lemma contDiffOn_Φ : ContDiffOn ℝ (⊤ : ℕ∞) Φ { z : ℂ | z ≠ 0 } :=
  fun _ hz => (contDiffAt_Φ hz).contDiffWithinAt

private noncomputable def fMap (z : ℂ) : ℂ := ((Real.exp (Φ z) : ℝ) : ℂ) * (rot * z)

private noncomputable def gMap (z : ℂ) : ℂ := ((Real.exp (-Φ (rot⁻¹ * z)) : ℝ) : ℂ) * (rot⁻¹ * z)

private lemma fMap_ne_zero (z : ℂ) (hz : z ≠ 0) : fMap z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (mul_ne_zero rot_ne_zero hz)

private lemma gMap_ne_zero (z : ℂ) (hz : z ≠ 0) : gMap z ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne')
    (mul_ne_zero (inv_ne_zero rot_ne_zero) hz)

private lemma contDiffOn_fMap : ContDiffOn ℝ (⊤ : ℕ∞) fMap { z : ℂ | z ≠ 0 } := by
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => ((Real.exp (Φ z) : ℝ) : ℂ)) { z : ℂ | z ≠ 0 } :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).comp_contDiffOn contDiffOn_Φ
  exact hexp.mul (contDiffOn_const.mul contDiffOn_id)

private lemma contDiffOn_gMap : ContDiffOn ℝ (⊤ : ℕ∞) gMap { z : ℂ | z ≠ 0 } := by
  have hrot : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => rot⁻¹ * z) { z : ℂ | z ≠ 0 } :=
    contDiffOn_const.mul contDiffOn_id
  have hmaps : Set.MapsTo (fun z : ℂ => rot⁻¹ * z) { z : ℂ | z ≠ 0 } { z : ℂ | z ≠ 0 } :=
    fun _ hz => mul_ne_zero (inv_ne_zero rot_ne_zero) hz
  have hΦ : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => -Φ (rot⁻¹ * z)) { z : ℂ | z ≠ 0 } :=
    (contDiffOn_Φ.comp hrot hmaps).neg
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℂ => ((Real.exp (-Φ (rot⁻¹ * z)) : ℝ) : ℂ))
      { z : ℂ | z ≠ 0 } :=
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).comp_contDiffOn hΦ
  exact hexp.mul hrot

private lemma gMap_fMap (z : ℂ) : gMap (fMap z) = z := by
  dsimp [gMap, fMap]
  have h1 : rot⁻¹ * (((Real.exp (Φ z) : ℝ) : ℂ) * (rot * z)) =
      ((Real.exp (Φ z) : ℝ) : ℂ) * z := by
    calc
      rot⁻¹ * (((Real.exp (Φ z) : ℝ) : ℂ) * (rot * z))
          = ((Real.exp (Φ z) : ℝ) : ℂ) * ((rot⁻¹ * rot) * z) := by ring
      _ = ((Real.exp (Φ z) : ℝ) : ℂ) * z := by rw [inv_mul_cancel₀ rot_ne_zero, one_mul]
  rw [h1, Φ_pos_mul (Real.exp_pos (Φ z)) z, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]

private lemma fMap_gMap (z : ℂ) : fMap (gMap z) = z := by
  dsimp [fMap, gMap]
  rw [Φ_pos_mul (Real.exp_pos _) (rot⁻¹ * z)]
  calc
    ((Real.exp (Φ (rot⁻¹ * z)) : ℝ) : ℂ) *
        (rot * (((Real.exp (-Φ (rot⁻¹ * z)) : ℝ) : ℂ) * (rot⁻¹ * z)))
        = (((Real.exp (Φ (rot⁻¹ * z)) * Real.exp (-Φ (rot⁻¹ * z)) : ℝ) : ℂ)) *
          ((rot * rot⁻¹) * z) := by push_cast; ring
    _ = z := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one,
        mul_inv_cancel₀ rot_ne_zero, one_mul, one_mul]

private noncomputable def HHomeo : PuncturedPlane ≃ₜ PuncturedPlane where
  toFun z := ⟨((Real.exp (-Ψ z.1) : ℝ) : ℂ) * z.1,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') z.2⟩
  invFun z := ⟨((Real.exp (Ψ z.1) : ℝ) : ℂ) * z.1,
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') z.2⟩
  left_inv z := by
    apply Subtype.ext
    dsimp
    rw [Ψ_pos_mul (Real.exp_pos _) z.1, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  right_inv z := by
    apply Subtype.ext
    dsimp
    rw [Ψ_pos_mul (Real.exp_pos _) z.1, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  continuous_toFun :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_Ψ_sub.neg)).mul
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_Ψ_sub)).mul
      continuous_subtype_val).subtype_mk _

private noncomputable def FMap : PuncturedPlane → PuncturedPlane :=
  fun z => ⟨fMap z.1, fMap_ne_zero z.1 z.2⟩

private lemma HHomeo_FMap (z : PuncturedPlane) :
    (HHomeo (FMap z)).1 = rot * (HHomeo z).1 := by
  dsimp [HHomeo, FMap, fMap]
  rw [Ψ_pos_mul (Real.exp_pos _) (rot * z.1)]
  dsimp [Φ]
  calc
    ((Real.exp (-Ψ (rot * z.1)) : ℝ) : ℂ) *
        (((Real.exp (Ψ (rot * z.1) - Ψ z.1) : ℝ) : ℂ) * (rot * z.1))
        = ((Real.exp (-Ψ (rot * z.1)) * Real.exp (Ψ (rot * z.1) - Ψ z.1) : ℝ) : ℂ) *
          (rot * z.1) := by push_cast; ring
    _ = rot * (((Real.exp (-Ψ z.1) : ℝ) : ℂ) * z.1) := by
      rw [← Real.exp_add]
      have h : -Ψ (rot * z.1) + (Ψ (rot * z.1) - Ψ z.1) = -Ψ z.1 := by ring
      rw [h]
      ring

private lemma HHomeo_FMap_iterate (n : ℕ) (z : PuncturedPlane) :
    (HHomeo (FMap^[n] z)).1 = rot ^ n * (HHomeo z).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', HHomeo_FMap, ih, pow_succ', mul_assoc]

private lemma exists_rot_pow_close (τ δ : ℝ) (hδ : 0 < δ) :
    ∃ n : ℕ, ‖circleMap ((n : ℝ) * α) - circleMap τ‖ < 4 * Real.pi * δ := by
  set N : ℕ := Nat.ceil (1 / δ) + 1
  have hNpos : 0 < N := Nat.succ_pos _
  have hNpos_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hNpos
  have hNinv : 1 / (N : ℝ) < δ := by
    have h1 : 1 / δ < (N : ℝ) := by
      have h2 : (Nat.ceil (1 / δ) : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self _
      exact lt_of_le_of_lt (Nat.le_ceil _) h2
    rw [div_lt_iff₀ hNpos_real]
    have h3 := (div_lt_iff₀ hδ).1 h1
    linarith
  let bucket : Fin (N + 1) → Fin N := fun j =>
    ⟨Nat.floor ((N : ℝ) * Int.fract ((j.1 : ℝ) * α)), by
      have hf := Int.fract_lt_one ((j.1 : ℝ) * α)
      have hlt : (N : ℝ) * Int.fract ((j.1 : ℝ) * α) < (N : ℝ) := by
        nlinarith [hNpos_real]
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))).2 hlt⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt bucket hcard with ⟨i, j, hij, hbij⟩
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hbij.symm (lt_of_le_of_ne (not_lt.1 hlt) (Fin.val_ne_of_ne hij).symm)
  set d : ℕ := j.1 - i.1
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  set xᵢ : ℝ := Int.fract ((i.1 : ℝ) * α)
  set xⱼ : ℝ := Int.fract ((j.1 : ℝ) * α)
  set Z : ℤ := ⌊(j.1 : ℝ) * α⌋ - ⌊(i.1 : ℝ) * α⌋
  set δ₀ : ℝ := xⱼ - xᵢ
  have hδ₀_eq : (d : ℝ) * α - (Z : ℝ) = δ₀ := by
    have hsub : (d : ℝ) = (j.1 : ℝ) - (i.1 : ℝ) := Nat.cast_sub (le_of_lt hlt)
    have hfi : xᵢ + (⌊(i.1 : ℝ) * α⌋ : ℝ) = (i.1 : ℝ) * α := Int.fract_add_floor _
    have hfj : xⱼ + (⌊(j.1 : ℝ) * α⌋ : ℝ) = (j.1 : ℝ) * α := Int.fract_add_floor _
    dsimp [δ₀, Z]
    rw [hsub]
    push_cast
    linarith
  have hδ₀_ne : δ₀ ≠ 0 := by
    intro hzero
    have hrat : (d : ℝ) * α = (Z : ℝ) := by linarith
    exact nat_mul_alpha_ne_int hd_pos Z hrat
  have hδ₀_abs : |δ₀| < δ := by
    have hfl : Nat.floor ((N : ℝ) * xᵢ) = Nat.floor ((N : ℝ) * xⱼ) :=
      congrArg Fin.val hbij
    have hi1 : (Nat.floor ((N : ℝ) * xᵢ) : ℝ) ≤ (N : ℝ) * xᵢ :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
    have hi2 : (N : ℝ) * xᵢ < (Nat.floor ((N : ℝ) * xᵢ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hj1 : (Nat.floor ((N : ℝ) * xᵢ) : ℝ) ≤ (N : ℝ) * xⱼ := by
      rw [hfl]
      exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
    have hj2 : (N : ℝ) * xⱼ < (Nat.floor ((N : ℝ) * xᵢ) : ℝ) + 1 := by
      rw [hfl]
      exact Nat.lt_floor_add_one _
    have habs : |(N : ℝ) * δ₀| < 1 := by
      rw [abs_lt]
      constructor <;> dsimp [δ₀] <;> linarith
    rw [abs_mul, abs_of_pos hNpos_real] at habs
    have h1 : |δ₀| < 1 / (N : ℝ) := by
      rw [lt_div_iff₀ hNpos_real]
      linarith
    exact lt_trans h1 hNinv
  have hτ_eq : circleMap τ = circleMap (Int.fract τ) := by
    have h1 : τ = Int.fract τ + (⌊τ⌋ : ℤ) := (Int.fract_add_floor τ).symm
    conv_lhs => rw [h1, circleMap_add_int]
  rcases lt_or_gt_of_ne hδ₀_ne with hneg | hpos
  · set ρ : ℝ := -δ₀
    have hρ_pos : 0 < ρ := neg_pos.2 hneg
    have hρ_lt : ρ < δ := by rwa [abs_of_neg hneg] at hδ₀_abs
    set k : ℕ := Nat.floor ((1 - Int.fract τ) / ρ)
    refine ⟨k * d, ?_⟩
    have harg : ((k * d : ℕ) : ℝ) * α = (1 - (k : ℝ) * ρ) + (((k : ℤ) * Z - 1 : ℤ) : ℝ) := by
      push_cast
      have hmul : (d : ℝ) * α = (Z : ℝ) - ρ := by dsimp [ρ]; linarith
      linear_combination (k : ℝ) * hmul
    rw [harg, circleMap_add_int, hτ_eq]
    have hnonneg : 0 ≤ (1 - Int.fract τ) / ρ :=
      div_nonneg (by linarith [Int.fract_lt_one τ]) hρ_pos.le
    have hk1 : (k : ℝ) * ρ ≤ 1 - Int.fract τ :=
      (le_div_iff₀ hρ_pos).1 (Nat.floor_le hnonneg)
    have hk2 : 1 - Int.fract τ < ((k : ℝ) + 1) * ρ :=
      (div_lt_iff₀ hρ_pos).1 (Nat.lt_floor_add_one _)
    have hdiff : |(1 - (k : ℝ) * ρ) - Int.fract τ| < δ := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact lt_of_le_of_lt (norm_circleMap_sub_le _ _)
      (mul_lt_mul_of_pos_left hdiff (by positivity))
  · have hδ₀_lt : δ₀ < δ := by rwa [abs_of_pos hpos] at hδ₀_abs
    set k : ℕ := Nat.floor (Int.fract τ / δ₀)
    refine ⟨k * d, ?_⟩
    have harg : ((k * d : ℕ) : ℝ) * α = ((k : ℝ) * δ₀) + (((k : ℤ) * Z : ℤ) : ℝ) := by
      push_cast
      have hmul : (d : ℝ) * α = (Z : ℝ) + δ₀ := by linarith
      linear_combination (k : ℝ) * hmul
    rw [harg, circleMap_add_int, hτ_eq]
    have hnonneg : 0 ≤ Int.fract τ / δ₀ := div_nonneg (Int.fract_nonneg τ) hpos.le
    have hk1 : (k : ℝ) * δ₀ ≤ Int.fract τ :=
      (le_div_iff₀ hpos).1 (Nat.floor_le hnonneg)
    have hk2 : Int.fract τ < ((k : ℝ) + 1) * δ₀ :=
      (div_lt_iff₀ hpos).1 (Nat.lt_floor_add_one _)
    have hdiff : |(k : ℝ) * δ₀ - Int.fract τ| < δ := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    exact lt_of_le_of_lt (norm_circleMap_sub_le _ _)
      (mul_lt_mul_of_pos_left hdiff (by positivity))

private lemma orbitClosure_eq (z₀ : PuncturedPlane) :
    orbitClosure FMap z₀ = { z : PuncturedPlane | ‖(HHomeo z).1‖ = ‖(HHomeo z₀).1‖ } := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ ?_
    · rintro _ ⟨n, rfl⟩
      show ‖(HHomeo (FMap^[n] z₀)).1‖ = ‖(HHomeo z₀).1‖
      rw [HHomeo_FMap_iterate, norm_mul, norm_pow, norm_rot, one_pow, one_mul]
    · exact isClosed_eq (continuous_subtype_val.comp HHomeo.continuous).norm continuous_const
  · intro z hz
    have hHmem : HHomeo z ∈ closure (Set.range fun n : ℕ => HHomeo (FMap^[n] z₀)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set w : ℂ := (HHomeo z₀).1
      set u : ℂ := (HHomeo z).1
      have hwne : w ≠ 0 := (HHomeo z₀).2
      have hwnorm : 0 < ‖w‖ := norm_pos_iff.2 hwne
      have huw_norm : ‖u / w‖ = 1 := by
        rw [norm_div, show ‖u‖ = ‖w‖ from hz, div_self hwnorm.ne']
      have huw_eq : u / w = circleMap (Complex.arg (u / w) / (2 * Real.pi)) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (u / w)
        rw [huw_norm, Complex.ofReal_one, one_mul] at h1
        conv_lhs => rw [← h1]
        dsimp [circleMap]
        congr 2
        field_simp [Real.pi_ne_zero]
      set δ : ℝ := ε / (4 * Real.pi * ‖w‖)
      rcases exists_rot_pow_close (Complex.arg (u / w) / (2 * Real.pi)) δ (by positivity) with
        ⟨n, hn⟩
      refine ⟨HHomeo (FMap^[n] z₀), ⟨n, rfl⟩, ?_⟩
      change dist u (HHomeo (FMap^[n] z₀)).1 < ε
      rw [HHomeo_FMap_iterate, dist_comm, Complex.dist_eq]
      have hsub : rot ^ n * w - u = (rot ^ n - u / w) * w := by
        field_simp [hwne]
      rw [hsub, norm_mul, show rot ^ n = circleMap ((n : ℝ) * α) from circleMap_pow α n, huw_eq]
      calc
        ‖circleMap ((n : ℝ) * α) - circleMap (Complex.arg (u / w) / (2 * Real.pi))‖ * ‖w‖
            < (4 * Real.pi * δ) * ‖w‖ := mul_lt_mul_of_pos_right hn hwnorm
        _ = ε := by dsimp [δ]; field_simp [Real.pi_ne_zero, hwnorm.ne']
    have hsymm := image_closure_subset_closure_image HHomeo.symm.continuous ⟨HHomeo z, hHmem, rfl⟩
    rw [HHomeo.symm_apply_apply] at hsymm
    have himg : HHomeo.symm '' (Set.range fun n : ℕ => HHomeo (FMap^[n] z₀)) =
        Set.range fun n : ℕ => FMap^[n] z₀ := by
      ext x
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, (HHomeo.symm_apply_apply _).symm⟩
      · rintro ⟨n, rfl⟩
        exact ⟨HHomeo (FMap^[n] z₀), ⟨n, rfl⟩, HHomeo.symm_apply_apply _⟩
    rwa [himg] at hsymm

private lemma isMaximal_orbitClosure (z₀ : PuncturedPlane) :
    IsMaximalOrbitClosure FMap (orbitClosure FMap z₀) := by
  refine ⟨⟨z₀, rfl⟩, fun z₁ hsub => ?_⟩
  have hz₀_mem : z₀ ∈ orbitClosure FMap z₁ :=
    hsub (subset_closure ⟨0, rfl⟩)
  rw [orbitClosure_eq z₁] at hz₀_mem
  rw [orbitClosure_eq z₀, orbitClosure_eq z₁]
  ext z
  change ‖(HHomeo z).1‖ = ‖(HHomeo z₀).1‖ ↔ ‖(HHomeo z).1‖ = ‖(HHomeo z₁).1‖
  rw [hz₀_mem]

/-! ### Part 5: No regular C¹ curve stays inside any leaf -/

private lemma no_c1_curve_in_leaf (z₀ : PuncturedPlane) (γ : ℝ → ℂ)
    (hγ : ContDiffAt ℝ 1 γ 0) (hγ0 : γ 0 = z₀.1) (hderiv : deriv γ 0 ≠ 0)
    (hmem : ∀ᶠ s in nhds (0 : ℝ), ∃ h : γ s ≠ 0,
      (⟨γ s, h⟩ : PuncturedPlane) ∈ orbitClosure FMap z₀) : False := by
  set θ : ℝ → ℝ := fun s => localAngle z₀.1 (γ s)
  set r₀ : ℝ := ‖(HHomeo z₀).1‖
  have hr₀_pos : 0 < r₀ := norm_pos_iff.2 (HHomeo z₀).2
  set ρ : ℝ → ℝ := fun s => (1 / 2 : ℝ) * Real.log ((γ s).re ^ 2 + (γ s).im ^ 2) - Real.log r₀
  have hloc : ContDiffAt ℝ 1 (localAngle z₀.1) (γ 0) := by
    rw [hγ0]
    exact (contDiffAt_localAngle z₀.2).of_le (by simp)
  have hθ_at0 : ContDiffAt ℝ 1 θ 0 := hloc.comp 0 hγ
  have hre_open : IsOpen { z : ℂ | 0 < (z / z₀.1).re } :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.div_const z₀.1))
  have hre_ev : ∀ᶠ s in nhds (0 : ℝ), 0 < (γ s / z₀.1).re :=
    hγ.continuousAt.preimage_mem_nhds (hre_open.mem_nhds (by rw [hγ0]; simp [div_self z₀.2]))
  have hθ_ev : ∀ᶠ s in nhds (0 : ℝ), ContDiffAt ℝ 1 θ s :=
    hθ_at0.eventually (by simp)
  have hγ_ev : ∀ᶠ s in nhds (0 : ℝ), ContDiffAt ℝ 1 γ s :=
    hγ.eventually (by simp)
  have hall := (hmem.and hre_ev).and (hθ_ev.and hγ_ev)
  rw [Metric.eventually_nhds_iff] at hall
  rcases hall with ⟨δ, hδpos, hδ⟩
  have hball_props : ∀ s ∈ Metric.ball (0 : ℝ) δ,
      γ s ≠ 0 ∧ ψ (θ s) = ρ s ∧
      γ s = ((r₀ * Real.exp (ψ (θ s)) : ℝ) : ℂ) * circleMap (θ s) ∧
      ContDiffAt ℝ 1 θ s ∧ DifferentiableAt ℝ ρ s := by
    intro s hs
    rcases hδ hs with ⟨⟨⟨hne, horb⟩, hre⟩, hθs, hγs⟩
    rw [orbitClosure_eq] at horb
    have hunit : γ s / (‖γ s‖ : ℂ) = circleMap (θ s) :=
      unit_eq_circleMap_localAngle z₀.2 hre
    have hΨeq : Ψ (γ s) = ψ (θ s) := Ψ_of_unit_eq_circleMap hunit
    have hnorm_eq : Real.exp (-Ψ (γ s)) * ‖γ s‖ = r₀ := by
      have h1 : ‖(HHomeo ⟨γ s, hne⟩).1‖ = r₀ := horb
      dsimp [HHomeo] at h1
      rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h1
    have hnorm_formula : ‖γ s‖ = r₀ * Real.exp (ψ (θ s)) := by
      rw [← hΨeq]
      calc
        ‖γ s‖ = Real.exp (Ψ (γ s)) * (Real.exp (-Ψ (γ s)) * ‖γ s‖) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = Real.exp (Ψ (γ s)) * r₀ := by rw [hnorm_eq]
        _ = r₀ * Real.exp (Ψ (γ s)) := mul_comm _ _
    have hsq_eq : (γ s).re ^ 2 + (γ s).im ^ 2 = ‖γ s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hsq_pos : 0 < (γ s).re ^ 2 + (γ s).im ^ 2 := by
      rw [hsq_eq]
      exact sq_pos_of_pos (norm_pos_iff.2 hne)
    have hψ_eq_ρ : ψ (θ s) = ρ s := by
      dsimp [ρ]
      rw [hsq_eq, Real.log_pow, hnorm_formula, Real.log_mul hr₀_pos.ne' (Real.exp_pos _).ne',
        Real.log_exp]
      ring
    have hγ_eq : γ s = ((r₀ * Real.exp (ψ (θ s)) : ℝ) : ℂ) * circleMap (θ s) := by
      rw [← hnorm_formula, ← hunit]
      have hnz : ((‖γ s‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)
      field_simp [hnz]
    have hρ_diff : DifferentiableAt ℝ ρ s := by
      have hdγ : DifferentiableAt ℝ γ s := hγs.differentiableAt one_ne_zero
      have hdre : DifferentiableAt ℝ (fun x => (γ x).re) s := Complex.reCLM.differentiableAt.comp s hdγ
      have hdim : DifferentiableAt ℝ (fun x => (γ x).im) s := Complex.imCLM.differentiableAt.comp s hdγ
      have hdsq : DifferentiableAt ℝ (fun x => (γ x).re ^ 2 + (γ x).im ^ 2) s :=
        (hdre.pow 2).add (hdim.pow 2)
      exact ((hdsq.log hsq_pos.ne').const_mul (1 / 2 : ℝ)).sub_const _
    exact ⟨hne, hψ_eq_ρ, hγ_eq, hθs, hρ_diff⟩
  by_cases hex : ∃ s₁ ∈ Metric.ball (0 : ℝ) δ, deriv θ s₁ ≠ 0
  · rcases hex with ⟨s₁, hs₁, hne1⟩
    rcases hball_props s₁ hs₁ with ⟨_, _, _, hθs₁, hρs₁⟩
    have hstrict : HasStrictDerivAt θ (deriv θ s₁) s₁ := by
      have hf := hθs₁.hasStrictFDerivAt one_ne_zero
      have hd : HasStrictDerivAt θ ((fderiv ℝ θ s₁) 1) s₁ := hf.hasStrictDerivAt
      rwa [← hd.hasDerivAt.deriv] at hd
    let η := hstrict.localInverse θ (deriv θ s₁) s₁ hne1
    have hη_app : η (θ s₁) = s₁ := (hstrict.eventually_left_inverse hne1).self_of_nhds
    have hη_strict : HasStrictDerivAt η (deriv θ s₁)⁻¹ (θ s₁) := hstrict.to_localInverse hne1
    have hη_right : ∀ᶠ y in nhds (θ s₁), θ (η y) = y := hstrict.eventually_right_inverse hne1
    have hη_ball : ∀ᶠ y in nhds (θ s₁), η y ∈ Metric.ball (0 : ℝ) δ :=
      hη_strict.hasDerivAt.continuousAt.preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (by rwa [hη_app]))
    have hψ_eq : ψ =ᶠ[nhds (θ s₁)] (ρ ∘ η) := by
      filter_upwards [hη_right, hη_ball] with y hy1 hy2
      have hprop := (hball_props (η y) hy2).2.1
      rw [hy1] at hprop
      exact hprop
    have hdiff_comp : DifferentiableAt ℝ (ρ ∘ η) (θ s₁) := by
      rw [← hη_app] at hρs₁
      exact hρs₁.comp (θ s₁) hη_strict.hasDerivAt.differentiableAt
    exact not_differentiableAt_ψ (θ s₁) (hdiff_comp.congr_of_eventuallyEq hψ_eq)
  · push Not at hex
    have hθ_const : ∀ s ∈ Metric.ball (0 : ℝ) δ, θ s = θ 0 := by
      intro s hs
      have hle := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := θ)
        (fun x hx => (hball_props x hx).2.2.2.1.differentiableAt one_ne_zero)
        (fun x hx => by rw [hex x hx, norm_zero])
        (convex_ball (0 : ℝ) δ) (Metric.mem_ball_self hδpos) hs
      rw [zero_mul] at hle
      exact sub_eq_zero.1 (norm_le_zero_iff.1 hle)
    have hγ_const : γ =ᶠ[nhds (0 : ℝ)] (fun _ => γ 0) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with s hs
      have h1 := (hball_props s hs).2.2.1
      have h0 := (hball_props 0 (Metric.mem_ball_self hδpos)).2.2.1
      rw [h1, h0, hθ_const s hs]
    have hd0 : deriv γ 0 = 0 := by
      rw [hγ_const.deriv_eq, deriv_const]
    exact hderiv hd0

end OMA.P_mo_473307

theorem OMA.solution : type_of% @OMA.S_mo_473307.main := by
  refine ⟨OMA.P_mo_473307.fMap, OMA.P_mo_473307.gMap, OMA.P_mo_473307.fMap_ne_zero,
    OMA.P_mo_473307.HHomeo, OMA.P_mo_473307.contDiffOn_fMap, OMA.P_mo_473307.contDiffOn_gMap,
    OMA.P_mo_473307.gMap_ne_zero, fun z _ => OMA.P_mo_473307.gMap_fMap z,
    fun z _ => OMA.P_mo_473307.fMap_gMap z, ?_⟩
  refine ⟨OMA.P_mo_473307.isMaximal_orbitClosure, OMA.P_mo_473307.orbitClosure_eq,
    OMA.P_mo_473307.no_c1_curve_in_leaf⟩
