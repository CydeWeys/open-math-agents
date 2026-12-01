import OMAStatements.S_mo_218919

open Matrix Filter Topology
open scoped BigOperators

section Helpers

/-! ### Part 1: Binomial square-root series for matrices near `1` -/

private noncomputable def binomHalf : ℕ → ℂ
  | 0 => 1
  | k + 1 => ((1 / 2 : ℂ) - (k : ℂ)) / ((k : ℂ) + 1) * binomHalf k

private lemma norm_binomHalf_le_one (k : ℕ) : ‖binomHalf k‖ ≤ 1 := by
  induction k with
  | zero => simp [binomHalf]
  | succ k ih =>
    rw [binomHalf, norm_mul, norm_div]
    have hnum : ‖(1 / 2 : ℂ) - (k : ℂ)‖ ≤ (k : ℝ) + 1 := by
      have h1 : (((1 / 2 : ℝ) - (k : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) - (k : ℂ) := by
        push_cast; rfl
      rw [← h1, Complex.norm_real, Real.norm_eq_abs]
      cases k with
      | zero => norm_num
      | succ m =>
        rw [abs_of_nonpos (by push_cast; linarith)]
        push_cast; linarith
    have hden : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      have h1 : (((k : ℝ) + 1 : ℝ) : ℂ) = (k : ℂ) + 1 := by push_cast; rfl
      rw [← h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hdiv : ‖(1 / 2 : ℂ) - (k : ℂ)‖ / ‖(k : ℂ) + 1‖ ≤ 1 := by
      rw [hden, div_le_one (by positivity)]
      exact hnum
    exact mul_le_one₀ hdiv (norm_nonneg _) ih

private noncomputable def binomConv (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), binomHalf i * binomHalf (n - i)

private lemma binomHalf_succ_mul (k : ℕ) :
    2 * ((k : ℂ) + 1) * binomHalf (k + 1) = (1 - 2 * (k : ℂ)) * binomHalf k := by
  rw [binomHalf]
  have hne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hne]

private lemma two_mul_sum_i_mul_binomConv (n : ℕ) :
    2 * ∑ i ∈ Finset.range (n + 1), (i : ℂ) * binomHalf i * binomHalf (n - i) =
      (n : ℂ) * binomConv n := by
  have hsym := Finset.sum_range_reflect (fun i => (i : ℂ) * binomHalf i * binomHalf (n - i)) (n + 1)
  have h2 : ∑ i ∈ Finset.range (n + 1), (i : ℂ) * binomHalf i * binomHalf (n - i) =
      ∑ i ∈ Finset.range (n + 1), ((n - i : ℕ) : ℂ) * binomHalf (n - i) * binomHalf i := by
    conv_lhs => rw [← hsym]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_sub_self (Nat.le_of_lt_succ hi)]
  calc
    2 * ∑ i ∈ Finset.range (n + 1), (i : ℂ) * binomHalf i * binomHalf (n - i)
      = (∑ i ∈ Finset.range (n + 1), (i : ℂ) * binomHalf i * binomHalf (n - i)) +
          (∑ i ∈ Finset.range (n + 1), ((n - i : ℕ) : ℂ) * binomHalf (n - i) * binomHalf i) := by
          rw [← h2]; ring
    _ = ∑ i ∈ Finset.range (n + 1), ((i : ℂ) + ((n - i : ℕ) : ℂ)) * (binomHalf i * binomHalf (n - i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
    _ = ∑ i ∈ Finset.range (n + 1), (n : ℂ) * (binomHalf i * binomHalf (n - i)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hle : i ≤ n := Nat.le_of_lt_succ hi
          have : (i : ℂ) + ((n - i : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast Nat.add_sub_of_le hle
          rw [this]
    _ = (n : ℂ) * binomConv n := by rw [← Finset.mul_sum]; rfl

private lemma binomConv_succ (n : ℕ) :
    ((n : ℂ) + 1) * binomConv (n + 1) = (1 - (n : ℂ)) * binomConv n := by
  have h1 : 2 * ((n : ℂ) + 1) * binomConv (n + 1) =
      4 * ∑ i ∈ Finset.range (n + 2), (i : ℂ) * binomHalf i * binomHalf (n + 1 - i) := by
    have h := two_mul_sum_i_mul_binomConv (n + 1)
    push_cast at h
    calc
      2 * ((n : ℂ) + 1) * binomConv (n + 1)
        = 2 * (((n : ℂ) + 1) * binomConv (n + 1)) := by ring
      _ = 2 * (2 * ∑ i ∈ Finset.range (n + 2), (i : ℂ) * binomHalf i * binomHalf (n + 1 - i)) := by rw [h]
      _ = 4 * ∑ i ∈ Finset.range (n + 2), (i : ℂ) * binomHalf i * binomHalf (n + 1 - i) := by ring
  have hshift : ∑ i ∈ Finset.range (n + 2), (i : ℂ) * binomHalf i * binomHalf (n + 1 - i) =
      ∑ j ∈ Finset.range (n + 1), ((j : ℂ) + 1) * binomHalf (j + 1) * binomHalf (n - j) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  have hrec : 4 * ∑ j ∈ Finset.range (n + 1), ((j : ℂ) + 1) * binomHalf (j + 1) * binomHalf (n - j) =
      2 * ∑ j ∈ Finset.range (n + 1), (1 - 2 * (j : ℂ)) * binomHalf j * binomHalf (n - j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := binomHalf_succ_mul j
    linear_combination 2 * binomHalf (n - j) * this
  have hsplit : 2 * ∑ j ∈ Finset.range (n + 1), (1 - 2 * (j : ℂ)) * binomHalf j * binomHalf (n - j) =
      2 * binomConv n - 4 * ∑ j ∈ Finset.range (n + 1), (j : ℂ) * binomHalf j * binomHalf (n - j) := by
    rw [binomConv, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 := two_mul_sum_i_mul_binomConv n
  rw [hshift, hrec, hsplit] at h1
  linear_combination (1 / 2 : ℂ) * h1 - h2

private lemma binomConv_eq (n : ℕ) :
    binomConv n = if n = 0 then 1 else if n = 1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · simp [binomConv, binomHalf]
    · have h := binomConv_succ 0
      simp only [Nat.cast_zero, zero_add, sub_zero, one_mul] at h
      have h0 : binomConv 0 = 1 := by simp [binomConv, binomHalf]
      rw [h0] at h
      simpa using h
    · have h := binomConv_succ (m + 1)
      have hm : binomConv (m + 1) = if m + 1 = 0 then 1 else if m + 1 = 1 then 1 else 0 :=
        ih (m + 1) (by omega)
      rcases m with _ | k
      · rw [if_neg (by norm_num), if_pos rfl] at hm
        have hne : ((1 : ℂ) + 1) ≠ 0 := by norm_num
        rw [hm] at h
        simp only [zero_add, Nat.cast_one, sub_self, zero_mul, mul_eq_zero] at h
        exact h.resolve_left hne
      · have hm0 : binomConv (k + 2) = 0 := by simpa using hm
        rw [hm0, mul_zero] at h
        have hne : ((k + 2 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 2)
        have hres := (mul_eq_zero.mp h).resolve_left hne
        simpa using hres

private noncomputable def matNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) : ℝ :=
  ∑ i : Fin r, ∑ j : Fin r, ‖A i j‖

private lemma continuous_matNorm {r : ℕ} : Continuous (matNorm : Matrix (Fin r) (Fin r) ℂ → ℝ) := by
  unfold matNorm
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  exact (continuous_apply_apply i j).norm

private lemma matNorm_nonneg {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) : 0 ≤ matNorm A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma norm_entry_le_matNorm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    ‖A i j‖ ≤ matNorm A := by
  have h1 : ‖A i j‖ ≤ ∑ j' : Fin r, ‖A i j'‖ :=
    Finset.single_le_sum (fun j' _ => norm_nonneg (A i j')) (Finset.mem_univ j)
  have h2 : ∑ j' : Fin r, ‖A i j'‖ ≤ ∑ i' : Fin r, ∑ j' : Fin r, ‖A i' j'‖ :=
    Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => norm_nonneg (A i' j'))
      (Finset.mem_univ i)
  exact h1.trans h2

private lemma matNorm_mul_le {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℂ) :
    matNorm (A * B) ≤ matNorm A * matNorm B := by
  calc
    matNorm (A * B) = ∑ i, ∑ j, ‖∑ k, A i k * B k j‖ := rfl
    _ ≤ ∑ i, ∑ j, ∑ k, ‖A i k‖ * ‖B k j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        calc
          ‖∑ k, A i k * B k j‖ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
          _ = ∑ k, ‖A i k‖ * ‖B k j‖ := Finset.sum_congr rfl fun k _ => norm_mul _ _
    _ = ∑ i, ∑ k, ‖A i k‖ * (∑ j, ‖B k j‖) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, ‖A i k‖ * matNorm B := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => norm_nonneg (B i' j'))
          (Finset.mem_univ k)
    _ = matNorm A * matNorm B := by
        dsimp [matNorm]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]

private lemma matNorm_pow_succ_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (hA : matNorm A ≤ 1 / 2)
    (m : ℕ) : matNorm (A ^ (m + 1)) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  induction m with
  | zero => simpa using hA
  | succ m ih =>
    rw [pow_succ']
    calc
      matNorm (A * A ^ (m + 1)) ≤ matNorm A * matNorm (A ^ (m + 1)) := matNorm_mul_le _ _
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1) :=
          mul_le_mul hA ih (matNorm_nonneg _) (by norm_num)
      _ = (1 / 2 : ℝ) ^ (m + 2) := by ring

private lemma norm_pow_entry_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (hA : matNorm A ≤ 1 / 2)
    (k : ℕ) (i j : Fin r) : ‖(A ^ k) i j‖ ≤ (1 / 2 : ℝ) ^ k := by
  rcases k with _ | m
  · simp only [pow_zero]
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  · exact (norm_entry_le_matNorm (A ^ (m + 1)) i j).trans (matNorm_pow_succ_le A hA m)

private noncomputable def sqrtMat {r : ℕ} (S : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => ∑' k : ℕ, binomHalf k * ((S - 1) ^ k) i j

private lemma summable_sqrtMat_entry {r : ℕ} (S : Matrix (Fin r) (Fin r) ℂ)
    (hS : matNorm (S - 1) ≤ 1 / 2) (i j : Fin r) :
    Summable (fun k : ℕ => binomHalf k * ((S - 1) ^ k) i j) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / 2 : ℝ) ^ k)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun k => ?_
  rw [norm_mul]
  calc
    ‖binomHalf k‖ * ‖((S - 1) ^ k) i j‖ ≤ 1 * (1 / 2 : ℝ) ^ k :=
        mul_le_mul (norm_binomHalf_le_one k) (norm_pow_entry_le (S - 1) hS k i j)
          (norm_nonneg _) (by norm_num)
    _ = (1 / 2 : ℝ) ^ k := one_mul _

private lemma sqrtMat_one {r : ℕ} : sqrtMat (1 : Matrix (Fin r) (Fin r) ℂ) = 1 := by
  ext i j
  simp only [sqrtMat, sub_self]
  have hzero : ∀ k : ℕ, k ≠ 0 → binomHalf k * (((0 : Matrix (Fin r) (Fin r) ℂ) ^ k) i j) = 0 := by
    intro k hk
    rw [zero_pow hk]
    simp
  rw [tsum_eq_single 0 hzero]
  simp [binomHalf]

private lemma sqrtMat_transpose {r : ℕ} (S : Matrix (Fin r) (Fin r) ℂ) :
    (sqrtMat S)ᵀ = sqrtMat Sᵀ := by
  ext i j
  simp only [transpose_apply, sqrtMat]
  congr 1 with k
  rw [← Matrix.transpose_apply (M := (S - 1) ^ k), Matrix.transpose_pow, Matrix.transpose_sub,
    Matrix.transpose_one]

private lemma continuousOn_sqrtMat {r : ℕ} :
    ContinuousOn (sqrtMat : Matrix (Fin r) (Fin r) ℂ → Matrix (Fin r) (Fin r) ℂ)
      {S | matNorm (S - 1) < 1 / 2} := by
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_pi fun i => continuous_pi fun j => ?_
  refine continuous_tsum (u := fun k : ℕ => (1 / 2 : ℝ) ^ k) ?_
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  · intro k
    have hpow : Continuous (fun S : Matrix (Fin r) (Fin r) ℂ => (S - 1) ^ k) := by
      induction k with
      | zero => simp only [pow_zero]; exact continuous_const
      | succ k ih =>
        simp only [pow_succ]
        exact ih.mul (continuous_id.sub continuous_const)
    exact continuous_const.mul ((continuous_apply_apply i j).comp (hpow.comp continuous_subtype_val))
  · intro k S
    rw [norm_mul]
    calc
      ‖binomHalf k‖ * ‖((S.1 - 1) ^ k) i j‖ ≤ 1 * (1 / 2 : ℝ) ^ k :=
          mul_le_mul (norm_binomHalf_le_one k) (norm_pow_entry_le (S.1 - 1) S.2.le k i j)
            (norm_nonneg _) (by norm_num)
      _ = (1 / 2 : ℝ) ^ k := one_mul _

private lemma sqrtMat_sq {r : ℕ} (S : Matrix (Fin r) (Fin r) ℂ) (hS : matNorm (S - 1) ≤ 1 / 2) :
    sqrtMat S * sqrtMat S = S := by
  let A := S - 1
  let F : ℕ → Matrix (Fin r) (Fin r) ℂ := fun N =>
    ∑ k ∈ Finset.range N, binomHalf k • A ^ k
  have hF_tendsto : Tendsto F atTop (𝓝 (sqrtMat S)) := by
    erw [tendsto_pi_nhds]
    intro i
    erw [tendsto_pi_nhds]
    intro j
    have hsum := (summable_sqrtMat_entry S hS i j).hasSum.tendsto_sum_nat
    refine hsum.congr' (Eventually.of_forall fun N => ?_)
    dsimp [F, A]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sqrtMat]
  have hFF_tendsto : Tendsto (fun N => F N * F N) atTop (𝓝 (sqrtMat S * sqrtMat S)) :=
    hF_tendsto.mul hF_tendsto
  have hS_tendsto : Tendsto (fun N => F N * F N) atTop (𝓝 S) := by
    erw [tendsto_pi_nhds]
    intro i
    erw [tendsto_pi_nhds]
    intro j
    have hdiff_bound : ∀ N : ℕ, 2 ≤ N →
        ‖(F N * F N - S) i j‖ ≤ ((N : ℝ) ^ 2) * (1 / 2 : ℝ) ^ N := by
      intro N hN
      have hexp : F N * F N = ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          (binomHalf p.1 * binomHalf p.2) • A ^ (p.1 + p.2) := by
        dsimp [F]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add]
        rw [Finset.sum_product]
      have hsplit : ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          (binomHalf p.1 * binomHalf p.2) • A ^ (p.1 + p.2) =
          (∑ n ∈ Finset.range N, binomConv n • A ^ n) +
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 < N)),
            (binomHalf p.1 * binomHalf p.2) • A ^ (p.1 + p.2) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N) (fun p => p.1 + p.2 < N)]
        congr 1
        have hmap : ∑ n ∈ Finset.range N, binomConv n • A ^ n =
            ∑ n ∈ Finset.range N, ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 = n),
              (binomHalf p.1 * binomHalf p.2) • A ^ (p.1 + p.2) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.mem_range] at hn
          have hconv_eq : ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 = n),
              (binomHalf p.1 * binomHalf p.2) • A ^ (p.1 + p.2) =
              (∑ a ∈ Finset.range (n + 1), binomHalf a * binomHalf (n - a)) • A ^ n := by
            rw [Finset.sum_smul]
            refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
              omega
            · intro p₁ hp₁ p₂ hp₂ hpeq
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
              ext <;> omega
            · intro a ha
              rw [Finset.mem_range] at ha
              refine ⟨(a, n - a), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
            · intro p hp
              simp only [Finset.mem_filter] at hp
              have h2 : n - p.1 = p.2 := by omega
              rw [hp.2, h2]
          rw [hconv_eq]; rfl
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N))
          (t := Finset.range N)
          (g := fun p : ℕ × ℕ => p.1 + p.2)
          (f := fun p : ℕ × ℕ => (binomHalf p.1 * binomHalf p.2) • A ^ (p.1 + p.2))
          (fun p hp => by simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; exact hp.2)
        rw [hmap, ← hfib]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_range] at hn
        refine Finset.sum_congr ?_ fun p _ => rfl
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      have hmain_part : ∑ n ∈ Finset.range N, binomConv n • A ^ n = S := by
        have h01 : ∀ n, binomConv n • A ^ n =
            if n = 0 then (1 : Matrix (Fin r) (Fin r) ℂ) else if n = 1 then A else 0 := by
          intro n
          rw [binomConv_eq]
          rcases n with _ | _ | k
          · simp
          · simp
          · simp
        simp_rw [h01]
        rcases N with _ | _ | M
        · omega
        · omega
        · rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have hrest : ∑ x ∈ Finset.range M,
              (if x + 2 = 0 then (1 : Matrix (Fin r) (Fin r) ℂ) else if x + 2 = 1 then A else 0) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            simp
          change (∑ x ∈ Finset.range M,
              (if x + 1 + 1 = 0 then (1 : Matrix (Fin r) (Fin r) ℂ) else if x + 1 + 1 = 1 then A else 0)) +
              (if 1 = 0 then 1 else if 1 = 1 then A else 0) +
              (if 0 = 0 then 1 else if 0 = 1 then A else 0) = S
          have hrest' : ∑ x ∈ Finset.range M,
              (if x + 1 + 1 = 0 then (1 : Matrix (Fin r) (Fin r) ℂ) else if x + 1 + 1 = 1 then A else 0) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            simp
          rw [hrest', zero_add]
          simp [A]
      have hsplit2 : F N * F N - S =
          ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 < N)),
            (binomHalf p.1 * binomHalf p.2) • A ^ (p.1 + p.2) := by
        rw [hexp, hsplit, hmain_part, add_sub_cancel_left]
      rw [hsplit2]
      calc
        ‖(∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 < N)),
            (binomHalf p.1 * binomHalf p.2) • A ^ (p.1 + p.2)) i j‖
          = ‖∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 < N)),
              ((binomHalf p.1 * binomHalf p.2) • A ^ (p.1 + p.2)) i j‖ := by
              simp only [Matrix.sum_apply]
        _ ≤ ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 < N)),
              ‖((binomHalf p.1 * binomHalf p.2) • A ^ (p.1 + p.2)) i j‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 < N)),
              (1 / 2 : ℝ) ^ N := by
            refine Finset.sum_le_sum fun p hp => ?_
            simp only [Finset.mem_filter, not_lt] at hp
            rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_mul]
            have hb : ‖binomHalf p.1‖ * ‖binomHalf p.2‖ ≤ 1 :=
              mul_le_one₀ (norm_binomHalf_le_one p.1) (norm_nonneg _) (norm_binomHalf_le_one p.2)
            have ha : ‖(A ^ (p.1 + p.2)) i j‖ ≤ (1 / 2 : ℝ) ^ N := by
              refine (norm_pow_entry_le A hS (p.1 + p.2) i j).trans ?_
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hp.2
            exact (mul_le_mul hb ha (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
        _ = (((Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 < N))).card : ℝ) *
              (1 / 2 : ℝ) ^ N := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((N : ℝ) ^ 2) * (1 / 2 : ℝ) ^ N := by
            gcongr
            have hcard : ((Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 < N))).card ≤
                (Finset.range N ×ˢ Finset.range N).card := Finset.card_filter_le _ _
            have hcard2 : (Finset.range N ×ˢ Finset.range N).card = N ^ 2 := by
              rw [Finset.card_product, Finset.card_range, sq]
            exact_mod_cast hcard.trans_eq hcard2
    have hzero_lim : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2) * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      have hbound : ∀ N : ℕ, 1 ≤ N → ((N : ℝ) ^ 2) * (1 / 2 : ℝ) ^ N ≤ 48 / (N : ℝ) := by
        intro N hN
        have hchoose : (N + 3).choose 3 ≤ 2 ^ (N + 3) := by
          rw [← Nat.sum_range_choose (N + 3)]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        have hcub : N ^ 3 ≤ 6 * (N + 3).choose 3 := by
          have hdesc := Nat.descFactorial_eq_factorial_mul_choose (N + 3) 3
          have h3 : Nat.descFactorial (N + 3) 3 = (N + 3) * (N + 2) * (N + 1) := by
            simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
            ring
          rw [h3] at hdesc
          have h6 : Nat.factorial 3 = 6 := by decide
          rw [h6] at hdesc
          have hprod : N ^ 3 ≤ (N + 3) * (N + 2) * (N + 1) := by nlinarith
          omega
        have hnat : N ^ 3 ≤ 48 * 2 ^ N := by
          calc
            N ^ 3 ≤ 6 * (N + 3).choose 3 := hcub
            _ ≤ 6 * 2 ^ (N + 3) := by omega
            _ = 48 * 2 ^ N := by rw [pow_add]; ring
        have hreal : (N : ℝ) ^ 3 ≤ 48 * (2 : ℝ) ^ N := by exact_mod_cast hnat
        have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ h2pos hNpos]
        linarith
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (48 : ℝ))).div_atTop tendsto_natCast_atTop_atTop) ?_ ?_
      · exact Eventually.of_forall fun N => by positivity
      · filter_upwards [eventually_ge_atTop 1] with N hN
        exact hbound N hN
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_lim ?_ ?_
    · exact Eventually.of_forall fun N => norm_nonneg _
    · filter_upwards [eventually_ge_atTop 2] with N hN
      exact hdiff_bound N hN
  exact tendsto_nhds_unique hFF_tendsto hS_tendsto

/-! ### Part 2: Complex symmetric invertible matrix factorization `Pᵀ * P = S` -/

private lemma exists_det_ne_zero_transpose_mul_self_of_top_left {r : ℕ}
    (S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (hS : Sᵀ = S) (hdet : S.det ≠ 0)
    (h00 : S 0 0 ≠ 0)
    (ih : ∀ S' : Matrix (Fin r) (Fin r) ℂ, S'ᵀ = S' → S'.det ≠ 0 →
      ∃ P' : Matrix (Fin r) (Fin r) ℂ, P'.det ≠ 0 ∧ P'ᵀ * P' = S') :
    ∃ P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ, P.det ≠ 0 ∧ Pᵀ * P = S := by
  let a : ℂ := S 0 0
  obtain ⟨z, hz2⟩ := IsAlgClosed.exists_pow_nat_eq a (by norm_num : 0 < 2)
  have hz : z ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at hz2
    exact h00 hz2.symm
  let w : Fin r → ℂ := fun j => S 0 j.succ
  have hw_sym : ∀ i : Fin r, S i.succ 0 = w i := fun i => by
    have := congr_fun (congr_fun hS i.succ) 0
    simpa [w] using this.symm
  let S' : Matrix (Fin r) (Fin r) ℂ := fun i j => S i.succ j.succ - a⁻¹ * w i * w j
  have hS'_sym : S'ᵀ = S' := by
    ext i j
    have hij := congr_fun (congr_fun hS j.succ) i.succ
    simp only [transpose_apply] at hij ⊢
    dsimp [S']
    rw [hij]
    ring
  let L : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    Fin.cons (Fin.cons z (fun j => z⁻¹ * w j)) (fun i => Fin.cons 0 (fun j => (1 : Matrix (Fin r) (Fin r) ℂ) i j))
  let D : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    Fin.cons (Fin.cons 1 0) (fun i => Fin.cons 0 (fun j => S' i j))
  have hL_det : L.det = z := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hsub : L.submatrix (Fin.succAbove 0) Fin.succ = 1 := by
      ext i j
      change L (Fin.succAbove 0 i) j.succ = (1 : Matrix (Fin r) (Fin r) ℂ) i j
      simp [L, Fin.succAbove_zero, Matrix.one_apply]
    have hrest : ∑ i : Fin r, (-1 : ℂ) ^ (i.succ : ℕ) * L i.succ 0 *
        (L.submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [L]
    rw [hrest, add_zero, hsub, det_one]
    simp [L]
  have hD_det : D.det = S'.det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have hsub : D.submatrix (Fin.succAbove 0) Fin.succ = S' := by
      ext i j
      change D (Fin.succAbove 0 i) j.succ = S' i j
      simp [D, Fin.succAbove_zero]
    have hrest : ∑ i : Fin r, (-1 : ℂ) ^ (i.succ : ℕ) * D i.succ 0 *
        (D.submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [D]
    rw [hrest, add_zero, hsub]
    simp [D]
  have hDL : D * L =
      Fin.cons (Fin.cons z (fun j => z⁻¹ * w j)) (fun i => Fin.cons 0 (fun j => S' i j)) := by
    ext i j
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp [D, L, Fin.sum_univ_succ, Matrix.one_apply]
  have hS_eq : Lᵀ * D * L = S := by
    rw [Matrix.mul_assoc]
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [transpose_apply, hDL]
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [Fin.sum_univ_succ, L, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero,
        Finset.sum_const_zero]
      calc
        z * z = z ^ 2 := by ring
        _ = a := hz2
    · simp only [Fin.sum_univ_succ, L, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero,
        Finset.sum_const_zero]
      calc
        z * (z⁻¹ * w j') = (z * z⁻¹) * w j' := by ring
        _ = w j' := by rw [mul_inv_cancel₀ hz, one_mul]
    · simp only [Fin.sum_univ_succ, L, Fin.cons_zero, Fin.cons_succ, mul_zero, add_zero,
        Finset.sum_const_zero]
      calc
        (z⁻¹ * w i') * z = (z * z⁻¹) * w i' := by ring
        _ = w i' := by rw [mul_inv_cancel₀ hz, one_mul]
        _ = S i'.succ 0 := (hw_sym i').symm
    · simp only [Fin.sum_univ_succ, L, Fin.cons_zero, Fin.cons_succ, Matrix.one_apply]
      have hsum : (∑ x : Fin r, (if x = i' then (1 : ℂ) else 0) * S' x j') = S' i' j' := by simp
      rw [hsum]
      have hza : z⁻¹ * w i' * (z⁻¹ * w j') = a⁻¹ * w i' * w j' := by
        rw [← hz2]
        field_simp [hz]
      rw [hza]
      dsimp [S']
      ring
  have hS'_det : S'.det ≠ 0 := by
    intro h0
    apply hdet
    rw [← hS_eq, det_mul, det_mul, hD_det, h0, mul_zero, zero_mul]
  obtain ⟨P', hP'_det, hP'_eq⟩ := ih S' hS'_sym hS'_det
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    Fin.cons (Fin.cons 1 0) (fun i => Fin.cons 0 (fun j => P' i j))
  refine ⟨B * L, ?_, ?_⟩
  · have hB_det : B.det = P'.det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hsub : B.submatrix (Fin.succAbove 0) Fin.succ = P' := by
        ext i j
        change B (Fin.succAbove 0 i) j.succ = P' i j
        simp [B, Fin.succAbove_zero]
      have hrest : ∑ i : Fin r, (-1 : ℂ) ^ (i.succ : ℕ) * B i.succ 0 *
          (B.submatrix i.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_; simp [B]
      rw [hrest, add_zero, hsub]; simp [B]
    rw [det_mul, hB_det, hL_det]
    exact mul_ne_zero hP'_det hz
  · have hBB : Bᵀ * B = D := by
      ext i j
      rw [Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply]
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [B, D, Fin.sum_univ_succ]
      · simp [B, D, Fin.sum_univ_succ]
      · simp [B, D, Fin.sum_univ_succ]
      · simp only [Fin.sum_univ_succ, B, D, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add]
        have := congr_fun (congr_fun hP'_eq i') j'
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using this
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ B L, hBB, ← Matrix.mul_assoc Lᵀ D L,
      hS_eq]

private lemma exists_det_ne_zero_transpose_mul_self :
    ∀ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℂ), Sᵀ = S → S.det ≠ 0 →
      ∃ P : Matrix (Fin r) (Fin r) ℂ, P.det ≠ 0 ∧ Pᵀ * P = S := by
  intro r
  induction r with
  | zero =>
    intro S _ _
    exact ⟨1, by simp, Subsingleton.elim _ _⟩
  | succ r ih =>
    have hdiag : ∀ (S : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ), Sᵀ = S → S.det ≠ 0 →
        (∃ i : Fin (r + 1), S i i ≠ 0) →
        ∃ P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ, P.det ≠ 0 ∧ Pᵀ * P = S := by
      intro S hS hdet ⟨i, hi⟩
      let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 i
      let E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := fun a b => if σ a = b then 1 else 0
      have hE_mul : Eᵀ * S * E = S.submatrix σ σ := by
        ext a b
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
        simp only [E, submatrix_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
        have h1 : ∀ y, (∑ x, if σ x = a then S x y else 0) = S (σ a) y := fun y => by
          rw [Finset.sum_eq_single (σ a)]
          · simp [σ]
          · intro x _ hx
            have hne : σ x ≠ a := fun h => hx (by rw [← h, Equiv.swap_apply_self])
            exact if_neg hne
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        simp_rw [h1]
        rw [Finset.sum_eq_single (σ b)]
        · simp [σ]
        · intro y _ hy
          have hne : σ y ≠ b := fun h => hy (by rw [← h, Equiv.swap_apply_self])
          exact if_neg hne
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hEE : E * Eᵀ = 1 := by
        ext a b
        rw [Matrix.mul_apply]
        change (∑ x, E a x * E b x) = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) a b
        simp only [E, Matrix.one_apply, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_eq_single (σ a)]
        · simp [σ.injective.eq_iff, eq_comm]
        · intro x _ hx; rw [if_neg (Ne.symm hx)]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hEE' : Eᵀ * E = 1 := mul_eq_one_comm.mp hEE
      have hE_det : E.det ≠ 0 := by
        intro h0
        have := congr_arg Matrix.det hEE
        rw [det_mul, h0, zero_mul, det_one] at this
        exact zero_ne_one this
      have hS'_sym : (S.submatrix σ σ)ᵀ = S.submatrix σ σ := by
        ext a b
        simpa [submatrix_apply] using congr_fun (congr_fun hS (σ a)) (σ b)
      have hS'_det : (S.submatrix σ σ).det ≠ 0 := by
        rw [← hE_mul, det_mul, det_mul, det_transpose]
        exact mul_ne_zero (mul_ne_zero hE_det hdet) hE_det
      have hS'_00 : (S.submatrix σ σ) 0 0 ≠ 0 := by
        simpa [submatrix_apply, σ] using hi
      obtain ⟨P', hP'_det, hP'_eq⟩ :=
        exists_det_ne_zero_transpose_mul_self_of_top_left (S.submatrix σ σ) hS'_sym hS'_det hS'_00 ih
      refine ⟨P' * Eᵀ, ?_, ?_⟩
      · rw [det_mul, det_transpose]
        exact mul_ne_zero hP'_det hE_det
      · calc
          (P' * Eᵀ)ᵀ * (P' * Eᵀ) = E * (P'ᵀ * P') * Eᵀ := by
            rw [transpose_mul, transpose_transpose]; simp [Matrix.mul_assoc]
          _ = E * (Eᵀ * S * E) * Eᵀ := by rw [hP'_eq, hE_mul]
          _ = (E * Eᵀ) * S * (E * Eᵀ) := by simp [Matrix.mul_assoc]
          _ = S := by rw [hEE, Matrix.one_mul, Matrix.mul_one]
    intro S hS hdet
    by_cases h_exists : ∃ i : Fin (r + 1), S i i ≠ 0
    · exact hdiag S hS hdet h_exists
    · push_neg at h_exists
      have hS_ne : S ≠ 0 := by
        intro h0
        apply hdet
        rw [h0, det_zero]
      have h_off : ∃ i j : Fin (r + 1), i ≠ j ∧ S i j ≠ 0 := by
        by_contra hnone
        push_neg at hnone
        apply hS_ne
        ext i j
        by_cases hij : i = j
        · subst hij; exact h_exists i
        · exact hnone i j hij
      rcases h_off with ⟨i, j, hij, hij_ne⟩
      let E : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.transvection i j 1
      let E_inv : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.transvection i j (-1)
      have hEE : E * E_inv = 1 := by
        dsimp [E, E_inv, Matrix.transvection]
        rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
        have hzero : Matrix.single i j (1 : ℂ) * Matrix.single i j (-1 : ℂ) = 0 := by
          ext a b
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun x _ => ?_
          simp only [Matrix.single_apply]
          split_ifs with h1 h2
          · exact absurd (h1.2.trans h2.1.symm) hij.symm
          · simp
          · simp
          · simp
        rw [hzero, add_zero, add_assoc]
        have hadd : Matrix.single i j (1 : ℂ) + Matrix.single i j (-1 : ℂ) = 0 := by
          ext a b; simp only [Matrix.add_apply, Matrix.single_apply, Matrix.zero_apply]
          split_ifs <;> ring
        rw [add_comm (Matrix.single i j (-1 : ℂ)) (Matrix.single i j (1 : ℂ)), hadd, add_zero]
      have hE_det : E.det = 1 := Matrix.det_transvection_of_ne i j hij 1
      let S₁ := Eᵀ * S * E
      have hS₁_sym : S₁ᵀ = S₁ := by
        dsimp [S₁]
        rw [transpose_mul, transpose_mul, transpose_transpose, hS, Matrix.mul_assoc]
      have hS₁_det : S₁.det ≠ 0 := by
        dsimp [S₁]
        rw [det_mul, det_mul, det_transpose, hE_det, one_mul, mul_one]
        exact hdet
      have hS₁_jj : S₁ j j ≠ 0 := by
        have hval : S₁ j j = 2 * S i j := by
          dsimp [S₁, E]
          rw [Matrix.mul_apply]
          simp_rw [Matrix.mul_apply]
          simp only [transpose_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
            Matrix.single_apply, eq_self_iff_true, and_true]
          have h1 : ∀ x : Fin (r + 1),
              (∑ y : Fin (r + 1), ((if y = j then (1 : ℂ) else 0) + if i = y then 1 else 0) * S y x) =
              S j x + S i x := by
            intro x
            simp_rw [add_mul]
            rw [Finset.sum_add_distrib]
            simp [eq_comm]
          have h2 : ∑ x : Fin (r + 1), (S j x + S i x) *
              ((if x = j then (1 : ℂ) else 0) + if i = x then 1 else 0) =
              (S j j + S i j) + (S j i + S i i) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib]
            simp [eq_comm]
          rw [Finset.sum_congr rfl fun x _ => by rw [h1 x]]
          rw [h2, h_exists j, h_exists i]
          have hji : S j i = S i j := congr_fun (congr_fun hS j) i |>.symm
          rw [hji]
          ring
        rw [hval]
        exact mul_ne_zero (by norm_num) hij_ne
      obtain ⟨P', hP'_det, hP'_eq⟩ := hdiag S₁ hS₁_sym hS₁_det ⟨j, hS₁_jj⟩
      refine ⟨P' * E_inv, ?_, ?_⟩
      · have hEi_det : E_inv.det = 1 := Matrix.det_transvection_of_ne i j hij (-1)
        rw [det_mul, hEi_det, mul_one]
        exact hP'_det
      · have hEE' : E * E_inv = 1 := hEE
        calc
          (P' * E_inv)ᵀ * (P' * E_inv) = E_invᵀ * (P'ᵀ * P') * E_inv := by
            rw [transpose_mul]; simp [Matrix.mul_assoc]
          _ = E_invᵀ * (Eᵀ * S * E) * E_inv := by rw [hP'_eq]
          _ = (E * E_inv)ᵀ * S * (E * E_inv) := by
            rw [transpose_mul]; simp [Matrix.mul_assoc]
          _ = S := by rw [hEE', transpose_one, Matrix.one_mul, Matrix.mul_one]

private lemma surj_symDetOne (r : ℕ) (S : OMA.S_mo_218919.SymDetOne r) :
    ∃ g : SpecialLinearGroup (Fin r) ℂ, (g : Matrix (Fin r) (Fin r) ℂ)ᵀ * g = S.1 := by
  have hS_det : S.1.det ≠ 0 := by rw [S.2.2]; exact one_ne_zero
  obtain ⟨P, hP_det, hP_eq⟩ := exists_det_ne_zero_transpose_mul_self r S.1 S.2.1 hS_det
  have hsq : P.det ^ 2 = 1 := by
    calc
      P.det ^ 2 = P.det * P.det := sq _
      _ = Pᵀ.det * P.det := by rw [det_transpose]
      _ = (Pᵀ * P).det := (det_mul _ _).symm
      _ = S.1.det := by rw [hP_eq]
      _ = 1 := S.2.2
  rcases sq_eq_one_iff.mp hsq with hp | hm
  · exact ⟨⟨P, hp⟩, hP_eq⟩
  · cases r with
    | zero =>
      have : P.det = 1 := by simp [Matrix.det_fin_zero]
      rw [this] at hm
      norm_num at hm
    | succ m =>
      let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Matrix.diagonal (fun i => if i = 0 then -1 else 1)
      have hD_det : D.det = -1 := by
        rw [det_diagonal, Fin.prod_univ_succ]
        simp
      have hDD : Dᵀ * D = 1 := by
        ext i j
        simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.one_apply,
          Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; by_cases h0 : i = 0 <;> simp [h0]
        · have hne : ¬ (i = j) := hij
          by_cases hi0 : i = 0
          · have hj0 : j ≠ 0 := fun h => hij (hi0.trans h.symm)
            simp [hij, hi0]
          · simp [hij, hi0]
      have hDP_det : (D * P).det = 1 := by
        rw [det_mul, hD_det, hm]; norm_num
      refine ⟨⟨D * P, hDP_det⟩, ?_⟩
      change (D * P)ᵀ * (D * P) = S.1
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᵀ D P, hDD, Matrix.one_mul, hP_eq]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_218919.main := by
  intro r
  let f : SpecialLinearGroup (Fin r) ℂ → OMA.S_mo_218919.SymDetOne r := fun g =>
    ⟨(g : Matrix (Fin r) (Fin r) ℂ)ᵀ * g, by
      refine ⟨by rw [transpose_mul, transpose_transpose], ?_⟩
      rw [det_mul, det_transpose, g.det_coe, mul_one]⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.matrix_transpose).mul continuous_subtype_val
  have hf_wd : ∀ g₁ g₂ : SpecialLinearGroup (Fin r) ℂ,
      MulAction.orbitRel (OMA.S_mo_218919.SO r) (SpecialLinearGroup (Fin r) ℂ) g₁ g₂ →
      f g₁ = f g₂ := by
    rintro _ g₂ ⟨k, rfl⟩
    ext i j
    have hk : ((k : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᵀ *
        (k : SpecialLinearGroup (Fin r) ℂ) = 1 := k.2
    have hmul : (((k • g₂ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᵀ *
        ((k • g₂ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)) =
        (g₂ : Matrix (Fin r) (Fin r) ℂ)ᵀ * (g₂ : Matrix (Fin r) (Fin r) ℂ) := by
      have hcoe : ((k • g₂ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) =
          (k : Matrix (Fin r) (Fin r) ℂ) * (g₂ : Matrix (Fin r) (Fin r) ℂ) := rfl
      rw [hcoe, transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc _ (k : Matrix (Fin r) (Fin r) ℂ), hk, Matrix.one_mul]
    exact congr_fun (congr_fun hmul i) j
  let toFun : OMA.S_mo_218919.Orbits r → OMA.S_mo_218919.SymDetOne r :=
    Quotient.lift f hf_wd
  have hto_cont : Continuous toFun := Continuous.quotient_lift hf_cont hf_wd
  have hto_inj : Function.Injective toFun := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.ind with
    | _ g₁ =>
      induction q₂ using Quotient.ind with
      | _ g₂ =>
        apply Quotient.sound
        have heq : (g₁ : Matrix (Fin r) (Fin r) ℂ)ᵀ * g₁ =
            (g₂ : Matrix (Fin r) (Fin r) ℂ)ᵀ * g₂ := congr_arg Subtype.val hq
        refine ⟨⟨g₁ * g₂⁻¹, ?_⟩, ?_⟩
        · have hcoe : ((g₁ * g₂⁻¹ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) =
              (g₁ : Matrix (Fin r) (Fin r) ℂ) * ((g₂⁻¹ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := rfl
          change ((g₁ * g₂⁻¹ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)ᵀ *
              ((g₁ * g₂⁻¹ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = 1
          rw [hcoe, transpose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (g₁ : Matrix (Fin r) (Fin r) ℂ)ᵀ, heq]
          have hinv : ((g₂⁻¹ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) *
              (g₂ : Matrix (Fin r) (Fin r) ℂ) = 1 := congrArg Subtype.val (inv_mul_cancel g₂)
          have hinv' : (g₂ : Matrix (Fin r) (Fin r) ℂ) *
              ((g₂⁻¹ : SpecialLinearGroup (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) = 1 :=
            congrArg Subtype.val (mul_inv_cancel g₂)
          rw [Matrix.mul_assoc (g₂ : Matrix (Fin r) (Fin r) ℂ)ᵀ, hinv', Matrix.mul_one]
          rw [← transpose_mul, hinv', transpose_one]
        · change (g₁ * g₂⁻¹) * g₂ = g₁
          simp [mul_assoc]
  have hto_surj : Function.Surjective toFun := by
    intro S
    obtain ⟨g, hg⟩ := surj_symDetOne r S
    refine ⟨Quotient.mk _ g, ?_⟩
    ext i j
    exact congr_fun (congr_fun hg i) j
  let e0 : OMA.S_mo_218919.Orbits r ≃ OMA.S_mo_218919.SymDetOne r :=
    Equiv.ofBijective toFun ⟨hto_inj, hto_surj⟩
  have hinv_cont : Continuous e0.symm := by
    rw [continuous_iff_continuousAt]
    intro S₀
    obtain ⟨g₀, hg₀⟩ := surj_symDetOne r S₀
    let g₀inv : Matrix (Fin r) (Fin r) ℂ := (g₀⁻¹ : SpecialLinearGroup (Fin r) ℂ)
    let trans : OMA.S_mo_218919.SymDetOne r → Matrix (Fin r) (Fin r) ℂ := fun S =>
      g₀invᵀ * S.1 * g₀inv
    have htrans_cont : Continuous trans := by
      dsimp [trans]
      exact (continuous_const.mul continuous_subtype_val).mul continuous_const
    have hinv1 : g₀inv * (g₀ : Matrix (Fin r) (Fin r) ℂ) = 1 :=
      congrArg Subtype.val (inv_mul_cancel g₀)
    have hinv3 : (g₀ : Matrix (Fin r) (Fin r) ℂ) * g₀inv = 1 :=
      congrArg Subtype.val (mul_inv_cancel g₀)
    have htrans_S₀ : trans S₀ = 1 := by
      dsimp [trans]
      rw [← hg₀]
      calc
        g₀invᵀ * ((g₀ : Matrix (Fin r) (Fin r) ℂ)ᵀ * g₀) * g₀inv
          = (g₀invᵀ * (g₀ : Matrix (Fin r) (Fin r) ℂ)ᵀ) * ((g₀ : Matrix (Fin r) (Fin r) ℂ) * g₀inv) := by
            simp [Matrix.mul_assoc]
        _ = ((g₀ : Matrix (Fin r) (Fin r) ℂ) * g₀inv)ᵀ * ((g₀ : Matrix (Fin r) (Fin r) ℂ) * g₀inv) := by
            rw [transpose_mul]
        _ = 1 := by rw [hinv3, transpose_one, Matrix.one_mul]
    have hsqrt_contAt : ContinuousAt (fun S : Matrix (Fin r) (Fin r) ℂ => sqrtMat S) 1 := by
      have hmem : {S : Matrix (Fin r) (Fin r) ℂ | matNorm (S - 1) < 1 / 2} ∈ 𝓝 (1 : Matrix (Fin r) (Fin r) ℂ) := by
        have hopen : IsOpen {S : Matrix (Fin r) (Fin r) ℂ | matNorm (S - 1) < 1 / 2} :=
          isOpen_lt (continuous_matNorm.comp (continuous_id.sub continuous_const)) continuous_const
        refine hopen.mem_nhds ?_
        simp [matNorm]
      exact continuousOn_sqrtMat.continuousAt hmem
    have hdet_at1 : ContinuousAt (fun S : Matrix (Fin r) (Fin r) ℂ => (sqrtMat S).det) 1 :=
      (Continuous.continuousAt continuous_id.matrix_det).comp hsqrt_contAt
    let Bset : Set (Matrix (Fin r) (Fin r) ℂ) :=
      {S | matNorm (S - 1) < 1 / 2 ∧ ‖(sqrtMat S).det - 1‖ < 1}
    have hball_nhds : Bset ∈ 𝓝 (1 : Matrix (Fin r) (Fin r) ℂ) := by
      refine Filter.inter_mem ?_ ?_
      · have hopen : IsOpen {S : Matrix (Fin r) (Fin r) ℂ | matNorm (S - 1) < 1 / 2} :=
          isOpen_lt (continuous_matNorm.comp (continuous_id.sub continuous_const)) continuous_const
        exact hopen.mem_nhds (by simp [matNorm])
      · have hpre : {S : Matrix (Fin r) (Fin r) ℂ | ‖(sqrtMat S).det - 1‖ < 1} =
            (fun S : Matrix (Fin r) (Fin r) ℂ => (sqrtMat S).det) ⁻¹' Metric.ball 1 1 := by
          ext S; simp [Metric.mem_ball, dist_eq_norm]
        change {S : Matrix (Fin r) (Fin r) ℂ | ‖(sqrtMat S).det - 1‖ < 1} ∈ 𝓝 (1 : Matrix (Fin r) (Fin r) ℂ)
        rw [hpre]
        refine hdet_at1.preimage_mem_nhds ?_
        simpa [sqrtMat_one, det_one] using Metric.ball_mem_nhds (1 : ℂ) one_pos
    have hU : trans ⁻¹' Bset ∈ 𝓝 S₀ :=
      htrans_cont.continuousAt.preimage_mem_nhds (by simpa [htrans_S₀] using hball_nhds)
    have hdet_sec : ∀ S : OMA.S_mo_218919.SymDetOne r, S ∈ trans ⁻¹' Bset →
        (sqrtMat (trans S) * g₀).det = 1 := by
      intro S hS
      rcases hS with ⟨hnorm, hdet1⟩
      have htrans_det : (trans S).det = 1 := by
        dsimp [trans]
        rw [det_mul, det_mul, det_transpose, S.2.2, mul_one]
        have hg0inv_det : g₀inv.det = 1 := (g₀⁻¹).det_coe
        rw [hg0inv_det, one_mul]
      have hsq : (sqrtMat (trans S)).det ^ 2 = 1 := by
        rw [sq, ← det_mul, sqrtMat_sq _ hnorm.le, htrans_det]
      have hsqrt_det : (sqrtMat (trans S)).det = 1 := by
        rcases sq_eq_one_iff.mp hsq with hp | hm
        · exact hp
        · exfalso
          rw [hm] at hdet1
          have h2 : ‖(-1 : ℂ) - 1‖ = 2 := by
            have : (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) := by push_cast; ring
            rw [this, Complex.norm_real, Real.norm_eq_abs]
            norm_num
          linarith
      rw [det_mul, hsqrt_det, g₀.det_coe, mul_one]
    classical
    let sec : OMA.S_mo_218919.SymDetOne r → SpecialLinearGroup (Fin r) ℂ := fun S =>
      if h : S ∈ trans ⁻¹' Bset then ⟨sqrtMat (trans S) * g₀, hdet_sec S h⟩ else g₀
    have hsec_eq : ∀ S ∈ trans ⁻¹' Bset, e0.symm S = Quotient.mk _ (sec S) := by
      intro S hS
      apply hto_inj
      have happ := e0.apply_symm_apply S
      change toFun (e0.symm S) = S at happ
      rw [happ]
      change S = toFun (Quotient.mk _ (sec S))
      ext i j
      have hsec_val : (sec S : Matrix (Fin r) (Fin r) ℂ) = sqrtMat (trans S) * g₀ := by
        simp [sec, hS]
      change S.1 i j = ((sec S : Matrix (Fin r) (Fin r) ℂ)ᵀ * (sec S : Matrix (Fin r) (Fin r) ℂ)) i j
      rw [hsec_val]
      have htrans_sym : (trans S)ᵀ = trans S := by
        dsimp [trans]
        rw [transpose_mul, transpose_mul, transpose_transpose, S.2.1, Matrix.mul_assoc]
      have hprod : (sqrtMat (trans S) * (g₀ : Matrix (Fin r) (Fin r) ℂ))ᵀ *
          (sqrtMat (trans S) * (g₀ : Matrix (Fin r) (Fin r) ℂ)) = S.1 := by
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (sqrtMat (trans S))ᵀ,
          sqrtMat_transpose, htrans_sym, sqrtMat_sq _ hS.1.le]
        dsimp [trans]
        calc
          (g₀ : Matrix (Fin r) (Fin r) ℂ)ᵀ * ((g₀invᵀ * S.1 * g₀inv) * (g₀ : Matrix (Fin r) (Fin r) ℂ))
            = ((g₀ : Matrix (Fin r) (Fin r) ℂ)ᵀ * g₀invᵀ) * S.1 * (g₀inv * (g₀ : Matrix (Fin r) (Fin r) ℂ)) := by
              simp [Matrix.mul_assoc]
          _ = ((g₀inv * (g₀ : Matrix (Fin r) (Fin r) ℂ))ᵀ) * S.1 * (g₀inv * (g₀ : Matrix (Fin r) (Fin r) ℂ)) := by
              rw [transpose_mul]
          _ = S.1 := by rw [hinv1, transpose_one, Matrix.one_mul, Matrix.mul_one]
      rw [hprod]
    have hsec_cont : ContinuousAt
        (fun S => (Quotient.mk _ (sec S) : OMA.S_mo_218919.Orbits r)) S₀ := by
      have hsub : ContinuousAt sec S₀ := by
        have hsec_coe : ∀ S ∈ trans ⁻¹' Bset,
            (sec S : Matrix (Fin r) (Fin r) ℂ) = sqrtMat (trans S) * (g₀ : Matrix (Fin r) (Fin r) ℂ) :=
          fun S hS => by simp [sec, hS]
        erw [Topology.IsInducing.subtypeVal.continuousAt_iff]
        have hmat : ContinuousAt (fun S => sqrtMat (trans S) * (g₀ : Matrix (Fin r) (Fin r) ℂ)) S₀ := by
          have h1 : ContinuousAt (fun S => sqrtMat (trans S)) S₀ :=
            (htrans_S₀ ▸ hsqrt_contAt).comp htrans_cont.continuousAt
          exact h1.mul continuousAt_const
        refine hmat.congr ?_
        filter_upwards [hU] with S hS
        exact (hsec_coe S hS).symm
      exact ((continuous_quotient_mk' :
        Continuous (Quotient.mk (MulAction.orbitRel (OMA.S_mo_218919.SO r)
          (SpecialLinearGroup (Fin r) ℂ)))).continuousAt).comp hsub
    exact hsec_cont.congr (Eventually.mono hU fun S hS => (hsec_eq S hS).symm)
  refine ⟨⟨e0, hto_cont, hinv_cont⟩, fun g => rfl⟩
