import OMAStatements.S_mo_198857
import Mathlib

namespace OMA.P_mo_198857

open OMA.S_mo_198857

private theorem abs_pow_sub_pow_le {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) :
    |x ^ N - y ^ N| ≤ (N : ℝ) * |x - y| := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : x ^ (N + 1) - y ^ (N + 1) = x * (x ^ N - y ^ N) + (x - y) * y ^ N := by ring
    rw [hsplit]
    have hyN0 : 0 ≤ y ^ N := pow_nonneg hy0 N
    have hyN1 : y ^ N ≤ 1 := pow_le_one₀ hy0 hy1
    calc
      |x * (x ^ N - y ^ N) + (x - y) * y ^ N|
        ≤ |x * (x ^ N - y ^ N)| + |(x - y) * y ^ N| := abs_add_le _ _
      _ = x * |x ^ N - y ^ N| + |x - y| * y ^ N := by
          rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg hyN0]
      _ ≤ 1 * ((N : ℝ) * |x - y|) + |x - y| * 1 := by
          have h1 : x * |x ^ N - y ^ N| ≤ 1 * ((N : ℝ) * |x - y|) :=
            mul_le_mul hx1 ih (abs_nonneg _) zero_le_one
          have h2 : |x - y| * y ^ N ≤ |x - y| * 1 :=
            mul_le_mul_of_nonneg_left hyN1 (abs_nonneg _)
          linarith
      _ = ((N + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

private theorem expectedMissed_eq {b N : ℕ} (p : Fin b → ℝ) (hsum : ∑ i, p i = 1) :
    expectedMissed N p = ∑ i : Fin b, (1 - p i) ^ N := by
  unfold expectedMissed
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1sub : 1 - p i = ∑ k : Fin b, if k ≠ i then p k else 0 := by
    have hsplit : ∑ k : Fin b, p k = p i + ∑ k : Fin b, if k ≠ i then p k else 0 := by
      have : ∀ k : Fin b, p k = (if k = i then p k else 0) + (if k ≠ i then p k else 0) := by
        intro k; by_cases h : k = i <;> simp [h]
      conv_lhs => rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_add_distrib]
      simp
    linarith
  rw [h1sub]
  have hpow : (∑ k : Fin b, if k ≠ i then p k else 0) ^ N =
      ∏ _j : Fin N, ∑ k : Fin b, if k ≠ i then p k else 0 := by
    simp
  rw [hpow, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∀ j : Fin N, x j ≠ i
  · simp [h]
  · simp only [h, if_false, mul_zero]
    push Not at h
    rcases h with ⟨j0, hj0⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])).symm

theorem main_proof :
    ∀ (b N : ℕ), 0 < b → ∀ (p : Fin b → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    let u := (1 : ℝ) / b
    let tv := (∑ i, |p i - u|) / 2
    expectedMissed N p = (∑ i, (1 - p i) ^ N) ∧
      |expectedMissed N p - b * (1 - u) ^ N| ≤ 2 * N * tv := by
  intro b N hb p hp hsum
  dsimp only
  have heq : expectedMissed N p = ∑ i : Fin b, (1 - p i) ^ N := expectedMissed_eq p hsum
  refine ⟨heq, ?_⟩
  rw [heq]
  have hconst : (b : ℝ) * (1 - (1 : ℝ) / b) ^ N = ∑ _i : Fin b, (1 - (1 : ℝ) / b) ^ N := by
    simp
  rw [hconst, ← Finset.sum_sub_distrib]
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hu0 : 0 ≤ (1 : ℝ) / b := by positivity
  have hu1 : (1 : ℝ) / b ≤ 1 := div_le_one_of_le₀ hb1 (by positivity)
  calc
    |∑ i : Fin b, ((1 - p i) ^ N - (1 - (1 : ℝ) / b) ^ N)|
      ≤ ∑ i : Fin b, |(1 - p i) ^ N - (1 - (1 : ℝ) / b) ^ N| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin b, (N : ℝ) * |p i - (1 : ℝ) / b| := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hpi1 : p i ≤ 1 := by
          rw [← hsum]
          exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
        have hlip := abs_pow_sub_pow_le (x := 1 - p i) (y := 1 - (1 : ℝ) / b)
          (by linarith) (by linarith [hp i]) (by linarith) (by linarith) N
        have habs : |(1 - p i) - (1 - (1 : ℝ) / b)| = |p i - (1 : ℝ) / b| := by
          rw [show (1 - p i) - (1 - (1 : ℝ) / b) = - (p i - (1 : ℝ) / b) by ring, abs_neg]
        rwa [habs] at hlip
    _ = 2 * (N : ℝ) * ((∑ i : Fin b, |p i - (1 : ℝ) / b|) / 2) := by
        rw [← Finset.mul_sum]
        ring

end OMA.P_mo_198857

theorem OMA.solution : type_of% @OMA.S_mo_198857.main := OMA.P_mo_198857.main_proof
