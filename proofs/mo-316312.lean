import OMAStatements.S_mo_316312
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316312.main := by
  intro n α w hw hα0 hα1
  dsimp only
  set t : ℝ := min 1 (α / (w * (1 - α)))
  have ht0 : 0 < t := lt_min one_pos (div_pos hα0 (mul_pos (by linarith) (by linarith)))
  have ht1 : t ≤ 1 := min_le_left _ _
  have hpow_pos : 0 < t ^ (α * (n : ℝ)) := Real.rpow_pos_of_pos ht0 _
  rw [le_div_iff₀ hpow_pos, Finset.sum_mul]
  calc
    ∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
        (n.choose i : ℝ) * w ^ i * t ^ (α * (n : ℝ))
      ≤ ∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
          (n.choose i : ℝ) * (w * t) ^ i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hle : (i : ℝ) ≤ α * (n : ℝ) := (Finset.mem_filter.mp hi).2
        have htp : t ^ (α * (n : ℝ)) ≤ t ^ i := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hle
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left htp (by positivity)
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (w * t) ^ i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
        intro i _ _
        positivity
    _ = (1 + w * t) ^ n := by
        rw [add_comm (1 : ℝ) (w * t), add_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_comm]
