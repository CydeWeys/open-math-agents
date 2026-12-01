import OMAStatements.S_mo_359739
import Mathlib

open OMA.S_mo_359739

theorem OMA.solution : type_of% @OMA.S_mo_359739.main := by
  intro n
  induction n with
  | zero => norm_num [u]
  | succ n ih =>
    have hu : 1 ≤ u n := by
      have : (0 : ℝ) ≤ (n : ℝ) / 4 := by positivity
      linarith
    have he1 : (2.7 : ℝ) ≤ Real.exp 1 := le_of_lt (by linarith [Real.exp_one_gt_d9])
    have hey : (u n - 1) + 1 ≤ Real.exp (u n - 1) := Real.add_one_le_exp (u n - 1)
    have hexp : Real.exp (u n) = Real.exp 1 * Real.exp (u n - 1) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hstep : u n + 1 / 4 ≤ Real.exp (u n) - 1 := by
      have hmul : (2.7 : ℝ) * u n ≤ Real.exp 1 * Real.exp (u n - 1) :=
        mul_le_mul he1 (by linarith) (by linarith) (by positivity)
      linarith
    have hcast : 1 + ((n + 1 : ℕ) : ℝ) / 4 = (1 + (n : ℝ) / 4) + 1 / 4 := by
      push_cast
      ring
    rw [u, hcast]
    linarith
