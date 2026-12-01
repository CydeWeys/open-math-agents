import OMAStatements.S_mo_369117

namespace OMA.S_mo_369117.Proof

private def U (t : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, t; 0, 1], by norm_num [Matrix.det_fin_two]⟩

private lemma U_zero : U 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma U_add (s t : ℝ) : U (s + t) = U s * U t := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma U_neg (t : ℝ) : U (-t) = (U t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← U_add, neg_add_cancel, U_zero]

private lemma U_zpow (t : ℝ) (n : ℤ) : U ((n : ℝ) * t) = (U t) ^ n := by
  induction n using Int.induction_on with
  | zero => simp [U_zero]
  | succ k ih =>
    push_cast at ih ⊢
    rw [add_mul, one_mul, U_add, ih, zpow_add_one]
  | pred k ih =>
    push_cast at ih ⊢
    rw [sub_mul, one_mul, sub_eq_add_neg, U_add, U_neg, ih, zpow_sub_one]

private lemma pow_sqrt2_sub_one_mem (k : ℕ) :
    ∃ m n : ℤ, (m : ℝ) + (n : ℝ) * √2 = (√2 - 1) ^ k := by
  induction k with
  | zero => exact ⟨1, 0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨m, n, h⟩
    refine ⟨2 * n - m, m - n, ?_⟩
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    push_cast
    calc ((2 : ℝ) * n - m) + (m - n : ℝ) * √2
        = ((m : ℝ) + (n : ℝ) * √2) * (√2 - 1) + (n : ℝ) * (2 - √2 * √2) := by ring
      _ = (√2 - 1) ^ k * (√2 - 1) := by rw [h, hsq]; ring
      _ = (√2 - 1) ^ (k + 1) := (pow_succ (√2 - 1) k).symm

theorem solution_aux : type_of% @OMA.S_mo_369117.main := by
  intro ε hε
  have h1 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : √2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < √2 - 1 := by linarith
  have hlt1 : √2 - 1 < 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hlt1
  obtain ⟨m, n, hmn⟩ := pow_sqrt2_sub_one_mem k
  refine ⟨U ((√2 - 1) ^ k), ?_, ?_, ?_⟩
  · rw [← hmn, U_add, ← mul_one (m : ℝ), U_zpow 1 m, U_zpow √2 n]
    exact Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (by left; ext i j; rfl)) m)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (by right; ext i j; rfl)) n)
  · intro h_eq
    have h01 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 2) ℝ =>
      (M : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h_eq
    change (√2 - 1) ^ k = 0 at h01
    exact (pow_pos hpos k).ne' h01
  · intro i j
    have hpow_pos : 0 < (√2 - 1) ^ k := pow_pos hpos k
    fin_cases i <;> fin_cases j <;> simp [U, hε, abs_of_pos hpow_pos, hk]

end OMA.S_mo_369117.Proof

theorem OMA.solution : type_of% @OMA.S_mo_369117.main :=
  OMA.S_mo_369117.Proof.solution_aux
