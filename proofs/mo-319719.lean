import OMAStatements.S_mo_319719

theorem OMA.solution : type_of% @OMA.S_mo_319719.main := by
  have hmono : StrictMono (fun k : ℕ => ((k : ℚ) + 1) * harmonic k) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hk_nonneg : (0 : ℚ) ≤ harmonic k := by
      induction k with
      | zero => simp
      | succ k ih => rw [harmonic_succ]; positivity
    rw [harmonic_succ]
    have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    push_cast
    calc
      ((k : ℚ) + 1) * harmonic k
          < ((k : ℚ) + 1) * harmonic k + (harmonic k + ((k : ℚ) + 1 + 1) / ((k : ℚ) + 1)) := by
            have hpos : (0 : ℚ) < ((k : ℚ) + 1 + 1) / ((k : ℚ) + 1) := by positivity
            linarith
      _ = ((k : ℚ) + 1 + 1) * (harmonic k + ((k : ℚ) + 1)⁻¹) := by
            field_simp
            ring
  refine ⟨hmono, fun c n m hn hm => hmono.injective ?_⟩
  have hn' : ((n : ℚ) + 1) * harmonic n = c := by
    rw [hn]
    have : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  have hm' : ((m : ℚ) + 1) * harmonic m = c := by
    rw [hm]
    have : (m : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  exact hn'.trans hm'.symm
