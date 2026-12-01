import OMAStatements.S_mo_429496

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro h
    have h0 := h 0
    simp only [abs_zero, zero_sub, abs_neg, abs_one, zero_add] at h0
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hx0 | hx1
    · rw [abs_of_neg hx0, abs_of_neg (by linarith)] at h0
      linarith
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h0
      linarith
  · rintro ⟨hx0, hx1⟩ z
    rw [abs_of_nonneg hx0, abs_of_nonpos (sub_nonpos.mpr hx1)]
    have htri : (1 : ℝ) = |z - (z - 1)| := by norm_num
    linarith [abs_sub_le z 0 (z - 1), show |z - 0| = |z| by simp,
      show |0 - (z - 1)| = |z - 1| by rw [zero_sub, abs_neg]]
