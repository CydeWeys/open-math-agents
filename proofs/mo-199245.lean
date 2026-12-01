import OMAStatements.S_mo_199245

open OMA.S_mo_199245

theorem OMA.solution : type_of% @OMA.S_mo_199245.main := by
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    have hpoly : (y - 2) * (y + 1) ^ 2 = 0 := by
      calc (y - 2) * (y + 1) ^ 2
          = (y ^ 2 - 2) * y - 2 - y := by ring
        _ = x * y - 2 - y := by rw [h1]
        _ = 0 := by rw [h2, sub_self]
    rcases mul_eq_zero.mp hpoly with hy2 | hy1
    · have hy : y = 2 := sub_eq_zero.mp hy2
      left
      refine ⟨?_, hy⟩
      rw [← h1, hy]
      norm_num
    · have hy : y = -1 := eq_neg_of_add_eq_zero_left (mul_self_eq_zero.mp (by simpa [sq] using hy1))
      right
      refine ⟨?_, hy⟩
      rw [← h1, hy]
      norm_num
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> norm_num
