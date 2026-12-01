import OMAStatements.S_mo_454742

open OMA.S_mo_454742

theorem OMA.solution : type_of% @OMA.S_mo_454742.main := by
  intro a b c d x y hac hx1 hx2 hy1 hy2
  have hmul : (a - c) * (x - y) = 0 := by
    linear_combination (hx1 - hx2) - (hy1 - hy2)
  rcases mul_eq_zero.mp hmul with h | h
  · exact absurd (sub_eq_zero.mp h) hac
  · exact sub_eq_zero.mp h
