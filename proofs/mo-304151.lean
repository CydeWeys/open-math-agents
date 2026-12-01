import OMAStatements.S_mo_304151

open OMA.S_mo_304151

private lemma choose_rec_1 (m : ℕ) :
    (5 * (m + 1)).choose (m + 1) * (m + 1) *
        ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) =
      (5 * m).choose m *
        ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 5 * (m + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 5 * m by omega)
  have hsub1 : 5 * (m + 1) - (m + 1) = 4 * m + 4 := by omega
  have hsub2 : 5 * m - m = 4 * m := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hf5 : (5 * (m + 1)).factorial =
      (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1) * (5 * m).factorial := by
    rw [show 5 * (m + 1) = 5 * m + 5 by omega]
    simp only [Nat.factorial_succ]
    ring
  have hf4 : (4 * m + 4).factorial =
      (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).factorial := by
    simp only [Nat.factorial_succ]
    ring
  have hf1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hpos : 0 < m.factorial * (4 * m).factorial :=
    Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos (4 * m))
  apply Nat.mul_right_cancel hpos
  calc
    (5 * (m + 1)).choose (m + 1) * (m + 1) *
        ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) *
        (m.factorial * (4 * m).factorial)
      = (5 * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) *
          ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) * (4 * m).factorial) := by ring
    _ = (5 * (m + 1)).choose (m + 1) * (m + 1).factorial * (4 * m + 4).factorial := by
          rw [hf1, hf4]
    _ = (5 * (m + 1)).factorial := h1
    _ = (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1) *
          (5 * m).factorial := hf5
    _ = (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1) *
          ((5 * m).choose m * m.factorial * (4 * m).factorial) := by rw [← h2]
    _ = (5 * m).choose m *
          ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) *
          (m.factorial * (4 * m).factorial) := by ring

private lemma choose_rec_2 (m : ℕ) :
    (5 * (m + 1)).choose (2 * (m + 1)) * ((2 * m + 2) * (2 * m + 1)) *
        ((3 * m + 3) * (3 * m + 2) * (3 * m + 1)) =
      (5 * m).choose (2 * m) *
        ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 2 * (m + 1) ≤ 5 * (m + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show 2 * m ≤ 5 * m by omega)
  have hsub1 : 5 * (m + 1) - 2 * (m + 1) = 3 * m + 3 := by omega
  have hsub2 : 5 * m - 2 * m = 3 * m := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hf5 : (5 * (m + 1)).factorial =
      (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1) * (5 * m).factorial := by
    rw [show 5 * (m + 1) = 5 * m + 5 by omega]
    simp only [Nat.factorial_succ]
    ring
  have hf3 : (3 * m + 3).factorial =
      (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by
    simp only [Nat.factorial_succ]
    ring
  have hf2 : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    simp only [Nat.factorial_succ]
    ring
  have hpos : 0 < (2 * m).factorial * (3 * m).factorial :=
    Nat.mul_pos (Nat.factorial_pos (2 * m)) (Nat.factorial_pos (3 * m))
  apply Nat.mul_right_cancel hpos
  calc
    (5 * (m + 1)).choose (2 * (m + 1)) * ((2 * m + 2) * (2 * m + 1)) *
        ((3 * m + 3) * (3 * m + 2) * (3 * m + 1)) * ((2 * m).factorial * (3 * m).factorial)
      = (5 * (m + 1)).choose (2 * (m + 1)) * ((2 * m + 2) * (2 * m + 1) * (2 * m).factorial) *
          ((3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial) := by ring
    _ = (5 * (m + 1)).choose (2 * (m + 1)) * (2 * (m + 1)).factorial * (3 * m + 3).factorial := by
          rw [hf2, hf3]
    _ = (5 * (m + 1)).factorial := h1
    _ = (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1) *
          (5 * m).factorial := hf5
    _ = (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1) *
          ((5 * m).choose (2 * m) * (2 * m).factorial * (3 * m).factorial) := by rw [← h2]
    _ = (5 * m).choose (2 * m) *
          ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) *
          ((2 * m).factorial * (3 * m).factorial) := by ring

private lemma choose_rec_3 (m : ℕ) :
    (9 * (m + 1)).choose (3 * (m + 1)) * ((3 * m + 3) * (3 * m + 2) * (3 * m + 1)) *
        ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1)) =
      (9 * m).choose (3 * m) *
        ((9 * m + 9) * (9 * m + 8) * (9 * m + 7) * (9 * m + 6) * (9 * m + 5) *
          (9 * m + 4) * (9 * m + 3) * (9 * m + 2) * (9 * m + 1)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show 3 * (m + 1) ≤ 9 * (m + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show 3 * m ≤ 9 * m by omega)
  have hsub1 : 9 * (m + 1) - 3 * (m + 1) = 6 * m + 6 := by omega
  have hsub2 : 9 * m - 3 * m = 6 * m := by omega
  rw [hsub1] at h1
  rw [hsub2] at h2
  have hf9 : (9 * (m + 1)).factorial =
      (9 * m + 9) * (9 * m + 8) * (9 * m + 7) * (9 * m + 6) * (9 * m + 5) *
        (9 * m + 4) * (9 * m + 3) * (9 * m + 2) * (9 * m + 1) * (9 * m).factorial := by
    rw [show 9 * (m + 1) = 9 * m + 9 by omega]
    simp only [Nat.factorial_succ]
    ring
  have hf6 : (6 * m + 6).factorial =
      (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) *
        (6 * m).factorial := by
    simp only [Nat.factorial_succ]
    ring
  have hf3 : (3 * (m + 1)).factorial =
      (3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by
    rw [show 3 * (m + 1) = 3 * m + 3 by omega]
    simp only [Nat.factorial_succ]
    ring
  have hpos : 0 < (3 * m).factorial * (6 * m).factorial :=
    Nat.mul_pos (Nat.factorial_pos (3 * m)) (Nat.factorial_pos (6 * m))
  apply Nat.mul_right_cancel hpos
  calc
    (9 * (m + 1)).choose (3 * (m + 1)) * ((3 * m + 3) * (3 * m + 2) * (3 * m + 1)) *
        ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1)) *
        ((3 * m).factorial * (6 * m).factorial)
      = (9 * (m + 1)).choose (3 * (m + 1)) *
          ((3 * m + 3) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial) *
          ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) *
            (6 * m).factorial) := by ring
    _ = (9 * (m + 1)).choose (3 * (m + 1)) * (3 * (m + 1)).factorial * (6 * m + 6).factorial := by
          rw [hf3, hf6]
    _ = (9 * (m + 1)).factorial := h1
    _ = (9 * m + 9) * (9 * m + 8) * (9 * m + 7) * (9 * m + 6) * (9 * m + 5) *
          (9 * m + 4) * (9 * m + 3) * (9 * m + 2) * (9 * m + 1) * (9 * m).factorial := hf9
    _ = (9 * m + 9) * (9 * m + 8) * (9 * m + 7) * (9 * m + 6) * (9 * m + 5) *
          (9 * m + 4) * (9 * m + 3) * (9 * m + 2) * (9 * m + 1) *
          ((9 * m).choose (3 * m) * (3 * m).factorial * (6 * m).factorial) := by rw [← h2]
    _ = (9 * m).choose (3 * m) *
          ((9 * m + 9) * (9 * m + 8) * (9 * m + 7) * (9 * m + 6) * (9 * m + 5) *
            (9 * m + 4) * (9 * m + 3) * (9 * m + 2) * (9 * m + 1)) *
          ((3 * m).factorial * (6 * m).factorial) := by ring

private lemma poly_step_ineq (k : ℕ) :
    let m := k + 5
    21 * (9 * ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) *
        ((9 * m + 8) * (9 * m + 7) * (9 * m + 5) * (9 * m + 4) * (9 * m + 2) * (9 * m + 1))) ≤
      20 * (100 * ((5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) ^ 2 *
        ((6 * m + 5) * (6 * m + 1))) := by
  intro m
  have hid :
      20 * (100 * ((5 * (k + 5) + 4) * (5 * (k + 5) + 3) * (5 * (k + 5) + 2) *
          (5 * (k + 5) + 1)) ^ 2 * ((6 * (k + 5) + 5) * (6 * (k + 5) + 1))) =
        21 * (9 * ((4 * (k + 5) + 4) * (4 * (k + 5) + 3) * (4 * (k + 5) + 2) *
            (4 * (k + 5) + 1)) * ((9 * (k + 5) + 8) * (9 * (k + 5) + 7) * (9 * (k + 5) + 5) *
            (9 * (k + 5) + 4) * (9 * (k + 5) + 2) * (9 * (k + 5) + 1))) +
          (1463187560889600 + 13470636972961728 * k + 19891204415631136 * k ^ 2 +
            13953301876226480 * k ^ 3 + 5812365189199400 * k ^ 4 + 1567751009869064 * k ^ 5 +
            282910566104408 * k ^ 6 + 34101286802120 * k ^ 7 + 2645412964000 * k ^ 8 +
            119790105408 * k ^ 9 + 2411758656 * k ^ 10) := by
    ring
  rw [hid]
  exact Nat.le_add_right _ _

private lemma choose_step_core
    (m C1 C2 C3 D1 D2 D3 : ℕ)
    (hc1 : D1 * (m + 1) * ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) =
      C1 * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)))
    (hc2 : D2 * ((2 * m + 2) * (2 * m + 1)) * ((3 * m + 3) * (3 * m + 2) * (3 * m + 1)) =
      C2 * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)))
    (hc3 : D3 * ((3 * m + 3) * (3 * m + 2) * (3 * m + 1)) *
        ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1)) =
      C3 * ((9 * m + 9) * (9 * m + 8) * (9 * m + 7) * (9 * m + 6) * (9 * m + 5) *
        (9 * m + 4) * (9 * m + 3) * (9 * m + 2) * (9 * m + 1)))
    (hpoly : 21 * (9 * ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) *
        ((9 * m + 8) * (9 * m + 7) * (9 * m + 5) * (9 * m + 4) * (9 * m + 2) * (9 * m + 1))) ≤
      20 * (100 * ((5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) ^ 2 *
        ((6 * m + 5) * (6 * m + 1)))) :
    21 * (C1 * C2 * D3) ≤ 20 * (D1 * D2 * C3) := by
  let A1 := (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)
  let A2 := (3 * m + 3) * (3 * m + 2) * (3 * m + 1)
  let P5 := (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)
  let P6 := (6 * m + 5) * (6 * m + 1)
  let P9 := (9 * m + 8) * (9 * m + 7) * (9 * m + 5) * (9 * m + 4) * (9 * m + 2) * (9 * m + 1)
  have hA9 :
      (9 * m + 9) * (9 * m + 8) * (9 * m + 7) * (9 * m + 6) * (9 * m + 5) *
        (9 * m + 4) * (9 * m + 3) * (9 * m + 2) * (9 * m + 1) =
        81 * (m + 1) * (3 * m + 2) * (3 * m + 1) * P9 := by
    dsimp only [P9]
    ring
  have hB6 :
      (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) =
        72 * (m + 1) * (2 * m + 1) * (3 * m + 2) * (3 * m + 1) * P6 := by
    dsimp only [P6]
    ring
  have hM1pos : 0 < (m + 1) * A1 := by
    dsimp only [A1]
    exact Nat.mul_pos (Nat.succ_pos _)
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
        (Nat.succ_pos _)) (Nat.succ_pos _))
  have hM2pos : 0 < (2 * m + 2) * (2 * m + 1) * A2 := by
    dsimp only [A2]
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
  have hM3pos : 0 < A2 * ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) *
      (6 * m + 2) * (6 * m + 1)) := by
    dsimp only [A2]
    refine Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _))
        (Nat.succ_pos _)) (Nat.succ_pos _))
  let M1 := (m + 1) * A1
  let M2 := (2 * m + 2) * (2 * m + 1) * A2
  let M3 := A2 * ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) *
      (6 * m + 2) * (6 * m + 1))
  have hMpos : 0 < M1 * M2 * M3 := Nat.mul_pos (Nat.mul_pos hM1pos hM2pos) hM3pos
  apply Nat.le_of_mul_le_mul_right _ hMpos
  let K := C1 * C2 * C3 * (18 * (m + 1) ^ 3 * (2 * m + 1) * (3 * m + 2) * (3 * m + 1) * A2)
  have hL : 21 * (C1 * C2 * D3) * (M1 * M2 * M3) = (21 * (9 * A1 * P9)) * K := by
    have hD3 : D3 * M3 = C3 * (81 * (m + 1) * (3 * m + 2) * (3 * m + 1) * P9) := by
      dsimp only [M3]
      rw [← mul_assoc, hc3, hA9]
    have hM2' : M2 = 2 * (m + 1) * (2 * m + 1) * A2 := by
      dsimp only [M2]
      ring
    calc
      21 * (C1 * C2 * D3) * (M1 * M2 * M3)
        = 21 * C1 * C2 * (D3 * M3) * (M1 * M2) := by ring
      _ = 21 * C1 * C2 * (C3 * (81 * (m + 1) * (3 * m + 2) * (3 * m + 1) * P9)) *
            (((m + 1) * A1) * (2 * (m + 1) * (2 * m + 1) * A2)) := by
              rw [hD3, hM2']
      _ = (21 * (9 * A1 * P9)) * K := by
              dsimp only [K]
              ring
  have hR : 20 * (D1 * D2 * C3) * (M1 * M2 * M3) = (20 * (100 * P5 ^ 2 * P6)) * K := by
    have hD1 : D1 * M1 = C1 * (5 * (m + 1)) * P5 := by
      dsimp only [M1]
      rw [← mul_assoc, hc1]
      ring
    have hD2 : D2 * M2 = C2 * (5 * (m + 1)) * P5 := by
      dsimp only [M2]
      rw [← mul_assoc, hc2]
      ring
    have hM3' : M3 = A2 * (72 * (m + 1) * (2 * m + 1) * (3 * m + 2) * (3 * m + 1) * P6) := by
      dsimp only [M3]
      rw [hB6]
    calc
      20 * (D1 * D2 * C3) * (M1 * M2 * M3)
        = 20 * (D1 * M1) * (D2 * M2) * C3 * M3 := by ring
      _ = 20 * (C1 * (5 * (m + 1)) * P5) * (C2 * (5 * (m + 1)) * P5) * C3 *
            (A2 * (72 * (m + 1) * (2 * m + 1) * (3 * m + 2) * (3 * m + 1) * P6)) := by
              rw [hD1, hD2, hM3']
      _ = (20 * (100 * P5 ^ 2 * P6)) * K := by
              dsimp only [K]
              ring
  rw [hL, hR]
  exact Nat.mul_le_mul_right K hpoly

private lemma choose_step_ineq (k : ℕ) :
    let m := k + 5
    21 * ((5 * m).choose m * (5 * m).choose (2 * m) * (9 * (m + 1)).choose (3 * (m + 1))) ≤
      20 * ((5 * (m + 1)).choose (m + 1) * (5 * (m + 1)).choose (2 * (m + 1)) *
        (9 * m).choose (3 * m)) := by
  intro m
  have hpoly := poly_step_ineq k
  dsimp only at hpoly
  exact choose_step_core m
    ((5 * m).choose m) ((5 * m).choose (2 * m)) ((9 * m).choose (3 * m))
    ((5 * (m + 1)).choose (m + 1)) ((5 * (m + 1)).choose (2 * (m + 1)))
    ((9 * (m + 1)).choose (3 * (m + 1)))
    (choose_rec_1 m) (choose_rec_2 m) (choose_rec_3 m) hpoly

private lemma choose_lower_bound (k : ℕ) :
    21 ^ k * (9 * (k + 5)).choose (3 * (k + 5)) ≤
      2 * 20 ^ k * ((5 * (k + 5)).choose (k + 5) * (5 * (k + 5)).choose (2 * (k + 5))) := by
  induction k with
  | zero => norm_num [Nat.choose_eq_descFactorial_div_factorial]
  | succ k ih =>
    have hstep := choose_step_ineq k
    dsimp only at hstep
    set m := k + 5
    have hC3pos : 0 < (9 * m).choose (3 * m) := Nat.choose_pos (by omega)
    apply Nat.le_of_mul_le_mul_right _ hC3pos
    calc
      21 ^ (k + 1) * (9 * (k + 1 + 5)).choose (3 * (k + 1 + 5)) * (9 * m).choose (3 * m)
        = (21 ^ k * (9 * m).choose (3 * m)) * (21 * (9 * (m + 1)).choose (3 * (m + 1))) := by
            rw [show k + 1 + 5 = m + 1 by omega]
            ring
      _ ≤ (2 * 20 ^ k * ((5 * m).choose m * (5 * m).choose (2 * m))) *
            (21 * (9 * (m + 1)).choose (3 * (m + 1))) :=
          Nat.mul_le_mul_right _ ih
      _ = (2 * 20 ^ k) * (21 * ((5 * m).choose m * (5 * m).choose (2 * m) *
            (9 * (m + 1)).choose (3 * (m + 1)))) := by ring
      _ ≤ (2 * 20 ^ k) * (20 * ((5 * (m + 1)).choose (m + 1) *
            (5 * (m + 1)).choose (2 * (m + 1)) * (9 * m).choose (3 * m))) :=
          Nat.mul_le_mul_left _ hstep
      _ = 2 * 20 ^ (k + 1) * ((5 * (k + 1 + 5)).choose (k + 1 + 5) *
            (5 * (k + 1 + 5)).choose (2 * (k + 1 + 5))) * (9 * m).choose (3 * m) := by
            rw [show k + 1 + 5 = m + 1 by omega]
            ring

private lemma exp_gap (d : ℕ) :
    2 * 20 ^ (d + 23) * 201 ^ (3 * (d + 28)) < 21 ^ (d + 23) * 200 ^ (3 * (d + 28)) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hstep : 20 * 201 ^ 3 < 21 * 200 ^ 3 := by norm_num
    have h1 : 2 * 20 ^ (d + 1 + 23) * 201 ^ (3 * (d + 1 + 28)) =
        (2 * 20 ^ (d + 23) * 201 ^ (3 * (d + 28))) * (20 * 201 ^ 3) := by ring
    have h2 : 21 ^ (d + 1 + 23) * 200 ^ (3 * (d + 1 + 28)) =
        (21 ^ (d + 23) * 200 ^ (3 * (d + 28))) * (21 * 200 ^ 3) := by ring
    rw [h1, h2]
    exact Nat.mul_lt_mul_of_lt_of_lt ih hstep

private lemma descPochhammer_smeval_eq_prod (r : ℝ) (n : ℕ) :
    (descPochhammer ℤ n).smeval r = ∏ i ∈ Finset.range n, (r - (i : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

private lemma ring_choose_upper (n : ℕ) :
    Ring.choose ((3 + (1 : ℝ) / 100) * (n : ℝ)) n ≤
      ((201 : ℝ) / 200) ^ n * ((3 * n).choose n : ℝ) := by
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  apply le_of_mul_le_mul_left _ hfac
  have h1 : (n.factorial : ℝ) * Ring.choose ((3 + (1 : ℝ) / 100) * (n : ℝ)) n =
      ∏ i ∈ Finset.range n, ((3 + (1 : ℝ) / 100) * (n : ℝ) - (i : ℝ)) := by
    rw [← descPochhammer_smeval_eq_prod, Ring.descPochhammer_eq_factorial_smul_choose (R := ℝ),
      nsmul_eq_mul]
  have h2 : (n.factorial : ℝ) * ((3 * n).choose n : ℝ) =
      ∏ i ∈ Finset.range n, (3 * (n : ℝ) - (i : ℝ)) := by
    rw [← Ring.choose_natCast (R := ℝ) (3 * n) n, Nat.cast_mul, Nat.cast_ofNat,
      ← descPochhammer_smeval_eq_prod, Ring.descPochhammer_eq_factorial_smul_choose (R := ℝ),
      nsmul_eq_mul]
  have hpow : ((201 : ℝ) / 200) ^ n = ∏ _i ∈ Finset.range n, ((201 : ℝ) / 200) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [h1, mul_left_comm, h2, hpow, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i hi
    rw [Finset.mem_range] at hi
    have hi' : (i : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hi
    linarith
  · intro i hi
    rw [Finset.mem_range] at hi
    have hi' : (i : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hi
    linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304151.main) := by
  intro hmain
  obtain ⟨a, ha⟩ := hmain.2
  have ha1 : a = 1 := by
    by_contra hne
    have hε : 0 < |a - 1| / 2 := by positivity
    obtain ⟨N, hN⟩ := ha (|a - 1| / 2) hε
    let n := max N 1
    have hn1 : 1 ≤ n := le_max_right N 1
    have hb := hN n (le_max_left N 1) 1 hn1
    have hs : secondSum n 1 = 4 * (n : ℝ) - 1 := by
      unfold secondSum
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, sub_zero, Nat.cast_one, tsub_self]
      rw [Ring.choose_zero_right, Ring.choose_one_right, Ring.choose_one_right,
        Ring.choose_zero_right]
      ring
    dsimp only [bounds] at hb
    rw [hs] at hb
    rw [Nat.cast_one, mul_one, Ring.choose_one_right, Ring.choose_one_right] at hb
    have hle : |a - 1| ≤ |a - 1| / 2 := abs_sub_le_iff.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    linarith
  subst ha1
  obtain ⟨N, hN⟩ := ha ((1 : ℝ) / 100) (by norm_num)
  let d := N
  let k := d + 23
  let m := k + 5
  let n := 3 * m
  have hnN : N ≤ n := by omega
  have hb := (hN n hnN n (le_refl n)).2
  have hupper_arg : 4 * (n : ℝ) - (1 - (1 : ℝ) / 100) * (n : ℝ) =
      (3 + (1 : ℝ) / 100) * (n : ℝ) := by ring
  rw [hupper_arg] at hb
  have hup := le_trans hb (ring_choose_upper n)
  have hlow : ((5 * m).choose m : ℝ) * ((5 * m).choose (2 * m) : ℝ) ≤ secondSum n n := by
    unfold secondSum
    have hm_mem : m ∈ Finset.range (n + 1) := by
      rw [Finset.mem_range]
      omega
    have hterm : Ring.choose (2 * (n : ℝ) - (m : ℝ)) m *
        Ring.choose (2 * (n : ℝ) - (m : ℝ)) (n - m) =
        ((5 * m).choose m : ℝ) * ((5 * m).choose (2 * m) : ℝ) := by
      have h5 : 2 * (n : ℝ) - (m : ℝ) = ((5 * m : ℕ) : ℝ) := by
        push_cast [n]
        ring
      have h2m : n - m = 2 * m := by omega
      rw [h5, h2m, Ring.choose_natCast, Ring.choose_natCast]
    rw [← hterm]
    apply Finset.single_le_sum (f := fun s : ℕ =>
      Ring.choose (2 * (n : ℝ) - (s : ℝ)) s * Ring.choose (2 * (n : ℝ) - (s : ℝ)) (n - s)) _ hm_mem
    intro s hs
    rw [Finset.mem_range] at hs
    have hns : s ≤ 2 * n := by omega
    have hcast : 2 * (n : ℝ) - (s : ℝ) = ((2 * n - s : ℕ) : ℝ) := by
      rw [Nat.cast_sub hns]
      push_cast
      rfl
    rw [hcast, Ring.choose_natCast, Ring.choose_natCast]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcomb := le_trans hlow hup
  have h3n_eq : 3 * n = 9 * m := by dsimp only [n]; ring
  have hn_eq : n = 3 * (d + 28) := by dsimp only [n, m, k]
  rw [h3n_eq] at hcomb
  have h1 := choose_lower_bound k
  have h2 := exp_gap d
  have hk_eq : k = d + 23 := rfl
  have hm_eq : m = k + 5 := rfl
  have h1r : (21 : ℝ) ^ k * ((9 * m).choose (3 * m) : ℝ) ≤
      2 * (20 : ℝ) ^ k * (((5 * m).choose m : ℝ) * ((5 * m).choose (2 * m) : ℝ)) := by
    exact_mod_cast h1
  have h2r : (2 : ℝ) * (20 : ℝ) ^ k * ((201 : ℝ) / 200) ^ n < (21 : ℝ) ^ k := by
    have h2' : (2 : ℝ) * (20 : ℝ) ^ k * (201 : ℝ) ^ n < (21 : ℝ) ^ k * (200 : ℝ) ^ n := by
      rw [hk_eq, hn_eq]
      exact_mod_cast h2
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    exact h2'
  have hC3pos : (0 : ℝ) < ((9 * m).choose (3 * m) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 3 * m ≤ 9 * m by omega)
  have h_absurd : (21 : ℝ) ^ k * ((9 * m).choose (3 * m) : ℝ) <
      (21 : ℝ) ^ k * ((9 * m).choose (3 * m) : ℝ) := by
    calc
      (21 : ℝ) ^ k * ((9 * m).choose (3 * m) : ℝ)
        ≤ 2 * (20 : ℝ) ^ k * (((5 * m).choose m : ℝ) * ((5 * m).choose (2 * m) : ℝ)) := h1r
      _ ≤ 2 * (20 : ℝ) ^ k * (((201 : ℝ) / 200) ^ n * ((9 * m).choose (3 * m) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (2 * (20 : ℝ) ^ k * ((201 : ℝ) / 200) ^ n) * ((9 * m).choose (3 * m) : ℝ) := by ring
      _ < (21 : ℝ) ^ k * ((9 * m).choose (3 * m) : ℝ) :=
          mul_lt_mul_of_pos_right h2r hC3pos
  exact lt_irrefl _ h_absurd
