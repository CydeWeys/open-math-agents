import OMAStatements.S_mo_408148

open OMA.S_mo_408148

theorem OMA.solution : type_of% @OMA.S_mo_408148.main := by
  intro R _ _
  constructor
  · intro hcomm
    let A : Mat R := ⟨1, 1, Matrix.of (fun _ _ => 1)⟩
    let B : Mat R := ⟨1, 1, Matrix.of (fun _ _ => 0)⟩
    let get00 (M : Mat R) : R :=
      if h : 0 < M.rows ∧ 0 < M.cols then M.entries ⟨0, h.1⟩ ⟨0, h.2⟩ else 0
    have hAB := congrArg get00 (hcomm A B)
    have h1 : get00 (dsum A B) = (1 : R) := by
      simp [get00, dsum, A, B, finSumFinEquiv, Fin.addCases]
    have h0 : get00 (dsum B A) = (0 : R) := by
      simp [get00, dsum, A, B, finSumFinEquiv, Fin.addCases]
    rw [h1, h0] at hAB
    exact subsingleton_of_zero_eq_one hAB.symm
  · intro _ A B
    have hmk : ∀ {m1 n1 m2 n2 : ℕ} (hm : m1 = m2) (hn : n1 = n2)
        (X : Matrix (Fin m1) (Fin n1) R) (Y : Matrix (Fin m2) (Fin n2) R),
        Mat.mk m1 n1 X = Mat.mk m2 n2 Y := by
      rintro m1 n1 _ _ rfl rfl X Y
      congr 1
      exact Subsingleton.elim _ _
    exact hmk (Nat.add_comm _ _) (Nat.add_comm _ _) _ _
