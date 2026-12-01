import OMAStatements.S_mo_499861

open OMA.S_mo_499861

private lemma single_one_mul {n : ℕ} (a b c d : Fin (n + 1)) :
    (Matrix.single a b (1 : ℝ)) * (Matrix.single c d 1) =
      if b = c then Matrix.single a d 1 else 0 := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · by_cases hbc : b = c <;> by_cases hax : a = x <;> by_cases hdy : d = y <;>
      simp_all [Matrix.single_apply, eq_comm]
  · intro k _ hk
    simp [Matrix.single_apply, Ne.symm hk]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

theorem OMA.solution : type_of% @OMA.S_mo_499861.main := by
  intro n
  letI : LieRing (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := LieRing.ofAssociativeRing
  letI : LieAlgebra ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := LieAlgebra.ofAssociativeAlgebra
  let S : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    {X | ∃ k : Fin (n + 1), k ≠ 0 ∧ X = Matrix.single 0 k 1 - Matrix.single k 0 1}
  let L := LieSubalgebra.lieSpan ℝ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) S
  change L = LieAlgebra.Orthogonal.so (Fin (n + 1)) ℝ
  apply le_antisymm
  · rw [LieSubalgebra.lieSpan_le]
    rintro X ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, LieAlgebra.Orthogonal.mem_so]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.single_apply]
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0 <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
      simp_all [eq_comm] <;>
      ring
  · have hA : ∀ i j : Fin (n + 1), Matrix.single i j (1 : ℝ) - Matrix.single j i 1 ∈ L := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [sub_self]
        exact L.zero_mem
      · by_cases hi0 : i = 0
        · subst hi0
          exact LieSubalgebra.subset_lieSpan ⟨j, fun hj => hij hj.symm, rfl⟩
        · by_cases hj0 : j = 0
          · subst hj0
            have hmem : Matrix.single 0 i (1 : ℝ) - Matrix.single i 0 1 ∈ L :=
              LieSubalgebra.subset_lieSpan ⟨i, hi0, rfl⟩
            have hneg := L.neg_mem hmem
            simpa [neg_sub] using hneg
          · have hmem_i : Matrix.single 0 i (1 : ℝ) - Matrix.single i 0 1 ∈ L :=
              LieSubalgebra.subset_lieSpan ⟨i, hi0, rfl⟩
            have hmem_j : Matrix.single 0 j (1 : ℝ) - Matrix.single j 0 1 ∈ L :=
              LieSubalgebra.subset_lieSpan ⟨j, hj0, rfl⟩
            have hbr := L.lie_mem hmem_j hmem_i
            have hcalc :
                ⁅Matrix.single 0 j (1 : ℝ) - Matrix.single j 0 1,
                  Matrix.single 0 i (1 : ℝ) - Matrix.single i 0 1⁆ =
                  Matrix.single i j (1 : ℝ) - Matrix.single j i 1 := by
              change (Matrix.single 0 j (1 : ℝ) - Matrix.single j 0 1) *
                  (Matrix.single 0 i (1 : ℝ) - Matrix.single i 0 1) -
                (Matrix.single 0 i (1 : ℝ) - Matrix.single i 0 1) *
                  (Matrix.single 0 j (1 : ℝ) - Matrix.single j 0 1) =
                Matrix.single i j (1 : ℝ) - Matrix.single j i 1
              simp only [sub_mul, mul_sub, single_one_mul]
              have h0i : (0 : Fin (n + 1)) ≠ i := fun h => hi0 h.symm
              have h0j : (0 : Fin (n + 1)) ≠ j := fun h => hj0 h.symm
              have hji : j ≠ i := fun h => hij h.symm
              simp [hi0, hj0, hij, h0i, h0j, hji]
              abel
            rw [← hcalc]
            exact hbr
    intro M hM
    rw [LieAlgebra.Orthogonal.mem_so] at hM
    have hM_eq : M = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (M i j / 2) • (Matrix.single i j (1 : ℝ) - Matrix.single j i 1) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
        Matrix.single_apply, mul_sub, Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (M i j / 2) * (if i = a ∧ j = b then (1 : ℝ) else 0)) = M a b / 2 := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro j _ hj
            simp [hj]
          · intro hb
            exact absurd (Finset.mem_univ b) hb
        · intro i _ hi
          simp [hi]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      have h2 : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (M i j / 2) * (if j = a ∧ i = b then (1 : ℝ) else 0)) = M b a / 2 := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp
          · intro j _ hj
            simp [hj]
          · intro ha
            exact absurd (Finset.mem_univ a) ha
        · intro i _ hi
          simp [hi]
        · intro hb
          exact absurd (Finset.mem_univ b) hb
      have hMba : M b a = - M a b := by
        have := congrFun (congrFun hM a) b
        simpa using this
      rw [h1, h2, hMba]
      ring
    rw [hM_eq]
    exact L.sum_mem fun i _ => L.sum_mem fun j _ => L.smul_mem (M i j / 2) (hA i j)
