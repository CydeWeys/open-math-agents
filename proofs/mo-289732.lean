import OMAStatements.S_mo_289732

open Polynomial Matrix SimpleGraph

namespace OMA.P_mo_289732

def spiderAdj (u v : Fin 7) : Bool :=
  (u == 0 && (v == 1 || v == 3 || v == 5)) ||
  (v == 0 && (u == 1 || u == 3 || u == 5)) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 5 && v == 6) || (u == 6 && v == 5)

def spider : SimpleGraph (Fin 7) where
  Adj u v := spiderAdj u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

instance : DecidableRel spider.Adj :=
  fun u v => inferInstanceAs (Decidable (spiderAdj u v = true))

private lemma spider_connected : spider.Connected := by
  have h0 : ∀ v : Fin 7, spider.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : spider.Adj 0 1)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : spider.Adj 0 3)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : spider.Adj 0 5)).trans (Adj.reachable (by decide))
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩

private lemma spider_isTree : spider.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨spider_connected, ?_⟩
  have h1 : Nat.card spider.edgeSet = spider.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    rfl
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

private def L_mat : Matrix (Fin 7) (Fin 7) ℝ :=
  !![ 3, -1,  0, -1,  0, -1,  0;
     -1,  2, -1,  0,  0,  0,  0;
      0, -1,  1,  0,  0,  0,  0;
     -1,  0,  0,  2, -1,  0,  0;
      0,  0,  0, -1,  1,  0,  0;
     -1,  0,  0,  0,  0,  2, -1;
      0,  0,  0,  0,  0, -1,  1]

private lemma lapMatrix_spider_eq : spider.lapMatrix ℝ = L_mat := by
  have hd : ∀ i : Fin 7, spider.degree i = (![3, 2, 1, 2, 1, 2, 1] : Fin 7 → ℕ) i := by decide
  ext i j
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
    Matrix.sub_apply, Matrix.diagonal_apply, hd]
  fin_cases i <;> fin_cases j <;> simp [L_mat, spider, spiderAdj]

private def P_mat : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1, 0, 0,  0,  0,  0,  0;
     0, 1, 0,  1,  0,  1,  0;
     0, 0, 1,  0,  1,  0,  1;
     0, 1, 0, -1,  0,  0,  0;
     0, 0, 1,  0, -1,  0,  0;
     0, 1, 0,  0,  0, -1,  0;
     0, 0, 1,  0,  0,  0, -1]

private noncomputable def Q_mat : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1,     0,     0,      0,      0,      0,      0;
     0, 1 / 3,     0,  1 / 3,      0,  1 / 3,      0;
     0,     0, 1 / 3,      0,  1 / 3,      0,  1 / 3;
     0, 1 / 3,     0, -2 / 3,      0,  1 / 3,      0;
     0,     0, 1 / 3,      0, -2 / 3,      0,  1 / 3;
     0, 1 / 3,     0,  1 / 3,      0, -2 / 3,      0;
     0,     0, 1 / 3,      0,  1 / 3,      0, -2 / 3]

private def A_blk : Matrix (Fin 3) (Fin 3) ℝ :=
  !![ 3, -3,  0;
     -1,  2, -1;
      0, -1,  1]

private def M_blk : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ 2, -1;
     -1,  1]

private def blkEquiv : Fin 3 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 7 where
  toFun
    | .inl 0 => 0
    | .inl 1 => 1
    | .inl 2 => 2
    | .inr (.inl 0) => 3
    | .inr (.inl 1) => 4
    | .inr (.inr 0) => 5
    | .inr (.inr 1) => 6
  invFun
    | 0 => .inl 0
    | 1 => .inl 1
    | 2 => .inl 2
    | 3 => .inr (.inl 0)
    | 4 => .inr (.inl 1)
    | 5 => .inr (.inr 0)
    | 6 => .inr (.inr 1)
  left_inv x := by rcases x with i | (i | i) <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def B_blocks : Matrix (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)) (Fin 3 ⊕ (Fin 2 ⊕ Fin 2)) ℝ :=
  Matrix.fromBlocks A_blk 0 0 (Matrix.fromBlocks M_blk 0 0 M_blk)

private def B_mat : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.reindex blkEquiv blkEquiv B_blocks

private lemma PQ_eq_one : P_mat * Q_mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_mat, Q_mat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    norm_num

private lemma QP_eq_one : Q_mat * P_mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P_mat, Q_mat, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
    norm_num

private lemma LP_eq_PB : L_mat * P_mat = P_mat * B_mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L_mat, P_mat, B_mat, B_blocks, A_blk, M_blk, blkEquiv,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks] <;>
    norm_num

private lemma A_blk_charpoly : A_blk.charpoly = X * (X ^ 2 - C 6 * X + C 7) := by
  simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, A_blk,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, map_zero, map_neg, map_one, map_ofNat]
  ring

private lemma M_blk_charpoly : M_blk.charpoly = X ^ 2 - C 3 * X + 1 := by
  simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two,
    Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, M_blk,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.cons_val,
    Fin.isValue, Fin.reduceEq, ↓reduceIte, map_neg, map_one, map_ofNat]
  ring

private lemma spider_charpoly :
    (spider.lapMatrix ℝ).charpoly =
      X * (X ^ 2 - C 6 * X + C 7) * ((X ^ 2 - C 3 * X + 1) * (X ^ 2 - C 3 * X + 1)) := by
  rw [lapMatrix_spider_eq]
  have hL : L_mat = P_mat * (B_mat * Q_mat) := by
    calc L_mat = L_mat * 1 := (Matrix.mul_one L_mat).symm
      _ = L_mat * (P_mat * Q_mat) := by rw [PQ_eq_one]
      _ = (L_mat * P_mat) * Q_mat := (Matrix.mul_assoc _ _ _).symm
      _ = (P_mat * B_mat) * Q_mat := by rw [LP_eq_PB]
      _ = P_mat * (B_mat * Q_mat) := Matrix.mul_assoc _ _ _
  have hcp : L_mat.charpoly = B_mat.charpoly := by
    rw [hL, Matrix.charpoly_mul_comm, Matrix.mul_assoc, QP_eq_one, Matrix.mul_one]
  rw [hcp, B_mat, Matrix.charpoly_reindex, B_blocks,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂,
    A_blk_charpoly, M_blk_charpoly]

private noncomputable def r1 : ℝ := (3 - Real.sqrt 5) / 2
private noncomputable def r3 : ℝ := (3 + Real.sqrt 5) / 2
private noncomputable def r2 : ℝ := 3 - Real.sqrt 2
private noncomputable def r4 : ℝ := 3 + Real.sqrt 2

private lemma factor_M : X ^ 2 - C 3 * X + 1 = (X - C r1) * (X - C r3) := by
  have hsum : r1 + r3 = 3 := by unfold r1 r3; ring
  have hprod : r1 * r3 = 1 := by
    unfold r1 r3
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  calc X ^ 2 - C 3 * X + 1
      = X ^ 2 - C (r1 + r3) * X + C (r1 * r3) := by rw [hsum, hprod, map_one]
    _ = (X - C r1) * (X - C r3) := by rw [map_add, map_mul]; ring

private lemma factor_A : X ^ 2 - C 6 * X + C 7 = (X - C r2) * (X - C r4) := by
  have hsum : r2 + r4 = 6 := by unfold r2 r4; ring
  have hprod : r2 * r4 = 7 := by
    unfold r2 r4
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  calc X ^ 2 - C 6 * X + C 7
      = X ^ 2 - C (r2 + r4) * X + C (r2 * r4) := by rw [hsum, hprod]
    _ = (X - C r2) * (X - C r4) := by rw [map_add, map_mul]; ring

private lemma spider_charpoly_roots :
    (spider.lapMatrix ℝ).charpoly.roots =
      ({0} + ({r2} + {r4}) + (({r1} + {r3}) + ({r1} + {r3})) : Multiset ℝ) := by
  rw [spider_charpoly, factor_A, factor_M]
  have hne : ∀ a : ℝ, (X - C a : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero
  have hA : (X - C r2) * (X - C r4) ≠ 0 := mul_ne_zero (hne r2) (hne r4)
  have hM : (X - C r1) * (X - C r3) ≠ 0 := mul_ne_zero (hne r1) (hne r3)
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hA) (mul_ne_zero hM hM)),
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero hA),
    Polynomial.roots_mul hA,
    Polynomial.roots_mul (mul_ne_zero hM hM),
    Polynomial.roots_mul hM,
    Polynomial.roots_X]
  simp only [Polynomial.roots_X_sub_C]

private lemma r1_pos : 0 < r1 := by
  unfold r1
  have h : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma r1_le_r2 : r1 ≤ r2 := by
  unfold r1 r2
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h5 : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma r1_le_r3 : r1 ≤ r3 := by
  unfold r1 r3
  have h5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

private lemma r1_le_r4 : r1 ≤ r4 := by
  unfold r1 r4
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

private lemma mu2_spider : OMA.S_mo_289732.mu2 spider = r1 := by
  unfold OMA.S_mo_289732.mu2
  apply IsLeast.csInf_eq
  refine ⟨⟨?_, r1_pos⟩, ?_⟩
  · rw [spider_charpoly_roots]
    simp
  · rintro x ⟨hx_mem, hx_pos⟩
    rw [spider_charpoly_roots] at hx_mem
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hx_mem
    rcases hx_mem with ((rfl | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)))
    · exact absurd hx_pos (lt_irrefl 0)
    · exact r1_le_r2
    · exact r1_le_r4
    · exact le_rfl
    · exact r1_le_r3
    · exact le_rfl
    · exact r1_le_r3

private lemma spider_mult_ge_two :
    2 ≤ (spider.lapMatrix ℝ).charpoly.roots.count (OMA.S_mo_289732.mu2 spider) := by
  rw [mu2_spider, spider_charpoly_roots]
  simp only [Multiset.count_add, Multiset.count_singleton_self]
  omega

private lemma spider_not_star :
    ¬ ∃ c : Fin 7, ∀ u v : Fin 7,
      spider.Adj u v ↔ ((u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) := by
  rintro ⟨c, hc⟩
  fin_cases c
  · have := (hc 0 2).mpr (Or.inl ⟨rfl, by decide⟩)
    exact absurd this (by decide)
  · have := (hc 1 3).mpr (Or.inl ⟨rfl, by decide⟩)
    exact absurd this (by decide)
  · have := (hc 2 0).mpr (Or.inl ⟨rfl, by decide⟩)
    exact absurd this (by decide)
  · have := (hc 3 1).mpr (Or.inl ⟨rfl, by decide⟩)
    exact absurd this (by decide)
  · have := (hc 4 0).mpr (Or.inl ⟨rfl, by decide⟩)
    exact absurd this (by decide)
  · have := (hc 5 1).mpr (Or.inl ⟨rfl, by decide⟩)
    exact absurd this (by decide)
  · have := (hc 6 0).mpr (Or.inl ⟨rfl, by decide⟩)
    exact absurd this (by decide)

end OMA.P_mo_289732

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289732.main) := by
  intro h
  have hstar := h 7 (by omega) OMA.P_mo_289732.spider OMA.P_mo_289732.spider_isTree
    (by have := OMA.P_mo_289732.spider_mult_ge_two; omega)
  exact OMA.P_mo_289732.spider_not_star hstar
