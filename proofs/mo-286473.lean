import OMAStatements.S_mo_286473

namespace OMA.S_mo_286473.Proof

open MvPolynomial

lemma isHomogeneous_psum' {n k : ℕ} : (psum (Fin n) ℝ k).IsHomogeneous k := by
  unfold psum
  refine IsHomogeneous.sum Finset.univ _ k fun i _ => ?_
  simpa using (isHomogeneous_X ℝ i).pow k

lemma pderiv_psum_eq {n k : ℕ} (i : Fin n) :
    pderiv i (psum (Fin n) ℝ k) = (k : ℝ) • X i ^ (k - 1) := by
  unfold psum
  rw [map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X, Pi.single_eq_same, mul_one, smul_eq_C_mul, map_natCast]
  · intro j _ hji
    rw [pderiv_pow, pderiv_X, Pi.single_apply, if_neg hji, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma E_psum_eq {n k : ℕ} (hk : 2 ≤ k) :
    E (psum (Fin n) ℝ k) = ∑ j : Fin n, ((k - 1 : ℕ) : ℝ) • pderiv j (psum (Fin n) ℝ k) := by
  unfold E
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_psum_eq j]
  have h1 : pderiv j ((k : ℝ) • X j ^ (k - 1)) = (k : ℝ) • pderiv j (X j ^ (k - 1)) :=
    (pderiv j).map_smul _ _
  rw [h1, pderiv_pow, pderiv_X_self, mul_one]
  have hk2 : k - 1 - 1 + 1 = k - 1 := by omega
  rw [mul_smul_comm, smul_smul, mul_comm ((k - 1 : ℕ) : ℝ) (k : ℝ), ← smul_smul]
  congr 1
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, ← mul_assoc,
    (Nat.cast_commute (k - 1) (X j)).eq.symm, mul_assoc, mul_comm (X j), ← pow_succ, hk2]

lemma span_A_psum_eq {n k : ℕ} (hk : 2 ≤ k) :
    Submodule.span ℝ (A (psum (Fin n) ℝ k)) =
      Submodule.span ℝ (Set.range (fun i : Fin n => pderiv i (psum (Fin n) ℝ k))) := by
  unfold A
  refine le_antisymm ?_ (Submodule.span_mono Set.subset_union_left)
  rw [Submodule.span_le, Set.union_subset_iff]
  refine ⟨Submodule.subset_span, ?_⟩
  rw [Set.singleton_subset_iff, SetLike.mem_coe, E_psum_eq hk]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

lemma linearIndependent_pderiv_psum {n k : ℕ} (hk : 2 ≤ k) :
    LinearIndependent ℝ (fun i : Fin n => pderiv i (psum (Fin n) ℝ k)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hcoeff := congr_arg (coeff (Finsupp.single j (k - 1))) hg
  rw [coeff_zero, coeff_sum] at hcoeff
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1 : k - 1 ≠ 0 := by omega
  have hsingle : (∑ i : Fin n, coeff (Finsupp.single j (k - 1))
      (g i • pderiv i (psum (Fin n) ℝ k))) = g j * (k : ℝ) := by
    rw [Finset.sum_eq_single j]
    · rw [pderiv_psum_eq, coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul,
        X_pow_eq_monomial, coeff_monomial, if_pos rfl]
      ring
    · intro i _ hij
      rw [pderiv_psum_eq, coeff_smul, coeff_smul, smul_eq_mul, smul_eq_mul,
        X_pow_eq_monomial, coeff_monomial]
      have hne : Finsupp.single i (k - 1) ≠ Finsupp.single j (k - 1) := by
        intro heq
        have hval := congr_fun (congr_arg DFunLike.coe heq) i
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij] at hval
        exact hk1 hval
      rw [if_neg hne, mul_zero, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsingle] at hcoeff
  exact (mul_eq_zero.mp hcoeff).resolve_right hk0

theorem solution_aux :
    ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 ≤ k → IsException n k (psum (Fin n) ℝ k) := by
  intro n _ k hk
  refine ⟨isHomogeneous_psum', psum_isSymmetric (Fin n) ℝ k, ?_⟩
  rw [span_A_psum_eq hk, finrank_span_eq_card (linearIndependent_pderiv_psum hk), Fintype.card_fin]

end OMA.S_mo_286473.Proof

theorem OMA.solution : type_of% @OMA.S_mo_286473.main :=
  OMA.S_mo_286473.Proof.solution_aux
