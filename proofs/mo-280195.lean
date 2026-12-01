import OMAStatements.S_mo_280195

namespace OMA.P_mo_280195

open Polynomial
open scoped BigOperators

theorem solution :
    ∀ (n : ℕ), 0 < n → ∀ (k t : ℝ) (d : Fin (n + 1) → ℝ), Function.Injective d →
      (k + t) ^ n = ∑ i, (k + d i) ^ n * ∏ j ∈ Finset.univ.erase i, (t - d j) / (d i - d j) := by
  intro n _ k t d hd
  let P : ℝ[X] := (C k + X) ^ n
  let L : Fin (n + 1) → ℝ[X] := fun i =>
    ∏ j ∈ Finset.univ.erase i, C ((d i - d j)⁻¹) * (X - C (d j))
  let Q : ℝ[X] := ∑ i : Fin (n + 1), C ((k + d i) ^ n) * L i
  have hPdeg : P.natDegree ≤ n := by
    refine natDegree_pow_le.trans ?_
    have h1 : (C k + X).natDegree ≤ 1 :=
      (natDegree_add_le (C k) X).trans (by simp)
    calc n * (C k + X).natDegree ≤ n * 1 := Nat.mul_le_mul_left n h1
      _ = n := mul_one n
  have hQdeg : Q.natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    have hprod_le : ∀ s : Finset (Fin (n + 1)),
        (∏ j ∈ s, C ((d i - d j)⁻¹) * (X - C (d j))).natDegree ≤ s.card := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have hfac : (C ((d i - d a)⁻¹) * (X - C (d a))).natDegree ≤ 1 :=
          (natDegree_C_mul_le _ _).trans (by simp)
        exact natDegree_mul_le.trans ((Nat.add_le_add hfac ih).trans_eq (Nat.add_comm 1 s.card))
    simpa [L, Finset.card_erase_of_mem (Finset.mem_univ i)] using hprod_le (Finset.univ.erase i)
  have hdeg : (P - Q).natDegree ≤ n :=
    (natDegree_sub_le P Q).trans (max_le hPdeg hQdeg)
  have hL_same : ∀ i : Fin (n + 1), (L i).eval (d i) = 1 := by
    intro i
    dsimp [L]
    rw [eval_prod]
    refine Finset.prod_eq_one fun j hj => ?_
    have hne : d i - d j ≠ 0 := sub_ne_zero.mpr (hd.ne (Finset.ne_of_mem_erase hj).symm)
    simp [inv_mul_cancel₀ hne]
  have hL_diff : ∀ i i' : Fin (n + 1), i' ≠ i → (L i').eval (d i) = 0 := by
    intro i i' hne
    dsimp [L]
    rw [eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i⟩) ?_
    simp
  have heval : ∀ i : Fin (n + 1), (P - Q).eval (d i) = 0 := by
    intro i
    rw [eval_sub]
    have hP : P.eval (d i) = (k + d i) ^ n := by simp [P]
    have hQ : Q.eval (d i) = (k + d i) ^ n := by
      dsimp [Q]
      rw [eval_finsetSum]
      have hterm : ∀ i' : Fin (n + 1),
          (C ((k + d i') ^ n) * L i').eval (d i) = if i' = i then (k + d i) ^ n else 0 := by
        intro i'
        rw [eval_mul, eval_C]
        by_cases h : i' = i
        · subst h
          rw [if_pos rfl, hL_same, mul_one]
        · rw [if_neg h, hL_diff i i' h, mul_zero]
      simp_rw [hterm]
      simp
    rw [hP, hQ, sub_self]
  have hPQ : P - Q = 0 := by
    by_contra hne
    have hsub : Finset.univ.image d ⊆ (P - Q).roots.toFinset := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
      exact heval i
    have hcard1 : n + 1 = (Finset.univ.image d).card := by
      rw [Finset.card_image_of_injective _ hd, Finset.card_fin]
    have hcard2 : (P - Q).roots.toFinset.card ≤ (P - Q).roots.card :=
      Multiset.toFinset_card_le _
    have hcard3 : (P - Q).roots.card ≤ (P - Q).natDegree := card_roots' _
    have hcard_le := Finset.card_le_card hsub
    omega
  have hPt : P.eval t = Q.eval t := congr_arg (eval t) (sub_eq_zero.mp hPQ)
  dsimp [P, Q, L] at hPt
  simpa [eval_finsetSum, eval_prod, div_eq_mul_inv, mul_comm] using hPt

end OMA.P_mo_280195

theorem OMA.solution : type_of% @OMA.S_mo_280195.main := OMA.P_mo_280195.solution
