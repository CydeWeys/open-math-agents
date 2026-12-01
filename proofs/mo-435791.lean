import OMAStatements.S_mo_435791

open scoped Matrix
open OMA.S_mo_435791

section Helpers

private lemma entryConj_entryConj {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) :
    entryConj n (entryConj n z) = z := by
  ext i j
  simp [entryConj]

private lemma rowCandidate_cocycle {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ)
    (hz : z * entryConj n z = 1) (s : Finset (Fin n)) :
    entryConj n (rowCandidate z s) = rowCandidate z s * z := by
  have hdet : IsUnit z.det :=
    ⟨⟨z.det, (entryConj n z).det,
      by rw [← Matrix.det_mul, hz, Matrix.det_one],
      by rw [mul_comm, ← Matrix.det_mul, hz, Matrix.det_one]⟩, rfl⟩
  have hinv : z⁻¹ = entryConj n z := Matrix.inv_eq_right_inv hz
  have hz' : entryConj n z * z = 1 := by
    rw [← hinv, Matrix.nonsing_inv_mul z hdet]
  ext i j
  rw [entryConj, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply]
  simp only [rowCandidate, Matrix.of_apply]
  by_cases hi : i ∈ s
  · simp only [if_pos hi]
    have hconj : (starRingEnd ℂ) ((1 + entryConj n z) i j) = (1 + z) i j := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
        (show entryConj n (1 + entryConj n z) = 1 + z by
          simp [map_add, map_one, entryConj_entryConj])
      simpa [entryConj] using this
    have hmul : ∑ x : Fin n, (1 + entryConj n z) i x * z x j = (1 + z) i j := by
      calc ∑ x : Fin n, (1 + entryConj n z) i x * z x j
          = ((1 + entryConj n z) * z) i j := by rw [Matrix.mul_apply]
        _ = (z + 1) i j := by rw [add_mul, one_mul, hz']
        _ = (1 + z) i j := by rw [add_comm]
    rw [hconj, hmul]
  · simp only [if_neg hi]
    have hconj : (starRingEnd ℂ) (Complex.I * (1 - entryConj n z) i j) =
        Complex.I * (z - 1) i j := by
      have hsub : starRingEnd ℂ ((1 - entryConj n z) i j) = (1 - z) i j := by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j)
          (show entryConj n (1 - entryConj n z) = 1 - z by
            simp [map_sub, map_one, entryConj_entryConj])
        simpa [entryConj] using this
      rw [map_mul, Complex.conj_I, hsub]
      simp only [Matrix.sub_apply, Matrix.one_apply]
      ring
    have hmul : ∑ x : Fin n, Complex.I * (1 - entryConj n z) i x * z x j =
        Complex.I * (z - 1) i j := by
      calc ∑ x : Fin n, Complex.I * (1 - entryConj n z) i x * z x j
          = Complex.I * ∑ x : Fin n, (1 - entryConj n z) i x * z x j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = Complex.I * ((1 - entryConj n z) * z) i j := by rw [Matrix.mul_apply]
        _ = Complex.I * (z - 1) i j := by rw [sub_mul, one_mul, hz']
    rw [hconj, hmul]

private def mix {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) (t s : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i ∈ t then (2 : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j
    else if i ∈ s then (1 + entryConj n z) i j
    else Complex.I * (1 - entryConj n z) i j

private lemma mix_empty {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) (s : Finset (Fin n)) :
    mix z ∅ s = rowCandidate z s := by
  ext i j
  simp [mix, rowCandidate]

private lemma mix_univ {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ) :
    mix z Finset.univ ∅ = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  simp [mix]

private lemma mix_det_zero {n : ℕ} (z : Matrix (Fin n) (Fin n) ℂ)
    (hzero : ∀ s : Finset (Fin n), (rowCandidate z s).det = 0) :
    ∀ t s : Finset (Fin n), (mix z t s).det = 0 := by
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro s
    rw [mix_empty]
    exact hzero s
  | @insert a t ha ih =>
    intro s
    have hrow : mix z (insert a t) s a =
        mix z t (insert a s) a + (-Complex.I) • mix z t (s.erase a) a := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mix, Matrix.of_apply,
        Finset.mem_insert, true_or, ↓reduceIte, ha, Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
      linear_combination ((if a = j then (1 : ℂ) else 0) - entryConj n z a j) * Complex.I_sq
    have hupd : mix z (insert a t) s =
        (mix z t (insert a s)).updateRow a
          (mix z t (insert a s) a + (-Complex.I) • mix z t (s.erase a) a) := by
      ext i j
      by_cases hi : i = a
      · rw [hi, Matrix.updateRow_self]
        exact congrFun hrow j
      · rw [Matrix.updateRow_ne hi]
        simp only [mix, Matrix.of_apply, Finset.mem_insert, hi, false_or]
    have hupd_eq : mix z t (s.erase a) =
        (mix z t (insert a s)).updateRow a (mix z t (s.erase a) a) := by
      ext i j
      by_cases hi : i = a
      · rw [hi, Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne hi]
        simp only [mix, Matrix.of_apply, Finset.mem_erase, ne_eq, hi, not_false_eq_true,
          true_and, Finset.mem_insert, false_or]
    have hself : mix z t (insert a s) =
        (mix z t (insert a s)).updateRow a (mix z t (insert a s) a) := by
      ext i j
      by_cases hi : i = a
      · rw [hi, Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne hi]
    rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    have hdet1 : ((mix z t (insert a s)).updateRow a (mix z t (insert a s) a)).det = 0 := by
      rw [← hself]
      exact ih (insert a s)
    have hdet2 : ((mix z t (insert a s)).updateRow a (mix z t (s.erase a) a)).det = 0 := by
      rw [← hupd_eq]
      exact ih (s.erase a)
    rw [hdet1, hdet2, mul_zero, add_zero]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_435791.main := by
  constructor
  · intro n z hz
    by_contra hnone
    push Not at hnone
    have hzero : ∀ s : Finset (Fin n), (rowCandidate z s).det = 0 := fun s => by
      by_contra hdet
      exact hnone s hdet (rowCandidate_cocycle z hz s)
    have hdet_univ := mix_det_zero z hzero Finset.univ ∅
    rw [mix_univ, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet_univ
    exact pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0) hdet_univ
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rowCandidate, entryConj]
