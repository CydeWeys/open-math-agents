import OMAStatements.S_mo_364714

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_364714.main := by
  intro e he
  let P : Fin 3 → Polynomial ℝ := fun i =>
    Polynomial.C (e i 0) + Polynomial.C (e i 1) * Polynomial.X +
      Polynomial.C (e i 2) * Polynomial.X ^ 2
  have hP_ne : ∀ i : Fin 3, P i ≠ 0 := by
    intro i h0
    have hcoeff : ∀ k : ℕ, (P i).coeff k = 0 := fun k => by rw [h0]; simp
    have hc0 : e i 0 = 0 := by simpa [P] using hcoeff 0
    have hc1 : e i 1 = 0 := by simpa [P] using hcoeff 1
    have hc2 : e i 2 = 0 := by simpa [P] using hcoeff 2
    have h1 := he i
    simp [dotProduct, Fin.sum_univ_three, hc0, hc1, hc2] at h1
  have hdeg : ∀ i : Fin 3, (P i).natDegree ≤ 2 := fun i => by
    have h1 : (Polynomial.C (e i 0) + Polynomial.C (e i 1) * Polynomial.X).natDegree ≤ 1 :=
      le_trans (Polynomial.natDegree_add_le _ _)
        (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
    have h2 : (Polynomial.C (e i 2) * Polynomial.X ^ 2).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans h1 (by omega)) h2)
  let bad : Finset ℝ := (Finset.univ : Finset (Fin 3)).biUnion fun i => (P i).roots.toFinset
  have hbad_card : bad.card ≤ 6 := by
    calc
      bad.card ≤ ∑ i : Fin 3, (P i).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin 3, (P i).roots.card :=
          Finset.sum_le_sum fun i _ => Multiset.toFinset_card_le _
      _ ≤ ∑ i : Fin 3, (P i).natDegree :=
          Finset.sum_le_sum fun i _ => Polynomial.card_roots' (P i)
      _ ≤ ∑ _i : Fin 3, 2 := Finset.sum_le_sum fun i _ => hdeg i
      _ = 6 := by simp
  let cand : Finset ℝ := (Finset.range 7).image (fun k : ℕ => (k : ℝ))
  have hcand_card : cand.card = 7 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hdiff_ne : (cand \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : cand ⊆ bad := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨t, ht⟩ := hdiff_ne
  have ht_not_bad : t ∉ bad := (Finset.mem_sdiff.1 ht).2
  have hPeval : ∀ i : Fin 3, (P i).eval t ≠ 0 := by
    intro i h0
    apply ht_not_bad
    refine Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne i)]
    exact h0
  let w : OMA.S_mo_364714.Vec := ![1, t, t ^ 2]
  have hw_dot_e : ∀ i : Fin 3, dotProduct (e i) w ≠ 0 := fun i => by
    have hev := hPeval i
    simpa [P, w, dotProduct, Fin.sum_univ_three] using hev
  have hw_pos : 0 < dotProduct w w := by
    have : dotProduct w w = 1 + t ^ 2 + t ^ 4 := by
      simp [w, dotProduct, Fin.sum_univ_three]
      ring
    rw [this]
    positivity
  let r : ℝ := Real.sqrt (dotProduct w w)
  have hr_pos : 0 < r := Real.sqrt_pos.2 hw_pos
  let u : OMA.S_mo_364714.Vec := r⁻¹ • w
  have hu_norm : dotProduct u u = 1 := by
    simp only [u, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [show r⁻¹ * (r⁻¹ * dotProduct w w) = (r ^ 2)⁻¹ * dotProduct w w by ring,
      Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
  have hu_dot_e : ∀ i : Fin 3, dotProduct (e i) u ≠ 0 := fun i => by
    simp only [u, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hr_pos.ne') (hw_dot_e i)
  refine ⟨fun _ => 0, (0, u, 0), (0, -u, 0), ?_, ?_, ?_⟩
  · intro hxy
    have hu_eq : u = -u := (Prod.ext_iff.1 (Prod.ext_iff.1 hxy).2).1
    have h0 : u = 0 := by
      ext k
      have hk := congrFun hu_eq k
      simp only [Pi.neg_apply] at hk
      change u k = 0
      linarith
    rw [h0, dotProduct_zero] at hu_norm
    norm_num at hu_norm
  · refine ⟨by simp, hu_norm, fun i => ⟨hu_dot_e i, by simp⟩⟩
  · refine ⟨by simp, by simpa using hu_norm, fun i => ⟨by simpa using hu_dot_e i, by simp⟩⟩
