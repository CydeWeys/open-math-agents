import OMAStatements.S_mo_162130

open OMA.S_mo_162130
open InnerProductGeometry
open scoped InnerProductSpace

private lemma isCompact_specialOrthogonalGroup (n : ℕ) :
    IsCompact (Matrix.specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := ↑(Matrix.specialOrthogonalGroup (Fin n) ℝ)
  have hclosed : IsClosed S := by
    have heq : S = {A : Matrix (Fin n) (Fin n) ℝ | A * A.transpose = 1 ∧ A.det = 1} := by
      ext A
      simp [S, Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
    · exact isClosed_eq continuous_id.matrix_det continuous_const
  let B : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : S ⊆ B := by
    intro A hA i _ j _
    have hmem : A ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp hA).1
    have hmul : (A * A.transpose) i i = 1 := by
      rw [(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hmem]
      simp
    have hsum : ∑ k : Fin n, A i k ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hmul
    have hsq : A i j ^ 2 ≤ 1 := by
      calc A i j ^ 2 ≤ ∑ k : Fin n, A i k ^ 2 :=
            Finset.single_le_sum (f := fun k => A i k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
        _ = 1 := hsum
    exact ⟨by nlinarith, by nlinarith⟩
  exact hB.of_isClosed_subset hclosed hsub

private noncomputable def rotMat {n : ℕ} (i j : Fin n) (_hij : i ≠ j) (θ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun r c =>
    if r = i ∧ c = i then Real.cos θ
    else if r = j ∧ c = j then Real.cos θ
    else if r = i ∧ c = j then Real.sin θ
    else if r = j ∧ c = i then -Real.sin θ
    else if r = c then 1
    else 0

private lemma rotMat_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    rotMat i j hij 0 = 1 := by
  ext r c
  unfold rotMat
  simp only [Real.cos_zero, Real.sin_zero, neg_zero]
  by_cases hri : r = i <;> by_cases hrj : r = j <;>
    by_cases hci : c = i <;> by_cases hcj : c = j <;>
    simp_all [Matrix.one_apply]

private lemma rotMat_continuous {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    Continuous (rotMat i j hij) := by
  refine continuous_pi fun r => continuous_pi fun c => ?_
  unfold rotMat
  split_ifs <;> fun_prop

private lemma rotMat_mem_orthogonalGroup {n : ℕ} (i j : Fin n) (hij : i ≠ j) (θ : ℝ) :
    rotMat i j hij θ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext r c
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin n,
      rotMat i j hij θ r k * (rotMat i j hij θ).transpose k c =
        rotMat i j hij θ r k * rotMat i j hij θ c k := fun k => rfl
  simp_rw [hterm]
  by_cases hri : r = i <;> by_cases hrj : r = j
  · exact (hij (hri.symm.trans hrj)).elim
  · subst hri
    have hsum : ∑ k : Fin n, rotMat r j hij θ r k * rotMat r j hij θ c k =
        rotMat r j hij θ r r * rotMat r j hij θ c r +
          rotMat r j hij θ r j * rotMat r j hij θ c j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hj_mem : j ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hrest : ∑ k ∈ (Finset.univ.erase r).erase j,
          rotMat r j hij θ r k * rotMat r j hij θ c k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkr : k ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [rotMat, hkr, hkr.symm, hkj, hij]
      rw [hrest, add_zero]
    rw [hsum]
    by_cases hcr : c = r
    · subst hcr
      simp [rotMat, hij, hij.symm]
      linarith [Real.sin_sq_add_cos_sq θ]
    · by_cases hcj : c = j
      · subst hcj
        simp [rotMat, hij, hij.symm]
        ring
      · simp [rotMat, hcr, Ne.symm hcr, hcj, hij, hij.symm]
  · subst hrj
    have hsum : ∑ k : Fin n, rotMat i r hij θ r k * rotMat i r hij θ c k =
        rotMat i r hij θ r i * rotMat i r hij θ c i +
          rotMat i r hij θ r r * rotMat i r hij θ c r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hr_mem : r ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ r⟩
      rw [← Finset.add_sum_erase _ _ hr_mem]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase r,
          rotMat i r hij θ r k * rotMat i r hij θ c k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hkr : k ≠ r := (Finset.mem_erase.mp hk).1
        simp [rotMat, hki, hkr, hkr.symm, hij.symm]
      rw [hrest, add_zero]
    rw [hsum]
    by_cases hci : c = i
    · subst hci
      simp [rotMat, hij, hij.symm]
      ring
    · by_cases hcr : c = r
      · subst hcr
        simp [rotMat, hij, hij.symm]
        linarith [Real.sin_sq_add_cos_sq θ]
      · simp [rotMat, hci, hcr, Ne.symm hcr, hij, hij.symm]
  · have hsum : ∑ k : Fin n, rotMat i j hij θ r k * rotMat i j hij θ c k =
        rotMat i j hij θ r r * rotMat i j hij θ c r := by
      refine Finset.sum_eq_single r ?_ (fun h => (h (Finset.mem_univ r)).elim)
      intro k _ hkr
      simp [rotMat, hri, hrj, hkr.symm]
    rw [hsum]
    by_cases hrc : r = c
    · subst hrc
      simp [rotMat, hri, hrj]
    · simp [rotMat, hri, hrj, hrc, Ne.symm hrc]

private lemma rotMat_mem_specialOrthogonalGroup {n : ℕ} (i j : Fin n) (hij : i ≠ j) (θ : ℝ) :
    rotMat i j hij θ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨rotMat_mem_orthogonalGroup i j hij θ, ?_⟩
  let f : ℝ → ℝ := fun t => (rotMat i j hij t).det
  have hf_cont : Continuous f := (rotMat_continuous i j hij).matrix_det
  have hf_sq : ∀ t, f t ^ 2 = 1 := by
    intro t
    have ho := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (rotMat_mem_orthogonalGroup i j hij t)
    have hdet := congr_arg Matrix.det ho
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
    linarith [sq (rotMat i j hij t).det]
  have hf0 : f 0 = 1 := by simp [f, rotMat_zero]
  by_contra hne
  have hfm : f θ = -1 := by
    have h0 : f θ = 1 ∨ f θ = -1 := sq_eq_one_iff.mp (hf_sq θ)
    exact h0.resolve_left hne
  have hzero : ∃ t, f t = 0 := by
    have h0mem1 : (0 : ℝ) ∈ Set.Icc (f θ) (f 0) := by
      rw [hf0, hfm]
      constructor <;> norm_num
    rcases le_or_gt 0 θ with hle | hlt
    · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hle hf_cont.continuousOn h0mem1
      exact ⟨t, ht⟩
    · obtain ⟨t, _, ht⟩ := intermediate_value_Icc hlt.le hf_cont.continuousOn h0mem1
      exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hzero
  have := hf_sq t
  rw [ht] at this
  norm_num at this

private lemma rotMat_mul_vec {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i j : Fin n) (hij : i ≠ j) (θ : ℝ) (O : Matrix (Fin n) (Fin n) ℝ) (a' : Fin n → E) :
    (∑ k : Fin n, (rotMat i j hij θ * O) i k • a' k) =
      Real.cos θ • (∑ k, O i k • a' k) + Real.sin θ • (∑ k, O j k • a' k) ∧
    (∑ k : Fin n, (rotMat i j hij θ * O) j k • a' k) =
      (-Real.sin θ) • (∑ k, O i k • a' k) + Real.cos θ • (∑ k, O j k • a' k) ∧
    (∀ r : Fin n, r ≠ i → r ≠ j →
      (∑ k : Fin n, (rotMat i j hij θ * O) r k • a' k) = ∑ k, O r k • a' k) := by
  have hrow_i : ∀ k : Fin n, (rotMat i j hij θ * O) i k =
      Real.cos θ * O i k + Real.sin θ * O j k := by
    intro k
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, rotMat i j hij θ i l * O l k = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      simp [rotMat, hli, hli.symm, hlj, hij]
    rw [hrest, add_zero]
    simp [rotMat, hij, hij.symm]
  have hrow_j : ∀ k : Fin n, (rotMat i j hij θ * O) j k =
      (-Real.sin θ) * O i k + Real.cos θ * O j k := by
    intro k
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, rotMat i j hij θ j l * O l k = 0 := by
      refine Finset.sum_eq_zero fun l hl => ?_
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      simp [rotMat, hli, hlj, hlj.symm, hij.symm]
    rw [hrest, add_zero]
    simp [rotMat, hij, hij.symm]
  have hrow_r : ∀ r : Fin n, r ≠ i → r ≠ j → ∀ k : Fin n,
      (rotMat i j hij θ * O) r k = O r k := by
    intro r hri hrj k
    rw [Matrix.mul_apply]
    have hsum : ∑ l : Fin n, rotMat i j hij θ r l * O l k = rotMat i j hij θ r r * O r k := by
      refine Finset.sum_eq_single r ?_ (fun h => (h (Finset.mem_univ r)).elim)
      intro l _ hlr
      simp [rotMat, hri, hrj, hlr.symm]
    rw [hsum]
    simp [rotMat, hri, hrj]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hrow_i, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  · simp_rw [hrow_j, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  · intro r hri hrj
    simp_rw [hrow_r r hri hrj]

private lemma trig_hasDerivAt (A B C θ : ℝ) :
    HasDerivAt
      (fun t => A * Real.cos t ^ 2 + 2 * B * Real.cos t * Real.sin t + C * Real.sin t ^ 2)
      (2 * B * (Real.cos θ ^ 2 - Real.sin θ ^ 2) + 2 * (C - A) * Real.cos θ * Real.sin θ) θ := by
  have hc := Real.hasDerivAt_cos θ
  have hs := Real.hasDerivAt_sin θ
  have h1 : HasDerivAt (fun t => A * Real.cos t ^ 2) (A * (2 * Real.cos θ ^ 1 * (-Real.sin θ))) θ :=
    (hc.pow 2).const_mul A
  have h2 : HasDerivAt (fun t => 2 * B * Real.cos t * Real.sin t)
      ((2 * B * (-Real.sin θ)) * Real.sin θ + (2 * B * Real.cos θ) * Real.cos θ) θ :=
    ((hc.const_mul (2 * B)).mul hs)
  have h3 : HasDerivAt (fun t => C * Real.sin t ^ 2) (C * (2 * Real.sin θ ^ 1 * Real.cos θ)) θ :=
    (hs.pow 2).const_mul C
  have hsum := (h1.add h2).add h3
  have hderiv :
      A * (2 * Real.cos θ ^ 1 * (-Real.sin θ)) +
          ((2 * B * (-Real.sin θ)) * Real.sin θ + (2 * B * Real.cos θ) * Real.cos θ) +
          C * (2 * Real.sin θ ^ 1 * Real.cos θ) =
        2 * B * (Real.cos θ ^ 2 - Real.sin θ ^ 2) + 2 * (C - A) * Real.cos θ * Real.sin θ := by
    ring
  rw [hderiv] at hsum
  exact hsum

private lemma trig'_hasDerivAt (A B C : ℝ) :
    HasDerivAt
      (fun t => 2 * B * (Real.cos t ^ 2 - Real.sin t ^ 2) +
        2 * (C - A) * Real.cos t * Real.sin t)
      (2 * (C - A)) 0 := by
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  have h1 : HasDerivAt (fun t => 2 * B * (Real.cos t ^ 2 - Real.sin t ^ 2))
      (2 * B * (2 * Real.cos 0 ^ 1 * (-Real.sin 0) - 2 * Real.sin 0 ^ 1 * Real.cos 0)) 0 :=
    ((hc.pow 2).sub (hs.pow 2)).const_mul (2 * B)
  have h2 : HasDerivAt (fun t => 2 * (C - A) * Real.cos t * Real.sin t)
      ((2 * (C - A) * (-Real.sin 0)) * Real.sin 0 +
        (2 * (C - A) * Real.cos 0) * Real.cos 0) 0 :=
    ((hc.const_mul (2 * (C - A))).mul hs)
  have hsum := h1.add h2
  have hderiv :
      2 * B * (2 * Real.cos 0 ^ 1 * (-Real.sin 0) - 2 * Real.sin 0 ^ 1 * Real.cos 0) +
          ((2 * (C - A) * (-Real.sin 0)) * Real.sin 0 +
            (2 * (C - A) * Real.cos 0) * Real.cos 0) =
        2 * (C - A) := by
    simp only [Real.cos_zero, Real.sin_zero]
    ring
  rw [hderiv] at hsum
  exact hsum

private lemma trig_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hlin : ∀ c s : ℝ, c • x + s • y = 0 → c = 0 ∧ s = 0)
    (θ : ℝ) :
    0 < ‖Real.cos θ • x + Real.sin θ • y‖ ^ 2 := by
  have hne : Real.cos θ • x + Real.sin θ • y ≠ 0 := by
    intro h0
    obtain ⟨hc, hs⟩ := hlin (Real.cos θ) (Real.sin θ) h0
    have := Real.sin_sq_add_cos_sq θ
    rw [hc, hs] at this
    norm_num at this
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

private lemma norm_lincomb_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (c s : ℝ) :
    ‖c • x + s • y‖ ^ 2 =
      ‖x‖ ^ 2 * c ^ 2 + 2 * ⟪x, y⟫_ℝ * c * s + ‖y‖ ^ 2 * s ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ)]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm y x, RCLike.re_to_real]
  ring

private lemma local_min_key (u₁ u₂ v₁ v₂ α β : ℝ)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hp₁ : ∀ θ, 0 < u₁ ^ 2 * Real.cos θ ^ 2 + 2 * α * Real.cos θ * Real.sin θ + u₂ ^ 2 * Real.sin θ ^ 2)
    (hp₂ : ∀ θ, 0 < u₂ ^ 2 * Real.cos θ ^ 2 + 2 * (-α) * Real.cos θ * Real.sin θ + u₁ ^ 2 * Real.sin θ ^ 2)
    (hq₁ : ∀ θ, 0 < v₁ ^ 2 * Real.cos θ ^ 2 + 2 * β * Real.cos θ * Real.sin θ + v₂ ^ 2 * Real.sin θ ^ 2)
    (hq₂ : ∀ θ, 0 < v₂ ^ 2 * Real.cos θ ^ 2 + 2 * (-β) * Real.cos θ * Real.sin θ + v₁ ^ 2 * Real.sin θ ^ 2)
    (hmin : ∀ θ : ℝ,
      u₁ * v₁ + u₂ * v₂ ≤
        Real.sqrt ((u₁ ^ 2 * Real.cos θ ^ 2 + 2 * α * Real.cos θ * Real.sin θ + u₂ ^ 2 * Real.sin θ ^ 2) *
          (v₁ ^ 2 * Real.cos θ ^ 2 + 2 * β * Real.cos θ * Real.sin θ + v₂ ^ 2 * Real.sin θ ^ 2)) +
        Real.sqrt ((u₂ ^ 2 * Real.cos θ ^ 2 + 2 * (-α) * Real.cos θ * Real.sin θ + u₁ ^ 2 * Real.sin θ ^ 2) *
          (v₂ ^ 2 * Real.cos θ ^ 2 + 2 * (-β) * Real.cos θ * Real.sin θ + v₁ ^ 2 * Real.sin θ ^ 2))) :
    α / (u₁ * u₂) = β / (v₁ * v₂) := by
  let p₁ : ℝ → ℝ := fun θ => u₁ ^ 2 * Real.cos θ ^ 2 + 2 * α * Real.cos θ * Real.sin θ + u₂ ^ 2 * Real.sin θ ^ 2
  let p₂ : ℝ → ℝ := fun θ => u₂ ^ 2 * Real.cos θ ^ 2 + 2 * (-α) * Real.cos θ * Real.sin θ + u₁ ^ 2 * Real.sin θ ^ 2
  let q₁ : ℝ → ℝ := fun θ => v₁ ^ 2 * Real.cos θ ^ 2 + 2 * β * Real.cos θ * Real.sin θ + v₂ ^ 2 * Real.sin θ ^ 2
  let q₂ : ℝ → ℝ := fun θ => v₂ ^ 2 * Real.cos θ ^ 2 + 2 * (-β) * Real.cos θ * Real.sin θ + v₁ ^ 2 * Real.sin θ ^ 2
  let p₁' : ℝ → ℝ := fun θ => 2 * α * (Real.cos θ ^ 2 - Real.sin θ ^ 2) + 2 * (u₂ ^ 2 - u₁ ^ 2) * Real.cos θ * Real.sin θ
  let p₂' : ℝ → ℝ := fun θ => 2 * (-α) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) + 2 * (u₁ ^ 2 - u₂ ^ 2) * Real.cos θ * Real.sin θ
  let q₁' : ℝ → ℝ := fun θ => 2 * β * (Real.cos θ ^ 2 - Real.sin θ ^ 2) + 2 * (v₂ ^ 2 - v₁ ^ 2) * Real.cos θ * Real.sin θ
  let q₂' : ℝ → ℝ := fun θ => 2 * (-β) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) + 2 * (v₁ ^ 2 - v₂ ^ 2) * Real.cos θ * Real.sin θ
  let h₁ : ℝ → ℝ := fun θ => p₁ θ * q₁ θ
  let h₂ : ℝ → ℝ := fun θ => p₂ θ * q₂ θ
  let h₁' : ℝ → ℝ := fun θ => p₁' θ * q₁ θ + p₁ θ * q₁' θ
  let h₂' : ℝ → ℝ := fun θ => p₂' θ * q₂ θ + p₂ θ * q₂' θ
  let g : ℝ → ℝ := fun θ => Real.sqrt (h₁ θ) + Real.sqrt (h₂ θ)
  let g' : ℝ → ℝ := fun θ => h₁' θ / (2 * Real.sqrt (h₁ θ)) + h₂' θ / (2 * Real.sqrt (h₂ θ))
  have hh₁_pos : ∀ θ, 0 < h₁ θ := fun θ => mul_pos (hp₁ θ) (hq₁ θ)
  have hh₂_pos : ∀ θ, 0 < h₂ θ := fun θ => mul_pos (hp₂ θ) (hq₂ θ)
  have hg_deriv : ∀ θ, HasDerivAt g (g' θ) θ := fun θ =>
    (( (trig_hasDerivAt (u₁ ^ 2) α (u₂ ^ 2) θ).mul (trig_hasDerivAt (v₁ ^ 2) β (v₂ ^ 2) θ) ).sqrt
      (hh₁_pos θ).ne').add
    (( (trig_hasDerivAt (u₂ ^ 2) (-α) (u₁ ^ 2) θ).mul (trig_hasDerivAt (v₂ ^ 2) (-β) (v₁ ^ 2) θ) ).sqrt
      (hh₂_pos θ).ne')
  have hg0 : g 0 = u₁ * v₁ + u₂ * v₂ := by
    simp only [g, h₁, h₂, p₁, p₂, q₁, q₂, Real.cos_zero, Real.sin_zero]
    rw [show (u₁ ^ 2 * 1 ^ 2 + 2 * α * 1 * 0 + u₂ ^ 2 * 0 ^ 2) *
        (v₁ ^ 2 * 1 ^ 2 + 2 * β * 1 * 0 + v₂ ^ 2 * 0 ^ 2) = (u₁ * v₁) ^ 2 by ring,
      Real.sqrt_sq (mul_pos hu₁ hv₁).le,
      show (u₂ ^ 2 * 1 ^ 2 + 2 * (-α) * 1 * 0 + u₁ ^ 2 * 0 ^ 2) *
        (v₂ ^ 2 * 1 ^ 2 + 2 * (-β) * 1 * 0 + v₁ ^ 2 * 0 ^ 2) = (u₂ * v₂) ^ 2 by ring,
      Real.sqrt_sq (mul_pos hu₂ hv₂).le]
  have hisMin : IsLocalMin g 0 :=
    Filter.Eventually.of_forall fun θ => by rw [hg0]; exact hmin θ
  have hderiv0 : g' 0 = 0 := by
    rw [← (hg_deriv 0).deriv]
    exact hisMin.deriv_eq_zero
  have hsq1 : Real.sqrt (h₁ 0) = u₁ * v₁ := by
    simp only [h₁, p₁, q₁, Real.cos_zero, Real.sin_zero]
    rw [show (u₁ ^ 2 * 1 ^ 2 + 2 * α * 1 * 0 + u₂ ^ 2 * 0 ^ 2) *
        (v₁ ^ 2 * 1 ^ 2 + 2 * β * 1 * 0 + v₂ ^ 2 * 0 ^ 2) = (u₁ * v₁) ^ 2 by ring,
      Real.sqrt_sq (mul_pos hu₁ hv₁).le]
  have hsq2 : Real.sqrt (h₂ 0) = u₂ * v₂ := by
    simp only [h₂, p₂, q₂, Real.cos_zero, Real.sin_zero]
    rw [show (u₂ ^ 2 * 1 ^ 2 + 2 * (-α) * 1 * 0 + u₁ ^ 2 * 0 ^ 2) *
        (v₂ ^ 2 * 1 ^ 2 + 2 * (-β) * 1 * 0 + v₁ ^ 2 * 0 ^ 2) = (u₂ * v₂) ^ 2 by ring,
      Real.sqrt_sq (mul_pos hu₂ hv₂).le]
  have hp₁0 : p₁ 0 = u₁ ^ 2 := by simp [p₁]
  have hq₁0 : q₁ 0 = v₁ ^ 2 := by simp [q₁]
  have hp₂0 : p₂ 0 = u₂ ^ 2 := by simp [p₂]
  have hq₂0 : q₂ 0 = v₂ ^ 2 := by simp [q₂]
  have hp₁'0 : p₁' 0 = 2 * α := by simp [p₁']
  have hq₁'0 : q₁' 0 = 2 * β := by simp [q₁']
  have hp₂'0 : p₂' 0 = -2 * α := by simp [p₂']
  have hq₂'0 : q₂' 0 = -2 * β := by simp [q₂']
  have hprod0 : (α * v₁ * v₂ - β * u₁ * u₂) * (u₂ * v₁ - u₁ * v₂) = 0 := by
    have h0 := hderiv0
    dsimp only [g', h₁', h₂'] at h0
    rw [hp₁0, hq₁0, hp₂0, hq₂0, hp₁'0, hq₁'0, hp₂'0, hq₂'0, hsq1, hsq2] at h0
    have hmul := congr_arg (· * (u₁ * v₁ * (u₂ * v₂))) h0
    rw [zero_mul] at hmul
    have h_alg :
        ((2 * α * v₁ ^ 2 + u₁ ^ 2 * (2 * β)) / (2 * (u₁ * v₁)) +
          (-2 * α * v₂ ^ 2 + u₂ ^ 2 * (-2 * β)) / (2 * (u₂ * v₂))) *
          (u₁ * v₁ * (u₂ * v₂)) =
        (α * v₁ * v₂ - β * u₁ * u₂) * (u₂ * v₁ - u₁ * v₂) := by
      field_simp [hu₁.ne', hu₂.ne', hv₁.ne', hv₂.ne']
      ring
    linarith
  rcases mul_eq_zero.mp hprod0 with hdiff | hratio
  · field_simp [hu₁.ne', hu₂.ne', hv₁.ne', hv₂.ne']
    linarith
  · -- Case 2: u₂ * v₁ = u₁ * v₂; use second derivative g''(0) ≥ 0
    have hratio' : v₁ * u₂ = v₂ * u₁ := by linarith
    let c := v₁ / u₁
    have hcpos : 0 < c := div_pos hv₁ hu₁
    have hv₁_eq : v₁ = c * u₁ := by dsimp only [c]; field_simp [hu₁.ne']
    have hv₂_eq : v₂ = c * u₂ := by
      dsimp only [c]
      field_simp [hu₁.ne']
      linarith
    have hh₁'_deriv : HasDerivAt h₁'
        (2 * (u₂ ^ 2 - u₁ ^ 2) * v₁ ^ 2 + 8 * α * β + 2 * u₁ ^ 2 * (v₂ ^ 2 - v₁ ^ 2)) 0 := by
      have hd1 := ((trig'_hasDerivAt (u₁ ^ 2) α (u₂ ^ 2)).mul
        (trig_hasDerivAt (v₁ ^ 2) β (v₂ ^ 2) 0)).add
        ((trig_hasDerivAt (u₁ ^ 2) α (u₂ ^ 2) 0).mul
          (trig'_hasDerivAt (v₁ ^ 2) β (v₂ ^ 2)))
      have heq1 :
          2 * (u₂ ^ 2 - u₁ ^ 2) * (v₁ ^ 2 * Real.cos 0 ^ 2 + 2 * β * Real.cos 0 * Real.sin 0 +
              v₂ ^ 2 * Real.sin 0 ^ 2) +
            (2 * α * (Real.cos 0 ^ 2 - Real.sin 0 ^ 2) +
              2 * (u₂ ^ 2 - u₁ ^ 2) * Real.cos 0 * Real.sin 0) *
              (2 * β * (Real.cos 0 ^ 2 - Real.sin 0 ^ 2) +
                2 * (v₂ ^ 2 - v₁ ^ 2) * Real.cos 0 * Real.sin 0) +
            ((2 * α * (Real.cos 0 ^ 2 - Real.sin 0 ^ 2) +
              2 * (u₂ ^ 2 - u₁ ^ 2) * Real.cos 0 * Real.sin 0) *
              (2 * β * (Real.cos 0 ^ 2 - Real.sin 0 ^ 2) +
                2 * (v₂ ^ 2 - v₁ ^ 2) * Real.cos 0 * Real.sin 0) +
            (u₁ ^ 2 * Real.cos 0 ^ 2 + 2 * α * Real.cos 0 * Real.sin 0 +
              u₂ ^ 2 * Real.sin 0 ^ 2) * (2 * (v₂ ^ 2 - v₁ ^ 2))) =
            2 * (u₂ ^ 2 - u₁ ^ 2) * v₁ ^ 2 + 8 * α * β + 2 * u₁ ^ 2 * (v₂ ^ 2 - v₁ ^ 2) := by
        simp only [Real.cos_zero, Real.sin_zero]
        ring
      rw [heq1] at hd1
      exact hd1
    have hh₂'_deriv : HasDerivAt h₂'
        (2 * (u₁ ^ 2 - u₂ ^ 2) * v₂ ^ 2 + 8 * α * β + 2 * u₂ ^ 2 * (v₁ ^ 2 - v₂ ^ 2)) 0 := by
      have hd2 := ((trig'_hasDerivAt (u₂ ^ 2) (-α) (u₁ ^ 2)).mul
        (trig_hasDerivAt (v₂ ^ 2) (-β) (v₁ ^ 2) 0)).add
        ((trig_hasDerivAt (u₂ ^ 2) (-α) (u₁ ^ 2) 0).mul
          (trig'_hasDerivAt (v₂ ^ 2) (-β) (v₁ ^ 2)))
      have heq2 :
          2 * (u₁ ^ 2 - u₂ ^ 2) * (v₂ ^ 2 * Real.cos 0 ^ 2 + 2 * (-β) * Real.cos 0 * Real.sin 0 +
              v₁ ^ 2 * Real.sin 0 ^ 2) +
            (2 * (-α) * (Real.cos 0 ^ 2 - Real.sin 0 ^ 2) +
              2 * (u₁ ^ 2 - u₂ ^ 2) * Real.cos 0 * Real.sin 0) *
              (2 * (-β) * (Real.cos 0 ^ 2 - Real.sin 0 ^ 2) +
                2 * (v₁ ^ 2 - v₂ ^ 2) * Real.cos 0 * Real.sin 0) +
            ((2 * (-α) * (Real.cos 0 ^ 2 - Real.sin 0 ^ 2) +
              2 * (u₁ ^ 2 - u₂ ^ 2) * Real.cos 0 * Real.sin 0) *
              (2 * (-β) * (Real.cos 0 ^ 2 - Real.sin 0 ^ 2) +
                2 * (v₁ ^ 2 - v₂ ^ 2) * Real.cos 0 * Real.sin 0) +
            (u₂ ^ 2 * Real.cos 0 ^ 2 + 2 * (-α) * Real.cos 0 * Real.sin 0 +
              u₁ ^ 2 * Real.sin 0 ^ 2) * (2 * (v₁ ^ 2 - v₂ ^ 2))) =
            2 * (u₁ ^ 2 - u₂ ^ 2) * v₂ ^ 2 + 8 * α * β + 2 * u₂ ^ 2 * (v₁ ^ 2 - v₂ ^ 2) := by
        simp only [Real.cos_zero, Real.sin_zero]
        ring
      rw [heq2] at hd2
      exact hd2
    have hh₁_deriv0 : HasDerivAt h₁ (h₁' 0) 0 :=
      (trig_hasDerivAt (u₁ ^ 2) α (u₂ ^ 2) 0).mul (trig_hasDerivAt (v₁ ^ 2) β (v₂ ^ 2) 0)
    have hh₂_deriv0 : HasDerivAt h₂ (h₂' 0) 0 :=
      (trig_hasDerivAt (u₂ ^ 2) (-α) (u₁ ^ 2) 0).mul (trig_hasDerivAt (v₂ ^ 2) (-β) (v₁ ^ 2) 0)
    let term1' := ((2 * (u₂ ^ 2 - u₁ ^ 2) * v₁ ^ 2 + 8 * α * β + 2 * u₁ ^ 2 * (v₂ ^ 2 - v₁ ^ 2)) *
        (2 * Real.sqrt (h₁ 0)) - h₁' 0 * (2 * (h₁' 0 / (2 * Real.sqrt (h₁ 0))))) /
      (2 * Real.sqrt (h₁ 0)) ^ 2
    let term2' := ((2 * (u₁ ^ 2 - u₂ ^ 2) * v₂ ^ 2 + 8 * α * β + 2 * u₂ ^ 2 * (v₁ ^ 2 - v₂ ^ 2)) *
        (2 * Real.sqrt (h₂ 0)) - h₂' 0 * (2 * (h₂' 0 / (2 * Real.sqrt (h₂ 0))))) /
      (2 * Real.sqrt (h₂ 0)) ^ 2
    have hg'_deriv : HasDerivAt g' (term1' + term2') 0 := by
      have hs1 : HasDerivAt (fun θ => 2 * Real.sqrt (h₁ θ))
          (2 * (h₁' 0 / (2 * Real.sqrt (h₁ 0)))) 0 :=
        (hh₁_deriv0.sqrt (hh₁_pos 0).ne').const_mul 2
      have hs2 : HasDerivAt (fun θ => 2 * Real.sqrt (h₂ θ))
          (2 * (h₂' 0 / (2 * Real.sqrt (h₂ 0)))) 0 :=
        (hh₂_deriv0.sqrt (hh₂_pos 0).ne').const_mul 2
      have hd1 := hh₁'_deriv.div hs1 (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (hh₁_pos 0)))
      have hd2 := hh₂'_deriv.div hs2 (mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (hh₂_pos 0)))
      exact hd1.add hd2
    have hg''_nonneg : 0 ≤ term1' + term2' := by
      by_contra hneg
      push Not at hneg
      have hslope : Filter.Tendsto (fun t => t⁻¹ * (g' t - g' 0))
          (nhdsWithin 0 {0}ᶜ) (nhds (term1' + term2')) := by
        simpa only [zero_add, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hg'_deriv
      have hev : ∀ᶠ t in nhds (0 : ℝ), t ≠ 0 → t⁻¹ * (g' t - g' 0) < 0 :=
        eventually_nhdsWithin_iff.mp (hslope.eventually (gt_mem_nhds hneg))
      obtain ⟨δ, hδpos, hδ⟩ := (nhds_basis_Ioo_pos (0 : ℝ)).eventually_iff.mp hev
      have hneg_g' : ∀ t ∈ Set.Ioo (0 : ℝ) δ, g' t < 0 := by
        intro t ht
        have hlt := hδ ⟨by linarith [ht.1], by linarith [ht.2]⟩ ht.1.ne'
        rw [hderiv0, sub_zero] at hlt
        exact (mul_neg_iff.mp hlt).elim (·.2) (fun h => ((inv_pos.mpr ht.1).asymm h.1).elim)
      have hanti : StrictAntiOn g (Set.Icc 0 (δ / 2)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 (δ / 2))
          (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt) ?_
        intro x hx
        rw [interior_Icc] at hx
        rw [(hg_deriv x).deriv]
        exact hneg_g' x ⟨hx.1, lt_trans hx.2 (half_lt_self hδpos)⟩
      have hlt_g : g (δ / 2) < g 0 :=
        hanti ⟨le_refl 0, (half_pos hδpos).le⟩ ⟨(half_pos hδpos).le, le_refl _⟩ (half_pos hδpos)
      have hle_g : g 0 ≤ g (δ / 2) := by rw [hg0]; exact hmin (δ / 2)
      linarith
    have hg''_eq :
        term1' + term2' = -c * (u₁ ^ 2 + u₂ ^ 2) * (α / (u₁ * u₂) - β / (v₁ * v₂)) ^ 2 := by
      dsimp only [term1', term2', h₁', h₂']
      rw [hp₁0, hq₁0, hp₂0, hq₂0, hp₁'0, hq₁'0, hp₂'0, hq₂'0, hsq1, hsq2, hv₁_eq, hv₂_eq]
      field_simp [hu₁.ne', hu₂.ne', hcpos.ne']
      ring
    rw [hg''_eq] at hg''_nonneg
    have hsq_nonpos : (α / (u₁ * u₂) - β / (v₁ * v₂)) ^ 2 ≤ 0 := by
      nlinarith [mul_pos hcpos (add_pos (sq_pos_of_pos hu₁) (sq_pos_of_pos hu₂))]
    have hsq_zero : (α / (u₁ * u₂) - β / (v₁ * v₂)) ^ 2 = 0 :=
      le_antisymm hsq_nonpos (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp hsq_zero]

theorem OMA.solution : type_of% @OMA.S_mo_162130.main := by
  intro n a' b' ha' hb'
  let S : Set (Matrix (Fin n) (Fin n) ℝ) := ↑(Matrix.specialOrthogonalGroup (Fin n) ℝ)
  let Φ : Matrix (Fin n) (Fin n) ℝ → ℝ := fun O =>
    ∑ i : Fin n, ‖∑ k : Fin n, O i k • a' k‖ * ‖∑ k : Fin n, O i k • b' k‖
  have hΦ_cont : Continuous Φ := by fun_prop
  obtain ⟨O, hOS, hOmin⟩ :=
    (isCompact_specialOrthogonalGroup n).exists_isMinOn ⟨1, Submonoid.one_mem _⟩ hΦ_cont.continuousOn
  let a : Fin n → EuclideanSpace ℝ (Fin n) := fun r => ∑ k, O r k • a' k
  let b : Fin n → EuclideanSpace ℝ (Fin n) := fun r => ∑ k, O r k • b' k
  have hOO : O * O.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hOS).1
  have hO_row_ne : ∀ r : Fin n, ∃ k, O r k ≠ 0 := by
    intro r
    by_contra h0
    push Not at h0
    have hmul : (O * O.transpose) r r = 1 := by
      rw [hOO]
      simp
    have hzero : (O * O.transpose) r r = 0 := by
      simp [Matrix.mul_apply, h0]
    linarith
  have ha_ne : ∀ r : Fin n, a r ≠ 0 := by
    intro r hr
    obtain ⟨k, hk⟩ := hO_row_ne r
    exact hk ((Fintype.linearIndependent_iff.mp ha' (O r) hr) k)
  have hb_ne : ∀ r : Fin n, b r ≠ 0 := by
    intro r hr
    obtain ⟨k, hk⟩ := hO_row_ne r
    exact hk ((Fintype.linearIndependent_iff.mp hb' (O r) hr) k)
  refine ⟨O, hOS, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    change angle (a i) (a i) = angle (b i) (b i)
    rw [angle_self (ha_ne i), angle_self (hb_ne i)]
  · have hlin_aux : ∀ (v' : Fin n → EuclideanSpace ℝ (Fin n)), LinearIndependent ℝ v' →
        ∀ c s : ℝ, c • (∑ k, O i k • v' k) + s • (∑ k, O j k • v' k) = 0 → c = 0 ∧ s = 0 := by
      intro v' hv' c s hcs
      have hsum : ∑ k : Fin n, (c * O i k + s * O j k) • v' k = 0 := by
        simpa only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum] using hcs
      have hcoeff := Fintype.linearIndependent_iff.mp hv' (fun k => c * O i k + s * O j k) hsum
      have hi_row : ∑ k : Fin n, O i k * O i k = 1 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using congr_fun (congr_fun hOO i) i
      have hj_row : ∑ k : Fin n, O j k * O j k = 1 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using congr_fun (congr_fun hOO j) j
      have hij_row : ∑ k : Fin n, O i k * O j k = 0 := by
        have := congr_fun (congr_fun hOO i) j
        simpa [Matrix.mul_apply, Matrix.transpose_apply, hij] using this
      have hji_row : ∑ k : Fin n, O j k * O i k = 0 := by
        simpa [mul_comm] using hij_row
      have hc_eq : ∑ k : Fin n, (c * O i k + s * O j k) * O i k = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hcoeff k, zero_mul]
      have hs_eq : ∑ k : Fin n, (c * O i k + s * O j k) * O j k = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hcoeff k, zero_mul]
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hc_eq hs_eq
      rw [hi_row, hji_row] at hc_eq
      rw [hij_row, hj_row] at hs_eq
      exact ⟨by linarith, by linarith⟩
    have ha_lin : ∀ c s : ℝ, c • a i + s • a j = 0 → c = 0 ∧ s = 0 := hlin_aux a' ha'
    have hb_lin : ∀ c s : ℝ, c • b i + s • b j = 0 → c = 0 ∧ s = 0 := hlin_aux b' hb'
    have hmin_ineq : ∀ θ : ℝ,
        ‖a i‖ * ‖b i‖ + ‖a j‖ * ‖b j‖ ≤
          Real.sqrt ((‖a i‖ ^ 2 * Real.cos θ ^ 2 + 2 * ⟪a i, a j⟫_ℝ * Real.cos θ * Real.sin θ +
              ‖a j‖ ^ 2 * Real.sin θ ^ 2) *
            (‖b i‖ ^ 2 * Real.cos θ ^ 2 + 2 * ⟪b i, b j⟫_ℝ * Real.cos θ * Real.sin θ +
              ‖b j‖ ^ 2 * Real.sin θ ^ 2)) +
          Real.sqrt ((‖a j‖ ^ 2 * Real.cos θ ^ 2 + 2 * (-⟪a i, a j⟫_ℝ) * Real.cos θ * Real.sin θ +
              ‖a i‖ ^ 2 * Real.sin θ ^ 2) *
            (‖b j‖ ^ 2 * Real.cos θ ^ 2 + 2 * (-⟪b i, b j⟫_ℝ) * Real.cos θ * Real.sin θ +
              ‖b i‖ ^ 2 * Real.sin θ ^ 2)) := by
      intro θ
      have hRO : rotMat i j hij θ * O ∈ S :=
        Submonoid.mul_mem _ (rotMat_mem_specialOrthogonalGroup i j hij θ) hOS
      have hle := hOmin hRO
      obtain ⟨ha1, ha2, har⟩ := rotMat_mul_vec i j hij θ O a'
      obtain ⟨hb1, hb2, hbr⟩ := rotMat_mul_vec i j hij θ O b'
      have hsplit : ∀ f : Fin n → ℝ, ∑ r : Fin n, f r =
          f i + f j + ∑ r ∈ (Finset.univ.erase i).erase j, f r := by
        intro f
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj_mem, add_assoc]
      have hrest : ∑ r ∈ (Finset.univ.erase i).erase j,
          ‖∑ k, (rotMat i j hij θ * O) r k • a' k‖ *
            ‖∑ k, (rotMat i j hij θ * O) r k • b' k‖ =
          ∑ r ∈ (Finset.univ.erase i).erase j, ‖a r‖ * ‖b r‖ := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        rw [har r hri hrj, hbr r hri hrj]
      change Φ O ≤ Φ (rotMat i j hij θ * O) at hle
      dsimp only [Φ] at hle
      rw [hsplit (fun r => ‖∑ k, O r k • a' k‖ * ‖∑ k, O r k • b' k‖),
        hsplit (fun r => ‖∑ k, (rotMat i j hij θ * O) r k • a' k‖ *
          ‖∑ k, (rotMat i j hij θ * O) r k • b' k‖),
        hrest] at hle
      have hle2 : ‖a i‖ * ‖b i‖ + ‖a j‖ * ‖b j‖ ≤
          ‖Real.cos θ • a i + Real.sin θ • a j‖ * ‖Real.cos θ • b i + Real.sin θ • b j‖ +
          ‖(-Real.sin θ) • a i + Real.cos θ • a j‖ * ‖(-Real.sin θ) • b i + Real.cos θ • b j‖ := by
        rw [ha1, ha2, hb1, hb2] at hle
        linarith
      have hsq1 : ‖Real.cos θ • a i + Real.sin θ • a j‖ * ‖Real.cos θ • b i + Real.sin θ • b j‖ =
          Real.sqrt ((‖a i‖ ^ 2 * Real.cos θ ^ 2 + 2 * ⟪a i, a j⟫_ℝ * Real.cos θ * Real.sin θ +
              ‖a j‖ ^ 2 * Real.sin θ ^ 2) *
            (‖b i‖ ^ 2 * Real.cos θ ^ 2 + 2 * ⟪b i, b j⟫_ℝ * Real.cos θ * Real.sin θ +
              ‖b j‖ ^ 2 * Real.sin θ ^ 2)) := by
        rw [← norm_lincomb_sq (a i) (a j) (Real.cos θ) (Real.sin θ),
          ← norm_lincomb_sq (b i) (b j) (Real.cos θ) (Real.sin θ),
          ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hsq2 : ‖(-Real.sin θ) • a i + Real.cos θ • a j‖ *
            ‖(-Real.sin θ) • b i + Real.cos θ • b j‖ =
          Real.sqrt ((‖a j‖ ^ 2 * Real.cos θ ^ 2 + 2 * (-⟪a i, a j⟫_ℝ) * Real.cos θ * Real.sin θ +
              ‖a i‖ ^ 2 * Real.sin θ ^ 2) *
            (‖b j‖ ^ 2 * Real.cos θ ^ 2 + 2 * (-⟪b i, b j⟫_ℝ) * Real.cos θ * Real.sin θ +
              ‖b i‖ ^ 2 * Real.sin θ ^ 2)) := by
        have ha_eq : ‖(-Real.sin θ) • a i + Real.cos θ • a j‖ ^ 2 =
            ‖a j‖ ^ 2 * Real.cos θ ^ 2 + 2 * (-⟪a i, a j⟫_ℝ) * Real.cos θ * Real.sin θ +
              ‖a i‖ ^ 2 * Real.sin θ ^ 2 := by
          rw [norm_lincomb_sq]
          ring
        have hb_eq : ‖(-Real.sin θ) • b i + Real.cos θ • b j‖ ^ 2 =
            ‖b j‖ ^ 2 * Real.cos θ ^ 2 + 2 * (-⟪b i, b j⟫_ℝ) * Real.cos θ * Real.sin θ +
              ‖b i‖ ^ 2 * Real.sin θ ^ 2 := by
          rw [norm_lincomb_sq]
          ring
        rw [← ha_eq, ← hb_eq, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      linarith
    have hcos_eq : ⟪a i, a j⟫_ℝ / (‖a i‖ * ‖a j‖) = ⟪b i, b j⟫_ℝ / (‖b i‖ * ‖b j‖) := by
      refine local_min_key ‖a i‖ ‖a j‖ ‖b i‖ ‖b j‖ ⟪a i, a j⟫_ℝ ⟪b i, b j⟫_ℝ
        (norm_pos_iff.mpr (ha_ne i)) (norm_pos_iff.mpr (ha_ne j))
        (norm_pos_iff.mpr (hb_ne i)) (norm_pos_iff.mpr (hb_ne j)) ?_ ?_ ?_ ?_ hmin_ineq
      · intro θ
        rw [← norm_lincomb_sq (a i) (a j) (Real.cos θ) (Real.sin θ)]
        exact trig_pos (a i) (a j) ha_lin θ
      · intro θ
        have ha_eq : ‖(-Real.sin θ) • a i + Real.cos θ • a j‖ ^ 2 =
            ‖a j‖ ^ 2 * Real.cos θ ^ 2 + 2 * (-⟪a i, a j⟫_ℝ) * Real.cos θ * Real.sin θ +
              ‖a i‖ ^ 2 * Real.sin θ ^ 2 := by
          rw [norm_lincomb_sq]; ring
        rw [← ha_eq]
        simpa only [← Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] using
          trig_pos (a i) (a j) ha_lin (θ + Real.pi / 2)
      · intro θ
        rw [← norm_lincomb_sq (b i) (b j) (Real.cos θ) (Real.sin θ)]
        exact trig_pos (b i) (b j) hb_lin θ
      · intro θ
        have hb_eq : ‖(-Real.sin θ) • b i + Real.cos θ • b j‖ ^ 2 =
            ‖b j‖ ^ 2 * Real.cos θ ^ 2 + 2 * (-⟪b i, b j⟫_ℝ) * Real.cos θ * Real.sin θ +
              ‖b i‖ ^ 2 * Real.sin θ ^ 2 := by
          rw [norm_lincomb_sq]; ring
        rw [← hb_eq]
        simpa only [← Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] using
          trig_pos (b i) (b j) hb_lin (θ + Real.pi / 2)
    have hcos_angle : Real.cos (angle (a i) (a j)) = Real.cos (angle (b i) (b j)) := by
      rw [cos_angle, cos_angle]
      exact hcos_eq
    exact Real.strictAntiOn_cos.injOn
      ⟨angle_nonneg (a i) (a j), angle_le_pi (a i) (a j)⟩
      ⟨angle_nonneg (b i) (b j), angle_le_pi (b i) (b j)⟩
      hcos_angle
