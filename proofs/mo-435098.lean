import OMAStatements.S_mo_435098

open OMA.S_mo_435098

private noncomputable def chebU : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 2 * Polynomial.X + 1
  | n + 2 => 2 * Polynomial.X * chebU (n + 1) - chebU n

private lemma chebU_deg_coeff (n : ℕ) :
    (chebU n).natDegree = n ∧ (chebU n).coeff n = (2 : ℝ) ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [chebU]
  | one =>
    have hdeg : (2 * Polynomial.X + (1 : Polynomial ℝ)).natDegree = 1 := by
      compute_degree!
    have hcoeff : (2 * Polynomial.X + (1 : Polynomial ℝ)).coeff 1 = 2 := by
      rw [Polynomial.coeff_add, Polynomial.coeff_one]
      simp
    exact ⟨hdeg, by simpa [chebU] using hcoeff⟩
  | more k ih0 ih1 =>
    have hcheb : chebU (k + 2) = 2 * Polynomial.X * chebU (k + 1) - chebU k := rfl
    have hlead1 : (chebU (k + 1)).leadingCoeff = (2 : ℝ) ^ (k + 1) := by
      rw [Polynomial.leadingCoeff, ih1.1, ih1.2]
    have hne1 : chebU (k + 1) ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℝ => p.coeff (k + 1)) h0
      rw [ih1.2] at this
      simp at this
    have hdeg2x : (2 * Polynomial.X * chebU (k + 1)).natDegree = k + 2 := by
      rw [mul_assoc, Polynomial.natDegree_mul (by norm_num) (mul_ne_zero Polynomial.X_ne_zero hne1)]
      simp [Polynomial.natDegree_X_mul hne1, ih1.1]
    have hdeg_sub : (chebU k).natDegree < (2 * Polynomial.X * chebU (k + 1)).natDegree := by
      rw [ih0.1, hdeg2x]
      omega
    have hdeg : (chebU (k + 2)).natDegree = k + 2 := by
      rw [hcheb, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_sub, hdeg2x]
    have hcoeff_k : (chebU k).coeff (k + 2) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [ih0.1]; omega)
    have hcoeff : (chebU (k + 2)).coeff (k + 2) = (2 : ℝ) ^ (k + 2) := by
      rw [hcheb, Polynomial.coeff_sub, hcoeff_k, sub_zero]
      rw [show (2 : Polynomial ℝ) * Polynomial.X * chebU (k + 1) =
          Polynomial.C 2 * (Polynomial.X * chebU (k + 1)) by
            rw [Polynomial.C_ofNat]; ring]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih1.2, pow_succ']
      ring
    exact ⟨hdeg, by simpa [chebU] using hcoeff⟩

private lemma sin_odd_mul_eq (b : ℕ) (θ : ℝ) :
    Real.sin ((2 * (b : ℝ) + 1) * θ) = Real.sin θ * (chebU b).eval (Real.cos (2 * θ)) := by
  induction b using Nat.twoStepInduction with
  | zero =>
    simp [chebU]
  | one =>
    rw [show (2 * ((1 : ℕ) : ℝ) + 1) * θ = θ + 2 * θ by push_cast; ring]
    rw [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    simp only [chebU, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  | more k ih0 ih1 =>
    have h1 : (2 * ((k + 2 : ℕ) : ℝ) + 1) * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ + 2 * θ := by
      push_cast; ring
    have h2 : (2 * ((k : ℕ) : ℝ) + 1) * θ = (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ - 2 * θ := by
      push_cast; ring
    have hsum : Real.sin ((2 * ((k + 2 : ℕ) : ℝ) + 1) * θ) +
        Real.sin ((2 * ((k : ℕ) : ℝ) + 1) * θ) =
        2 * Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) * Real.cos (2 * θ) := by
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    have hev : (chebU (k + 2)).eval (Real.cos (2 * θ)) =
        2 * Real.cos (2 * θ) * (chebU (k + 1)).eval (Real.cos (2 * θ)) -
          (chebU k).eval (Real.cos (2 * θ)) := by
      simp [chebU]
    rw [hev]
    calc Real.sin ((2 * ((k + 2 : ℕ) : ℝ) + 1) * θ)
        = 2 * Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) * Real.cos (2 * θ) -
            Real.sin ((2 * ((k : ℕ) : ℝ) + 1) * θ) := by linarith
      _ = 2 * (Real.sin θ * (chebU (k + 1)).eval (Real.cos (2 * θ))) * Real.cos (2 * θ) -
            Real.sin θ * (chebU k).eval (Real.cos (2 * θ)) := by
          rw [ih0, ih1]
      _ = Real.sin θ * (2 * Real.cos (2 * θ) * (chebU (k + 1)).eval (Real.cos (2 * θ)) -
            (chebU k).eval (Real.cos (2 * θ))) := by ring

private lemma dstVSub_det_ne_zero (m : ℕ) (hm : 1 ≤ m) : (dstVSub m).det ≠ 0 := by
  let α : Fin m → ℝ := fun a => 4 * ((a.val : ℝ) + 1) * Real.pi / (4 * (m : ℝ) + 1)
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun a => Real.sin (α a)
  let V : Matrix (Fin m) (Fin m) ℝ := Matrix.vandermonde fun a => Real.cos (2 * α a)
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i b => (chebU b.val).coeff i.val
  have hfac : dstVSub m = D * (V * C) := by
    ext a b
    simp only [dstVSub, dstV, Matrix.of_apply]
    have harg : (((⟨2 * a.val + 1, by omega⟩ : Fin (2 * m)).val : ℝ) + 1) *
        (((⟨2 * b.val, by omega⟩ : Fin (2 * m)).val : ℝ) + 1) * Real.pi /
        (((2 * m : ℕ) : ℝ) + 1 / 2) = (2 * (b.val : ℝ) + 1) * α a := by
      dsimp [α]
      push_cast
      field_simp
      ring
    rw [harg, sin_odd_mul_eq]
    simp only [Matrix.mul_apply, D, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, V, C, Matrix.vandermonde_apply, Matrix.of_apply]
      congr 1
      rw [Polynomial.eval_eq_sum_range]
      have hsub : ∀ i : ℕ, (chebU b.val).natDegree < i →
          (chebU b.val).coeff i * (Real.cos (2 * α a)) ^ i = 0 := by
        intro i hi
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
      have hdeg : (chebU b.val).natDegree + 1 ≤ m := by
        rw [(chebU_deg_coeff b.val).1]
        exact b.isLt
      rw [Finset.sum_subset (Finset.range_mono hdeg)]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      · intro i _ hi
        exact hsub i (by rw [Finset.mem_range, not_lt] at hi; exact hi)
    · intro x _ hx
      simp [hx.symm]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [hfac, Matrix.det_mul, Matrix.det_mul]
  have hD : D.det ≠ 0 := by
    dsimp [D]
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
    refine ne_of_gt (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · dsimp [α]
      positivity
    · dsimp [α]
      have ha : (a.val : ℝ) + 1 ≤ m := by exact_mod_cast a.isLt
      have hden : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hden]
      nlinarith [Real.pi_pos]
  have hC : C.det ≠ 0 := by
    have hU : C.IsUpperTriangular := by
      intro i j hij
      dsimp [C]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(chebU_deg_coeff j.val).1]; exact hij)
    rw [Matrix.det_of_isUpperTriangular hU]
    refine Finset.prod_ne_zero_iff.mpr fun b _ => ?_
    dsimp [C]
    rw [(chebU_deg_coeff b.val).2]
    positivity
  have hV : V.det ≠ 0 := by
    dsimp [V]
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [Finset.mem_Ioi] at hj
    intro hdiff
    have hcos : Real.cos (2 * α j) = Real.cos (2 * α i) := sub_eq_zero.mp hdiff
    rw [Real.cos_eq_cos_iff] at hcos
    obtain ⟨k, hk | hk⟩ := hcos
    · have h2pi : (2 * α i - 2 * α j) = 2 * (k : ℝ) * Real.pi := by linarith
      have hpos_i : 0 < 2 * α i := by dsimp [α]; positivity
      have hlt_ij : 2 * α i < 2 * α j := by
        dsimp [α]
        have : (i.val : ℝ) < j.val := by exact_mod_cast hj
        have hden : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
        gcongr
      have hlt_j : 2 * α j < 2 * Real.pi := by
        dsimp [α]
        have hj_le : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
        have hden : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith [Real.pi_pos]
      have hneg : -2 * Real.pi < 2 * (k : ℝ) * Real.pi := by linarith
      have hlt0 : 2 * (k : ℝ) * Real.pi < 0 := by linarith
      have hk1 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
      have hk0 : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
      have : (-1 : ℤ) < k ∧ k < 0 := ⟨by exact_mod_cast hk1, by exact_mod_cast hk0⟩
      omega
    · have hsum : 2 * α i + 2 * α j = 2 * (k : ℝ) * Real.pi := by linarith
      have hpos_i : 0 < 2 * α i := by dsimp [α]; positivity
      have hpos_j : 0 < 2 * α j := by dsimp [α]; positivity
      have hlt_i : 2 * α i < 2 * Real.pi := by
        dsimp [α]
        have hi_le : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
        have hden : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith [Real.pi_pos]
      have hlt_j : 2 * α j < 2 * Real.pi := by
        dsimp [α]
        have hj_le : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
        have hden : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith [Real.pi_pos]
      have hk_gt : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
      have hk_lt : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
      have hk_eq : k = 1 := by
        have : (0 : ℤ) < k ∧ k < 2 := ⟨by exact_mod_cast hk_gt, by exact_mod_cast hk_lt⟩
        omega
      subst hk_eq
      have hpi_eq : α i + α j = Real.pi := by norm_num at hsum; linarith
      dsimp [α] at hpi_eq
      have hden : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
      have hmul := congrArg (· * (4 * (m : ℝ) + 1)) hpi_eq
      field_simp at hmul
      have hnat_eq : (4 * (i.val + 1 + (j.val + 1)) : ℝ) = (4 * m + 1 : ℝ) := by
        linarith
      have hnat : 4 * (i.val + 1 + (j.val + 1)) = 4 * m + 1 := by exact_mod_cast hnat_eq
      omega
  exact mul_ne_zero hD (mul_ne_zero hV hC)

theorem OMA.solution : type_of% @OMA.S_mo_435098.main := by
  intro m hm
  have hdet : (dstVSub m).det ≠ 0 := dstVSub_det_ne_zero m hm
  refine ⟨hdet, ?_⟩
  let g : Fin (2 * m) → ℝ := fun j =>
    Real.sin (2 * ((j.val : ℝ) + 1) * Real.pi / ((2 * (m : ℝ)) + 1 / 2))
  let rhs : Fin m → ℝ := fun b => if b.val = 0 then 1 else 0
  let w : Fin m → ℝ := fun b =>
    rhs b - ∑ a : Fin m, g ⟨2 * a.val, by omega⟩ *
      dstV (2 * m) ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩
  let u : Fin m → ℝ := Matrix.vecMul w (dstVSub m)⁻¹
  have hu : Matrix.vecMul u (dstVSub m) = w := by
    dsimp [u]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.vecMul_one]
  let v : Fin (2 * m) → ℝ := fun k =>
    if Even k.val then g k else u ⟨k.val / 2, by omega⟩
  refine ⟨v, ?_, ?_⟩
  · intro j hj
    dsimp [v, g]
    rw [if_pos hj]
  · intro l hl
    let b : Fin m := ⟨l.val / 2, by
      obtain ⟨r, hr⟩ := hl
      have := l.isLt
      omega⟩
    have hl_eq : l = ⟨2 * b.val, by omega⟩ := by
      ext
      obtain ⟨r, hr⟩ := hl
      dsimp [b]
      omega
    have hl0 : (l.val = 0) ↔ (b.val = 0) := by
      obtain ⟨r, hr⟩ := hl
      dsimp [b]
      omega
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      { toFun := Sum.elim (fun a => ⟨2 * a.val, by omega⟩) (fun a => ⟨2 * a.val + 1, by omega⟩)
        invFun := fun k => if Even k.val then Sum.inl ⟨k.val / 2, by omega⟩
          else Sum.inr ⟨k.val / 2, by omega⟩
        left_inv := by
          rintro (a | a)
          · have hev : Even (2 * a.val) := ⟨a.val, by omega⟩
            simp [hev]
          · have hodd : ¬ Even (2 * a.val + 1) := by
              rintro ⟨r, hr⟩
              omega
            simp only [Sum.elim_inr, hodd, ↓reduceIte, Sum.inr.injEq]
            ext; dsimp; omega
        right_inv := by
          intro k
          by_cases hk : Even k.val
          · obtain ⟨r, hr⟩ := hk
            have hev : Even k.val := ⟨r, hr⟩
            simp only [hev, ↓reduceIte, Sum.elim_inl]
            ext; dsimp; omega
          · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hk
            simp only [hk, ↓reduceIte, Sum.elim_inr]
            ext; dsimp; omega }
    rw [← Fintype.sum_equiv e (fun x => v (e x) * dstV (2 * m) (e x) l)
      (fun k => v k * dstV (2 * m) k l) (fun _ => rfl)]
    rw [Fintype.sum_sum_type]
    have h_even_sum : (∑ a : Fin m, v (e (Sum.inl a)) * dstV (2 * m) (e (Sum.inl a)) l) =
        ∑ a : Fin m, g ⟨2 * a.val, by omega⟩ *
          dstV (2 * m) ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hev : Even (2 * a.val) := ⟨a.val, by omega⟩
      simp [e, v, hev, hl_eq]
    have h_odd_sum : (∑ a : Fin m, v (e (Sum.inr a)) * dstV (2 * m) (e (Sum.inr a)) l) =
        Matrix.vecMul u (dstVSub m) b := by
      rw [Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hodd : ¬ Even (2 * a.val + 1) := by
        rintro ⟨r, hr⟩
        omega
      have hidx : (⟨(2 * a.val + 1) / 2, by omega⟩ : Fin m) = a := by
        ext; dsimp; omega
      dsimp [e, v]
      rw [if_neg hodd, hidx]
      rw [show dstV (2 * m) ⟨2 * a.val + 1, by omega⟩ l = dstVSub m a b from
        congrArg (dstV (2 * m) ⟨2 * a.val + 1, by omega⟩) hl_eq]
    rw [h_even_sum, h_odd_sum, hu]
    dsimp [w, rhs]
    simp only [hl0]
    ring
