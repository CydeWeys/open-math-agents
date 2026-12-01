import OMAStatements.S_mo_442830

open OMA.S_mo_442830

private noncomputable def U_ex (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp ((t : ℂ) * Complex.I) * Complex.cos (t : ℂ),
     Complex.exp ((t : ℂ) * Complex.I) * Complex.sin (t : ℂ);
     -Complex.sin (t : ℂ), Complex.cos (t : ℂ)]

private noncomputable def U'_ex (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp ((t : ℂ) * Complex.I) * Complex.I * Complex.cos (t : ℂ) +
       Complex.exp ((t : ℂ) * Complex.I) * (-Complex.sin (t : ℂ)),
     Complex.exp ((t : ℂ) * Complex.I) * Complex.I * Complex.sin (t : ℂ) +
       Complex.exp ((t : ℂ) * Complex.I) * Complex.cos (t : ℂ);
     -Complex.cos (t : ℂ), -Complex.sin (t : ℂ)]

private lemma star_exp_real_mul_I (t : ℝ) :
    star (Complex.exp ((t : ℂ) * Complex.I)) * Complex.exp ((t : ℂ) * Complex.I) = 1 := by
  have h : star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (-((t : ℂ) * Complex.I)) := by
    change (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I)) = _
    rw [← Complex.exp_conj]
    simp
  rw [h, ← Complex.exp_add]
  simp

private lemma exp_real_mul_I_mul_star (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) * star (Complex.exp ((t : ℂ) * Complex.I)) = 1 := by
  rw [mul_comm, star_exp_real_mul_I]

private lemma star_cos_ofReal (t : ℝ) : (starRingEnd ℂ) (Complex.cos (t : ℂ)) = Complex.cos (t : ℂ) := by
  rw [← Complex.ofReal_cos, Complex.conj_ofReal]

private lemma star_sin_ofReal (t : ℝ) : (starRingEnd ℂ) (Complex.sin (t : ℂ)) = Complex.sin (t : ℂ) := by
  rw [← Complex.ofReal_sin, Complex.conj_ofReal]

private lemma U_ex_unitary (t : ℝ) :
    (U_ex t).conjTranspose * U_ex t = 1 ∧ U_ex t * (U_ex t).conjTranspose = 1 := by
  have hcs : Complex.cos (t : ℂ) ^ 2 + Complex.sin (t : ℂ) ^ 2 = 1 :=
    Complex.cos_sq_add_sin_sq (t : ℂ)
  have hsc : Complex.sin (t : ℂ) ^ 2 + Complex.cos (t : ℂ) ^ 2 = 1 :=
    Complex.sin_sq_add_cos_sq (t : ℂ)
  have hz1 : (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I)) * Complex.exp ((t : ℂ) * Complex.I) = 1 :=
    star_exp_real_mul_I t
  have hz2 : Complex.exp ((t : ℂ) * Complex.I) * (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I)) = 1 :=
    exp_real_mul_I_mul_star t
  have hc_star := star_cos_ofReal t
  have hs_star := star_sin_ofReal t
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [U_ex, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      hc_star, hs_star]
  · linear_combination (Complex.cos (t : ℂ) ^ 2) * hz1 + hcs
  · linear_combination (Complex.cos (t : ℂ) * Complex.sin (t : ℂ)) * hz1
  · linear_combination (Complex.sin (t : ℂ) * Complex.cos (t : ℂ)) * hz1
  · linear_combination (Complex.sin (t : ℂ) ^ 2) * hz1 + hsc
  · linear_combination (Complex.cos (t : ℂ) ^ 2 + Complex.sin (t : ℂ) ^ 2) * hz2 + hcs
  · ring
  · ring
  · linear_combination hsc

private lemma U_ex_hasDerivAt (r : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s : ℝ => U_ex s i j) (U'_ex r i j) r := by
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((r : ℂ) * Complex.I) * Complex.I) r := by
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (z * Complex.I))
        (Complex.exp ((r : ℂ) * Complex.I) * (1 * Complex.I)) (r : ℂ) :=
      (Complex.hasDerivAt_exp ((r : ℂ) * Complex.I)).comp (r : ℂ)
        ((hasDerivAt_id (r : ℂ)).mul_const Complex.I)
    simpa using h1.comp_ofReal
  have hcos : HasDerivAt (fun s : ℝ => Complex.cos (s : ℂ)) (-Complex.sin (r : ℂ)) r :=
    (Complex.hasDerivAt_cos (r : ℂ)).comp_ofReal
  have hsin : HasDerivAt (fun s : ℝ => Complex.sin (s : ℂ)) (Complex.cos (r : ℂ)) r :=
    (Complex.hasDerivAt_sin (r : ℂ)).comp_ofReal
  fin_cases i <;> fin_cases j <;> simp [U_ex, U'_ex]
  · exact (hexp.mul hcos).congr_deriv (by ring)
  · exact hexp.mul hsin
  · exact hsin.neg
  · exact hcos

theorem OMA.solution : type_of% @OMA.S_mo_442830.main := by
  intro H
  let H_ex : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun r => Complex.I • (U'_ex r * (U_ex r).conjTranspose)
  have hHerm : ∀ r : ℝ, (H_ex r).IsHermitian := by
    intro r
    have hsum : U'_ex r * (U_ex r).conjTranspose + U_ex r * (U'_ex r).conjTranspose = 0 := by
      ext i j
      have hd1 : HasDerivAt (fun s : ℝ => (U_ex s * (U_ex s).conjTranspose) i j)
          ((U'_ex r * (U_ex r).conjTranspose + U_ex r * (U'_ex r).conjTranspose) i j) r := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.add_apply]
        have h0 := (U_ex_hasDerivAt r i 0).mul (U_ex_hasDerivAt r j 0).star
        have h1 := (U_ex_hasDerivAt r i 1).mul (U_ex_hasDerivAt r j 1).star
        exact (h0.add h1).congr_deriv (by ring)
      have hd0 : HasDerivAt (fun s : ℝ => (U_ex s * (U_ex s).conjTranspose) i j) 0 r := by
        have hconst : (fun s : ℝ => (U_ex s * (U_ex s).conjTranspose) i j) =
            fun _ => ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
          ext s
          rw [(U_ex_unitary s).2]
        rw [hconst]
        exact hasDerivAt_const r _
      exact hd1.unique hd0
    have hskew : (U'_ex r * (U_ex r).conjTranspose).conjTranspose =
        -(U'_ex r * (U_ex r).conjTranspose) := by
      have h1 : (U'_ex r * (U_ex r).conjTranspose).conjTranspose =
          U_ex r * (U'_ex r).conjTranspose := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [h1]
      exact eq_neg_of_add_eq_zero_right hsum
    rw [Matrix.IsHermitian]
    simp only [H_ex, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hskew,
      smul_neg, neg_smul, neg_neg]
  have hU0 : U_ex 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U_ex]
  have hSch : ∀ t ∈ (Set.univ : Set ℝ), ∀ r ∈ Set.uIcc (0 : ℝ) t, ∀ i j : Fin 2,
      HasDerivWithinAt (fun s : ℝ => U_ex s i j)
        (-Complex.I * (H_ex r * U_ex r) i j) (Set.uIcc (0 : ℝ) t) r := by
    intro t _ r _ i j
    have hmul : H_ex r * U_ex r = Complex.I • U'_ex r := by
      simp only [H_ex, Matrix.smul_mul, Matrix.mul_assoc, (U_ex_unitary r).1, Matrix.mul_one]
    rw [hmul]
    have hval : -Complex.I * (Complex.I • U'_ex r) i j = U'_ex r i j := by
      simp [← mul_assoc]
    rw [hval]
    exact (U_ex_hasDerivAt r i j).hasDerivWithinAt
  have hact := (H 2 Set.univ H_ex U_ex trivial hHerm (fun t _ => U_ex_unitary t) hU0 hSch).2
    (Real.pi / 2) trivial (Real.pi / 2) trivial trivial
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hact
  have h_sum : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
  rw [h_sum] at h00
  have hexp_half : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_pi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  simp only [U_ex, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, hexp_half, hexp_pi, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at h00
  norm_num at h00
  have him := congrArg Complex.im h00
  norm_num at him
