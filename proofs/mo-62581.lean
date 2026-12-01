import OMAStatements.S_mo_62581
import Mathlib

private lemma continuous_mvEval {α : Type*} [TopologicalSpace α]
    {u v : α → ℝ} (hu : Continuous u) (hv : Continuous v) (P : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun a => MvPolynomial.eval ![u a, v a] P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : (fun x => MvPolynomial.eval ![u x, v x] (MvPolynomial.C a)) = fun _ => a := by
      ext x; simp
    rw [h]
    exact continuous_const
  | add p q hp hq =>
    have h : (fun x => MvPolynomial.eval ![u x, v x] (p + q)) =
        (fun x => MvPolynomial.eval ![u x, v x] p + MvPolynomial.eval ![u x, v x] q) := by
      ext x; simp
    rw [h]
    exact hp.add hq
  | mul_X p i hp =>
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · have h : (fun x => MvPolynomial.eval ![u x, v x] (p * MvPolynomial.X 0)) =
          (fun x => MvPolynomial.eval ![u x, v x] p * u x) := by
        ext x; simp
      rw [h]
      exact hp.mul hu
    · have h : (fun x => MvPolynomial.eval ![u x, v x] (p * MvPolynomial.X 1)) =
          (fun x => MvPolynomial.eval ![u x, v x] p * v x) := by
        ext x; simp
      rw [h]
      exact hp.mul hv

private lemma pderiv_comm_fin2 (i j : Fin 2) (P : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, hp, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp [h1, h2]
    all_goals (split_ifs <;> simp <;> ring)

private lemma hasDerivAt_mvEval (P : MvPolynomial (Fin 2) ℝ)
    {u v : ℝ → ℝ} {u' v' t : ℝ} (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => MvPolynomial.eval ![u s, v s] P)
      (u' * MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 0 P) +
       v' * MvPolynomial.eval ![u t, v t] (MvPolynomial.pderiv 1 P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : (fun s => MvPolynomial.eval ![u s, v s] (MvPolynomial.C a)) = fun _ => a := by
      ext s; simp
    rw [h]
    refine (hasDerivAt_const t a).congr_deriv ?_
    simp
  | add p q hp hq =>
    have h : (fun s => MvPolynomial.eval ![u s, v s] (p + q)) =
        (fun s => MvPolynomial.eval ![u s, v s] p + MvPolynomial.eval ![u s, v s] q) := by
      ext s; simp
    rw [h]
    refine (hp.add hq).congr_deriv ?_
    simp only [map_add]
    ring
  | mul_X p i hp =>
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · have h : (fun s => MvPolynomial.eval ![u s, v s] (p * MvPolynomial.X 0)) =
          (fun s => MvPolynomial.eval ![u s, v s] p * u s) := by
        ext s; simp
      rw [h]
      refine (hp.mul hu).congr_deriv ?_
      simp [MvPolynomial.pderiv_mul]
      ring
    · have h : (fun s => MvPolynomial.eval ![u s, v s] (p * MvPolynomial.X 1)) =
          (fun s => MvPolynomial.eval ![u s, v s] p * v s) := by
        ext s; simp
      rw [h]
      refine (hp.mul hv).congr_deriv ?_
      simp [MvPolynomial.pderiv_mul]
      ring

private noncomputable def evalC (T : MvPolynomial (Fin 2) ℝ) (r θ : ℝ) : ℂ :=
  (MvPolynomial.eval ![r * Real.cos θ, r * Real.sin θ] T : ℂ)

private lemma continuous_evalC (T : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun p : ℝ × ℝ => evalC T p.1 p.2) :=
  Complex.continuous_ofReal.comp
    (continuous_mvEval
      (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)) T)

private lemma hasDeriv_r_evalC (T : MvPolynomial (Fin 2) ℝ) (r θ : ℝ) :
    HasDerivAt (fun s => evalC T s θ)
      ((Real.cos θ : ℂ) * evalC (MvPolynomial.pderiv 0 T) r θ +
       (Real.sin θ : ℂ) * evalC (MvPolynomial.pderiv 1 T) r θ) r := by
  have hu : HasDerivAt (fun s => s * Real.cos θ) (Real.cos θ) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
  have hv : HasDerivAt (fun s => s * Real.sin θ) (Real.sin θ) r := by
    simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
  refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_mvEval T hu hv)).congr_deriv ?_
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_add, Complex.ofReal_mul, evalC]

private lemma hasDeriv_θ_evalC (T : MvPolynomial (Fin 2) ℝ) (r θ : ℝ) :
    HasDerivAt (fun t => evalC T r t)
      ((-(r : ℂ) * (Real.sin θ : ℂ)) * evalC (MvPolynomial.pderiv 0 T) r θ +
       ((r : ℂ) * (Real.cos θ : ℂ)) * evalC (MvPolynomial.pderiv 1 T) r θ) θ := by
  have hu : HasDerivAt (fun t => r * Real.cos t) (-(r * Real.sin θ)) θ := by
    simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul r
  have hv : HasDerivAt (fun t => r * Real.sin t) (r * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul r
  refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_mvEval T hu hv)).congr_deriv ?_
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_neg, evalC]
  ring

private noncomputable def phi (P R : MvPolynomial (Fin 2) ℝ) (r θ : ℝ) : ℂ :=
  evalC P r θ + Complex.I * evalC R r θ

private noncomputable def phi_r (P R : MvPolynomial (Fin 2) ℝ) (r θ : ℝ) : ℂ :=
  ((Real.cos θ : ℂ) * evalC (MvPolynomial.pderiv 0 P) r θ +
   (Real.sin θ : ℂ) * evalC (MvPolynomial.pderiv 1 P) r θ) +
  Complex.I *
    ((Real.cos θ : ℂ) * evalC (MvPolynomial.pderiv 0 R) r θ +
     (Real.sin θ : ℂ) * evalC (MvPolynomial.pderiv 1 R) r θ)

private noncomputable def phi_θ (P R : MvPolynomial (Fin 2) ℝ) (r θ : ℝ) : ℂ :=
  ((-(r : ℂ) * (Real.sin θ : ℂ)) * evalC (MvPolynomial.pderiv 0 P) r θ +
   ((r : ℂ) * (Real.cos θ : ℂ)) * evalC (MvPolynomial.pderiv 1 P) r θ) +
  Complex.I *
    ((-(r : ℂ) * (Real.sin θ : ℂ)) * evalC (MvPolynomial.pderiv 0 R) r θ +
     ((r : ℂ) * (Real.cos θ : ℂ)) * evalC (MvPolynomial.pderiv 1 R) r θ)

private noncomputable def phi_rθ (P R : MvPolynomial (Fin 2) ℝ) (r θ : ℝ) : ℂ :=
  ((-(Real.sin θ : ℂ)) * evalC (MvPolynomial.pderiv 0 P) r θ +
   (Real.cos θ : ℂ) * evalC (MvPolynomial.pderiv 1 P) r θ +
   (-(r : ℂ) * (Real.sin θ : ℂ)) *
     ((Real.cos θ : ℂ) * evalC (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P)) r θ +
      (Real.sin θ : ℂ) * evalC (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 P)) r θ) +
   ((r : ℂ) * (Real.cos θ : ℂ)) *
     ((Real.cos θ : ℂ) * evalC (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 P)) r θ +
      (Real.sin θ : ℂ) * evalC (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P)) r θ)) +
  Complex.I *
    ((-(Real.sin θ : ℂ)) * evalC (MvPolynomial.pderiv 0 R) r θ +
     (Real.cos θ : ℂ) * evalC (MvPolynomial.pderiv 1 R) r θ +
     (-(r : ℂ) * (Real.sin θ : ℂ)) *
       ((Real.cos θ : ℂ) * evalC (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 R)) r θ +
        (Real.sin θ : ℂ) * evalC (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 R)) r θ) +
     ((r : ℂ) * (Real.cos θ : ℂ)) *
       ((Real.cos θ : ℂ) * evalC (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 R)) r θ +
        (Real.sin θ : ℂ) * evalC (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 R)) r θ))

private lemma continuous_phi (P R : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun p : ℝ × ℝ => phi P R p.1 p.2) :=
  (continuous_evalC P).add ((continuous_evalC R).const_mul Complex.I)

private lemma continuous_phi_r (P R : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun p : ℝ × ℝ => phi_r P R p.1 p.2) := by
  have hcos : Continuous (fun p : ℝ × ℝ => (Real.cos p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)
  have hsin : Continuous (fun p : ℝ × ℝ => (Real.sin p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)
  exact ((hcos.mul (continuous_evalC (MvPolynomial.pderiv 0 P))).add
      (hsin.mul (continuous_evalC (MvPolynomial.pderiv 1 P)))).add
    (((hcos.mul (continuous_evalC (MvPolynomial.pderiv 0 R))).add
      (hsin.mul (continuous_evalC (MvPolynomial.pderiv 1 R)))).const_mul Complex.I)

private lemma continuous_phi_θ (P R : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun p : ℝ × ℝ => phi_θ P R p.1 p.2) := by
  have hr : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hcos : Continuous (fun p : ℝ × ℝ => (Real.cos p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)
  have hsin : Continuous (fun p : ℝ × ℝ => (Real.sin p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)
  exact (((hr.neg.mul hsin).mul (continuous_evalC (MvPolynomial.pderiv 0 P))).add
      ((hr.mul hcos).mul (continuous_evalC (MvPolynomial.pderiv 1 P)))).add
    ((((hr.neg.mul hsin).mul (continuous_evalC (MvPolynomial.pderiv 0 R))).add
      ((hr.mul hcos).mul (continuous_evalC (MvPolynomial.pderiv 1 R)))).const_mul Complex.I)

private lemma continuous_phi_rθ (P R : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun p : ℝ × ℝ => phi_rθ P R p.1 p.2) := by
  have hr : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hcos : Continuous (fun p : ℝ × ℝ => (Real.cos p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)
  have hsin : Continuous (fun p : ℝ × ℝ => (Real.sin p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)
  have h1 := ((hsin.neg.mul (continuous_evalC (MvPolynomial.pderiv 0 P))).add
      (hcos.mul (continuous_evalC (MvPolynomial.pderiv 1 P)))).add
    ((hr.neg.mul hsin).mul
      ((hcos.mul (continuous_evalC (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P)))).add
        (hsin.mul (continuous_evalC (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 P))))))
    |>.add ((hr.mul hcos).mul
      ((hcos.mul (continuous_evalC (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 P)))).add
        (hsin.mul (continuous_evalC (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P))))))
  have h2 := ((hsin.neg.mul (continuous_evalC (MvPolynomial.pderiv 0 R))).add
      (hcos.mul (continuous_evalC (MvPolynomial.pderiv 1 R)))).add
    ((hr.neg.mul hsin).mul
      ((hcos.mul (continuous_evalC (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 R)))).add
        (hsin.mul (continuous_evalC (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 R))))))
    |>.add ((hr.mul hcos).mul
      ((hcos.mul (continuous_evalC (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 R)))).add
        (hsin.mul (continuous_evalC (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 R))))))
  exact h1.add (h2.const_mul Complex.I)

private lemma no_circle_map (P R : MvPolynomial (Fin 2) ℝ)
    (hnonzero : ∀ x y : ℝ, MvPolynomial.eval ![x, y] P ≠ 0 ∨ MvPolynomial.eval ![x, y] R ≠ 0)
    (hP_circle : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → MvPolynomial.eval ![x, y] P = x)
    (hR_circle : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → MvPolynomial.eval ![x, y] R = -y) : False := by
  have hφ_ne : ∀ r θ : ℝ, phi P R r θ ≠ 0 := by
    intro r θ h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [phi, evalC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero,
      Complex.add_im, Complex.mul_im, one_mul, zero_add] at hre him
    rcases hnonzero (r * Real.cos θ) (r * Real.sin θ) with h | h
    · exact h hre
    · exact h him
  have hasDeriv_r_φ : ∀ r θ, HasDerivAt (fun s => phi P R s θ) (phi_r P R r θ) r := by
    intro r θ
    exact (hasDeriv_r_evalC P r θ).add ((hasDeriv_r_evalC R r θ).const_mul Complex.I)
  have hasDeriv_θ_φ : ∀ r θ, HasDerivAt (fun t => phi P R r t) (phi_θ P R r θ) θ := by
    intro r θ
    exact (hasDeriv_θ_evalC P r θ).add ((hasDeriv_θ_evalC R r θ).const_mul Complex.I)
  have hasDeriv_r_φθ : ∀ r θ, HasDerivAt (fun s => phi_θ P R s θ) (phi_rθ P R r θ) r := by
    intro r θ
    have hPx := hasDeriv_r_evalC (MvPolynomial.pderiv 0 P) r θ
    have hPy := hasDeriv_r_evalC (MvPolynomial.pderiv 1 P) r θ
    have hRx := hasDeriv_r_evalC (MvPolynomial.pderiv 0 R) r θ
    have hRy := hasDeriv_r_evalC (MvPolynomial.pderiv 1 R) r θ
    have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_id r)).congr_deriv (by simp)
    have h1 := ((hid.neg.mul_const (Real.sin θ : ℂ)).mul hPx).add
      ((hid.mul_const (Real.cos θ : ℂ)).mul hPy)
    have h2 := ((hid.neg.mul_const (Real.sin θ : ℂ)).mul hRx).add
      ((hid.mul_const (Real.cos θ : ℂ)).mul hRy)
    refine (h1.add (h2.const_mul Complex.I)).congr_deriv ?_
    have hcommP := pderiv_comm_fin2 0 1 P
    have hcommR := pderiv_comm_fin2 0 1 R
    simp only [phi_rθ, hcommP, hcommR, Pi.neg_apply]
    ring
  have hasDeriv_θ_φr : ∀ r θ, HasDerivAt (fun t => phi_r P R r t) (phi_rθ P R r θ) θ := by
    intro r θ
    have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)).congr_deriv
        (by simp)
    have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)).congr_deriv
        (by simp)
    have hPx := hasDeriv_θ_evalC (MvPolynomial.pderiv 0 P) r θ
    have hPy := hasDeriv_θ_evalC (MvPolynomial.pderiv 1 P) r θ
    have hRx := hasDeriv_θ_evalC (MvPolynomial.pderiv 0 R) r θ
    have hRy := hasDeriv_θ_evalC (MvPolynomial.pderiv 1 R) r θ
    have h1 := (hcos.mul hPx).add (hsin.mul hPy)
    have h2 := (hcos.mul hRx).add (hsin.mul hRy)
    refine (h1.add (h2.const_mul Complex.I)).congr_deriv ?_
    have hcommP := pderiv_comm_fin2 0 1 P
    have hcommR := pderiv_comm_fin2 0 1 R
    simp only [phi_rθ, hcommP, hcommR]
    ring
  let F : ℝ → ℝ → ℂ := fun r θ => phi_θ P R r θ / phi P R r θ
  let F' : ℝ → ℝ → ℂ := fun r θ =>
    (phi_rθ P R r θ * phi P R r θ - phi_θ P R r θ * phi_r P R r θ) / (phi P R r θ) ^ 2
  have hcont_φ := continuous_phi P R
  have hcont_φr := continuous_phi_r P R
  have hcont_φθ := continuous_phi_θ P R
  have hcont_φrθ := continuous_phi_rθ P R
  have hcont_F' : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) :=
    Continuous.div ((hcont_φrθ.mul hcont_φ).sub (hcont_φθ.mul hcont_φr)) (hcont_φ.pow 2)
      (fun p => pow_ne_zero 2 (hφ_ne p.1 p.2))
  have hcomp_set : IsCompact (Set.Icc (-1 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp_set.exists_bound_of_continuousOn hcont_F'.continuousOn
  let I : ℝ → ℂ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), F r θ
  have hI_deriv : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivAt I 0 r := by
    intro r hr
    have hs : Set.Ioo (-1 : ℝ) 2 ∈ nhds r :=
      isOpen_Ioo.mem_nhds ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hslice : ∀ (H : ℝ → ℝ → ℂ), Continuous (fun p : ℝ × ℝ => H p.1 p.2) →
        ∀ x, Continuous (fun θ => H x θ) := fun H hH x =>
      hH.comp (Continuous.prodMk (continuous_const (y := x)) continuous_id)
    have hF_cont : ∀ x, Continuous (fun θ => F x θ) := fun x =>
      (hslice (phi_θ P R) hcont_φθ x).div (hslice (phi P R) hcont_φ x) (fun θ => hφ_ne x θ)
    have hF'_cont : Continuous (fun θ => F' r θ) := hslice F' hcont_F' r
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := r) (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (bound := fun _ => C)
      hs
      (Filter.Eventually.of_forall fun x => (hF_cont x).aestronglyMeasurable)
      ((hF_cont r).intervalIntegrable 0 (2 * Real.pi))
      hF'_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ hθ x hx => by
        have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
        rw [Set.uIoc_of_le h2pi] at hθ
        exact hC (x, θ) ⟨⟨hx.1.le, hx.2.le⟩, ⟨hθ.1.le, hθ.2⟩⟩)
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (Filter.Eventually.of_forall fun θ _ x _ =>
        (hasDeriv_r_φθ x θ).div (hasDeriv_r_φ x θ) (hφ_ne x θ))
    have hint_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), F' r θ = 0 := by
      have hderiv_G : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t => phi_r P R r t / phi P R r t) (F' r θ) θ := by
        intro θ _
        refine ((hasDeriv_θ_φr r θ).div (hasDeriv_θ_φ r θ) (hφ_ne r θ)).congr_deriv ?_
        simp only [F']
        ring
      have hint_G : IntervalIntegrable (F' r) MeasureTheory.volume 0 (2 * Real.pi) :=
        hF'_cont.intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_G hint_G]
      have hper_cos : Real.cos (2 * Real.pi) = Real.cos 0 := by simp
      have hper_sin : Real.sin (2 * Real.pi) = Real.sin 0 := by simp
      have hper_eval : ∀ T, evalC T r (2 * Real.pi) = evalC T r 0 := fun T => by
        simp [evalC, hper_cos, hper_sin]
      have hper_φ : phi P R r (2 * Real.pi) = phi P R r 0 := by
        simp only [phi, hper_eval]
      have hper_φr : phi_r P R r (2 * Real.pi) = phi_r P R r 0 := by
        simp only [phi_r, hper_cos, hper_sin, hper_eval]
      rw [hper_φ, hper_φr, sub_self]
    rw [hint_zero] at hmain
    exact hmain.2
  have hI_im_const : (I 1).im = (I 0).im := by
    have him_deriv : ∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => (I s).im) 0 r := by
      intro r hr
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (hI_deriv r hr)
      simpa only [Function.comp_def, Complex.imCLM_apply, smul_zero, Complex.zero_im] using h
    have hcont : ContinuousOn (fun s => (I s).im) (Set.Icc 0 1) := by
      intro r hr
      exact (him_deriv r hr).continuousAt.continuousWithinAt
    have hmvt := exists_hasDerivAt_eq_slope (fun s => (I s).im) (fun _ => (0 : ℝ))
      (by norm_num : (0 : ℝ) < 1) hcont
      (fun r hr => him_deriv r (Set.Ioo_subset_Icc_self hr))
    rcases hmvt with ⟨c, _, hc⟩
    linarith
  have hI0 : I 0 = 0 := by
    simp only [I, F, phi_θ]
    simp
  have hI1 : I 1 = (-2 * Real.pi) * Complex.I := by
    have hF1 : ∀ θ : ℝ, F 1 θ = -Complex.I := by
      intro θ
      have hφ1 : (fun t => phi P R 1 t) =
          (fun t => (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ)) := by
        ext t
        have ht : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
        simp only [phi, evalC, one_mul, hP_circle _ _ ht, hR_circle _ _ ht,
          Complex.ofReal_neg, mul_neg, sub_eq_add_neg]
      have hd1 : HasDerivAt (fun t => phi P R 1 t)
          (-(Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ)) θ := by
        rw [hφ1]
        have hcos : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin θ : ℂ)) θ :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)).congr_deriv
            (by simp)
        have hsin : HasDerivAt (fun t : ℝ => (Real.sin t : ℂ)) (Real.cos θ : ℂ) θ :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)).congr_deriv
            (by simp)
        exact hcos.sub (hsin.const_mul Complex.I)
      have hderiv_eq : phi_θ P R 1 θ = -(Real.sin θ : ℂ) - Complex.I * (Real.cos θ : ℂ) :=
        (hasDeriv_θ_φ 1 θ).unique hd1
      have hval : phi P R 1 θ = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) :=
        congrFun hφ1 θ
      have hne : phi P R 1 θ ≠ 0 := hφ_ne 1 θ
      rw [hval] at hne
      dsimp only [F]
      rw [hderiv_eq, hval, div_eq_iff hne]
      apply Complex.ext <;> simp <;> ring
    simp only [I, hF1, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast
    ring
  rw [hI0, hI1] at hI_im_const
  simp at hI_im_const

theorem OMA.solution : type_of% @OMA.S_mo_62581.main := by
  classical
  let f : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
  let J : Ideal (MvPolynomial (Fin 2) ℝ) := Ideal.span {f}
  refine ⟨MvPolynomial (Fin 2) ℝ, inferInstance, J, 2, ?_, ?_, ?_⟩
  · intro hbot
    have hf : f ∈ J := Ideal.subset_span (Set.mem_singleton f)
    rw [hbot, Ideal.mem_bot] at hf
    have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → ℝ)) hf
    simp [f] at hev
  · intro htop
    have h1 : (1 : MvPolynomial (Fin 2) ℝ) ∈ J := by rw [htop]; trivial
    rw [Ideal.mem_span_singleton] at h1
    rcases h1 with ⟨g, hg⟩
    have hev := congrArg (MvPolynomial.eval ![1, 0]) hg
    simp [f] at hev
  · let q := Ideal.Quotient.mk J
    have hq_f : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hq_sq : q (MvPolynomial.X 0) * q (MvPolynomial.X 0) -
        q (MvPolynomial.X 1) * (-q (MvPolynomial.X 1)) = 1 := by
      have h1 : MvPolynomial.X 0 * MvPolynomial.X 0 - MvPolynomial.X 1 * (-MvPolynomial.X 1) - 1 =
          (f : MvPolynomial (Fin 2) ℝ) := by
        simp only [f]
        ring
      have hsub := congrArg q h1
      simp only [map_sub, map_mul, map_neg, map_one] at hsub
      rw [hq_f, sub_eq_zero] at hsub
      exact hsub
    let MbarMat : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℝ ⧸ J) :=
      ![![q (MvPolynomial.X 0), q (MvPolynomial.X 1)],
        ![-q (MvPolynomial.X 1), q (MvPolynomial.X 0)]]
    let Mbar : Matrix.SpecialLinearGroup (Fin 2) (MvPolynomial (Fin 2) ℝ ⧸ J) :=
      ⟨MbarMat, by
        rw [Matrix.det_fin_two]
        simpa [MbarMat] using hq_sq⟩
    intro hsurj
    rcases hsurj Mbar with ⟨M, hM⟩
    let P : MvPolynomial (Fin 2) ℝ := M.1 0 0
    let Q : MvPolynomial (Fin 2) ℝ := M.1 0 1
    let R : MvPolynomial (Fin 2) ℝ := M.1 1 0
    let S : MvPolynomial (Fin 2) ℝ := M.1 1 1
    have hdet : P * S - Q * R = 1 := by
      have h := M.2
      rw [Matrix.det_fin_two] at h
      exact h
    have hP_q : q P = q (MvPolynomial.X 0) := by
      have h := congrArg (fun X => X.1 0 0) hM
      change q (M.1 0 0) = MbarMat 0 0 at h
      simpa [MbarMat, P] using h
    have hR_q : q R = -q (MvPolynomial.X 1) := by
      have h := congrArg (fun X => X.1 1 0) hM
      change q (M.1 1 0) = MbarMat 1 0 at h
      simpa [MbarMat, R] using h
    have heval_J : ∀ h ∈ J, ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
        MvPolynomial.eval ![x, y] h = 0 := by
      intro h hh x y hxy
      rw [Ideal.mem_span_singleton] at hh
      rcases hh with ⟨g, rfl⟩
      simp [f, hxy]
    have hP_circle : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → MvPolynomial.eval ![x, y] P = x := by
      intro x y hxy
      have hmem : P - MvPolynomial.X 0 ∈ J :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, hP_q, sub_self])
      have h0 := heval_J _ hmem x y hxy
      simpa [sub_eq_zero] using h0
    have hR_circle : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → MvPolynomial.eval ![x, y] R = -y := by
      intro x y hxy
      have hmem : R + MvPolynomial.X 1 ∈ J :=
        Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_add, hR_q, neg_add_cancel])
      have h0 := heval_J _ hmem x y hxy
      simpa [add_eq_zero_iff_eq_neg] using h0
    refine no_circle_map P R ?_ hP_circle hR_circle
    intro x y
    by_contra! hboth
    have hev := congrArg (MvPolynomial.eval ![x, y]) hdet
    simp only [map_sub, map_mul, map_one, hboth.1, hboth.2, zero_mul, mul_zero, sub_self] at hev
    norm_num at hev
