import OMAStatements.S_mo_240046

open scoped ContDiff Interval Topology
open MeasureTheory Metric Set Filter

namespace Solution_mo_240046

section SmoothIntegral

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]

lemma hasFDerivAt_intervalIntegral_01
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : H × ℝ → E} (hF : ContDiff ℝ ∞ F) (x₀ : H) :
    HasFDerivAt (fun x : H => ∫ s in (0 : ℝ)..1, F (x, s))
      (∫ s in (0 : ℝ)..1, (fderiv ℝ F (x₀, s)).comp (ContinuousLinearMap.inl ℝ H ℝ)) x₀ := by
  let F' : H → ℝ → H →L[ℝ] E := fun x s =>
    (fderiv ℝ F (x, s)).comp (ContinuousLinearMap.inl ℝ H ℝ)
  have hF'_cont : Continuous (Function.uncurry F') := by
    have hfd : Continuous (fderiv ℝ F) :=
      (ContDiff.fderiv_right (m := ∞) hF (by simp)).continuous
    exact ((ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip
      (ContinuousLinearMap.inl ℝ H ℝ)).continuous.comp hfd
  have hc : IsCompact (closedBall x₀ 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (f := Function.uncurry F') hF'_cont.continuousOn
  have hdiff : ∀ t ∈ Ι (0 : ℝ) 1, ∀ x ∈ ball x₀ 1,
      HasFDerivAt (fun y => F (y, t)) (F' x t) x := by
    intro t _ x _
    have hd : HasFDerivAt F (fderiv ℝ F (x, t)) (x, t) :=
      (hF.differentiable (by simp) (x, t)).hasFDerivAt
    exact hd.comp x (hasFDerivAt_id x |>.prodMk (hasFDerivAt_const t x))
  have hbound : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 → ∀ x ∈ ball x₀ 1, ‖F' x t‖ ≤ C := by
    refine ae_of_all _ fun t ht x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hC (x, t) ⟨ball_subset_closedBall hx, ⟨ht.1.le, ht.2⟩⟩
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (ball_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ hbound intervalIntegrable_const
    (ae_of_all _ hdiff)
  · refine Eventually.of_forall fun x => ?_
    exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

lemma contDiff_nat_intervalIntegral_01 (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {F : H × ℝ → E}, ContDiff ℝ ∞ F →
      ContDiff ℝ n (fun x : H => ∫ s in (0 : ℝ)..1, F (x, s)) := by
  induction n with
  | zero =>
    intro E _ _ _ F hF
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (hasFDerivAt_intervalIntegral_01 hF x).continuousAt
  | succ n ih =>
    intro E _ _ _ F hF
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_intervalIntegral_01 hF x).differentiableAt,
      fun h => (WithTop.coe_ne_top h).elim, ?_⟩
    have hfd_eq : fderiv ℝ (fun x : H => ∫ s in (0 : ℝ)..1, F (x, s)) =
        fun x : H => ∫ s in (0 : ℝ)..1,
          (fderiv ℝ F (x, s)).comp (ContinuousLinearMap.inl ℝ H ℝ) := by
      funext x
      exact (hasFDerivAt_intervalIntegral_01 hF x).fderiv
    rw [hfd_eq]
    have hF' : ContDiff ℝ ∞ (fun p : H × ℝ =>
        (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ H ℝ)) := by
      have hfd : ContDiff ℝ ∞ (fderiv ℝ F) := ContDiff.fderiv_right hF (by simp)
      exact ((ContinuousLinearMap.compL ℝ H (H × ℝ) E).flip
        (ContinuousLinearMap.inl ℝ H ℝ)).contDiff.comp hfd
    exact ih hF'

lemma contDiff_intervalIntegral_01
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : H × ℝ → E} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x : H => ∫ s in (0 : ℝ)..1, F (x, s)) :=
  contDiff_infty.mpr fun n => contDiff_nat_intervalIntegral_01 n hF

lemma intervalIntegral_eq_01 {g : ℝ → ℝ} (a b : ℝ) :
    (∫ t in a..b, g t) = (b - a) * ∫ s in (0 : ℝ)..1, g (a + (b - a) * s) := by
  have h := intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) g (b - a) a
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, smul_eq_mul] at h
  exact h.symm

lemma contDiff_intervalIntegral_const_left {F : H × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (a : ℝ) {b : H → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun x : H => ∫ t in a..(b x), F (x, t)) := by
  have heq : (fun x : H => ∫ t in a..(b x), F (x, t)) =
      fun x : H => (b x - a) * ∫ s in (0 : ℝ)..1, F (x, a + (b x - a) * s) := by
    ext x
    exact intervalIntegral_eq_01 a (b x)
  rw [heq]
  have hcomp : ContDiff ℝ ∞ (fun p : H × ℝ => F (p.1, a + (b p.1 - a) * p.2)) :=
    hF.comp ((contDiff_fst : ContDiff ℝ ∞ fun p : H × ℝ => p.1).prodMk
      (contDiff_const.add ((hb.comp contDiff_fst |>.sub contDiff_const).mul contDiff_snd)))
  exact (hb.sub contDiff_const).mul (contDiff_intervalIntegral_01 hcomp)

end SmoothIntegral

section PartialHelpers

open OMA.S_mo_240046

lemma hasDerivAt_update (x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
  have hfun : (fun t : ℝ => Function.update x i t) =
      fun t : ℝ => x + (t - x i) • Pi.single i (1 : ℝ) := by
    ext t k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk]
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ => t - x i) 1 (x i) := (hasDerivAt_id (x i)).sub_const (x i)
  simpa using (hd1.smul_const (Pi.single i (1 : ℝ))).const_add x

lemma hasDerivAt_comp_update {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin 3 → ℝ) → E} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => f (Function.update x i t)) (fderiv ℝ f x (Pi.single i 1)) (x i) := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (x i) (hasDerivAt_update x i)

lemma pd_eq_of_hasDerivAt {u : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (i j : Fin 3) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ => u (Function.update x i t) j) d (x i)) :
    pd i j u x = d := by
  have hproj : HasDerivAt (fun t : ℝ => u (Function.update x i t) j)
      (fderiv ℝ u x (Pi.single i 1) j) (x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp_hasDerivAt
      (x i) (hasDerivAt_comp_update hu i)
  exact hproj.unique hd

lemma scalar_fderiv_single_eq_of_hasDerivAt {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ => f (Function.update x i t)) d (x i)) :
    fderiv ℝ f x (Pi.single i 1) = d :=
  (hasDerivAt_comp_update hf i).unique hd

lemma fieldCurl_sub {u v : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    fieldCurl (u - v) x = fieldCurl u x - fieldCurl v x := by
  ext k
  have hpd : ∀ i j, pd i j (u - v) x = pd i j u x - pd i j v x := fun i j => by
    simp [pd, fderiv_sub hu hv]
  fin_cases k <;> simp [fieldCurl, hpd] <;> ring

noncomputable def rowPd (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun c => pd r c u y

lemma pd_symm {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (i j k : Fin 3) (x : Fin 3 → ℝ) :
    pd i k (rowPd u j) x = pd j k (rowPd u i) x := by
  have hd_u : Differentiable ℝ (fderiv ℝ u) :=
    (ContDiff.fderiv_right (m := ∞) hu (by simp)).differentiable (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ u x :=
    hu.contDiffAt.isSymmSndFDerivAt (by simp; norm_cast)
  have hcomp : ∀ a b : Fin 3,
      pd a k (rowPd u b) x = fderiv ℝ (fderiv ℝ u) x (Pi.single a 1) (Pi.single b 1) k := by
    intro a b
    let L : ((Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
      ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (Pi.single b 1)
    have hfun : rowPd u b = fun y => L (fderiv ℝ u y) := rfl
    rw [hfun]
    simp only [pd]
    change (fderiv ℝ (⇑L ∘ fderiv ℝ u) x) (Pi.single a 1) k = _
    rw [(L.hasFDerivAt.comp x (hd_u x).hasFDerivAt).fderiv]
    rfl
  rw [hcomp i j, hcomp j i, hsymm (Pi.single i 1) (Pi.single j 1)]

lemma pd_scalar_symm {ψ : (Fin 3 → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (i j : Fin 3) (x : Fin 3 → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single j 1)) x (Pi.single i 1) =
      fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single i 1)) x (Pi.single j 1) := by
  have hd : Differentiable ℝ (fderiv ℝ ψ) :=
    (ContDiff.fderiv_right (m := ∞) hψ (by simp)).differentiable (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ ψ x :=
    hψ.contDiffAt.isSymmSndFDerivAt (by simp; norm_cast)
  have hcomp : ∀ a b : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single b 1)) x (Pi.single a 1) =
        fderiv ℝ (fderiv ℝ ψ) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    let L : ((Fin 3 → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single b 1)
    have hfun : (fun y => fderiv ℝ ψ y (Pi.single b 1)) = fun y => L (fderiv ℝ ψ y) := rfl
    rw [hfun]
    change (fderiv ℝ (⇑L ∘ fderiv ℝ ψ) x) (Pi.single a 1) = _
    rw [(L.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv]
    rfl
  rw [hcomp i j, hcomp j i, hsymm (Pi.single i 1) (Pi.single j 1)]

lemma contDiff_pd {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (i j : Fin 3) :
    ContDiff ℝ ∞ (pd i j u) := by
  have hfd : ContDiff ℝ ∞ (fun x => fderiv ℝ u x (Pi.single i 1)) :=
    (ContDiff.fderiv_right hu (by simp)).clm_apply contDiff_const
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp hfd

lemma contDiff_fieldCurl {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fieldCurl u) := by
  rw [contDiff_pi]
  intro k
  fin_cases k
  · simpa [fieldCurl] using (contDiff_pd hu 1 2).sub (contDiff_pd hu 2 1)
  · simpa [fieldCurl] using (contDiff_pd hu 2 0).sub (contDiff_pd hu 0 2)
  · simpa [fieldCurl] using (contDiff_pd hu 0 1).sub (contDiff_pd hu 1 0)

lemma hasCompactSupport_fieldCurl {u : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hsupp : HasCompactSupport u) : HasCompactSupport (fieldCurl u) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx => ?_
  by_contra hnot
  have hzero : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfd : fderiv ℝ u x = 0 := by rw [hzero.fderiv_eq]; simp
  have hcurl : fieldCurl u x = 0 := by
    ext k; fin_cases k <;> simp [fieldCurl, pd, hfd]
  exact hx hcurl

lemma div_fieldCurl_eq_zero {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : Fin 3 → ℝ) :
    pd 0 0 (fieldCurl u) x + pd 1 1 (fieldCurl u) x + pd 2 2 (fieldCurl u) x = 0 := by
  have hdiff_row : ∀ r : Fin 3, DifferentiableAt ℝ (rowPd u r) x := fun r =>
    differentiableAt_pi.mpr fun m => (contDiff_pd hu r m).differentiable (by simp) x
  have hd_curl : DifferentiableAt ℝ (fieldCurl u) x :=
    (contDiff_fieldCurl hu).differentiable (by simp) x
  have hproj : ∀ r c i : Fin 3,
      HasDerivAt (fun t => pd r c u (Function.update x i t))
        (pd i c (rowPd u r) x) (x i) := fun r c i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) c).hasFDerivAt.comp_hasDerivAt
      (x i) (hasDerivAt_comp_update (hdiff_row r) i)
  have h00 : pd 0 0 (fieldCurl u) x = pd 0 2 (rowPd u 1) x - pd 0 1 (rowPd u 2) x := by
    refine pd_eq_of_hasDerivAt hd_curl 0 0 ?_
    simpa [fieldCurl, Pi.sub_def] using (hproj 1 2 0).sub (hproj 2 1 0)
  have h11 : pd 1 1 (fieldCurl u) x = pd 1 0 (rowPd u 2) x - pd 1 2 (rowPd u 0) x := by
    refine pd_eq_of_hasDerivAt hd_curl 1 1 ?_
    simpa [fieldCurl, Pi.sub_def] using (hproj 2 0 1).sub (hproj 0 2 1)
  have h22 : pd 2 2 (fieldCurl u) x = pd 2 1 (rowPd u 0) x - pd 2 0 (rowPd u 1) x := by
    refine pd_eq_of_hasDerivAt hd_curl 2 2 ?_
    simpa [fieldCurl, Pi.sub_def] using (hproj 0 1 2).sub (hproj 1 0 2)
  rw [h00, h11, h22, pd_symm hu 0 1 2 x, pd_symm hu 0 2 1 x, pd_symm hu 1 2 0 x]
  ring

end PartialHelpers

section PoincareCurl

open OMA.S_mo_240046

lemma contDiff_vec3_eval {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f₀ f₁ f₂ : H → ℝ} (h0 : ContDiff ℝ ∞ f₀) (h1 : ContDiff ℝ ∞ f₁) (h2 : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ (fun p : H => ![f₀ p, f₁ p, f₂ p]) := by
  rw [contDiff_pi]
  intro k
  fin_cases k
  · simpa using h0
  · simpa using h1
  · simpa using h2

lemma hasDerivAt_fst_uncurry {K : ℝ → ℝ → ℝ} (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (x y : ℝ) :
    HasDerivAt (fun t : ℝ => K t y) (fderiv ℝ (Function.uncurry K) (x, y) (1, 0)) x := by
  have hline : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x := by
    simpa using (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (hK.differentiable (by simp) (x, y)).hasFDerivAt.comp_hasDerivAt x hline

lemma hasDerivAt_integral_param {K : ℝ → ℝ → ℝ} (hK : ContDiff ℝ ∞ (Function.uncurry K))
    (a b x₀ : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ t in a..b, K x t)
      (∫ t in a..b, deriv (fun y => K y t) x₀) x₀ := by
  let K' : ℝ → ℝ → ℝ := fun x t => deriv (fun y => K y t) x
  have hK'_cont : Continuous (Function.uncurry K') := by
    have hfd : Continuous (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry K) p (1, 0)) :=
      ((ContDiff.fderiv_right (m := ∞) hK (by simp)).clm_apply contDiff_const).continuous
    have heq : Function.uncurry K' = fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry K) p (1, 0) := by
      ext ⟨x, t⟩
      exact (hasDerivAt_fst_uncurry hK x t).deriv
    rw [heq]
    exact hfd
  have hc : IsCompact (closedBall x₀ 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (f := Function.uncurry K') hK'_cont.continuousOn
  have hdiff : ∀ t ∈ Ι a b, ∀ x ∈ ball x₀ 1, HasDerivAt (fun y => K y t) (K' x t) x := by
    intro t _ x _
    have hd := hasDerivAt_fst_uncurry hK x t
    simpa [K', hd.deriv] using hd
  have hbound : ∀ᵐ t ∂volume, t ∈ Ι a b → ∀ x ∈ ball x₀ 1, ‖K' x t‖ ≤ C := by
    refine ae_of_all _ fun t ht x hx => ?_
    exact hC (x, t) ⟨ball_subset_closedBall hx, Set.uIoc_subset_uIcc ht⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds x₀ zero_lt_one) ?_ ?_ ?_ hbound intervalIntegrable_const
    (ae_of_all _ hdiff)).2
  · refine Eventually.of_forall fun x => ?_
    exact (hK.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hK.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hK'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

lemma u_hasDerivAt_coord {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (i j : Fin 3) (x : Fin 3 → ℝ) :
    HasDerivAt (fun t : ℝ => u (Function.update x i t) j) (pd i j u x) (x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp_hasDerivAt
    (x i) (hasDerivAt_comp_update (hu.differentiable (by simp) x) i)

lemma hu_comp_cd {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (j : Fin 3) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => u ![p.1.1, p.1.2, p.2] j) :=
  (contDiff_apply ℝ ℝ j).comp (hu.comp (contDiff_vec3_eval
    (contDiff_fst.comp contDiff_fst) (contDiff_snd.comp contDiff_fst) contDiff_snd))

noncomputable def g0 (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (M x y : ℝ) : ℝ :=
  ∫ t in (-M)..M, u ![x, y, t] 1

noncomputable def g1 (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (M x y : ℝ) : ℝ :=
  - ∫ t in (-M)..M, u ![x, y, t] 0

noncomputable def phi (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (M x y : ℝ) : ℝ :=
  ∫ s in (-M)..x, g0 u M s y

noncomputable def chi (M z : ℝ) : ℝ := Real.smoothTransition (z - M)

noncomputable def psi (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (M : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  chi M (x 2) * phi u M (x 0) (x 1)

noncomputable def gradPsi (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (M : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![fderiv ℝ (psi u M) x (Pi.single 0 1), fderiv ℝ (psi u M) x (Pi.single 1 1),
    fderiv ℝ (psi u M) x (Pi.single 2 1)]

noncomputable def vecV (u : (Fin 3 → ℝ) → Fin 3 → ℝ) (M : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![∫ t in (-M)..(x 2), u ![x 0, x 1, t] 1,
    - ∫ t in (-M)..(x 2), u ![x 0, x 1, t] 0, 0]

lemma g0_cd {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (M : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (g0 u M)) := by
  have heq : Function.uncurry (g0 u M) = fun p : ℝ × ℝ =>
      (M - (-M)) * ∫ s in (0 : ℝ)..1, u ![p.1, p.2, -M + (M - (-M)) * s] 1 := by
    ext ⟨x, y⟩; exact intervalIntegral_eq_01 (-M) M
  rw [heq]
  have hF : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
      u ![q.1.1, q.1.2, -M + (M - (-M)) * q.2] 1) :=
    (hu_comp_cd hu 1).comp ((contDiff_fst : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.1).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd)))
  exact contDiff_const.mul (contDiff_intervalIntegral_01 hF)

lemma g1_cd {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (M : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (g1 u M)) := by
  have heq : Function.uncurry (g1 u M) = fun p : ℝ × ℝ =>
      - ((M - (-M)) * ∫ s in (0 : ℝ)..1, u ![p.1, p.2, -M + (M - (-M)) * s] 0) := by
    ext ⟨x, y⟩
    dsimp only [g1, Function.uncurry_apply_pair]
    rw [intervalIntegral_eq_01 (-M) M]
  rw [heq]
  have hF : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ =>
      u ![q.1.1, q.1.2, -M + (M - (-M)) * q.2] 0) :=
    (hu_comp_cd hu 0).comp ((contDiff_fst : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.1).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd)))
  exact (contDiff_const.mul (contDiff_intervalIntegral_01 hF)).neg

lemma phi_cd {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (M : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (phi u M)) := by
  have hF : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => g0 u M q.2 q.1.2) :=
    (g0_cd hu M).comp ((contDiff_snd : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => q.2).prodMk
      (contDiff_snd.comp contDiff_fst))
  exact contDiff_intervalIntegral_const_left hF (-M) contDiff_fst

lemma psi_cd {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (M : ℝ) :
    ContDiff ℝ ∞ (psi u M) :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_apply ℝ ℝ 2).sub contDiff_const)).mul
    ((phi_cd hu M).comp ((contDiff_apply ℝ ℝ 0).prodMk (contDiff_apply ℝ ℝ 1)))

lemma gradPsi_cd {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (M : ℝ) :
    ContDiff ℝ ∞ (gradPsi u M) := by
  have hcomp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x => fderiv ℝ (psi u M) x (Pi.single i 1)) :=
    fun i => (ContDiff.fderiv_right (psi_cd hu M) (by simp)).clm_apply contDiff_const
  exact contDiff_vec3_eval (hcomp 0) (hcomp 1) (hcomp 2)

lemma vecV_cd {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (M : ℝ) :
    ContDiff ℝ ∞ (vecV u M) := by
  have hxy : ContDiff ℝ ∞ (fun q : (Fin 3 → ℝ) × ℝ => (q.1 0, q.1 1)) :=
    ((contDiff_apply ℝ ℝ 0).comp contDiff_fst).prodMk
      ((contDiff_apply ℝ ℝ 1).comp contDiff_fst)
  have hF1 : ContDiff ℝ ∞ (fun q : (Fin 3 → ℝ) × ℝ => u ![q.1 0, q.1 1, q.2] 1) :=
    (hu_comp_cd hu 1).comp (hxy.prodMk contDiff_snd)
  have hF0 : ContDiff ℝ ∞ (fun q : (Fin 3 → ℝ) × ℝ => u ![q.1 0, q.1 1, q.2] 0) :=
    (hu_comp_cd hu 0).comp (hxy.prodMk contDiff_snd)
  exact contDiff_vec3_eval
    (contDiff_intervalIntegral_const_left hF1 (-M) (contDiff_apply ℝ ℝ 2))
    (contDiff_intervalIntegral_const_left hF0 (-M) (contDiff_apply ℝ ℝ 2)).neg
    contDiff_const

lemma fieldCurl_vecV {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, pd 0 0 u x + pd 1 1 u x + pd 2 2 u x = 0)
    (M : ℝ) (hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0) :
    fieldCurl (vecV u M) = u := by
  ext x k
  have hv_diff : DifferentiableAt ℝ (vecV u M) x := (vecV_cd hu M).differentiable (by simp) x
  have hu_cont : ∀ (a b : ℝ) (j : Fin 3), Continuous (fun t => u ![a, b, t] j) := fun a b j =>
    (hu_comp_cd hu j).continuous.comp
      ((continuous_const : Continuous fun _ : ℝ => (a, b)).prodMk continuous_id)
  fin_cases k
  · have h12 : pd 1 2 (vecV u M) x = 0 := by
      refine pd_eq_of_hasDerivAt hv_diff 1 2 ?_
      simpa [vecV] using hasDerivAt_const (x 1) (0 : ℝ)
    have h21 : pd 2 1 (vecV u M) x = - u x 0 := by
      refine pd_eq_of_hasDerivAt hv_diff 2 1 ?_
      have hfun : (fun t : ℝ => vecV u M (Function.update x 2 t) 1) =
          fun t : ℝ => - ∫ s in (-M)..t, u ![x 0, x 1, s] 0 := by
        ext t; simp [vecV]
      rw [hfun]
      have hi := intervalIntegral.integral_hasDerivAt_right
        ((hu_cont (x 0) (x 1) 0).intervalIntegrable (-M) (x 2))
        ((hu_cont (x 0) (x 1) 0).stronglyMeasurableAtFilter _ _)
        (hu_cont (x 0) (x 1) 0).continuousAt
      have hvec : ![x 0, x 1, x 2] = x := by ext m; fin_cases m <;> rfl
      simpa [Pi.neg_def, hvec] using hi.neg
    simp [fieldCurl, h12, h21]
  · have h20 : pd 2 0 (vecV u M) x = u x 1 := by
      refine pd_eq_of_hasDerivAt hv_diff 2 0 ?_
      have hfun : (fun t : ℝ => vecV u M (Function.update x 2 t) 0) =
          fun t : ℝ => ∫ s in (-M)..t, u ![x 0, x 1, s] 1 := by
        ext t; simp [vecV]
      rw [hfun]
      have hi := intervalIntegral.integral_hasDerivAt_right
        ((hu_cont (x 0) (x 1) 1).intervalIntegrable (-M) (x 2))
        ((hu_cont (x 0) (x 1) 1).stronglyMeasurableAtFilter _ _)
        (hu_cont (x 0) (x 1) 1).continuousAt
      have hvec : ![x 0, x 1, x 2] = x := by ext m; fin_cases m <;> rfl
      simpa [hvec] using hi
    have h02 : pd 0 2 (vecV u M) x = 0 := by
      refine pd_eq_of_hasDerivAt hv_diff 0 2 ?_
      simpa [vecV] using hasDerivAt_const (x 0) (0 : ℝ)
    simp [fieldCurl, h20, h02]
  · have h01 : pd 0 1 (vecV u M) x = - ∫ t in (-M)..(x 2), pd 0 0 u ![x 0, x 1, t] := by
      refine pd_eq_of_hasDerivAt hv_diff 0 1 ?_
      have hfun : (fun s : ℝ => vecV u M (Function.update x 0 s) 1) =
          fun s : ℝ => - ∫ t in (-M)..(x 2), u ![s, x 1, t] 0 := by
        ext s; simp [vecV]
      rw [hfun]
      have hK : ContDiff ℝ ∞ (Function.uncurry fun s t : ℝ => u ![s, x 1, t] 0) :=
        (hu_comp_cd hu 0).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
      have hder := (hasDerivAt_integral_param hK (-M) (x 2) (x 0)).neg
      have heq_int : (∫ t in (-M)..(x 2), deriv (fun y => u ![y, x 1, t] 0) (x 0)) =
          ∫ t in (-M)..(x 2), pd 0 0 u ![x 0, x 1, t] := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        have hd0 := u_hasDerivAt_coord hu 0 0 ![x 0, x 1, t]
        have hupd : (fun y : ℝ => u (Function.update ![x 0, x 1, t] 0 y) 0) =
            fun y => u ![y, x 1, t] 0 := by
          ext y; congr 1; ext m; fin_cases m <;> simp
        rw [hupd] at hd0
        simpa using hd0.deriv
      rw [heq_int] at hder
      simpa [Pi.neg_def] using hder
    have h10 : pd 1 0 (vecV u M) x = ∫ t in (-M)..(x 2), pd 1 1 u ![x 0, x 1, t] := by
      refine pd_eq_of_hasDerivAt hv_diff 1 0 ?_
      have hfun : (fun s : ℝ => vecV u M (Function.update x 1 s) 0) =
          fun s : ℝ => ∫ t in (-M)..(x 2), u ![x 0, s, t] 1 := by
        ext s; simp [vecV]
      rw [hfun]
      have hK : ContDiff ℝ ∞ (Function.uncurry fun s t : ℝ => u ![x 0, s, t] 1) :=
        (hu_comp_cd hu 1).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
      have hder := hasDerivAt_integral_param hK (-M) (x 2) (x 1)
      have heq_int : (∫ t in (-M)..(x 2), deriv (fun y => u ![x 0, y, t] 1) (x 1)) =
          ∫ t in (-M)..(x 2), pd 1 1 u ![x 0, x 1, t] := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        have hd1 := u_hasDerivAt_coord hu 1 1 ![x 0, x 1, t]
        have hupd : (fun y : ℝ => u (Function.update ![x 0, x 1, t] 1 y) 1) =
            fun y => u ![x 0, y, t] 1 := by
          ext y; congr 1; ext m; fin_cases m <;> simp
        rw [hupd] at hd1
        simpa using hd1.deriv
      rwa [heq_int] at hder
    change pd 0 1 (vecV u M) x - pd 1 0 (vecV u M) x = u x 2
    rw [h01, h10]
    have hi0 : IntervalIntegrable (fun t => pd 0 0 u ![x 0, x 1, t]) volume (-M) (x 2) :=
      ((contDiff_pd hu 0 0).continuous.comp
        (contDiff_vec3_eval contDiff_const contDiff_const contDiff_id |>.continuous)).intervalIntegrable _ _
    have hi1 : IntervalIntegrable (fun t => pd 1 1 u ![x 0, x 1, t]) volume (-M) (x 2) :=
      ((contDiff_pd hu 1 1).continuous.comp
        (contDiff_vec3_eval contDiff_const contDiff_const contDiff_id |>.continuous)).intervalIntegrable _ _
    have hsub_int : (- ∫ t in (-M)..(x 2), pd 0 0 u ![x 0, x 1, t]) -
        (∫ t in (-M)..(x 2), pd 1 1 u ![x 0, x 1, t]) =
        ∫ t in (-M)..(x 2), (- pd 0 0 u ![x 0, x 1, t] - pd 1 1 u ![x 0, x 1, t]) := by
      calc
        (- ∫ t in (-M)..(x 2), pd 0 0 u ![x 0, x 1, t]) -
            (∫ t in (-M)..(x 2), pd 1 1 u ![x 0, x 1, t])
          = (∫ t in (-M)..(x 2), - pd 0 0 u ![x 0, x 1, t]) -
              (∫ t in (-M)..(x 2), pd 1 1 u ![x 0, x 1, t]) := by
            rw [← intervalIntegral.integral_neg]
        _ = ∫ t in (-M)..(x 2), (- pd 0 0 u ![x 0, x 1, t] - pd 1 1 u ![x 0, x 1, t]) :=
            (intervalIntegral.integral_sub hi0.neg hi1).symm
    rw [hsub_int]
    have hdiv_eq : (fun t : ℝ => - pd 0 0 u ![x 0, x 1, t] - pd 1 1 u ![x 0, x 1, t]) =
        fun t : ℝ => pd 2 2 u ![x 0, x 1, t] := by
      ext t; have := hdiv ![x 0, x 1, t]; linarith
    rw [hdiv_eq]
    have hftc : (∫ t in (-M)..(x 2), pd 2 2 u ![x 0, x 1, t]) =
        u ![x 0, x 1, x 2] 2 - u ![x 0, x 1, -M] 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t => u ![x 0, x 1, t] 2) (f' := fun t => pd 2 2 u ![x 0, x 1, t]) ?_ ?_
      · intro t _
        have hd2 := u_hasDerivAt_coord hu 2 2 ![x 0, x 1, t]
        have hupd : (fun y : ℝ => u (Function.update ![x 0, x 1, t] 2 y) 2) =
            fun y => u ![x 0, x 1, y] 2 := by
          ext y; congr 1; ext m; fin_cases m <;> simp
        rw [hupd] at hd2
        simpa using hd2
      · exact ((contDiff_pd hu 2 2).continuous.comp
          (contDiff_vec3_eval contDiff_const contDiff_const contDiff_id |>.continuous)).intervalIntegrable _ _
    have hm_zero : u ![x 0, x 1, -M] = 0 := hu_zero _ ⟨2, by simpa using le_abs_self M⟩
    have hvec : ![x 0, x 1, x 2] = x := by ext m; fin_cases m <;> rfl
    rw [hftc, hm_zero, Pi.zero_apply, sub_zero, hvec]

lemma fieldCurl_gradPsi {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (M : ℝ) :
    fieldCurl (gradPsi u M) = 0 := by
  ext x k
  have hψ := psi_cd hu M
  have hgd : DifferentiableAt ℝ (gradPsi u M) x := (gradPsi_cd hu M).differentiable (by simp) x
  have hpd_grad : ∀ i j : Fin 3,
      pd i j (gradPsi u M) x =
        fderiv ℝ (fun y => fderiv ℝ (psi u M) y (Pi.single j 1)) x (Pi.single i 1) := by
    intro i j
    refine pd_eq_of_hasDerivAt hgd i j ?_
    have hdiff_j : DifferentiableAt ℝ (fun y => fderiv ℝ (psi u M) y (Pi.single j 1)) x :=
      ((ContDiff.fderiv_right (m := ∞) hψ (by simp)).clm_apply contDiff_const).differentiable
        (by simp) x
    have hfun : (fun t : ℝ => gradPsi u M (Function.update x i t) j) =
        fun t : ℝ => fderiv ℝ (psi u M) (Function.update x i t) (Pi.single j 1) := by
      ext t; fin_cases j <;> rfl
    rw [hfun]
    exact hasDerivAt_comp_update hdiff_j i
  fin_cases k <;> simp [fieldCurl, hpd_grad, pd_scalar_symm hψ]

lemma g01_deriv_comm {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, pd 0 0 u x + pd 1 1 u x + pd 2 2 u x = 0)
    (M : ℝ) (hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0)
    (x y : ℝ) :
    deriv (fun z => g0 u M x z) y = deriv (fun s => g1 u M s y) x := by
  have hK0 : ContDiff ℝ ∞ (Function.uncurry fun z t : ℝ => u ![x, z, t] 1) :=
    (hu_comp_cd hu 1).comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hK1 : ContDiff ℝ ∞ (Function.uncurry fun s t : ℝ => u ![s, y, t] 0) :=
    (hu_comp_cd hu 0).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  have hd0 : deriv (fun z => g0 u M x z) y = ∫ t in (-M)..M, pd 1 1 u ![x, y, t] := by
    have h := (hasDerivAt_integral_param hK0 (-M) M y).deriv
    change deriv (fun z => g0 u M x z) y = _ at h
    rw [h]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hd := u_hasDerivAt_coord hu 1 1 ![x, y, t]
    have hupd : (fun z : ℝ => u (Function.update ![x, y, t] 1 z) 1) =
        fun z => u ![x, z, t] 1 := by
      ext z; congr 1; ext m; fin_cases m <;> simp
    rw [hupd] at hd
    simpa using hd.deriv
  have hd1 : deriv (fun s => g1 u M s y) x = - ∫ t in (-M)..M, pd 0 0 u ![x, y, t] := by
    have h := (hasDerivAt_integral_param hK1 (-M) M x).neg.deriv
    change deriv (fun s => g1 u M s y) x = _ at h
    rw [h]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hd := u_hasDerivAt_coord hu 0 0 ![x, y, t]
    have hupd : (fun s : ℝ => u (Function.update ![x, y, t] 0 s) 0) =
        fun s => u ![s, y, t] 0 := by
      ext s; congr 1; ext m; fin_cases m <;> simp
    rw [hupd] at hd
    simpa using hd.deriv
  rw [hd0, hd1]
  have hftc : (∫ t in (-M)..M, pd 2 2 u ![x, y, t]) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -M) (b := M)
      (f := fun t => u ![x, y, t] 2) (f' := fun t => pd 2 2 u ![x, y, t])
      (fun t _ => by
        have hd := u_hasDerivAt_coord hu 2 2 ![x, y, t]
        have hupd : (fun z : ℝ => u (Function.update ![x, y, t] 2 z) 2) =
            fun z => u ![x, y, z] 2 := by
          ext z; congr 1; ext m; fin_cases m <;> simp
        rw [hupd] at hd
        simpa using hd)
      (((contDiff_pd hu 2 2).continuous.comp
        (contDiff_vec3_eval contDiff_const contDiff_const contDiff_id |>.continuous)).intervalIntegrable _ _)
    have hM : u ![x, y, M] = 0 := hu_zero _ ⟨2, by simpa using le_abs_self M⟩
    have hmM : u ![x, y, -M] = 0 := hu_zero _ ⟨2, by simpa using le_abs_self M⟩
    rw [h, hM, hmM, Pi.zero_apply, sub_zero]
  have hi0 : IntervalIntegrable (fun t => pd 0 0 u ![x, y, t]) volume (-M) M :=
    ((contDiff_pd hu 0 0).continuous.comp
      (contDiff_vec3_eval contDiff_const contDiff_const contDiff_id |>.continuous)).intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun t => pd 1 1 u ![x, y, t]) volume (-M) M :=
    ((contDiff_pd hu 1 1).continuous.comp
      (contDiff_vec3_eval contDiff_const contDiff_const contDiff_id |>.continuous)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t => pd 2 2 u ![x, y, t]) volume (-M) M :=
    ((contDiff_pd hu 2 2).continuous.comp
      (contDiff_vec3_eval contDiff_const contDiff_const contDiff_id |>.continuous)).intervalIntegrable _ _
  have hsum : (∫ t in (-M)..M, pd 0 0 u ![x, y, t]) +
      (∫ t in (-M)..M, pd 1 1 u ![x, y, t]) +
      (∫ t in (-M)..M, pd 2 2 u ![x, y, t]) = 0 := by
    rw [← intervalIntegral.integral_add hi0 hi1, ← intervalIntegral.integral_add (hi0.add hi1) hi2]
    simp_rw [hdiv ![x, y, _], intervalIntegral.integral_zero]
  linarith

lemma g1_ftc {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (M : ℝ) (hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0)
    (x y : ℝ) :
    (∫ s in (-M)..x, deriv (fun t => g1 u M t y) s) = g1 u M x y := by
  have hg1 := g1_cd hu M
  have hcont : Continuous (fun s => deriv (fun t => g1 u M t y) s) := by
    have hfd : Continuous (fun p : ℝ × ℝ => fderiv ℝ (Function.uncurry (g1 u M)) p (1, 0)) :=
      ((ContDiff.fderiv_right (m := ∞) hg1 (by simp)).clm_apply contDiff_const).continuous
    have heq : (fun s => deriv (fun t => g1 u M t y) s) =
        fun s => fderiv ℝ (Function.uncurry (g1 u M)) (s, y) (1, 0) := by
      ext s; exact (hasDerivAt_fst_uncurry hg1 s y).deriv
    rw [heq]
    exact hfd.comp (continuous_id.prodMk continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -M) (b := x)
    (f := fun s => g1 u M s y) (f' := fun s => deriv (fun t => g1 u M t y) s)
    (fun s _ => by
      have hd := hasDerivAt_fst_uncurry hg1 s y
      simpa [hd.deriv] using hd)
    (hcont.intervalIntegrable (-M) x)
  have hmM : g1 u M (-M) y = 0 := by
    have hus : ∀ t : ℝ, u ![-M, y, t] = 0 := fun t =>
      hu_zero ![-M, y, t] ⟨0, by simpa using le_abs_self M⟩
    simp [g1, hus]
  rw [hftc, hmM, sub_zero]

lemma phi_x_deriv {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u) (M x y : ℝ) :
    HasDerivAt (fun s => phi u M s y) (g0 u M x y) x := by
  have hcont : Continuous (fun s => g0 u M s y) :=
    (g0_cd hu M).continuous.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (-M) x)
    (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

lemma phi_y_deriv {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, pd 0 0 u x + pd 1 1 u x + pd 2 2 u x = 0)
    (M : ℝ) (hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0)
    (x y : ℝ) :
    HasDerivAt (fun z => phi u M x z) (g1 u M x y) y := by
  have hK : ContDiff ℝ ∞ (Function.uncurry fun z s : ℝ => g0 u M s z) :=
    (g0_cd hu M).comp (contDiff_snd.prodMk contDiff_fst)
  have hder := hasDerivAt_integral_param hK (-M) x y
  have heq_int : (∫ s in (-M)..x, deriv (fun z => g0 u M s z) y) = g1 u M x y := by
    simp_rw [g01_deriv_comm hu hdiv M hu_zero]
    exact g1_ftc hu M hu_zero x y
  rwa [heq_int] at hder

lemma phi_zero_of_large {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, pd 0 0 u x + pd 1 1 u x + pd 2 2 u x = 0)
    (M : ℝ) (hM_pos : 0 < M)
    (hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0)
    (x y : ℝ) (hxy : M ≤ |x| ∨ M ≤ |y|) :
    phi u M x y = 0 := by
  have hg_zero : ∀ s z : ℝ, (M ≤ |s| ∨ M ≤ |z|) → g0 u M s z = 0 ∧ g1 u M s z = 0 := by
    intro s z hsz
    have hus : ∀ t : ℝ, u ![s, z, t] = 0 := fun t => by
      rcases hsz with hs | hz
      · exact hu_zero ![s, z, t] ⟨0, by simpa using hs⟩
      · exact hu_zero ![s, z, t] ⟨1, by simpa using hz⟩
    simp [g0, g1, hus]
  rcases hxy with hx | hy
  · rcases le_abs.mp hx with hx_pos | hx_neg
    · have hsplit : phi u M x y = ∫ s in (-M)..M, g0 u M s y := by
        have hcont : Continuous (fun s => g0 u M s y) :=
          (g0_cd hu M).continuous.comp (continuous_id.prodMk continuous_const)
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (μ := volume) (-M) M)
          (hcont.intervalIntegrable (μ := volume) M x)
        have h0 : (∫ s in M..x, g0 u M s y) = 0 := by
          rw [intervalIntegral.integral_of_le hx_pos]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
          exact (hg_zero s y (Or.inl (le_abs.mpr (Or.inl hs.1.le)))).1
        dsimp only [phi]
        rw [← hadd, h0, add_zero]
      rw [hsplit]
      have hconst : ∀ z : ℝ, (∫ s in (-M)..M, g0 u M s z) = ∫ s in (-M)..M, g0 u M s M := by
        intro z
        refine is_const_of_deriv_eq_zero (f := fun w => ∫ s in (-M)..M, g0 u M s w)
          (fun a => ?_) (fun a => ?_) z M
        · have hK : ContDiff ℝ ∞ (Function.uncurry fun a s : ℝ => g0 u M s a) :=
            (g0_cd hu M).comp (contDiff_snd.prodMk contDiff_fst)
          exact (hasDerivAt_integral_param hK (-M) M a).differentiableAt
        · have hK : ContDiff ℝ ∞ (Function.uncurry fun a s : ℝ => g0 u M s a) :=
            (g0_cd hu M).comp (contDiff_snd.prodMk contDiff_fst)
          rw [(hasDerivAt_integral_param hK (-M) M a).deriv]
          simp_rw [g01_deriv_comm hu hdiv M hu_zero]
          rw [g1_ftc hu M hu_zero M a, (hg_zero M a (Or.inl (le_abs_self M))).2]
      rw [hconst y, intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s _ => ?_
      exact (hg_zero s M (Or.inr (le_abs_self M))).1
    · have hx_le : x ≤ -M := by linarith
      dsimp only [phi]
      rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le hx_le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      exact (hg_zero s y (Or.inl (le_abs.mpr (Or.inr (by linarith [hs.2]))))).1
  · dsimp only [phi]
    rcases le_total (-M) x with hle | hle
    · rw [intervalIntegral.integral_of_le hle]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s _ => ?_
      exact (hg_zero s y (Or.inr hy)).1
    · rw [intervalIntegral.integral_symm, neg_eq_zero, intervalIntegral.integral_of_le hle]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s _ => ?_
      exact (hg_zero s y (Or.inr hy)).1

lemma w_zero_of_abs_x0_gt {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, pd 0 0 u x + pd 1 1 u x + pd 2 2 u x = 0)
    (M : ℝ) (hM_pos : 0 < M)
    (hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0)
    {x : Fin 3 → ℝ} (hx0 : M < |x 0|) :
    (vecV u M - gradPsi u M) x = 0 := by
  have hopen : {y : Fin 3 → ℝ | M < |y 0|} ∈ 𝓝 x :=
    (isOpen_lt continuous_const ((continuous_apply 0).abs)).mem_nhds hx0
  have hψ_ev : psi u M =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen] with y hy
    simp [psi, phi_zero_of_large hu hdiv M hM_pos hu_zero (y 0) (y 1) (Or.inl hy.le)]
  have hfd : fderiv ℝ (psi u M) x = 0 := by rw [hψ_ev.fderiv_eq]; simp
  have hv0 : vecV u M x = 0 := by
    have hus : ∀ t : ℝ, u ![x 0, x 1, t] = 0 := fun t => hu_zero _ ⟨0, by simpa using hx0.le⟩
    simp [vecV, hus]
  rw [Pi.sub_apply, hv0]
  simp [gradPsi, hfd]

lemma w_zero_of_abs_x1_gt {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, pd 0 0 u x + pd 1 1 u x + pd 2 2 u x = 0)
    (M : ℝ) (hM_pos : 0 < M)
    (hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0)
    {x : Fin 3 → ℝ} (hx1 : M < |x 1|) :
    (vecV u M - gradPsi u M) x = 0 := by
  have hopen : {y : Fin 3 → ℝ | M < |y 1|} ∈ 𝓝 x :=
    (isOpen_lt continuous_const ((continuous_apply 1).abs)).mem_nhds hx1
  have hψ_ev : psi u M =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen] with y hy
    simp [psi, phi_zero_of_large hu hdiv M hM_pos hu_zero (y 0) (y 1) (Or.inr hy.le)]
  have hfd : fderiv ℝ (psi u M) x = 0 := by rw [hψ_ev.fderiv_eq]; simp
  have hv0 : vecV u M x = 0 := by
    have hus : ∀ t : ℝ, u ![x 0, x 1, t] = 0 := fun t => hu_zero _ ⟨1, by simpa using hx1.le⟩
    simp [vecV, hus]
  rw [Pi.sub_apply, hv0]
  simp [gradPsi, hfd]

lemma gradPsi_of_x2_gt {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, pd 0 0 u x + pd 1 1 u x + pd 2 2 u x = 0)
    (M : ℝ) (hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0)
    {x : Fin 3 → ℝ} (hx2 : M + 1 < x 2) :
    gradPsi u M x = ![g0 u M (x 0) (x 1), g1 u M (x 0) (x 1), 0] := by
  have hopen : {y : Fin 3 → ℝ | M + 1 < y 2} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (continuous_apply 2)).mem_nhds hx2
  have hψ_ev : psi u M =ᶠ[𝓝 x] fun y => phi u M (y 0) (y 1) := by
    filter_upwards [hopen] with y hy
    have hχ1 : chi M (y 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [psi, hχ1]
  have hφ_diff : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => phi u M (y 0) (y 1)) x :=
    ((phi_cd hu M).comp ((contDiff_apply ℝ ℝ 0).prodMk (contDiff_apply ℝ ℝ 1))).differentiable
      (by simp) x
  have hfd_eq : fderiv ℝ (psi u M) x =
      fderiv ℝ (fun y : Fin 3 → ℝ => phi u M (y 0) (y 1)) x := hψ_ev.fderiv_eq
  have hg0_eq : fderiv ℝ (psi u M) x (Pi.single 0 1) = g0 u M (x 0) (x 1) := by
    rw [hfd_eq]
    refine scalar_fderiv_single_eq_of_hasDerivAt hφ_diff 0 ?_
    simpa using phi_x_deriv hu M (x 0) (x 1)
  have hg1_eq : fderiv ℝ (psi u M) x (Pi.single 1 1) = g1 u M (x 0) (x 1) := by
    rw [hfd_eq]
    refine scalar_fderiv_single_eq_of_hasDerivAt hφ_diff 1 ?_
    simpa using phi_y_deriv hu hdiv M hu_zero (x 0) (x 1)
  have hg2_eq : fderiv ℝ (psi u M) x (Pi.single 2 1) = 0 := by
    rw [hfd_eq]
    refine scalar_fderiv_single_eq_of_hasDerivAt hφ_diff 2 ?_
    simpa using hasDerivAt_const (x 2) (phi u M (x 0) (x 1))
  ext m
  fin_cases m <;> simp [gradPsi, hg0_eq, hg1_eq, hg2_eq]

lemma integral_u_tail_zero {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (M : ℝ) (hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0)
    (x0 x1 x2 : ℝ) (hx2 : M < x2) (j : Fin 3) :
    (∫ t in (-M)..x2, u ![x0, x1, t] j) = ∫ t in (-M)..M, u ![x0, x1, t] j := by
  have hcont : Continuous (fun t : ℝ => u ![x0, x1, t] j) :=
    (hu_comp_cd hu j).continuous.comp
      ((continuous_const : Continuous fun _ : ℝ => (x0, x1)).prodMk continuous_id)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-M) M)
    (hcont.intervalIntegrable (μ := volume) M x2)
  have h0 : (∫ t in M..x2, u ![x0, x1, t] j) = 0 := by
    rw [intervalIntegral.integral_of_le (le_of_lt hx2)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have hmt : M ≤ |t| := le_trans (le_of_lt ht.1) (le_abs_self t)
    have hux := hu_zero ![x0, x1, t] ⟨2, by simpa using hmt⟩
    exact congrFun hux j
  rw [← hadd, h0, add_zero]

lemma vecV_of_x2_gt {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (M : ℝ) (hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0)
    {x : Fin 3 → ℝ} (hx2 : M + 1 < x 2) :
    vecV u M x = ![g0 u M (x 0) (x 1), g1 u M (x 0) (x 1), 0] := by
  have hlt : M < x 2 := by linarith
  have h0 := integral_u_tail_zero hu M hu_zero (x 0) (x 1) (x 2) hlt 1
  have h1 := integral_u_tail_zero hu M hu_zero (x 0) (x 1) (x 2) hlt 0
  ext m
  fin_cases m
  · simp [vecV, g0, h0]
  · simp [vecV, g1, h1]
  · simp [vecV]

lemma w_zero_of_x2_gt {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : ContDiff ℝ ∞ u)
    (hdiv : ∀ x, pd 0 0 u x + pd 1 1 u x + pd 2 2 u x = 0)
    (M : ℝ) (hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0)
    {x : Fin 3 → ℝ} (hx2 : M + 1 < x 2) :
    (vecV u M - gradPsi u M) x = 0 := by
  rw [Pi.sub_apply, vecV_of_x2_gt hu M hu_zero hx2,
    gradPsi_of_x2_gt hu hdiv M hu_zero hx2, sub_self]

lemma w_zero_of_x2_lt {u : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (M : ℝ) (hM_pos : 0 < M)
    (hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0)
    {x : Fin 3 → ℝ} (hx2 : x 2 < -M) :
    (vecV u M - gradPsi u M) x = 0 := by
  have hopen : {y : Fin 3 → ℝ | y 2 < -M} ∈ 𝓝 x :=
    (isOpen_lt (continuous_apply 2) continuous_const).mem_nhds hx2
  have hψ_ev : psi u M =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen] with y hy
    have hχ0 : chi M (y 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [psi, hχ0]
  have hfd : fderiv ℝ (psi u M) x = 0 := by rw [hψ_ev.fderiv_eq]; simp
  have hv0 : vecV u M x = 0 := by
    have hv0_eq : (∫ t in (-M)..(x 2), u ![x 0, x 1, t] 1) = 0 := by
      rw [intervalIntegral.integral_symm, neg_eq_zero,
        intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have hmt : M ≤ |t| := le_trans (by linarith [ht.2]) (neg_le_abs t)
      have := hu_zero ![x 0, x 1, t] ⟨2, by simpa using hmt⟩
      simp [this]
    have hv1_eq : (∫ t in (-M)..(x 2), u ![x 0, x 1, t] 0) = 0 := by
      rw [intervalIntegral.integral_symm, neg_eq_zero,
        intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      have hmt : M ≤ |t| := le_trans (by linarith [ht.2]) (neg_le_abs t)
      have := hu_zero ![x 0, x 1, t] ⟨2, by simpa using hmt⟩
      simp [this]
    ext m; fin_cases m <;> simp [vecV, hv0_eq, hv1_eq]
  rw [Pi.sub_apply, hv0]
  simp [gradPsi, hfd]

theorem exists_curl_eq_of_div_zero {u : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hu : ContDiff ℝ ∞ u) (hsupp : HasCompactSupport u)
    (hdiv : ∀ x, pd 0 0 u x + pd 1 1 u x + pd 2 2 u x = 0) :
    ∃ w : (Fin 3 → ℝ) → Fin 3 → ℝ,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ fieldCurl w = u := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
  let M : ℝ := max 1 (R + 1)
  have hM1 : 1 ≤ M := le_max_left 1 (R + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hu_zero : ∀ x : Fin 3 → ℝ, (∃ i : Fin 3, M ≤ |x i|) → u x = 0 := by
    rintro x ⟨i, hi⟩
    by_contra hne
    have hball : x ∈ closedBall (0 : Fin 3 → ℝ) R := hR (subset_tsupport u hne)
    rw [mem_closedBall_zero_iff] at hball
    have hi_le : |x i| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    linarith [le_max_right (1 : ℝ) (R + 1)]
  let w : (Fin 3 → ℝ) → Fin 3 → ℝ := vecV u M - gradPsi u M
  have hw_cd : ContDiff ℝ ∞ w := (vecV_cd hu M).sub (gradPsi_cd hu M)
  have hcurl_w : fieldCurl w = u := by
    funext x
    have hv_diff : DifferentiableAt ℝ (vecV u M) x := (vecV_cd hu M).differentiable (by simp) x
    have hgd : DifferentiableAt ℝ (gradPsi u M) x := (gradPsi_cd hu M).differentiable (by simp) x
    change fieldCurl (vecV u M - gradPsi u M) x = u x
    rw [fieldCurl_sub hv_diff hgd, fieldCurl_vecV hu hdiv M hu_zero,
      fieldCurl_gradPsi hu M, Pi.zero_apply, sub_zero]
  have hw_supp : HasCompactSupport w := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 3 → ℝ) (M + 2))
      fun x hx => ?_
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    have hex : ∃ i : Fin 3, M + 2 < |x i| := by
      by_contra! hall
      have hle : ‖x‖ ≤ M + 2 := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
        simpa [Real.norm_eq_abs] using hall i
      linarith
    rcases hex with ⟨i, hi⟩
    have hw_zero : w x = 0 := by
      fin_cases i
      · have hi0 : M + 2 < |x 0| := hi
        exact w_zero_of_abs_x0_gt hu hdiv M hM_pos hu_zero (by linarith)
      · have hi1 : M + 2 < |x 1| := hi
        exact w_zero_of_abs_x1_gt hu hdiv M hM_pos hu_zero (by linarith)
      · have hi2 : M + 2 < |x 2| := hi
        rcases le_abs.mp hi2.le with hx_pos | hx_neg
        · exact w_zero_of_x2_gt hu hdiv M hu_zero (by linarith)
        · exact w_zero_of_x2_lt M hM_pos hu_zero (by linarith)
    exact hx hw_zero
  exact ⟨w, hw_cd, hw_supp, hcurl_w⟩

end PoincareCurl

end Solution_mo_240046

open OMA.S_mo_240046 in
theorem OMA.solution : type_of% @OMA.S_mo_240046.main := by
  ext u
  constructor
  · rintro ⟨hu, hsupp, hdiv⟩
    obtain ⟨w, hw_cd, hw_supp, hw_curl⟩ :=
      Solution_mo_240046.exists_curl_eq_of_div_zero hu hsupp hdiv
    exact ⟨w, ⟨hw_cd, hw_supp⟩, hw_curl⟩
  · rintro ⟨w, ⟨hw_cd, hw_supp⟩, rfl⟩
    exact ⟨Solution_mo_240046.contDiff_fieldCurl hw_cd,
      Solution_mo_240046.hasCompactSupport_fieldCurl hw_supp,
      Solution_mo_240046.div_fieldCurl_eq_zero hw_cd⟩
