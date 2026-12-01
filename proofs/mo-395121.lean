import OMAStatements.S_mo_395121

open Matrix Filter
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

private lemma continuous_entry_mat {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    Continuous (fun M : Matrix ι ι ℝ => M a b) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun M => M a b
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Matrix ι ι ℝ →ₗ[ℝ] ℝ)

private lemma continuous_det_mat {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (fun M : Matrix ι ι ℝ => M.det) := by
  have he : ∀ a b : ι, Continuous (fun M : Matrix ι ι ℝ => M a b) := continuous_entry_mat
  simp_rw [Matrix.det_apply']
  exact continuous_finsetSum _ fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => he (σ i) i)

private lemma continuous_vec_mat {n : ℕ} :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.vec) :=
  continuous_pi fun ⟨j, i⟩ => by
    simpa [Matrix.vec] using continuous_entry_mat i j

private lemma continuous_unvec_mat {n : ℕ} :
    Continuous (fun v : Fin n × Fin n → ℝ => (fun i j => v (j, i) : Matrix (Fin n) (Fin n) ℝ)) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun v i j => v (j, i)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (Fin n × Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)

private lemma continuous_kronecker_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => A ⊗ₖ X) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun X => A ⊗ₖ X
       map_add' := fun X Y => by ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]; ring
       map_smul' := fun r X => by ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerMap_apply]; ring } :
      Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)

theorem OMA.solution : type_of% @OMA.S_mo_395121.main := by
  intro m n A hA d i j
  dsimp only
  set E : Matrix (Fin m) (Fin n) ℝ := Matrix.single i j (1 : ℝ)
  set B : OMA.S_mo_395121.Mat n := (OMA.S_mo_395121.gram A)⁻¹
  set S : OMA.S_mo_395121.Mat n := OMA.S_mo_395121.root A
  set G : OMA.S_mo_395121.Mat n := -(B * (Eᵀ * A + Aᵀ * E) * B)
  set H : OMA.S_mo_395121.Mat n := OMA.S_mo_395121.solve S G
  set D : OMA.S_mo_395121.Mat n := Matrix.diagonal d
  by_cases hn0 : n = 0
  · subst hn0
    have hf : (fun t : ℝ => OMA.S_mo_395121.root (A + t • E) * D *
        OMA.S_mo_395121.root (A + t • E)) = fun _ => 0 :=
      funext fun _ => Subsingleton.elim _ _
    have h0 : H * D * S + S * D * H = 0 := Subsingleton.elim _ _
    rw [hf, h0]
    exact hasDerivAt_const 0 0
  have : NeZero n := ⟨hn0⟩
  let gfn : ℝ → OMA.S_mo_395121.Mat n := fun t => OMA.S_mo_395121.gram (A + t • E)
  let bfn : ℝ → OMA.S_mo_395121.Mat n := fun t => (gfn t)⁻¹
  let xfn : ℝ → OMA.S_mo_395121.Mat n := fun t => OMA.S_mo_395121.root (A + t • E)
  have hgfn_eq : gfn = fun t : ℝ =>
      OMA.S_mo_395121.gram A + t • (Eᵀ * A + Aᵀ * E) + (t ^ 2) • (Eᵀ * E) := by
    ext t a b
    simp only [gfn, OMA.S_mo_395121.gram, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hgfn_deriv : HasDerivAt gfn (Eᵀ * A + Aᵀ * E) 0 := by
    rw [hgfn_eq]
    have h0 := hasDerivAt_const (0 : ℝ) (OMA.S_mo_395121.gram A)
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (Eᵀ * A + Aᵀ * E)
    have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).smul_const (Eᵀ * E)
    exact ((h0.add h1).add h2).congr_deriv (by simp)
  have hunit_gram : IsUnit (OMA.S_mo_395121.gram A) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hA)
  let uA : (OMA.S_mo_395121.Mat n)ˣ := hunit_gram.unit
  have huA_val : (uA : OMA.S_mo_395121.Mat n) = OMA.S_mo_395121.gram A := rfl
  have huA_inv : ((uA⁻¹ : (OMA.S_mo_395121.Mat n)ˣ) : OMA.S_mo_395121.Mat n) = B := by
    change ((uA⁻¹ : (OMA.S_mo_395121.Mat n)ˣ) : OMA.S_mo_395121.Mat n) = (OMA.S_mo_395121.gram A)⁻¹
    rw [Matrix.nonsing_inv_eq_ringInverse, ← huA_val, Ring.inverse_unit]
  have hbfn_deriv : HasDerivAt bfn G 0 := by
    have hg0 : gfn 0 = OMA.S_mo_395121.gram A := by simp [gfn]
    have hring : HasFDerivAt (Ring.inverse : OMA.S_mo_395121.Mat n → OMA.S_mo_395121.Mat n)
        (-(ContinuousLinearMap.mulLeftRight ℝ (OMA.S_mo_395121.Mat n)
          ((uA⁻¹ : (OMA.S_mo_395121.Mat n)ˣ) : OMA.S_mo_395121.Mat n)
          ((uA⁻¹ : (OMA.S_mo_395121.Mat n)ˣ) : OMA.S_mo_395121.Mat n))) (gfn 0) :=
      hg0.symm ▸ hasFDerivAt_ringInverse uA
    have hcomp := hring.comp_hasDerivAt 0 hgfn_deriv
    have hfn : Ring.inverse ∘ gfn = bfn := funext fun t => by
      simp only [Function.comp_apply, bfn, Matrix.nonsing_inv_eq_ringInverse]
    rw [hfn] at hcomp
    simpa [huA_inv, G] using hcomp
  have hbfn_cont : ContinuousAt bfn 0 := hbfn_deriv.continuousAt
  have hbfn_psd : ∀ t : ℝ, (bfn t).PosSemidef := fun t => by
    have hg_psd : (gfn t).PosSemidef := by
      simpa [gfn, OMA.S_mo_395121.gram] using
        Matrix.posSemidef_conjTranspose_mul_self (A + t • E)
    exact hg_psd.inv
  have hbfn_nonneg : ∀ t : ℝ, 0 ≤ bfn t := fun t => Matrix.nonneg_iff_posSemidef.2 (hbfn_psd t)
  have hbfn_sa : ∀ t : ℝ, IsSelfAdjoint (bfn t) := fun t =>
    Matrix.isHermitian_iff_isSelfAdjoint.1 (hbfn_psd t).isHermitian
  have hxfn_sq : ∀ t : ℝ, xfn t ^ 2 = bfn t := fun t => by
    simpa [xfn, OMA.S_mo_395121.root, bfn, gfn] using CFC.sq_sqrt (bfn t) (hbfn_nonneg t)
  have hxfn_cont : ContinuousAt xfn 0 := by
    have hb0 : bfn 0 = B := by simp [bfn, gfn, B]
    have hball : ∀ᶠ t in nhds (0 : ℝ), ‖bfn t‖ ≤ ‖B‖ + 1 := by
      have hbfn_t : Tendsto bfn (nhds (0 : ℝ)) (nhds B) := by
        simpa [hb0] using hbfn_cont.tendsto
      have hdist : ∀ᶠ t in nhds (0 : ℝ), dist (bfn t) B < 1 :=
        hbfn_t.eventually (Metric.ball_mem_nhds B one_pos)
      refine hdist.mono fun t ht => ?_
      have := norm_sub_norm_le (bfn t) B
      rw [dist_eq_norm] at ht
      linarith
    have hspec : ∀ᶠ t in nhds (0 : ℝ), spectrum ℝ (bfn t) ⊆ Set.Icc 0 (‖B‖ + 1) :=
      hball.mono fun t ht x hx => ⟨spectrum_nonneg_of_nonneg (hbfn_nonneg t) hx, by
        have hle := mem_closedBall_zero_iff.1 (spectrum.subset_closedBall_norm (bfn t) hx)
        exact le_trans (le_abs_self x) (hle.trans ht)⟩
    have hsa_ev : ∀ᶠ t in nhds (0 : ℝ), IsSelfAdjoint (bfn t) :=
      Eventually.of_forall hbfn_sa
    have hcfc_cont : ContinuousAt (fun t => cfc Real.sqrt (bfn t)) 0 :=
      ContinuousAt.cfc isCompact_Icc Real.sqrt hbfn_cont hspec hsa_ev
        Real.continuous_sqrt.continuousOn
    have hfun : (fun t => cfc Real.sqrt (bfn t)) = xfn := funext fun t => by
      let Y := cfc Real.sqrt (bfn t)
      have hY_nonneg : 0 ≤ Y := cfc_nonneg fun x _ => Real.sqrt_nonneg x
      have hY_sq : Y ^ 2 = bfn t := by
        have hsq : cfc (fun x => Real.sqrt x ^ 2) (bfn t) = cfc id (bfn t) :=
          cfc_congr fun x hx => Real.sq_sqrt (spectrum_nonneg_of_nonneg (hbfn_nonneg t) hx)
        calc
          Y ^ 2 = cfc (fun x => Real.sqrt x ^ 2) (bfn t) := by
            rw [sq, ← cfc_mul Real.sqrt Real.sqrt (bfn t)]
            congr 1; ext x; ring
          _ = cfc id (bfn t) := hsq
          _ = bfn t := cfc_id ℝ (bfn t)
      have hres : Y = xfn t := by
        have hsqrt := CFC.sqrt_sq Y hY_nonneg
        rw [hY_sq] at hsqrt
        exact hsqrt.symm
      exact hres
    rwa [hfun] at hcfc_cont
  have hB_posdef : B.PosDef := by
    have hB0 : bfn 0 = B := by simp [bfn, gfn, B]
    have hB_psd : B.PosSemidef := hB0 ▸ hbfn_psd 0
    refine (Matrix.PosSemidef.posDef_iff_det_ne_zero hB_psd).2 ?_
    simp [B, hA]
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg B)
  have hS_sq : S ^ 2 = B := by simpa [S, B, xfn, bfn, gfn] using hxfn_sq 0
  have hS_posdef : S.PosDef := by
    refine (Matrix.PosSemidef.posDef_iff_det_ne_zero hS_psd).2 ?_
    intro hdet
    have hBdet : B.det = 0 := by
      rw [← hS_sq, sq, Matrix.det_mul, hdet, mul_zero]
    exact hB_posdef.det_pos.ne' hBdet
  have hS_symm : Sᵀ = S := by
    have := hS_psd.isHermitian
    simpa [Matrix.IsHermitian] using this
  have hK_posdef : (OMA.S_mo_395121.kroneckerSum S).PosDef := by
    have hKherm : (OMA.S_mo_395121.kroneckerSum S).IsHermitian := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [OMA.S_mo_395121.kroneckerSum, Matrix.conjTranspose_apply, star_trivial,
        Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply]
      have hSac : S a c = S c a := by simpa using congrArg (fun M : OMA.S_mo_395121.Mat n => M c a) hS_symm
      have hSbe : S b e = S e b := by simpa using congrArg (fun M : OMA.S_mo_395121.Mat n => M e b) hS_symm
      by_cases h1 : a = c
      · subst h1
        by_cases h2 : b = e
        · subst h2; simp [add_comm]
        · simp [h2, Ne.symm h2, hSbe, mul_comm, add_comm]
      · by_cases h2 : b = e
        · subst h2; simp [h1, Ne.symm h1, hSac, mul_comm]
        · simp [h1, Ne.symm h1, h2, Ne.symm h2]
    refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨hKherm, fun v hv => ?_⟩
    have hdot : star v ⬝ᵥ (OMA.S_mo_395121.kroneckerSum S *ᵥ v) =
        (∑ r : Fin n, (fun c => v (r, c)) ⬝ᵥ (S *ᵥ (fun c => v (r, c)))) +
        (∑ c : Fin n, (fun r => v (r, c)) ⬝ᵥ (S *ᵥ (fun r => v (r, c)))) := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, OMA.S_mo_395121.kroneckerSum,
        Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.transpose_apply,
        Fintype.sum_prod_type, add_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        refine Finset.sum_congr rfl fun x _ => congrArg (v (r, x) * ·) ?_
        simp [ite_mul, zero_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun x _ => congrArg (v (x, c) * ·) ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        have hSkx : S k x = S x k := by
          simpa using congrArg (fun M : OMA.S_mo_395121.Mat n => M x k) hS_symm
        simp [mul_ite, mul_zero, ite_mul, zero_mul, hSkx]
    rw [hdot]
    have hVne : ∃ r₀ c₀ : Fin n, v (r₀, c₀) ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext ⟨r, c⟩
      exact h r c
    rcases hVne with ⟨r₀, c₀, hrc⟩
    have hvr₀ : (fun c => v (r₀, c)) ≠ 0 := fun h0 => hrc (congrFun h0 c₀)
    have h1_pos : 0 < ∑ r : Fin n, (fun c => v (r, c)) ⬝ᵥ (S *ᵥ (fun c => v (r, c))) :=
      Finset.sum_pos' (fun r _ => by simpa using hS_psd.dotProduct_mulVec_nonneg (fun c => v (r, c)))
        ⟨r₀, Finset.mem_univ r₀, by simpa using hS_posdef.dotProduct_mulVec_pos hvr₀⟩
    have h2_nonneg : 0 ≤ ∑ c : Fin n, (fun r => v (r, c)) ⬝ᵥ (S *ᵥ (fun r => v (r, c))) :=
      Finset.sum_nonneg fun c _ => by simpa using hS_psd.dotProduct_mulVec_nonneg (fun r => v (r, c))
    linarith
  have hK_det : (OMA.S_mo_395121.kroneckerSum S).det ≠ 0 := hK_posdef.det_pos.ne'
  let lfn : ℝ → Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
    fun t => (1 : OMA.S_mo_395121.Mat n) ⊗ₖ xfn t + Sᵀ ⊗ₖ (1 : OMA.S_mo_395121.Mat n)
  have hlfn_cont : ContinuousAt lfn 0 := by
    have h1 : ContinuousAt (fun t => (1 : OMA.S_mo_395121.Mat n) ⊗ₖ xfn t) 0 :=
      (continuous_kronecker_right (1 : OMA.S_mo_395121.Mat n)).continuousAt.comp hxfn_cont
    exact h1.add continuousAt_const
  have hlfn_zero : lfn 0 = OMA.S_mo_395121.kroneckerSum S := by
    simp [lfn, OMA.S_mo_395121.kroneckerSum, xfn, S]
  have hlfn_inv_cont : ContinuousAt (fun t => (lfn t)⁻¹) 0 := by
    have hunit : IsUnit (lfn 0) := (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (hlfn_zero ▸ hK_det))
    let uL : (Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ)ˣ := hunit.unit
    have hring := (hasFDerivAt_ringInverse (𝕜 := ℝ) uL).continuousAt
    have hcomp : ContinuousAt (fun t => Ring.inverse (lfn t)) 0 :=
      hring.comp_of_eq hlfn_cont rfl
    have heq : Ring.inverse ∘ lfn = fun t => (lfn t)⁻¹ := funext fun t => by
      simp only [Function.comp_apply, Matrix.nonsing_inv_eq_ringInverse]
    change ContinuousAt (Ring.inverse ∘ lfn) 0 at hcomp
    rwa [heq] at hcomp
  have hlfn_vec : ∀ (t : ℝ) (Y : OMA.S_mo_395121.Mat n),
      lfn t *ᵥ Y.vec = (xfn t * Y + Y * S).vec := by
    intro t Y
    ext ⟨b, a⟩
    simp only [lfn, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.transpose_apply, Matrix.vec, Matrix.mul_apply,
      Fintype.sum_prod_type]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [mul_comm]
  have hlfn_det_ev : ∀ᶠ t in nhds (0 : ℝ), (lfn t).det ≠ 0 := by
    have hdet_cont : ContinuousAt (fun t => (lfn t).det) 0 :=
      continuous_det_mat.continuousAt.comp hlfn_cont
    exact hdet_cont.eventually_ne (hlfn_zero ▸ hK_det)
  have hslope_eq : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      (slope xfn 0 t).vec = (lfn t)⁻¹ *ᵥ (slope bfn 0 t).vec := by
    filter_upwards [hlfn_det_ev.filter_mono nhdsWithin_le_nhds] with t hdet
    have hdiff : xfn t * (xfn t - S) + (xfn t - S) * S = bfn t - B := by
      have hx2 : xfn t * xfn t = bfn t := by simpa [sq] using hxfn_sq t
      have hS2 : S * S = B := by simpa [sq] using hS_sq
      rw [Matrix.mul_sub, Matrix.sub_mul, hx2, hS2]
      abel
    have hmul : lfn t *ᵥ (xfn t - S).vec = (bfn t - B).vec := by
      rw [hlfn_vec t (xfn t - S), hdiff]
    have hinv : (xfn t - S).vec = (lfn t)⁻¹ *ᵥ (bfn t - B).vec := by
      calc
        (xfn t - S).vec = (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) *ᵥ (xfn t - S).vec := by
          simp
        _ = ((lfn t)⁻¹ * lfn t) *ᵥ (xfn t - S).vec := by
          rw [Matrix.nonsing_inv_mul _ (Ne.isUnit hdet)]
        _ = (lfn t)⁻¹ *ᵥ (lfn t *ᵥ (xfn t - S).vec) := by
          rw [Matrix.mulVec_mulVec]
        _ = (lfn t)⁻¹ *ᵥ (bfn t - B).vec := by rw [hmul]
    have hS0 : xfn 0 = S := by simp [xfn, S]
    have hB0 : bfn 0 = B := by simp [bfn, gfn, B]
    simp only [slope_def_module, sub_zero, hS0, hB0]
    have hvec_smul : ∀ (r : ℝ) (M : OMA.S_mo_395121.Mat n), (r • M).vec = r • M.vec := fun r M => by
      ext ⟨a, b⟩; rfl
    rw [hvec_smul, hinv, hvec_smul, Matrix.mulVec_smul]
  have hvec_tendsto : Tendsto (fun t => (slope xfn 0 t).vec) (nhdsWithin (0 : ℝ) {0}ᶜ)
      (nhds H.vec) := by
    have hbfn_slope : Tendsto (slope bfn 0) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds G) :=
      hasDerivAt_iff_tendsto_slope.1 hbfn_deriv
    have hbvec : Tendsto (fun t => (slope bfn 0 t).vec) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds G.vec) :=
      continuous_vec_mat.continuousAt.tendsto.comp hbfn_slope
    have hlinv : Tendsto (fun t => (lfn t)⁻¹) (nhdsWithin (0 : ℝ) {0}ᶜ)
        (nhds (OMA.S_mo_395121.kroneckerSum S)⁻¹) :=
      hlfn_zero ▸ hlfn_inv_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun t => (lfn t)⁻¹ *ᵥ (slope bfn 0 t).vec)
        (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds ((OMA.S_mo_395121.kroneckerSum S)⁻¹ *ᵥ G.vec)) := by
      refine tendsto_pi_nhds.2 fun r => ?_
      simp only [Matrix.mulVec, dotProduct]
      refine tendsto_finsetSum _ fun c _ => ?_
      exact ((continuous_entry_mat r c).continuousAt.tendsto.comp hlinv).mul
        ((continuous_apply c).continuousAt.tendsto.comp hbvec)
    have hHvec : (OMA.S_mo_395121.kroneckerSum S)⁻¹ *ᵥ G.vec = H.vec := by
      ext ⟨b, a⟩
      simp [H, OMA.S_mo_395121.solve, Matrix.vec]
    rw [hHvec] at hprod
    exact hprod.congr' (hslope_eq.mono fun t ht => ht.symm)
  have hx_tendsto : Tendsto (slope xfn 0) (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds H) := by
    have h := continuous_unvec_mat.continuousAt.tendsto.comp hvec_tendsto
    have hfun : (fun v : Fin n × Fin n → ℝ => (fun i j => v (j, i) : OMA.S_mo_395121.Mat n)) ∘
        (fun t => (slope xfn 0 t).vec) = slope xfn 0 := rfl
    change Tendsto ((fun v : Fin n × Fin n → ℝ => (fun i j => v (j, i) : OMA.S_mo_395121.Mat n)) ∘
        (fun t => (slope xfn 0 t).vec)) (nhdsWithin (0 : ℝ) {0}ᶜ)
        (nhds ((fun v : Fin n × Fin n → ℝ => (fun i j => v (j, i) : OMA.S_mo_395121.Mat n)) H.vec))
      at h
    rw [hfun] at h
    exact h
  have hxfn_deriv : HasDerivAt xfn H 0 := hasDerivAt_iff_tendsto_slope.2 hx_tendsto
  have hxfn0 : xfn 0 = S := by simp [xfn, S]
  have hres := (hxfn_deriv.mul_const D).mul hxfn_deriv
  rwa [hxfn0] at hres
