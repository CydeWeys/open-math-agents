import OMAStatements.S_mo_420454

open MeasureTheory Set OMA.S_mo_420454

namespace OMA.P_mo_420454

/-! ### 1. Partial derivative calculus on `extRegion` -/

lemma isOpen_extRegion : IsOpen extRegion :=
  isOpen_lt continuous_const continuous_norm

lemma pderiv_add {F G : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (k : Fin 3) :
    pderiv k (fun y => F y + G y) x = pderiv k F x + pderiv k G x := by
  unfold pderiv
  rw [fderiv_fun_add hF hG, add_apply]

lemma pderiv_sub {F G : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (k : Fin 3) :
    pderiv k (fun y => F y - G y) x = pderiv k F x - pderiv k G x := by
  unfold pderiv
  rw [fderiv_fun_sub hF hG, sub_apply]

lemma pderiv_const_mul (c : ℝ) {F : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hF : DifferentiableAt ℝ F x) (k : Fin 3) :
    pderiv k (fun y => c * F y) x = c * pderiv k F x := by
  unfold pderiv
  rw [fderiv_const_mul hF, smul_apply, smul_eq_mul]

lemma pderiv_mul {F G : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (k : Fin 3) :
    pderiv k (fun y => F y * G y) x = pderiv k F x * G x + F x * pderiv k G x := by
  unfold pderiv
  rw [fderiv_fun_mul hF hG]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma pderiv_sum {ι : Type} (s : Finset ι) {F : ι → EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) x) (k : Fin 3) :
    pderiv k (fun y => ∑ a ∈ s, F a y) x = ∑ a ∈ s, pderiv k (F a) x := by
  unfold pderiv
  rw [fderiv_fun_sum hF, sum_apply]

lemma pderiv_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    pderiv k (fun _ => c) x = 0 := by
  unfold pderiv; simp

lemma pderiv_coord (i k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    pderiv k (fun y => y i) x = if i = k then 1 else 0 := by
  unfold pderiv
  have hL : (fun y : EuclideanSpace ℝ (Fin 3) => y i) = EuclideanSpace.proj (𝕜 := ℝ) i := rfl
  rw [hL, ContinuousLinearMap.fderiv]
  simp [EuclideanSpace.proj]

lemma contDiffOn_pderiv {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContDiffOn ℝ 2 F extRegion)
    (k : Fin 3) : ContDiffOn ℝ 1 (pderiv k F) extRegion := by
  intro x hx
  have hAt : ContDiffAt ℝ 2 F x := hF.contDiffAt (isOpen_extRegion.mem_nhds hx)
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ F) x := hAt.fderiv_right (by norm_num)
  have hev : ContDiffAt ℝ 1 (fun y => fderiv ℝ F y (EuclideanSpace.single k 1)) x :=
    hfd.clm_apply contDiffAt_const
  exact hev.contDiffWithinAt

lemma pderiv_comm {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : ContDiffOn ℝ 2 F extRegion)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ extRegion) (k l : Fin 3) :
    pderiv k (pderiv l F) x = pderiv l (pderiv k F) x := by
  have hAt : ContDiffAt ℝ 2 F x := hF.contDiffAt (isOpen_extRegion.mem_nhds hx)
  have hsym := hAt.isSymmSndFDerivAt (by simp)
  have hstep : ∀ a b : Fin 3, pderiv a (pderiv b F) x =
      fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    unfold pderiv
    have hdiff : DifferentiableAt ℝ (fderiv ℝ F) x :=
      (hAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have h1 := (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single b (1 : ℝ)) x)).fderiv
    rw [h1]
    simp
  rw [hstep k l, hstep l k]
  exact hsym.eq (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)

lemma hasDerivAt_comp_path {F : EuclideanSpace ℝ (Fin 3) → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {v : Fin 3 → ℝ} (hF : DifferentiableAt ℝ F (γ t))
    (hγ : ∀ k : Fin 3, HasDerivAt (fun s => γ s k) (v k) t) :
    HasDerivAt (fun s => F (γ s)) (∑ k : Fin 3, pderiv k F (γ t) * v k) t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hγ_pi : HasDerivAt (fun s => e (γ s)) v t :=
    hasDerivAt_pi.mpr hγ
  have hγ' : HasDerivAt γ (e.symm v) t := by
    have := e.symm.hasFDerivAt.comp_hasDerivAt t hγ_pi
    simpa [Function.comp_def] using this
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt t hγ'
  have hexp : e.symm v = ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    simp [e, Pi.single_apply]
  have hval : (fderiv ℝ F (γ t)) (e.symm v) = ∑ k : Fin 3, pderiv k F (γ t) * v k := by
    rw [hexp, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]; rfl
  rwa [hval] at hcomp

/-! ### 2. Inverse metric regularity and `O(r⁻¹)`, `O(r⁻²)` bounds -/

lemma norm_sphCoord {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) : ‖sphCoord r θ φ‖ = r := by
  rw [EuclideanSpace.norm_eq]
  simp only [sphCoord, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.norm_eq_abs, sq_abs]
  have hid : (r * Real.sin θ * Real.cos φ) ^ 2 + (r * Real.sin θ * Real.sin φ) ^ 2 +
      (r * Real.cos θ) ^ 2 = r ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq φ
    have h2 := Real.sin_sq_add_cos_sq θ
    linear_combination r ^ 2 * Real.sin θ ^ 2 * h1 + r ^ 2 * h2
  rw [hid, Real.sqrt_sq hr]

lemma sphCoord_mem_extRegion {r : ℝ} (hr : 1 < r) (θ φ : ℝ) : sphCoord r θ φ ∈ extRegion := by
  change 1 < ‖sphCoord r θ φ‖
  rw [norm_sphCoord (by linarith)]
  exact hr

lemma g_mul_inv {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAsympFlat g) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ extRegion) :
    g x * (g x)⁻¹ = 1 ∧ (g x)⁻¹ * g x = 1 := by
  have hdet : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (hg.2.1 x hx).2.det_pos.ne'
  exact ⟨Matrix.mul_nonsing_inv (g x) hdet, Matrix.nonsing_inv_mul (g x) hdet⟩

lemma differentiableAt_gInv {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAsympFlat g) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ extRegion) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y => (g y)⁻¹ i j) x := by
  have hg_diff : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
    ((hg.1 a b).contDiffAt (isOpen_extRegion.mem_nhds hx)).differentiableAt (by norm_num)
  have hdet_diff : DifferentiableAt ℝ (fun y => (g y).det) x := by
    have heq : (fun y => (g y).det) =
        fun y => ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) * ∏ a : Fin 3, g y (σ a) a := by
      ext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_mul ?_ _
    simp_rw [Fin.prod_univ_three]
    exact ((hg_diff (σ 0) 0).fun_mul (hg_diff (σ 1) 1)).fun_mul (hg_diff (σ 2) 2)
  have hadj_diff : DifferentiableAt ℝ (fun y => (g y).adjugate i j) x := by
    have heq : (fun y => (g y).adjugate i j) =
        fun y => ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℝ) *
          ∏ a : Fin 3, Matrix.updateRow (g y) j (Pi.single i 1) (σ a) a := by
      ext y; simp [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_mul ?_ _
    have hentry_d : ∀ a : Fin 3,
        DifferentiableAt ℝ (fun y => Matrix.updateRow (g y) j (Pi.single i 1) (σ a) a) x := fun a => by
      by_cases hσ : σ a = j
      · simp only [Matrix.updateRow_apply, hσ, ↓reduceIte]; exact differentiableAt_const _
      · simp only [Matrix.updateRow_apply, hσ, ↓reduceIte]; exact hg_diff (σ a) a
    simp_rw [Fin.prod_univ_three]
    exact ((hentry_d 0).fun_mul (hentry_d 1)).fun_mul (hentry_d 2)
  have hinv_eq : (fun y => (g y)⁻¹ i j) = fun y => (g y).det⁻¹ * (g y).adjugate i j := by
    ext y; simp [Matrix.inv_def, smul_eq_mul]
  rw [hinv_eq]
  exact (hdet_diff.inv (hg.2.1 x hx).2.det_pos.ne').mul hadj_diff

lemma gInv_bounds {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAsympFlat g) :
    ∃ (R₀ : ℝ) (C₀ : ℝ), 1 < R₀ ∧ 0 ≤ C₀ ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), R₀ ≤ ‖x‖ → ∀ i j k l : Fin 3,
        |g x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ C₀ / ‖x‖ ∧
        |pderiv k (fun y => g y i j) x| ≤ C₀ / ‖x‖ ^ 2 ∧
        |pderiv k (pderiv l (fun y => g y i j)) x| ≤ C₀ / ‖x‖ ^ 3 ∧
        |(g x)⁻¹ i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 2 * C₀ / ‖x‖ ∧
        |(g x)⁻¹ i j| ≤ 2 ∧
        |pderiv k (fun y => (g y)⁻¹ i j) x| ≤ 36 * C₀ / ‖x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hg.2.2
  let C₀ := max C 0
  let R₀ := max 2 (6 * C₀ + 1)
  have hC0 : 0 ≤ C₀ := le_max_right C 0
  have hCC0 : C ≤ C₀ := le_max_left C 0
  have hR0 : 1 < R₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨R₀, C₀, hR0, hC0, fun x hx => ?_⟩
  have hx1 : x ∈ extRegion := lt_of_lt_of_le hR0 hx
  have hx_pos : 0 < ‖x‖ := lt_trans zero_lt_one hx1
  have hbase : ∀ i j k l : Fin 3,
      |g x i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ C₀ / ‖x‖ ∧
      |pderiv k (fun y => g y i j) x| ≤ C₀ / ‖x‖ ^ 2 ∧
      |pderiv k (pderiv l (fun y => g y i j)) x| ≤ C₀ / ‖x‖ ^ 3 := fun i j k l => by
    obtain ⟨h1, h2, h3⟩ := hC x hx1 i j k l
    exact ⟨le_trans h1 (div_le_div_of_nonneg_right hCC0 hx_pos.le),
      le_trans h2 (div_le_div_of_nonneg_right hCC0 (by positivity)),
      le_trans h3 (div_le_div_of_nonneg_right hCC0 (by positivity))⟩
  have hinv_diff : ∀ i j : Fin 3, |(g x)⁻¹ i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 2 * C₀ / ‖x‖ := by
    let S : Finset (Fin 3 × Fin 3) := Finset.univ
    have hne : S.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
    obtain ⟨⟨i₀, j₀⟩, _, hmax⟩ := S.exists_max_image (fun p => |(g x)⁻¹ p.1 p.2 - (1 : Matrix (Fin 3) (Fin 3) ℝ) p.1 p.2|) hne
    let M := |(g x)⁻¹ i₀ j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ j₀|
    have hM_eq : (g x)⁻¹ - 1 = -(((g x)⁻¹ - 1) * (g x - 1)) - (g x - 1) := by
      have hmul := (g_mul_inv hg hx1).2
      have : ((g x)⁻¹ - 1) * (g x - 1) = (g x)⁻¹ * g x - (g x)⁻¹ - g x + 1 := by noncomm_ring
      rw [this, hmul]; abel
    have hentry : (g x)⁻¹ i₀ j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ j₀ =
        -(∑ a : Fin 3, ((g x)⁻¹ i₀ a - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ a) *
            (g x a j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) a j₀)) -
          (g x i₀ j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ j₀) := by
      have := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i₀ j₀) hM_eq
      simpa [Matrix.mul_apply] using this
    have hM_le : M ≤ 3 * (M * (C₀ / ‖x‖)) + C₀ / ‖x‖ := by
      have h1 : |-(∑ a : Fin 3, ((g x)⁻¹ i₀ a - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ a) *
            (g x a j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) a j₀)) -
            (g x i₀ j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ j₀)| ≤
          |∑ a : Fin 3, ((g x)⁻¹ i₀ a - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ a) *
            (g x a j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) a j₀)| +
          |g x i₀ j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ j₀| := by
        calc _ ≤ |-(∑ a : Fin 3, ((g x)⁻¹ i₀ a - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ a) *
                (g x a j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) a j₀))| +
              |g x i₀ j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ j₀| := abs_sub _ _
          _ = _ := by rw [abs_neg]
      have h2 : |∑ a : Fin 3, ((g x)⁻¹ i₀ a - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ a) *
            (g x a j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) a j₀)| ≤
          3 * (M * (C₀ / ‖x‖)) := by
        calc _ ≤ ∑ a : Fin 3, |((g x)⁻¹ i₀ a - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ a) *
              (g x a j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) a j₀)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : Fin 3, M * (C₀ / ‖x‖) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul]
              exact mul_le_mul (hmax (i₀, a) (Finset.mem_univ _)) (hbase a j₀ 0 0).1
                (abs_nonneg _) (abs_nonneg _)
          _ = 3 * (M * (C₀ / ‖x‖)) := by simp
      calc M = |-(∑ a : Fin 3, ((g x)⁻¹ i₀ a - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ a) *
            (g x a j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) a j₀)) -
            (g x i₀ j₀ - (1 : Matrix (Fin 3) (Fin 3) ℝ) i₀ j₀)| := by dsimp only [M]; rw [hentry]
        _ ≤ _ := h1
        _ ≤ 3 * (M * (C₀ / ‖x‖)) + C₀ / ‖x‖ := add_le_add h2 (hbase i₀ j₀ 0 0).1
    have h6 : 6 * C₀ ≤ ‖x‖ := le_trans (by linarith) (le_trans (le_max_right 2 (6 * C₀ + 1)) hx)
    have hfrac : 3 * (C₀ / ‖x‖) ≤ 1 / 2 := by
      rw [show 3 * (C₀ / ‖x‖) = (3 * C₀) / ‖x‖ by ring, div_le_div_iff₀ hx_pos (by norm_num)]
      linarith
    have hM_nonneg : 0 ≤ M := abs_nonneg _
    have hM_bound : M ≤ 2 * C₀ / ‖x‖ := by
      have hhalf : 3 * (M * (C₀ / ‖x‖)) ≤ (1 / 2) * M := by
        have := mul_le_mul_of_nonneg_right hfrac hM_nonneg
        linarith
      have h2eq : 2 * (C₀ / ‖x‖) = 2 * C₀ / ‖x‖ := by ring
      linarith
    intro i j
    exact le_trans (hmax (i, j) (Finset.mem_univ _)) hM_bound
  have hinv_le2 : ∀ i j : Fin 3, |(g x)⁻¹ i j| ≤ 2 := fun i j => by
    have h1 := hinv_diff i j
    have h6 : 6 * C₀ ≤ ‖x‖ := le_trans (by linarith) (le_trans (le_max_right 2 (6 * C₀ + 1)) hx)
    have h2 : 2 * C₀ / ‖x‖ ≤ 1 := by
      rw [div_le_one hx_pos]; linarith
    have hδ : |(1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    calc |(g x)⁻¹ i j| = |((g x)⁻¹ i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) +
            (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| := by ring_nf
      _ ≤ |(g x)⁻¹ i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| +
            |(1 : Matrix (Fin 3) (Fin 3) ℝ) i j| := abs_add_le _ _
      _ ≤ 2 := by linarith
  have hpderiv_inv : ∀ i j k : Fin 3, |pderiv k (fun y => (g y)⁻¹ i j) x| ≤ 36 * C₀ / ‖x‖ ^ 2 := by
    intro i j k
    have hprod_eq : ∀ b : Fin 3,
        ∑ a : Fin 3, (pderiv k (fun y => (g y)⁻¹ i a) x * g x a b +
          (g x)⁻¹ i a * pderiv k (fun y => g y a b) x) = 0 := by
      intro b
      have hconst : ∀ y ∈ extRegion, ∑ a : Fin 3, (g y)⁻¹ i a * g y a b =
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i b := fun y hy => by
        have := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i b) (g_mul_inv hg hy).2
        simpa [Matrix.mul_apply] using this
      have hloc : (fun y => ∑ a : Fin 3, (g y)⁻¹ i a * g y a b) =ᶠ[nhds x]
          (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i b) :=
        Filter.eventually_of_mem (isOpen_extRegion.mem_nhds hx1) hconst
      have hzero : pderiv k (fun y => ∑ a : Fin 3, (g y)⁻¹ i a * g y a b) x = 0 := by
        unfold pderiv; rw [hloc.fderiv_eq]; simp
      rw [pderiv_sum Finset.univ (fun a _ => (differentiableAt_gInv hg hx1 i a).fun_mul
        (((hg.1 a b).contDiffAt (isOpen_extRegion.mem_nhds hx1)).differentiableAt (by norm_num)))] at hzero
      simpa [pderiv_mul (differentiableAt_gInv hg hx1 i _)
        (((hg.1 _ b).contDiffAt (isOpen_extRegion.mem_nhds hx1)).differentiableAt (by norm_num))] using hzero
    have hformula : pderiv k (fun y => (g y)⁻¹ i j) x =
        -∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ i a * pderiv k (fun y => g y a b) x * (g x)⁻¹ b j := by
      have hsum : ∑ b : Fin 3, (∑ a : Fin 3, (pderiv k (fun y => (g y)⁻¹ i a) x * g x a b +
            (g x)⁻¹ i a * pderiv k (fun y => g y a b) x)) * (g x)⁻¹ b j = 0 := by
        simp [hprod_eq]
      have h1 : ∑ b : Fin 3, (∑ a : Fin 3, pderiv k (fun y => (g y)⁻¹ i a) x * g x a b) * (g x)⁻¹ b j =
          pderiv k (fun y => (g y)⁻¹ i j) x := by
        calc _ = ∑ a : Fin 3, pderiv k (fun y => (g y)⁻¹ i a) x *
              (∑ b : Fin 3, g x a b * (g x)⁻¹ b j) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
          _ = ∑ a : Fin 3, pderiv k (fun y => (g y)⁻¹ i a) x * (1 : Matrix (Fin 3) (Fin 3) ℝ) a j := by
                refine Finset.sum_congr rfl fun a _ => ?_
                have := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A a j) (g_mul_inv hg hx1).1
                simpa [Matrix.mul_apply] using congrArg (pderiv k (fun y => (g y)⁻¹ i a) x * ·) this
          _ = pderiv k (fun y => (g y)⁻¹ i j) x := by simp [Matrix.one_apply]
      have h2 : ∑ b : Fin 3, (∑ a : Fin 3, (g x)⁻¹ i a * pderiv k (fun y => g y a b) x) * (g x)⁻¹ b j =
          ∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ i a * pderiv k (fun y => g y a b) x * (g x)⁻¹ b j := by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_comm
      simp_rw [Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib] at hsum
      rw [h1, h2] at hsum
      linarith
    rw [hformula, abs_neg]
    calc |∑ a : Fin 3, ∑ b : Fin 3, (g x)⁻¹ i a * pderiv k (fun y => g y a b) x * (g x)⁻¹ b j|
        ≤ ∑ a : Fin 3, ∑ b : Fin 3, |(g x)⁻¹ i a * pderiv k (fun y => g y a b) x * (g x)⁻¹ b j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, (4 * (C₀ / ‖x‖ ^ 2)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul]
          have hia := hinv_le2 i a
          have hbj := hinv_le2 b j
          have hdg := (hbase a b k 0).2.1
          have hnn : 0 ≤ C₀ / ‖x‖ ^ 2 := by positivity
          calc |(g x)⁻¹ i a| * |pderiv k (fun y => g y a b) x| * |(g x)⁻¹ b j|
              ≤ 2 * (C₀ / ‖x‖ ^ 2) * 2 :=
                mul_le_mul (mul_le_mul hia hdg (abs_nonneg _) (by norm_num)) hbj (abs_nonneg _) (by positivity)
            _ = 4 * (C₀ / ‖x‖ ^ 2) := by ring
      _ = 36 * C₀ / ‖x‖ ^ 2 := by simp; ring
  intro i j k l
  exact ⟨(hbase i j k l).1, (hbase i j k l).2.1, (hbase i j k l).2.2,
    hinv_diff i j, hinv_le2 i j, hpderiv_inv i j k⟩

/-! ### 3. Linearized Ricci tensor and `O(r⁻⁴)` remainder -/

/-- Linearized Ricci tensor of `h = g - I`. -/
noncomputable def ricLin (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin 3,
    (pderiv k (pderiv i (fun y => g y j k)) x + pderiv k (pderiv j (fun y => g y i k)) x -
      pderiv k (pderiv k (fun y => g y i j)) x - pderiv j (pderiv i (fun y => g y k k)) x)

/-- Spherical `(r, φ)` component of the linearized Ricci tensor. -/
noncomputable def ricLinRPhi (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (r θ φ : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ricLin g (sphCoord r θ φ) i j * vecR θ φ i * vecPhi r θ φ j

lemma ricci_sub_ricLin_bound {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAsympFlat g) :
    ∃ (R₀ K : ℝ), 1 < R₀ ∧ 0 ≤ K ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), R₀ ≤ ‖x‖ → ∀ i j : Fin 3,
        |ricci g x i j - ricLin g x i j| ≤ K / ‖x‖ ^ 4 := by
  obtain ⟨R₀, C₀, hR0, hC0, hB⟩ := gInv_bounds hg
  let K : ℝ := 3000 * C₀ ^ 2
  refine ⟨R₀, K, hR0, by positivity, fun x hx i j => ?_⟩
  have hx1 : x ∈ extRegion := lt_of_lt_of_le hR0 hx
  have hx_pos : 0 < ‖x‖ := lt_trans zero_lt_one hx1
  have hgd : ∀ a b c : Fin 3, DifferentiableAt ℝ (pderiv c (fun y => g y a b)) x := fun a b c =>
    ((contDiffOn_pderiv (hg.1 a b) c).contDiffAt (isOpen_extRegion.mem_nhds hx1)).differentiableAt (by norm_num)
  have hGamma_bound : ∀ k a b : Fin 3, |christoffel g x k a b| ≤ 9 * C₀ / ‖x‖ ^ 2 := by
    intro k a b
    unfold christoffel
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum : |∑ l : Fin 3, (g x)⁻¹ k l *
          (pderiv a (fun y => g y b l) x + pderiv b (fun y => g y a l) x -
            pderiv l (fun y => g y a b) x)| ≤ 18 * C₀ / ‖x‖ ^ 2 := by
      calc _ ≤ ∑ l : Fin 3, |(g x)⁻¹ k l *
            (pderiv a (fun y => g y b l) x + pderiv b (fun y => g y a l) x -
              pderiv l (fun y => g y a b) x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin 3, 2 * (3 * (C₀ / ‖x‖ ^ 2)) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul]
            have h3 : |pderiv a (fun y => g y b l) x + pderiv b (fun y => g y a l) x -
                pderiv l (fun y => g y a b) x| ≤ 3 * (C₀ / ‖x‖ ^ 2) := by
              have hA := (hB x hx b l a 0).2.1
              have hB' := (hB x hx a l b 0).2.1
              have hC' := (hB x hx a b l 0).2.1
              calc _ ≤ |pderiv a (fun y => g y b l) x + pderiv b (fun y => g y a l) x| +
                    |pderiv l (fun y => g y a b) x| := abs_sub _ _
                _ ≤ |pderiv a (fun y => g y b l) x| + |pderiv b (fun y => g y a l) x| +
                    |pderiv l (fun y => g y a b) x| := add_le_add (abs_add_le _ _) le_rfl
                _ ≤ 3 * (C₀ / ‖x‖ ^ 2) := by linarith
            exact mul_le_mul (hB x hx k l 0 0).2.2.2.2.1 h3 (abs_nonneg _) (by norm_num)
        _ = 18 * C₀ / ‖x‖ ^ 2 := by simp; ring
    calc (1 / 2 : ℝ) * |∑ l : Fin 3, (g x)⁻¹ k l *
          (pderiv a (fun y => g y b l) x + pderiv b (fun y => g y a l) x -
            pderiv l (fun y => g y a b) x)|
        ≤ (1 / 2 : ℝ) * (18 * C₀ / ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 9 * C₀ / ‖x‖ ^ 2 := by ring
  have hpGamma_sub : ∀ m k a b : Fin 3,
      |pderiv m (fun y => christoffel g y k a b) x -
        (1 / 2 : ℝ) * (pderiv m (pderiv a (fun y => g y b k)) x +
          pderiv m (pderiv b (fun y => g y a k)) x -
          pderiv m (pderiv k (fun y => g y a b)) x)| ≤ 171 * C₀ ^ 2 / ‖x‖ ^ 4 := by
    intro m k a b
    let S (l : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
      pderiv a (fun z => g z b l) y + pderiv b (fun z => g z a l) y - pderiv l (fun z => g z a b) y
    have hSd : ∀ l : Fin 3, DifferentiableAt ℝ (S l) x := fun l =>
      ((hgd b l a).fun_add (hgd a l b)).fun_sub (hgd a b l)
    have hpd : pderiv m (fun y => christoffel g y k a b) x =
        (1 / 2 : ℝ) * ∑ l : Fin 3,
          (pderiv m (fun y => (g y)⁻¹ k l) x * S l x +
            (g x)⁻¹ k l * pderiv m (S l) x) := by
      have hchr : (fun y => christoffel g y k a b) =
          fun y => (1 / 2 : ℝ) * ∑ l : Fin 3, (g y)⁻¹ k l * S l y := rfl
      rw [hchr, pderiv_const_mul _ (DifferentiableAt.fun_sum fun l _ =>
        (differentiableAt_gInv hg hx1 k l).fun_mul (hSd l))]
      congr 1
      rw [pderiv_sum Finset.univ (fun l _ => (differentiableAt_gInv hg hx1 k l).fun_mul (hSd l))]
      refine Finset.sum_congr rfl fun l _ => pderiv_mul (differentiableAt_gInv hg hx1 k l) (hSd l) m
    have hS_pd_eq : ∀ l : Fin 3, pderiv m (S l) x =
        pderiv m (pderiv a (fun y => g y b l)) x + pderiv m (pderiv b (fun y => g y a l)) x -
          pderiv m (pderiv l (fun y => g y a b)) x := fun l => by
      dsimp only [S]
      rw [pderiv_sub ((hgd b l a).fun_add (hgd a l b)) (hgd a b l), pderiv_add (hgd b l a) (hgd a l b)]
    have hlin : (1 / 2 : ℝ) * (pderiv m (pderiv a (fun y => g y b k)) x +
          pderiv m (pderiv b (fun y => g y a k)) x -
          pderiv m (pderiv k (fun y => g y a b)) x) =
        (1 / 2 : ℝ) * ∑ l : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) k l * pderiv m (S l) x := by
      congr 1
      rw [← hS_pd_eq k]
      simp [Matrix.one_apply]
    rw [hpd, hlin, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum_le : |∑ l : Fin 3,
          (pderiv m (fun y => (g y)⁻¹ k l) x * S l x +
            ((g x)⁻¹ k l - (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) * pderiv m (S l) x)| ≤
        342 * C₀ ^ 2 / ‖x‖ ^ 4 := by
      calc _ ≤ ∑ l : Fin 3,
            |pderiv m (fun y => (g y)⁻¹ k l) x * S l x +
              ((g x)⁻¹ k l - (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) * pderiv m (S l) x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin 3, 114 * C₀ ^ 2 / ‖x‖ ^ 4 := by
            refine Finset.sum_le_sum fun l _ => ?_
            have hS_le : |S l x| ≤ 3 * (C₀ / ‖x‖ ^ 2) := by
              have h1 := (hB x hx b l a 0).2.1
              have h2 := (hB x hx a l b 0).2.1
              have h3 := (hB x hx a b l 0).2.1
              dsimp only [S]
              calc _ ≤ |pderiv a (fun z => g z b l) x + pderiv b (fun z => g z a l) x| +
                    |pderiv l (fun z => g z a b) x| := abs_sub _ _
                _ ≤ |pderiv a (fun z => g z b l) x| + |pderiv b (fun z => g z a l) x| +
                    |pderiv l (fun z => g z a b) x| := add_le_add (abs_add_le _ _) le_rfl
                _ ≤ 3 * (C₀ / ‖x‖ ^ 2) := by linarith
            have hpS_le : |pderiv m (S l) x| ≤ 3 * (C₀ / ‖x‖ ^ 3) := by
              rw [hS_pd_eq l]
              have h1 := (hB x hx b l m a).2.2.1
              have h2 := (hB x hx a l m b).2.2.1
              have h3 := (hB x hx a b m l).2.2.1
              calc _ ≤ |pderiv m (pderiv a (fun z => g z b l)) x + pderiv m (pderiv b (fun z => g z a l)) x| +
                    |pderiv m (pderiv l (fun z => g z a b)) x| := abs_sub _ _
                _ ≤ |pderiv m (pderiv a (fun z => g z b l)) x| +
                    |pderiv m (pderiv b (fun z => g z a l)) x| +
                    |pderiv m (pderiv l (fun z => g z a b)) x| := add_le_add (abs_add_le _ _) le_rfl
                _ ≤ 3 * (C₀ / ‖x‖ ^ 3) := by linarith
            have ht1 : |pderiv m (fun y => (g y)⁻¹ k l) x * S l x| ≤ 108 * C₀ ^ 2 / ‖x‖ ^ 4 := by
              rw [abs_mul]
              calc _ ≤ (36 * C₀ / ‖x‖ ^ 2) * (3 * (C₀ / ‖x‖ ^ 2)) :=
                    mul_le_mul (hB x hx k l m 0).2.2.2.2.2 hS_le (abs_nonneg _) (by positivity)
                _ = 108 * C₀ ^ 2 / ‖x‖ ^ 4 := by ring
            have ht2 : |((g x)⁻¹ k l - (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) * pderiv m (S l) x| ≤
                6 * C₀ ^ 2 / ‖x‖ ^ 4 := by
              rw [abs_mul]
              calc _ ≤ (2 * C₀ / ‖x‖) * (3 * (C₀ / ‖x‖ ^ 3)) :=
                    mul_le_mul (hB x hx k l 0 0).2.2.2.1 hpS_le (abs_nonneg _) (by positivity)
                _ = 6 * C₀ ^ 2 / ‖x‖ ^ 4 := by ring
            calc _ ≤ |pderiv m (fun y => (g y)⁻¹ k l) x * S l x| +
                  |((g x)⁻¹ k l - (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) * pderiv m (S l) x| := abs_add_le _ _
              _ ≤ 108 * C₀ ^ 2 / ‖x‖ ^ 4 + 6 * C₀ ^ 2 / ‖x‖ ^ 4 := add_le_add ht1 ht2
              _ = 114 * C₀ ^ 2 / ‖x‖ ^ 4 := by ring
        _ = 342 * C₀ ^ 2 / ‖x‖ ^ 4 := by simp; ring
    have hrearr : (∑ l : Fin 3, (pderiv m (fun y => (g y)⁻¹ k l) x * S l x +
            (g x)⁻¹ k l * pderiv m (S l) x - (1 : Matrix (Fin 3) (Fin 3) ℝ) k l * pderiv m (S l) x)) =
        ∑ l : Fin 3, (pderiv m (fun y => (g y)⁻¹ k l) x * S l x +
          ((g x)⁻¹ k l - (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) * pderiv m (S l) x) := by
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hrearr]
    calc (1 / 2 : ℝ) * |∑ l : Fin 3, (pderiv m (fun y => (g y)⁻¹ k l) x * S l x +
            ((g x)⁻¹ k l - (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) * pderiv m (S l) x)|
        ≤ (1 / 2 : ℝ) * (342 * C₀ ^ 2 / ‖x‖ ^ 4) := mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = 171 * C₀ ^ 2 / ‖x‖ ^ 4 := by ring
  -- Combine linear remainder + quadratic `Γ * Γ` terms.
  have hric_split : ricci g x i j - ricLin g x i j =
      (∑ k : Fin 3,
        ((pderiv k (fun y => christoffel g y k i j) x -
            (1 / 2 : ℝ) * (pderiv k (pderiv i (fun y => g y j k)) x +
              pderiv k (pderiv j (fun y => g y i k)) x -
              pderiv k (pderiv k (fun y => g y i j)) x)) -
         (pderiv j (fun y => christoffel g y k i k) x -
            (1 / 2 : ℝ) * (pderiv j (pderiv i (fun y => g y k k)) x +
              pderiv j (pderiv k (fun y => g y i k)) x -
              pderiv j (pderiv k (fun y => g y i k)) x)))) +
      ∑ k : Fin 3, ∑ l : Fin 3,
        (christoffel g x k k l * christoffel g x l i j -
          christoffel g x k j l * christoffel g x l i k) := by
    unfold ricci ricLin
    simp only [Finset.mul_sum]
    rw [show (∑ k : Fin 3, (pderiv k (fun y => christoffel g y k i j) x -
          pderiv j (fun y => christoffel g y k i k) x)) +
        (∑ k : Fin 3, ∑ l : Fin 3, (christoffel g x k k l * christoffel g x l i j -
          christoffel g x k j l * christoffel g x l i k)) -
        ∑ k : Fin 3, (1 / 2 : ℝ) * (pderiv k (pderiv i (fun y => g y j k)) x +
          pderiv k (pderiv j (fun y => g y i k)) x -
          pderiv k (pderiv k (fun y => g y i j)) x -
          pderiv j (pderiv i (fun y => g y k k)) x) =
        ((∑ k : Fin 3, (pderiv k (fun y => christoffel g y k i j) x -
          pderiv j (fun y => christoffel g y k i k) x)) -
        ∑ k : Fin 3, (1 / 2 : ℝ) * (pderiv k (pderiv i (fun y => g y j k)) x +
          pderiv k (pderiv j (fun y => g y i k)) x -
          pderiv k (pderiv k (fun y => g y i j)) x -
          pderiv j (pderiv i (fun y => g y k k)) x)) +
        ∑ k : Fin 3, ∑ l : Fin 3, (christoffel g x k k l * christoffel g x l i j -
          christoffel g x k j l * christoffel g x l i k) by ring]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hric_split]
  have h1 : |∑ k : Fin 3,
        ((pderiv k (fun y => christoffel g y k i j) x -
            (1 / 2 : ℝ) * (pderiv k (pderiv i (fun y => g y j k)) x +
              pderiv k (pderiv j (fun y => g y i k)) x -
              pderiv k (pderiv k (fun y => g y i j)) x)) -
         (pderiv j (fun y => christoffel g y k i k) x -
            (1 / 2 : ℝ) * (pderiv j (pderiv i (fun y => g y k k)) x +
              pderiv j (pderiv k (fun y => g y i k)) x -
              pderiv j (pderiv k (fun y => g y i k)) x)))| ≤
      1026 * C₀ ^ 2 / ‖x‖ ^ 4 := by
    calc _ ≤ ∑ k : Fin 3, (171 * C₀ ^ 2 / ‖x‖ ^ 4 + 171 * C₀ ^ 2 / ‖x‖ ^ 4) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
            (abs_sub _ _).trans (add_le_add (hpGamma_sub k k i j) (hpGamma_sub j k i k)))
      _ = 1026 * C₀ ^ 2 / ‖x‖ ^ 4 := by simp; ring
  have h2 : |∑ k : Fin 3, ∑ l : Fin 3,
        (christoffel g x k k l * christoffel g x l i j -
          christoffel g x k j l * christoffel g x l i k)| ≤
      1458 * C₀ ^ 2 / ‖x‖ ^ 4 := by
    calc _ ≤ ∑ k : Fin 3, ∑ l : Fin 3,
          |christoffel g x k k l * christoffel g x l i j -
            christoffel g x k j l * christoffel g x l i k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _k : Fin 3, ∑ _l : Fin 3, (162 * C₀ ^ 2 / ‖x‖ ^ 4) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          have ht1 : |christoffel g x k k l * christoffel g x l i j| ≤ 81 * C₀ ^ 2 / ‖x‖ ^ 4 := by
            rw [abs_mul]
            calc _ ≤ (9 * C₀ / ‖x‖ ^ 2) * (9 * C₀ / ‖x‖ ^ 2) :=
                  mul_le_mul (hGamma_bound k k l) (hGamma_bound l i j) (abs_nonneg _) (by positivity)
              _ = 81 * C₀ ^ 2 / ‖x‖ ^ 4 := by ring
          have ht2 : |christoffel g x k j l * christoffel g x l i k| ≤ 81 * C₀ ^ 2 / ‖x‖ ^ 4 := by
            rw [abs_mul]
            calc _ ≤ (9 * C₀ / ‖x‖ ^ 2) * (9 * C₀ / ‖x‖ ^ 2) :=
                  mul_le_mul (hGamma_bound k j l) (hGamma_bound l i k) (abs_nonneg _) (by positivity)
              _ = 81 * C₀ ^ 2 / ‖x‖ ^ 4 := by ring
          exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans (by rw [show 81 * C₀ ^ 2 / ‖x‖ ^ 4 + 81 * C₀ ^ 2 / ‖x‖ ^ 4 = 162 * C₀ ^ 2 / ‖x‖ ^ 4 by ring]))
      _ = 1458 * C₀ ^ 2 / ‖x‖ ^ 4 := by simp; ring
  have hK_le : 1026 * C₀ ^ 2 / ‖x‖ ^ 4 + 1458 * C₀ ^ 2 / ‖x‖ ^ 4 ≤ K / ‖x‖ ^ 4 := by
    dsimp only [K]
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C₀]) (by positivity)
  exact (abs_add_le _ _).trans (by linarith)

/-! ### 4. Linearized Einstein tensor as `curl V` and Stokes on `S_R²` -/

/-- Levi-Civita symbol `ε_{ijk}` on `Fin 3`. -/
def eps (i j k : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then -1
  else 0

/-- Rotational Killing vector field `X(x) = (-x₁, x₀, 0) = ∂_φ`. -/
def Xvec (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  ![-x 1, x 0, 0]

/-- Vector potential `V_m(x) = (1/2) (∑_{j,l,n} ε_{jln} (∂_l g_{mn}) X_j + g_{2,m})`. -/
noncomputable def potV (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (m : Fin 3) : ℝ :=
  (1 / 2 : ℝ) * ((∑ j : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3,
    eps j l n * pderiv l (fun y => g y m n) x * Xvec x j) + g x 2 m)

lemma contDiffOn_potV {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAsympFlat g) (m : Fin 3) : ContDiffOn ℝ 1 (fun x => potV g x m) extRegion := by
  unfold potV
  refine contDiffOn_const.mul (ContDiffOn.add ?_ ((hg.1 2 m).of_le (by norm_num)))
  refine ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ => ContDiffOn.sum fun n _ => ?_
  refine (contDiffOn_const.mul (contDiffOn_pderiv (hg.1 m n) l)).mul ?_
  fin_cases j
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.neg.contDiffOn
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn
  · exact contDiffOn_const

lemma curl_potV_eq {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAsympFlat g) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ extRegion) (i : Fin 3) :
    (∑ k : Fin 3, ∑ m : Fin 3, eps i k m * pderiv k (fun y => potV g y m) x) =
      ∑ j : Fin 3, (ricLin g x i j -
        (if i = j then (1 / 2 : ℝ) * ∑ a : Fin 3, ricLin g x a a else 0)) * Xvec x j := by
  have hgd : ∀ a b c : Fin 3, DifferentiableAt ℝ (pderiv c (fun y => g y a b)) x := fun a b c =>
    ((contDiffOn_pderiv (hg.1 a b) c).contDiffAt (isOpen_extRegion.mem_nhds hx)).differentiableAt (by norm_num)
  have hg0d : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y => g y a b) x := fun a b =>
    ((hg.1 a b).contDiffAt (isOpen_extRegion.mem_nhds hx)).differentiableAt (by norm_num)
  have hXd : ∀ j : Fin 3, DifferentiableAt ℝ (fun y => Xvec y j) x := fun j => by
    fin_cases j
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt.neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
    · exact differentiableAt_const 0
  have hpX : ∀ k j : Fin 3, pderiv k (fun y => Xvec y j) x = eps 2 k j := fun k j => by
    have hneg1 : ∀ k : Fin 3, pderiv k (fun y : EuclideanSpace ℝ (Fin 3) => -(y 1)) x =
        -(if (1 : Fin 3) = k then 1 else 0) := fun k => by
      have hneg : (fun y : EuclideanSpace ℝ (Fin 3) => -(y 1)) =
          fun y => (-1 : ℝ) * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) y := by
        ext y; simp [EuclideanSpace.proj]
      rw [hneg, pderiv_const_mul (-1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt]
      have hproj : pderiv k (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x =
          if (1 : Fin 3) = k then 1 else 0 := pderiv_coord 1 k x
      rw [hproj]; ring
    fin_cases j <;> fin_cases k <;> simp [Xvec, eps, pderiv_coord, pderiv_const, hneg1]
  have hpV : ∀ k m : Fin 3, pderiv k (fun y => potV g y m) x =
      (1 / 2 : ℝ) * ((∑ j : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3,
        eps j l n * (pderiv k (pderiv l (fun y => g y m n)) x * Xvec x j +
          pderiv l (fun y => g y m n) x * eps 2 k j)) +
        pderiv k (fun y => g y 2 m) x) := by
    intro k m
    have hsum_d : DifferentiableAt ℝ (fun y => ∑ j : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3,
        eps j l n * pderiv l (fun z => g z m n) y * Xvec y j) x :=
      DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun l _ =>
        DifferentiableAt.fun_sum fun n _ => ((hgd m n l).const_mul _).fun_mul (hXd j)
    have hVeq : (fun y => potV g y m) =
        fun y => (1 / 2 : ℝ) * ((∑ j : Fin 3, ∑ l : Fin 3, ∑ n : Fin 3,
          eps j l n * pderiv l (fun z => g z m n) y * Xvec y j) + g y 2 m) := rfl
    rw [hVeq, pderiv_const_mul _ (hsum_d.fun_add (hg0d 2 m)), pderiv_add hsum_d (hg0d 2 m)]
    congr 1; congr 1
    rw [pderiv_sum Finset.univ (fun j _ => DifferentiableAt.fun_sum fun l _ =>
      DifferentiableAt.fun_sum fun n _ => ((hgd m n l).const_mul _).fun_mul (hXd j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv_sum Finset.univ (fun l _ => DifferentiableAt.fun_sum fun n _ =>
      ((hgd m n l).const_mul _).fun_mul (hXd j))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pderiv_sum Finset.univ (fun n _ => ((hgd m n l).const_mul _).fun_mul (hXd j))]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pderiv_mul ((hgd m n l).const_mul _) (hXd j), pderiv_const_mul _ (hgd m n l), hpX k j]
    ring
  simp_rw [hpV]
  have hsym1 : ∀ (a b l : Fin 3), pderiv l (fun y => g y a b) x = pderiv l (fun y => g y b a) x := by
    intro a b l
    have hloc : (fun y => g y a b) =ᶠ[nhds x] (fun y => g y b a) :=
      Filter.eventually_of_mem (isOpen_extRegion.mem_nhds hx) fun y hy => by
        have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a b) (hg.2.1 y hy).1
        exact this.symm
    unfold pderiv; rw [hloc.fderiv_eq]
  have hsym2 : ∀ (a b k l : Fin 3),
      pderiv k (pderiv l (fun y => g y a b)) x = pderiv k (pderiv l (fun y => g y b a)) x := by
    intro a b k l
    have hloc : pderiv l (fun y => g y a b) =ᶠ[nhds x] pderiv l (fun y => g y b a) :=
      Filter.eventually_of_mem (isOpen_extRegion.mem_nhds hx) fun y hy => by
        have hloc2 : (fun z => g z a b) =ᶠ[nhds y] (fun z => g z b a) :=
          Filter.eventually_of_mem (isOpen_extRegion.mem_nhds hy) fun z hz => by
            have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a b) (hg.2.1 z hz).1
            exact this.symm
        unfold pderiv; rw [hloc2.fderiv_eq]
    change fderiv ℝ (pderiv l (fun y => g y a b)) x (EuclideanSpace.single k 1) =
      fderiv ℝ (pderiv l (fun y => g y b a)) x (EuclideanSpace.single k 1)
    rw [hloc.fderiv_eq]
  have hcomm := fun (a b k l : Fin 3) => pderiv_comm (hg.1 a b) hx k l
  have s01 := hsym1 1 0; have s02 := hsym1 2 0; have s12 := hsym1 2 1
  have t01 := hsym2 1 0; have t02 := hsym2 2 0; have t12 := hsym2 2 1
  have c10 := fun a b => hcomm a b 1 0
  have c20 := fun a b => hcomm a b 2 0
  have c21 := fun a b => hcomm a b 2 1
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl <;>
    simp only [ricLin, Fin.sum_univ_three, eps, Xvec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, or_false,
      false_or, ↓reduceIte, zero_mul, one_mul, neg_one_mul, add_zero, zero_add, mul_zero,
      s01, s02, s12, t01, t02, t12, c10, c20, c21] <;>
    ring

noncomputable def vecTheta (R θ φ : ℝ) : Fin 3 → ℝ :=
  ![R * Real.cos θ * Real.cos φ, R * Real.cos θ * Real.sin φ, -(R * Real.sin θ)]

noncomputable def potA (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) (R θ φ : ℝ) : ℝ :=
  ∑ m : Fin 3, potV g (sphCoord R θ φ) m * vecPhi R θ φ m

noncomputable def potB (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) (R θ φ : ℝ) : ℝ :=
  ∑ m : Fin 3, potV g (sphCoord R θ φ) m * vecTheta R θ φ m

noncomputable def dpotA (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) (R θ φ : ℝ) : ℝ :=
  ∑ m : Fin 3,
    ((∑ k : Fin 3, pderiv k (fun y => potV g y m) (sphCoord R θ φ) * vecTheta R θ φ k) *
        vecPhi R θ φ m +
      potV g (sphCoord R θ φ) m *
        (![-(R * Real.cos θ * Real.sin φ), R * Real.cos θ * Real.cos φ, 0] : Fin 3 → ℝ) m)

noncomputable def dpotB (g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) (R θ φ : ℝ) : ℝ :=
  ∑ m : Fin 3,
    ((∑ k : Fin 3, pderiv k (fun y => potV g y m) (sphCoord R θ φ) * vecPhi R θ φ k) *
        vecTheta R θ φ m +
      potV g (sphCoord R θ φ) m *
        (![-(R * Real.cos θ * Real.sin φ), R * Real.cos θ * Real.cos φ, 0] : Fin 3 → ℝ) m)

lemma stokes_pointwise {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAsympFlat g) {R : ℝ} (hR : 1 < R) (θ φ : ℝ) :
    R ^ 2 * ricLinRPhi g R θ φ * Real.sin θ = dpotA g R θ φ - dpotB g R θ φ := by
  have hXeq : Xvec (sphCoord R θ φ) = vecPhi R θ φ := by
    ext j; fin_cases j <;> simp [Xvec, sphCoord, vecPhi]
  have horth : ∑ i : Fin 3, vecR θ φ i * vecPhi R θ φ i = 0 := by
    simp [Fin.sum_univ_three, vecR, vecPhi]; ring
  have hric_eq : ricLinRPhi g R θ φ =
      ∑ i : Fin 3, (∑ k : Fin 3, ∑ m : Fin 3,
        eps i k m * pderiv k (fun y => potV g y m) (sphCoord R θ φ)) * vecR θ φ i := by
    unfold ricLinRPhi
    have h1 : ∀ i : Fin 3, (∑ j : Fin 3, ricLin g (sphCoord R θ φ) i j * vecR θ φ i * vecPhi R θ φ j) =
        (∑ j : Fin 3, (ricLin g (sphCoord R θ φ) i j -
          (if i = j then (1 / 2 : ℝ) * ∑ a : Fin 3, ricLin g (sphCoord R θ φ) a a else 0)) *
          Xvec (sphCoord R θ φ) j) * vecR θ φ i +
        ((1 / 2 : ℝ) * ∑ a : Fin 3, ricLin g (sphCoord R θ φ) a a) * (vecR θ φ i * vecPhi R θ φ i) := by
      intro i
      rw [hXeq]
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      have : ∑ j : Fin 3, ricLin g (sphCoord R θ φ) i j * vecPhi R θ φ j * vecR θ φ i =
          ∑ j : Fin 3, ricLin g (sphCoord R θ φ) i j * vecR θ φ i * vecPhi R θ φ j :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [this]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← curl_potV_eq hg (sphCoord_mem_extRegion hR θ φ) i]
  rw [hric_eq]
  unfold dpotA dpotB
  have hsc := Real.sin_sq_add_cos_sq φ
  simp only [Fin.sum_univ_three, eps, vecR, vecPhi, vecTheta, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq, and_self, and_false,
    false_and, or_false, false_or, ↓reduceIte, zero_mul, one_mul, neg_one_mul,
    add_zero, zero_add, mul_zero]
  linear_combination -R ^ 2 * Real.sin θ * Real.cos θ *
    (pderiv 0 (fun y => potV g y 1) (sphCoord R θ φ) -
      pderiv 1 (fun y => potV g y 0) (sphCoord R θ φ)) * hsc

lemma continuous_dpot {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAsympFlat g) {R : ℝ} (hR : 1 < R) :
    Continuous (fun p : ℝ × ℝ => dpotA g R p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ => dpotB g R p.1 p.2) := by
  have hsph_cont : Continuous (fun p : ℝ × ℝ => sphCoord R p.1 p.2) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> (dsimp [sphCoord]; fun_prop)
  have hcont_pV : ∀ (k m : Fin 3),
      Continuous (fun p : ℝ × ℝ => pderiv k (fun y => potV g y m) (sphCoord R p.1 p.2)) := by
    intro k m
    have hcontV : ContinuousOn (pderiv k (fun y => potV g y m)) extRegion := by
      have hcd : ContDiffOn ℝ 0 (pderiv k (fun y => potV g y m)) extRegion := by
        intro x hx
        have hAt : ContDiffAt ℝ 1 (fun y => potV g y m) x :=
          (contDiffOn_potV hg m).contDiffAt (isOpen_extRegion.mem_nhds hx)
        exact ((hAt.fderiv_right (by norm_num)).clm_apply contDiffAt_const).contDiffWithinAt
      exact hcd.continuousOn
    exact hcontV.comp_continuous hsph_cont fun p => sphCoord_mem_extRegion hR p.1 p.2
  have hcont_V : ∀ m : Fin 3, Continuous (fun p : ℝ × ℝ => potV g (sphCoord R p.1 p.2) m) :=
    fun m => (contDiffOn_potV hg m).continuousOn.comp_continuous hsph_cont
      fun p => sphCoord_mem_extRegion hR p.1 p.2
  constructor
  · unfold dpotA
    refine continuous_finsetSum _ fun m _ => Continuous.add ?_ ?_
    · refine (continuous_finsetSum _ fun k _ => (hcont_pV k m).mul ?_).mul ?_
      · fin_cases k <;> (dsimp [vecTheta]; fun_prop)
      · fin_cases m <;> (dsimp [vecPhi]; fun_prop)
    · refine (hcont_V m).mul ?_
      fin_cases m <;> (dsimp; fun_prop)
  · unfold dpotB
    refine continuous_finsetSum _ fun m _ => Continuous.add ?_ ?_
    · refine (continuous_finsetSum _ fun k _ => (hcont_pV k m).mul ?_).mul ?_
      · fin_cases k <;> (dsimp [vecPhi]; fun_prop)
      · fin_cases m <;> (dsimp [vecTheta]; fun_prop)
    · refine (hcont_V m).mul ?_
      fin_cases m <;> (dsimp; fun_prop)

lemma hasDerivAt_potA {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAsympFlat g) {R : ℝ} (hR : 1 < R) (θ φ : ℝ) :
    HasDerivAt (fun t => potA g R t φ) (dpotA g R θ φ) θ := by
  have hV_diff : ∀ m : Fin 3, DifferentiableAt ℝ (fun y => potV g y m) (sphCoord R θ φ) :=
    fun m => ((contDiffOn_potV hg m).contDiffAt
      (isOpen_extRegion.mem_nhds (sphCoord_mem_extRegion hR θ φ))).differentiableAt (by norm_num)
  unfold potA dpotA
  refine HasDerivAt.fun_sum fun m _ => ?_
  have hcomp : HasDerivAt (fun t => potV g (sphCoord R t φ) m)
      (∑ k : Fin 3, pderiv k (fun y => potV g y m) (sphCoord R θ φ) * vecTheta R θ φ k) θ := by
    refine hasDerivAt_comp_path (γ := fun t => sphCoord R t φ) (hV_diff m) fun k => ?_
    fin_cases k
    · change HasDerivAt (fun t => R * Real.sin t * Real.cos φ) (R * Real.cos θ * Real.cos φ) θ
      have := ((Real.hasDerivAt_sin θ).const_mul R).mul_const (Real.cos φ)
      simpa [mul_assoc] using this
    · change HasDerivAt (fun t => R * Real.sin t * Real.sin φ) (R * Real.cos θ * Real.sin φ) θ
      have := ((Real.hasDerivAt_sin θ).const_mul R).mul_const (Real.sin φ)
      simpa [mul_assoc] using this
    · change HasDerivAt (fun t => R * Real.cos t) (-(R * Real.sin θ)) θ
      have := (Real.hasDerivAt_cos θ).const_mul R
      simpa [mul_neg] using this
  have hvphi : HasDerivAt (fun t => vecPhi R t φ m)
      ((![-(R * Real.cos θ * Real.sin φ), R * Real.cos θ * Real.cos φ, 0] : Fin 3 → ℝ) m) θ := by
    fin_cases m
    · change HasDerivAt (fun t => -(R * Real.sin t * Real.sin φ)) (-(R * Real.cos θ * Real.sin φ)) θ
      exact (((Real.hasDerivAt_sin θ).const_mul R).mul_const (Real.sin φ)).neg
    · change HasDerivAt (fun t => R * Real.sin t * Real.cos φ) (R * Real.cos θ * Real.cos φ) θ
      exact ((Real.hasDerivAt_sin θ).const_mul R).mul_const (Real.cos φ)
    · exact hasDerivAt_const θ 0
  exact hcomp.mul hvphi

lemma hasDerivAt_potB {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAsympFlat g) {R : ℝ} (hR : 1 < R) (θ φ : ℝ) :
    HasDerivAt (fun p => potB g R θ p) (dpotB g R θ φ) φ := by
  have hV_diff : ∀ m : Fin 3, DifferentiableAt ℝ (fun y => potV g y m) (sphCoord R θ φ) :=
    fun m => ((contDiffOn_potV hg m).contDiffAt
      (isOpen_extRegion.mem_nhds (sphCoord_mem_extRegion hR θ φ))).differentiableAt (by norm_num)
  unfold potB dpotB
  refine HasDerivAt.fun_sum fun m _ => ?_
  have hcomp : HasDerivAt (fun p => potV g (sphCoord R θ p) m)
      (∑ k : Fin 3, pderiv k (fun y => potV g y m) (sphCoord R θ φ) * vecPhi R θ φ k) φ := by
    refine hasDerivAt_comp_path (γ := fun p => sphCoord R θ p) (hV_diff m) fun k => ?_
    fin_cases k
    · change HasDerivAt (fun p => R * Real.sin θ * Real.cos p) (-(R * Real.sin θ * Real.sin φ)) φ
      have := (Real.hasDerivAt_cos φ).const_mul (R * Real.sin θ)
      simpa [mul_neg] using this
    · change HasDerivAt (fun p => R * Real.sin θ * Real.sin p) (R * Real.sin θ * Real.cos φ) φ
      exact (Real.hasDerivAt_sin φ).const_mul (R * Real.sin θ)
    · exact hasDerivAt_const φ (R * Real.cos θ)
  have hvth : HasDerivAt (fun p => vecTheta R θ p m)
      ((![-(R * Real.cos θ * Real.sin φ), R * Real.cos θ * Real.cos φ, 0] : Fin 3 → ℝ) m) φ := by
    fin_cases m
    · change HasDerivAt (fun p => R * Real.cos θ * Real.cos p) (-(R * Real.cos θ * Real.sin φ)) φ
      have := (Real.hasDerivAt_cos φ).const_mul (R * Real.cos θ)
      simpa [mul_neg] using this
    · change HasDerivAt (fun p => R * Real.cos θ * Real.sin p) (R * Real.cos θ * Real.cos φ) φ
      exact (Real.hasDerivAt_sin φ).const_mul (R * Real.cos θ)
    · exact hasDerivAt_const φ (-(R * Real.sin θ))
  exact hcomp.mul hvth

lemma continuous_curry_right {F : ℝ → ℝ → ℝ} (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (a : ℝ) :
    Continuous (fun b => F a b) :=
  hF.comp (continuous_const.prodMk continuous_id)

lemma continuous_curry_left {F : ℝ → ℝ → ℝ} (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) (b : ℝ) :
    Continuous (fun a => F a b) :=
  hF.comp (continuous_id.prodMk continuous_const)

lemma integral_ricLinRPhi_eq_zero {g : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : IsAsympFlat g) {R : ℝ} (hR : 1 < R) :
    (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      R ^ 2 * ricLinRPhi g R θ φ * Real.sin θ) = 0 := by
  obtain ⟨hcont_dA, hcont_dB⟩ := continuous_dpot hg hR
  have hint_dB : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), dpotB g R θ φ) = 0 := by
    intro θ
    have hc : Continuous (fun φ => dpotB g R θ φ) := continuous_curry_right hcont_dB θ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hasDerivAt_potB hg hR θ φ)
      (hc.intervalIntegrable _ _)]
    have hBper : potB g R θ (2 * Real.pi) = potB g R θ 0 := by
      unfold potB
      refine Finset.sum_congr rfl fun m _ => ?_
      have hs : sphCoord R θ (2 * Real.pi) = sphCoord R θ 0 := by
        ext i; fin_cases i <;> simp [sphCoord]
      have ht : vecTheta R θ (2 * Real.pi) m = vecTheta R θ 0 m := by
        fin_cases m <;> simp [vecTheta]
      rw [hs, ht]
    rw [hBper, sub_self]
  have hint_dA : ∀ φ : ℝ, (∫ θ in (0 : ℝ)..Real.pi, dpotA g R θ φ) = 0 := by
    intro φ
    have hc : Continuous (fun θ => dpotA g R θ φ) := continuous_curry_left hcont_dA φ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_potA hg hR θ φ)
      (hc.intervalIntegrable _ _)]
    have hA0 : potA g R 0 φ = 0 := by
      unfold potA; refine Finset.sum_eq_zero fun m _ => ?_
      fin_cases m <;> simp [vecPhi]
    have hApi : potA g R Real.pi φ = 0 := by
      unfold potA; refine Finset.sum_eq_zero fun m _ => ?_
      fin_cases m <;> simp [vecPhi]
    rw [hApi, hA0, sub_self]
  have hrew : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        R ^ 2 * ricLinRPhi g R θ φ * Real.sin θ) =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), (dpotA g R θ φ - dpotB g R θ φ) := by
    congr 1; ext θ; congr 1; ext φ; exact stokes_pointwise hg hR θ φ
  rw [hrew]
  have hsub : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * Real.pi), (dpotA g R θ φ - dpotB g R θ φ)) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), dpotA g R θ φ) -
      ∫ φ in (0 : ℝ)..(2 * Real.pi), dpotB g R θ φ := fun θ =>
    intervalIntegral.integral_sub
      ((continuous_curry_right hcont_dA θ).intervalIntegrable _ _)
      ((continuous_curry_right hcont_dB θ).intervalIntegrable _ _)
  have hrew2 : (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), (dpotA g R θ φ - dpotB g R θ φ)) =
      ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), dpotA g R θ φ := by
    congr 1; ext θ; rw [hsub θ, hint_dB θ, sub_zero]
  rw [hrew2]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  have hrew3 : (∫ θ in Ioc (0 : ℝ) Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), dpotA g R θ φ) =
      ∫ θ in Ioc (0 : ℝ) Real.pi, ∫ φ in Ioc (0 : ℝ) (2 * Real.pi), dpotA g R θ φ := by
    congr 1; ext θ; exact intervalIntegral.integral_of_le (by positivity)
  rw [hrew3]
  have hint_prod : Integrable (Function.uncurry (dpotA g R))
      ((volume.restrict (Ioc (0 : ℝ) Real.pi)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rw [Measure.prod_restrict]
    exact (hcont_dA.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun φ => ?_)
  dsimp only
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le, hint_dA φ]
  rfl

end OMA.P_mo_420454

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420454.main) := by
  rintro ⟨g, f, hg, hf_cont, hf_ne, hric⟩
  obtain ⟨R₀, K, hR0, hK0, hrem⟩ := OMA.P_mo_420454.ricci_sub_ricLin_bound hg
  set I : ℝ := ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ * Real.sin θ
  have hI_pos : 0 < |I| := abs_pos.mpr hf_ne
  let R : ℝ := max R₀ (18 * Real.pi ^ 2 * K / |I| + 1)
  have hRR0 : R₀ ≤ R := le_max_left _ _
  have hR1 : 1 < R := lt_of_lt_of_le hR0 hRR0
  have hR_pos : 0 < R := lt_trans zero_lt_one hR1
  -- Express `I` as `∫∫ R^2 * (ricciRPhi - ricLinRPhi) * sin θ`.
  have hI_eq : I = ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      R ^ 2 * (ricciRPhi g R θ φ - OMA.P_mo_420454.ricLinRPhi g R θ φ) * Real.sin θ := by
    have hzero := OMA.P_mo_420454.integral_ricLinRPhi_eq_zero hg hR1
    have hcont_f : Continuous (fun p : ℝ × ℝ => f p.1 p.2 * Real.sin p.1) :=
      hf_cont.mul (Real.continuous_sin.comp continuous_fst)
    have hcont_lin : Continuous (fun p : ℝ × ℝ =>
        R ^ 2 * OMA.P_mo_420454.ricLinRPhi g R p.1 p.2 * Real.sin p.1) := by
      have hsph : Continuous (fun p : ℝ × ℝ => sphCoord R p.1 p.2) := by
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp ?_
        rw [continuous_pi_iff]
        intro i; fin_cases i <;> (dsimp [sphCoord]; fun_prop)
      have hp2 : ∀ a b k l : Fin 3, Continuous (fun p : ℝ × ℝ =>
          pderiv k (pderiv l (fun y => g y a b)) (sphCoord R p.1 p.2)) := fun a b k l => by
        have hcd : ContDiffOn ℝ 0 (pderiv k (pderiv l (fun y => g y a b))) extRegion := by
          intro x hx
          have hAt : ContDiffAt ℝ 1 (pderiv l (fun y => g y a b)) x :=
            (OMA.P_mo_420454.contDiffOn_pderiv (hg.1 a b) l).contDiffAt (OMA.P_mo_420454.isOpen_extRegion.mem_nhds hx)
          exact ((hAt.fderiv_right (by norm_num)).clm_apply contDiffAt_const).contDiffWithinAt
        exact hcd.continuousOn.comp_continuous hsph fun p => OMA.P_mo_420454.sphCoord_mem_extRegion hR1 p.1 p.2
      refine (continuous_const.mul ?_).mul (Real.continuous_sin.comp continuous_fst)
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      refine (Continuous.mul ?_ ?_).mul ?_
      · refine continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
        exact (((hp2 j k k i).add (hp2 i k k j)).sub (hp2 i j k k)).sub (hp2 k k j i)
      · fin_cases i <;> (dsimp [vecR]; fun_prop)
      · fin_cases j <;> (dsimp [vecPhi]; fun_prop)
    have hinner_eq : ∀ θ ∈ Ioo (0 : ℝ) Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ * Real.sin θ) -
          (∫ φ in (0 : ℝ)..(2 * Real.pi), R ^ 2 * OMA.P_mo_420454.ricLinRPhi g R θ φ * Real.sin θ) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          R ^ 2 * (ricciRPhi g R θ φ - OMA.P_mo_420454.ricLinRPhi g R θ φ) * Real.sin θ := by
      intro θ hθ
      have hf_i : IntervalIntegrable (fun φ => f θ φ * Real.sin θ) volume 0 (2 * Real.pi) :=
        (hcont_f.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _
      have hlin_i : IntervalIntegrable
          (fun φ => R ^ 2 * OMA.P_mo_420454.ricLinRPhi g R θ φ * Real.sin θ) volume 0 (2 * Real.pi) :=
        (hcont_lin.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hf_i hlin_i]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ φ ∂volume, φ ≠ (0 : ℝ) ∧ φ ≠ 2 * Real.pi := by
        have h0 : ∀ᵐ φ ∂volume, φ ≠ (0 : ℝ) := by
          rw [ae_iff]; simp
        have h2 : ∀ᵐ φ ∂volume, φ ≠ 2 * Real.pi := by
          rw [ae_iff]; simp
        filter_upwards [h0, h2] with φ h1 h2 using ⟨h1, h2⟩
      filter_upwards [hne] with φ ⟨_, hφ2⟩ hmem
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hmem
      have hφ_mem : φ ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 hφ2⟩
      rw [hric R hR1 θ hθ φ hφ_mem]
      have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR_pos.ne'
      field_simp
    have houter : I - (∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          R ^ 2 * OMA.P_mo_420454.ricLinRPhi g R θ φ * Real.sin θ) =
        ∫ θ in (0 : ℝ)..Real.pi,
          ((∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ * Real.sin θ) -
            ∫ φ in (0 : ℝ)..(2 * Real.pi), R ^ 2 * OMA.P_mo_420454.ricLinRPhi g R θ φ * Real.sin θ) := by
      dsimp only [I]
      have hc1 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ * Real.sin θ) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_f 0 (2 * Real.pi)
      have hc2 : Continuous (fun θ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
          R ^ 2 * OMA.P_mo_420454.ricLinRPhi g R θ φ * Real.sin θ) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_lin 0 (2 * Real.pi)
      exact (intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)).symm
    rw [hzero, sub_zero] at houter
    rw [houter]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ θ ∂volume, θ ≠ (0 : ℝ) ∧ θ ≠ Real.pi := by
      have h0 : ∀ᵐ θ ∂volume, θ ≠ (0 : ℝ) := by
        rw [ae_iff]; simp
      have hpi : ∀ᵐ θ ∂volume, θ ≠ Real.pi := by
        rw [ae_iff]; simp
      filter_upwards [h0, hpi] with θ h1 h2 using ⟨h1, h2⟩
    filter_upwards [hne] with θ ⟨_, hθpi⟩ hmem
    rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
    exact hinner_eq θ ⟨hmem.1, lt_of_le_of_ne hmem.2 hθpi⟩
  -- Pointwise bound on the integrand: `|R^2 * (ricciRPhi - ricLinRPhi) * sin θ| ≤ 9 * K / R`.
  have hpt : ∀ (θ φ : ℝ),
      |R ^ 2 * (ricciRPhi g R θ φ - OMA.P_mo_420454.ricLinRPhi g R θ φ) * Real.sin θ| ≤
        9 * K / R := by
    intro θ φ
    have hnorm : ‖sphCoord R θ φ‖ = R := OMA.P_mo_420454.norm_sphCoord hR_pos.le θ φ
    have hdiff : |ricciRPhi g R θ φ - OMA.P_mo_420454.ricLinRPhi g R θ φ| ≤ 9 * K / R ^ 3 := by
      unfold ricciRPhi OMA.P_mo_420454.ricLinRPhi
      rw [← Finset.sum_sub_distrib]
      have hre : ∀ i : Fin 3,
          (∑ j : Fin 3, ricci g (sphCoord R θ φ) i j * vecR θ φ i * vecPhi R θ φ j) -
          (∑ j : Fin 3, OMA.P_mo_420454.ricLin g (sphCoord R θ φ) i j * vecR θ φ i * vecPhi R θ φ j) =
          ∑ j : Fin 3, (ricci g (sphCoord R θ φ) i j - OMA.P_mo_420454.ricLin g (sphCoord R θ φ) i j) *
            vecR θ φ i * vecPhi R θ φ j := fun i => by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hre]
      calc |∑ i : Fin 3, ∑ j : Fin 3,
              (ricci g (sphCoord R θ φ) i j - OMA.P_mo_420454.ricLin g (sphCoord R θ φ) i j) *
                vecR θ φ i * vecPhi R θ φ j|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3,
              |(ricci g (sphCoord R θ φ) i j - OMA.P_mo_420454.ricLin g (sphCoord R θ φ) i j) *
                vecR θ φ i * vecPhi R θ φ j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (K / R ^ 3) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul]
            have h1 : |ricci g (sphCoord R θ φ) i j - OMA.P_mo_420454.ricLin g (sphCoord R θ φ) i j| ≤
                K / R ^ 4 := by
              have := hrem (sphCoord R θ φ) (by rw [hnorm]; exact hRR0) i j
              rwa [hnorm] at this
            have hvR : |vecR θ φ i| ≤ 1 := by
              fin_cases i
              · dsimp [vecR]; rw [abs_mul]
                exact mul_le_one₀ (Real.abs_sin_le_one θ) (abs_nonneg _) (Real.abs_cos_le_one φ)
              · dsimp [vecR]; rw [abs_mul]
                exact mul_le_one₀ (Real.abs_sin_le_one θ) (abs_nonneg _) (Real.abs_sin_le_one φ)
              · dsimp [vecR]; exact Real.abs_cos_le_one θ
            have hvP : |vecPhi R θ φ j| ≤ R := by
              fin_cases j
              · dsimp [vecPhi]; rw [abs_neg, abs_mul, abs_mul, abs_of_pos hR_pos]
                calc R * |Real.sin θ| * |Real.sin φ| ≤ R * 1 * 1 :=
                      mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hR_pos.le)
                        (Real.abs_sin_le_one φ) (abs_nonneg _) (by positivity)
                  _ = R := by ring
              · dsimp [vecPhi]; rw [abs_mul, abs_mul, abs_of_pos hR_pos]
                calc R * |Real.sin θ| * |Real.cos φ| ≤ R * 1 * 1 :=
                      mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hR_pos.le)
                        (Real.abs_cos_le_one φ) (abs_nonneg _) (by positivity)
                  _ = R := by ring
              · dsimp [vecPhi]; simp [hR_pos.le]
            calc _ ≤ (K / R ^ 4) * 1 * R :=
                  mul_le_mul (mul_le_mul h1 hvR (abs_nonneg _) (by positivity)) hvP (abs_nonneg _) (by positivity)
              _ = K / R ^ 3 := by field_simp
        _ = 9 * K / R ^ 3 := by simp; ring
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg R)]
    calc R ^ 2 * |ricciRPhi g R θ φ - OMA.P_mo_420454.ricLinRPhi g R θ φ| * |Real.sin θ|
        ≤ R ^ 2 * (9 * K / R ^ 3) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdiff (sq_nonneg R)) (Real.abs_sin_le_one θ)
            (abs_nonneg _) (by positivity)
      _ = 9 * K / R := by field_simp
  have hI_le : |I| ≤ 18 * Real.pi ^ 2 * K / R := by
    rw [hI_eq]
    have houter_le : ∀ θ ∈ Set.uIoc (0 : ℝ) Real.pi,
        ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
          R ^ 2 * (ricciRPhi g R θ φ - OMA.P_mo_420454.ricLinRPhi g R θ φ) * Real.sin θ‖ ≤
        2 * Real.pi * (9 * K / R) := fun θ _ => by
      calc ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
              R ^ 2 * (ricciRPhi g R θ φ - OMA.P_mo_420454.ricLinRPhi g R θ φ) * Real.sin θ‖
          ≤ (9 * K / R) * |2 * Real.pi - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const
              (fun φ _ => by simpa [Real.norm_eq_abs] using hpt θ φ)
        _ = 2 * Real.pi * (9 * K / R) := by
            rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; ring
    calc |∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
            R ^ 2 * (ricciRPhi g R θ φ - OMA.P_mo_420454.ricLinRPhi g R θ φ) * Real.sin θ|
        ≤ (2 * Real.pi * (9 * K / R)) * |Real.pi - 0| := by
          simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const houter_le
      _ = 18 * Real.pi ^ 2 * K / R := by
          rw [sub_zero, abs_of_pos Real.pi_pos]; ring
  have hR_big : 18 * Real.pi ^ 2 * K / |I| < R := by
    have : 18 * Real.pi ^ 2 * K / |I| + 1 ≤ R := le_max_right _ _
    linarith
  have hlt : 18 * Real.pi ^ 2 * K / R < |I| := by
    rw [div_lt_iff₀ hR_pos]
    have := (div_lt_iff₀ hI_pos).mp hR_big
    linarith
  linarith
