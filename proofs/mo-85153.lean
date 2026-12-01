import OMAStatements.S_mo_85153

open MeasureTheory Filter
open scoped ContDiff Topology BigOperators

section Helpers

private noncomputable def smulFlip (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] ℝ →L[ℝ] F :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).flip

private lemma smulFlip_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : F) (c : ℝ) : smulFlip F v c = c • v := rfl

private lemma smulFlip_precompL (G F : Type*) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (smulFlip F).precompL G = smulFlip (G →L[ℝ] F) := by
  ext T c
  simp [ContinuousLinearMap.precompL, smulFlip]

private lemma hasCompactSupport_iteratedFDeriv {G F : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) {f : G → F}
    (hcf : HasCompactSupport f) : HasCompactSupport (iteratedFDeriv ℝ k f) := by
  induction k with
  | zero =>
      have heq : iteratedFDeriv ℝ 0 f = (continuousMultilinearCurryFin0 ℝ G F).symm ∘ f := by
        ext x m; rfl
      rw [heq]
      exact hcf.comp_left (map_zero _)
  | succ k ih =>
      rw [iteratedFDeriv_succ_eq_comp_left]
      exact (ih.fderiv ℝ).comp_left
        (LinearIsometryEquiv.map_zero
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => G) F).symm)

private lemma iteratedFDeriv_eq_of_eqOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {V : Set E} (hV : IsOpen V)
    (heq : Set.EqOn f₁ f₂ V) (k : ℕ) :
    Set.EqOn (iteratedFDeriv ℝ k f₁) (iteratedFDeriv ℝ k f₂) V := by
  induction k with
  | zero =>
      intro x hx
      ext m
      exact heq hx
  | succ k ih =>
      intro x hx
      have h_ev : iteratedFDeriv ℝ k f₁ =ᶠ[nhds x] iteratedFDeriv ℝ k f₂ :=
        Filter.eventually_of_mem (hV.mem_nhds hx) ih
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      rw [h_ev.fderiv_eq]

private lemma convolution_map_left {G E E' : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (L : E →L[ℝ] E') {f : G → E} {g : G → ℝ}
    (hcf : HasCompactSupport f) (hf : Continuous f) (hg : LocallyIntegrable g μ) (x : G) :
    L (convolution f g (smulFlip E) μ x) = convolution (L ∘ f) g (smulFlip E') μ x := by
  rw [convolution_def, convolution_def]
  have hInt : Integrable (fun t => smulFlip E (f t) (g (x - t))) μ :=
    (hcf.convolutionExists_left (smulFlip E) hf hg x).integrable
  rw [← L.integral_comp_comm hInt]
  congr 1; ext t
  simp [smulFlip_apply, map_smul]

private lemma iteratedFDeriv_convolution_left_eq {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ G]
    {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) {f : G → F} {g : G → ℝ}
    (hcf : HasCompactSupport f) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : LocallyIntegrable g μ) :
    iteratedFDeriv ℝ k (convolution f g (smulFlip F) μ) =
      convolution (iteratedFDeriv ℝ k f) g (smulFlip _) μ := by
  induction k generalizing F with
  | zero =>
      ext x m
      have h0 : iteratedFDeriv ℝ 0 (convolution f g (smulFlip F) μ) x m =
          convolution f g (smulFlip F) μ x := by simp
      rw [h0]
      let I₀ : F →L[ℝ] (G [×0]→L[ℝ] F) :=
        (continuousMultilinearCurryFin0 ℝ G F).symm.toLinearIsometry.toContinuousLinearMap
      have hcomm := convolution_map_left I₀ hcf hf.continuous hg x
      have heq_fn : (I₀ ∘ f) = iteratedFDeriv ℝ 0 f := by
        ext t m'
        simp [I₀]
      rw [heq_fn] at hcomm
      have hm : (I₀ (convolution f g (smulFlip F) μ x)) m = convolution f g (smulFlip F) μ x := by
        simp [I₀]
      rw [← hm, hcomm]
  | succ k ih =>
      have ih_eq := ih hcf hf
      have hcs_k : HasCompactSupport (iteratedFDeriv ℝ k f) := hasCompactSupport_iteratedFDeriv k hcf
      have hcd_k : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ k f) :=
        hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by
          change (↑(⊤ : ℕ∞) : WithTop ℕ∞) + ↑(k : ℕ∞) ≤ ↑(⊤ : ℕ∞)
          rw [← WithTop.coe_add, top_add])
      have hcd_k1 : ContDiff ℝ 1 (iteratedFDeriv ℝ k f) :=
        hcd_k.of_le (WithTop.coe_le_coe.mpr le_top)
      have hcs_k1 : HasCompactSupport (iteratedFDeriv ℝ (k + 1) f) :=
        hasCompactSupport_iteratedFDeriv (k + 1) hcf
      ext x m
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih_eq]
      have hfderiv := (hcs_k.hasFDerivAt_convolution_left (smulFlip _) hcd_k1 hg x).fderiv
      rw [hfderiv, smulFlip_precompL]
      let E1 := G [×k]→L[ℝ] F
      let E2 := G →L[ℝ] E1
      let : NormedAddCommGroup E2 := inferInstance
      let : NormedSpace ℝ E2 := inferInstance
      let : ContinuousENorm E2 := SeminormedAddGroup.toContinuousENorm
      have hInt1 : Integrable (fun t => smulFlip E2
          (fderiv ℝ (iteratedFDeriv ℝ k f) t) (g (x - t))) μ :=
        ((hcs_k.fderiv ℝ).convolutionExists_left (smulFlip E2)
          (hcd_k1.continuous_fderiv (by norm_num)) hg x).integrable
      have hInt2 : Integrable (fun t => smulFlip (G [×k + 1]→L[ℝ] F)
          (iteratedFDeriv ℝ (k + 1) f t) (g (x - t))) μ :=
        (hcs_k1.convolutionExists_left (smulFlip _)
          (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)) hg x).integrable
      have hInt1_ev : Integrable (fun t => (smulFlip E2
          (fderiv ℝ (iteratedFDeriv ℝ k f) t) (g (x - t))) (m 0)) μ :=
        (ContinuousLinearMap.apply ℝ E1 (m 0)).integrable_comp hInt1
      change (convolution (fderiv ℝ (iteratedFDeriv ℝ k f)) g (smulFlip E2) μ x) (m 0) (Fin.tail m) = _
      rw [convolution_def, convolution_def]
      rw [ContinuousLinearMap.integral_apply hInt1 (m 0),
          ContinuousMultilinearMap.integral_apply hInt1_ev (Fin.tail m),
          ContinuousMultilinearMap.integral_apply hInt2 m]
      congr 1

end Helpers

section PolyFamily

private structure PolyFam (G : Type*) [TopologicalSpace G] (d : ℕ) where
  poly : G → MvPolynomial (Fin d) ℝ
  supp : Finset (Fin d →₀ ℕ)
  supp_subset : ∀ t, (poly t).support ⊆ supp
  cont_coeff : ∀ α, Continuous (fun t => (poly t).coeff α)

private noncomputable def PolyFam.const {G : Type*} [TopologicalSpace G] (d : ℕ)
    (c : G → ℝ) (hc : Continuous c) : PolyFam G d where
  poly t := MvPolynomial.C (c t)
  supp := {0}
  supp_subset t α hα := by
    rw [Finset.mem_singleton]
    by_contra h0
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, if_neg (Ne.symm h0)] at hα
    exact hα rfl
  cont_coeff α := by
    simp only [MvPolynomial.coeff_C]
    split_ifs
    · exact hc
    · exact continuous_const

private noncomputable def PolyFam.var (G : Type*) [TopologicalSpace G] (d : ℕ) (i : Fin d) :
    PolyFam G d where
  poly _ := MvPolynomial.X i
  supp := {Finsupp.single i 1}
  supp_subset _ α hα := by
    rw [Finset.mem_singleton]
    by_contra h0
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hα
    exact hα (if_neg (Ne.symm h0))
  cont_coeff _ := continuous_const

private noncomputable def PolyFam.sub {G : Type*} [TopologicalSpace G] {d : ℕ}
    (P Q : PolyFam G d) : PolyFam G d where
  poly t := P.poly t - Q.poly t
  supp := P.supp ∪ Q.supp
  supp_subset t α hα := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub] at hα
    rw [Finset.mem_union]
    by_contra h
    rw [not_or] at h
    have h1 : (P.poly t).coeff α = 0 := MvPolynomial.notMem_support_iff.mp fun m => h.1 (P.supp_subset t m)
    have h2 : (Q.poly t).coeff α = 0 := MvPolynomial.notMem_support_iff.mp fun m => h.2 (Q.supp_subset t m)
    rw [h1, h2, sub_zero] at hα
    exact hα rfl
  cont_coeff α := by
    simp only [MvPolynomial.coeff_sub]
    exact (P.cont_coeff α).sub (Q.cont_coeff α)

private noncomputable def PolyFam.add {G : Type*} [TopologicalSpace G] {d : ℕ}
    (P Q : PolyFam G d) : PolyFam G d where
  poly t := P.poly t + Q.poly t
  supp := P.supp ∪ Q.supp
  supp_subset t α hα := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add] at hα
    rw [Finset.mem_union]
    by_contra h
    rw [not_or] at h
    have h1 : (P.poly t).coeff α = 0 := MvPolynomial.notMem_support_iff.mp fun m => h.1 (P.supp_subset t m)
    have h2 : (Q.poly t).coeff α = 0 := MvPolynomial.notMem_support_iff.mp fun m => h.2 (Q.supp_subset t m)
    rw [h1, h2, add_zero] at hα
    exact hα rfl
  cont_coeff α := by
    simp only [MvPolynomial.coeff_add]
    exact (P.cont_coeff α).add (Q.cont_coeff α)

private noncomputable def PolyFam.mul {G : Type*} [TopologicalSpace G] {d : ℕ}
    (P Q : PolyFam G d) : PolyFam G d where
  poly t := P.poly t * Q.poly t
  supp := (P.supp ×ˢ Q.supp).image (fun p => p.1 + p.2)
  supp_subset t α hα := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hα
    obtain ⟨⟨β, γ⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    rw [Finset.mem_image]
    refine ⟨(β, γ), Finset.mem_product.mpr ⟨P.supp_subset t ?_, Q.supp_subset t ?_⟩, ?_⟩
    · rw [MvPolynomial.mem_support_iff]
      intro h0; rw [h0, zero_mul] at hne; exact hne rfl
    · rw [MvPolynomial.mem_support_iff]
      intro h0; rw [h0, mul_zero] at hne; exact hne rfl
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
  cont_coeff α := by
    classical
    simp only [MvPolynomial.coeff_mul]
    exact continuous_finsetSum _ fun p _ => (P.cont_coeff p.1).mul (Q.cont_coeff p.2)

private noncomputable def PolyFam.pow {G : Type*} [TopologicalSpace G] {d : ℕ}
    (P : PolyFam G d) : ℕ → PolyFam G d
  | 0 => PolyFam.const d (fun _ => 1) continuous_const
  | n + 1 => (PolyFam.pow P n).mul P

private lemma PolyFam.pow_poly {G : Type*} [TopologicalSpace G] {d : ℕ}
    (P : PolyFam G d) (n : ℕ) (t : G) : (P.pow n).poly t = (P.poly t) ^ n := by
  induction n with
  | zero => simp [PolyFam.pow, PolyFam.const]
  | succ n ih => simp [PolyFam.pow, PolyFam.mul, ih, pow_succ]

private noncomputable def PolyFam.finSum {G : Type*} [TopologicalSpace G] {d : ℕ} :
    ∀ m : ℕ, (Fin m → PolyFam G d) → PolyFam G d
  | 0, _ => PolyFam.const d (fun _ => 0) continuous_const
  | m + 1, f => (PolyFam.finSum m (fun i => f i.castSucc)).add (f (Fin.last m))

private lemma PolyFam.finSum_poly {G : Type*} [TopologicalSpace G] {d : ℕ} :
    ∀ (m : ℕ) (f : Fin m → PolyFam G d) (t : G),
      (PolyFam.finSum m f).poly t = ∑ i : Fin m, (f i).poly t
  | 0, _, _ => by simp [PolyFam.finSum, PolyFam.const]
  | m + 1, f, t => by
      simp only [PolyFam.finSum, PolyFam.add, Fin.sum_univ_castSucc]
      rw [PolyFam.finSum_poly m]

private lemma PolyFam.integral_eval {d : ℕ}
    (P : PolyFam (EuclideanSpace ℝ (Fin d)) d)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) (hh_cont : Continuous h) (hh_cs : HasCompactSupport h) :
    ∃ Q : MvPolynomial (Fin d) ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
      MvPolynomial.eval x.ofLp Q = ∫ t, h t * MvPolynomial.eval x.ofLp (P.poly t) := by
  classical
  refine ⟨∑ α ∈ P.supp, MvPolynomial.monomial α (∫ t, h t * (P.poly t).coeff α), fun x => ?_⟩
  simp only [map_sum, MvPolynomial.eval_monomial]
  have hint : ∀ α, Integrable (fun t => h t * (P.poly t).coeff α) volume := by
    intro α
    refine (hh_cont.mul (P.cont_coeff α)).integrable_of_hasCompactSupport ?_
    exact hh_cs.mul_right
  have hint_prod : ∀ α, Integrable (fun t => h t * ((P.poly t).coeff α * α.prod fun n e => x.ofLp n ^ e)) volume := by
    intro α
    have := (hint α).mul_const (α.prod fun n e => x.ofLp n ^ e)
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    ring
  calc ∑ α ∈ P.supp, (∫ t, h t * (P.poly t).coeff α) * (α.prod fun n e => x.ofLp n ^ e)
      = ∑ α ∈ P.supp, ∫ t, h t * ((P.poly t).coeff α * α.prod fun n e => x.ofLp n ^ e) := by
        congr 1; ext α
        rw [← integral_mul_const]
        congr 1; ext t; ring
    _ = ∫ t, ∑ α ∈ P.supp, h t * ((P.poly t).coeff α * α.prod fun n e => x.ofLp n ^ e) :=
        (integral_finsetSum _ fun α _ => hint_prod α).symm
    _ = ∫ t, h t * MvPolynomial.eval x.ofLp (P.poly t) := by
        congr 1; ext t
        rw [← Finset.mul_sum]
        congr 1
        rw [MvPolynomial.eval_eq']
        have hprod : ∀ α : Fin d →₀ ℕ, (α.prod fun n e => x.ofLp n ^ e) = ∏ i, x.ofLp i ^ α i :=
          fun α => Finsupp.prod_fintype _ _ (fun _ => pow_zero _)
        simp_rw [hprod]
        symm
        refine Finset.sum_subset (P.supp_subset t) fun α _ hα => ?_
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_mul]

end PolyFamily

theorem OMA.solution : type_of% @OMA.S_mo_85153.main := by
  classical
  intro d f U K hU hf_cd hK hKU
  -- Step 1: Smooth cutoff χ = 1 on a neighborhood of K, tsupport χ ⊆ U
  have h_bump : ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ∀ x ∈ V, χ x = 1 := by
    choose φ hφ_ts hφ_cs hφ_cd hφ_rng hφ_one using fun x : K =>
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds (hKU x.2))
    let openSet : K → Set (EuclideanSpace ℝ (Fin d)) := fun x => { y | 1 / 2 < φ x y }
    have h_open : ∀ x : K, IsOpen (openSet x) := fun x =>
      isOpen_lt continuous_const (hφ_cd x).continuous
    have h_cov : K ⊆ ⋃ x : K, openSet x := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, by simp only [openSet, Set.mem_ofPred_eq, hφ_one ⟨y, hy⟩]; norm_num⟩
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover openSet h_open h_cov
    let S : EuclideanSpace ℝ (Fin d) → ℝ := ∑ x ∈ s, φ x
    have hS_apply : ∀ y, S y = ∑ x ∈ s, φ x y := fun y => Finset.sum_apply y s φ
    have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S := by
      have h := ContDiff.sum (s := s) fun x _ => hφ_cd x
      convert h using 1
      ext y
      exact hS_apply y
    have hS_cs : HasCompactSupport S :=
      HasCompactSupport.finset_sum fun x _ => hφ_cs x
    have hS_ts : tsupport S ⊆ U := by
      let T : Set (EuclideanSpace ℝ (Fin d)) := ⋃ x ∈ s, tsupport (φ x)
      have hsub : Function.support S ⊆ T := by
        intro y hy
        rw [Function.mem_support, hS_apply] at hy
        by_contra hnot
        apply hy
        refine Finset.sum_eq_zero fun x hx => ?_
        exact Function.notMem_support.mp fun m => hnot (Set.mem_biUnion hx (subset_tsupport _ m))
      have hclosed : IsClosed T := s.finite_toSet.isClosed_biUnion fun x _ => isClosed_tsupport _
      refine (closure_minimal hsub hclosed).trans ?_
      intro y hy
      simp only [T, Set.mem_iUnion, exists_prop] at hy
      obtain ⟨x, _, hx⟩ := hy
      exact hφ_ts x hx
    have hS_nonneg : ∀ y, 0 ≤ S y := fun y => by
      rw [hS_apply]
      exact Finset.sum_nonneg fun x _ => (hφ_rng x (Set.mem_range_self y)).1
    let χ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => Real.smoothTransition (4 * S y - 1)
    have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul hS_cd).sub contDiff_const)
    have hχ_ts : tsupport χ ⊆ tsupport S := by
      apply closure_minimal
      · intro y hy
        rw [Function.mem_support] at hy
        by_contra hnot
        have hS0 : S y = 0 := Function.notMem_support.mp fun m => hnot (subset_tsupport S m)
        apply hy
        simp only [χ, hS0, mul_zero, zero_sub]
        exact Real.smoothTransition.zero_of_nonpos (by norm_num)
      · exact isClosed_tsupport S
    refine ⟨χ, hχ_cd, ?_, hχ_ts.trans hS_ts, { y | 1 / 2 < S y } ∩ U, ?_, ?_, Set.inter_subset_right, ?_⟩
    · exact HasCompactSupport.of_support_subset_isCompact hS_cs.isCompact
        ((subset_tsupport χ).trans hχ_ts)
    · exact (isOpen_lt continuous_const hS_cd.continuous).inter hU
    · intro y hy
      refine ⟨?_, hKU hy⟩
      have hcov := hs hy
      simp only [Set.mem_iUnion, exists_prop] at hcov
      obtain ⟨x, hxs, hx_open⟩ := hcov
      have hle : φ x y ≤ S y := by
        rw [hS_apply]
        exact Finset.single_le_sum (fun x' _ => (hφ_rng x' (Set.mem_range_self y)).1) hxs
      exact lt_of_lt_of_le hx_open hle
    · intro y hy
      simp only [χ]
      have hy1 : 1 / 2 < S y := hy.1
      exact Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, V, hV_open, hKV, hVU, hχ_one⟩ := h_bump
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x => χ x * f x
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxU : x ∈ U
    · exact ((hχ_cd.contDiffAt).mul ((hf_cd.contDiffAt (hU.mem_nhds hxU)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    · have hx_not : x ∈ (tsupport χ)ᶜ := fun m => hxU (hχ_ts m)
      have h_ev : g =ᶠ[nhds x] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx_not] with y hy
        have hχ0 : χ y = 0 := Function.notMem_support.mp fun m => hy (subset_tsupport χ m)
        simp [g, hχ0]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq h_ev
  have hg_cs : HasCompactSupport g := hχ_cs.mul_right
  have hg_eq : Set.EqOn g f V := fun x hx => by simp [g, hχ_one x hx]
  have hgf_k : ∀ (k : ℕ), Set.EqOn (iteratedFDeriv ℝ k g) (iteratedFDeriv ℝ k f) K := fun k =>
    (iteratedFDeriv_eq_of_eqOn hV_open hg_eq k).mono hKV
  -- Step 2: Radius R > 0 with tsupport g ∪ K ⊆ ball 0 R, M = 2 * R + 1
  obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport g ∪ K ⊆ Metric.ball 0 R := by
    obtain ⟨R₀, hR₀⟩ := (hg_cs.isCompact.union hK).isBounded.subset_ball 0
    refine ⟨max R₀ 1, by positivity, hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  let M : ℝ := 2 * R + 1
  have hM_pos : 0 < M := by positivity
  let Q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n z => (1 - ‖z‖ ^ 2 / M ^ 2) ^ n
  have hQ_cont : ∀ n, Continuous (Q n) := fun n =>
    (continuous_const.sub ((continuous_norm.pow 2).div_const _)).pow n
  have hQ_nonneg : ∀ n z, z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M → 0 ≤ Q n z := by
    intro n z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h1 : ‖z‖ ^ 2 / M ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hM_pos 2)]
      exact sq_le_sq' (by linarith [norm_nonneg z]) hz.le
    exact pow_nonneg (by linarith) n
  let I : ℕ → ℝ := fun n => ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M, Q n z
  have hI_pos : ∀ n, 0 < I n := by
    intro n
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M / 2) ⊆ Metric.ball 0 M :=
      Metric.ball_subset_ball (by linarith)
    have h_int_M : IntegrableOn (Q n) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M) volume :=
      (hQ_cont n).continuousOn.integrableOn_compact (isCompact_closedBall 0 M) |>.mono_set Metric.ball_subset_closedBall
    have h_int_half : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => (3 / 4 : ℝ) ^ n)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M / 2)) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have h_le : ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M / 2), (3 / 4 : ℝ) ^ n ≤ I n := by
      calc ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M / 2), (3 / 4 : ℝ) ^ n
          ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M / 2), Q n z := by
            refine setIntegral_mono_on h_int_half (h_int_M.mono_set hball_sub) measurableSet_ball fun z hz => ?_
            rw [Metric.mem_ball, dist_zero_right] at hz
            have h1 : ‖z‖ ^ 2 / M ^ 2 ≤ 1 / 4 := by
              rw [div_le_div_iff₀ (pow_pos hM_pos 2) (by norm_num)]
              have : ‖z‖ ^ 2 ≤ (M / 2) ^ 2 := sq_le_sq' (by linarith [norm_nonneg z]) hz.le
              linarith
            exact pow_le_pow_left₀ (by norm_num) (by linarith) n
        _ ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M, Q n z :=
            setIntegral_mono_set h_int_M
              (ae_restrict_of_forall_mem measurableSet_ball fun z hz => hQ_nonneg n z hz)
              hball_sub.eventuallyLE
    have h_vol : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M / 2))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
    have h_const_val : ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M / 2), (3 / 4 : ℝ) ^ n =
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M / 2))).toReal * (3 / 4 : ℝ) ^ n := by
      simp [Measure.real_def]
    have h_mul : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (M / 2))).toReal * (3 / 4 : ℝ) ^ n :=
      mul_pos h_vol (pow_pos (by norm_num : (0 : ℝ) < 3 / 4) n)
    linarith [h_le, h_const_val, h_mul]
  let Kn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n =>
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M).indicator (fun z => (I n)⁻¹ * Q n z)
  have hKn_nonneg : ∀ n z, 0 ≤ Kn n z := by
    intro n z
    unfold Kn
    rw [Set.indicator_apply]
    split_ifs with hz
    · exact mul_nonneg (inv_nonneg.mpr (hI_pos n).le) (hQ_nonneg n z hz)
    · exact le_rfl
  have hKn_loc : ∀ n, LocallyIntegrable (Kn n) volume := fun n =>
    (continuous_const.mul (hQ_cont n)).locallyIntegrable.indicator measurableSet_ball
  have hKn_int : ∀ n, Integrable (Kn n) volume := by
    intro n
    rw [integrable_indicator_iff measurableSet_ball]
    exact ((continuous_const.mul (hQ_cont n)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 M)).mono_set Metric.ball_subset_closedBall
  have hKn_integral : ∀ n, ∫ z, Kn n z = 1 := by
    intro n
    unfold Kn
    rw [integral_indicator measurableSet_ball, integral_const_mul]
    change (I n)⁻¹ * I n = 1
    exact inv_mul_cancel₀ (hI_pos n).ne'
  -- Step 3: Polynomial family for g_n on ball 0 R
  have h_poly : ∀ n : ℕ, ∃ p_n : MvPolynomial (Fin d) ℝ,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        MvPolynomial.eval x.ofLp p_n = convolution g (Kn n) (smulFlip ℝ) volume x := by
    intro n
    let termFam : Fin d → PolyFam (EuclideanSpace ℝ (Fin d)) d := fun i =>
      (PolyFam.var (EuclideanSpace ℝ (Fin d)) d i |>.sub
        (PolyFam.const d (fun t => t.ofLp i) (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i))).pow 2
    let normSqFam : PolyFam (EuclideanSpace ℝ (Fin d)) d :=
      PolyFam.finSum d termFam
    have h_normSq_eval : ∀ x t : EuclideanSpace ℝ (Fin d),
        MvPolynomial.eval x.ofLp (normSqFam.poly t) = ‖x - t‖ ^ 2 := by
      intro x t
      simp only [normSqFam, PolyFam.finSum_poly, map_sum]
      rw [PiLp.norm_sq_eq_of_L2]
      congr 1; ext i
      simp [termFam, PolyFam.pow_poly, PolyFam.sub, PolyFam.var, PolyFam.const,
        Real.norm_eq_abs, sq_abs]
    let kerFam : PolyFam (EuclideanSpace ℝ (Fin d)) d :=
      ((PolyFam.const d (fun _ => 1) continuous_const).sub
        ((PolyFam.const d (fun _ => (M ^ 2)⁻¹) continuous_const).mul normSqFam)).pow n
    have h_ker_eval : ∀ x t : EuclideanSpace ℝ (Fin d),
        MvPolynomial.eval x.ofLp (kerFam.poly t) = Q n (x - t) := by
      intro x t
      simp only [kerFam, PolyFam.pow_poly, map_pow, PolyFam.sub, PolyFam.mul, PolyFam.const,
        map_sub, map_mul, MvPolynomial.eval_C, h_normSq_eval x t]
      unfold Q
      ring_nf
    obtain ⟨p_n, hp_n⟩ := PolyFam.integral_eval kerFam (fun t => g t * (I n)⁻¹)
      (hg_cd.continuous.mul continuous_const) hg_cs.mul_right
    refine ⟨p_n, fun x hx => ?_⟩
    rw [hp_n x, convolution_def]
    congr 1; ext t
    simp only [smulFlip_apply, smul_eq_mul]
    by_cases ht : t ∈ tsupport g
    · have ht_ball : t ∈ Metric.ball 0 R := hR_sub (Set.mem_union_left K ht)
      have hxt : x - t ∈ Metric.ball 0 M := by
        rw [Metric.mem_ball, dist_zero_right] at hx ht_ball ⊢
        calc ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le x t
          _ < R + R := add_lt_add hx ht_ball
          _ < M := by unfold M; linarith
      simp only [Kn, Set.indicator_of_mem hxt, h_ker_eval]
      ring
    · have hg0 : g t = 0 := Function.notMem_support.mp fun m => ht (subset_tsupport g m)
      simp [hg0]
  choose p hp_eq using h_poly
  refine ⟨p, fun k => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- Step 4: Uniform convergence of k-th derivative
  have h_eq_deriv : ∀ n, Set.EqOn (iteratedFDeriv ℝ k (fun y => MvPolynomial.eval y.ofLp (p n)))
      (convolution (iteratedFDeriv ℝ k g) (Kn n) (smulFlip _) volume) K := by
    intro n x hx
    have h1 := iteratedFDeriv_eq_of_eqOn Metric.isOpen_ball (hp_eq n) k (hR_sub (Set.mem_union_right _ hx))
    rw [h1, iteratedFDeriv_convolution_left_eq k hg_cs hg_cd (hKn_loc n)]
  let gk := iteratedFDeriv ℝ k g
  have hgk_cont : Continuous gk := hg_cd.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
  have hgk_cs : HasCompactSupport gk := hasCompactSupport_iteratedFDeriv k hg_cs
  have hgk_uc : UniformContinuous gk := hgk_cs.uniformContinuous_of_continuous hgk_cont
  obtain ⟨C, hC_pos, hC⟩ : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖gk z‖ ≤ C := by
    obtain ⟨C₀, hC₀⟩ := hgk_cs.isCompact.bddAbove_image hgk_cont.norm.continuousOn
    refine ⟨max C₀ 1, by positivity, fun z => ?_⟩
    by_cases hz : z ∈ tsupport gk
    · exact le_trans (hC₀ (Set.mem_image_of_mem _ hz)) (le_max_left _ _)
    · have hz0 : gk z = 0 := Function.notMem_support.mp fun m => hz (subset_tsupport gk m)
      rw [hz0, norm_zero]; positivity
  rw [Metric.uniformContinuous_iff] at hgk_uc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hgk_uc (ε / 2) (half_pos hε)
  let δ := min δ₀ (M / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_M : δ < M := by linarith [min_le_right δ₀ (M / 2)]
  -- Exponential decay of tail integral of Kn
  let q_ratio : ℝ := (1 - δ ^ 2 / M ^ 2) / (1 - δ ^ 2 / (4 * M ^ 2))
  have hq_nonneg : 0 ≤ q_ratio := by
    have h1 : 0 ≤ 1 - δ ^ 2 / M ^ 2 := by
      rw [sub_nonneg, div_le_one (pow_pos hM_pos 2)]
      exact sq_le_sq' (by linarith) hδ_lt_M.le
    have h2 : 0 < 1 - δ ^ 2 / (4 * M ^ 2) := by
      rw [sub_pos, div_lt_one (by positivity)]
      nlinarith
    exact div_nonneg h1 h2.le
  have hq_lt_one : q_ratio < 1 := by
    have h2 : 0 < 1 - δ ^ 2 / (4 * M ^ 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    rw [div_lt_one h2]
    have : 0 < δ ^ 2 / M ^ 2 - δ ^ 2 / (4 * M ^ 2) := by
      have : δ ^ 2 / M ^ 2 = 4 * (δ ^ 2 / (4 * M ^ 2)) := by ring
      have : 0 < δ ^ 2 / (4 * M ^ 2) := by positivity
      linarith
    linarith
  let V_M := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M)).toReal
  let V_half := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2))).toReal
  have hV_half_pos : 0 < V_half :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
  have h_tend : Tendsto (fun n : ℕ => 2 * C * (V_M / V_half * q_ratio ^ n)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).const_mul (V_M / V_half)
    have ht2 := ht.const_mul (2 * C)
    simpa [mul_zero] using ht2
  obtain ⟨N, hN⟩ := (h_tend.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine eventually_atTop.mpr ⟨N, fun n hn x hx => ?_⟩
  rw [dist_comm, h_eq_deriv n hx, ← hgf_k k hx]
  have h_conv_eq : convolution gk (Kn n) (smulFlip _) volume x - gk x =
      ∫ t, Kn n t • (gk (x - t) - gk x) := by
    rw [convolution_eq_swap]
    have hInt1 : Integrable (fun t => Kn n t • gk (x - t)) volume := by
      refine Integrable.mono' ((hKn_int n).const_mul C)
        ((hKn_int n).aestronglyMeasurable.smul
          (hgk_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_smul, Real.norm_of_nonneg (hKn_nonneg n t)]
      calc Kn n t * ‖gk (x - t)‖ ≤ Kn n t * C := mul_le_mul_of_nonneg_left (hC _) (hKn_nonneg n t)
        _ = C * Kn n t := mul_comm _ _
    have hInt2 : Integrable (fun t => Kn n t • gk x) volume := (hKn_int n).smul_const (gk x)
    have h_gkx : gk x = ∫ t, Kn n t • gk x := by
      rw [integral_smul_const, hKn_integral n, one_smul]
    conv_lhs => rhs; rw [h_gkx]
    simp only [smulFlip_apply]
    rw [← integral_sub hInt1 hInt2]
    congr 1; ext t
    simp [smul_sub]
  rw [dist_eq_norm, h_conv_eq]
  have h_int_bound : ‖∫ t, Kn n t • (gk (x - t) - gk x)‖ ≤
      ∫ t, ((ε / 2) * Kn n t + (2 * C) * (Metric.ball 0 M \ Metric.ball 0 δ).indicator (Kn n) t) := by
    have h_norm_le : ‖∫ t, Kn n t • (gk (x - t) - gk x)‖ ≤
        ∫ t, ‖Kn n t • (gk (x - t) - gk x)‖ := norm_integral_le_integral_norm _
    refine le_trans h_norm_le (integral_mono ?_ ?_ fun t => ?_)
    · refine Integrable.mono' ((hKn_int n).const_mul (2 * C))
        (((hKn_int n).aestronglyMeasurable.smul
          ((hgk_cont.comp (continuous_const.sub continuous_id)).sub continuous_const).aestronglyMeasurable).norm)
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_norm, norm_smul, Real.norm_of_nonneg (hKn_nonneg n t)]
      have hsub : ‖gk (x - t) - gk x‖ ≤ 2 * C := by
        calc ‖gk (x - t) - gk x‖ ≤ ‖gk (x - t)‖ + ‖gk x‖ := norm_sub_le _ _
          _ ≤ C + C := add_le_add (hC _) (hC _)
          _ = 2 * C := by ring
      calc Kn n t * ‖gk (x - t) - gk x‖ ≤ Kn n t * (2 * C) :=
            mul_le_mul_of_nonneg_left hsub (hKn_nonneg n t)
        _ = 2 * C * Kn n t := mul_comm _ _
    · refine ((hKn_int n).const_mul (ε / 2)).add ?_
      refine ((hKn_int n).indicator (measurableSet_ball.diff measurableSet_ball)).const_mul (2 * C)
    · rw [norm_smul, Real.norm_of_nonneg (hKn_nonneg n t)]
      by_cases ht_ball : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M
      · by_cases ht_d : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ
        · have hdist : dist (x - t) x < δ₀ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            rw [Metric.mem_ball, dist_zero_right] at ht_d
            exact lt_of_lt_of_le ht_d (min_le_left _ _)
          have hgk_diff : ‖gk (x - t) - gk x‖ ≤ ε / 2 := by
            rw [← dist_eq_norm]
            exact (hδ₀ hdist).le
          have hind_nn : 0 ≤ (2 * C) * (Metric.ball 0 M \ Metric.ball 0 δ).indicator (Kn n) t := by
            refine mul_nonneg (by positivity) ?_
            rw [Set.indicator_apply]; split_ifs <;> [exact hKn_nonneg n t; exact le_rfl]
          calc Kn n t * ‖gk (x - t) - gk x‖ ≤ Kn n t * (ε / 2) :=
                mul_le_mul_of_nonneg_left hgk_diff (hKn_nonneg n t)
            _ = (ε / 2) * Kn n t := mul_comm _ _
            _ ≤ (ε / 2) * Kn n t + (2 * C) * (Metric.ball 0 M \ Metric.ball 0 δ).indicator (Kn n) t :=
              le_add_of_nonneg_right hind_nn
        · have hmem : t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M \ Metric.ball 0 δ := ⟨ht_ball, ht_d⟩
          rw [Set.indicator_of_mem hmem]
          have hsub : ‖gk (x - t) - gk x‖ ≤ 2 * C := by
            calc ‖gk (x - t) - gk x‖ ≤ ‖gk (x - t)‖ + ‖gk x‖ := norm_sub_le _ _
              _ ≤ C + C := add_le_add (hC _) (hC _)
              _ = 2 * C := by ring
          have h_first : 0 ≤ (ε / 2) * Kn n t := mul_nonneg (by positivity) (hKn_nonneg n t)
          calc Kn n t * ‖gk (x - t) - gk x‖ ≤ Kn n t * (2 * C) :=
                mul_le_mul_of_nonneg_left hsub (hKn_nonneg n t)
            _ = 2 * C * Kn n t := mul_comm _ _
            _ ≤ (ε / 2) * Kn n t + 2 * C * Kn n t := le_add_of_nonneg_left h_first
      · have hKn0 : Kn n t = 0 := Set.indicator_of_notMem ht_ball _
        rw [hKn0, zero_mul, mul_zero, zero_add]
        rw [Set.indicator_apply]
        split_ifs with hm
        · exact absurd hm.1 ht_ball
        · norm_num
  have h_tail : ∫ t, (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M \ Metric.ball 0 δ).indicator (Kn n) t ≤
      V_M / V_half * q_ratio ^ n := by
    rw [integral_indicator (measurableSet_ball.diff measurableSet_ball)]
    have h_on_tail : ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M \ Metric.ball 0 δ, Kn n t ≤
        V_M * ((I n)⁻¹ * (1 - δ ^ 2 / M ^ 2) ^ n) := by
      have h_int_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => (I n)⁻¹ * (1 - δ ^ 2 / M ^ 2) ^ n)
          (Metric.ball 0 M \ Metric.ball 0 δ) volume :=
        integrableOn_const (hs := ((measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := M)).trans_le'
          (measure_mono Set.sdiff_subset)).ne)
      have h_int_Kn : IntegrableOn (Kn n) (Metric.ball 0 M \ Metric.ball 0 δ) volume :=
        (hKn_int n).integrableOn
      have h1 : ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M \ Metric.ball 0 δ, Kn n t ≤
          ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M \ Metric.ball 0 δ,
            (I n)⁻¹ * (1 - δ ^ 2 / M ^ 2) ^ n := by
        refine setIntegral_mono_on h_int_Kn h_int_const (measurableSet_ball.diff measurableSet_ball)
          fun t ht => ?_
        change (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M).indicator (fun z => (I n)⁻¹ * Q n z) t ≤ _
        rw [Set.indicator_of_mem ht.1]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hI_pos n).le)
        have ht_ge : δ ≤ ‖t‖ := by
          have := ht.2
          rwa [Metric.mem_ball, dist_zero_right, not_lt] at this
        have ht_sq : δ ^ 2 ≤ ‖t‖ ^ 2 := sq_le_sq' (by linarith) ht_ge
        have h_base_nn : 0 ≤ 1 - ‖t‖ ^ 2 / M ^ 2 := by
          have ht_lt : ‖t‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using ht.1
          rw [sub_nonneg, div_le_one (pow_pos hM_pos 2)]
          exact sq_le_sq' (by linarith [norm_nonneg t]) ht_lt.le
        exact pow_le_pow_left₀ h_base_nn (by gcongr) n
      have h_vol_le : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M \ Metric.ball 0 δ)).toReal ≤ V_M :=
        ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)
      have h_c_nn : 0 ≤ (I n)⁻¹ * (1 - δ ^ 2 / M ^ 2) ^ n := by
        refine mul_nonneg (inv_nonneg.mpr (hI_pos n).le) (pow_nonneg ?_ n)
        rw [sub_nonneg, div_le_one (pow_pos hM_pos 2)]
        exact sq_le_sq' (by linarith) hδ_lt_M.le
      calc ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M \ Metric.ball 0 δ, Kn n t
          ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M \ Metric.ball 0 δ)).toReal *
              ((I n)⁻¹ * (1 - δ ^ 2 / M ^ 2) ^ n) := by
            simpa [setIntegral_const, Measure.real_def] using h1
        _ ≤ V_M * ((I n)⁻¹ * (1 - δ ^ 2 / M ^ 2) ^ n) := mul_le_mul_of_nonneg_right h_vol_le h_c_nn
    have h_I_lb : V_half * (1 - δ ^ 2 / (4 * M ^ 2)) ^ n ≤ I n := by
      have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2) ⊆ Metric.ball 0 M :=
        Metric.ball_subset_ball (by linarith)
      have h_int_M : IntegrableOn (Q n) (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M) volume :=
        ((hQ_cont n).continuousOn.integrableOn_compact (isCompact_closedBall 0 M)).mono_set
          Metric.ball_subset_closedBall
      have h_int_half : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) => (1 - δ ^ 2 / (4 * M ^ 2)) ^ n)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2)) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have h1 : ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2), (1 - δ ^ 2 / (4 * M ^ 2)) ^ n ≤
          ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M, Q n z := by
        calc ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2), (1 - δ ^ 2 / (4 * M ^ 2)) ^ n
            ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2), Q n z := by
              refine setIntegral_mono_on h_int_half (h_int_M.mono_set hball_sub) measurableSet_ball
                fun z hz => ?_
              rw [Metric.mem_ball, dist_zero_right] at hz
              have hz_sq : ‖z‖ ^ 2 ≤ δ ^ 2 / 4 := by
                have := sq_le_sq' (by linarith [norm_nonneg z]) hz.le
                linarith
              have h_base_nn : 0 ≤ 1 - δ ^ 2 / (4 * M ^ 2) := by
                rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
              refine pow_le_pow_left₀ h_base_nn ?_ n
              have : ‖z‖ ^ 2 / M ^ 2 ≤ δ ^ 2 / (4 * M ^ 2) := by
                rw [div_le_div_iff₀ (pow_pos hM_pos 2) (by positivity)]
                nlinarith
              linarith
          _ ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M, Q n z :=
              setIntegral_mono_set h_int_M
                (ae_restrict_of_forall_mem measurableSet_ball fun z hz => hQ_nonneg n z hz)
                hball_sub.eventuallyLE
      simpa [setIntegral_const, Measure.real_def] using h1
    have h_base_pos : 0 < 1 - δ ^ 2 / (4 * M ^ 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; nlinarith
    have h_I_inv_le : (I n)⁻¹ ≤ (V_half * (1 - δ ^ 2 / (4 * M ^ 2)) ^ n)⁻¹ :=
      inv_anti₀ (mul_pos hV_half_pos (pow_pos h_base_pos n)) h_I_lb
    have h_num_nn : 0 ≤ (1 - δ ^ 2 / M ^ 2) ^ n := by
      refine pow_nonneg ?_ n
      rw [sub_nonneg, div_le_one (pow_pos hM_pos 2)]
      exact sq_le_sq' (by linarith) hδ_lt_M.le
    calc ∫ t in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) M \ Metric.ball 0 δ, Kn n t
        ≤ V_M * ((I n)⁻¹ * (1 - δ ^ 2 / M ^ 2) ^ n) := h_on_tail
      _ ≤ V_M * ((V_half * (1 - δ ^ 2 / (4 * M ^ 2)) ^ n)⁻¹ * (1 - δ ^ 2 / M ^ 2) ^ n) := by
          gcongr
      _ = V_M / V_half * q_ratio ^ n := by
          change V_M * ((V_half * (1 - δ ^ 2 / (4 * M ^ 2)) ^ n)⁻¹ * (1 - δ ^ 2 / M ^ 2) ^ n) =
            V_M / V_half * ((1 - δ ^ 2 / M ^ 2) / (1 - δ ^ 2 / (4 * M ^ 2))) ^ n
          rw [mul_inv, div_pow, div_eq_mul_inv, div_eq_mul_inv]
          ring
  have h_sum_int : ∫ t, ((ε / 2) * Kn n t +
      (2 * C) * (Metric.ball 0 M \ Metric.ball 0 δ).indicator (Kn n) t) =
      (ε / 2) * (∫ t, Kn n t) +
      (2 * C) * ∫ t, (Metric.ball 0 M \ Metric.ball 0 δ).indicator (Kn n) t := by
    rw [integral_add ((hKn_int n).const_mul (ε / 2))
      (((hKn_int n).indicator (measurableSet_ball.diff measurableSet_ball)).const_mul (2 * C)),
      integral_const_mul, integral_const_mul]
  have hN_n := hN n hn
  calc ‖∫ t, Kn n t • (gk (x - t) - gk x)‖
      ≤ ∫ t, ((ε / 2) * Kn n t +
          (2 * C) * (Metric.ball 0 M \ Metric.ball 0 δ).indicator (Kn n) t) := h_int_bound
    _ = (ε / 2) + (2 * C) * ∫ t, (Metric.ball 0 M \ Metric.ball 0 δ).indicator (Kn n) t := by
        rw [h_sum_int, hKn_integral n, mul_one]
    _ ≤ ε / 2 + 2 * C * (V_M / V_half * q_ratio ^ n) := by gcongr
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε
