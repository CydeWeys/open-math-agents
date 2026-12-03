import OMAStatements.S_mo_176074

/-! Disproof of MathOverflow 176074 in dimension `n = 2`.
Take `U = {p : Fin 2 → ℂ | p 1 ≠ exp (p 0)}`. `U` is open and holomorphically convex
(via coordinate projections and `(p 1 - exp (p 0))⁻¹`), hence open Stein.
Using `ℂ[z, w] ≃ (ℂ[z])[w]` and `FractionRing (ℂ[z])[w]`, any rational function holomorphic
on `U` has denominator free of `w` (by Cauchy root bounds for large real `z`) and free of `z`,
so `R(U)` consists only of polynomials. Thus `(p 1 - exp (p 0))⁻¹` cannot be uniformly
approximated on `{0} × {|w - 1| = 1/2}` by Cauchy's theorem and Cauchy's integral formula. -/

open OMA.S_mo_176074 Complex Polynomial Metric Topology

noncomputable section

private def steinU : Set (Fin 2 → ℂ) := {p | p 1 ≠ Complex.exp (p 0)}
private def fZero (p : Fin 2 → ℂ) : ℂ := (p 1 - Complex.exp (p 0))⁻¹

private lemma steinU_open : IsOpen steinU := by
  have h : steinU = (fun p : Fin 2 → ℂ => p 1 - Complex.exp (p 0)) ⁻¹' {0}ᶜ := by
    ext p; simp [steinU, sub_eq_zero]
  rw [h]; exact isOpen_compl_singleton.preimage (by fun_prop)

private lemma fZero_diff : DifferentiableOn ℂ fZero steinU :=
  ((differentiable_apply 1).sub ((differentiable_apply 0).cexp)).differentiableOn.inv
    fun _ hp => sub_ne_zero.mpr hp

private lemma steinU_isStein : IsOpenStein steinU := by
  refine ⟨steinU_open, fun K hKU hKc => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have hemp : holomorphicHull steinU ∅ = ∅ := Set.eq_empty_of_forall_notMem fun _ hp => by
      have := hp.2 (fun _ => (1 : ℂ)) (differentiableOn_const 1) 0 (by simp)
      norm_num at this
    rw [hemp]; exact isCompact_empty
  · obtain ⟨R₀, hR₀⟩ := (hKc.image (continuous_apply 0).norm).bddAbove
    obtain ⟨R₁, hR₁⟩ := (hKc.image (continuous_apply 1).norm).bddAbove
    obtain ⟨M₀, hM₀⟩ := (hKc.image_of_continuousOn (fZero_diff.continuousOn.mono hKU).norm).bddAbove
    have hM₀_nn : 0 ≤ M₀ := by obtain ⟨q, hq⟩ := hKne; exact le_trans (norm_nonneg _) (hM₀ ⟨q, hq, rfl⟩)
    have hbd_hull : ∀ p ∈ holomorphicHull steinU K, ‖p 0‖ ≤ R₀ ∧ ‖p 1‖ ≤ R₁ ∧ ‖fZero p‖ ≤ M₀ :=
      fun p hp => ⟨hp.2 (fun q => q 0) (differentiable_apply 0).differentiableOn R₀ fun q hq => hR₀ ⟨q, hq, rfl⟩,
        hp.2 (fun q => q 1) (differentiable_apply 1).differentiableOn R₁ fun q hq => hR₁ ⟨q, hq, rfl⟩,
        hp.2 fZero fZero_diff M₀ fun q hq => hM₀ ⟨q, hq, rfl⟩⟩
    have hclosed : IsClosed (holomorphicHull steinU K) := by
      rw [← closure_subset_iff_isClosed]; intro p hp
      rw [mem_closure_iff_seq_limit] at hp; obtain ⟨u, hu_mem, hu_lim⟩ := hp
      have hp_inv : ∀ k, (M₀ + 1)⁻¹ ≤ ‖u k 1 - Complex.exp (u k 0)‖ := by
        intro k
        have hk := (hbd_hull (u k) (hu_mem k)).2.2
        have hpos : 0 < ‖u k 1 - Complex.exp (u k 0)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hu_mem k).1)
        rw [fZero, norm_inv] at hk
        exact ((inv_lt_comm₀ hpos (by linarith)).mp (lt_of_le_of_lt hk (lt_add_one M₀))).le
      have hcont_diff : Continuous (fun q : Fin 2 → ℂ => ‖q 1 - Complex.exp (q 0)‖) := by fun_prop
      have hp_bound : (M₀ + 1)⁻¹ ≤ ‖p 1 - Complex.exp (p 0)‖ :=
        le_of_tendsto_of_tendsto tendsto_const_nhds (hcont_diff.continuousAt.tendsto.comp hu_lim)
          (Filter.Eventually.of_forall hp_inv)
      have hpU : p ∈ steinU := by
        change p 1 ≠ Complex.exp (p 0)
        rw [← sub_ne_zero, ← norm_pos_iff]
        exact lt_of_lt_of_le (inv_pos.mpr (by linarith)) hp_bound
      refine ⟨hpU, fun g hg M hM => ?_⟩
      exact le_of_tendsto (((hg.continuousOn.continuousAt (steinU_open.mem_nhds hpU))).norm.tendsto.comp hu_lim)
        (Filter.Eventually.of_forall fun k => (hu_mem k).2 g hg M hM)
    have hbounded : Bornology.IsBounded (holomorphicHull steinU K) := by
      rw [isBounded_iff_forall_norm_le]; refine ⟨max R₀ (max R₁ 0), fun p hp => ?_⟩
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i; fin_cases i
      · exact le_trans (hbd_hull p hp).1 (le_max_left _ _)
      · exact le_trans (hbd_hull p hp).2.1 (le_trans (le_max_left _ _) (le_max_right _ _))
    exact isCompact_of_isClosed_isBounded hclosed hbounded

private def toPoly : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    fun i => if i = 0 then Polynomial.C Polynomial.X else Polynomial.X

private def fromPoly : Polynomial (Polynomial ℂ) →+* MvPolynomial (Fin 2) ℂ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private lemma fromPoly_comp_toPoly : fromPoly.comp toPoly = RingHom.id (MvPolynomial (Fin 2) ℂ) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [toPoly, fromPoly]
  · intro i; fin_cases i <;> simp [toPoly, fromPoly]

private lemma toPoly_comp_fromPoly : toPoly.comp fromPoly = RingHom.id (Polynomial (Polynomial ℂ)) := by
  have hC : (toPoly.comp fromPoly).comp Polynomial.C = Polynomial.C := by
    apply Polynomial.ringHom_ext <;> simp [toPoly, fromPoly]
  apply Polynomial.ringHom_ext
  · exact fun a => congrArg (fun f => f a) hC
  · simp [toPoly, fromPoly]

private lemma toPoly_ne_zero {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) : toPoly P ≠ 0 := by
  intro h; apply hP
  have := congrArg fromPoly h
  change (fromPoly.comp toPoly) P = fromPoly 0 at this
  simpa [fromPoly_comp_toPoly] using this

private lemma eval_toPoly (P : MvPolynomial (Fin 2) ℂ) (p : Fin 2 → ℂ) :
    ((toPoly P).map (Polynomial.evalRingHom (p 0))).eval (p 1) = MvPolynomial.eval p P := by
  have h : ((Polynomial.evalRingHom (p 1)).comp
      ((Polynomial.mapRingHom (Polynomial.evalRingHom (p 0))).comp toPoly)) = MvPolynomial.eval p := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [toPoly]
    · intro i; fin_cases i <;> simp [toPoly]
  exact congrArg (fun f => f P) h

private lemma eval_fromPoly (P : Polynomial (Polynomial ℂ)) (p : Fin 2 → ℂ) :
    ((P.map (Polynomial.evalRingHom (p 0))).eval (p 1)) = MvPolynomial.eval p (fromPoly P) := by
  rw [← eval_toPoly (fromPoly P) p]
  have h : toPoly (fromPoly P) = P := congrArg (fun f => f P) toPoly_comp_fromPoly
  rw [h]

private lemma continuous_eval_poly (P : Polynomial (Polynomial ℂ)) :
    Continuous (fun q : Fin 2 → ℂ => (P.map (Polynomial.evalRingHom (q 0))).eval (q 1)) := by
  simp_rw [eval_fromPoly]; exact MvPolynomial.continuous_eval (fromPoly P)

private lemma complex_ball_infinite (c : ℂ) {δ : ℝ} (hδ : 0 < δ) : (ball c δ).Infinite := by
  refine ((Set.Ioo_infinite hδ).image (f := fun t : ℝ => c + (t : ℂ))
    (fun a _ b _ h => Complex.ofReal_inj.mp (add_left_cancel h))).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  simp only [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  exact ht.2

private lemma mvPoly_ne_zero_dense (Q : MvPolynomial (Fin 2) ℂ) (hQ : Q ≠ 0)
    (p : Fin 2 → ℂ) {δ : ℝ} (hδ : 0 < δ) : ∃ q ∈ ball p δ, MvPolynomial.eval q Q ≠ 0 := by
  let Q₂ := toPoly Q; have hQ₂ : Q₂ ≠ 0 := toPoly_ne_zero hQ
  have hL : Q₂.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₂
  have hz : ∃ z ∈ ball (p 0) δ, Q₂.leadingCoeff.eval z ≠ 0 := by
    by_contra! h
    exact (complex_ball_infinite (p 0) hδ)
      (Q₂.leadingCoeff.roots.finite_toSet.subset fun z hz => (Polynomial.mem_roots hL).mpr (h z hz))
  obtain ⟨z, hz_ball, hz_ne⟩ := hz
  let Qz := Q₂.map (Polynomial.evalRingHom z)
  have hQz : Qz ≠ 0 := by
    intro h0; have := congrArg (fun r => r.coeff Q₂.natDegree) h0
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_zero] at this
    exact hz_ne this
  have hw : ∃ w ∈ ball (p 1) δ, Qz.eval w ≠ 0 := by
    by_contra! h
    exact (complex_ball_infinite (p 1) hδ)
      (Qz.roots.finite_toSet.subset fun w hw => (Polynomial.mem_roots hQz).mpr (h w hw))
  obtain ⟨w, hw_ball, hw_ne⟩ := hw
  refine ⟨![z, w], ?_, ?_⟩
  · rw [mem_ball, dist_pi_lt_iff hδ]; intro i; fin_cases i
    · exact mem_ball.mp hz_ball
    · exact mem_ball.mp hw_ball
  · rw [← eval_toPoly]; simpa [Qz, Q₂] using hw_ne

private lemma eq_on_steinU_of_dense {Q : MvPolynomial (Fin 2) ℂ} (hQ : Q ≠ 0)
    {φ ψ : (Fin 2 → ℂ) → ℂ} (hφ : ContinuousOn φ steinU) (hψ : ContinuousOn ψ steinU)
    (heq : ∀ p ∈ steinU, MvPolynomial.eval p Q ≠ 0 → φ p = ψ p) : ∀ p ∈ steinU, φ p = ψ p := by
  intro p hp
  have hseq : ∀ n : ℕ, ∃ q ∈ ball p ((n : ℝ) + 1)⁻¹, MvPolynomial.eval q Q ≠ 0 :=
    fun n => mvPoly_ne_zero_dense Q hQ p (by positivity)
  choose q hq_ball hq_ne using hseq
  have hten : Filter.Tendsto q Filter.atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => lt_of_lt_of_le (mem_ball.mp (hq_ball n)) ?_⟩
    have h1 : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) (by gcongr)
    exact le_trans h1 (by simpa using hN.le)
  have hL := ((hφ.continuousAt (steinU_open.mem_nhds hp)).tendsto.comp hten)
  have hR := ((hψ.continuousAt (steinU_open.mem_nhds hp)).tendsto.comp hten)
  exact tendsto_nhds_unique hL
    (hR.congr' ((hten.eventually (steinU_open.mem_nhds hp)).mono fun n hn => (heq (q n) hn (hq_ne n)).symm))

private lemma cauchy_root_bound {f : Polynomial ℂ} (hf : 0 < f.natDegree) {w : ℂ} (hw : f.IsRoot w) :
    ‖w‖ ≤ 1 + ∑ k ∈ Finset.range f.natDegree, ‖f.coeff k‖ / ‖f.leadingCoeff‖ := by
  by_cases hw1 : ‖w‖ ≤ 1
  · exact le_trans hw1 (le_add_of_nonneg_right
      (Finset.sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (norm_nonneg _)))
  · push Not at hw1
    have hL : 0 < ‖f.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; simp [h0] at hf))
    have hw_pos : 0 < ‖w‖ := lt_trans zero_lt_one hw1
    have hev : f.leadingCoeff * w ^ f.natDegree =
        - ∑ k ∈ Finset.range f.natDegree, f.coeff k * w ^ k := by
      have h0 : f.eval w = 0 := hw
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree] at h0
      linear_combination h0
    have hnorm : ‖f.leadingCoeff‖ * ‖w‖ ^ f.natDegree ≤
        (∑ k ∈ Finset.range f.natDegree, ‖f.coeff k‖) * ‖w‖ ^ (f.natDegree - 1) := by
      rw [← norm_pow, ← norm_mul, hev, norm_neg]
      calc ‖∑ k ∈ Finset.range f.natDegree, f.coeff k * w ^ k‖
          ≤ ∑ k ∈ Finset.range f.natDegree, ‖f.coeff k‖ * ‖w‖ ^ k := by
            refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
            simp [norm_pow]
        _ ≤ ∑ k ∈ Finset.range f.natDegree, ‖f.coeff k‖ * ‖w‖ ^ (f.natDegree - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_range] at hk
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1.le (by omega)) (norm_nonneg _)
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hpow : ‖w‖ ^ f.natDegree = ‖w‖ * ‖w‖ ^ (f.natDegree - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hf, pow_add, pow_one]; ring
    rw [hpow] at hnorm
    have h1 : ‖w‖ ≤ ∑ k ∈ Finset.range f.natDegree, ‖f.coeff k‖ / ‖f.leadingCoeff‖ := by
      rw [← Finset.sum_div, le_div_iff₀ hL]; nlinarith [pow_pos hw_pos (f.natDegree - 1)]
    linarith

private lemma poly_eval_real_le (p : Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ‖p.eval (x : ℂ)‖ ≤ C * x ^ p.natDegree := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x hx => ?_⟩
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (x : ℂ) ^ k‖
      ≤ ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * x ^ k := by
        refine le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    _ ≤ ∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖ * x ^ p.natDegree := by
        refine Finset.sum_le_sum fun k hk => ?_; rw [Finset.mem_range] at hk
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by omega)) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

private lemma poly_eval_real_pos_eventually (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in Filter.atTop, c ≤ ‖p.eval (x : ℂ)‖ := by
  by_cases hdeg : p.natDegree = 0
  · refine ⟨‖p.leadingCoeff‖, norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp), ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]; simp [Polynomial.leadingCoeff]
  · have hpos : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
    have htend : Filter.Tendsto (fun x : ℝ => ‖p.eval (x : ℂ)‖) Filter.atTop Filter.atTop := by
      refine p.tendsto_norm_atTop hpos ?_
      simpa [Complex.norm_real] using Filter.tendsto_abs_atTop_atTop
    exact ⟨1, zero_lt_one, htend.eventually_ge_atTop 1⟩

private lemma cancel_z_factor (g : (Fin 2 → ℂ) → ℂ) (hg : DifferentiableOn ℂ g steinU) :
    ∀ (d : ℕ) (q₀ : Polynomial ℂ) (P : Polynomial (Polynomial ℂ)),
      q₀ ≠ 0 → q₀.natDegree ≤ d →
      (∀ p ∈ steinU, q₀.eval (p 0) * g p = (P.map (Polynomial.evalRingHom (p 0))).eval (p 1)) →
      ∃ P' : Polynomial (Polynomial ℂ),
        ∀ p ∈ steinU, g p = (P'.map (Polynomial.evalRingHom (p 0))).eval (p 1) := by
  intro d; induction d with
  | zero =>
    intro q₀ P hq₀ hdeg heq
    obtain ⟨c, hc⟩ : ∃ c, q₀ = Polynomial.C c :=
      ⟨q₀.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)⟩
    have hc0 : c ≠ 0 := by intro h; apply hq₀; rw [hc, h, map_zero]
    refine ⟨Polynomial.C (Polynomial.C c⁻¹) * P, fun p hp => ?_⟩
    have h1 := heq p hp; rw [hc, Polynomial.eval_C] at h1
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_mul, ← h1, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  | succ d ih =>
    intro q₀ P hq₀ hdeg heq
    by_cases hdz : q₀.natDegree = 0
    · exact ih q₀ P hq₀ (hdz ▸ Nat.zero_le d) heq
    · have hpos : 0 < q₀.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdz)
      obtain ⟨z₀, hz₀⟩ := Complex.exists_root hpos
      have hPz₀ : P.map (Polynomial.evalRingHom z₀) = 0 := by
        by_contra hne
        have hinf : Set.Infinite {w : ℂ | w ≠ Complex.exp z₀} := by
          rw [show {w : ℂ | w ≠ Complex.exp z₀} = Set.univ \ {Complex.exp z₀} by ext; simp]
          exact Set.infinite_univ.sdiff (Set.finite_singleton _)
        refine hinf ((P.map (Polynomial.evalRingHom z₀)).roots.finite_toSet.subset fun w hw => ?_)
        have := heq ![z₀, w] hw
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, show q₀.eval z₀ = 0 from hz₀, zero_mul] at this
        exact (Polynomial.mem_roots hne).mpr this.symm
      let f₀ : Polynomial ℂ := Polynomial.X - Polynomial.C z₀
      have hf₀_ne : f₀ ≠ 0 := Polynomial.X_sub_C_ne_zero z₀
      have hfdvd_q : f₀ ∣ q₀ := Polynomial.dvd_iff_isRoot.mpr hz₀
      let q₁ := q₀ / f₀
      let P₁ : Polynomial (Polynomial ℂ) := ∑ k ∈ P.support, Polynomial.monomial k (P.coeff k / f₀)
      have hq_eq : q₀ = f₀ * q₁ := (EuclideanDomain.mul_div_cancel' hf₀_ne hfdvd_q).symm
      have hq₁_ne : q₁ ≠ 0 := by intro h; apply hq₀; rw [hq_eq, h, mul_zero]
      have hdeg₁ : q₁.natDegree ≤ d := by
        have := Polynomial.natDegree_mul hf₀_ne hq₁_ne
        rw [← hq_eq, Polynomial.natDegree_X_sub_C] at this; omega
      have hP_eval (z w : ℂ) :
          (P.map (Polynomial.evalRingHom z)).eval w =
            f₀.eval z * (P₁.map (Polynomial.evalRingHom z)).eval w := by
        have hfdvd_P : ∀ k, f₀ ∣ P.coeff k := fun k => by
          rw [Polynomial.dvd_iff_isRoot]
          simpa [Polynomial.coeff_map] using congrArg (fun r => r.coeff k) hPz₀
        have hP_eq : P = Polynomial.C f₀ * P₁ := by
          dsimp [P₁]
          rw [Finset.mul_sum]
          conv_lhs => rw [← Polynomial.sum_monomial_eq P]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.C_mul_monomial, EuclideanDomain.mul_div_cancel' hf₀_ne (hfdvd_P k)]
        rw [hP_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C]; rfl
      have heq₁ : ∀ p ∈ steinU, q₁.eval (p 0) * g p = (P₁.map (Polynomial.evalRingHom (p 0))).eval (p 1) := by
        intro p hp
        by_cases hpz : p 0 = z₀
        · have hreal : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) Filter.atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp ((Filter.tendsto_add_atTop_iff_nat 1).mpr tendsto_natCast_atTop_atTop)
          have hten : Filter.Tendsto (fun n : ℕ => ![(z₀ + ((((n + 1 : ℕ) : ℝ)⁻¹) : ℂ)), p 1]) Filter.atTop (𝓝 p) := by
            have h0 : Filter.Tendsto (fun n : ℕ => z₀ + ((((n + 1 : ℕ) : ℝ)⁻¹) : ℂ)) Filter.atTop (𝓝 (p 0)) := by
              rw [hpz]; simpa using tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal)
            rw [tendsto_pi_nhds]; intro i; fin_cases i <;> [exact h0; exact tendsto_const_nhds]
          have hev_eq : ∀ᶠ n : ℕ in Filter.atTop,
              q₁.eval (z₀ + ((((n + 1 : ℕ) : ℝ)⁻¹) : ℂ)) * g ![(z₀ + ((((n + 1 : ℕ) : ℝ)⁻¹) : ℂ)), p 1] =
                (P₁.map (Polynomial.evalRingHom (z₀ + ((((n + 1 : ℕ) : ℝ)⁻¹) : ℂ)))).eval (p 1) := by
            filter_upwards [hten.eventually (steinU_open.mem_nhds hp)] with n hn
            have hfne : f₀.eval (z₀ + ((((n + 1 : ℕ) : ℝ)⁻¹) : ℂ)) ≠ 0 := by
              simp only [f₀, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, add_sub_cancel_left]
              exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
            have hstep := heq ![(z₀ + ((((n + 1 : ℕ) : ℝ)⁻¹) : ℂ)), p 1] hn
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hstep
            rw [hq_eq, Polynomial.eval_mul, hP_eval] at hstep
            exact mul_left_cancel₀ hfne (by linear_combination hstep)
          have hc0 : Continuous (fun q : Fin 2 → ℂ => q 0) := continuous_apply 0
          have hL : Filter.Tendsto (fun n : ℕ => q₁.eval (z₀ + ((((n + 1 : ℕ) : ℝ)⁻¹) : ℂ)) *
              g ![(z₀ + ((((n + 1 : ℕ) : ℝ)⁻¹) : ℂ)), p 1]) Filter.atTop (𝓝 (q₁.eval (p 0) * g p)) :=
            ((q₁.continuous.comp hc0).continuousAt.mul
              (hg.continuousOn.continuousAt (steinU_open.mem_nhds hp))).tendsto.comp hten
          have hR : Filter.Tendsto (fun n : ℕ => (P₁.map (Polynomial.evalRingHom
              (z₀ + ((((n + 1 : ℕ) : ℝ)⁻¹) : ℂ)))).eval (p 1)) Filter.atTop
              (𝓝 ((P₁.map (Polynomial.evalRingHom (p 0))).eval (p 1))) :=
            (continuous_eval_poly P₁).continuousAt.tendsto.comp hten
          exact tendsto_nhds_unique hL (hR.congr' (hev_eq.mono fun _ h => h.symm))
        · have hfne : f₀.eval (p 0) ≠ 0 := by simp [f₀, sub_eq_zero, hpz]
          have hstep := heq p hp; rw [hq_eq, Polynomial.eval_mul, hP_eval] at hstep
          exact mul_left_cancel₀ hfne (by linear_combination hstep)
      exact ih q₁ P₁ hq₁_ne hdeg₁ heq₁

private lemma rational_eq_poly {g : (Fin 2 → ℂ) → ℂ} (hg : IsRationalHolomorphic steinU g) :
    ∃ P : Polynomial (Polynomial ℂ),
      ∀ p ∈ steinU, g p = (P.map (Polynomial.evalRingHom (p 0))).eval (p 1) := by
  obtain ⟨hg_diff, P, Q, hQ, hg_rat⟩ := hg
  let P₂ := toPoly P; let Q₂ := toPoly Q; have hQ₂ : Q₂ ≠ 0 := toPoly_ne_zero hQ
  have hQP_U : ∀ p ∈ steinU, (Q₂.map (Polynomial.evalRingHom (p 0))).eval (p 1) * g p =
      (P₂.map (Polynomial.evalRingHom (p 0))).eval (p 1) := by
    refine eq_on_steinU_of_dense hQ ((continuous_eval_poly Q₂).continuousOn.mul hg_diff.continuousOn)
      (continuous_eval_poly P₂).continuousOn fun p hp hQp => ?_
    rw [eval_toPoly, eval_toPoly, hg_rat p hp hQp, mul_div_cancel₀ _ hQp]
  let R := Polynomial ℂ; let K := FractionRing R; let ι := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  have hsmul (r : R) (f : K[X]) : r • f = Polynomial.C (ι r) * f := by
    ext n; simp [ι, Algebra.smul_def]
  let PK := P₂.map ι; let QK := Q₂.map ι
  have hQK : QK ≠ 0 := fun h0 => hQ₂ (Polynomial.map_injective ι hι (by simpa [QK] using h0))
  let G := EuclideanDomain.gcd PK QK
  have hG : G ≠ 0 := fun h => hQK (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right PK QK))
  let PK₁ := PK / G; let QK₁ := QK / G
  have hPK_eq : G * PK₁ = PK := EuclideanDomain.mul_div_cancel' hG (EuclideanDomain.gcd_dvd_left PK QK)
  have hQK_eq : G * QK₁ = QK := EuclideanDomain.mul_div_cancel' hG (EuclideanDomain.gcd_dvd_right PK QK)
  have hbez : PK₁ * EuclideanDomain.gcdA PK QK + QK₁ * EuclideanDomain.gcdB PK QK = 1 := by
    apply mul_left_cancel₀ hG
    calc G * (PK₁ * EuclideanDomain.gcdA PK QK + QK₁ * EuclideanDomain.gcdB PK QK)
        = (G * PK₁) * EuclideanDomain.gcdA PK QK + (G * QK₁) * EuclideanDomain.gcdB PK QK := by ring
      _ = G * 1 := by rw [hPK_eq, hQK_eq, ← EuclideanDomain.gcd_eq_gcd_ab PK QK, mul_one]
  obtain ⟨b₁, hb₁, hP₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) PK₁
  obtain ⟨b₂, hb₂, hQ₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) QK₁
  obtain ⟨b₃, hb₃, hA₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) (EuclideanDomain.gcdA PK QK)
  obtain ⟨b₄, hb₄, hB₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) (EuclideanDomain.gcdB PK QK)
  let P₁ := IsLocalization.integerNormalization (nonZeroDivisors R) PK₁
  let Q₁ := IsLocalization.integerNormalization (nonZeroDivisors R) QK₁
  let A₁ := IsLocalization.integerNormalization (nonZeroDivisors R) (EuclideanDomain.gcdA PK QK)
  let B₁ := IsLocalization.integerNormalization (nonZeroDivisors R) (EuclideanDomain.gcdB PK QK)
  have hP₁' : P₁.map ι = Polynomial.C (ι b₁) * PK₁ := by rw [← hsmul]; exact hP₁
  have hQ₁' : Q₁.map ι = Polynomial.C (ι b₂) * QK₁ := by rw [← hsmul]; exact hQ₁
  have hA₁' : A₁.map ι = Polynomial.C (ι b₃) * EuclideanDomain.gcdA PK QK := by rw [← hsmul]; exact hA₁
  have hB₁' : B₁.map ι = Polynomial.C (ι b₄) * EuclideanDomain.gcdB PK QK := by rw [← hsmul]; exact hB₁
  let P' := Polynomial.C (b₂ : R) * P₁; let Q' := Polynomial.C (b₁ : R) * Q₁
  let A' := Polynomial.C (b₄ : R) * A₁; let B' := Polynomial.C (b₃ : R) * B₁
  let h : R := (b₁ : R) * b₂ * b₃ * b₄
  have hb₁0 : (b₁ : R) ≠ 0 := nonZeroDivisors.ne_zero hb₁
  have hb₂0 : (b₂ : R) ≠ 0 := nonZeroDivisors.ne_zero hb₂
  have hh0 : h ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hb₁0 hb₂0) (nonZeroDivisors.ne_zero hb₃))
    (nonZeroDivisors.ne_zero hb₄)
  have hQ'0 : Q' ≠ 0 := by
    intro h0; have hmap : Q'.map ι = 0 := by rw [h0, Polynomial.map_zero]
    have hQK₁ : QK₁ ≠ 0 := fun h0' => hQK (by rw [← hQK_eq, h0', mul_zero])
    have h1 : Q'.map ι = Polynomial.C (ι ((b₁ : R) * b₂)) * QK₁ := by
      dsimp [Q']; rw [Polynomial.map_mul, Polynomial.map_C, hQ₁', map_mul, Polynomial.C_mul]; ring
    rw [h1, mul_eq_zero] at hmap
    exact hmap.elim (fun hc => mul_ne_zero hb₁0 hb₂0 (hι (by simpa using congrArg (fun p => p.coeff 0) hc))) hQK₁
  have hcross : P' * Q₂ = Q' * P₂ := by
    apply Polynomial.map_injective ι hι; dsimp [P', Q']
    simp only [Polynomial.map_mul, Polynomial.map_C, hP₁', hQ₁']
    change Polynomial.C (ι b₂) * (Polynomial.C (ι b₁) * PK₁) * QK =
      Polynomial.C (ι b₁) * (Polynomial.C (ι b₂) * QK₁) * PK
    rw [← hQK_eq, ← hPK_eq]; ring
  have hbezR : A' * P' + B' * Q' = Polynomial.C h := by
    apply Polynomial.map_injective ι hι; dsimp [A', B', P', Q']
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA₁', hB₁', hP₁', hQ₁']
    have hc1 : Polynomial.C (ι b₄) * (Polynomial.C (ι b₃) * EuclideanDomain.gcdA PK QK) *
        (Polynomial.C (ι b₂) * (Polynomial.C (ι b₁) * PK₁)) =
        Polynomial.C (ι h) * (PK₁ * EuclideanDomain.gcdA PK QK) := by simp only [h, map_mul]; ring
    have hc2 : Polynomial.C (ι b₃) * (Polynomial.C (ι b₄) * EuclideanDomain.gcdB PK QK) *
        (Polynomial.C (ι b₁) * (Polynomial.C (ι b₂) * QK₁)) =
        Polynomial.C (ι h) * (QK₁ * EuclideanDomain.gcdB PK QK) := by simp only [h, map_mul]; ring
    rw [hc1, hc2, ← mul_add, hbez, mul_one]
  have hQ'P'_U : ∀ p ∈ steinU,
      (Q'.map (Polynomial.evalRingHom (p 0))).eval (p 1) * g p =
        (P'.map (Polynomial.evalRingHom (p 0))).eval (p 1) := by
    refine eq_on_steinU_of_dense hQ ((continuous_eval_poly Q').continuousOn.mul hg_diff.continuousOn)
      (continuous_eval_poly P').continuousOn fun p hp hQp => ?_
    have hQp' : (Q₂.map (Polynomial.evalRingHom (p 0))).eval (p 1) ≠ 0 := by rwa [eval_toPoly]
    have h1 := hQP_U p hp
    have h2 := congrArg (fun r => (r.map (Polynomial.evalRingHom (p 0))).eval (p 1)) hcross
    simp only [Polynomial.map_mul, Polynomial.eval_mul] at h2
    apply mul_left_cancel₀ hQp'
    calc (Q₂.map (Polynomial.evalRingHom (p 0))).eval (p 1) *
          ((Q'.map (Polynomial.evalRingHom (p 0))).eval (p 1) * g p)
        = (Q'.map (Polynomial.evalRingHom (p 0))).eval (p 1) *
            ((Q₂.map (Polynomial.evalRingHom (p 0))).eval (p 1) * g p) := by ring
      _ = _ := by rw [h1, ← h2]; ring
  have hQ'_deg0 : Q'.natDegree = 0 := by
    by_contra hdeg_ne; have hdeg_pos : 0 < Q'.natDegree := Nat.pos_of_ne_zero hdeg_ne
    obtain ⟨cL, hcL_pos, hcL_ev⟩ := poly_eval_real_pos_eventually Q'.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hQ'0)
    obtain ⟨ch, hch_pos, hch_ev⟩ := poly_eval_real_pos_eventually h hh0
    let Dmax := Finset.sup (Finset.range Q'.natDegree) fun k => (Q'.coeff k).natDegree
    have hsum_bd : ∃ Csum : ℝ, 0 ≤ Csum ∧ ∀ x : ℝ, 1 ≤ x →
        ∑ k ∈ Finset.range Q'.natDegree, ‖(Q'.coeff k).eval (x : ℂ)‖ ≤ Csum * x ^ Dmax := by
      have h_each : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
          ‖(Q'.coeff k).eval (x : ℂ)‖ ≤ C * x ^ (Q'.coeff k).natDegree := fun k => poly_eval_real_le _
      choose C₀ hC₀_nn hC₀_bd using h_each
      refine ⟨∑ k ∈ Finset.range Q'.natDegree, C₀ k, Finset.sum_nonneg fun _ _ => hC₀_nn _, fun x hx => ?_⟩
      calc ∑ k ∈ Finset.range Q'.natDegree, ‖(Q'.coeff k).eval (x : ℂ)‖
          ≤ ∑ k ∈ Finset.range Q'.natDegree, C₀ k * x ^ Dmax := Finset.sum_le_sum fun k hk =>
              le_trans (hC₀_bd k x hx)
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Finset.le_sup (f := fun j => (Q'.coeff j).natDegree) hk)) (hC₀_nn k))
        _ = _ := (Finset.sum_mul _ _ _).symm
    obtain ⟨Csum, hCsum_nn, hsum_bd⟩ := hsum_bd
    have hexp_big : ∀ᶠ x : ℝ in Filter.atTop, 1 + Csum / cL * x ^ Dmax < Real.exp x := by
      have hev1 := (Real.tendsto_exp_div_pow_atTop Dmax).eventually_gt_atTop (1 + Csum / cL)
      filter_upwards [hev1, Filter.eventually_ge_atTop (1 : ℝ)] with x hx1 hx2
      have hxp : 0 < x ^ Dmax := pow_pos (by linarith) Dmax
      have h2 := (lt_div_iff₀ hxp).mp hx1; have h3 : 1 ≤ x ^ Dmax := one_le_pow₀ hx2; nlinarith
    obtain ⟨x, hx1, hxL, hxh, hx_exp⟩ :=
      ((Filter.eventually_ge_atTop (1 : ℝ)).and (hcL_ev.and (hch_ev.and hexp_big))).exists
    have hLx_ne : Q'.leadingCoeff.eval (x : ℂ) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hxL; linarith
    have hhx_ne : h.eval (x : ℂ) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hxh; linarith
    let Qx := Q'.map (Polynomial.evalRingHom (x : ℂ))
    have hQx_deg : Qx.natDegree = Q'.natDegree :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by simpa using hLx_ne)
    obtain ⟨w₀, hw₀⟩ := Complex.exists_root (Polynomial.natDegree_pos_iff_degree_pos.mp (hQx_deg ▸ hdeg_pos))
    have hw₀_bd : ‖w₀‖ < Real.exp x := by
      have hcb := cauchy_root_bound (hQx_deg ▸ hdeg_pos) hw₀
      have hQx_L : Qx.leadingCoeff = Q'.leadingCoeff.eval (x : ℂ) := by
        rw [Polynomial.leadingCoeff, hQx_deg, Polynomial.coeff_map]; rfl
      rw [hQx_deg, hQx_L] at hcb
      have hsum_x : ∑ k ∈ Finset.range Q'.natDegree, ‖Qx.coeff k‖ / ‖Q'.leadingCoeff.eval (x : ℂ)‖ ≤
          Csum / cL * x ^ Dmax := by
        calc _ = (∑ k ∈ Finset.range Q'.natDegree, ‖(Q'.coeff k).eval (x : ℂ)‖) /
                ‖Q'.leadingCoeff.eval (x : ℂ)‖ := by simp [Qx, Polynomial.coeff_map, Finset.sum_div]
          _ ≤ (Csum * x ^ Dmax) / cL := div_le_div₀ (by positivity) (hsum_bd x hx1) hcL_pos hxL
          _ = Csum / cL * x ^ Dmax := by ring
      linarith
    have hw₀_U : ![(x : ℂ), w₀] ∈ steinU := fun heq => by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at heq
      have hne : ‖w₀‖ = Real.exp x := by rw [heq, Complex.norm_exp]; simp
      linarith
    have hQ'0_pt : (Q'.map (Polynomial.evalRingHom (x : ℂ))).eval w₀ = 0 := hw₀
    have hP'0_pt : (P'.map (Polynomial.evalRingHom (x : ℂ))).eval w₀ = 0 := by
      have h1 := hQ'P'_U ![(x : ℂ), w₀] hw₀_U
      simpa [hQ'0_pt] using h1.symm
    have hbez_pt := congrArg (fun r => (r.map (Polynomial.evalRingHom (x : ℂ))).eval w₀) hbezR
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.coe_evalRingHom, hQ'0_pt, hP'0_pt,
      mul_zero, add_zero] at hbez_pt
    exact hhx_ne hbez_pt.symm
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, Q' = Polynomial.C q₀ := ⟨Q'.coeff 0, Polynomial.eq_C_of_natDegree_eq_zero hQ'_deg0⟩
  have hq₀_ne : q₀ ≠ 0 := by intro h; apply hQ'0; rw [hq₀, h, map_zero]
  refine cancel_z_factor g hg_diff q₀.natDegree q₀ P' hq₀_ne le_rfl fun p hp => ?_
  simpa [hq₀] using hQ'P'_U p hp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176074.main) := by
  intro hmain
  let K : Set (Fin 2 → ℂ) := (fun w : ℂ => ![0, w]) '' Metric.sphere 1 (1 / 2)
  have hKU : K ⊆ steinU := by
    rintro _ ⟨w, hw, rfl⟩
    change w ≠ Complex.exp 0
    rw [Complex.exp_zero]; intro h; rw [h, Metric.mem_sphere, dist_self] at hw; norm_num at hw
  have hKc : IsCompact K := (isCompact_sphere (1 : ℂ) (1 / 2)).image (by fun_prop)
  obtain ⟨g, hg_rat, hg_approx⟩ :=
    hmain 2 steinU (by omega) ⟨0, by simp [steinU]⟩ steinU_isStein fZero fZero_diff K hKU hKc (1 / 2) (by norm_num)
  obtain ⟨P, hP⟩ := rational_eq_poly hg_rat
  let p₀ : Polynomial ℂ := P.map (Polynomial.evalRingHom 0)
  have hint_poly : (∮ w in C(1, 1 / 2), p₀.eval w) = 0 :=
    p₀.differentiable.diffContOnCl.circleIntegral_eq_zero (by norm_num)
  have hint_inv : (∮ w in C(1, 1 / 2), (w - 1)⁻¹) = 2 * Real.pi * I := by
    have h := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
      (R := 1 / 2) (by norm_num) (f := fun _ => (1 : ℂ)) (c := 1) (s := ∅) Set.countable_empty
      continuousOn_const fun _ _ => differentiableAt_const 1
    simp only [smul_eq_mul, mul_one] at h; exact h
  have hint_diff : ‖∮ w in C(1, 1 / 2), ((w - 1)⁻¹ - p₀.eval w)‖ ≤ 2 * Real.pi * (1 / 2) * (1 / 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const (by norm_num) fun w hw => ?_
    have hmem : ![0, w] ∈ K := ⟨w, hw, rfl⟩
    have h1 := hg_approx ![0, w] hmem
    rw [fZero, hP ![0, w] (hKU hmem)] at h1
    simpa [p₀] using h1.le
  have hc_sub : (∮ w in C(1, 1 / 2), ((w - 1)⁻¹ - p₀.eval w)) = 2 * Real.pi * I := by
    have hi1 : CircleIntegrable (fun w : ℂ => (w - 1)⁻¹) 1 (1 / 2) := by
      refine ContinuousOn.circleIntegrable (by norm_num) ?_
      refine (continuousOn_id.sub continuousOn_const).inv₀ fun w hw => ?_
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      intro h0; change w - 1 = 0 at h0; rw [h0, norm_zero] at hw; norm_num at hw
    have hi2 : CircleIntegrable (fun w : ℂ => p₀.eval w) 1 (1 / 2) :=
      p₀.continuous.continuousOn.circleIntegrable (by norm_num)
    rw [circleIntegral.integral_sub hi1 hi2, hint_inv, hint_poly, sub_zero]
  rw [hc_sub, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hint_diff
  linarith [Real.pi_pos]

end
