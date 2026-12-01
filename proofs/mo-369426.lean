import OMAStatements.S_mo_369426

open OMA.S_mo_369426

open scoped ENNReal Topology

private lemma exists_fderiv_ne_zero_of_hasFPowerSeriesOnBall
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] [CompleteSpace 𝕜]
    {f : 𝕜 → 𝕜} {a : FormalMultilinearSeries 𝕜 𝕜 𝕜} {R : ℝ≥0∞} (hR : 0 < R)
    (ha : HasFPowerSeriesOnBall f a 0 R)
    (hne : ∃ x ∈ Metric.eball (0 : 𝕜) R, ∃ y ∈ Metric.eball (0 : 𝕜) R, f x ≠ f y) :
    ∃ x₀ ∈ Metric.eball (0 : 𝕜) R, fderiv 𝕜 f x₀ ≠ 0 := by
  by_contra! hzero
  have hderiv : fderiv 𝕜 f =ᶠ[𝓝 (0 : 𝕜)] 0 :=
    Filter.eventually_of_mem (Metric.eball_mem_nhds 0 hR) fun z hz => hzero z hz
  have hds : a.derivSeries = 0 := ha.fderiv.hasFPowerSeriesAt.eq_zero_of_eventually hderiv
  have ha_succ : ∀ n : ℕ, a (n + 1) = 0 := by
    intro n
    have h1 : a.derivSeries n (fun _ => (1 : 𝕜)) (1 : 𝕜) = 0 := by
      simp [hds]
    have h2 : a.derivSeries n (fun _ => (1 : 𝕜)) (1 : 𝕜) =
        ∑ _s : { s : Finset (Fin (1 + n)) // s.card = n }, a (1 + n) (fun _ => (1 : 𝕜)) := by
      change (continuousMultilinearCurryFin1 𝕜 𝕜 𝕜)
        (a.changeOriginSeries 1 n fun _ => (1 : 𝕜)) 1 = _
      rw [continuousMultilinearCurryFin1_apply]
      have hsnoc : (Fin.snoc (0 : Fin 0 → 𝕜) (1 : 𝕜) : Fin 1 → 𝕜) = fun _ => 1 := by
        ext i; fin_cases i; rfl
      simp only [FormalMultilinearSeries.changeOriginSeries, sum_apply, hsnoc,
        FormalMultilinearSeries.changeOriginSeriesTerm_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hpw : s.1.piecewise (fun _ : Fin (1 + n) => (1 : 𝕜)) (fun _ => 1) = fun _ => 1 := by
        ext i; by_cases hi : i ∈ s.1 <;> simp [Finset.piecewise, hi]
      rw [hpw]
    rw [h2, Finset.sum_const, Finset.card_univ] at h1
    have hne_zero : (Fintype.card { s : Finset (Fin (1 + n)) // s.card = n } : ℕ) ≠ 0 := by
      refine Nat.ne_of_gt (Fintype.card_pos_iff.mpr ?_)
      refine ⟨⟨(Finset.univ : Finset (Fin (1 + n))).erase 0, ?_⟩⟩
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    have hval : a (1 + n) (fun _ => (1 : 𝕜)) = 0 := by
      rw [nsmul_eq_mul, mul_eq_zero] at h1
      rcases h1 with hcard | hval
      · exact absurd (Nat.cast_eq_zero.mp hcard) hne_zero
      · exact hval
    have h1n : a (1 + n) = 0 := by
      rw [← ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (a (1 + n)), hval]
      ext
      simp
    exact a.congr_zero (Nat.add_comm 1 n) h1n
  have hconst : ∀ z ∈ Metric.eball (0 : 𝕜) R, f z = a 0 0 := by
    intro z hz
    have hsum : HasSum (fun k => a k (fun _ => z)) (f z) := by
      simpa using ha.hasSum (by simpa using hz)
    have hsum0 : HasSum (fun k => a k (fun _ => z)) (a 0 0) := by
      have hfun : (fun k => a k (fun _ => z)) = fun k => if k = 0 then a 0 0 else 0 := by
        ext k
        cases k with
        | zero =>
          simp only [↓reduceIte]
          congr 1
          exact Subsingleton.elim _ _
        | succ m =>
          simp [ha_succ m]
      rw [hfun]
      exact hasSum_ite_eq 0 (a 0 0)
    exact hsum.unique hsum0
  rcases hne with ⟨x, hx, y, hy, hxy⟩
  exact hxy ((hconst x hx).trans (hconst y hy).symm)

private lemma exists_isAlgebraic_mem_ball_padicComplex
    (p : ℕ) [hp : Fact p.Prime] (w : ℂ_[p]) {ε : ℝ} (hε : 0 < ε) :
    ∃ α ∈ Metric.ball w ε, IsAlgebraic ℚ α := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨β, hβ⟩ := Metric.denseRange_iff.mp
    (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)) w (ε / 2) hε2
  let P : Polynomial ℚ_[p] := minpoly ℚ_[p] β
  have hP_monic : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral β)
  have hP_pos : 0 < P.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral β)
  have hP_eval : Polynomial.aeval β P = 0 := minpoly.aeval ℚ_[p] β
  set d : ℕ := P.natDegree
  set M : ℝ := 1 + ∑ i ∈ Finset.range d, ‖(β : ℂ_[p])‖ ^ i
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range d, ‖(β : ℂ_[p])‖ ^ i :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _
    linarith
  set δ : ℝ := (ε / 2) ^ d / M
  have hδ : 0 < δ := div_pos (pow_pos hε2 d) hM_pos
  have happrox : ∀ i : ℕ, ∃ q : ℚ, ‖P.coeff i - (q : ℚ_[p])‖ < δ := fun i =>
    Padic.rat_dense p (P.coeff i) hδ
  choose q hq using happrox
  let S : Polynomial ℚ := ∑ i ∈ Finset.range d, Polynomial.C (q i) * Polynomial.X ^ i
  have hS_coeff : ∀ j : ℕ, d ≤ j → S.coeff j = 0 := by
    intro j hj
    simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : i ≠ j := Nat.ne_of_lt ((Finset.mem_range.mp hi).trans_le hj)
    simp [hij.symm]
  have hS_deg : S.degree < (d : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    exact hS_coeff j hj
  let Q : Polynomial ℚ := Polynomial.X ^ d + S
  have hQ_deg : Q.degree = (d : WithBot ℕ) := by
    have hXd : (Polynomial.X ^ d : Polynomial ℚ).degree = (d : WithBot ℕ) :=
      Polynomial.degree_X_pow d
    rw [← hXd] at hS_deg
    rw [Polynomial.degree_add_eq_left_of_degree_lt hS_deg, hXd]
  have hQ_natDeg : Q.natDegree = d := by
    rw [Polynomial.natDegree_eq_of_degree_eq_some hQ_deg]
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hQ_natDeg]
    simp [Q, hS_coeff d le_rfl]
  let R : Polynomial ℂ_[p] := Q.map (algebraMap ℚ ℂ_[p])
  have hR_splits : R.Splits := IsAlgClosed.splits R
  have hR_monic : R.Monic := hQ_monic.map (algebraMap ℚ ℂ_[p])
  have hR_natDeg : R.natDegree = d := by
    rw [hQ_monic.natDegree_map, hQ_natDeg]
  have hR_card : R.roots.card = d := by
    rw [← hR_natDeg, hR_splits.natDegree_eq_card_roots]
  have hR_prod : R.eval (β : ℂ_[p]) = (R.roots.map ((β : ℂ_[p]) - ·)).prod :=
    hR_splits.eval_eq_prod_roots_of_monic hR_monic (β : ℂ_[p])
  have hP_sum : P = (∑ i ∈ Finset.range d, Polynomial.C (P.coeff i) * Polynomial.X ^ i) +
      Polynomial.X ^ d := by
    have h := P.as_sum_range_C_mul_X_pow
    rw [Finset.sum_range_succ, hP_monic.coeff_natDegree, Polynomial.C_1, one_mul] at h
    exact h
  have hP_Cp : (∑ i ∈ Finset.range d, algebraMap ℚ_[p] ℂ_[p] (P.coeff i) * (β : ℂ_[p]) ^ i) +
      (β : ℂ_[p]) ^ d = 0 := by
    have h0 : algebraMap (PadicAlgCl p) ℂ_[p] (Polynomial.aeval β P) = 0 := by
      rw [hP_eval, map_zero]
    conv_lhs at h0 =>
      rw [hP_sum]
    simp only [map_sum, Polynomial.aeval_C, Polynomial.aeval_X,
      map_add, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p],
      ← PadicComplex.coe_eq] at h0
    exact h0
  have hR_diff : R.eval (β : ℂ_[p]) =
      ∑ i ∈ Finset.range d, (algebraMap ℚ_[p] ℂ_[p] (q i : ℚ_[p]) -
        algebraMap ℚ_[p] ℂ_[p] (P.coeff i)) * (β : ℂ_[p]) ^ i := by
    have hR_eval : R.eval (β : ℂ_[p]) =
        (β : ℂ_[p]) ^ d + ∑ i ∈ Finset.range d,
          algebraMap ℚ_[p] ℂ_[p] (q i : ℚ_[p]) * (β : ℂ_[p]) ^ i := by
      simp only [R, Q, S, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [eq_ratCast, map_ratCast]
    rw [hR_eval, ← sub_zero (_ + _), ← hP_Cp]
    simp only [Finset.sum_sub_distrib, sub_mul]
    abel
  have hδM : δ * M = (ε / 2) ^ d := div_mul_cancel₀ _ hM_pos.ne'
  have hnorm_lt : ‖R.eval (β : ℂ_[p])‖ < (ε / 2) ^ d := by
    rw [hR_diff]
    calc ‖∑ i ∈ Finset.range d,
            (algebraMap ℚ_[p] ℂ_[p] (q i : ℚ_[p]) -
              algebraMap ℚ_[p] ℂ_[p] (P.coeff i)) * (β : ℂ_[p]) ^ i‖
        ≤ ∑ i ∈ Finset.range d,
            ‖(algebraMap ℚ_[p] ℂ_[p] (q i : ℚ_[p]) -
              algebraMap ℚ_[p] ℂ_[p] (P.coeff i)) * (β : ℂ_[p]) ^ i‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ Finset.range d,
            ‖P.coeff i - (q i : ℚ_[p])‖ * ‖(β : ℂ_[p])‖ ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_pow, ← map_sub (algebraMap ℚ_[p] ℂ_[p]),
            IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p],
            ← PadicComplex.coe_eq, PadicComplex.norm_extends', norm_sub_rev]
      _ ≤ ∑ i ∈ Finset.range d, δ * ‖(β : ℂ_[p])‖ ^ i := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_right (hq i).le (pow_nonneg (norm_nonneg _) _)
      _ = δ * ∑ i ∈ Finset.range d, ‖(β : ℂ_[p])‖ ^ i := by
          rw [Finset.mul_sum]
      _ < δ * M := by
          refine mul_lt_mul_of_pos_left ?_ hδ
          dsimp [M]
          linarith
      _ = (ε / 2) ^ d := hδM
  have hnorm_mprod : ∀ (m : Multiset ℂ_[p]), ‖m.prod‖ = (m.map norm).prod := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a m ih => rw [Multiset.prod_cons, norm_mul, Multiset.map_cons, Multiset.prod_cons, ih]
  have hnorm_prod : (R.roots.map fun α => ‖(β : ℂ_[p]) - α‖).prod = ‖R.eval (β : ℂ_[p])‖ := by
    rw [hR_prod, hnorm_mprod, Multiset.map_map]
    rfl
  have hprod_lt : (R.roots.map fun α => ‖(β : ℂ_[p]) - α‖).prod < (ε / 2) ^ d := by
    rw [hnorm_prod]
    exact hnorm_lt
  have hex : ∃ α ∈ R.roots, ‖(β : ℂ_[p]) - α‖ < ε / 2 := by
    by_contra! hge
    have hpow_le : ∀ (m : Multiset ℝ), (∀ x ∈ m, ε / 2 ≤ x) → (ε / 2) ^ m.card ≤ m.prod := by
      intro m hm
      induction m using Multiset.induction_on with
      | empty => simp
      | @cons a m ih =>
        rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
        have ha : ε / 2 ≤ a := hm a (Multiset.mem_cons_self a m)
        have hm' : ∀ x ∈ m, ε / 2 ≤ x := fun x hx => hm x (Multiset.mem_cons_of_mem hx)
        exact mul_le_mul ha (ih hm') (pow_nonneg hε2.le _) (hε2.le.trans ha)
    have hpow : (ε / 2) ^ (R.roots.map fun α => ‖(β : ℂ_[p]) - α‖).card ≤
        (R.roots.map fun α => ‖(β : ℂ_[p]) - α‖).prod := by
      refine hpow_le _ fun x hx => ?_
      obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
      exact hge α hα
    rw [Multiset.card_map, hR_card] at hpow
    exact not_lt_of_ge hpow hprod_lt
  obtain ⟨α, hα_root, hα_dist⟩ := hex
  refine ⟨α, ?_, ?_⟩
  · rw [Metric.mem_ball]
    calc dist α w
        ≤ dist α (β : ℂ_[p]) + dist (β : ℂ_[p]) w := dist_triangle _ _ _
      _ = ‖(β : ℂ_[p]) - α‖ + dist w (β : ℂ_[p]) := by rw [dist_comm α, dist_eq_norm, dist_comm w]
      _ < ε / 2 + ε / 2 := add_lt_add hα_dist hβ
      _ = ε := add_halves ε
  · refine ⟨Q, hQ_monic.ne_zero, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact (Polynomial.mem_roots hR_monic.ne_zero).mp hα_root

theorem OMA.solution : type_of% @OMA.S_mo_369426.main := by
  intro p hp r f a ha D hne
  set R : ℝ≥0∞ := ENNReal.ofReal ((p : ℝ) ^ (-r))
  have hpr : 0 < (p : ℝ) ^ (-r) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.1.pos) _
  have hR_pos : 0 < R := ENNReal.ofReal_pos.mpr hpr
  have hD_eq : Metric.eball (0 : ℂ_[p]) R = D := by
    ext z
    simp only [D, R, Metric.mem_eball, Metric.mem_ball, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hpr]
  have hne' : ∃ x ∈ Metric.eball (0 : ℂ_[p]) R, ∃ y ∈ Metric.eball (0 : ℂ_[p]) R, f x ≠ f y := by
    simpa [hD_eq] using hne
  obtain ⟨x₀, hx₀, hf'⟩ := exists_fderiv_ne_zero_of_hasFPowerSeriesOnBall hR_pos ha hne'
  have hx₀D : x₀ ∈ D := by rwa [← hD_eq]
  have hstrict : HasStrictFDerivAt f (fderiv ℂ_[p] f x₀) x₀ :=
    (ha.analyticAt_of_mem hx₀).hasStrictFDerivAt
  set L : ℂ_[p] →L[ℂ_[p]] ℂ_[p] := fderiv ℂ_[p] f x₀
  set c : ℂ_[p] := L 1
  have hc : c ≠ 0 := by
    intro hc0
    apply hf'
    apply ContinuousLinearMap.ext
    intro v
    have hv : L v = v • L 1 := by
      simpa using L.map_smul v 1
    simp [L, hv, c, hc0]
  let e : ℂ_[p] ≃L[ℂ_[p]] ℂ_[p] :=
    ContinuousLinearEquiv.equivOfInverse L (c⁻¹ • ContinuousLinearMap.id ℂ_[p] ℂ_[p])
      (fun v => by
        have hv : L v = v • L 1 := by simpa using L.map_smul v 1
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hv, c]
        rw [mul_comm v c]
        exact inv_mul_cancel_left₀ hc v)
      (fun v => by
        have hv : L (c⁻¹ * v) = (c⁻¹ * v) • L 1 := by simpa using L.map_smul (c⁻¹ * v) 1
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hv, c]
        rw [mul_assoc, mul_comm v c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul])
  have he_eq : (e : ℂ_[p] →L[ℂ_[p]] ℂ_[p]) = L := rfl
  have hmap : Filter.map f (𝓝 x₀) = 𝓝 (f x₀) := by
    rw [← he_eq] at hstrict
    exact hstrict.map_nhds_eq_of_equiv
  have hmem_nhds : f '' D ∈ 𝓝 (f x₀) := by
    rw [← hmap]
    exact Filter.image_mem_map (Metric.isOpen_ball.mem_nhds hx₀D)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  obtain ⟨α, hα_ball, hα_alg⟩ := exists_isAlgebraic_mem_ball_padicComplex p (f x₀) hε
  obtain ⟨z, hzD, hfz⟩ := hball hα_ball
  exact ⟨z, hzD, hfz.symm ▸ hα_alg⟩
