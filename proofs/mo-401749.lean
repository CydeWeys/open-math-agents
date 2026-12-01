import OMAStatements.S_mo_401749

open MeasureTheory ProbabilityTheory OMA.S_mo_401749

private lemma paretoMeasure_Ioi_ge {vP x : ℝ} (hvP : 0 < vP) (hx : vP ≤ x) :
    ENNReal.ofReal ((1 / 2 : ℝ) * vP ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)))
      ≤ paretoMeasure vP (1 / 2) (Set.Ioi x) := by
  have hxpos : 0 < x := lt_of_lt_of_le hvP hx
  have hsub : Set.Ioc x (2 * x) ⊆ Set.Ioi x := fun _ hy => hy.1
  refine le_trans ?_ (measure_mono hsub)
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioc]
  let c0 : ℝ := (1 / 2 : ℝ) * vP ^ (1 / 2 : ℝ) * (2 * x) ^ (-(3 / 2 : ℝ))
  have hmono : ∀ y ∈ Set.Ioc x (2 * x), ENNReal.ofReal c0 ≤ paretoPDF vP (1 / 2) y := by
    intro y hy
    have hvy : vP ≤ y := hx.trans hy.1.le
    have hypos : 0 < y := lt_of_lt_of_le hvP hvy
    rw [paretoPDF_of_le hvy]
    apply ENNReal.ofReal_le_ofReal
    have hexp : -((1 / 2 : ℝ) + 1) = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]
    have hrpow : (2 * x) ^ (-(3 / 2 : ℝ)) ≤ y ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hypos hy.2 (by norm_num)
    have hpre : 0 ≤ (1 / 2 : ℝ) * vP ^ (1 / 2 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hrpow hpre
  have hle : ∫⁻ _ in Set.Ioc x (2 * x), ENNReal.ofReal c0 ≤
      ∫⁻ y in Set.Ioc x (2 * x), paretoPDF vP (1 / 2) y :=
    setLIntegral_mono' measurableSet_Ioc hmono
  refine le_trans ?_ hle
  rw [setLIntegral_const, Real.volume_Ioc]
  have hdiff : 2 * x - x = x := by ring
  rw [hdiff, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hmul : (2 * x) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (-(3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) :=
    Real.mul_rpow (by norm_num) hxpos.le
  have hxp : x ^ (-(3 / 2 : ℝ)) * x = x ^ (-(1 / 2 : ℝ)) := by
    calc x ^ (-(3 / 2 : ℝ)) * x = x ^ (-(3 / 2 : ℝ)) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (-(3 / 2 : ℝ) + 1) := (Real.rpow_add hxpos _ _).symm
      _ = x ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
  dsimp only [c0]
  rw [hmul]
  exact le_of_eq (by
    calc (1 / 2 : ℝ) * vP ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))
        = (1 / 2 : ℝ) * vP ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (x ^ (-(3 / 2 : ℝ)) * x) := by
          rw [hxp]
      _ = (1 / 2 : ℝ) * vP ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(3 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ))) * x := by
          ring)

private lemma one_sub_ofReal_le_exp {t : ℝ} (ht : 0 ≤ t) :
    1 - ENNReal.ofReal t ≤ ENNReal.ofReal (Real.exp (-t)) := by
  by_cases ht1 : t ≤ 1
  · rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ht]
    apply ENNReal.ofReal_le_ofReal
    linarith [Real.add_one_le_exp (-t)]
  · have h1le : (1 : ENNReal) ≤ ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [tsub_eq_zero_of_le h1le]
    exact bot_le

theorem OMA.solution : type_of% @OMA.S_mo_401749.main := by
  intro Ω _ P _ V q vD vP u c hq0 hq1 hvD hvP hu hc hmeas hindep hlaw
  let Ruin : Set Ω := {ω | ∃ n : ℕ, 1 ≤ n ∧ u + c * n - ∑ j ∈ Finset.Icc 1 n, V j ω < 0}
  have hRuin_eq : Ruin = ⋃ n : ℕ, ⋃ (_ : 1 ≤ n),
      {ω | u + c * (n : ℝ) - ∑ j ∈ Finset.Icc 1 n, V j ω < 0} := by
    ext ω; simp [Ruin]
  have hRuin_meas : MeasurableSet Ruin := by
    rw [hRuin_eq]
    refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => ?_
    have hsum : Measurable (fun ω => ∑ j ∈ Finset.Icc 1 n, V j ω) :=
      Finset.measurable_sum _ fun j _ => hmeas j
    exact measurableSet_lt (measurable_const.sub hsum) measurable_const
  rw [← prob_compl_eq_zero_iff hRuin_meas]
  have hV_neg : ∀ j : ℕ, P {ω | V j ω < 0} = 0 := by
    intro j
    have hpre : {ω | V j ω < 0} = V j ⁻¹' Set.Iio 0 := rfl
    rw [hpre, ← Measure.map_apply (hmeas j) measurableSet_Iio, hlaw j]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    have hdir : Measure.dirac vD (Set.Iio (0 : ℝ)) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Iio]
      have hnot : vD ∉ Set.Iio (0 : ℝ) := by simp; linarith
      simp [hnot]
    have hpar : paretoMeasure vP (1 / 2) (Set.Iio (0 : ℝ)) = 0 := by
      rw [paretoMeasure, withDensity_apply _ measurableSet_Iio]
      exact lintegral_paretoPDF_of_le hvP.le
    rw [hdir, hpar]
    simp
  let Nneg : Set Ω := ⋃ j : ℕ, {ω | V j ω < 0}
  have hNneg_zero : P Nneg = 0 := measure_iUnion_null hV_neg
  let N₀ : ℕ := max 1 (Nat.ceil (vP / c))
  have hN0_ge1 : 1 ≤ N₀ := le_max_left _ _
  let κ : ℝ := q * ((1 / 2 : ℝ) * vP ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)))
  have hκ_pos : 0 < κ := by positivity
  let β : ℝ := κ * (u + c) ^ (-(1 / 2 : ℝ))
  have huc_pos : 0 < u + c := by linarith
  have hβ_pos : 0 < β := by positivity
  have hbound : ∀ N : ℕ, 2 * N₀ ≤ N →
      P Ruinᶜ ≤ ENNReal.ofReal (Real.exp (-(β / 2) * (N : ℝ) ^ (1 / 2 : ℝ))) := by
    intro N hN
    have hN_ge : N₀ ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    let S : Finset ℕ := Finset.Icc N₀ N
    have hsub : Ruinᶜ ⊆ Nneg ∪ ⋂ n ∈ S, V n ⁻¹' Set.Iic (u + c * (n : ℝ)) := by
      intro ω hω
      by_cases hneg : ω ∈ Nneg
      · exact Or.inl hneg
      · right
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
        intro n hn
        have hn1 : 1 ≤ n := hN0_ge1.trans (Finset.mem_Icc.mp hn).1
        by_contra hgt
        push Not at hgt
        have hnonneg : ∀ j ∈ Finset.Icc 1 n, 0 ≤ V j ω := by
          intro j _
          by_contra hlt
          push Not at hlt
          exact hneg (Set.mem_iUnion.mpr ⟨j, hlt⟩)
        have hle_sum : V n ω ≤ ∑ j ∈ Finset.Icc 1 n, V j ω :=
          Finset.single_le_sum hnonneg (Finset.mem_Icc.mpr ⟨hn1, le_refl n⟩)
        exact hω ⟨n, hn1, by linarith⟩
    have hstep1 : P Ruinᶜ ≤ P (⋂ n ∈ S, V n ⁻¹' Set.Iic (u + c * (n : ℝ))) := by
      calc P Ruinᶜ ≤ P (Nneg ∪ ⋂ n ∈ S, V n ⁻¹' Set.Iic (u + c * (n : ℝ))) := measure_mono hsub
        _ ≤ P Nneg + P (⋂ n ∈ S, V n ⁻¹' Set.Iic (u + c * (n : ℝ))) := measure_union_le _ _
        _ = P (⋂ n ∈ S, V n ⁻¹' Set.Iic (u + c * (n : ℝ))) := by rw [hNneg_zero, zero_add]
    have hind : P (⋂ n ∈ S, V n ⁻¹' Set.Iic (u + c * (n : ℝ))) =
        ∏ n ∈ S, P (V n ⁻¹' Set.Iic (u + c * (n : ℝ))) :=
      hindep.meas_biInter fun n _ => ⟨Set.Iic (u + c * (n : ℝ)), measurableSet_Iic, rfl⟩
    have hterm : ∀ n ∈ S, P (V n ⁻¹' Set.Iic (u + c * (n : ℝ))) ≤
        ENNReal.ofReal (Real.exp (-(β * (N : ℝ) ^ (-(1 / 2 : ℝ))))) := by
      intro n hn
      have hn_lo : N₀ ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_hi : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hceil : vP / c ≤ (n : ℝ) := by
        have h1 : Nat.ceil (vP / c) ≤ n := (le_max_right 1 _).trans hn_lo
        exact (Nat.le_ceil (vP / c)).trans (by exact_mod_cast h1)
      have hvP_le : vP ≤ u + c * (n : ℝ) := by
        have : vP ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp hceil
        linarith
      have htail : ENNReal.ofReal (β * (N : ℝ) ^ (-(1 / 2 : ℝ))) ≤
          P (V n ⁻¹' Set.Ioi (u + c * (n : ℝ))) := by
        rw [← Measure.map_apply (hmeas n) measurableSet_Ioi, hlaw n]
        simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
        refine le_trans ?_ le_add_self
        have hpar := paretoMeasure_Ioi_ge hvP hvP_le
        refine le_trans ?_ (mul_le_mul_right hpar (ENNReal.ofReal q))
        rw [← ENNReal.ofReal_mul hq0.le]
        apply ENNReal.ofReal_le_ofReal
        have hxn_pos : 0 < u + c * (n : ℝ) := lt_of_lt_of_le hvP hvP_le
        have hxn_le : u + c * (n : ℝ) ≤ (u + c) * (N : ℝ) := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hN0_ge1.trans hn_lo)
          have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_hi
          nlinarith
        have hrpow : ((u + c) * (N : ℝ)) ^ (-(1 / 2 : ℝ)) ≤ (u + c * (n : ℝ)) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hxn_pos hxn_le (by norm_num)
        rw [Real.mul_rpow huc_pos.le hN_pos.le] at hrpow
        have heq : q * ((1 / 2 : ℝ) * vP ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 : ℝ)) *
            (u + c * (n : ℝ)) ^ (-(1 / 2 : ℝ))) = κ * (u + c * (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
          dsimp only [κ]; ring
        rw [heq]
        dsimp only [β]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hrpow hκ_pos.le
      have hcompl : V n ⁻¹' Set.Iic (u + c * (n : ℝ)) = (V n ⁻¹' Set.Ioi (u + c * (n : ℝ)))ᶜ := by
        ext ω; simp
      rw [hcompl, prob_compl_eq_one_sub ((hmeas n) measurableSet_Ioi)]
      exact (tsub_le_tsub_left htail 1).trans (one_sub_ofReal_le_exp (by positivity))
    refine hstep1.trans ?_
    rw [hind]
    refine (Finset.prod_le_prod' hterm).trans ?_
    rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hcard : S.card = N + 1 - N₀ := Nat.card_Icc N₀ N
    have hcard_ge : (N : ℝ) / 2 ≤ (S.card : ℝ) := by
      have : N ≤ 2 * S.card := by omega
      have hR : (N : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast this
      linarith
    have hrpow_mul : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
      calc (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ (1 / 2 : ℝ) := by congr 1; norm_num
    have h1 : (β / 2) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (S.card : ℝ) * (β * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
      calc (β / 2) * (N : ℝ) ^ (1 / 2 : ℝ)
          = (N : ℝ) / 2 * (β * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [← hrpow_mul]; ring
        _ ≤ (S.card : ℝ) * (β * (N : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_ge (by positivity)
    linarith
  by_contra hne
  have hpos : 0 < (P Ruinᶜ).toReal := ENNReal.toReal_pos hne (measure_ne_top P _)
  let A : ℝ := 2 / (β * (P Ruinᶜ).toReal) + 1
  have hA_pos : 0 < A := by positivity
  let N : ℕ := max (2 * N₀) (Nat.ceil (A ^ 2))
  have hN_ge : 2 * N₀ ≤ N := le_max_left _ _
  have hN_A : A ^ 2 ≤ (N : ℝ) :=
    (Nat.le_ceil (A ^ 2)).trans (Nat.cast_le.mpr (le_max_right (2 * N₀) (Nat.ceil (A ^ 2))))
  have hN_sqrt : A ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (A ^ 2) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hN_A (by norm_num)
    have h2 : (A ^ 2) ^ (1 / 2 : ℝ) = A := by
      rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA_pos.le]
      norm_num
    linarith
  have harg : 1 / (P Ruinᶜ).toReal < (β / 2) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : (β / 2) * A = 1 / (P Ruinᶜ).toReal + β / 2 := by
      dsimp only [A]
      field_simp
    have h2 : (β / 2) * A ≤ (β / 2) * (N : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hN_sqrt (by positivity)
    linarith
  have hexp_lt : Real.exp (-(β / 2) * (N : ℝ) ^ (1 / 2 : ℝ)) < (P Ruinᶜ).toReal := by
    have hE : 1 / (P Ruinᶜ).toReal < Real.exp ((β / 2) * (N : ℝ) ^ (1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp ((β / 2) * (N : ℝ) ^ (1 / 2 : ℝ))]
    have hE' : -(β / 2) * (N : ℝ) ^ (1 / 2 : ℝ) = -((β / 2) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
    rw [hE', Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos _) hpos]
    simpa [one_div] using hE
  have hlt_enn : ENNReal.ofReal (Real.exp (-(β / 2) * (N : ℝ) ^ (1 / 2 : ℝ))) < P Ruinᶜ := by
    conv_rhs => rw [← ENNReal.ofReal_toReal (measure_ne_top P Ruinᶜ)]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hexp_lt
  exact not_lt_of_ge (hbound N hN_ge) hlt_enn
