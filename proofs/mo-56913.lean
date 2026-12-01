import OMAStatements.S_mo_56913

open OMA.S_mo_56913

private abbrev S2 := ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
private abbrev S4 := ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

private def mkE3 (x₀ x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x₀, x₁, x₂]

private def mkE5 (z₀ z₁ z₂ z₃ z₄ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![z₀, z₁, z₂, z₃, z₄]

private lemma norm_mkE3_sq (a b c : ℝ) : ‖mkE3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  simp [mkE3, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

private lemma norm_eq_one_of_sq {E : Type*} [NormedAddCommGroup E] (v : E) (hv : ‖v‖ ^ 2 = 1) :
    ‖v‖ = 1 := by nlinarith [norm_nonneg v]

private lemma S2_norm_sq (x : S2) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have hx : ‖x.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at hx
  simpa [Real.norm_eq_abs, sq_abs] using hx

private lemma S4_norm_sq (z : S4) :
    z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 + z.1 3 ^ 2 + z.1 4 ^ 2 = 1 := by
  have hz : ‖z.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp z.2, one_pow]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_five] at hz
  simpa [Real.norm_eq_abs, sq_abs] using hz

private def aCoord (x : S2) : ℝ := x.1 0 ^ 2 + x.1 1 ^ 2
private def bCoord (y : S2) : ℝ := y.1 0 ^ 2 + y.1 1 ^ 2

private lemma aCoord_nonneg (x : S2) : 0 ≤ aCoord x := by unfold aCoord; positivity
private lemma bCoord_nonneg (y : S2) : 0 ≤ bCoord y := by unfold bCoord; positivity
private lemma aCoord_le_one (x : S2) : aCoord x ≤ 1 := by
  unfold aCoord; linarith [S2_norm_sq x, sq_nonneg (x.1 2)]
private lemma bCoord_le_one (y : S2) : bCoord y ≤ 1 := by
  unfold bCoord; linarith [S2_norm_sq y, sq_nonneg (y.1 2)]

private noncomputable def lam (x y : S2) : ℝ :=
  if aCoord x + bCoord y = 0 then 1
  else Real.sqrt (1 - aCoord x * bCoord y / (aCoord x + bCoord y))

private lemma lam_pos (x y : S2) : 0 < lam x y := by
  unfold lam
  split_ifs with h
  · exact zero_lt_one
  · have ha := aCoord_nonneg x
    have hb := bCoord_nonneg y
    have hs : 0 < aCoord x + bCoord y := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    have h4 : 4 * (aCoord x * bCoord y) ≤ (aCoord x + bCoord y) ^ 2 := by
      have : 0 ≤ (aCoord x - bCoord y) ^ 2 := sq_nonneg _
      linarith
    have hs2 : aCoord x + bCoord y ≤ 2 := by linarith [aCoord_le_one x, bCoord_le_one y]
    have hfrac : aCoord x * bCoord y / (aCoord x + bCoord y) ≤ 1 / 2 := by
      rw [div_le_iff₀ hs]
      calc aCoord x * bCoord y ≤ (aCoord x + bCoord y) ^ 2 / 4 := by linarith
        _ = (aCoord x + bCoord y) / 4 * (aCoord x + bCoord y) := by ring
        _ ≤ (2 / 4) * (aCoord x + bCoord y) := by gcongr
        _ = 1 / 2 * (aCoord x + bCoord y) := by ring
    exact Real.sqrt_pos.mpr (by linarith)

private lemma lam_le_one (x y : S2) : lam x y ≤ 1 := by
  unfold lam
  split_ifs with h
  · exact le_rfl
  · have ha := aCoord_nonneg x
    have hb := bCoord_nonneg y
    have hs : 0 < aCoord x + bCoord y := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    have hfrac : 0 ≤ aCoord x * bCoord y / (aCoord x + bCoord y) := by positivity
    exact Real.sqrt_le_one.mpr (by linarith)

private lemma lam_sq_mul_sum (x y : S2) :
    lam x y ^ 2 * (aCoord x + bCoord y) = aCoord x + bCoord y - aCoord x * bCoord y := by
  unfold lam
  split_ifs with h
  · have ha := aCoord_nonneg x
    have hb := bCoord_nonneg y
    have ha0 : aCoord x = 0 := by linarith
    have hb0 : bCoord y = 0 := by linarith
    simp [ha0, hb0]
  · have ha := aCoord_nonneg x
    have hb := bCoord_nonneg y
    have hs : 0 < aCoord x + bCoord y := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    have h4 : 4 * (aCoord x * bCoord y) ≤ (aCoord x + bCoord y) ^ 2 := by
      have : 0 ≤ (aCoord x - bCoord y) ^ 2 := sq_nonneg _
      linarith
    have hs2 : aCoord x + bCoord y ≤ 2 := by linarith [aCoord_le_one x, bCoord_le_one y]
    have hnn : 0 ≤ 1 - aCoord x * bCoord y / (aCoord x + bCoord y) := by
      have : aCoord x * bCoord y / (aCoord x + bCoord y) ≤ 1 / 2 := by
        rw [div_le_iff₀ hs]
        calc aCoord x * bCoord y ≤ (aCoord x + bCoord y) ^ 2 / 4 := by linarith
          _ = (aCoord x + bCoord y) / 4 * (aCoord x + bCoord y) := by ring
          _ ≤ (2 / 4) * (aCoord x + bCoord y) := by gcongr
          _ = 1 / 2 * (aCoord x + bCoord y) := by ring
      linarith
    rw [Real.sq_sqrt hnn]
    field_simp

private noncomputable def mapVec (p : S2 × S2) : EuclideanSpace ℝ (Fin 5) :=
  let l := lam p.1 p.2
  mkE5 (l * p.1.1 0) (l * p.1.1 1) (l * p.2.1 0) (l * p.2.1 1) (p.1.1 2 * p.2.1 2)

private lemma mapVec_norm_sq (p : S2 × S2) : ‖mapVec p‖ = 1 := by
  have hsq : ‖mapVec p‖ ^ 2 = 1 := by
    simp only [mapVec, mkE5, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_five, Real.norm_eq_abs, sq_abs]
    change (lam p.1 p.2 * p.1.1 0) ^ 2 + (lam p.1 p.2 * p.1.1 1) ^ 2 +
        (lam p.1 p.2 * p.2.1 0) ^ 2 + (lam p.1 p.2 * p.2.1 1) ^ 2 +
        (p.1.1 2 * p.2.1 2) ^ 2 = 1
    have hl : (lam p.1 p.2 * p.1.1 0) ^ 2 + (lam p.1 p.2 * p.1.1 1) ^ 2 +
        (lam p.1 p.2 * p.2.1 0) ^ 2 + (lam p.1 p.2 * p.2.1 1) ^ 2 =
        lam p.1 p.2 ^ 2 * (aCoord p.1 + bCoord p.2) := by
      unfold aCoord bCoord; ring
    have h2 : p.1.1 2 ^ 2 = 1 - aCoord p.1 := by
      have := S2_norm_sq p.1; unfold aCoord; linarith
    have h3 : p.2.1 2 ^ 2 = 1 - bCoord p.2 := by
      have := S2_norm_sq p.2; unfold bCoord; linarith
    calc (lam p.1 p.2 * p.1.1 0) ^ 2 + (lam p.1 p.2 * p.1.1 1) ^ 2 +
          (lam p.1 p.2 * p.2.1 0) ^ 2 + (lam p.1 p.2 * p.2.1 1) ^ 2 +
          (p.1.1 2 * p.2.1 2) ^ 2
        = lam p.1 p.2 ^ 2 * (aCoord p.1 + bCoord p.2) + p.1.1 2 ^ 2 * p.2.1 2 ^ 2 := by
          rw [hl]; ring
      _ = (aCoord p.1 + bCoord p.2 - aCoord p.1 * bCoord p.2) +
          (1 - aCoord p.1) * (1 - bCoord p.2) := by
          rw [lam_sq_mul_sum, h2, h3]
      _ = 1 := by ring
  nlinarith [norm_nonneg (mapVec p)]

private noncomputable def mapS4 (p : S2 × S2) : S4 :=
  ⟨mapVec p, mem_sphere_zero_iff_norm.mpr (mapVec_norm_sq p)⟩

private lemma continuous_coord3 (k : Fin 3) : Continuous (fun x : S2 => x.1 k) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp continuous_subtype_val

private lemma continuous_aCoord : Continuous aCoord :=
  ((continuous_coord3 0).pow 2).add ((continuous_coord3 1).pow 2)

private lemma continuous_bCoord : Continuous bCoord :=
  ((continuous_coord3 0).pow 2).add ((continuous_coord3 1).pow 2)

private lemma continuous_lam_mul (f : S2 × S2 → ℝ) (hf : Continuous f)
    (hf0 : ∀ p : S2 × S2, aCoord p.1 + bCoord p.2 = 0 → f p = 0) :
    Continuous (fun p : S2 × S2 => lam p.1 p.2 * f p) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases h0 : aCoord p₀.1 + bCoord p₀.2 = 0
  · have hfp0 : f p₀ = 0 := hf0 p₀ h0
    have hzero : lam p₀.1 p₀.2 * f p₀ = 0 := by rw [hfp0, mul_zero]
    rw [ContinuousAt, hzero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun p : S2 × S2 => ‖f p‖)
      (fun p => norm_nonneg _) (fun p => ?_) ?_
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [lam_pos p.1 p.2], lam_le_one p.1 p.2⟩)
    · have ht := (hf.continuousAt (x := p₀)).norm
      rw [ContinuousAt, hfp0, norm_zero] at ht
      exact ht
  · have hcont_sum : Continuous (fun p : S2 × S2 => aCoord p.1 + bCoord p.2) :=
      (continuous_aCoord.comp continuous_fst).add (continuous_bCoord.comp continuous_snd)
    have h_ev : ∀ᶠ p in nhds p₀, aCoord p.1 + bCoord p.2 ≠ 0 :=
      hcont_sum.continuousAt.eventually_ne h0
    have h_eq : (fun p : S2 × S2 => lam p.1 p.2 * f p) =ᶠ[nhds p₀]
        (fun p : S2 × S2 => Real.sqrt (1 - aCoord p.1 * bCoord p.2 / (aCoord p.1 + bCoord p.2)) * f p) := by
      filter_upwards [h_ev] with p hp
      simp [lam, hp]
    refine ContinuousAt.congr ?_ h_eq.symm
    refine ContinuousAt.mul ?_ hf.continuousAt
    refine ContinuousAt.sqrt ?_
    refine continuousAt_const.sub ?_
    refine ContinuousAt.div ?_ hcont_sum.continuousAt h0
    exact (continuous_aCoord.comp continuous_fst).continuousAt.mul
      (continuous_bCoord.comp continuous_snd).continuousAt

private lemma continuous_mapS4 : Continuous mapS4 := by
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous (fun p : S2 × S2 => ![lam p.1 p.2 * p.1.1 0, lam p.1 p.2 * p.1.1 1,
      lam p.1 p.2 * p.2.1 0, lam p.1 p.2 * p.2.1 1, p.1.1 2 * p.2.1 2]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_lam_mul (fun p => p.1.1 0) ((continuous_coord3 0).comp continuous_fst) fun p hp => by
        have ha : aCoord p.1 = 0 := by linarith [aCoord_nonneg p.1, bCoord_nonneg p.2]
        unfold aCoord at ha; nlinarith [sq_nonneg (p.1.1 0), sq_nonneg (p.1.1 1)]
    · exact continuous_lam_mul (fun p => p.1.1 1) ((continuous_coord3 1).comp continuous_fst) fun p hp => by
        have ha : aCoord p.1 = 0 := by linarith [aCoord_nonneg p.1, bCoord_nonneg p.2]
        unfold aCoord at ha; nlinarith [sq_nonneg (p.1.1 0), sq_nonneg (p.1.1 1)]
    · exact continuous_lam_mul (fun p => p.2.1 0) ((continuous_coord3 0).comp continuous_snd) fun p hp => by
        have hb : bCoord p.2 = 0 := by linarith [aCoord_nonneg p.1, bCoord_nonneg p.2]
        unfold bCoord at hb; nlinarith [sq_nonneg (p.2.1 0), sq_nonneg (p.2.1 1)]
    · exact continuous_lam_mul (fun p => p.2.1 1) ((continuous_coord3 1).comp continuous_snd) fun p hp => by
        have hb : bCoord p.2 = 0 := by linarith [aCoord_nonneg p.1, bCoord_nonneg p.2]
        unfold bCoord at hb; nlinarith [sq_nonneg (p.2.1 0), sq_nonneg (p.2.1 1)]
    · exact ((continuous_coord3 2).comp continuous_fst).mul ((continuous_coord3 2).comp continuous_snd)
  exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.comp hc

private lemma mapS4_respects (p q : S2 × S2) (hpq : diagonalOrbits.r p q) :
    mapS4 p = mapS4 q := by
  induction hpq with
  | rel x y hxy =>
      rcases hxy with ⟨⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩
      apply Subtype.ext
      apply PiLp.ext
      intro i
      have ha : aCoord x.1 = aCoord y.1 := by unfold aCoord; rw [h10, h11]
      have hb : bCoord x.2 = bCoord y.2 := by unfold bCoord; rw [h20, h21]
      have hl : lam x.1 x.2 = lam y.1 y.2 := by simp only [lam, ha, hb]
      fin_cases i <;> simp [mapS4, mapVec, mkE5, hl, h10, h11, h20, h21, h12, h22]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma reflects_pair_eq (x x' y y' : S2)
    (hx0 : x.1 0 = x'.1 0) (hx1 : x.1 1 = x'.1 1) (hx2 : x.1 2 = -x'.1 2)
    (hy0 : y.1 0 = y'.1 0) (hy1 : y.1 1 = y'.1 1) (hy2 : y.1 2 = -y'.1 2) :
    (Quotient.mk diagonalOrbits (x, y) : Quotient diagonalOrbits) =
      Quotient.mk diagonalOrbits (x', y') := by
  apply Quotient.sound
  exact Relation.EqvGen.rel (x, y) (x', y')
    ⟨⟨hx0.symm, hx1.symm, by linarith⟩, ⟨hy0.symm, hy1.symm, by linarith⟩⟩

private lemma mapS4_injective_aux (p q : S2 × S2) (h : mapS4 p = mapS4 q) :
    (Quotient.mk diagonalOrbits p : Quotient diagonalOrbits) = Quotient.mk diagonalOrbits q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨x', y'⟩
  have heq : ∀ i : Fin 5, (mapS4 (x, y)).1 i = (mapS4 (x', y')).1 i :=
    fun i => congrArg (fun z : S4 => z.1 i) h
  have h0 : lam x y * x.1 0 = lam x' y' * x'.1 0 := heq 0
  have h1 : lam x y * x.1 1 = lam x' y' * x'.1 1 := heq 1
  have h2 : lam x y * y.1 0 = lam x' y' * y'.1 0 := heq 2
  have h3 : lam x y * y.1 1 = lam x' y' * y'.1 1 := heq 3
  have h4 : x.1 2 * y.1 2 = x'.1 2 * y'.1 2 := heq 4
  have hl_pos := lam_pos x y
  have hl'_pos := lam_pos x' y'
  have hA : lam x y ^ 2 * aCoord x = lam x' y' ^ 2 * aCoord x' := by
    calc lam x y ^ 2 * aCoord x
        = (lam x y * x.1 0) ^ 2 + (lam x y * x.1 1) ^ 2 := by unfold aCoord; ring
      _ = (lam x' y' * x'.1 0) ^ 2 + (lam x' y' * x'.1 1) ^ 2 := by rw [h0, h1]
      _ = lam x' y' ^ 2 * aCoord x' := by unfold aCoord; ring
  have hB : lam x y ^ 2 * bCoord y = lam x' y' ^ 2 * bCoord y' := by
    calc lam x y ^ 2 * bCoord y
        = (lam x y * y.1 0) ^ 2 + (lam x y * y.1 1) ^ 2 := by unfold bCoord; ring
      _ = (lam x' y' * y'.1 0) ^ 2 + (lam x' y' * y'.1 1) ^ 2 := by rw [h2, h3]
      _ = lam x' y' ^ 2 * bCoord y' := by unfold bCoord; ring
  have hsum : aCoord x + bCoord y - aCoord x * bCoord y =
      aCoord x' + bCoord y' - aCoord x' * bCoord y' := by
    rw [← lam_sq_mul_sum, ← lam_sq_mul_sum, mul_add, mul_add, hA, hB]
  have ha_eq : aCoord x = aCoord x' := by
    let k := lam x' y' ^ 2 / lam x y ^ 2
    have hk_pos : 0 < k := by positivity
    have hak : aCoord x = k * aCoord x' := by
      simp only [k]; field_simp; rw [mul_comm (aCoord x)]; exact hA
    have hbk : bCoord y = k * bCoord y' := by
      simp only [k]; field_simp; rw [mul_comm (bCoord y)]; exact hB
    by_cases hk1 : k = 1
    · rw [hak, hk1, one_mul]
    · have hzero : (k - 1) * ((aCoord x' + bCoord y') - (k + 1) * (aCoord x' * bCoord y')) = 0 := by
        have h1' : (k - 1) * ((aCoord x' + bCoord y') - (k + 1) * (aCoord x' * bCoord y')) =
            (k * aCoord x' + k * bCoord y' - (k * aCoord x') * (k * bCoord y')) -
            (aCoord x' + bCoord y' - aCoord x' * bCoord y') := by ring
        rw [h1', ← hak, ← hbk, hsum, sub_self]
      have hrel : aCoord x' + bCoord y' = (k + 1) * (aCoord x' * bCoord y') := by
        rcases mul_eq_zero.mp hzero with h_k | h_r
        · exact absurd (sub_eq_zero.mp h_k) hk1
        · linarith
      have hk_le : k ≤ 1 := by
        by_cases hprod : aCoord x' * bCoord y' = 0
        · rw [hprod, mul_zero] at hrel
          have ha'0 : aCoord x' = 0 := by linarith [aCoord_nonneg x', bCoord_nonneg y']
          have hb'0 : bCoord y' = 0 := by linarith [aCoord_nonneg x', bCoord_nonneg y']
          have ha0 : aCoord x = 0 := by rw [hak, ha'0, mul_zero]
          have hb0 : bCoord y = 0 := by rw [hbk, hb'0, mul_zero]
          have hl1 : lam x y = 1 := by simp [lam, ha0, hb0]
          have hl'1 : lam x' y' = 1 := by simp [lam, ha'0, hb'0]
          simp only [k, hl1, hl'1]; norm_num
        · have h1'' : k * (aCoord x' * bCoord y') ≤ bCoord y' := by
            have := mul_le_mul_of_nonneg_right (by linarith [aCoord_le_one x, hak] : k * aCoord x' ≤ 1)
              (bCoord_nonneg y')
            linarith
          have h2'' : k * (aCoord x' * bCoord y') ≤ aCoord x' := by
            have := mul_le_mul_of_nonneg_right (by linarith [bCoord_le_one y, hbk] : k * bCoord y' ≤ 1)
              (aCoord_nonneg x')
            linarith
          have hp_pos : 0 < aCoord x' * bCoord y' :=
            lt_of_le_of_ne (mul_nonneg (aCoord_nonneg x') (bCoord_nonneg y')) (Ne.symm hprod)
          have hle_prod : 2 * k * (aCoord x' * bCoord y') ≤ (k + 1) * (aCoord x' * bCoord y') := by linarith
          nlinarith
      have hk_ge : 1 ≤ k := by
        let k' := lam x y ^ 2 / lam x' y' ^ 2
        have hak' : aCoord x' = k' * aCoord x := by
          simp only [k']; field_simp; rw [mul_comm (aCoord x')]; exact hA.symm
        have hbk' : bCoord y' = k' * bCoord y := by
          simp only [k']; field_simp; rw [mul_comm (bCoord y')]; exact hB.symm
        have hrel' : aCoord x + bCoord y = (k' + 1) * (aCoord x * bCoord y) := by
          have hk'1 : k' ≠ 1 := by
            intro h; apply hk1; simp only [k, k'] at *; field_simp at h ⊢; linarith
          have hzero' : (k' - 1) * ((aCoord x + bCoord y) - (k' + 1) * (aCoord x * bCoord y)) = 0 := by
            have h1' : (k' - 1) * ((aCoord x + bCoord y) - (k' + 1) * (aCoord x * bCoord y)) =
                (k' * aCoord x + k' * bCoord y - (k' * aCoord x) * (k' * bCoord y)) -
                (aCoord x + bCoord y - aCoord x * bCoord y) := by ring
            rw [h1', ← hak', ← hbk', hsum, sub_self]
          rcases mul_eq_zero.mp hzero' with h_k | h_r
          · exact absurd (sub_eq_zero.mp h_k) hk'1
          · linarith
        have hk'_le : k' ≤ 1 := by
          by_cases hprod : aCoord x * bCoord y = 0
          · rw [hprod, mul_zero] at hrel'
            have ha0 : aCoord x = 0 := by linarith [aCoord_nonneg x, bCoord_nonneg y]
            have hb0 : bCoord y = 0 := by linarith [aCoord_nonneg x, bCoord_nonneg y]
            have ha'0 : aCoord x' = 0 := by rw [hak', ha0, mul_zero]
            have hb'0 : bCoord y' = 0 := by rw [hbk', hb0, mul_zero]
            have hl1 : lam x y = 1 := by simp [lam, ha0, hb0]
            have hl'1 : lam x' y' = 1 := by simp [lam, ha'0, hb'0]
            simp only [k', hl1, hl'1]; norm_num
          · have h1'' : k' * (aCoord x * bCoord y) ≤ bCoord y := by
              have := mul_le_mul_of_nonneg_right (by linarith [aCoord_le_one x', hak'] : k' * aCoord x ≤ 1)
                (bCoord_nonneg y)
              linarith
            have h2'' : k' * (aCoord x * bCoord y) ≤ aCoord x := by
              have := mul_le_mul_of_nonneg_right (by linarith [bCoord_le_one y', hbk'] : k' * bCoord y ≤ 1)
                (aCoord_nonneg x)
              linarith
            have hp_pos : 0 < aCoord x * bCoord y :=
              lt_of_le_of_ne (mul_nonneg (aCoord_nonneg x) (bCoord_nonneg y)) (Ne.symm hprod)
            have hle_prod : 2 * k' * (aCoord x * bCoord y) ≤ (k' + 1) * (aCoord x * bCoord y) := by linarith
            nlinarith
        have hkk' : k * k' = 1 := by simp only [k, k']; field_simp
        nlinarith
      exact absurd (le_antisymm hk_le hk_ge) hk1
  have hb_eq : bCoord y = bCoord y' := by
    have hprod : (1 - aCoord x) * (bCoord y - bCoord y') = 0 := by
      have h1' : (1 - aCoord x) * (bCoord y - bCoord y') =
          (aCoord x + bCoord y - aCoord x * bCoord y) -
          (aCoord x' + bCoord y' - aCoord x' * bCoord y') := by
        rw [ha_eq]; ring
      rw [h1', hsum, sub_self]
    by_cases ha1 : aCoord x = 1
    · have hl2 : lam x y ^ 2 = lam x' y' ^ 2 := by
        have := hA; rw [ha1, ← ha_eq, ha1] at this; simpa using this
      have hB' : lam x y ^ 2 * bCoord y = lam x y ^ 2 * bCoord y' := by
        rw [hB, hl2]
      exact mul_left_cancel₀ (pow_ne_zero 2 hl_pos.ne') hB'
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (Ne.symm ha1)))
  have hl_eq : lam x y = lam x' y' := by simp only [lam, ha_eq, hb_eq]
  have hx0 : x.1 0 = x'.1 0 := mul_left_cancel₀ hl_pos.ne' (h0.trans (by rw [hl_eq]))
  have hx1 : x.1 1 = x'.1 1 := mul_left_cancel₀ hl_pos.ne' (h1.trans (by rw [hl_eq]))
  have hy0 : y.1 0 = y'.1 0 := mul_left_cancel₀ hl_pos.ne' (h2.trans (by rw [hl_eq]))
  have hy1 : y.1 1 = y'.1 1 := mul_left_cancel₀ hl_pos.ne' (h3.trans (by rw [hl_eq]))
  have hx2_sq : x.1 2 ^ 2 = x'.1 2 ^ 2 := by
    have := S2_norm_sq x; have := S2_norm_sq x'; unfold aCoord at ha_eq; linarith
  have hy2_sq : y.1 2 ^ 2 = y'.1 2 ^ 2 := by
    have := S2_norm_sq y; have := S2_norm_sq y'; unfold bCoord at hb_eq; linarith
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hx2_sq with hx2 | hx2
  · by_cases hx2_0 : x.1 2 = 0
    · have hx'2_0 : x'.1 2 = 0 := by linarith
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hy2_sq with hy2 | hy2
      · have hx : x = x' := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> assumption)
        have hy : y = y' := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> assumption)
        rw [hx, hy]
      · exact reflects_pair_eq x x' y y' hx0 hx1 (by linarith) hy0 hy1 hy2
    · have hy2 : y.1 2 = y'.1 2 := mul_left_cancel₀ hx2_0 (h4.trans (by rw [hx2]))
      have hx : x = x' := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> assumption)
      have hy : y = y' := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> assumption)
      rw [hx, hy]
  · by_cases hx2_0 : x.1 2 = 0
    · have hx'2_0 : x'.1 2 = 0 := by linarith
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hy2_sq with hy2 | hy2
      · have hx2' : x.1 2 = x'.1 2 := by rw [hx2_0, hx'2_0]
        have hx : x = x' := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> assumption)
        have hy : y = y' := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> assumption)
        rw [hx, hy]
      · exact reflects_pair_eq x x' y y' hx0 hx1 (by linarith) hy0 hy1 hy2
    · have hy2 : y.1 2 = -y'.1 2 := by
        apply mul_left_cancel₀ hx2_0
        calc x.1 2 * y.1 2 = x'.1 2 * y'.1 2 := h4
          _ = (-x.1 2) * y'.1 2 := by rw [hx2, neg_neg]
          _ = x.1 2 * (-y'.1 2) := by ring
      exact reflects_pair_eq x x' y y' hx0 hx1 hx2 hy0 hy1 hy2

private lemma lam_eq_inv_sqrt {x y : S2} {μ S : ℝ}
    (hμ_pos : 0 < μ) (hS_pos : 0 < S)
    (hax : aCoord x + bCoord y = μ * S)
    (hsum : aCoord x + bCoord y - aCoord x * bCoord y = S) :
    lam x y = 1 / Real.sqrt μ := by
  have h1 := lam_sq_mul_sum x y
  rw [hsum, hax] at h1
  have h2 : lam x y ^ 2 * μ * S = 1 * S := by rw [mul_assoc, h1, one_mul]
  have h3 : lam x y ^ 2 * μ = 1 := mul_right_cancel₀ hS_pos.ne' h2
  have hlam_sq : lam x y ^ 2 = 1 / μ := by rw [eq_div_iff hμ_pos.ne']; exact h3
  have h_rhs : (1 / Real.sqrt μ) ^ 2 = 1 / μ := by
    rw [one_div, inv_pow, Real.sq_sqrt hμ_pos.le, one_div]
  exact (sq_eq_sq₀ (lam_pos x y).le (by positivity)).mp (hlam_sq.trans h_rhs.symm)

private lemma mapS4_surjective : Function.Surjective mapS4 := by
  intro z
  let p0 := z.1 0
  let p1 := z.1 1
  let q0 := z.1 2
  let q1 := z.1 3
  let t := z.1 4
  have hz := S4_norm_sq z
  let A := p0 ^ 2 + p1 ^ 2
  let B := q0 ^ 2 + q1 ^ 2
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hAB : A + B = 1 - t ^ 2 := by unfold A B p0 p1 q0 q1 t; linarith
  have hS_le : A + B ≤ 1 := by linarith [sq_nonneg t]
  by_cases hS0 : A + B = 0
  · have hp0 : p0 = 0 := by unfold A at hS0; nlinarith [sq_nonneg p0, sq_nonneg p1]
    have hp1 : p1 = 0 := by unfold A at hS0; nlinarith [sq_nonneg p0, sq_nonneg p1]
    have hq0 : q0 = 0 := by unfold B at hS0; nlinarith [sq_nonneg q0, sq_nonneg q1]
    have hq1 : q1 = 0 := by unfold B at hS0; nlinarith [sq_nonneg q0, sq_nonneg q1]
    have ht2 : t ^ 2 = 1 := by linarith
    let x : S2 := ⟨mkE3 0 0 1, mem_sphere_zero_iff_norm.mpr (by
      have hsq : ‖mkE3 0 0 1‖ ^ 2 = 1 := by
        simp [mkE3, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      nlinarith [norm_nonneg (mkE3 0 0 1)])⟩
    let y : S2 := ⟨mkE3 0 0 t, mem_sphere_zero_iff_norm.mpr (by
      have hsq : ‖mkE3 0 0 t‖ ^ 2 = 1 := by
        simp [mkE3, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, ht2]
      nlinarith [norm_nonneg (mkE3 0 0 t)])⟩
    refine ⟨(x, y), ?_⟩
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [mapS4, mapVec, mkE5, x, y, mkE3, hp0, hp1, hq0, hq1, p0, p1, q0, q1, t]
  · let S := A + B
    have hS_pos : 0 < S := lt_of_le_of_ne (add_nonneg hA hB) (Ne.symm hS0)
    let disc := S ^ 2 - 4 * A * B * S
    have hdisc : 0 ≤ disc := by
      have h4AB : 4 * A * B ≤ S ^ 2 := by
        have : 0 ≤ (A - B) ^ 2 := sq_nonneg _
        unfold S; linarith
      have : 4 * A * B * S ≤ S ^ 2 := by
        calc 4 * A * B * S ≤ 4 * A * B * 1 := by gcongr
          _ ≤ S ^ 2 := by linarith
      unfold disc; linarith
    let μ := if A * B = 0 then (1 : ℝ) else 2 * S / (S + Real.sqrt disc)
    have hμ_ge : 1 ≤ μ := by
      unfold μ
      split_ifs with h
      · exact le_rfl
      · have hAB_pos : 0 < A * B := lt_of_le_of_ne (mul_nonneg hA hB) (Ne.symm h)
        have hsqrt_lt : Real.sqrt disc < S := by
          rw [Real.sqrt_lt' hS_pos]
          unfold disc
          nlinarith
        rw [le_div_iff₀ (by linarith [Real.sqrt_nonneg disc])]
        linarith
    have hμ_le : μ ≤ 2 := by
      unfold μ
      split_ifs with h
      · norm_num
      · rw [div_le_iff₀ (by linarith [Real.sqrt_nonneg disc])]
        linarith [Real.sqrt_nonneg disc]
    have hμ_quad : A * B * μ ^ 2 - S * μ + S = 0 := by
      unfold μ
      split_ifs with h
      · rw [h]; ring
      · have hden : S + Real.sqrt disc ≠ 0 := by linarith [Real.sqrt_nonneg disc]
        have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc
        field_simp
        nlinarith [hsq]
    let a := μ * A
    let b := μ * B
    have ha_nn : 0 ≤ a := by positivity
    have hb_nn : 0 ≤ b := by positivity
    have hab_sum : a + b - a * b = S := by
      calc a + b - a * b = μ * S - (A * B * μ ^ 2) := by unfold a b S; ring
        _ = S := by linarith [hμ_quad]
    have ht_eq : (1 - a) * (1 - b) = t ^ 2 := by
      have : (1 - a) * (1 - b) = 1 - (a + b - a * b) := by ring
      rw [this, hab_sum]
      unfold S; linarith [hAB]
    have hab_le2 : a + b ≤ 2 := by
      calc a + b = μ * S := by unfold a b S; ring
        _ ≤ 2 * 1 := mul_le_mul hμ_le hS_le hS_pos.le (by norm_num)
        _ = 2 := by norm_num
    have ha_le1 : a ≤ 1 := by
      by_contra h
      have ha1 : 1 < a := not_le.mp h
      have hb1 : b < 1 := by linarith [hab_le2]
      have hneg : (1 - a) * (1 - b) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith [sq_nonneg t, ht_eq]
    have hb_le1 : b ≤ 1 := by
      by_contra h
      have hb1 : 1 < b := not_le.mp h
      have ha1 : a < 1 := by linarith [hab_le2]
      have hneg : (1 - a) * (1 - b) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith [sq_nonneg t, ht_eq]
    let sm := Real.sqrt μ
    have hsm_pos : 0 < sm := Real.sqrt_pos.mpr (by linarith)
    have hsm_sq : sm ^ 2 = μ := Real.sq_sqrt (by linarith)
    have h1a_nn : 0 ≤ 1 - a := by linarith
    have h1b_nn : 0 ≤ 1 - b := by linarith
    let x2 : ℝ := Real.sqrt (1 - a)
    let y2 : ℝ := if 1 - a = 0 then Real.sqrt (1 - b) else t / x2
    have hx2_sq : x2 ^ 2 = 1 - a := Real.sq_sqrt h1a_nn
    have hy2_sq : y2 ^ 2 = 1 - b := by
      unfold y2
      split_ifs with ha1
      · exact Real.sq_sqrt h1b_nn
      · have hx2_pos : 0 < x2 := Real.sqrt_pos.mpr (lt_of_le_of_ne h1a_nn (Ne.symm ha1))
        rw [div_pow, hx2_sq, ← ht_eq]
        field_simp
    have hxy2 : x2 * y2 = t := by
      unfold y2
      split_ifs with ha1
      · have hx20 : x2 = 0 := by simp [x2, ha1]
        have ht0 : t = 0 := by
          rw [ha1, zero_mul] at ht_eq
          exact sq_eq_zero_iff.mp ht_eq.symm
        simp [hx20, ht0]
      · have hx2_pos : 0 < x2 := Real.sqrt_pos.mpr (lt_of_le_of_ne h1a_nn (Ne.symm ha1))
        field_simp
    let x : S2 := ⟨mkE3 (sm * p0) (sm * p1) x2, mem_sphere_zero_iff_norm.mpr (by
      have hsq : ‖mkE3 (sm * p0) (sm * p1) x2‖ ^ 2 = 1 := by
        rw [norm_mkE3_sq]
        calc (sm * p0) ^ 2 + (sm * p1) ^ 2 + x2 ^ 2
            = sm ^ 2 * A + x2 ^ 2 := by unfold A; ring
          _ = μ * A + (1 - a) := by rw [hsm_sq, hx2_sq]
          _ = 1 := by unfold a; ring
      exact norm_eq_one_of_sq _ hsq)⟩
    let y : S2 := ⟨mkE3 (sm * q0) (sm * q1) y2, mem_sphere_zero_iff_norm.mpr (by
      have hsq : ‖mkE3 (sm * q0) (sm * q1) y2‖ ^ 2 = 1 := by
        rw [norm_mkE3_sq]
        calc (sm * q0) ^ 2 + (sm * q1) ^ 2 + y2 ^ 2
            = sm ^ 2 * B + y2 ^ 2 := by unfold B; ring
          _ = μ * B + (1 - b) := by rw [hsm_sq, hy2_sq]
          _ = 1 := by unfold b; ring
      exact norm_eq_one_of_sq _ hsq)⟩
    have hax : aCoord x = a := by
      change (sm * p0) ^ 2 + (sm * p1) ^ 2 = a
      calc (sm * p0) ^ 2 + (sm * p1) ^ 2 = sm ^ 2 * A := by unfold A; ring
        _ = a := by rw [hsm_sq]
    have hby : bCoord y = b := by
      change (sm * q0) ^ 2 + (sm * q1) ^ 2 = b
      calc (sm * q0) ^ 2 + (sm * q1) ^ 2 = sm ^ 2 * B := by unfold B; ring
        _ = b := by rw [hsm_sq]
    have hμ_pos : 0 < μ := by linarith only [hμ_ge]
    have hsum_ab : aCoord x + bCoord y = μ * S := by
      rw [hax, hby]
      show μ * A + μ * B = μ * (A + B)
      ring
    have hdiff_ab : aCoord x + bCoord y - aCoord x * bCoord y = S := by
      rw [hax, hby, hab_sum]
    have hl_val : lam x y = 1 / sm :=
      lam_eq_inv_sqrt hμ_pos hS_pos hsum_ab hdiff_ab
    refine ⟨(x, y), ?_⟩
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i
    · change lam x y * (sm * p0) = p0
      rw [hl_val, one_div, ← mul_assoc, inv_mul_cancel₀ hsm_pos.ne', one_mul]
    · change lam x y * (sm * p1) = p1
      rw [hl_val, one_div, ← mul_assoc, inv_mul_cancel₀ hsm_pos.ne', one_mul]
    · change lam x y * (sm * q0) = q0
      rw [hl_val, one_div, ← mul_assoc, inv_mul_cancel₀ hsm_pos.ne', one_mul]
    · change lam x y * (sm * q1) = q1
      rw [hl_val, one_div, ← mul_assoc, inv_mul_cancel₀ hsm_pos.ne', one_mul]
    · change x2 * y2 = t; exact hxy2

theorem OMA.solution : type_of% @OMA.S_mo_56913.main := by
  let f : Quotient diagonalOrbits → S4 := Quotient.lift mapS4 mapS4_respects
  have hf_cont : Continuous f := continuous_mapS4.quotient_lift _
  have hf_inj : Function.Injective f := by
    intro a b hab
    refine Quotient.inductionOn₂ a b (fun p q hpq => ?_) hab
    exact mapS4_injective_aux p q hpq
  have hf_surj : Function.Surjective f := by
    intro z
    obtain ⟨p, hp⟩ := mapS4_surjective z
    exact ⟨Quotient.mk diagonalOrbits p, hp⟩
  let e : Quotient diagonalOrbits ≃ S4 := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hf_cont⟩
