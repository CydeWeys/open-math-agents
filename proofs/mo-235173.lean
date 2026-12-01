import OMAStatements.S_mo_235173
import Mathlib

open OMA.S_mo_235173
open WeierstrassCurve Polynomial
open scoped Classical

private abbrev exK : Type := RatFunc (ZMod 2)
private abbrev exL : Type := AlgebraicClosure exK
private noncomputable abbrev exT : exK := RatFunc.X
private noncomputable abbrev exW : WeierstrassCurve exK := ⟨1, exT + exT⁻¹ ^ 2, 0, 0, 1⟩

private lemma ex_char2 : (2 : exK) = 0 := CharP.cast_eq_zero exK 2

private lemma exW_Δ : exW.Δ = 1 := by
  have h2 : (2 : exK) = 0 := ex_char2
  have h4 : (4 : exK) = 0 := by linear_combination 2 * h2
  have hb2 : exW.b₂ = 1 := by
    simp only [WeierstrassCurve.b₂, exW]
    linear_combination (exT + exT⁻¹ ^ 2) * h4
  have hb4 : exW.b₄ = 0 := by
    simp only [WeierstrassCurve.b₄, exW]
    ring
  have hb6 : exW.b₆ = 0 := by
    simp only [WeierstrassCurve.b₆, exW]
    linear_combination h4
  have hb8 : exW.b₈ = 1 := by
    simp only [WeierstrassCurve.b₈, exW]
    linear_combination (exT + exT⁻¹ ^ 2) * h4
  rw [WeierstrassCurve.Δ, hb2, hb4, hb6, hb8]
  linear_combination -h2

private instance : exW.IsElliptic := ⟨exW_Δ ▸ isUnit_one⟩

private lemma ratFunc_not_sq_of_odd_natDegree (p : (ZMod 2)[X]) (hp0 : p ≠ 0)
    (hp : Odd p.natDegree) (d : exK) :
    d ^ 2 ≠ algebraMap (ZMod 2)[X] exK p := by
  intro hd
  have hden0 : d.denom ≠ 0 := RatFunc.denom_ne_zero d
  have hdiv : (algebraMap (ZMod 2)[X] exK d.num) ^ 2 =
      algebraMap (ZMod 2)[X] exK p * (algebraMap (ZMod 2)[X] exK d.denom) ^ 2 := by
    have hnd := RatFunc.num_div_denom d
    have hdenK0 : algebraMap (ZMod 2)[X] exK d.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective (ZMod 2))).mpr hden0
    rw [← hnd, div_pow] at hd
    exact (div_eq_iff (pow_ne_zero 2 hdenK0)).mp hd
  have hpoly : d.num ^ 2 = p * d.denom ^ 2 := by
    apply RatFunc.algebraMap_injective (ZMod 2)
    simpa only [map_pow, map_mul] using hdiv
  have hnum0 : d.num ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hpoly
    exact mul_ne_zero hp0 (pow_ne_zero 2 hden0) hpoly.symm
  have hdeg := congrArg natDegree hpoly
  rw [natDegree_pow' (by simp [hnum0]), natDegree_mul hp0 (pow_ne_zero 2 hden0),
    natDegree_pow' (by simp [hden0])] at hdeg
  rcases hp with ⟨k, hk⟩
  omega

private lemma ratFunc_quad_no_root (u : exK) :
    u ^ 2 + exT * u + 1 ≠ 0 := by
  intro hu
  have hden0 : u.denom ≠ 0 := RatFunc.denom_ne_zero u
  have hdenK0 : algebraMap (ZMod 2)[X] exK u.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective (ZMod 2))).mpr hden0
  have hnd := RatFunc.num_div_denom u
  have hX : exT = algebraMap (ZMod 2)[X] exK Polynomial.X := RatFunc.algebraMap_X.symm
  rw [← hnd, hX] at hu
  have hpoly_K : algebraMap (ZMod 2)[X] exK
      (u.num ^ 2 + Polynomial.X * u.num * u.denom + u.denom ^ 2) = 0 := by
    simp only [map_add, map_pow, map_mul]
    calc (algebraMap (ZMod 2)[X] exK u.num) ^ 2 +
          algebraMap (ZMod 2)[X] exK Polynomial.X * algebraMap (ZMod 2)[X] exK u.num *
            algebraMap (ZMod 2)[X] exK u.denom +
          (algebraMap (ZMod 2)[X] exK u.denom) ^ 2
        = (algebraMap (ZMod 2)[X] exK u.denom) ^ 2 *
            ((algebraMap (ZMod 2)[X] exK u.num / algebraMap (ZMod 2)[X] exK u.denom) ^ 2 +
              algebraMap (ZMod 2)[X] exK Polynomial.X *
                (algebraMap (ZMod 2)[X] exK u.num / algebraMap (ZMod 2)[X] exK u.denom) +
              1) := by
          field_simp [hdenK0]
      _ = (algebraMap (ZMod 2)[X] exK u.denom) ^ 2 * 0 := by rw [hu]
      _ = 0 := mul_zero _
  have hpoly : u.num ^ 2 + Polynomial.X * u.num * u.denom + u.denom ^ 2 = 0 :=
    RatFunc.algebraMap_injective (ZMod 2) (by simpa using hpoly_K)
  have hcop : IsCoprime u.num u.denom := RatFunc.isCoprime_num_denom u
  have hunit_num : IsUnit u.num := by
    rcases hcop.pow_right (n := 2) with ⟨r, s, hrs⟩
    refine IsUnit.of_mul_eq_one (r + s * (-(u.num + Polynomial.X * u.denom))) ?_
    linear_combination hrs - s * hpoly
  have hunit_den : IsUnit u.denom := by
    rcases hcop.symm.pow_right (n := 2) with ⟨r, s, hrs⟩
    refine IsUnit.of_mul_eq_one (r + s * (-(Polynomial.X * u.num + u.denom))) ?_
    linear_combination hrs - s * hpoly
  have hd1 : u.num.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit_num
  have hd2 : u.denom.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit_den
  have hnum0 : u.num ≠ 0 := hunit_num.ne_zero
  have heq : Polynomial.X * u.num * u.denom = -(u.num ^ 2 + u.denom ^ 2) := by
    linear_combination hpoly
  have hdegL : (Polynomial.X * u.num * u.denom).natDegree = 1 := by
    rw [natDegree_mul (mul_ne_zero X_ne_zero hnum0) hden0, natDegree_mul X_ne_zero hnum0,
      natDegree_X, hd1, hd2]
  have hdegR : (-(u.num ^ 2 + u.denom ^ 2)).natDegree ≤ 0 := by
    rw [natDegree_neg]
    refine (natDegree_add_le _ _).trans ?_
    have hp1 : (u.num ^ 2).natDegree ≤ 0 := (natDegree_pow_le).trans (by simp [hd1])
    have hp2 : (u.denom ^ 2).natDegree ≤ 0 := (natDegree_pow_le).trans (by simp [hd2])
    exact max_le hp1 hp2
  have hdeg_eq := congrArg natDegree heq
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235173.main) := by
  intro hmain
  have ht0 : exT ≠ 0 := RatFunc.X_ne_zero
  have ht_alg : exT = algebraMap (ZMod 2)[X] exK Polynomial.X := RatFunc.algebraMap_X.symm
  have h2K : (2 : exK) = 0 := ex_char2
  have hnot_perf : ¬ PerfectField exK := by
    intro hperf
    have : PerfectField exK := hperf
    obtain ⟨c, hc⟩ := surjective_frobenius exK 2 exT
    rw [frobenius_def, ht_alg] at hc
    exact ratFunc_not_sq_of_odd_natDegree Polynomial.X X_ne_zero (by simp) c hc
  have h2L : (2 : exL) = 0 := by rw [← map_ofNat (algebraMap exK exL) 2, h2K, map_zero]
  have hT_K : exW.toAffine.Nonsingular 0 1 := by
    rw [← exW.toAffine.equation_iff_nonsingular]
    simp [Affine.equation_iff', exW]
  have hT_L : (exW.baseChange exL).toAffine.Nonsingular 0 1 := by
    rw [Affine.nonsingular_iff']
    refine ⟨?_, Or.inl ?_⟩
    · simp [Affine.equation_iff', exW]
    · simp [exW]
  let T_K : exW.toAffine.Point := .some 0 1 hT_K
  let T : PointBar exW := .some 0 1 hT_L
  have h2T : (2 : ℕ) • T = 0 := by
    rw [two_nsmul]
    refine Affine.Point.add_of_Y_eq rfl ?_
    change (1 : exL) = -(1 : exL) - algebraMap exK exL 1 * 0 - algebraMap exK exL 0
    simp only [map_one, map_zero, mul_zero, sub_zero]
    linear_combination h2L
  have hT_ord : ∃ T : PointBar exW, T ≠ 0 ∧ 2 • T = 0 := ⟨T, by simp [T], h2T⟩
  let a : exK := exT ^ 2
  let b : exK := exT ^ 3 + exT ^ 2 + 1
  have hP_K : exW.toAffine.Nonsingular a b := by
    rw [← exW.toAffine.equation_iff_nonsingular, Affine.equation_iff']
    simp only [a, b, zero_mul, add_zero]
    have h_eq : (exT ^ 3 + exT ^ 2 + 1) ^ 2 + 1 * exT ^ 2 * (exT ^ 3 + exT ^ 2 + 1) -
        ((exT ^ 2) ^ 3 + (exT + exT⁻¹ ^ 2) * (exT ^ 2) ^ 2 + 1) =
        2 * (exT ^ 5 + exT ^ 4 + exT ^ 3 + exT ^ 2) := by
      field_simp [ht0]
      ring
    rw [h_eq, h2K, zero_mul]
  have hP_L : (exW.baseChange exL).toAffine.Nonsingular
      (algebraMap exK exL a) (algebraMap exK exL b) := by
    rw [Affine.nonsingular_iff']
    refine ⟨Affine.Equation.map (f := algebraMap exK exL) hP_K.1, Or.inr ?_⟩
    change 2 * algebraMap exK exL b + algebraMap exK exL 1 * algebraMap exK exL a +
      algebraMap exK exL 0 ≠ 0
    simp only [map_one, map_zero, one_mul, add_zero]
    have haL : 2 * algebraMap exK exL b + algebraMap exK exL a = algebraMap exK exL a := by
      linear_combination h2L * algebraMap exK exL b
    rw [haL]
    exact (map_ne_zero_iff _ (algebraMap exK exL).injective).mpr (pow_ne_zero 2 ht0)
  let P_K : exW.toAffine.Point := .some a b hP_K
  let P : PointBar exW := .some (algebraMap exK (AlgebraicClosure exK) a)
    (algebraMap exK (AlgebraicClosure exK) b) hP_L
  have hnot_sq : ¬ ((∃ c : exK, c ^ 2 = a) ∧ ∃ d : exK, d ^ 2 = b) := by
    rintro ⟨_, ⟨d, hd⟩⟩
    have hb_poly : b = algebraMap (ZMod 2)[X] exK (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) := by
      simp only [b, map_add, map_pow, map_one, ← ht_alg]
    have hp0 : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : (ZMod 2)[X]) ≠ 0 := by
      intro h0
      have := congrArg (eval 0) h0
      simp at this
    have hp_deg : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by
      compute_degree!
    rw [hb_poly] at hd
    exact ratFunc_not_sq_of_odd_natDegree _ hp0 (by rw [hp_deg]; exact ⟨1, by ring⟩) d hd
  let f : exK[X] := Polynomial.X ^ 2 + C exT * Polynomial.X + 1
  have hlt : (C exT * Polynomial.X + 1).degree < (Polynomial.X ^ 2 : exK[X]).degree := by
    rw [degree_X_pow]
    exact (degree_add_le _ _).trans_lt
      (max_lt ((degree_C_mul_X_le exT).trans_lt (by norm_num)) (degree_one_le.trans_lt (by norm_num)))
  have hf_monic : f.Monic := by
    rw [show f = Polynomial.X ^ 2 + (C exT * Polynomial.X + 1) by simp only [f, add_assoc]]
    exact (monic_X_pow 2).add_of_left hlt
  have hf_deg : f.natDegree = 2 := by
    rw [show f = Polynomial.X ^ 2 + (C exT * Polynomial.X + 1) by simp only [f, add_assoc],
      natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  have hfL_deg : (f.map (algebraMap exK exL)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap exK exL).injective,
      Polynomial.degree_eq_natDegree hf_monic.ne_zero, hf_deg]
    simp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (f.map (algebraMap exK exL)) hfL_deg
  have hx_sq : x ^ 2 = algebraMap exK exL exT * x + 1 := by
    have hx' : x ^ 2 + algebraMap exK exL exT * x + 1 = 0 := by
      simpa [f, eval_map, eval₂_add, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X, eval₂_one] using hx
    linear_combination hx' - h2L * (algebraMap exK exL exT * x + 1)
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero, zero_add] at hx_sq
    exact zero_ne_one hx_sq
  let y₁ : exL := x + 1 + algebraMap exK exL exT⁻¹
  set tL : exL := algebraMap exK exL exT
  have htL0 : tL ≠ 0 := (map_ne_zero_iff _ (algebraMap exK exL).injective).mpr ht0
  have ha1 : (exW.baseChange exL).toAffine.a₁ = 1 := by simp [exW]
  have ha2 : (exW.baseChange exL).toAffine.a₂ = tL + tL⁻¹ ^ 2 := by simp [exW, tL]
  have ha3 : (exW.baseChange exL).toAffine.a₃ = 0 := by simp [exW]
  have ha4 : (exW.baseChange exL).toAffine.a₄ = 0 := by simp [exW]
  have ha6 : (exW.baseChange exL).toAffine.a₆ = 1 := by simp [exW]
  have hP₁ : (exW.baseChange exL).toAffine.Nonsingular x y₁ := by
    rw [Affine.nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [Affine.equation_iff', ha1, ha2, ha3, ha4, ha6]
      have hy₁_eq : y₁ = x + 1 + tL⁻¹ := by simp [y₁, tL]
      have hx3 : x ^ 3 = (tL ^ 2 + 1) * x + tL := by
        calc x ^ 3 = x * x ^ 2 := by ring
          _ = x * (tL * x + 1) := by rw [hx_sq]
          _ = tL * x ^ 2 + x := by ring
          _ = tL * (tL * x + 1) + x := by rw [hx_sq]
          _ = (tL ^ 2 + 1) * x + tL := by ring
      have h3 : (3 : exL) = 1 := by linear_combination h2L
      rw [hy₁_eq]
      calc (x + 1 + tL⁻¹) ^ 2 + 1 * x * (x + 1 + tL⁻¹) + 0 * (x + 1 + tL⁻¹) -
          (x ^ 3 + (tL + tL⁻¹ ^ 2) * x ^ 2 + 0 * x + 1)
          = 2 * x ^ 2 + (3 + 3 * tL⁻¹) * x + (1 + 2 * tL⁻¹ + tL⁻¹ ^ 2) -
              (x ^ 3 + (tL + tL⁻¹ ^ 2) * x ^ 2 + 1) := by ring
        _ = (1 + tL⁻¹) * x + (1 + tL⁻¹ ^ 2) -
              (((tL ^ 2 + 1) * x + tL) + (tL + tL⁻¹ ^ 2) * (tL * x + 1) + 1) := by
              rw [hx3, hx_sq, h2L, h3]; ring
        _ = 2 * (-tL ^ 2 * x - tL) := by field_simp [htL0]; ring
        _ = 0 := by rw [h2L, zero_mul]
    · rw [ha1, ha3]
      have hdy : 2 * y₁ + 1 * x + 0 = x := by linear_combination h2L * y₁
      rw [hdy]
      exact hx0
  let P₁ : PointBar exW := .some x y₁ hP₁
  have h2P₁ : 2 • P₁ = P := by
    rw [two_nsmul]
    have hy_ne : y₁ ≠ (exW.baseChange exL).toAffine.negY x y₁ := by
      intro hy
      rw [Affine.negY, ha1, ha3] at hy
      have hx_zero : x = 0 := by linear_combination hy - h2L * y₁
      exact hx0 hx_zero
    rw [Affine.Point.add_self_of_Y_ne hy_ne]
    simp only [P, Affine.Point.some.injEq]
    have hslope : (exW.baseChange exL).toAffine.slope x x y₁ y₁ = tL⁻¹ * x + tL := by
      rw [Affine.slope_of_Y_ne rfl hy_ne, Affine.negY, ha1, ha2, ha3, ha4]
      have hdenom : y₁ - (-y₁ - 1 * x - 0) = x := by linear_combination h2L * y₁
      have hnum : 3 * x ^ 2 + 2 * (tL + tL⁻¹ ^ 2) * x + 0 - 1 * y₁ =
          x * (tL⁻¹ * x + tL) := by
        have h3 : (3 : exL) = 1 := by linear_combination h2L
        have hy₁_eq : y₁ = x + 1 + tL⁻¹ := by simp [y₁, tL]
        rw [h3, h2L, hy₁_eq]
        calc 1 * x ^ 2 + 0 * (tL + tL⁻¹ ^ 2) * x + 0 - 1 * (x + 1 + tL⁻¹)
            = (tL * x + 1) - (x + 1 + tL⁻¹) := by rw [hx_sq]; ring
          _ = tL⁻¹ * (tL * x + 1) + tL * x - 2 * (x + tL⁻¹) := by
              field_simp [htL0]; ring
          _ = x * (tL⁻¹ * x + tL) := by rw [← hx_sq, h2L]; ring
      rw [hdenom, hnum, mul_div_cancel_left₀ _ hx0]
    constructor
    · rw [Affine.addX, hslope, ha1, ha2]
      calc (tL⁻¹ * x + tL) ^ 2 + 1 * (tL⁻¹ * x + tL) - (tL + tL⁻¹ ^ 2) - x - x
          = tL⁻¹ ^ 2 * (x ^ 2 - tL * x - 1) + tL ^ 2 + 2 * (tL⁻¹ * x) := by
              field_simp [htL0]; ring
        _ = (algebraMap exK exL) a := by
              rw [hx_sq, h2L]; simp [a, tL]
    · rw [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, hslope, ha1, ha2, ha3]
      have hax : (tL⁻¹ * x + tL) ^ 2 + 1 * (tL⁻¹ * x + tL) - (tL + tL⁻¹ ^ 2) - x - x = tL ^ 2 := by
        calc (tL⁻¹ * x + tL) ^ 2 + 1 * (tL⁻¹ * x + tL) - (tL + tL⁻¹ ^ 2) - x - x
            = tL⁻¹ ^ 2 * (x ^ 2 - tL * x - 1) + tL ^ 2 + 2 * (tL⁻¹ * x) := by
                field_simp [htL0]; ring
          _ = tL ^ 2 := by rw [hx_sq, h2L]; ring
      have hy₁_eq : y₁ = x + 1 + tL⁻¹ := by simp [y₁, tL]
      rw [hax, hy₁_eq]
      calc -((tL⁻¹ * x + tL) * (tL ^ 2 - x) + (x + 1 + tL⁻¹)) - 1 * tL ^ 2 - 0
          = tL⁻¹ * (x ^ 2 - tL * x - 1) + (tL ^ 3 + tL ^ 2 + 1) -
              2 * (tL ^ 3 + tL ^ 2 + 1) := by
              field_simp [htL0]; ring
        _ = (algebraMap exK exL) b := by
              rw [hx_sq, h2L]; simp [b, tL]
  have hnot_rat : ¬ ∃ R : PointBar exW, IsRational exW R ∧ 2 • R = P := by
    rintro ⟨R, hR_rat, hR2⟩
    have hR_ne : R ≠ 0 := by
      intro h0
      rw [h0, nsmul_zero] at hR2
      exact (by simp [P] : (0 : PointBar exW) ≠ P) hR2
    rcases hR_rat with rfl | ⟨rx, ry, hR_L, rfl⟩
    · exact hR_ne rfl
    have hx_in_K : ∃ u : exK, x = algebraMap exK exL u := by
      let Q : PointBar exW := P₁ - Affine.Point.some (algebraMap exK exL rx) (algebraMap exK exL ry) hR_L
      have hQ2 : 2 • Q = 0 := by
        rw [nsmul_sub, h2P₁, hR2, sub_self]
      have hQ_or : Q = 0 ∨ Q = T := by
        cases hQ : Q with
        | zero => exact Or.inl rfl
        | some qx qy hQ' =>
          right
          have hQneg : Q = -Q := by
            rw [eq_neg_iff_add_eq_zero, ← two_nsmul]
            exact hQ2
          rw [hQ, Affine.Point.neg_some, Affine.Point.some.injEq] at hQneg
          have hqx0 : qx = 0 := by
            have := hQneg.2
            change qy = -qy - algebraMap exK exL 1 * qx - algebraMap exK exL 0 at this
            simp only [map_one, map_zero, one_mul, sub_zero] at this
            linear_combination this - h2L * qy
          have hqy_sq : qy ^ 2 = 1 := by
            have hEq := hQ'.1
            rw [Affine.equation_iff', hqx0] at hEq
            simp [exW] at hEq
            linear_combination hEq
          have hqy1 : qy = 1 := by
            have hsq0 : (qy - 1) ^ 2 = 0 := by
              linear_combination hqy_sq - h2L * (qy - 1)
            exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          subst hqx0 hqy1
          rfl
      rcases hQ_or with hQ0 | hQT
      · have hP₁R : P₁ = .some (algebraMap exK exL rx) (algebraMap exK exL ry) hR_L :=
          sub_eq_zero.mp hQ0
        exact ⟨rx, (Affine.Point.some.inj hP₁R).1⟩
      · have hP₁RT : P₁ = .some (algebraMap exK exL rx) (algebraMap exK exL ry) hR_L + T := by
          rw [← hQT, add_comm, sub_add_cancel]
        by_cases hrx0 : rx = 0
        · exfalso
          have hrxL0 : algebraMap exK exL rx = 0 := by rw [hrx0, map_zero]
          have hxrep : (Affine.Point.some (algebraMap exK exL rx) (algebraMap exK exL ry) hR_L :
              PointBar exW).xRep = T.xRep := by
            simp only [Affine.Point.xRep_some, hrxL0, T]
          rcases Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep hxrep with hRT | hRT
          · have h20 : (2 : ℕ) • (Affine.Point.some (algebraMap exK exL rx)
                (algebraMap exK exL ry) hR_L : PointBar exW) = 0 := by rw [hRT]; exact h2T
            exact absurd (h20.symm.trans hR2) (by simp [P])
          · have h20 : (2 : ℕ) • (Affine.Point.some (algebraMap exK exL rx)
                (algebraMap exK exL ry) hR_L : PointBar exW) = 0 := by
              rw [hRT, two_nsmul, ← neg_add, ← two_nsmul, h2T, neg_zero]
            exact absurd (h20.symm.trans hR2) (by simp [P])
        · have hrxL0 : algebraMap exK exL rx ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap exK exL).injective).mpr hrx0
          have hadd := Affine.Point.add_of_X_ne (W := (exW.baseChange exL).toAffine)
            (x₁ := algebraMap exK exL rx) (x₂ := 0) (y₁ := algebraMap exK exL ry) (y₂ := 1)
            (h₁ := hR_L) (h₂ := hT_L) hrxL0
          change (Affine.Point.some (algebraMap exK exL rx) (algebraMap exK exL ry) hR_L :
            PointBar exW) + T = _ at hadd
          rw [hadd] at hP₁RT
          have hx_eq := (Affine.Point.some.inj hP₁RT).1
          let u : exK := ((ry - 1) / rx) ^ 2 + (ry - 1) / rx - (exT + exT⁻¹ ^ 2) - rx
          refine ⟨u, ?_⟩
          rw [hx_eq]
          simp [Affine.addX, Affine.slope_of_X_ne hrxL0, exW, u]
    rcases hx_in_K with ⟨u, rfl⟩
    have hu : u ^ 2 + exT * u + 1 = 0 := by
      apply (algebraMap exK exL).injective
      push_cast
      linear_combination hx_sq + h2L * (algebraMap exK exL exT * algebraMap exK exL u + 1)
    exact ratFunc_quad_no_root u hu
  have hdeg := hmain exK 2 hnot_perf exW hT_ord a b hP_L hnot_rat hnot_sq 1 le_rfl x y₁ hP₁
    (by simpa using h2P₁)
  have hf_sep : f.Separable := by
    rw [Polynomial.separable_def']
    refine ⟨0, C exT⁻¹, ?_⟩
    have hf_der : derivative f = C exT := by
      simp only [f, derivative_add, derivative_X_pow, derivative_mul, derivative_C,
        derivative_X, derivative_one, zero_mul, add_zero, mul_one]
      rw [Nat.cast_ofNat, h2K, C_0, zero_mul, zero_add, zero_add]
    rw [hf_der, zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ ht0, map_one]
  have hx_aeval : Polynomial.aeval x f = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hx
  have hx_sep : IsSeparable exK x := hf_sep.of_dvd (minpoly.dvd exK x hx_aeval)
  have hadj_eq : IntermediateField.adjoin exK ({x, y₁} : Set exL) =
      IntermediateField.adjoin exK ({x} : Set exL) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact IntermediateField.subset_adjoin exK _ rfl
      · change x + 1 + algebraMap exK exL exT⁻¹ ∈ IntermediateField.adjoin exK ({x} : Set exL)
        exact add_mem (add_mem (IntermediateField.subset_adjoin exK _ rfl) (one_mem _))
          (IntermediateField.algebraMap_mem _ exT⁻¹)
    · exact IntermediateField.adjoin.mono _ _ _ (by simp)
  have hadj_sep : Algebra.IsSeparable exK (IntermediateField.adjoin exK ({x, y₁} : Set exL)) := by
    rw [hadj_eq]
    exact (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable exK exL).mpr hx_sep
  have hinsep_one : Field.finInsepDegree exK (IntermediateField.adjoin exK ({x, y₁} : Set exL)) = 1 :=
    IntermediateField.finrank_eq_one_iff_eq_top.mpr
      ((separableClosure.eq_top_iff exK _).mpr hadj_sep)
  rw [hinsep_one] at hdeg
  omega
