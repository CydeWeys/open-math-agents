import OMAStatements.S_mo_299622

namespace OMA.S_mo_299622.Proof

open TopologicalSpace
open scoped InnerProductSpace

noncomputable section

private abbrev H2 : Type := lp (fun _ : ℕ => ℂ) 2

private lemma h2_separable : SeparableSpace H2 := by
  let g : (Σ N : ℕ, Fin N → ℚ × ℚ) → H2 :=
    fun ⟨N, c⟩ => ∑ n : Fin N, lp.single 2 n.1 (((c n).1 : ℂ) + ((c n).2 : ℂ) * Complex.I)
  refine ⟨Set.range g, Set.countable_range g, Metric.dense_iff.mpr fun f ε hε => ?_⟩
  have hhas : HasSum (fun n : ℕ => lp.single 2 n (f n)) f :=
    lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) f
  have htend : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, lp.single 2 n (f n))
      Filter.atTop (nhds f) := hhas.tendsto_sum_nat
  rcases (Metric.tendsto_atTop.mp htend) (ε / 2) (half_pos hε) with ⟨N, hN⟩
  have hdist1 : dist (∑ n ∈ Finset.range N, lp.single 2 n (f n)) f < ε / 2 := hN N le_rfl
  let δ : ℝ := ε / (4 * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hrat : ∀ n : Fin N, ∃ q : ℚ × ℚ,
      ‖(((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) - f n.1)‖ < 2 * δ := by
    intro n
    rcases Rat.denseRange_cast.exists_dist_lt (f n.1).re hδ with ⟨q1, hq1⟩
    rcases Rat.denseRange_cast.exists_dist_lt (f n.1).im hδ with ⟨q2, hq2⟩
    refine ⟨(q1, q2), ?_⟩
    have hre : ‖((q1 : ℝ) - (f n.1).re : ℂ)‖ < δ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      simpa [Real.dist_eq] using hq1
    have him : ‖(((q2 : ℝ) - (f n.1).im : ℂ) * Complex.I)‖ < δ := by
      rw [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
      simpa [Real.dist_eq] using hq2
    have hdecomp : (((q1 : ℂ) + (q2 : ℂ) * Complex.I) - f n.1) =
        ((q1 : ℝ) - (f n.1).re : ℂ) + (((q2 : ℝ) - (f n.1).im : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp
    rw [hdecomp]
    calc ‖((q1 : ℝ) - (f n.1).re : ℂ) + (((q2 : ℝ) - (f n.1).im : ℂ) * Complex.I)‖
        ≤ ‖((q1 : ℝ) - (f n.1).re : ℂ)‖ + ‖(((q2 : ℝ) - (f n.1).im : ℂ) * Complex.I)‖ :=
          norm_add_le _ _
      _ < δ + δ := add_lt_add hre him
      _ = 2 * δ := by ring
  choose c hc using hrat
  refine ⟨g ⟨N, c⟩, ?_, ⟨⟨N, c⟩, rfl⟩⟩
  have hsum_eq : ∑ n ∈ Finset.range N, lp.single 2 n (f n) = ∑ n : Fin N, lp.single 2 n.1 (f n.1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => lp.single 2 n (f n))]
  have hdiff : dist (g ⟨N, c⟩) (∑ n ∈ Finset.range N, lp.single 2 n (f n)) < ε / 2 := by
    have hg0 : g ⟨N, c⟩ = ∑ n : Fin N, lp.single 2 n.1 (((c n).1 : ℂ) + ((c n).2 : ℂ) * Complex.I) := rfl
    have hsub : (∑ n : Fin N, lp.single 2 n.1 (((c n).1 : ℂ) + ((c n).2 : ℂ) * Complex.I)) -
          ∑ n : Fin N, lp.single 2 n.1 (f n.1) =
        ∑ n : Fin N, (lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (((c n).1 : ℂ) + ((c n).2 : ℂ) * Complex.I) -
          lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (f n.1)) := by
      rw [Finset.sum_sub_distrib]
    rw [hsum_eq, dist_eq_norm, hg0, hsub]
    have hterm : ∀ n : Fin N,
        ‖lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (((c n).1 : ℂ) + ((c n).2 : ℂ) * Complex.I) -
            lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (f n.1)‖ < 2 * δ := by
      intro n
      have hs : lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (((c n).1 : ℂ) + ((c n).2 : ℂ) * Complex.I) -
            lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (f n.1) =
          lp.single (E := fun _ : ℕ => ℂ) 2 n.1 ((((c n).1 : ℂ) + ((c n).2 : ℂ) * Complex.I) - f n.1) := by
        ext k
        simp [lp.single_apply, Pi.single_apply]
      rw [hs, lp.norm_single (by norm_num)]
      exact hc n
    calc ‖∑ n : Fin N, (lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (((c n).1 : ℂ) + ((c n).2 : ℂ) * Complex.I) -
            lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (f n.1))‖
        ≤ ∑ n : Fin N, ‖lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (((c n).1 : ℂ) + ((c n).2 : ℂ) * Complex.I) -
            lp.single (E := fun _ : ℕ => ℂ) 2 n.1 (f n.1)‖ := norm_sum_le _ _
      _ ≤ ∑ _n : Fin N, (2 * δ) := Finset.sum_le_sum fun n _ => (hterm n).le
      _ = (N : ℝ) * (2 * δ) := by simp
      _ < ε / 2 := by
          dsimp [δ]
          have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          rw [show (N : ℝ) * (2 * (ε / (4 * ((N : ℝ) + 1)))) =
              (ε / 2) * ((N : ℝ) / ((N : ℝ) + 1)) by field_simp; ring]
          have hfrac : (N : ℝ) / ((N : ℝ) + 1) < 1 := (div_lt_one hN1).mpr (lt_add_one (N : ℝ))
          nlinarith
  exact lt_of_le_of_lt (dist_triangle (g ⟨N, c⟩) (∑ n ∈ Finset.range N, lp.single 2 n (f n)) f)
    (by linarith)

private lemma h2_norm_le {x y : H2} (h : ∀ n : ℕ, ‖x n‖ ≤ ‖y n‖) : ‖x‖ ≤ ‖y‖ := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h1 : ‖x‖ ^ (2 : ENNReal).toReal ≤ ‖y‖ ^ (2 : ENNReal).toReal := by
    rw [lp.norm_rpow_eq_tsum hp x, lp.norm_rpow_eq_tsum hp y]
    refine Summable.tsum_le_tsum (fun n => ?_) ?_ ?_
    · exact Real.rpow_le_rpow (norm_nonneg _) (h n) hp.le
    · exact (memℓp_gen_iff hp).mp (lp.memℓp x)
    · exact (memℓp_gen_iff hp).mp (lp.memℓp y)
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp h1

private def K_fun (x : H2) : H2 :=
  ⟨fun n => ((4 : ℂ) ^ n)⁻¹ * x n,
    (lp.memℓp x).norm.mono fun n => by
      simp only [norm_mul, norm_inv, norm_pow]
      have h4 : (1 : ℝ) ≤ ‖(4 : ℂ) ^ n‖ := by
        rw [norm_pow]
        have : ‖(4 : ℂ)‖ = 4 := by norm_num
        rw [this]
        exact one_le_pow₀ (by norm_num)
      calc (‖(4 : ℂ)‖ ^ n)⁻¹ * ‖x n‖
          = (‖(4 : ℂ) ^ n‖)⁻¹ * ‖x n‖ := by rw [norm_pow]
        _ ≤ 1 * ‖x n‖ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ h4) (norm_nonneg _)
        _ = ‖x n‖ := one_mul _⟩

private def K : H2 →L[ℂ] H2 :=
  LinearMap.mkContinuous
    { toFun := K_fun
      map_add' := fun x y => by
        ext n
        change ((4 : ℂ) ^ n)⁻¹ * (x n + y n) = ((4 : ℂ) ^ n)⁻¹ * x n + ((4 : ℂ) ^ n)⁻¹ * y n
        ring
      map_smul' := fun c x => by ext n; dsimp [K_fun]; ring }
    1
    (fun x => by
      simpa using h2_norm_le (x := K_fun x) (y := x) fun n => by
        simp only [K_fun, norm_mul, norm_inv, norm_pow]
        have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        have h4c : ‖(4 : ℂ)‖ = 4 := by norm_num
        rw [h4c]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h4))

private lemma K_apply (x : H2) (n : ℕ) : K x n = ((4 : ℂ) ^ n)⁻¹ * x n := rfl

private lemma K_injective : Function.Injective K := by
  intro x y hxy
  ext n
  have hn : ((4 : ℂ) ^ n)⁻¹ * x n = ((4 : ℂ) ^ n)⁻¹ * y n := congrArg (fun f : H2 => f n) hxy
  have h0 : ((4 : ℂ) ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n (by norm_num))
  exact mul_left_cancel₀ h0 hn

private lemma K_selfAdjoint (x y : H2) : ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  ext n
  simp only [K_apply, RCLike.inner_apply]
  have hstar : starRingEnd ℂ ((4 : ℂ) ^ n)⁻¹ = ((4 : ℂ) ^ n)⁻¹ := by
    have h4 : ((4 : ℂ) ^ n)⁻¹ = ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_pow]; rfl
    rw [h4, Complex.conj_ofReal]
  rw [map_mul, hstar]
  ring

private def D_sub : Submodule ℂ H2 := LinearMap.range K.toLinearMap

private noncomputable def K_equiv : H2 ≃ₗ[ℂ] D_sub :=
  LinearEquiv.ofInjective K.toLinearMap K_injective

private def A_op : D_sub →ₗ[ℂ] H2 := K_equiv.symm.toLinearMap

private lemma K_A (x : D_sub) : K (A_op x) = (x : H2) :=
  congrArg Subtype.val (K_equiv.apply_symm_apply x)

private lemma A_K (y : H2) : A_op ⟨K y, ⟨y, rfl⟩⟩ = y :=
  K_equiv.symm_apply_apply y

private lemma lp_inner_single (n : ℕ) (w : H2) : ⟪lp.single 2 n (1 : ℂ), w⟫_ℂ = w n := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_single n]
  · simp [lp.single_apply]
  · intro m hm
    simp [lp.single_apply, Pi.single_eq_of_ne hm]

private def S_R_fun (x : H2) : H2 :=
  ⟨Nat.rec 0 (fun n _ => x n),
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr (by
      have hs : Summable (fun n : ℕ => ‖x n‖ ^ (2 : ENNReal).toReal) :=
        (memℓp_gen_iff (by norm_num)).mp (lp.memℓp x)
      exact (summable_nat_add_iff 1).mp (by simpa using hs))⟩

private lemma S_R_fun_norm_le (x : H2) : ‖S_R_fun x‖ ≤ 1 * ‖x‖ := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h1 : ‖S_R_fun x‖ ^ (2 : ENNReal).toReal = ‖x‖ ^ (2 : ENNReal).toReal := by
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    have hs : Summable (fun n : ℕ => ‖S_R_fun x n‖ ^ (2 : ENNReal).toReal) :=
      (memℓp_gen_iff hp).mp (lp.memℓp (S_R_fun x))
    rw [hs.tsum_eq_zero_add]
    simp [S_R_fun]
  have hle : ‖S_R_fun x‖ ^ (2 : ENNReal).toReal ≤ ‖x‖ ^ (2 : ENNReal).toReal := h1.le
  simpa using (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp hle

private def S_R : H2 →L[ℂ] H2 :=
  LinearMap.mkContinuous
    { toFun := S_R_fun
      map_add' := fun x y => by
        ext n
        cases n
        · change (0 : ℂ) = 0 + 0
          ring
        · rfl
      map_smul' := fun c x => by
        ext n
        cases n
        · change (0 : ℂ) = c * 0
          ring
        · rfl }
    1
    S_R_fun_norm_le

private lemma S_R_zero (x : H2) : S_R x 0 = 0 := rfl
private lemma S_R_succ (x : H2) (n : ℕ) : S_R x (n + 1) = x n := rfl

private def T_op : H2 →L[ℂ] H2 :=
  ContinuousLinearMap.id ℂ H2 - ((2 : ℂ)⁻¹) • S_R

private def R_op : H2 →L[ℂ] H2 :=
  ContinuousLinearMap.id ℂ H2 - (2 : ℂ) • S_R

private lemma T_op_bijective : Function.Bijective T_op := by
  have hSR_norm : ‖S_R‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound S_R zero_le_one S_R_fun_norm_le
  have hnorm : ‖((2 : ℂ)⁻¹) • S_R‖ < 1 := by
    calc ‖((2 : ℂ)⁻¹) • S_R‖
        ≤ ‖(2 : ℂ)⁻¹‖ * ‖S_R‖ := norm_smul_le (2 : ℂ)⁻¹ S_R
      _ ≤ (2 : ℝ)⁻¹ * 1 := by
          gcongr
          norm_num
      _ < 1 := by norm_num
  have hu : IsUnit T_op := isUnit_one_sub_of_norm_lt_one hnorm
  rcases hu with ⟨u, hu_eq⟩
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · rw [← hu_eq] at h
    have h1 := congrArg (fun v => (↑u⁻¹ : H2 →L[ℂ] H2) v) h
    have hmul : (↑u⁻¹ : H2 →L[ℂ] H2) * (↑u : H2 →L[ℂ] H2) = ContinuousLinearMap.id ℂ H2 := u.inv_mul
    change ((↑u⁻¹ : H2 →L[ℂ] H2) * (↑u : H2 →L[ℂ] H2)) x =
      ((↑u⁻¹ : H2 →L[ℂ] H2) * (↑u : H2 →L[ℂ] H2)) y at h1
    rw [hmul] at h1
    exact h1
  · refine ⟨(↑u⁻¹ : H2 →L[ℂ] H2) y, ?_⟩
    rw [← hu_eq]
    have hmul : (↑u : H2 →L[ℂ] H2) * (↑u⁻¹ : H2 →L[ℂ] H2) = ContinuousLinearMap.id ℂ H2 := u.mul_inv
    change ((↑u : H2 →L[ℂ] H2) * (↑u⁻¹ : H2 →L[ℂ] H2)) y = y
    rw [hmul]
    rfl

private lemma T_K_comm (y : H2) : T_op (K y) = K (R_op y) := by
  ext n
  cases n with
  | zero =>
    change (K y) 0 - (2 : ℂ)⁻¹ * S_R (K y) 0 = ((4 : ℂ) ^ 0)⁻¹ * (y 0 - 2 * S_R y 0)
    simp [K_apply, S_R_zero]
  | succ n =>
    simp only [T_op, R_op, sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, K_apply, S_R_succ]
    rw [pow_succ']
    have h2 : (2 : ℂ)⁻¹ * ((4 : ℂ) ^ n)⁻¹ = ((4 : ℂ) * (4 : ℂ) ^ n)⁻¹ * 2 := by
      have h4 : (4 : ℂ) ≠ 0 := by norm_num
      have h4n : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n h4
      field_simp
      norm_num
    rw [mul_sub, ← mul_assoc, h2]
    ring

private def u_vec : H2 :=
  ⟨fun n => ((2 : ℂ) ^ n)⁻¹,
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mpr (by
      have hsq : (fun n : ℕ => ‖((2 : ℂ) ^ n)⁻¹‖ ^ (2 : ENNReal).toReal) =
          fun n : ℕ => ((4 : ℝ)⁻¹) ^ n := by
        ext n
        have : (2 : ENNReal).toReal = 2 := by norm_num
        rw [this, Real.rpow_two, norm_inv, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num,
          inv_pow, inv_pow, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      rw [hsq]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num))⟩

private lemma u_vec_apply (n : ℕ) : u_vec n = ((2 : ℂ) ^ n)⁻¹ := rfl

private lemma inner_u_vec_R (w : H2) : ⟪u_vec, R_op w⟫_ℂ = 0 := by
  have hSR : ⟪u_vec, S_R w⟫_ℂ = (2 : ℂ)⁻¹ * ⟪u_vec, w⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    have hs : Summable (fun n : ℕ => ⟪u_vec n, S_R w n⟫_ℂ) :=
      (lp.hasSum_inner u_vec (S_R w)).summable
    rw [hs.tsum_eq_zero_add]
    simp only [S_R_zero, inner_zero_right, zero_add, S_R_succ]
    rw [← tsum_mul_left]
    congr 1
    ext n
    simp only [u_vec_apply, RCLike.inner_apply]
    have hconj : starRingEnd ℂ ((2 : ℂ) ^ (n + 1))⁻¹ = (2 : ℂ)⁻¹ * starRingEnd ℂ ((2 : ℂ) ^ n)⁻¹ := by
      have hpow : ((2 : ℂ) ^ (n + 1))⁻¹ = (2 : ℂ)⁻¹ * ((2 : ℂ) ^ n)⁻¹ := by
        rw [pow_succ', mul_inv]
      rw [hpow, map_mul]
      congr 1
      have : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.conj_ofReal]
    rw [hconj]
    ring
  calc ⟪u_vec, R_op w⟫_ℂ
      = ⟪u_vec, w - (2 : ℂ) • S_R w⟫_ℂ := rfl
    _ = ⟪u_vec, w⟫_ℂ - (2 : ℂ) * ⟪u_vec, S_R w⟫_ℂ := by
        rw [inner_sub_right, inner_smul_right]
    _ = ⟪u_vec, w⟫_ℂ - (2 : ℂ) * ((2 : ℂ)⁻¹ * ⟪u_vec, w⟫_ℂ) := by rw [hSR]
    _ = 0 := by ring

private lemma disproof_main : type_of% @OMA.S_mo_299622.main := by
  intro h
  have : SeparableSpace H2 := h2_separable
  have hD_dense : Dense (D_sub : Set H2) := by
    rw [Metric.dense_iff]
    intro f ε hε
    have hhas : HasSum (fun n : ℕ => lp.single 2 n (f n)) f :=
      lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) f
    rcases (Metric.tendsto_atTop.mp hhas.tendsto_sum_nat) ε hε with ⟨N, hN⟩
    refine ⟨∑ n ∈ Finset.range N, lp.single 2 n (f n), hN N le_rfl, ?_⟩
    refine Submodule.sum_mem D_sub fun n _ => ?_
    refine ⟨lp.single 2 n ((4 : ℂ) ^ n * f n), ?_⟩
    ext m
    simp [K_apply, lp.single_apply, Pi.single_apply]
    split_ifs with hmn
    · subst hmn
      have h4 : (4 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp
    · ring
  have hSA : ∀ y z : H2, (∀ x : D_sub, ⟪A_op x, y⟫_ℂ = ⟪(x : H2), z⟫_ℂ) ↔
      ∃ v : D_sub, (v : H2) = y ∧ A_op v = z := by
    intro y z
    constructor
    · intro hxy
      have hyz : y = K z := by
        ext n
        let xn : D_sub := ⟨K (lp.single 2 n 1), ⟨lp.single 2 n 1, rfl⟩⟩
        have hxn := hxy xn
        rw [A_K] at hxn
        change ⟪lp.single 2 n 1, y⟫_ℂ = ⟪K (lp.single 2 n 1), z⟫_ℂ at hxn
        rw [K_selfAdjoint, lp_inner_single, lp_inner_single] at hxn
        exact hxn
      refine ⟨⟨K z, ⟨z, rfl⟩⟩, hyz.symm, A_K z⟩
    · rintro ⟨v, rfl, rfl⟩ x
      rw [← K_A v, ← K_selfAdjoint, K_A]
  have hUnbounded : ¬ ∃ c : ℝ, ∀ x : D_sub, ‖A_op x‖ ≤ c * ‖(x : H2)‖ := by
    rintro ⟨c, hc⟩
    rcases pow_unbounded_of_one_lt (max c 1) (by norm_num : (1 : ℝ) < 4) with ⟨n, hn⟩
    let xn : D_sub := ⟨K (lp.single 2 n 1), ⟨lp.single 2 n 1, rfl⟩⟩
    have hxn := hc xn
    rw [A_K, lp.norm_single (by norm_num), norm_one] at hxn
    have hK_eq : K (lp.single 2 n (1 : ℂ)) = lp.single 2 n (((4 : ℂ) ^ n)⁻¹) := by
      ext m
      simp [K_apply, lp.single_apply, Pi.single_apply]
      split_ifs with hmn
      · subst hmn; simp
      · simp
    have hnorm_x : ‖(xn : H2)‖ = ((4 : ℝ) ^ n)⁻¹ := by
      change ‖K (lp.single 2 n 1)‖ = _
      rw [hK_eq, lp.norm_single (by norm_num), norm_inv, norm_pow,
        show ‖(4 : ℂ)‖ = 4 by norm_num]
    rw [hnorm_x] at hxn
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := pow_pos (by norm_num) n
    have hle : (4 : ℝ) ^ n ≤ c := by
      calc (4 : ℝ) ^ n = 1 * (4 : ℝ) ^ n := (one_mul _).symm
        _ ≤ (c * ((4 : ℝ) ^ n)⁻¹) * (4 : ℝ) ^ n := mul_le_mul_of_nonneg_right hxn h4pos.le
        _ = c := by field_simp
    linarith [le_max_left c 1]
  let S_op : D_sub →ₗ[ℂ] D_sub :=
    { toFun := fun x => ⟨T_op (x : H2), ⟨R_op (A_op x), by
        change K (R_op (A_op x)) = T_op (x : H2)
        rw [← T_K_comm, K_A]⟩⟩
      map_add' := fun x y => by ext n; simp
      map_smul' := fun c x => by ext n; simp }
  have hAS : ∀ x : D_sub, A_op (S_op x) = R_op (A_op x) := by
    intro x
    apply K_injective
    rw [K_A]
    change T_op (x : H2) = K (R_op (A_op x))
    rw [← T_K_comm, K_A]
  have hS_bdd : ∃ c : ℝ, ∀ x : D_sub, ‖(S_op x : H2)‖ + ‖A_op (S_op x)‖ ≤
      c * (‖(x : H2)‖ + ‖A_op x‖) := by
    refine ⟨max ‖T_op‖ ‖R_op‖, fun x => ?_⟩
    rw [hAS]
    have h1 : ‖(S_op x : H2)‖ ≤ max ‖T_op‖ ‖R_op‖ * ‖(x : H2)‖ := by
      calc ‖T_op (x : H2)‖ ≤ ‖T_op‖ * ‖(x : H2)‖ := T_op.le_opNorm _
        _ ≤ max ‖T_op‖ ‖R_op‖ * ‖(x : H2)‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have h2 : ‖R_op (A_op x)‖ ≤ max ‖T_op‖ ‖R_op‖ * ‖A_op x‖ := by
      calc ‖R_op (A_op x)‖ ≤ ‖R_op‖ * ‖A_op x‖ := R_op.le_opNorm _
        _ ≤ max ‖T_op‖ ‖R_op‖ * ‖A_op x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    linarith
  have hnot : ∀ (x : D_sub) (ε : ℝ), 0 < ε → ∃ y : D_sub,
      ‖(S_op y : H2) - (x : H2)‖ + ‖A_op (S_op y) - A_op x‖ < ε :=
    h H2 D_sub A_op hD_dense hSA hUnbounded T_op S_op T_op_bijective (fun _ => rfl) hS_bdd
  let x0 : D_sub := ⟨K (lp.single 2 0 1), ⟨lp.single 2 0 1, rfl⟩⟩
  have hu_pos : 0 < ‖u_vec‖ := by
    rw [norm_pos_iff]
    intro hu0
    have h0 : u_vec 0 = (0 : H2) 0 := congrArg (fun f : H2 => f 0) hu0
    simp [u_vec_apply] at h0
  rcases hnot x0 (2 * ‖u_vec‖)⁻¹ (by positivity) with ⟨y, hy⟩
  have hinner : ⟪u_vec, A_op (S_op y) - A_op x0⟫_ℂ = -1 := by
    rw [hAS, inner_sub_right, inner_u_vec_R, zero_sub]
    have hx0 : A_op x0 = lp.single 2 0 1 := A_K _
    rw [hx0, lp.inner_eq_tsum, tsum_eq_single 0]
    · simp [u_vec_apply, lp.single_apply]
    · intro m hm
      simp [lp.single_apply, Pi.single_eq_of_ne hm]
  have hcs : (1 : ℝ) ≤ ‖u_vec‖ * ‖A_op (S_op y) - A_op x0‖ := by
    calc (1 : ℝ) = ‖(-1 : ℂ)‖ := by norm_num
      _ = ‖⟪u_vec, A_op (S_op y) - A_op x0⟫_ℂ‖ := by rw [hinner]
      _ ≤ ‖u_vec‖ * ‖A_op (S_op y) - A_op x0‖ := norm_inner_le_norm _ _
  have hlt : ‖u_vec‖ * ‖A_op (S_op y) - A_op x0‖ < 1 / 2 := by
    calc ‖u_vec‖ * ‖A_op (S_op y) - A_op x0‖
        ≤ ‖u_vec‖ * (‖(S_op y : H2) - (x0 : H2)‖ + ‖A_op (S_op y) - A_op x0‖) := by
          gcongr
          linarith [norm_nonneg ((S_op y : H2) - (x0 : H2))]
      _ < ‖u_vec‖ * (2 * ‖u_vec‖)⁻¹ := mul_lt_mul_of_pos_left hy hu_pos
      _ = 1 / 2 := by field_simp
  linarith

end

end OMA.S_mo_299622.Proof

theorem OMA.solution : type_of% @OMA.S_mo_299622.main :=
  OMA.S_mo_299622.Proof.disproof_main
