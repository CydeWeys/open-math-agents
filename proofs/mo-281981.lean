import OMAStatements.S_mo_281981

namespace OMA.S_mo_281981

open scoped BigOperators

private noncomputable def grid1D (n : ℕ) (ε : ℝ) : Finset ℝ :=
  (Finset.range (steps n ε + 1)).image (fun k => ((1 + ε / 3) ^ k - 1) / Real.sqrt n) ∪
    (Finset.range (steps n ε + 1)).image (fun k => -(((1 + ε / 3) ^ k - 1) / Real.sqrt n))

private lemma grid1D_card_le (n : ℕ) (ε : ℝ) :
    (grid1D n ε).card ≤ 2 * (steps n ε + 1) := by
  rw [grid1D]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := Finset.range (steps n ε + 1))
    (f := fun k => ((1 + ε / 3) ^ k - 1) / Real.sqrt n)
  have h2 := Finset.card_image_le (s := Finset.range (steps n ε + 1))
    (f := fun k => -(((1 + ε / 3) ^ k - 1) / Real.sqrt n))
  rw [Finset.card_range] at h1 h2
  omega

private lemma grid1D_covers {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    Covers (fun _ : Fin n => grid1D n ε) ε := by
  intro x hx
  set q : ℝ := 1 + ε / 3
  set K : ℕ := steps n ε
  let r : ℕ → ℝ := fun k => (q ^ k - 1) / Real.sqrt n
  have hq : 1 < q := by dsimp [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h1sn : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hrK : 1 ≤ r K := by
    dsimp [r, K, steps]
    have hlogq : 0 < Real.log q := Real.log_pos hq
    have hceil : Real.log (1 + Real.sqrt n) / Real.log q ≤ (⌈Real.log (1 + Real.sqrt n) / Real.log q⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hmul : Real.log (1 + Real.sqrt n) ≤ (⌈Real.log (1 + Real.sqrt n) / Real.log q⌉₊ : ℝ) * Real.log q :=
      (div_le_iff₀ hlogq).mp hceil
    rw [← Real.log_pow] at hmul
    have hexp : 1 + Real.sqrt n ≤ q ^ ⌈Real.log (1 + Real.sqrt n) / Real.log q⌉₊ :=
      (Real.log_le_log_iff (by linarith) (pow_pos hq_pos _)).mp hmul
    rw [le_div_iff₀ hsn]
    linarith
  have happrox : ∀ t : ℝ, 0 ≤ t → t ≤ r K →
      ∃ k ≤ K, r k ≤ t ∧ t - r k ≤ (ε / 3) * (t + 1 / Real.sqrt n) := by
    intro t ht0 htK
    let S := (Finset.range (K + 1)).filter (fun k => r k ≤ t)
    have h0S : 0 ∈ S := by
      simp [S, r, ht0]
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    let k := S.max' hS_ne
    have hkS : k ∈ S := Finset.max'_mem S hS_ne
    have hk_le : k ≤ K := by
      have := (Finset.mem_filter.mp hkS).1
      rw [Finset.mem_range] at this
      omega
    have hrk_le : r k ≤ t := (Finset.mem_filter.mp hkS).2
    refine ⟨k, hk_le, hrk_le, ?_⟩
    by_cases hk_eq : k = K
    · have : t - r k = 0 := by rw [hk_eq] at hrk_le ⊢; linarith
      rw [this]
      positivity
    · have hk1_le : k + 1 ≤ K := by omega
      have hk1_not : k + 1 ∉ S := by
        intro hmem
        have := Finset.le_max' S (k + 1) hmem
        omega
      have ht_lt : t < r (k + 1) := by
        by_contra hle
        push Not at hle
        exact hk1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
      have hdiff : r (k + 1) - r k = (ε / 3) * (r k + 1 / Real.sqrt n) := by
        dsimp [r, q]
        rw [pow_succ]
        field_simp [hsn.ne']
        ring
      calc t - r k ≤ r (k + 1) - r k := by linarith
        _ = (ε / 3) * (r k + 1 / Real.sqrt n) := hdiff
        _ ≤ (ε / 3) * (t + 1 / Real.sqrt n) := by nlinarith
  have hnorm_sq : ∑ i : Fin n, (x i) ^ 2 = 1 := by
    have h := congr_arg (· ^ 2) hx
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hcoord : ∀ i : Fin n, ∃ k ≤ K, r k ≤ |x i| ∧ |x i| - r k ≤ (ε / 3) * (|x i| + 1 / Real.sqrt n) := by
    intro i
    have hsq1 : (x i) ^ 2 ≤ 1 := by
      rw [← hnorm_sq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have habs1 : |x i| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' (by simpa using hsq1) (by norm_num))
    exact happrox |x i| (abs_nonneg _) (habs1.trans hrK)
  choose k hk_le hrk_le hk_err using hcoord
  let y : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i => if 0 ≤ x i then r (k i) else -r (k i))
  refine ⟨y, fun i => ?_, ?_⟩
  · dsimp [y, grid1D, r]
    split_ifs
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k i, Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_le i)), rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k i, Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_le i)), rfl⟩)
  · rw [EuclideanSpace.dist_eq]
    have hdist_sq : ∑ i : Fin n, dist (x.ofLp i) (y.ofLp i) ^ 2 ≤ (2 * ε / 3) ^ 2 := by
      have hterm : ∀ i : Fin n, dist (x.ofLp i) (y.ofLp i) ^ 2 ≤
          2 * (ε / 3) ^ 2 * ((x i) ^ 2 + (1 / Real.sqrt n) ^ 2) := by
        intro i
        have hxy : |x.ofLp i - y.ofLp i| = |x i| - r (k i) := by
          change |x i - (if 0 ≤ x i then r (k i) else -r (k i))| = |x i| - r (k i)
          split_ifs with h0
          · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith [hrk_le i, abs_of_nonneg h0])]
          · have hlt : x i < 0 := lt_of_not_ge h0
            rw [abs_of_neg hlt, sub_neg_eq_add, abs_of_nonpos (by linarith [hrk_le i, abs_of_neg hlt])]
            ring
        have h1 : dist (x.ofLp i) (y.ofLp i) ≤ (ε / 3) * (|x i| + 1 / Real.sqrt n) := by
          rw [Real.dist_eq, hxy]
          exact hk_err i
        have h2 : dist (x.ofLp i) (y.ofLp i) ^ 2 ≤ ((ε / 3) * (|x i| + 1 / Real.sqrt n)) ^ 2 := by
          have := dist_nonneg (x := x.ofLp i) (y := y.ofLp i)
          nlinarith
        have h3 : (|x i| + 1 / Real.sqrt n) ^ 2 ≤ 2 * ((x i) ^ 2 + (1 / Real.sqrt n) ^ 2) := by
          nlinarith [sq_nonneg (|x i| - 1 / Real.sqrt n), sq_abs (x i)]
        calc dist (x.ofLp i) (y.ofLp i) ^ 2
            ≤ (ε / 3) ^ 2 * (|x i| + 1 / Real.sqrt n) ^ 2 := by linarith
          _ ≤ (ε / 3) ^ 2 * (2 * ((x i) ^ 2 + (1 / Real.sqrt n) ^ 2)) :=
              mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
          _ = 2 * (ε / 3) ^ 2 * ((x i) ^ 2 + (1 / Real.sqrt n) ^ 2) := by ring
      calc ∑ i : Fin n, dist (x.ofLp i) (y.ofLp i) ^ 2
          ≤ ∑ i : Fin n, 2 * (ε / 3) ^ 2 * ((x i) ^ 2 + (1 / Real.sqrt n) ^ 2) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = 2 * (ε / 3) ^ 2 * (∑ i : Fin n, (x i) ^ 2 + ∑ _i : Fin n, (1 / Real.sqrt n) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 2 * (ε / 3) ^ 2 * (1 + 1) := by
            rw [hnorm_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div, inv_pow,
              Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
        _ = (2 * ε / 3) ^ 2 := by ring
    calc √(∑ i : Fin n, dist (x.ofLp i) (y.ofLp i) ^ 2)
        ≤ √((2 * ε / 3) ^ 2) := Real.sqrt_le_sqrt hdist_sq
      _ = 2 * ε / 3 := Real.sqrt_sq (by positivity)
      _ < ε := by linarith

private lemma lower_bound_ge_two {n : ℕ} (hn2 : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {A : Fin n → Finset ℝ} (hA : Covers A ε) : (n : ℝ) / ε ≤ (cost A : ℝ) := by
  have hcoord : ∀ i : Fin n, 1 / ε ≤ ((A i).card : ℝ) := by
    intro i
    let j : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hji : j ≠ i := by
      intro h
      have hv := congr_arg Fin.val h
      by_cases hi : i.val = 0
      · simp [j, hi] at hv
      · simp [j, hi] at hv
        exact hi hv.symm
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ ⋃ a ∈ A i, Set.Ioo (a - ε) (a + ε) := by
      intro t ht
      have hsq : 0 ≤ 1 - t ^ 2 := by
        rw [Set.mem_Icc] at ht
        nlinarith
      let s := Real.sqrt (1 - t ^ 2)
      let x : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (fun k => if k = i then t else if k = j then s else 0)
      have hx : ‖x‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ k : Fin n, ‖x.ofLp k‖ ^ 2 = 1 := by
          have hsq_k : ∀ k : Fin n, ‖x.ofLp k‖ ^ 2 =
              (if k = i then t ^ 2 else 0) + (if k = j then s ^ 2 else 0) := by
            intro k
            change ‖if k = i then t else if k = j then s else 0‖ ^ 2 = _
            by_cases hki : k = i
            · subst hki; simp [hji.symm]
            · by_cases hkj : k = j
              · subst hkj; simp [hki]
              · simp [hki, hkj]
          simp only [hsq_k, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          dsimp [s]
          rw [Real.sq_sqrt hsq]
          ring
        rw [hsum, Real.sqrt_one]
      obtain ⟨y, hyA, hdist⟩ := hA x hx
      have hxy : |t - y i| < ε := by
        have h1 : (t - y i) ^ 2 ≤ dist x y ^ 2 := by
          rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
          have : (t - y i) ^ 2 = dist (x.ofLp i) (y.ofLp i) ^ 2 := by
            change (t - y i) ^ 2 = dist (if i = i then t else _) (y i) ^ 2
            simp [Real.dist_eq]
          rw [this]
          exact Finset.single_le_sum (f := fun k : Fin n => dist (x.ofLp k) (y.ofLp k) ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hdn : 0 ≤ dist x y := dist_nonneg
        have h2 : (t - y i) ^ 2 < ε ^ 2 := h1.trans_lt (by nlinarith)
        exact abs_lt.mpr (abs_lt_of_sq_lt_sq' h2 hε.le)
      refine Set.mem_biUnion (hyA i) ?_
      rw [Set.mem_Ioo]
      rw [abs_sub_lt_iff] at hxy
      constructor <;> linarith
    have hvol : ENNReal.ofReal 2 ≤ ENNReal.ofReal (((A i).card : ℝ) * (2 * ε)) := by
      calc ENNReal.ofReal 2
          = MeasureTheory.volume (Set.Icc (-1 : ℝ) 1) := by
            rw [Real.volume_Icc]; norm_num
        _ ≤ MeasureTheory.volume (⋃ a ∈ A i, Set.Ioo (a - ε) (a + ε)) :=
            MeasureTheory.measure_mono hsub
        _ ≤ ∑ a ∈ A i, MeasureTheory.volume (Set.Ioo (a - ε) (a + ε)) :=
            MeasureTheory.measure_biUnion_finset_le _ _
        _ = ∑ _a ∈ A i, ENNReal.ofReal (2 * ε) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Real.volume_Ioo]
            congr 1; ring
        _ = ENNReal.ofReal (((A i).card : ℝ) * (2 * ε)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hreal : 2 ≤ ((A i).card : ℝ) * (2 * ε) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
    rw [div_le_iff₀ hε]
    linarith
  calc (n : ℝ) / ε = ∑ _i : Fin n, (1 / ε) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ i : Fin n, ((A i).card : ℝ) := Finset.sum_le_sum fun i _ => hcoord i
    _ = (cost A : ℝ) := by simp [cost]

private lemma dim_one_cost {ε : ℝ} (hε : 0 < ε)
    {A : Fin 1 → Finset ℝ} (hA : Covers A ε)
    (hmin : ∀ B : Fin 1 → Finset ℝ, Covers B ε → cost A ≤ cost B) :
    cost A = if ε ≤ 1 then 2 else 1 := by
  have hx_norm : ∀ c : ℝ, |c| = 1 → ‖(WithLp.toLp 2 (fun _ : Fin 1 => c) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    intro c hc
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, hc]
  have h1 : ∃ y₁ ∈ A 0, |1 - y₁| < ε := by
    obtain ⟨y, hy, hd⟩ := hA (WithLp.toLp 2 (fun _ => 1)) (hx_norm 1 (by norm_num))
    refine ⟨y 0, hy 0, ?_⟩
    rw [EuclideanSpace.dist_eq] at hd
    simpa [Real.dist_eq, Real.sqrt_sq_eq_abs] using hd
  have hm1 : ∃ y₂ ∈ A 0, |-1 - y₂| < ε := by
    obtain ⟨y, hy, hd⟩ := hA (WithLp.toLp 2 (fun _ => -1)) (hx_norm (-1) (by norm_num))
    refine ⟨y 0, hy 0, ?_⟩
    rw [EuclideanSpace.dist_eq] at hd
    simpa [Real.dist_eq, Real.sqrt_sq_eq_abs] using hd
  split_ifs with hε1
  · have hcov2 : Covers (fun _ : Fin 1 => ({-1, 1} : Finset ℝ)) ε := by
      intro x hx
      rw [EuclideanSpace.norm_eq] at hx
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] at hx
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hx with h | h
      · refine ⟨WithLp.toLp 2 (fun _ => 1), fun _ => by simp, ?_⟩
        rw [EuclideanSpace.dist_eq]
        simp [Real.dist_eq, h, hε]
      · refine ⟨WithLp.toLp 2 (fun _ => -1), fun _ => by simp, ?_⟩
        rw [EuclideanSpace.dist_eq]
        simp [Real.dist_eq, h, hε]
    have hle : cost A ≤ 2 := (hmin _ hcov2).trans (by simpa [cost] using Finset.card_le_two)
    obtain ⟨y₁, hy₁, hd₁⟩ := h1
    obtain ⟨y₂, hy₂, hd₂⟩ := hm1
    have hy_ne : y₁ ≠ y₂ := by
      rw [abs_sub_lt_iff] at hd₁ hd₂
      linarith
    have hge : 2 ≤ cost A := by
      have hsub : ({y₁, y₂} : Finset ℝ) ⊆ A 0 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hy_ne] at hcard
      simpa [cost] using hcard
    omega
  · push Not at hε1
    have hcov1 : Covers (fun _ : Fin 1 => ({0} : Finset ℝ)) ε := by
      intro x hx
      rw [EuclideanSpace.norm_eq] at hx
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] at hx
      refine ⟨WithLp.toLp 2 (fun _ => 0), fun _ => by simp, ?_⟩
      rw [EuclideanSpace.dist_eq]
      simpa [Real.dist_eq, Real.sqrt_sq_eq_abs, hx] using hε1
    have hle : cost A ≤ 1 := (hmin _ hcov1).trans (by simp [cost])
    obtain ⟨y₁, hy₁, _⟩ := h1
    have hge : 1 ≤ cost A := by
      have hpos : 0 < (A 0).card := Finset.card_pos.mpr ⟨y₁, hy₁⟩
      simpa [cost] using hpos
    omega

end OMA.S_mo_281981

open OMA.S_mo_281981

theorem OMA.solution : type_of% @OMA.S_mo_281981.main := by
  intro n hn ε hε
  classical
  have hex : ∃ c : ℕ, ∃ B : Fin n → Finset ℝ, Covers B ε ∧ cost B = c :=
    ⟨cost (fun _ => grid1D n ε), fun _ => grid1D n ε, grid1D_covers hn hε, rfl⟩
  let c₀ := Nat.find hex
  obtain ⟨A, hA_cov, hA_cost⟩ := Nat.find_spec hex
  have hA_min : ∀ B : Fin n → Finset ℝ, Covers B ε → cost A ≤ cost B := by
    intro B hB
    rw [hA_cost]
    exact Nat.find_min' hex ⟨B, hB, rfl⟩
  refine ⟨A, hA_cov, hA_min, ?_, fun hn2 => lower_bound_ge_two hn2 hε hA_cov, ?_⟩
  · calc cost A ≤ cost (fun _ : Fin n => grid1D n ε) := hA_min _ (grid1D_covers hn hε)
      _ = ∑ _i : Fin n, (grid1D n ε).card := rfl
      _ = n * (grid1D n ε).card := by simp
      _ ≤ n * (2 * (steps n ε + 1)) := Nat.mul_le_mul_left n (grid1D_card_le n ε)
  · rintro rfl
    exact dim_one_cost hε hA_cov hA_min
