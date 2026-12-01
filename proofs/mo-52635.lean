import OMAStatements.S_mo_52635

open scoped BigOperators

private lemma norm_euclideanSpace_single_zero {n : ℕ} :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
  simp

private lemma sum_weighted_norm_sq_eq {n : ℕ} (w : Fin (n + 1) → ℝ)
    (Z : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    (hZ : (∑ i, w i • Z i) = 0) :
    2 * (∑ i, w i) * (∑ i, w i * ‖Z i‖ ^ 2) =
      ∑ i, ∑ j, w i * w j * ‖Z i - Z j‖ ^ 2 := by
  have hinner : ∑ i, ∑ j, w i * w j * inner ℝ (Z i) (Z j) = 0 := by
    have h0 : inner ℝ (∑ i, w i • Z i) (∑ j, w j • Z j) = 0 := by
      rw [hZ, inner_zero_left]
    rw [sum_inner] at h0
    convert h0 using 2 with i _
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hexp : ∑ i, ∑ j, w i * w j * ‖Z i - Z j‖ ^ 2 =
      ∑ i, ∑ j, (w i * w j * ‖Z i‖ ^ 2 + w i * w j * ‖Z j‖ ^ 2 -
        2 * (w i * w j * inner ℝ (Z i) (Z j))) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [norm_sub_sq_real]
    ring
  rw [hexp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hinner, mul_zero, sub_zero]
  have hS1 : (∑ i, ∑ j, w i * w j * ‖Z i‖ ^ 2) =
      (∑ j, w j) * (∑ i, w i * ‖Z i‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hS2 : (∑ i, ∑ j, w i * w j * ‖Z j‖ ^ 2) =
      (∑ i, w i) * (∑ j, w j * ‖Z j‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hS1, hS2]
  ring

private lemma dist_le_partialSum {n : ℕ} (d : Fin n → ℝ)
    (Y : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    (hY : ∀ j : Fin n, ‖Y j.succ - Y j.castSucc‖ ≤ d j) :
    ∀ i j : Fin (n + 1), i ≤ j →
      ‖Y j - Y i‖ ≤ Fin.partialSum d j - Fin.partialSum d i := by
  intro i j hij
  induction j using Fin.induction with
  | zero =>
    have hi : i = 0 := le_antisymm hij (Fin.zero_le i)
    subst hi
    simp
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · simp
    · have hij' : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr hlt
      have ih' := ih hij'
      have htri : ‖Y j.succ - Y i‖ ≤
          ‖Y j.succ - Y j.castSucc‖ + ‖Y j.castSucc - Y i‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub (Y j.succ) (Y j.castSucc) (Y i)
      have hps : Fin.partialSum d j.succ = Fin.partialSum d j.castSucc + d j :=
        Fin.partialSum_succ d j
      linarith [hY j, ih', htri, hps]

theorem OMA.solution : type_of% @OMA.S_mo_52635.main := by
  intro n w d hw hd s c e X feasible V
  have hW_pos : 0 < ∑ i : Fin (n + 1), w i :=
    Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hW_ne : (∑ i : Fin (n + 1), w i) ≠ 0 := hW_pos.ne'
  have he : ‖e‖ = 1 := norm_euclideanSpace_single_zero
  have hX_feas1 : ∀ j : Fin n, ‖X j.succ - X j.castSucc‖ ≤ d j := by
    intro j
    have hsub : X j.succ - X j.castSucc = d j • e := by
      dsimp [X, s]
      rw [← sub_smul, Fin.partialSum_succ]
      ring_nf
    rw [hsub, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (hd j)]
  have hX_sum_coeff : (∑ i, w i * (s i - c)) = 0 := by
    have : (∑ i, w i * (s i - c)) = (∑ i, w i * s i) - (∑ i, w i) * c := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [this]
    dsimp [c]
    rw [mul_div_cancel₀ _ hW_ne, sub_self]
  have hX_feas2 : (∑ i, w i • X i) = 0 := by
    have hrew : (∑ i, w i • X i) = (∑ i, w i * (s i - c)) • e := by
      dsimp [X]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    rw [hrew, hX_sum_coeff, zero_smul]
  have hX_feas : feasible X := ⟨hX_feas1, hX_feas2⟩
  have hVX : V X = ∑ i, w i * (s i - c) ^ 2 := by
    dsimp [V, X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  refine ⟨hX_feas, hVX, ?_⟩
  intro Y hY
  have hidY := sum_weighted_norm_sq_eq w Y hY.2
  have hidX := sum_weighted_norm_sq_eq w X hX_feas2
  have hpair : ∀ i j : Fin (n + 1), ‖Y i - Y j‖ ^ 2 ≤ ‖X i - X j‖ ^ 2 := by
    intro i j
    have hXdiff : ‖X i - X j‖ = |s i - s j| := by
      dsimp [X]
      rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
      ring_nf
    have hYdiff : ‖Y i - Y j‖ ≤ |s i - s j| := by
      rcases le_total i j with hij | hji
      · rw [norm_sub_rev]
        calc
          ‖Y j - Y i‖ ≤ s j - s i := dist_le_partialSum d Y hY.1 i j hij
          _ ≤ |s j - s i| := le_abs_self _
          _ = |s i - s j| := abs_sub_comm _ _
      · calc
          ‖Y i - Y j‖ ≤ s i - s j := dist_le_partialSum d Y hY.1 j i hji
          _ ≤ |s i - s j| := le_abs_self _
    rw [hXdiff]
    exact sq_le_sq' (by linarith [norm_nonneg (Y i - Y j), abs_nonneg (s i - s j)]) hYdiff
  have hsum_le : (∑ i, ∑ j, w i * w j * ‖Y i - Y j‖ ^ 2) ≤
      ∑ i, ∑ j, w i * w j * ‖X i - X j‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_left (hpair i j) (mul_pos (hw i) (hw j)).le
  have h2W : 0 < 2 * ∑ i : Fin (n + 1), w i := by positivity
  have hmul : 2 * (∑ i, w i) * V Y ≤ 2 * (∑ i, w i) * V X := by
    dsimp [V]
    rw [hidY, hidX]
    exact hsum_le
  exact le_of_mul_le_mul_left hmul h2W
