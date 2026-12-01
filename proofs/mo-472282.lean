import OMAStatements.S_mo_472282

open OMA.S_mo_472282
open scoped ContDiff Manifold

private lemma moment_row0_pos {r : ℕ} (M : ↥(momentMatrices r)) (i : Fin r) :
    0 < M.1 0 i := by
  rcases M.2 with ⟨c, x, _, hpos, hM⟩
  rw [hM 0 i, pow_zero, mul_one]
  exact hpos i

private lemma moment_row0_sum {r : ℕ} (M : ↥(momentMatrices r)) :
    (∑ i : Fin r, M.1 0 i) = 1 := by
  rcases M.2 with ⟨c, x, hsum, _, hM⟩
  calc (∑ i : Fin r, M.1 0 i) = ∑ i : Fin r, c i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hM 0 i, pow_zero, mul_one]
    _ = 1 := hsum

private def targetSet (n : ℕ) : Set (Model n) :=
  {v | (∀ i : Fin n, 0 < v ⟨i.val, by omega⟩) ∧ (∑ i : Fin n, v ⟨i.val, by omega⟩) < 1}

private lemma isOpen_targetSet (n : ℕ) : IsOpen (targetSet n) := by
  have h1 : IsOpen {v : Model n | ∀ i : Fin n, 0 < v ⟨i.val, by omega⟩} := by
    have heq : {v : Model n | ∀ i : Fin n, 0 < v ⟨i.val, by omega⟩} =
        ⋂ i : Fin n, {v : Model n | 0 < v ⟨i.val, by omega⟩} := by
      ext v; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun i => ?_
    exact isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (2 * n + 1) => ℝ) ⟨i.val, by omega⟩)
  have h2 : IsOpen {v : Model n | (∑ i : Fin n, v ⟨i.val, by omega⟩) < 1} := by
    refine isOpen_lt ?_ continuous_const
    exact continuous_finsetSum Finset.univ fun i _ =>
      PiLp.continuous_apply 2 (fun _ : Fin (2 * n + 1) => ℝ) ⟨i.val, by omega⟩
  exact h1.inter h2

private noncomputable def momentToModel (n : ℕ) (M : ↥(momentMatrices (n + 1))) : Model n :=
  WithLp.toLp 2 fun j : Fin (2 * n + 1) =>
    if h : j.val < n then M.1 0 ⟨j.val, by omega⟩
    else M.1 1 ⟨j.val - n, by omega⟩ / M.1 0 ⟨j.val - n, by omega⟩

private noncomputable def cRaw (n : ℕ) (v : Model n) (i : Fin (n + 1)) : ℝ :=
  if h : i.val < n then v ⟨i.val, by omega⟩ else 1 - ∑ j : Fin n, v ⟨j.val, by omega⟩

private noncomputable def xRaw (n : ℕ) (v : Model n) (i : Fin (n + 1)) : ℝ :=
  v ⟨n + i.val, by omega⟩

private noncomputable def modelToMatRaw (n : ℕ) (v : Model n) : ℕ → Fin (n + 1) → ℝ :=
  fun k i => cRaw n v i * xRaw n v i ^ k

private noncomputable def modelToMoment (n : ℕ) (v : Model n) : ↥(momentMatrices (n + 1)) := by
  classical
  by_cases hv : v ∈ targetSet n
  · refine ⟨modelToMatRaw n v, ⟨cRaw n v, xRaw n v, ?_, ?_, fun _ _ => rfl⟩⟩
    · rw [Fin.sum_univ_castSucc]
      have hfirst : (∑ i : Fin n, cRaw n v i.castSucc) = ∑ i : Fin n, v ⟨i.val, by omega⟩ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [cRaw]
        rw [dif_pos i.isLt]
      have hlast : cRaw n v (Fin.last n) = 1 - ∑ j : Fin n, v ⟨j.val, by omega⟩ := by
        dsimp [cRaw]
        have hnot : ¬ (n < n) := Nat.lt_irrefl n
        rw [dif_neg hnot]
      rw [hfirst, hlast]
      ring
    · intro i
      dsimp [cRaw]
      by_cases hi : i.val < n
      · rw [dif_pos hi]
        exact hv.1 ⟨i.val, hi⟩
      · rw [dif_neg hi]
        linarith [hv.2]
  · refine ⟨fun _ _ => 1 / ((n : ℝ) + 1), ⟨fun _ => 1 / ((n : ℝ) + 1), fun _ => 1, ?_, ?_, ?_⟩⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    · intro _; positivity
    · intro k _; simp

private noncomputable def momentChart (n : ℕ) :
    OpenPartialHomeomorph ↥(momentMatrices (n + 1)) (Model n) where
  toFun := momentToModel n
  invFun := modelToMoment n
  source := Set.univ
  target := targetSet n
  map_source' := by
    intro M _
    refine ⟨fun i => ?_, ?_⟩
    · dsimp [momentToModel]
      rw [dif_pos i.isLt]
      exact moment_row0_pos M ⟨i.val, by omega⟩
    · have hfirst : (∑ i : Fin n, momentToModel n M ⟨i.val, by omega⟩) =
          ∑ i : Fin n, M.1 0 i.castSucc := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [momentToModel]
        rw [dif_pos i.isLt]
        rfl
      rw [hfirst]
      have htot := moment_row0_sum M
      rw [Fin.sum_univ_castSucc] at htot
      have hlast : 0 < M.1 0 (Fin.last n) := moment_row0_pos M (Fin.last n)
      linarith
  map_target' := fun _ _ => Set.mem_univ _
  left_inv' := by
    intro M _
    have hmem : momentToModel n M ∈ targetSet n := by
      refine ⟨fun i => ?_, ?_⟩
      · dsimp [momentToModel]
        rw [dif_pos i.isLt]
        exact moment_row0_pos M ⟨i.val, by omega⟩
      · have hfirst : (∑ i : Fin n, momentToModel n M ⟨i.val, by omega⟩) =
            ∑ i : Fin n, M.1 0 i.castSucc := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [momentToModel]
          rw [dif_pos i.isLt]
          rfl
        rw [hfirst]
        have htot := moment_row0_sum M
        rw [Fin.sum_univ_castSucc] at htot
        have hlast : 0 < M.1 0 (Fin.last n) := moment_row0_pos M (Fin.last n)
        linarith
    dsimp [modelToMoment]
    rw [dif_pos hmem]
    ext k i
    dsimp [modelToMatRaw]
    rcases M.2 with ⟨c, x, hsum, hpos, hM⟩
    have hc_eq : cRaw n (momentToModel n M) i = c i := by
      dsimp [cRaw, momentToModel]
      by_cases hi : i.val < n
      · rw [dif_pos hi, dif_pos hi]
        rw [hM 0 i, pow_zero, mul_one]
      · rw [dif_neg hi]
        have hfirst : (∑ j : Fin n, (WithLp.toLp 2 (fun j : Fin (2 * n + 1) =>
            if h : j.val < n then M.1 0 ⟨j.val, by omega⟩
            else M.1 1 ⟨j.val - n, by omega⟩ / M.1 0 ⟨j.val - n, by omega⟩))
            ⟨j.val, by omega⟩) = ∑ j : Fin n, c j.castSucc := by
          refine Finset.sum_congr rfl fun j _ => ?_
          change (if h : j.val < n then M.1 0 ⟨j.val, by omega⟩
            else M.1 1 ⟨j.val - n, by omega⟩ / M.1 0 ⟨j.val - n, by omega⟩) = c j.castSucc
          rw [dif_pos j.isLt, hM 0 ⟨j.val, by omega⟩, pow_zero, mul_one]
          rfl
        rw [hfirst]
        rw [Fin.sum_univ_castSucc] at hsum
        have hilast : i = Fin.last n := by ext; simp only [Fin.val_last]; omega
        rw [hilast]
        linarith
    have hx_eq : xRaw n (momentToModel n M) i = x i := by
      dsimp [xRaw, momentToModel]
      have hnot : ¬ (n + i.val < n) := by omega
      rw [dif_neg hnot]
      have hsub : (⟨n + i.val - n, by omega⟩ : Fin (n + 1)) = i := by ext; dsimp; omega
      rw [hsub, hM 1 i, hM 0 i, pow_one, pow_zero, mul_one]
      have hci : c i ≠ 0 := (hpos i).ne'
      field_simp
    rw [hc_eq, hx_eq, hM k i]
  right_inv' := by
    intro v hv
    dsimp [modelToMoment]
    rw [dif_pos hv]
    ext j
    dsimp [momentToModel, modelToMatRaw]
    by_cases hj : j.val < n
    · rw [dif_pos hj]
      dsimp [cRaw, xRaw]
      rw [dif_pos hj, pow_zero, mul_one]
    · rw [dif_neg hj]
      have hci : 0 < cRaw n v ⟨j.val - n, by omega⟩ := by
        dsimp [cRaw]
        by_cases hsub : j.val - n < n
        · rw [dif_pos hsub]
          exact hv.1 ⟨j.val - n, hsub⟩
        · rw [dif_neg hsub]
          linarith [hv.2]
      rw [pow_one, pow_zero, mul_one]
      have hne : cRaw n v ⟨j.val - n, by omega⟩ ≠ 0 := hci.ne'
      rw [mul_div_cancel_left₀ _ hne]
      dsimp [xRaw]
      exact congrArg (fun idx => v idx) (by ext; dsimp; omega)
  open_source := isOpen_univ
  open_target := isOpen_targetSet n
  continuousOn_toFun := by
    rw [continuousOn_univ]
    change Continuous fun M : ↥(momentMatrices (n + 1)) => WithLp.toLp 2 fun j : Fin (2 * n + 1) =>
      if h : j.val < n then M.1 0 ⟨j.val, by omega⟩
      else M.1 1 ⟨j.val - n, by omega⟩ / M.1 0 ⟨j.val - n, by omega⟩
    refine (PiLp.continuous_toLp 2 (fun _ => ℝ)).comp (continuous_pi fun j => ?_)
    by_cases hj : j.val < n
    · simp only [hj, ↓reduceDIte]
      exact (continuous_apply (⟨j.val, by omega⟩ : Fin (n + 1))).comp
        ((continuous_apply 0).comp continuous_subtype_val)
    · simp only [hj, ↓reduceDIte]
      refine Continuous.div ?_ ?_ fun M => (moment_row0_pos M ⟨j.val - n, by omega⟩).ne'
      · exact (continuous_apply (⟨j.val - n, by omega⟩ : Fin (n + 1))).comp
          ((continuous_apply 1).comp continuous_subtype_val)
      · exact (continuous_apply (⟨j.val - n, by omega⟩ : Fin (n + 1))).comp
          ((continuous_apply 0).comp continuous_subtype_val)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.subtype_mk ?_ _
    have hcont : Continuous (modelToMatRaw n) := by
      refine continuous_pi fun k => continuous_pi fun i => ?_
      dsimp [modelToMatRaw]
      refine Continuous.mul ?_ ?_
      · dsimp [cRaw]
        by_cases hi : i.val < n
        · simp only [hi, ↓reduceDIte]
          exact PiLp.continuous_apply 2 (fun _ : Fin (2 * n + 1) => ℝ) ⟨i.val, by omega⟩
        · simp only [hi, ↓reduceDIte]
          refine continuous_const.sub (continuous_finsetSum Finset.univ fun j _ => ?_)
          exact PiLp.continuous_apply 2 (fun _ : Fin (2 * n + 1) => ℝ) ⟨j.val, by omega⟩
      · dsimp [xRaw]
        exact (PiLp.continuous_apply 2 (fun _ : Fin (2 * n + 1) => ℝ) ⟨n + i.val, by omega⟩).pow k
    refine (hcont.comp continuous_subtype_val).congr fun ⟨v, hv⟩ => ?_
    dsimp [Set.domRestrict, modelToMoment]
    cases Classical.propDecidable (v ∈ targetSet n) with
    | isFalse h => exact absurd hv h
    | isTrue _ => rfl

theorem OMA.solution : type_of% @OMA.S_mo_472282.main := by
  intro n
  refine ⟨(momentChart n).singletonChartedSpace rfl, ?_⟩
  let _ := (momentChart n).singletonChartedSpace rfl
  have : HasGroupoid ↥(momentMatrices (n + 1)) (contDiffGroupoid ∞ 𝓘(ℝ, Model n)) :=
    (momentChart n).singleton_hasGroupoid rfl (contDiffGroupoid ∞ 𝓘(ℝ, Model n))
  exact ⟨⟩
