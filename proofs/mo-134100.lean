import OMAStatements.S_mo_134100

/-!
Proof of `OMA.S_mo_134100.main`.
Writing `x n := prefixProduct A n h`, we have
`x (n + 1) - x n = prefixProduct A n (A n h - T h)` since `T h = h`.
Because `‖prefixProduct A n‖ ≤ C` and `∑ ‖A n h - T h‖ < ∞`, the differences
`x (n + 1) - x n` are norm-summable, hence summable in the Banach space `E`.
Telescoping shows `x n` converges to some `l : E`, and therefore its Cesàro means
`n⁻¹ • ∑ i < n, x (i + 1)` also converge to `l`.
-/

namespace OMA.P_mo_134100

open OMA.S_mo_134100
open Filter
open scoped Topology

private lemma tendsto_cesaro_of_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℕ → E} {l : E} (hy : Tendsto y atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (n⁻¹ : ℝ) • ∑ i ∈ Finset.range n, y i) atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at hy ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hy (ε / 2) (by linarith)
  let M : ℝ := ∑ i ∈ Finset.range N, ‖y i - l‖
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * M / ε)
  let K : ℕ := max (max N 1) K₀
  refine ⟨K, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hN_le : N ≤ n := by omega
  have hdiff : (n⁻¹ : ℝ) • (∑ i ∈ Finset.range n, y i) - l =
      (n⁻¹ : ℝ) • ∑ i ∈ Finset.range n, (y i - l) := by
    have hsum : ∑ i ∈ Finset.range n, (y i - l) =
        (∑ i ∈ Finset.range n, y i) - (n : ℝ) • l := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hsum, smul_sub, ← mul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos)]
  have hsplit : ∑ i ∈ Finset.range n, (y i - l) =
      ∑ i ∈ Finset.range N, (y i - l) + ∑ i ∈ Finset.Ico N n, (y i - l) := by
    rw [Finset.sum_range_add_sum_Ico _ hN_le]
  have hbound : ‖∑ i ∈ Finset.range n, (y i - l)‖ ≤ M + (n - N : ℝ) * (ε / 2) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ?_)
    calc
      ‖∑ i ∈ Finset.Ico N n, (y i - l)‖ ≤ ∑ i ∈ Finset.Ico N n, ‖y i - l‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.Ico N n, (ε / 2) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [← dist_eq_norm]
          exact (hN i (Finset.mem_Ico.mp hi).1).le
      _ = ((n - N : ℕ) : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = (n - N : ℝ) * (ε / 2) := by rw [Nat.cast_sub hN_le]
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hK_gt : 2 * M / ε < (n : ℝ) := lt_of_lt_of_le hK₀ (Nat.cast_le.mpr (by omega))
  have hMn : (n⁻¹ : ℝ) * M < ε / 2 := by
    rw [inv_mul_eq_div, div_lt_iff₀ hn_pos]
    have hmul : 2 * M < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hK_gt
    linarith
  have htail : (n⁻¹ : ℝ) * ((n - N : ℝ) * (ε / 2)) ≤ ε / 2 := by
    have hsub_le : (n : ℝ) - N ≤ n := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    calc
      (n⁻¹ : ℝ) * ((n - N : ℝ) * (ε / 2)) ≤ (n⁻¹ : ℝ) * ((n : ℝ) * (ε / 2)) := by
          gcongr
      _ = ε / 2 := by field_simp [hn_pos.ne']
  calc
    (n⁻¹ : ℝ) * ‖∑ i ∈ Finset.range n, (y i - l)‖
        ≤ (n⁻¹ : ℝ) * (M + (n - N : ℝ) * (ε / 2)) := by gcongr
    _ = (n⁻¹ : ℝ) * M + (n⁻¹ : ℝ) * ((n - N : ℝ) * (ε / 2)) := by ring
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hMn htail
    _ = ε := by ring

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (T : E →L[ℝ] E) (A : ℕ → E →L[ℝ] E) (h : E),
      T h = h → Tendsto A atTop (𝓝 T) →
      (∃ C : ℝ, ∀ n, ‖prefixProduct A n‖ ≤ C) →
      Summable (fun n ↦ ‖A n h - T h‖) →
      ∃ l : E, Tendsto
        (fun n : ℕ ↦ (n⁻¹ : ℝ) • ∑ i ∈ Finset.range n, prefixProduct A (i + 1) h)
        atTop (𝓝 l) := by
  intro E _ _ _ T A h hTh _ hC hsum
  obtain ⟨C, hC⟩ := hC
  let d : ℕ → E := fun n ↦ prefixProduct A (n + 1) h - prefixProduct A n h
  have hd_norm : ∀ n, ‖d n‖ ≤ C * ‖A n h - T h‖ := by
    intro n
    have hstep : d n = (prefixProduct A n) (A n h - T h) := by
      dsimp [d]
      rw [prefixProduct, ContinuousLinearMap.comp_apply, ← map_sub, hTh]
    rw [hstep]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  have hd_sum : Summable d :=
    Summable.of_norm_bounded (hsum.mul_left C) hd_norm
  let s : E := ∑' n, d n
  have hs : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, d i) atTop (𝓝 s) :=
    hd_sum.hasSum.tendsto_sum_nat
  have htel : ∀ n, ∑ i ∈ Finset.range n, d i = prefixProduct A n h - prefixProduct A 0 h := by
    intro n
    exact Finset.sum_range_sub (fun i ↦ prefixProduct A i h) n
  simp_rw [htel] at hs
  have hx : Tendsto (fun n ↦ prefixProduct A n h) atTop (𝓝 (s + prefixProduct A 0 h)) := by
    have hadd := hs.add_const (prefixProduct A 0 h)
    simpa [sub_add_cancel] using hadd
  have hx1 : Tendsto (fun n ↦ prefixProduct A (n + 1) h) atTop (𝓝 (s + prefixProduct A 0 h)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hx
  exact ⟨s + prefixProduct A 0 h, tendsto_cesaro_of_tendsto hx1⟩

end OMA.P_mo_134100

theorem OMA.solution : type_of% @OMA.S_mo_134100.main := OMA.P_mo_134100.main
