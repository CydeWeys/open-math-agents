import OMAStatements.S_mo_159834

namespace OMA.P_mo_159834

open Filter Topology

private def ramp (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (1 + ((n : ℝ) + 1) * x))

private lemma ramp_continuous (n : ℕ) : Continuous (ramp n) := by
  unfold ramp
  fun_prop

private lemma ramp_mem_Icc (n : ℕ) (x : ℝ) : ramp n x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold ramp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma ramp_eq_one {n : ℕ} {x : ℝ} (hx : 0 ≤ x) : ramp n x = 1 := by
  unfold ramp
  have h1 : 1 ≤ 1 + ((n : ℝ) + 1) * x := by
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    linarith [mul_nonneg hn hx]
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma ramp_eq_zero {n : ℕ} {x : ℝ} (hx : 1 + ((n : ℝ) + 1) * x ≤ 0) : ramp n x = 0 := by
  unfold ramp
  have h1 : min 1 (1 + ((n : ℝ) + 1) * x) ≤ 0 := (min_le_right _ _).trans hx
  exact max_eq_left h1

private lemma ramp_tendsto_I (x : ℝ) :
    Tendsto (fun n => ramp n x) atTop (nhds (OMA.S_mo_159834.I x)) := by
  by_cases hx : 0 ≤ x
  · have hI : OMA.S_mo_159834.I x = 1 := by simp [OMA.S_mo_159834.I, hx]
    rw [hI]
    exact tendsto_const_nhds.congr (fun n => (ramp_eq_one hx).symm)
  · have hx' : x < 0 := lt_of_not_ge hx
    have hI : OMA.S_mo_159834.I x = 0 := by simp [OMA.S_mo_159834.I, hx]
    rw [hI]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-x))
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    symm
    apply ramp_eq_zero
    have hpos : 0 < -x := neg_pos.2 hx'
    have h1 : 1 / (-x) < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      linarith
    have h2 : 1 < ((n : ℝ) + 1) * (-x) := (div_lt_iff₀ hpos).1 h1
    linarith

private lemma ramp_tendsto_atBot (n : ℕ) : Tendsto (ramp n) atBot (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  refine Filter.eventually_atBot.2 ⟨-1 / ((n : ℝ) + 1), fun x hx => ?_⟩
  symm
  apply ramp_eq_zero
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmul : ((n : ℝ) + 1) * x ≤ ((n : ℝ) + 1) * (-1 / ((n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hx hn.le
  have hcancel : ((n : ℝ) + 1) * (-1 / ((n : ℝ) + 1)) = -1 := by
    field_simp [hn.ne']
  linarith

private lemma ramp_tendsto_atTop (n : ℕ) : Tendsto (ramp n) atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  exact Filter.eventually_atTop.2 ⟨0, fun x hx => (ramp_eq_one hx).symm⟩

private lemma not_epiConverges_ramp : ¬ OMA.S_mo_159834.EpiConverges ramp OMA.S_mo_159834.I := by
  intro hepi
  let u : ℕ → ℝ := fun n => -1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := h1.neg
    simpa [u, neg_div] using h2
  have hliminf := (hepi 0).1 u hu
  have hval : ∀ n, ramp n (u n) = 0 := fun n => by
    apply ramp_eq_zero
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    dsimp [u]
    have : ((n : ℝ) + 1) * (-1 / ((n : ℝ) + 1)) = -1 := by field_simp [hn]
    linarith
  have hfun : (fun n => ((ramp n (u n) : ℝ) : EReal)) = fun _ => (0 : EReal) := by
    ext n
    simp [hval n]
  rw [hfun, Filter.liminf_const] at hliminf
  have hI0 : OMA.S_mo_159834.I 0 = 1 := by simp [OMA.S_mo_159834.I]
  rw [hI0] at hliminf
  have h10 : ¬ ((1 : ℝ) : EReal) ≤ (0 : EReal) := by
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
    norm_num
  exact h10 hliminf

end OMA.P_mo_159834

theorem OMA.solution : type_of% @OMA.S_mo_159834.main := by
  intro hall
  exact OMA.P_mo_159834.not_epiConverges_ramp
    (hall OMA.P_mo_159834.ramp
      OMA.P_mo_159834.ramp_continuous
      OMA.P_mo_159834.ramp_mem_Icc
      OMA.P_mo_159834.ramp_tendsto_I
      OMA.P_mo_159834.ramp_tendsto_atBot
      OMA.P_mo_159834.ramp_tendsto_atTop)
