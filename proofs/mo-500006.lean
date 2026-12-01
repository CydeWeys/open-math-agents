import OMAStatements.S_mo_500006

open OMA.S_mo_500006

section Helpers

private noncomputable def tangentDir (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let r := Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)
  if r = 0 then WithLp.toLp 2 ![1, 0, 0]
  else WithLp.toLp 2 ![-(p 1) / r, (p 0) / r, 0]

private lemma tangentDir_two (p : EuclideanSpace ℝ (Fin 3)) : tangentDir p 2 = 0 := by
  dsimp [tangentDir]
  split_ifs <;> simp

private lemma tangentDir_zero {p : EuclideanSpace ℝ (Fin 3)}
    (hr : Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) ≠ 0) :
    tangentDir p 0 = -(p 1) / Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) := by
  dsimp [tangentDir]
  rw [if_neg hr]
  simp

private lemma tangentDir_one {p : EuclideanSpace ℝ (Fin 3)}
    (hr : Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) ≠ 0) :
    tangentDir p 1 = (p 0) / Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2) := by
  dsimp [tangentDir]
  rw [if_neg hr]
  simp

private lemma sum_sq_eq_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 :=
  ⟨by nlinarith, by nlinarith⟩

private lemma tangentDir_norm_sq (p : EuclideanSpace ℝ (Fin 3)) : ‖tangentDir p‖ ^ 2 = 1 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  dsimp [tangentDir]
  split_ifs with hr
  · simp
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hr_pos : 0 < (p 0) ^ 2 + (p 1) ^ 2 := by
      have hnn : 0 ≤ (p 0) ^ 2 + (p 1) ^ 2 := by positivity
      rcases eq_or_lt_of_le hnn with h0 | hlt
      · exfalso; apply hr; rw [← h0, Real.sqrt_zero]
      · exact hlt
    have hsq : (Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 :=
      Real.sq_sqrt hr_pos.le
    calc (-p 1 / Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) ^ 2 +
          (p 0 / Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) ^ 2 + 0 ^ 2
        = ((p 0) ^ 2 + (p 1) ^ 2) / (Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)) ^ 2 := by ring
      _ = 1 := by rw [hsq, div_self hr_pos.ne']

private lemma tangentDir_norm (p : EuclideanSpace ℝ (Fin 3)) : ‖tangentDir p‖ = 1 := by
  have hsq : ‖tangentDir p‖ ^ 2 = 1 := tangentDir_norm_sq p
  nlinarith [norm_nonneg (tangentDir p)]

private lemma tangentDir_inner (p : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ _ _ p (tangentDir p) = 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  dsimp [tangentDir]
  split_ifs with hr
  · have hsum0 : (p 0) ^ 2 + (p 1) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < (p 0) ^ 2 + (p 1) ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hne)
      exact (Real.sqrt_pos.mpr hpos).ne' hr
    obtain ⟨hp0, hp1⟩ := sum_sq_eq_zero hsum0
    simp [hp0, hp1]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

private lemma sphere_norm_sq {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖p‖ ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right] at hp
  rw [hp, one_pow]

private lemma seg_mem_iff {p v x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ segment ℝ p (p + v) ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = p + t • v := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨t, ht0, ht1, ?_⟩
    dsimp; module
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    dsimp; module

private lemma seg_norm_sq {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    ‖p + t • tangentDir p‖ ^ 2 = 1 + t ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, sphere_norm_sq hp,
    tangentDir_norm p, inner_smul_right, tangentDir_inner p, mul_zero, mul_zero,
    mul_one, sq_abs, add_zero]

end Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500006.main) := by
  intro H
  have h1 : ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖tangentDir p‖ = 1 :=
    fun p _ => tangentDir_norm p
  have h2 : ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ x ∈ segment ℝ p (p + tangentDir p), ‖x‖ = 1 → x = p := by
    intro p hp x hx hnx
    rw [seg_mem_iff] at hx
    rcases hx with ⟨t, ht0, -, rfl⟩
    have hsq := seg_norm_sq hp t
    rw [hnx, one_pow] at hsq
    have ht : t = 0 := by nlinarith
    simp [ht]
  have h3 : ∀ p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, p ≠ q →
        Disjoint (segment ℝ p (p + tangentDir p)) (segment ℝ q (q + tangentDir q)) := by
    intro p hp q hq hpq
    rw [Set.disjoint_left]
    intro x hxp hxq
    apply hpq
    rw [seg_mem_iff] at hxp hxq
    rcases hxp with ⟨s, hs0, hs1, rfl⟩
    rcases hxq with ⟨t, ht0, ht1, hxt⟩
    have hns := seg_norm_sq hp s
    have hnt := seg_norm_sq hq t
    rw [hxt] at hns
    have hst : s = t := by nlinarith
    subst hst
    have hz : p 2 = q 2 := by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hxt
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tangentDir_two, mul_zero,
        add_zero] at h2
      exact h2
    have hr_eq : (p 0) ^ 2 + (p 1) ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
      have hp_sq := sphere_norm_sq hp
      have hq_sq := sphere_norm_sq hq
      rw [PiLp.norm_sq_eq_of_L2] at hp_sq hq_sq
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hp_sq hq_sq
      rw [hz] at hp_sq
      linarith
    set r := Real.sqrt ((p 0) ^ 2 + (p 1) ^ 2)
    have hr_q : Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) = r := by rw [← hr_eq]
    by_cases hr0 : r = 0
    · have hp01 : (p 0) ^ 2 + (p 1) ^ 2 = 0 := by
        by_contra hne
        have hpos : 0 < (p 0) ^ 2 + (p 1) ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
        exact (Real.sqrt_pos.mpr hpos).ne' hr0
      have hq01 : (q 0) ^ 2 + (q 1) ^ 2 = 0 := hr_eq.symm.trans hp01
      obtain ⟨hp0, hp1⟩ := sum_sq_eq_zero hp01
      obtain ⟨hq0, hq1⟩ := sum_sq_eq_zero hq01
      ext i
      fin_cases i
      · exact hp0.trans hq0.symm
      · exact hp1.trans hq1.symm
      · exact hz
    · have hr0_q : Real.sqrt ((q 0) ^ 2 + (q 1) ^ 2) ≠ 0 := by rwa [hr_q]
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hxt
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hxt
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
      rw [tangentDir_zero hr0, tangentDir_zero hr0_q, hr_q] at h0
      rw [tangentDir_one hr0, tangentDir_one hr0_q, hr_q] at h1
      have hsq01 : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 0 := by
        linear_combination (p 0 - q 0) * h0 + (p 1 - q 1) * h1
      obtain ⟨hd0, hd1⟩ := sum_sq_eq_zero hsq01
      ext i
      fin_cases i
      · exact sub_eq_zero.mp hd0
      · exact sub_eq_zero.mp hd1
      · exact hz
  obtain ⟨p, hp, hdp⟩ := H tangentDir h1 h2 h3
  have hin : @inner ℝ _ _ p (tangentDir p) = 0 := tangentDir_inner p
  rw [hdp, real_inner_self_eq_norm_sq, sphere_norm_sq hp] at hin
  norm_num at hin
