import OMAStatements.S_mo_362200

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362200.main) := by
  intro hmain
  let v : ℝ → ℝ := fun _ => 1
  let μ : Measure ℝ := Measure.dirac 0
  let f : ℝ → ℝ := fun _ => -1
  have hv_cont : Continuous v := continuous_const
  have hv_pos : ∃ a : ℝ, 0 < a ∧ ∀ x, a ≤ v x := ⟨1, zero_lt_one, fun _ => le_rfl⟩
  have hw_int : Integrable (fun x => OMA.S_mo_362200.weightedDistance v 1 x 0) μ :=
    integrable_dirac (by simp)
  have hf_int : Integrable f μ := integrable_dirac (by simp)
  have hf_diff : Differentiable ℝ f := differentiable_const (-1)
  have hf_lip : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : ℝ, |f x - f y| ≤ C * OMA.S_mo_362200.weightedDistance v 1 x y :=
    ⟨0, le_rfl, fun x y => by simp [f]⟩
  have heq := hmain ℝ v 1 μ f hv_cont hv_pos zero_lt_one le_rfl hw_int hf_int hf_diff hf_lip
  have h_lip0 : OMA.S_mo_362200.lipSeminorm (OMA.S_mo_362200.weightedDistance v 1) f = 0 := by
    unfold OMA.S_mo_362200.lipSeminorm
    have hs : {s : ℝ | ∃ x y : ℝ, x ≠ y ∧
        s = |f x - f y| / OMA.S_mo_362200.weightedDistance v 1 x y} = {0} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, f, sub_self, abs_zero, zero_div]
      exact ⟨fun ⟨_, _, _, hs⟩ => hs, fun hs => ⟨0, 1, zero_ne_one, hs⟩⟩
    rw [hs, csSup_singleton]
  have h_der0 : OMA.S_mo_362200.derivSeminorm v 1 f = 0 := by
    unfold OMA.S_mo_362200.derivSeminorm
    have hs : {s : ℝ | ∃ x : ℝ, s = ‖fderiv ℝ f x‖ / (v x) ^ (1 : ℝ)} = {0} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, f]
      constructor
      · rintro ⟨x, rfl⟩
        simp
      · rintro rfl
        exact ⟨0, by simp⟩
    rw [hs, csSup_singleton]
  have hint_f : ∫ x, f x ∂μ = -1 := by
    simp [μ, f]
  rw [h_lip0, h_der0, hint_f] at heq
  norm_num at heq
