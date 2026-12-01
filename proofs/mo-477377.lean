import OMAStatements.S_mo_477377

open OMA.S_mo_477377

theorem OMA.solution : type_of% @OMA.S_mo_477377.main := by
  intro n hn H
  obtain ⟨h', _, hnice, δ, hδ, hbound⟩ := H (fun _ => (2 : ℝ)) contDiff_const 1 zero_lt_one
  rcases hnice with ⟨_, k, _, hk_maps, _⟩
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))
  have hv_mem : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    simp [v, Pi.single_apply]
  have hzero : h' (k v) = 0 := hk_maps hv_mem
  have hle := hbound (k v)
  rw [hzero, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
  linarith
