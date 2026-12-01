import OMAStatements.S_mo_417185

private lemma distCoord_diff_le {X : Type*} [MetricSpace X] (base x y z : X) :
    |OMA.S_mo_417185.distanceCoordinate base x z - OMA.S_mo_417185.distanceCoordinate base x y| ≤
      2 * dist y z := by
  have h1 : |dist x z - dist x y| ≤ dist y z := by
    rw [dist_comm x z, dist_comm x y, dist_comm y z]
    exact abs_dist_sub_le z y x
  have h2 : |dist y base - dist z base| ≤ dist y z := abs_dist_sub_le y z base
  unfold OMA.S_mo_417185.distanceCoordinate
  have heq : (dist x z - dist z base) - (dist x y - dist y base) =
      (dist x z - dist x y) + (dist y base - dist z base) := by ring
  rw [heq]
  calc |(dist x z - dist x y) + (dist y base - dist z base)|
      ≤ |dist x z - dist x y| + |dist y base - dist z base| := abs_add_le _ _
    _ ≤ dist y z + dist y z := add_le_add h1 h2
    _ = 2 * dist y z := by ring

theorem OMA.solution : type_of% @OMA.S_mo_417185.main := by
  classical
  intro X _ _ base
  have hex_net : ∀ n : ℕ, ∃ k : ℕ, ∃ t : Finset X,
      OMA.S_mo_417185.IsNet (1 / (n + 1 : ℝ)) t ∧ t.card = k := by
    intro n
    have hr : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hcov : Set.univ ⊆ ⋃ x : X, Metric.ball x (1 / (n + 1 : ℝ)) := fun y _ =>
      Set.mem_iUnion.2 ⟨y, Metric.mem_ball_self hr⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun x : X => Metric.ball x (1 / (n + 1 : ℝ))) (fun _ => Metric.isOpen_ball) hcov
    refine ⟨t.card, t, ?_, rfl⟩
    intro y
    have hy := ht (Set.mem_univ y)
    simp only [Set.mem_iUnion, exists_prop, Metric.mem_ball] at hy
    exact hy
  let minCard : ℕ → ℕ := fun n => Nat.find (hex_net n)
  let s : ℕ → Finset X := fun n => Classical.choose (Nat.find_spec (hex_net n))
  have hs_net : ∀ n : ℕ, OMA.S_mo_417185.IsNet (1 / (n + 1 : ℝ)) (s n) := fun n =>
    (Classical.choose_spec (Nat.find_spec (hex_net n))).1
  have hs_card : ∀ n : ℕ, (s n).card = minCard n := fun n =>
    (Classical.choose_spec (Nat.find_spec (hex_net n))).2
  have hs_min : ∀ (n : ℕ) (t : Finset X),
      OMA.S_mo_417185.IsNet (1 / (n + 1 : ℝ)) t → (s n).card ≤ t.card := by
    intro n t ht
    rw [hs_card n]
    exact Nat.find_min' (hex_net n) ⟨t, ht, rfl⟩
  let sample : ∀ n : ℕ, X → ↥(s n : Set X) := fun n y =>
    if hy : y ∈ (s n : Set X) then ⟨y, hy⟩
    else ⟨Classical.choose (hs_net n y), (Classical.choose_spec (hs_net n y)).1⟩
  have hsample_dist : ∀ n y, dist y (sample n y : X) < 1 / (n + 1 : ℝ) := by
    intro n y
    dsimp [sample]
    split_ifs with hy
    · simpa using show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity
    · exact (Classical.choose_spec (hs_net n y)).2
  refine ⟨s, sample, hs_net, hs_min, ?_, hsample_dist, ?_⟩
  · intro n z
    dsimp [sample]
    split_ifs with hy
    · rfl
    · exact absurd z.2 hy
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun n hn x y => ?_⟩
    have hdist : dist y (sample n y : X) < 1 / (n + 1 : ℝ) := hsample_dist n y
    have htri := distCoord_diff_le base x y (sample n y : X)
    have hn_real : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hpos_n : (0 : ℝ) < n + 1 := by positivity
    have h_eps : 2 * (1 / (n + 1 : ℝ)) < ε := by
      have h2N : 2 / ε < (n + 1 : ℝ) := by linarith
      have hdiv : 2 < (n + 1 : ℝ) * ε := (div_lt_iff₀ hε).1 h2N
      rw [mul_one_div, div_lt_iff₀ hpos_n]
      linarith
    exact lt_of_le_of_lt htri (lt_trans (by linarith) h_eps)
