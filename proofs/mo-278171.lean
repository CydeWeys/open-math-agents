import OMAStatements.S_mo_278171

/-!
# Characterizing a convex polygon from the polar coordinates of its vertices

Source: https://mathoverflow.net/questions/278171
-/

namespace OMA.P_mo_278171

open Set Finset OMA.S_mo_278171

private lemma hasConvexWeights_iff_mem_convexHull {n : ℕ} (p : Fin n → ℝ × ℝ) (s : Set (Fin n))
    (q : ℝ × ℝ) : HasConvexWeights p s q ↔ q ∈ convexHull ℝ (p '' s) := by
  classical
  constructor
  · rintro ⟨w, hw0, hsupp, hw1, rfl⟩
    let t : Finset (Fin n) := Finset.univ.filter (· ∈ s)
    have htsum : ∑ i ∈ t, w i = 1 := by
      rw [← hw1]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hit
      exact hsupp i (by simpa [t] using hit)
    have htvec : ∑ i ∈ t, w i • p i = ∑ i, w i • p i := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hit
      rw [hsupp i (by simpa [t] using hit), zero_smul]
    have hmem : t.centerMass w p ∈ convexHull ℝ (p '' s) := by
      refine t.centerMass_mem_convexHull (fun i _ => hw0 i) (by rw [htsum]; exact zero_lt_one) ?_
      intro i hi
      exact Set.mem_image_of_mem p (Finset.mem_filter.mp hi).2
    rwa [Finset.centerMass_eq_of_sum_1 _ _ htsum, htvec] at hmem
  · intro hq
    rw [mem_convexHull_iff_exists_fintype] at hq
    rcases hq with ⟨ι, _, u, z, hu0, hu1, hz, hsum⟩
    choose j hj_mem hj_eq using hz
    let w : Fin n → ℝ := fun i => ∑ a with j a = i, u a
    refine ⟨w, fun i => Finset.sum_nonneg fun a _ => hu0 a, ?_, ?_, ?_⟩
    · intro i his
      refine Finset.sum_eq_zero ?_
      intro a ha
      rw [Finset.mem_filter] at ha
      exfalso
      exact his (ha.2 ▸ hj_mem a)
    · calc
        ∑ i, w i = ∑ i, ∑ a with j a = i, u a := rfl
        _ = ∑ a, u a := Finset.sum_fiberwise Finset.univ j u
        _ = 1 := hu1
    · calc
        ∑ i, w i • p i = ∑ i, ∑ a with j a = i, u a • p i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_smul]
        _ = ∑ i, ∑ a with j a = i, u a • z a := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_filter] at ha
          rw [← hj_eq a, ha.2]
        _ = ∑ a, u a • z a := Finset.sum_fiberwise Finset.univ j (fun a => u a • z a)
        _ = q := hsum

private lemma convexIndependent_iff_hasConvexWeights {n : ℕ} (p : Fin n → ℝ × ℝ) :
    ConvexIndependent ℝ p ↔ ∀ i, ¬ HasConvexWeights p (univ \ {i}) (p i) := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  constructor
  · intro h i hw
    exact h i univ ((hasConvexWeights_iff_mem_convexHull p (univ \ {i}) (p i)).mp hw)
  · intro h i s hmem
    apply h i
    rw [hasConvexWeights_iff_mem_convexHull]
    exact convexHull_mono (Set.image_mono (Set.sdiff_subset_sdiff_left (Set.subset_univ s))) hmem

private lemma zero_mem_interior_iff_square {n : ℕ} (p : Fin n → ℝ × ℝ) :
    (0 : ℝ × ℝ) ∈ interior (convexHull ℝ (range p)) ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ ({-ε, ε} : Set ℝ), ∀ v ∈ ({-ε, ε} : Set ℝ),
        HasConvexWeights p univ (u, v) := by
  have hrange : p '' univ = range p := Set.image_univ
  constructor
  · intro h0
    have hnhds : interior (convexHull ℝ (range p)) ∈ nhds (0 : ℝ × ℝ) :=
      isOpen_interior.mem_nhds h0
    rw [mem_nhds_prod_iff] at hnhds
    rcases hnhds with ⟨U, hU, V, hV, hUV⟩
    rw [Metric.mem_nhds_iff] at hU hV
    rcases hU with ⟨δ₁, hδ₁, hUball⟩
    rcases hV with ⟨δ₂, hδ₂, hVball⟩
    let ε : ℝ := min δ₁ δ₂ / 2
    have hε : 0 < ε := by positivity
    refine ⟨ε, hε, fun u hu v hv => ?_⟩
    rw [hasConvexWeights_iff_mem_convexHull, hrange]
    apply interior_subset
    apply hUV
    have hu_abs : |u| = ε := by
      rcases hu with rfl | rfl <;> simp [abs_of_pos hε]
    have hv_abs : |v| = ε := by
      rcases hv with rfl | rfl <;> simp [abs_of_pos hε]
    refine ⟨hUball ?_, hVball ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      simp [hu_abs]
      dsimp [ε]
      linarith [min_le_left δ₁ δ₂]
    · rw [Metric.mem_ball, Real.dist_eq]
      simp [hv_abs]
      dsimp [ε]
      linarith [min_le_right δ₁ δ₂]
  · rintro ⟨ε, hε, hsq⟩
    have hC : Convex ℝ (convexHull ℝ (range p)) := convex_convexHull ℝ (range p)
    have hmem_sq : ∀ u ∈ ({-ε, ε} : Set ℝ), ∀ v ∈ ({-ε, ε} : Set ℝ),
        (u, v) ∈ convexHull ℝ (range p) := by
      intro u hu v hv
      simpa [hrange] using (hasConvexWeights_iff_mem_convexHull p univ (u, v)).mp (hsq u hu v hv)
    have hsub : Set.Ioo (-ε) ε ×ˢ Set.Ioo (-ε) ε ⊆ convexHull ℝ (range p) := by
      rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      let ax : ℝ := (ε - x) / (2 * ε)
      let bx : ℝ := (x + ε) / (2 * ε)
      have hax : 0 ≤ ax := div_nonneg (by linarith) (by linarith)
      have hbx : 0 ≤ bx := div_nonneg (by linarith) (by linarith)
      have habx : ax + bx = 1 := by
        dsimp [ax, bx]
        field_simp
        ring
      let ay : ℝ := (ε - y) / (2 * ε)
      let by_ : ℝ := (y + ε) / (2 * ε)
      have hay : 0 ≤ ay := div_nonneg (by linarith) (by linarith)
      have hby : 0 ≤ by_ := div_nonneg (by linarith) (by linarith)
      have haby : ay + by_ = 1 := by
        dsimp [ay, by_]
        field_simp
        ring
      have hbot : (x, -ε) ∈ convexHull ℝ (range p) := by
        have hbot_eq : ax • (-ε, -ε) + bx • (ε, -ε) = (x, -ε) := by
          ext <;> dsimp [ax, bx] <;> field_simp <;> ring
        rw [← hbot_eq]
        exact hC (hmem_sq (-ε) (Or.inl rfl) (-ε) (Or.inl rfl))
          (hmem_sq ε (Or.inr rfl) (-ε) (Or.inl rfl)) hax hbx habx
      have htop : (x, ε) ∈ convexHull ℝ (range p) := by
        have htop_eq : ax • (-ε, ε) + bx • (ε, ε) = (x, ε) := by
          ext <;> dsimp [ax, bx] <;> field_simp <;> ring
        rw [← htop_eq]
        exact hC (hmem_sq (-ε) (Or.inl rfl) ε (Or.inr rfl))
          (hmem_sq ε (Or.inr rfl) ε (Or.inr rfl)) hax hbx habx
      have hpt_eq : ay • (x, -ε) + by_ • (x, ε) = (x, y) := by
        ext <;> dsimp [ay, by_] <;> field_simp <;> ring
      rw [← hpt_eq]
      exact hC hbot htop hay hby haby
    have h0_mem : (0 : ℝ × ℝ) ∈ Set.Ioo (-ε) ε ×ˢ Set.Ioo (-ε) ε := by
      simp [hε]
    exact interior_maximal hsub (isOpen_Ioo.prod isOpen_Ioo) h0_mem

end OMA.P_mo_278171

theorem OMA.solution : type_of% @OMA.S_mo_278171.main := by
  intro n r θ
  dsimp only
  exact and_congr
    (OMA.P_mo_278171.convexIndependent_iff_hasConvexWeights _)
    (OMA.P_mo_278171.zero_mem_interior_iff_square _)
