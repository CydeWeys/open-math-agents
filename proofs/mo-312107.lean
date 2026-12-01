import OMAStatements.S_mo_312107

open OMA.S_mo_312107

private lemma lineDifference_apply {n : ℕ} (color : Fin 3) (i j : Fin n) (p : Placement n) :
    lineDifference color i j p = lineValue color (p i) - lineValue color (p j) :=
  rfl

private lemma exists_forall_ne_zero_of_finite {V : Type*} [AddCommGroup V] [Module ℝ V]
    (K : Submodule ℝ V) {α : Type*} (s : Finset α) (φ : α → (V →ₗ[ℝ] ℝ))
    (h : ∀ a ∈ s, ∃ p ∈ K, φ a p ≠ 0) :
    ∃ p ∈ K, ∀ a ∈ s, φ a p ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, K.zero_mem, by simp⟩
  | @insert a s has ih =>
    obtain ⟨p, hpK, hps⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    by_cases hap : φ a p ≠ 0
    · refine ⟨p, hpK, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hap
      · exact hps x hxs
    · push Not at hap
      obtain ⟨q, hqK, haq⟩ := h a (Finset.mem_insert_self a s)
      let bad : Finset ℝ := insert 0 (s.image fun x => -φ x p / φ x q)
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      refine ⟨p + t • q, K.add_mem hpK (K.smul_mem t hqK), fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · have ht0 : t ≠ 0 := fun h0 => ht (h0 ▸ Finset.mem_insert_self 0 _)
        simp [map_add, map_smul, smul_eq_mul, hap, ht0, haq]
      · simp only [map_add, map_smul, smul_eq_mul]
        by_cases hxq : φ x q = 0
        · simp [hxq, hps x hxs]
        · intro heq
          apply ht
          apply Finset.mem_insert_of_mem
          refine Finset.mem_image.mpr ⟨x, hxs, ?_⟩
          have : t = -φ x p / φ x q := by
            field_simp [hxq]
            linarith
          exact this.symm

theorem OMA.solution : type_of% @OMA.S_mo_312107.main := by
  intro n _hn parts _hinj
  constructor
  · rintro ⟨p, hp⟩ color i j hnr hmem
    have hzero : ∀ f ∈ withinBlockSpan parts, f p = 0 := by
      intro f hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro g ⟨c, a, b, hr, rfl⟩
        rw [lineDifference_apply, sub_eq_zero]
        exact (hp c a b).mp hr
      · simp
      · intro x y _ _ hx hy
        simp [hx, hy]
      · intro r x _ hx
        simp [hx]
    have hdiff : lineDifference color i j p = 0 := hzero _ hmem
    rw [lineDifference_apply, sub_eq_zero] at hdiff
    exact hnr ((hp color i j).mpr hdiff)
  · intro hnot
    classical
    let K : Submodule ℝ (Placement n) :=
      { carrier := {p | ∀ f ∈ withinBlockSpan parts, f p = 0}
        add_mem' := fun hp hq f hf => by simp [hp f hf, hq f hf]
        zero_mem' := fun f _ => by simp
        smul_mem' := fun r p hp f hf => by simp [hp f hf] }
    let badTriples : Finset (Fin 3 × Fin n × Fin n) :=
      Finset.univ.filter fun t => ¬ (parts t.1).r t.2.1 t.2.2
    have hex : ∀ t ∈ badTriples, ∃ p ∈ K, lineDifference t.1 t.2.1 t.2.2 p ≠ 0 := by
      intro t ht
      rw [Finset.mem_filter] at ht
      have hnotin : lineDifference t.1 t.2.1 t.2.2 ∉ withinBlockSpan parts :=
        hnot t.1 t.2.1 t.2.2 ht.2
      obtain ⟨Λ, hΛ_ne, hΛ_ker⟩ := Submodule.exists_le_ker_of_notMem hnotin
      obtain ⟨p, hpΛ⟩ := (Module.evalEquiv ℝ (Placement n)).surjective Λ
      refine ⟨p, fun f hf => ?_, ?_⟩
      · have h0 : Λ f = 0 := LinearMap.mem_ker.mp (hΛ_ker hf)
        rw [← hpΛ] at h0
        exact h0
      · intro h0
        apply hΛ_ne
        rw [← hpΛ]
        exact h0
    obtain ⟨p, hpK, hpbad⟩ := exists_forall_ne_zero_of_finite K badTriples
      (fun t => lineDifference t.1 t.2.1 t.2.2) hex
    refine ⟨p, fun color i j => ?_⟩
    constructor
    · intro hr
      have hmem : lineDifference color i j ∈ withinBlockSpan parts :=
        Submodule.subset_span ⟨color, i, j, hr, rfl⟩
      have h0 := hpK _ hmem
      rwa [lineDifference_apply, sub_eq_zero] at h0
    · intro heq
      by_contra hnr
      have hmem : (color, i, j) ∈ badTriples := by
        simp [badTriples, hnr]
      have hne := hpbad (color, i, j) hmem
      rw [lineDifference_apply, heq, sub_self] at hne
      exact hne rfl
