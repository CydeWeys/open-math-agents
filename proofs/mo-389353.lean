import OMAStatements.S_mo_389353

open OMA.S_mo_389353

theorem OMA.solution : type_of% @OMA.S_mo_389353.main := by
  intro X _ _ f V _ hdec _ z hz N hinterval r hr ε _ hε
  rintro ⟨n, y, hy0, hyn, hy⟩
  let x : X := f^[N] z
  let a : ℝ := V (f x)
  let b : ℝ := V x
  let δ : ℝ := min (min (r a) (r b)) ((b - a) / 2)
  have hfx : f x ≠ x := by
    have hcomm : f x = f^[N] (f z) := by
      simp only [x, ← Function.iterate_succ_apply' f N z, Function.iterate_succ_apply]
    intro heq
    rw [hcomm] at heq
    exact hz (f.injective.iterate N heq)
  have hab : a < b := hdec x hfx
  have ha_notin : a ∉ V '' {p : X | f p = p} := by
    have h := hinterval (N + 1) (Nat.le_succ N) a
    intro ha_mem
    apply h ha_mem
    have hfN1 : f^[N + 1] z = f x := Function.iterate_succ_apply' f N z
    rw [hfN1]
    exact Set.right_mem_uIcc
  obtain ⟨_, hstep⟩ := hr a ha_notin
  have hδ_ra : δ ≤ r a := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_ba : δ ≤ (b - a) / 2 := min_le_right _ _
  have hbound : ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → V (y i) < a + δ := by
    intro i hi1 hin
    induction i with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hi1 with hk | hk
      · have hk0 : k = 0 := by omega
        subst hk0
        have hdist : dist (f (y 0)) (y 1) < ε := hy 0 (Nat.zero_le n)
        rw [hy0] at hdist
        have hdiff : |a - V (y 1)| < δ := hε (f x) (y 1) hdist
        linarith [(abs_lt.mp hdiff).1]
      · have hk1 : 1 ≤ k := by omega
        have hkn : k ≤ n := by omega
        have hVk : V (y k) < a + δ := ih hk1 (Nat.le_succ_of_le hkn)
        have hVfk : V (f (y k)) < a := hstep (y k) (by linarith)
        have hdist : dist (f (y k)) (y (k + 1)) < ε := hy k hkn
        have hdiff : |V (f (y k)) - V (y (k + 1))| < δ := hε (f (y k)) (y (k + 1)) hdist
        linarith [(abs_lt.mp hdiff).1]
  have hlast : V (y (n + 1)) < a + δ := hbound (n + 1) (Nat.succ_pos n) le_rfl
  rw [hyn] at hlast
  linarith
