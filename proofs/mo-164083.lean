import OMAStatements.S_mo_164083

open OMA.S_mo_164083

section Helpers

private lemma lower_le_self {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) :
    lower F i t ≤ F i t :=
  Finset.inf'_le (fun j => F j t) (Finset.mem_Iic.mpr le_rfl)

private lemma self_le_upper {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) :
    F i t ≤ upper F i t :=
  Finset.le_sup' (fun j => F j t) (Finset.mem_Ici.mpr le_rfl)

private lemma upper_antitone {n : ℕ} (F : Rows n) (t : Fin (n + 1)) :
    Antitone (fun i => upper F i t) := by
  intro i i' hii
  refine Finset.sup'_le _ _ fun j hj => ?_
  exact Finset.le_sup' (fun k => F k t) (Finset.mem_Ici.mpr (hii.trans (Finset.mem_Ici.mp hj)))

private lemma lower_antitone {n : ℕ} (F : Rows n) (t : Fin (n + 1)) :
    Antitone (fun i => lower F i t) := by
  intro i i' hii
  refine Finset.le_inf' _ _ fun j hj => ?_
  exact Finset.inf'_le (fun k => F k t) (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hj).trans hii))

private lemma project_stochMonotone {n : ℕ} (F : Rows n) :
    StochMonotone (project F) := by
  intro t i i' hii
  dsimp [project]
  linarith [upper_antitone F t hii, lower_antitone F t hii]

private lemma project_isKernel {n : ℕ} (F : Rows n) (hF : IsKernel F) :
    IsKernel (project F) := by
  rcases hF with ⟨hbounds, hmono, hlast⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i t
    have hlo0 : 0 ≤ lower F i t :=
      Finset.le_inf' _ _ fun j _ => (hbounds j t).1
    have hup0 : 0 ≤ upper F i t :=
      (hbounds i t).1.trans (self_le_upper F i t)
    have hlo1 : lower F i t ≤ 1 :=
      (lower_le_self F i t).trans (hbounds i t).2
    have hup1 : upper F i t ≤ 1 :=
      Finset.sup'_le _ _ fun j _ => (hbounds j t).2
    dsimp [project]
    constructor <;> linarith
  · intro i t t' htt
    have hup : upper F i t ≤ upper F i t' := by
      refine Finset.sup'_le _ _ fun j hj => ?_
      exact (hmono j htt).trans (Finset.le_sup' (fun k => F k t') hj)
    have hlo : lower F i t ≤ lower F i t' := by
      refine Finset.le_inf' _ _ fun j hj => ?_
      exact (Finset.inf'_le (fun k => F k t) hj).trans (hmono j htt)
    dsimp [project]
    linarith
  · intro i
    have hup : upper F i (Fin.last n) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun j _ => (hlast j).le)
        ((hlast i).symm.le.trans (self_le_upper F i (Fin.last n)))
    have hlo : lower F i (Fin.last n) = 1 :=
      le_antisymm ((lower_le_self F i (Fin.last n)).trans (hlast i).le)
        (Finset.le_inf' _ _ fun j _ => (hlast j).symm.le)
    dsimp [project]
    rw [hup, hlo]
    norm_num

private lemma within_project_of_viol {n : ℕ} (F : Rows n) (ε : ℝ)
    (hviol : ∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) :
    Within F (project F) ε := by
  intro i t
  have hup_le : upper F i t ≤ F i t + 2 * ε := by
    refine Finset.sup'_le _ _ fun j hj => ?_
    have h := hviol i j t (Finset.mem_Ici.mp hj)
    linarith
  have hlo_ge : F i t - 2 * ε ≤ lower F i t := by
    refine Finset.le_inf' _ _ fun k hk => ?_
    have h := hviol k i t (Finset.mem_Iic.mp hk)
    linarith
  have hlo_le := lower_le_self F i t
  have hup_ge := self_le_upper F i t
  dsimp [project]
  rw [abs_sub_le_iff]
  constructor <;> linarith

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_164083.main := by
  intro n F hF
  have hsm : StochMonotone (project F) := project_stochMonotone F
  refine ⟨project_isKernel F hF, hsm, ?_⟩
  intro ε _hε
  constructor
  · constructor
    · exact within_project_of_viol F ε
    · intro hw i j t hij
      have hi := abs_sub_le_iff.mp (hw i t)
      have hj := abs_sub_le_iff.mp (hw j t)
      have hmono := hsm t hij
      linarith
  · intro G _hG hGsm hwG
    refine within_project_of_viol F ε fun i j t hij => ?_
    have hi := abs_sub_le_iff.mp (hwG i t)
    have hj := abs_sub_le_iff.mp (hwG j t)
    have hmono := hGsm t hij
    linarith
