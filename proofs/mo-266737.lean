import OMAStatements.S_mo_266737

namespace OMA.P_mo_266737

open OMA.S_mo_266737
open Ordinal
open scoped Ordinal

lemma dense_le_of_upperSemicontinuous {P : ℝ → Prop}
    (hd : ∀ a b : ℝ, a < b → ∃ y : ℝ, a < y ∧ y < b ∧ P y)
    {g : Set.Icc (0 : ℝ) 1 → ℝ} (hg : UpperSemicontinuous g) {c : ℝ}
    (hc : ∀ x : Set.Icc (0 : ℝ) 1, P x.1 → c ≤ g x) :
    ∀ x : Set.Icc (0 : ℝ) 1, c ≤ g x := by
  intro x
  by_contra hlt
  rw [not_le] at hlt
  have hnhds : {z : Set.Icc (0 : ℝ) 1 | g z < c} ∈ nhds x :=
    hg.upperSemicontinuousAt x c hlt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let a : ℝ := max 0 (x.1 - ε / 2)
  let b : ℝ := min 1 (x.1 + ε / 2)
  have hab : a < b := by
    have hx0 : 0 ≤ x.1 := x.2.1
    have hx1 : x.1 ≤ 1 := x.2.2
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨y, hay, hyb, hPy⟩ := hd a b hab
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (le_max_left 0 _) hay.le, le_trans hyb.le (min_le_left 1 _)⟩
  let z : Set.Icc (0 : ℝ) 1 := ⟨y, hy_mem⟩
  have hz_ball : z ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : x.1 - ε / 2 < y := lt_of_le_of_lt (le_max_right _ _) hay
    have h2 : y < x.1 + ε / 2 := lt_of_lt_of_le hyb (min_le_right _ _)
    constructor <;> linarith
  have hgz : g z < c := hball hz_ball
  exact absurd (hc z hPy) (not_le.mpr hgz)

end OMA.P_mo_266737

theorem OMA.solution : type_of% @OMA.S_mo_266737.main := by
  refine ⟨fun x => ?_, ?_⟩
  · dsimp [OMA.S_mo_266737.rationalIndicator]
    split_ifs <;> norm_num
  · rintro ⟨a, h1, hstep, hlim⟩
    have hrat_dense : ∀ r s : ℝ, r < s →
        ∃ y : ℝ, r < y ∧ y < s ∧ (∃ q : ℚ, (q : ℝ) = y) := by
      intro r s hrs
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hrs
      exact ⟨(q : ℝ), hq1, hq2, q, rfl⟩
    have hirrat_dense : ∀ r s : ℝ, r < s →
        ∃ y : ℝ, r < y ∧ y < s ∧ ¬ (∃ q : ℚ, (q : ℝ) = y) := by
      intro r s hrs
      obtain ⟨y, hy_irr, hy1, hy2⟩ := exists_irrational_btwn hrs
      exact ⟨y, hy1, hy2, fun ⟨q, hq⟩ => hy_irr ⟨q, hq⟩⟩
    have ha_ge : ∀ n : ℕ, 1 ≤ n → ∀ x : Set.Icc (0 : ℝ) 1,
        (n : ℝ) ≤ a (n : Ordinal.{0}) x := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases eq_or_lt_of_le hn with h1n | hgt
        · have hn0 : n = 0 := by omega
          subst hn0
          have h1om : (1 : Ordinal.{0}) ≤ Ordinal.omega0 := by
            simpa using (Ordinal.natCast_lt_omega0 1).le
          have hr1 := (h1 h1om).1
          simpa using OMA.P_mo_266737.dense_le_of_upperSemicontinuous hrat_dense hr1.1
            (fun x hx => by
              have hle := hr1.2 x
              have hind : OMA.S_mo_266737.rationalIndicator x = 1 := by
                dsimp [OMA.S_mo_266737.rationalIndicator]
                exact if_pos hx
              linarith)
        · have hn1 : 1 ≤ n := by omega
          have ihn := ih hn1
          have hpos : (0 : Ordinal.{0}) < (n : Ordinal.{0}) :=
            pos_iff_ne_zero.mpr (by simp; omega)
          have hsucc_le : (n : Ordinal.{0}) + 1 ≤ Ordinal.omega0 :=
            (Ordinal.isSuccLimit_omega0.succ_lt (Ordinal.natCast_lt_omega0 n)).le
          obtain ⟨b, hb1, hb2⟩ := hstep (n : Ordinal.{0}) hpos hsucc_le
          have hb_ge : ∀ x : Set.Icc (0 : ℝ) 1, (n : ℝ) ≤ b x :=
            OMA.P_mo_266737.dense_le_of_upperSemicontinuous hirrat_dense hb1.1.1
              (fun x hx => by
                have hle := hb1.1.2 x
                have hind : OMA.S_mo_266737.rationalIndicator x = 0 := by
                  dsimp [OMA.S_mo_266737.rationalIndicator]
                  exact if_neg hx
                have := ihn x
                dsimp at hle
                linarith)
          have hcast : ((n + 1 : ℕ) : Ordinal.{0}) = (n : Ordinal.{0}) + 1 := Nat.cast_succ n
          rw [hcast]
          have hnext : ∀ x : Set.Icc (0 : ℝ) 1, ((n : ℝ) + 1) ≤ a ((n : Ordinal.{0}) + 1) x :=
            OMA.P_mo_266737.dense_le_of_upperSemicontinuous hrat_dense hb2.1.1
              (fun x hx => by
                have hle := hb2.1.2 x
                have hind : OMA.S_mo_266737.rationalIndicator x = 1 := by
                  dsimp [OMA.S_mo_266737.rationalIndicator]
                  exact if_pos hx
                have := hb_ge x
                dsimp at hle
                linarith)
          intro x
          simpa [Nat.cast_succ] using hnext x
    have hlim_om := (hlim Ordinal.omega0 Ordinal.isSuccLimit_omega0 (le_refl _)).1.2
    let x0 : Set.Icc (0 : ℝ) 1 := ⟨0, le_refl 0, zero_le_one⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (a Ordinal.omega0 x0)
    let m := max n 1
    have hm1 : 1 ≤ m := le_max_right n 1
    have hmn : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left n 1
    have ha_m := ha_ge m hm1 x0
    have hm_pos : (0 : Ordinal.{0}) < (m : Ordinal.{0}) :=
      pos_iff_ne_zero.mpr (by simp; omega)
    have h_om : a (m : Ordinal.{0}) x0 ≤ a Ordinal.omega0 x0 :=
      hlim_om (m : Ordinal.{0}) hm_pos (Ordinal.natCast_lt_omega0 m) x0
    linarith
