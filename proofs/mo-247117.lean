import OMAStatements.S_mo_247117

open scoped Topology
open Filter

private noncomputable def qRat (n : ℕ) : ℚ :=
  (Encodable.decode (α := ℚ) n).getD 0

private lemma qRat_encode (r : ℚ) : qRat (Encodable.encode r) = r := by
  simp [qRat, Encodable.encodek]

private noncomputable def wCoeff (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ n / (1 + |(qRat n : ℝ)|)

private lemma wCoeff_pos (n : ℕ) : 0 < wCoeff n := by
  unfold wCoeff
  positivity

private lemma wCoeff_mul_abs_le (n : ℕ) (p : ℝ × ℝ) :
    wCoeff n * |p.1 + (qRat n : ℝ) * p.2| ≤ (1 / 2 : ℝ) ^ n * (|p.1| + |p.2|) := by
  unfold wCoeff
  have hden : 0 < 1 + |(qRat n : ℝ)| := by positivity
  have h1 : |p.1 + (qRat n : ℝ) * p.2| ≤ (1 + |(qRat n : ℝ)|) * (|p.1| + |p.2|) := by
    calc |p.1 + (qRat n : ℝ) * p.2|
        ≤ |p.1| + |(qRat n : ℝ) * p.2| := abs_add_le _ _
      _ = |p.1| + |(qRat n : ℝ)| * |p.2| := by rw [abs_mul]
      _ ≤ (1 + |(qRat n : ℝ)|) * |p.1| + (1 + |(qRat n : ℝ)|) * |p.2| := by
          gcongr
          · exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg (qRat n : ℝ)])
          · linarith
      _ = (1 + |(qRat n : ℝ)|) * (|p.1| + |p.2|) := by ring
  calc (1 / 2 : ℝ) ^ n / (1 + |(qRat n : ℝ)|) * |p.1 + (qRat n : ℝ) * p.2|
      = (1 / 2 : ℝ) ^ n * (|p.1 + (qRat n : ℝ) * p.2| / (1 + |(qRat n : ℝ)|)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ n * (|p.1| + |p.2|) := by
        gcongr
        rw [div_le_iff₀ hden]
        linarith

private lemma summable_term (p : ℝ × ℝ) :
    Summable (fun n : ℕ => wCoeff n * |p.1 + (qRat n : ℝ) * p.2|) := by
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (wCoeff_pos n).le (abs_nonneg _)) (fun n => wCoeff_mul_abs_le n p) ?_
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

private noncomputable def phi (p : ℝ × ℝ) : ℝ :=
  |p.1| + |p.2| + ∑' n : ℕ, wCoeff n * |p.1 + (qRat n : ℝ) * p.2|

private lemma phi_ge (p : ℝ × ℝ) : |p.1| + |p.2| ≤ phi p := by
  unfold phi
  have hts : 0 ≤ ∑' n : ℕ, wCoeff n * |p.1 + (qRat n : ℝ) * p.2| :=
    tsum_nonneg fun n => mul_nonneg (wCoeff_pos n).le (abs_nonneg _)
  linarith

private lemma phi_nonneg (p : ℝ × ℝ) : 0 ≤ phi p := by
  linarith [phi_ge p, abs_nonneg p.1, abs_nonneg p.2]

private lemma phi_le_three (p : ℝ × ℝ) : phi p ≤ 3 * (|p.1| + |p.2|) := by
  unfold phi
  have hsum : ∑' n : ℕ, wCoeff n * |p.1 + (qRat n : ℝ) * p.2| ≤
      ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (|p.1| + |p.2|) := by
    refine (summable_term p).tsum_le_tsum (fun n => wCoeff_mul_abs_le n p) ?_
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hgeo : ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (|p.1| + |p.2|) = 2 * (|p.1| + |p.2|) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  linarith

private lemma phi_zero : phi (0 : ℝ × ℝ) = 0 := by
  have h1 := phi_nonneg (0 : ℝ × ℝ)
  have h2 := phi_le_three (0 : ℝ × ℝ)
  simp only [Prod.fst_zero, Prod.snd_zero, abs_zero, add_zero, mul_zero] at h2
  linarith

private lemma phi_smul (t : ℝ) (p : ℝ × ℝ) : phi (t • p) = |t| * phi p := by
  unfold phi
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h1 : ∀ n : ℕ, wCoeff n * |t * p.1 + (qRat n : ℝ) * (t * p.2)| =
      |t| * (wCoeff n * |p.1 + (qRat n : ℝ) * p.2|) := by
    intro n
    have : t * p.1 + (qRat n : ℝ) * (t * p.2) = t * (p.1 + (qRat n : ℝ) * p.2) := by ring
    rw [this, abs_mul]
    ring
  simp_rw [h1, tsum_mul_left, abs_mul]
  ring

private lemma phi_add (a b : ℝ × ℝ) : phi (a + b) ≤ phi a + phi b := by
  unfold phi
  have h1 : ∀ n : ℕ, wCoeff n * |(a + b).1 + (qRat n : ℝ) * (a + b).2| ≤
      wCoeff n * |a.1 + (qRat n : ℝ) * a.2| + wCoeff n * |b.1 + (qRat n : ℝ) * b.2| := by
    intro n
    have heq : (a + b).1 + (qRat n : ℝ) * (a + b).2 =
        (a.1 + (qRat n : ℝ) * a.2) + (b.1 + (qRat n : ℝ) * b.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    rw [heq]
    have htri := abs_add_le (a.1 + (qRat n : ℝ) * a.2) (b.1 + (qRat n : ℝ) * b.2)
    have hw := (wCoeff_pos n).le
    nlinarith
  have hts : ∑' n : ℕ, wCoeff n * |(a + b).1 + (qRat n : ℝ) * (a + b).2| ≤
      (∑' n : ℕ, wCoeff n * |a.1 + (qRat n : ℝ) * a.2|) +
      (∑' n : ℕ, wCoeff n * |b.1 + (qRat n : ℝ) * b.2|) := by
    calc ∑' n : ℕ, wCoeff n * |(a + b).1 + (qRat n : ℝ) * (a + b).2|
        ≤ ∑' n : ℕ, (wCoeff n * |a.1 + (qRat n : ℝ) * a.2| +
            wCoeff n * |b.1 + (qRat n : ℝ) * b.2|) :=
          (summable_term (a + b)).tsum_le_tsum h1 ((summable_term a).add (summable_term b))
      _ = _ := (summable_term a).tsum_add (summable_term b)
  have ha1 := abs_add_le a.1 b.1
  have ha2 := abs_add_le a.2 b.2
  simp only [Prod.fst_add, Prod.snd_add] at *
  linarith

private lemma phi_continuous : Continuous phi := by
  refine continuous_iff_continuousAt.mpr fun b => Metric.continuousAt_iff.mpr fun ε hε => ?_
  refine ⟨ε / 7, by positivity, fun {a} ha => ?_⟩
  rw [Real.dist_eq]
  have hsub1 : phi a ≤ phi b + phi (a - b) := by
    simpa [add_sub_cancel] using phi_add b (a - b)
  have hsub2 : phi b ≤ phi a + phi (b - a) := by
    simpa [add_sub_cancel] using phi_add a (b - a)
  have hneg : phi (b - a) = phi (a - b) := by
    have : b - a = (-1 : ℝ) • (a - b) := by ext <;> simp
    rw [this, phi_smul, abs_neg, abs_one, one_mul]
  have hle : |phi a - phi b| ≤ phi (a - b) := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hnorm : |a.1 - b.1| + |a.2 - b.2| ≤ 2 * dist a b := by
    have hd : dist a b = max |a.1 - b.1| |a.2 - b.2| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    rw [hd]
    linarith [le_max_left |a.1 - b.1| |a.2 - b.2|, le_max_right |a.1 - b.1| |a.2 - b.2|]
  have hle2 : phi (a - b) ≤ 6 * dist a b := by
    calc phi (a - b) ≤ 3 * (|(a - b).1| + |(a - b).2|) := phi_le_three _
      _ = 3 * (|a.1 - b.1| + |a.2 - b.2|) := rfl
      _ ≤ 6 * dist a b := by linarith
  linarith

private noncomputable def psi (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  |p.1| + |p.2| + ∑' n : ℕ, (if n = m then 0 else wCoeff n * |p.1 + (qRat n : ℝ) * p.2|)

private lemma summable_psi (m : ℕ) (p : ℝ × ℝ) :
    Summable (fun n : ℕ => if n = m then 0 else wCoeff n * |p.1 + (qRat n : ℝ) * p.2|) := by
  refine Summable.of_nonneg_of_le
    (fun n => by split_ifs <;> [exact le_rfl; exact mul_nonneg (wCoeff_pos n).le (abs_nonneg _)])
    (fun n => by split_ifs <;> [exact mul_nonneg (wCoeff_pos n).le (abs_nonneg _); exact le_rfl])
    (summable_term p)

private lemma phi_eq_psi_add (m : ℕ) (p : ℝ × ℝ) :
    phi p = psi m p + wCoeff m * |p.1 + (qRat m : ℝ) * p.2| := by
  unfold phi psi
  have hsplit : ∀ n : ℕ, wCoeff n * |p.1 + (qRat n : ℝ) * p.2| =
      (if n = m then 0 else wCoeff n * |p.1 + (qRat n : ℝ) * p.2|) +
      (if n = m then wCoeff n * |p.1 + (qRat n : ℝ) * p.2| else 0) := by
    intro n; split_ifs <;> ring
  have hsum_single : Summable (fun n : ℕ => if n = m then wCoeff n * |p.1 + (qRat n : ℝ) * p.2| else 0) :=
    summable_of_ne_finset_zero (s := {m}) fun b hb => if_neg (Finset.mem_singleton.not.mp hb)
  have hts : ∑' n : ℕ, wCoeff n * |p.1 + (qRat n : ℝ) * p.2| =
      (∑' n : ℕ, if n = m then 0 else wCoeff n * |p.1 + (qRat n : ℝ) * p.2|) +
      wCoeff m * |p.1 + (qRat m : ℝ) * p.2| := by
    calc ∑' n : ℕ, wCoeff n * |p.1 + (qRat n : ℝ) * p.2|
        = ∑' n : ℕ, ((if n = m then 0 else wCoeff n * |p.1 + (qRat n : ℝ) * p.2|) +
            (if n = m then wCoeff n * |p.1 + (qRat n : ℝ) * p.2| else 0)) := by
          congr 1; ext n; exact hsplit n
      _ = (∑' n : ℕ, if n = m then 0 else wCoeff n * |p.1 + (qRat n : ℝ) * p.2|) +
          (∑' n : ℕ, if n = m then wCoeff n * |p.1 + (qRat n : ℝ) * p.2| else 0) :=
          (summable_psi m p).tsum_add hsum_single
      _ = _ := by rw [tsum_ite_eq]
  linarith

private lemma psi_smul (m : ℕ) (t : ℝ) (p : ℝ × ℝ) : psi m (t • p) = |t| * psi m p := by
  have h := phi_eq_psi_add m (t • p)
  have h0 := phi_eq_psi_add m p
  rw [phi_smul] at h
  have heq : |(t • p).1 + (qRat m : ℝ) * (t • p).2| = |t| * |p.1 + (qRat m : ℝ) * p.2| := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : t * p.1 + (qRat m : ℝ) * (t * p.2) = t * (p.1 + (qRat m : ℝ) * p.2) := by ring
    rw [this, abs_mul]
  rw [heq, h0] at h
  linarith

private lemma psi_add (m : ℕ) (a b : ℝ × ℝ) : psi m (a + b) ≤ psi m a + psi m b := by
  unfold psi
  have h1 : ∀ n : ℕ, (if n = m then 0 else wCoeff n * |(a + b).1 + (qRat n : ℝ) * (a + b).2|) ≤
      (if n = m then 0 else wCoeff n * |a.1 + (qRat n : ℝ) * a.2|) +
      (if n = m then 0 else wCoeff n * |b.1 + (qRat n : ℝ) * b.2|) := by
    intro n
    split_ifs
    · norm_num
    · have heq : (a + b).1 + (qRat n : ℝ) * (a + b).2 =
          (a.1 + (qRat n : ℝ) * a.2) + (b.1 + (qRat n : ℝ) * b.2) := by
        simp only [Prod.fst_add, Prod.snd_add]; ring
      rw [heq]
      have htri := abs_add_le (a.1 + (qRat n : ℝ) * a.2) (b.1 + (qRat n : ℝ) * b.2)
      have hw := (wCoeff_pos n).le
      nlinarith
  have hts : (∑' n : ℕ, if n = m then 0 else wCoeff n * |(a + b).1 + (qRat n : ℝ) * (a + b).2|) ≤
      (∑' n : ℕ, if n = m then 0 else wCoeff n * |a.1 + (qRat n : ℝ) * a.2|) +
      (∑' n : ℕ, if n = m then 0 else wCoeff n * |b.1 + (qRat n : ℝ) * b.2|) := by
    calc (∑' n : ℕ, if n = m then 0 else wCoeff n * |(a + b).1 + (qRat n : ℝ) * (a + b).2|)
        ≤ ∑' n : ℕ, ((if n = m then 0 else wCoeff n * |a.1 + (qRat n : ℝ) * a.2|) +
            (if n = m then 0 else wCoeff n * |b.1 + (qRat n : ℝ) * b.2|)) :=
          (summable_psi m (a + b)).tsum_le_tsum h1 ((summable_psi m a).add (summable_psi m b))
      _ = _ := (summable_psi m a).tsum_add (summable_psi m b)
  have ha1 := abs_add_le a.1 b.1
  have ha2 := abs_add_le a.2 b.2
  simp only [Prod.fst_add, Prod.snd_add] at *
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247117.main) := by
  intro hmain
  let D : Set (ℝ × ℝ) := { p | phi p < 1 }
  have hD_ne : D.Nonempty := ⟨0, by simp [D, phi_zero]⟩
  have hD_open : IsOpen D := isOpen_lt phi_continuous continuous_const
  have hD_bdd : Bornology.IsBounded D := by
    rw [Metric.isBounded_iff_subset_ball (0 : ℝ × ℝ)]
    refine ⟨1, fun p hp => ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : |p.1| + |p.2| < 1 := lt_of_le_of_lt (phi_ge p) hp
    have hnorm : ‖p‖ = max |p.1| |p.2| := rfl
    rw [hnorm]
    exact max_lt (by linarith [abs_nonneg p.2]) (by linarith [abs_nonneg p.1])
  have hD_conv : Convex ℝ D := by
    intro a ha b hb x y hx hy hxy
    simp only [D, Set.mem_ofPred_eq] at ha hb ⊢
    calc phi (x • a + y • b) ≤ phi (x • a) + phi (y • b) := phi_add _ _
      _ = |x| * phi a + |y| * phi b := by rw [phi_smul, phi_smul]
      _ = x * phi a + y * phi b := by rw [abs_of_nonneg hx, abs_of_nonneg hy]
      _ < x * 1 + y * 1 := by
          rcases eq_or_lt_of_le hx with rfl | hx_pos
          · have hy1 : y = 1 := by linarith
            subst hy1; simpa using hb
          · rcases eq_or_lt_of_le hy with rfl | hy_pos
            · have hx1 : x = 1 := by linarith
              subst hx1; simpa using ha
            · linarith [mul_lt_mul_of_pos_left ha hx_pos, mul_lt_mul_of_pos_left hb hy_pos]
      _ = 1 := by linarith
  have h_frontier : ∀ p : ℝ × ℝ, phi p = 1 → p ∈ frontier D := by
    intro p hp
    rw [frontier_eq_closure_inter_closure]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := max 0 (1 - ε / (2 * (‖p‖ + 1)))
      have ht_lt : t < 1 := by
        refine max_lt zero_lt_one ?_
        have : 0 < ε / (2 * (‖p‖ + 1)) := by positivity
        linarith
      have ht_nonneg : 0 ≤ t := le_max_left _ _
      refine ⟨t • p, ?_, ?_⟩
      · simp only [D, Set.mem_ofPred_eq, phi_smul, abs_of_nonneg ht_nonneg, hp, mul_one]
        exact ht_lt
      · rw [dist_eq_norm]
        have hsub : p - t • p = (1 - t) • p := by ext <;> simp <;> ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)]
        have h1t : 1 - t ≤ ε / (2 * (‖p‖ + 1)) := by
          have := le_max_right (0 : ℝ) (1 - ε / (2 * (‖p‖ + 1)))
          linarith
        calc (1 - t) * ‖p‖ ≤ (ε / (2 * (‖p‖ + 1))) * ‖p‖ := by gcongr
          _ ≤ (ε / (2 * (‖p‖ + 1))) * (‖p‖ + 1) := by gcongr; linarith
          _ = ε / 2 := by field_simp
          _ < ε := by linarith
    · rw [closure_compl]
      intro h_int
      have h_mem : p ∈ D := hD_open.interior_eq ▸ h_int
      simp only [D, Set.mem_ofPred_eq, hp] at h_mem
      exact lt_irrefl 1 h_mem
  obtain ⟨p, hp_fr, U, hU_open, hp_U, r, hr_cd, hr_neg, hr_zero, hr_nz⟩ :=
    hmain (ℝ × ℝ) D hD_ne hD_open hD_bdd hD_conv
  have hp_phi : phi p = 1 := by
    have hcl : p ∈ closure D := hp_fr.1
    have hnot : p ∉ D := by
      have := hp_fr.2
      rwa [hD_open.interior_eq] at this
    have hle : phi p ≤ 1 := by
      have hsub : D ⊆ {x | phi x ≤ 1} := fun x (hx : phi x < 1) => le_of_lt hx
      have hclosed : IsClosed {x | phi x ≤ 1} := isClosed_le phi_continuous continuous_const
      exact hclosed.closure_subset_iff.mpr hsub hcl
    have hge : 1 ≤ phi p := by
      by_contra hlt
      exact hnot (not_le.mp hlt)
    exact le_antisymm hle hge
  have hp_ne : p ≠ 0 := by
    intro h0
    rw [h0, phi_zero] at hp_phi
    norm_num at hp_phi
  obtain ⟨δ, hδ_pos, h_ball⟩ := Metric.isOpen_iff.mp hU_open p hp_U
  have h_approx : ∃ v : ℝ × ℝ, ∃ m : ℕ, v ≠ 0 ∧ v.1 + (qRat m : ℝ) * v.2 = 0 ∧
      dist v p < min (δ / 32) (1 / 24) := by
    let η := min (δ / 32) (1 / 24)
    have hη_pos : 0 < η := by positivity
    by_cases hy : p.2 = 0
    · have hx : p.1 ≠ 0 := by
        intro hx0; apply hp_ne; ext <;> assumption
      obtain ⟨k, hk⟩ := exists_nat_gt (|p.1| / η)
      have hk_pos : (0 : ℝ) < k := lt_trans (by positivity) hk
      let m := Encodable.encode (k : ℚ)
      refine ⟨(p.1, -p.1 / (k : ℝ)), m, ?_, ?_, ?_⟩
      · intro h0
        have := congrArg Prod.fst h0
        exact hx this
      · rw [qRat_encode]
        simp only [Rat.cast_natCast]
        field_simp
        ring
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        simp only [sub_self, abs_zero, hy, sub_zero, abs_neg, abs_div, Nat.abs_cast]
        rw [max_eq_right (by positivity)]
        rw [div_lt_iff₀ hk_pos]
        rw [div_lt_iff₀ hη_pos] at hk
        linarith
    · let target : ℝ := -p.1 / p.2
      let eps : ℝ := η / (2 * |p.2|)
      have heps : 0 < eps := by positivity
      obtain ⟨r₀, hr₀_lo, hr₀_hi⟩ := exists_rat_btwn (by linarith : target - eps < target + eps)
      let m := Encodable.encode r₀
      refine ⟨(-(r₀ : ℝ) * p.2, p.2), m, ?_, ?_, ?_⟩
      · intro h0
        exact hy (congrArg Prod.snd h0)
      · rw [qRat_encode]; ring
      · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
            max_eq_left (abs_nonneg _)]
        have h_diff : |-(r₀ : ℝ) * p.2 - p.1| = |p.2| * |(r₀ : ℝ) - target| := by
          have : -(r₀ : ℝ) * p.2 - p.1 = -p.2 * ((r₀ : ℝ) - (-p.1 / p.2)) := by
            field_simp; ring
          rw [this, abs_mul, abs_neg]
        rw [h_diff]
        have h_abs : |(r₀ : ℝ) - target| < eps := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
        calc |p.2| * |(r₀ : ℝ) - target| < |p.2| * eps := by gcongr
          _ = η / 2 := by simp only [eps]; field_simp
          _ < η := by linarith
  obtain ⟨v, m, hv_ne, hv_eq, hv_dist⟩ := h_approx
  have hv_phi_pos : 0 < phi v := by
    by_contra hle
    have h0 : phi v ≤ 0 := not_lt.mp hle
    have hge := phi_ge v
    have h1 : |v.1| = 0 := le_antisymm (by linarith [abs_nonneg v.2]) (abs_nonneg v.1)
    have h2 : |v.2| = 0 := le_antisymm (by linarith [abs_nonneg v.1]) (abs_nonneg v.2)
    apply hv_ne
    ext <;> [exact abs_eq_zero.mp h1; exact abs_eq_zero.mp h2]
  let p' : ℝ × ℝ := (1 / phi v) • v
  have hp'_phi : phi p' = 1 := by
    rw [phi_smul, abs_of_pos (by positivity), one_div, inv_mul_cancel₀ hv_phi_pos.ne']
  have hp'_fr : p' ∈ frontier D := h_frontier p' hp'_phi
  have hp'_U : p' ∈ U := by
    apply h_ball
    rw [Metric.mem_ball]
    have hphi_diff : |phi v - 1| ≤ 6 * dist v p := by
      have hsub1 : phi v ≤ phi p + phi (v - p) := by simpa [add_sub_cancel] using phi_add p (v - p)
      have hsub2 : phi p ≤ phi v + phi (p - v) := by simpa [add_sub_cancel] using phi_add v (p - v)
      have hneg : phi (p - v) = phi (v - p) := by
        have : p - v = (-1 : ℝ) • (v - p) := by ext <;> simp
        rw [this, phi_smul, abs_neg, abs_one, one_mul]
      rw [hp_phi] at hsub1 hsub2
      have hle : |phi v - 1| ≤ phi (v - p) := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hnorm : |v.1 - p.1| + |v.2 - p.2| ≤ 2 * dist v p := by
        have hd : dist v p = max |v.1 - p.1| |v.2 - p.2| := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        rw [hd]
        linarith [le_max_left |v.1 - p.1| |v.2 - p.2|, le_max_right |v.1 - p.1| |v.2 - p.2|]
      calc |phi v - 1| ≤ phi (v - p) := hle
        _ ≤ 3 * (|(v - p).1| + |(v - p).2|) := phi_le_three _
        _ = 3 * (|v.1 - p.1| + |v.2 - p.2|) := rfl
        _ ≤ 6 * dist v p := by linarith
    have hphi_gt : 3 / 4 < phi v := by
      have h6 : 6 * dist v p < 1 / 4 := by
        have := lt_of_lt_of_le hv_dist (min_le_right _ _)
        linarith
      linarith [abs_sub_lt_iff.mp (lt_of_le_of_lt hphi_diff h6)]
    have hp_norm : ‖p‖ ≤ 1 := by
      have hge := phi_ge p
      rw [hp_phi] at hge
      have hnorm : ‖p‖ = max |p.1| |p.2| := rfl
      rw [hnorm]
      exact max_le (by linarith [abs_nonneg p.2]) (by linarith [abs_nonneg p.1])
    have hv_norm : ‖v‖ ≤ 2 := by
      calc ‖v‖ ≤ ‖v - p‖ + ‖p‖ := norm_le_norm_sub_add v p
        _ = dist v p + ‖p‖ := by rw [dist_eq_norm]
        _ ≤ 1 / 24 + 1 := by linarith [lt_of_lt_of_le hv_dist (min_le_right _ _)]
        _ ≤ 2 := by norm_num
    have hp'v : dist p' v = |1 / phi v - 1| * ‖v‖ := by
      rw [dist_eq_norm]
      have : p' - v = (1 / phi v - 1) • v := by ext <;> simp [p'] <;> ring
      rw [this, norm_smul, Real.norm_eq_abs]
    have h_p'v_lt : dist p' v < δ / 2 := by
      rw [hp'v]
      have hdiv : |1 / phi v - 1| = |1 - phi v| / phi v := by
        rw [show (1 / phi v - 1 : ℝ) = (1 - phi v) / phi v by field_simp, abs_div,
            abs_of_pos hv_phi_pos]
      rw [hdiv, abs_sub_comm]
      have h1 : |phi v - 1| / phi v ≤ (6 * dist v p) / (3 / 4) := by gcongr
      calc |phi v - 1| / phi v * ‖v‖ ≤ ((6 * dist v p) / (3 / 4)) * 2 := by gcongr
        _ = 16 * dist v p := by ring
        _ < 16 * (δ / 32) := by gcongr; exact lt_of_lt_of_le hv_dist (min_le_left _ _)
        _ = δ / 2 := by ring
    have h_vp_lt : dist v p < δ / 2 := by
      have := lt_of_lt_of_le hv_dist (min_le_left _ _)
      linarith
    calc dist p' p ≤ dist p' v + dist v p := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add h_p'v_lt h_vp_lt
      _ = δ := add_halves δ
  have hp'_eq : p'.1 + (qRat m : ℝ) * p'.2 = 0 := by
    simp only [p', Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : 1 / phi v * v.1 + (qRat m : ℝ) * (1 / phi v * v.2) =
        1 / phi v * (v.1 + (qRat m : ℝ) * v.2) := by ring
    rw [this, hv_eq, mul_zero]
  have hp'_zero : r p' = 0 := (hr_zero p' hp'_U).mp hp'_fr
  let L := fderiv ℝ r p'
  have hL_ne : L ≠ 0 := hr_nz p' ⟨hp'_U, hp'_fr⟩
  have hL_fderiv : HasFDerivAt r L p' := by
    have hcd1 : ContDiffOn ℝ 1 r U := hr_cd 1
    exact ((hcd1.contDiffAt (hU_open.mem_nhds hp'_U)).differentiableAt (by norm_num)).hasFDerivAt
  have hL_le : ∀ w : ℝ × ℝ, ‖w‖ < 1 / 6 → L w ≤ L p' := by
    intro w hw
    have hw_phi : phi w < 1 := by
      have hnorm : |w.1| + |w.2| ≤ 2 * ‖w‖ := by
        have h1 : |w.1| ≤ ‖w‖ := norm_fst_le w
        have h2 : |w.2| ≤ ‖w‖ := norm_snd_le w
        linarith
      calc phi w ≤ 3 * (|w.1| + |w.2|) := phi_le_three w
        _ ≤ 6 * ‖w‖ := by linarith
        _ < 1 := by linarith
    have h_line : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), r (p' + t • (w - p')) < 0 := by
      have h_mem_U : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), p' + t • (w - p') ∈ U := by
        have hcont : Continuous (fun t : ℝ => p' + t • (w - p')) :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds (by simpa using hU_open.mem_nhds hp'_U))
      have h_lt1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [h_mem_U, h_lt1] with t htU ⟨ht0, ht1⟩
      refine (hr_neg _ htU).mp ?_
      simp only [D, Set.mem_ofPred_eq]
      have hrew : p' + t • (w - p') = (1 - t) • p' + t • w := by ext <;> simp <;> ring
      rw [hrew]
      calc phi ((1 - t) • p' + t • w)
          ≤ phi ((1 - t) • p') + phi (t • w) := phi_add _ _
        _ = (1 - t) * phi p' + t * phi w := by
            rw [phi_smul (1 - t) p', phi_smul t w, abs_of_pos (sub_pos.mpr ht1), abs_of_pos ht0]
        _ = (1 - t) + t * phi w := by rw [hp'_phi, mul_one]
        _ < (1 - t) + t * 1 := by gcongr
        _ = 1 := by ring
    have h_slope : Tendsto (fun t : ℝ => t⁻¹ * (r (p' + t • (w - p')) - r p')) (𝓝[>] 0) (𝓝 (L (w - p'))) := by
      have hg : HasDerivAt (fun t : ℝ => r (p' + t • (w - p'))) (L (w - p')) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => p' + t • (w - p')) (w - p') 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - p')).const_add p'
        have hL' : HasFDerivAt r L (p' + (0 : ℝ) • (w - p')) := by simpa using hL_fderiv
        exact hL'.comp_hasDerivAt 0 h1
      have hts := hg.tendsto_slope_zero_right
      simp only [zero_smul, add_zero, zero_add, smul_eq_mul] at hts
      exact hts
    have h_neg_slope : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * (r (p' + t • (w - p')) - r p') ≤ 0 := by
      filter_upwards [h_line, self_mem_nhdsWithin] with t ht htp
      rw [hp'_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt htp)) (le_of_lt ht)
    have hL_diff_le : L (w - p') ≤ 0 := le_of_tendsto h_slope h_neg_slope
    rw [map_sub] at hL_diff_le
    linarith
  have hL_p'_pos : 0 < L p' := by
    obtain ⟨u, hu⟩ : ∃ u : ℝ × ℝ, L u ≠ 0 := by
      by_contra h
      push Not at h
      exact hL_ne (ContinuousLinearMap.ext h)
    let c : ℝ := 1 / (7 * (‖u‖ + 1))
    have hc_pos : 0 < c := by positivity
    let w : ℝ × ℝ := if L u > 0 then c • u else (-c) • u
    have hw_norm : ‖w‖ < 1 / 6 := by
      have hnu : ‖c • u‖ = c * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      have hnu2 : ‖(-c) • u‖ = c * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc_pos]
      have hle : c * ‖u‖ < 1 / 6 := by
        simp only [c]
        rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith [norm_nonneg u]
      by_cases hpos : L u > 0 <;> simp only [w, hpos, ↓reduceIte, hnu, hnu2, hle]
    have hLw_pos : 0 < L w := by
      by_cases hpos : L u > 0
      · simp only [w, hpos, ↓reduceIte, map_smul, smul_eq_mul]
        exact mul_pos hc_pos hpos
      · have hneg : L u < 0 := lt_of_le_of_ne (not_lt.mp hpos) hu
        simp only [w, hpos, ↓reduceIte, map_smul, smul_eq_mul]
        nlinarith
    linarith [hL_le w hw_norm]
  let d : ℝ × ℝ := (1, 0)
  let c : ℝ := L d / L p'
  let vdir : ℝ × ℝ := d - c • p'
  have hL_vdir : L vdir = 0 := by
    simp only [vdir, map_sub, map_smul, smul_eq_mul, c]
    field_simp
    ring
  have hvdir_eq : vdir.1 + (qRat m : ℝ) * vdir.2 = 1 := by
    simp only [vdir, d, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have : (1 - c * p'.1) + (qRat m : ℝ) * (0 - c * p'.2) =
        1 - c * (p'.1 + (qRat m : ℝ) * p'.2) := by ring
    rw [this, hp'_eq, mul_zero, sub_zero]
  let η : ℝ := wCoeff m / 2
  have hη_pos : 0 < η := by unfold η; exact half_pos (wCoeff_pos m)
  have h_dir_neg : ∀ dir : ℝ × ℝ, L dir < 0 →
      ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), p' + s • dir ∈ U ∧ r (p' + s • dir) < 0 := by
    intro dir hLdir
    have h_mem_U : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), p' + s • dir ∈ U := by
      have hcont : Continuous (fun s : ℝ => p' + s • dir) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds (by simpa using hU_open.mem_nhds hp'_U))
    have h_slope : Tendsto (fun s : ℝ => s⁻¹ * (r (p' + s • dir) - r p')) (𝓝[>] 0) (𝓝 (L dir)) := by
      have hg : HasDerivAt (fun s : ℝ => r (p' + s • dir)) (L dir) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => p' + s • dir) dir 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add p'
        have hL' : HasFDerivAt r L (p' + (0 : ℝ) • dir) := by simpa using hL_fderiv
        exact hL'.comp_hasDerivAt 0 h1
      have hts := hg.tendsto_slope_zero_right
      simp only [zero_smul, add_zero, zero_add, smul_eq_mul] at hts
      exact hts
    have h_slope_neg : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s⁻¹ * (r (p' + s • dir) - r p') < 0 :=
      h_slope.eventually (gt_mem_nhds hLdir)
    filter_upwards [h_mem_U, h_slope_neg, self_mem_nhdsWithin] with s hsU hss hsp
    refine ⟨hsU, ?_⟩
    rw [hp'_zero, sub_zero] at hss
    have : 0 < s := hsp
    exact (mul_neg_iff.mp hss).elim (fun ⟨_, h⟩ => h) (fun ⟨h, _⟩ => absurd (inv_pos.mpr this) h.not_gt)
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), p' + s • (vdir - η • p') ∈ U ∧ r (p' + s • (vdir - η • p')) < 0 := by
    apply h_dir_neg
    simp only [map_sub, map_smul, smul_eq_mul, hL_vdir, zero_sub]
    nlinarith
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), p' + s • (-vdir - η • p') ∈ U ∧ r (p' + s • (-vdir - η • p')) < 0 := by
    apply h_dir_neg
    simp only [map_sub, map_neg, map_smul, smul_eq_mul, hL_vdir, neg_zero, zero_sub]
    nlinarith
  have h3 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s * η < 1 := by
    have hcont : Continuous (fun s : ℝ => s * η) := continuous_id.mul continuous_const
    exact nhdsWithin_le_nhds (hcont.continuousAt.eventually (gt_mem_nhds (by simp : (0 : ℝ) * η < 1)))
  obtain ⟨s, ⟨hs1U, hs1r⟩, ⟨hs2U, hs2r⟩, hs3, hs_pos⟩ :=
    (h1.and (h2.and (h3.and self_mem_nhdsWithin))).exists
  have hphi1 : phi (p' + s • (vdir - η • p')) < 1 := (hr_neg _ hs1U).mpr hs1r
  have hphi2 : phi (p' + s • (-vdir - η • p')) < 1 := (hr_neg _ hs2U).mpr hs2r
  have hrew1 : p' + s • (vdir - η • p') = (1 - s * η) • p' + s • vdir := by ext <;> simp <;> ring
  have hrew2 : p' + s • (-vdir - η • p') = (1 - s * η) • p' + (-s) • vdir := by ext <;> simp <;> ring
  rw [hrew1, phi_eq_psi_add m] at hphi1
  rw [hrew2, phi_eq_psi_add m] at hphi2
  have hlin1 : |((1 - s * η) • p' + s • vdir).1 + (qRat m : ℝ) * ((1 - s * η) • p' + s • vdir).2| = s := by
    have : ((1 - s * η) • p' + s • vdir).1 + (qRat m : ℝ) * ((1 - s * η) • p' + s • vdir).2 =
        (1 - s * η) * (p'.1 + (qRat m : ℝ) * p'.2) + s * (vdir.1 + (qRat m : ℝ) * vdir.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this, hp'_eq, hvdir_eq, mul_zero, zero_add, mul_one, abs_of_pos hs_pos]
  have hlin2 : |((1 - s * η) • p' + (-s) • vdir).1 + (qRat m : ℝ) * ((1 - s * η) • p' + (-s) • vdir).2| = s := by
    have : ((1 - s * η) • p' + (-s) • vdir).1 + (qRat m : ℝ) * ((1 - s * η) • p' + (-s) • vdir).2 =
        (1 - s * η) * (p'.1 + (qRat m : ℝ) * p'.2) - s * (vdir.1 + (qRat m : ℝ) * vdir.2) := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [this, hp'_eq, hvdir_eq, mul_zero, zero_sub, mul_one, abs_neg, abs_of_pos hs_pos]
  rw [hlin1] at hphi1
  rw [hlin2] at hphi2
  have hpsi_p' : psi m p' = 1 := by
    have h := phi_eq_psi_add m p'
    rw [hp'_phi, hp'_eq, abs_zero, mul_zero, add_zero] at h
    exact h.symm
  have hpsi_sum : 2 * (1 - s * η) ≤ psi m ((1 - s * η) • p' + s • vdir) +
      psi m ((1 - s * η) • p' + (-s) • vdir) := by
    have hadd := psi_add m ((1 - s * η) • p' + s • vdir) ((1 - s * η) • p' + (-s) • vdir)
    have hsum_eq : ((1 - s * η) • p' + s • vdir) + ((1 - s * η) • p' + (-s) • vdir) =
        (2 * (1 - s * η)) • p' := by ext <;> simp <;> ring
    rw [hsum_eq, psi_smul, abs_of_nonneg (by linarith), hpsi_p', mul_one] at hadd
    exact hadd
  have h_final : 2 * (1 - s * η) + 2 * (wCoeff m * s) < 2 := by linarith
  have hw_lt : wCoeff m < η := by nlinarith
  unfold η at hw_lt
  linarith [wCoeff_pos m]
