import OMAStatements.S_mo_169237

open Set

namespace OMA.P_mo_169237

private def ratSeqQ (k : ℕ) : ℚ :=
  let p := Nat.unpair k
  let r := Nat.unpair p.2
  let q : ℚ := ((p.1 : ℤ) - (r.1 : ℤ)) / ((r.2 : ℤ) + 1)
  if -1 < q ∧ q < 1 then q else 0

private lemma ratSeqQ_mem_Ioo (k : ℕ) : ratSeqQ k ∈ Ioo (-1 : ℚ) 1 := by
  dsimp only [ratSeqQ]
  split_ifs with h
  · exact h
  · norm_num

private lemma ratSeqQ_surj (q : ℚ) (hq : q ∈ Ioo (-1 : ℚ) 1) :
    ∃ k : ℕ, ratSeqQ k = q := by
  refine ⟨Nat.pair q.num.toNat (Nat.pair (-q.num).toNat (q.den - 1)), ?_⟩
  dsimp only [ratSeqQ]
  rw [Nat.unpair_pair, Nat.unpair_pair]
  have hnum : ((q.num.toNat : ℤ) - ((-q.num).toNat : ℤ)) = q.num := by omega
  have hden : ((q.den - 1 : ℕ) : ℤ) + 1 = q.den := by
    have := q.pos
    omega
  have hq_eq : (((q.num.toNat : ℤ) : ℚ) - ((-q.num).toNat : ℤ)) / (((q.den - 1 : ℕ) : ℤ) + 1) = q := by
    have hnumQ : (((q.num.toNat : ℤ) : ℚ) - ((-q.num).toNat : ℤ)) = (q.num : ℚ) := by
      exact_mod_cast hnum
    have hdenQ : (((q.den - 1 : ℕ) : ℤ) + 1 : ℚ) = (q.den : ℚ) := by
      exact_mod_cast hden
    rw [hnumQ, hdenQ]
    exact Rat.num_div_den q
  rw [hq_eq, if_pos (show -1 < q ∧ q < 1 from hq)]

noncomputable def ratSeq : ℕ → ℝ :=
  fun k => (ratSeqQ k : ℝ)

private lemma ratSeq_mem_Ioo (k : ℕ) : ratSeq k ∈ Ioo (-1 : ℝ) 1 := by
  have hk := ratSeqQ_mem_Ioo k
  unfold ratSeq
  exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩

private lemma exists_ratSeq_mem_Ioo {u v : ℝ} (huv : u < v) (h1 : -1 < v) (h2 : u < 1) :
    ∃ k : ℕ, ratSeq k ∈ Ioo u v := by
  have hlt' : max u (-1) < min v 1 := by simp [huv, h1, h2]
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt'
  have hqIoo : q ∈ Ioo (-1 : ℚ) 1 := by
    have ha : (-1 : ℝ) < q := (le_max_right u (-1)).trans_lt hq1
    have hb : (q : ℝ) < 1 := hq2.trans_le (min_le_right v 1)
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩
  obtain ⟨k, hk⟩ := ratSeqQ_surj q hqIoo
  refine ⟨k, ?_⟩
  have hr : ratSeq k = (q : ℝ) := by
    unfold ratSeq
    rw [hk]
  rw [hr]
  exact ⟨(le_max_left u (-1)).trans_lt hq1, hq2.trans_le (min_le_left v 1)⟩

noncomputable def sawtooth (x : ℝ) : ℝ :=
  ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 2) * |x - ratSeq k|

private lemma summable_sawtooth (x : ℝ) :
    Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 2) * |x - ratSeq k|) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_right ((|x| + 1) / 4))
  have hq : |ratSeq k| ≤ 1 := by
    have := ratSeq_mem_Ioo k
    rw [abs_le]
    exact ⟨this.1.le, this.2.le⟩
  have htri : |x - ratSeq k| ≤ |x| + 1 := by
    have htri0 := abs_sub_le x 0 (ratSeq k)
    simp only [sub_zero, zero_sub, abs_neg] at htri0
    linarith [htri0, hq]
  have hpow : (2 : ℝ)⁻¹ ^ (k + 2) = (2 : ℝ)⁻¹ ^ k * (4 : ℝ)⁻¹ := by ring
  rw [hpow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (4 : ℝ)⁻¹ * |x - ratSeq k| ≤ (4 : ℝ)⁻¹ * (|x| + 1) :=
        mul_le_mul_of_nonneg_left htri (by norm_num)
    _ = (|x| + 1) / 4 := by ring

private lemma sawtooth_lipschitz (x y : ℝ) : |sawtooth x - sawtooth y| ≤ (1 / 2 : ℝ) * |x - y| := by
  have hx := summable_sawtooth x
  have hy := summable_sawtooth y
  have hdiff : sawtooth x - sawtooth y =
      ∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 2) * |x - ratSeq k| - (2 : ℝ)⁻¹ ^ (k + 2) * |y - ratSeq k|) :=
    (hx.tsum_sub hy).symm
  rw [hdiff]
  have hle : (∑' k : ℕ, abs ((2 : ℝ)⁻¹ ^ (k + 2) * |x - ratSeq k| - (2 : ℝ)⁻¹ ^ (k + 2) * |y - ratSeq k|)) ≤
      (1 / 2 : ℝ) * |x - y| := by
    have hterm : ∀ k : ℕ,
        abs ((2 : ℝ)⁻¹ ^ (k + 2) * |x - ratSeq k| - (2 : ℝ)⁻¹ ^ (k + 2) * |y - ratSeq k|) ≤
        (2 : ℝ)⁻¹ ^ (k + 2) * |x - y| := by
      intro k
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - ratSeq k) (y - ratSeq k)
    have h1 : (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 2) * |x - y|) =
        fun k : ℕ => ((1 / 4 : ℝ) * |x - y|) * (1 / 2 : ℝ) ^ k := by
      ext k; ring
    have hsum_bound : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 2) * |x - y|) := by
      rw [h1]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ((1 / 4 : ℝ) * |x - y|)
    have htsum_bound : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 2) * |x - y|) = (1 / 2 : ℝ) * |x - y| := by
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    rw [← htsum_bound]
    exact Summable.tsum_le_tsum hterm ((hx.sub hy).abs) hsum_bound
  have hnorm_le : ‖∑' k : ℕ, ((2 : ℝ)⁻¹ ^ (k + 2) * |x - ratSeq k| - (2 : ℝ)⁻¹ ^ (k + 2) * |y - ratSeq k|)‖ ≤
      ∑' k : ℕ, ‖(2 : ℝ)⁻¹ ^ (k + 2) * |x - ratSeq k| - (2 : ℝ)⁻¹ ^ (k + 2) * |y - ratSeq k|‖ :=
    norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using (hx.sub hy).abs)
  simpa only [Real.norm_eq_abs] using hnorm_le.trans (by simpa only [Real.norm_eq_abs] using hle)

private lemma continuous_sawtooth : Continuous sawtooth := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun {y} hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |sawtooth y - sawtooth x| ≤ (1 / 2 : ℝ) * |y - x| := sawtooth_lipschitz y x
    _ < ε := by linarith

private lemma convexOn_sawtooth : ConvexOn ℝ univ sawtooth := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hx := summable_sawtooth x
  have hy := summable_sawtooth y
  have hxy := summable_sawtooth (a * x + b * y)
  have hle : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 2) * |a * x + b * y - ratSeq k| ≤
      a * ((2 : ℝ)⁻¹ ^ (k + 2) * |x - ratSeq k|) + b * ((2 : ℝ)⁻¹ ^ (k + 2) * |y - ratSeq k|) := by
    intro k
    have hid : a * x + b * y - ratSeq k = a * (x - ratSeq k) + b * (y - ratSeq k) := by
      calc a * x + b * y - ratSeq k = a * x + b * y - (a + b) * ratSeq k := by rw [hab, one_mul]
        _ = a * (x - ratSeq k) + b * (y - ratSeq k) := by ring
    rw [hid]
    have htri := (abs_add_le (a * (x - ratSeq k)) (b * (y - ratSeq k))).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    calc (2 : ℝ)⁻¹ ^ (k + 2) * |a * (x - ratSeq k) + b * (y - ratSeq k)|
        ≤ (2 : ℝ)⁻¹ ^ (k + 2) * (a * |x - ratSeq k| + b * |y - ratSeq k|) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = a * ((2 : ℝ)⁻¹ ^ (k + 2) * |x - ratSeq k|) + b * ((2 : ℝ)⁻¹ ^ (k + 2) * |y - ratSeq k|) := by
          ring
  have hsum := Summable.tsum_le_tsum hle hxy ((hx.mul_left a).add (hy.mul_left b))
  have hrhs : (∑' k : ℕ, (a * ((2 : ℝ)⁻¹ ^ (k + 2) * |x - ratSeq k|) + b * ((2 : ℝ)⁻¹ ^ (k + 2) * |y - ratSeq k|))) =
      a * sawtooth x + b * sawtooth y := by
    rw [(hx.mul_left a).tsum_add (hy.mul_left b), tsum_mul_left, tsum_mul_left]
    rfl
  simpa [sawtooth, smul_eq_mul] using hsum.trans_eq hrhs

private lemma sawtooth_corner (m : ℕ) {h : ℝ} (hh : 0 < h) :
    (2 : ℝ)⁻¹ ^ (m + 1) * h ≤ sawtooth (ratSeq m + h) + sawtooth (ratSeq m - h) - 2 * sawtooth (ratSeq m) := by
  have h1 := summable_sawtooth (ratSeq m + h)
  have h2 := summable_sawtooth (ratSeq m - h)
  have h3 := summable_sawtooth (ratSeq m)
  have hcomb : sawtooth (ratSeq m + h) + sawtooth (ratSeq m - h) - 2 * sawtooth (ratSeq m) =
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 2) *
        (|ratSeq m + h - ratSeq k| + |ratSeq m - h - ratSeq k| - 2 * |ratSeq m - ratSeq k|) := by
    simp only [sawtooth]
    rw [← h1.tsum_add h2, ← tsum_mul_left]
    rw [← (h1.add h2).tsum_sub (h3.mul_left 2)]
    refine tsum_congr fun k => by ring
  rw [hcomb]
  have hnonneg : ∀ k : ℕ, 0 ≤ (2 : ℝ)⁻¹ ^ (k + 2) *
      (|ratSeq m + h - ratSeq k| + |ratSeq m - h - ratSeq k| - 2 * |ratSeq m - ratSeq k|) := by
    intro k
    refine mul_nonneg (by positivity) ?_
    have htri : 2 * |ratSeq m - ratSeq k| ≤ |ratSeq m + h - ratSeq k| + |ratSeq m - h - ratSeq k| := by
      calc 2 * |ratSeq m - ratSeq k| = |2 * (ratSeq m - ratSeq k)| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ = |(ratSeq m + h - ratSeq k) + (ratSeq m - h - ratSeq k)| := by ring_nf
        _ ≤ |ratSeq m + h - ratSeq k| + |ratSeq m - h - ratSeq k| := abs_add_le _ _
    linarith
  have hs : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 2) *
      (|ratSeq m + h - ratSeq k| + |ratSeq m - h - ratSeq k| - 2 * |ratSeq m - ratSeq k|)) := by
    have heq : (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 2) *
        (|ratSeq m + h - ratSeq k| + |ratSeq m - h - ratSeq k| - 2 * |ratSeq m - ratSeq k|)) =
        fun k : ℕ => ((2 : ℝ)⁻¹ ^ (k + 2) * |ratSeq m + h - ratSeq k| +
          (2 : ℝ)⁻¹ ^ (k + 2) * |ratSeq m - h - ratSeq k|) -
          2 * ((2 : ℝ)⁻¹ ^ (k + 2) * |ratSeq m - ratSeq k|) := by
      ext k; ring
    rw [heq]
    exact (h1.add h2).sub (h3.mul_left 2)
  have hm := hs.le_tsum m (fun k _ => hnonneg k)
  have hval : (2 : ℝ)⁻¹ ^ (m + 2) *
      (|ratSeq m + h - ratSeq m| + |ratSeq m - h - ratSeq m| - 2 * |ratSeq m - ratSeq m|) =
      (2 : ℝ)⁻¹ ^ (m + 1) * h := by
    have h1' : ratSeq m + h - ratSeq m = h := by ring
    have h2' : ratSeq m - h - ratSeq m = -h := by ring
    rw [h1', h2', sub_self, abs_zero, mul_zero, sub_zero, abs_neg, abs_of_pos hh]
    ring
  linarith

private lemma sawtooth_nonneg_le_one (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    0 ≤ sawtooth x ∧ sawtooth x ≤ 1 := by
  constructor
  · exact tsum_nonneg fun k => by positivity
  · have hterm : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 2) * |x - ratSeq k| ≤ (2 : ℝ)⁻¹ ^ (k + 2) * 2 := by
      intro k
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hq := ratSeq_mem_Ioo k
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hq.1, hq.2]
    have hval_fun : (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 2) * 2) = fun k => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; ring
    have hsum : Summable (fun k : ℕ => (2 : ℝ)⁻¹ ^ (k + 2) * 2) := by
      rw [hval_fun]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
    have hle := Summable.tsum_le_tsum hterm (summable_sawtooth x) hsum
    have hval : (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 2) * 2) = 1 := by
      rw [hval_fun, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    exact hle.trans_eq hval

private def U : Set (Fin 2 → ℝ) :=
  {p | -1 < p 0 ∧ p 0 < 1 ∧ sawtooth (p 0) < p 1 ∧ p 1 < 10}

private lemma isOpen_U : IsOpen U := by
  have h1 : IsOpen {p : Fin 2 → ℝ | -1 < p 0} :=
    isOpen_lt continuous_const (continuous_apply 0)
  have h2 : IsOpen {p : Fin 2 → ℝ | p 0 < 1} :=
    isOpen_lt (continuous_apply 0) continuous_const
  have h3 : IsOpen {p : Fin 2 → ℝ | sawtooth (p 0) < p 1} :=
    isOpen_lt (continuous_sawtooth.comp (continuous_apply 0)) (continuous_apply 1)
  have h4 : IsOpen {p : Fin 2 → ℝ | p 1 < 10} :=
    isOpen_lt (continuous_apply 1) continuous_const
  have heq : U = ({p | -1 < p 0} ∩ {p | p 0 < 1}) ∩ ({p | sawtooth (p 0) < p 1} ∩ {p | p 1 < 10}) := by
    ext p; simp [U, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter (h3.inter h4)

private lemma isBounded_U : Bornology.IsBounded U := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨10, fun p hp => ?_⟩
  simp only [U, mem_ofPred_eq] at hp
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i
  · dsimp; rw [abs_le]; constructor <;> linarith [hp.1, hp.2.1]
  · dsimp; have hs := sawtooth_nonneg_le_one (p 0) ⟨hp.1.le, hp.2.1.le⟩
    rw [abs_le]; constructor <;> linarith [hp.2.2.1, hp.2.2.2, hs.1]

private lemma convex_U : Convex ℝ U := by
  intro p hp q hq a b ha hb hab
  simp only [U, mem_ofPred_eq] at hp hq ⊢
  have hconv := convexOn_sawtooth.2 (mem_univ (p 0)) (mem_univ (q 0)) ha hb hab
  have h_btwn : ∀ u v lo hi : ℝ, lo < u → u < hi → lo < v → v < hi →
      lo < a * u + b * v ∧ a * u + b * v < hi := by
    intro u v lo hi hu1 hu2 hv1 hv2
    have hlow : a * lo + b * lo < a * u + b * v := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hv1
      · rcases eq_or_lt_of_le hb with rfl | hb'
        · simp at hab; subst hab; simpa using hu1
        · exact add_lt_add (mul_lt_mul_of_pos_left hu1 ha') (mul_lt_mul_of_pos_left hv1 hb')
    have hhigh : a * u + b * v < a * hi + b * hi := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hv2
      · rcases eq_or_lt_of_le hb with rfl | hb'
        · simp at hab; subst hab; simpa using hu2
        · exact add_lt_add (mul_lt_mul_of_pos_left hu2 ha') (mul_lt_mul_of_pos_left hv2 hb')
    constructor
    · calc lo = a * lo + b * lo := by rw [← add_mul, hab, one_mul]
        _ < a * u + b * v := hlow
    · calc a * u + b * v < a * hi + b * hi := hhigh
        _ = hi := by rw [← add_mul, hab, one_mul]
  have hx := h_btwn (p 0) (q 0) (-1) 1 hp.1 hp.2.1 hq.1 hq.2.1
  have hy := h_btwn (p 1) (q 1) (-10) 10 (by have hs := sawtooth_nonneg_le_one (p 0) ⟨hp.1.le, hp.2.1.le⟩; linarith [hp.2.2.1, hs.1]) hp.2.2.2
    (by have hs := sawtooth_nonneg_le_one (q 0) ⟨hq.1.le, hq.2.1.le⟩; linarith [hq.2.2.1, hs.1]) hq.2.2.2
  refine ⟨hx.1, hx.2, ?_, hy.2⟩
  · change sawtooth (a * p 0 + b * q 0) < a * p 1 + b * q 1
    have hlt : a * sawtooth (p 0) + b * sawtooth (q 0) < a * p 1 + b * q 1 := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hq.2.2.1
      · rcases eq_or_lt_of_le hb with rfl | hb'
        · simp at hab; subst hab; simpa using hp.2.2.1
        · exact add_lt_add (mul_lt_mul_of_pos_left hp.2.2.1 ha') (mul_lt_mul_of_pos_left hq.2.2.1 hb')
    exact hconv.trans_lt (by simpa [smul_eq_mul] using hlt)

private lemma mem_frontier_U {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ![x, sawtooth x] ∈ frontier U := by
  rw [frontier, mem_sdiff]
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min (ε / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hε) one_pos
    refine ⟨![x, sawtooth x + δ], ?_, ?_⟩
    · simp only [U, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs := sawtooth_nonneg_le_one x ⟨hx.1.le, hx.2.le⟩
      exact ⟨hx.1, hx.2, by linarith, by linarith [min_le_right (ε / 2) 1, hs.2]⟩
    · rw [dist_pi_lt_iff hε]
      intro i; fin_cases i
      · simp [hε]
      · simp [abs_of_pos hδ]
        linarith [min_le_left (ε / 2) 1]
  · intro hmem
    have hsub := interior_subset hmem
    simp only [U, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hsub
    exact lt_irrefl _ hsub.2.2.1

end OMA.P_mo_169237

open OMA.P_mo_169237 in
theorem OMA.solution : type_of% @OMA.S_mo_169237.main := by
  classical
  intro hall
  obtain ⟨M, hM, hcov⟩ := hall 2 U isOpen_U isBounded_U convex_U
  let ι : ℝ → (Fin 2 → ℝ) := fun x => ![x, sawtooth x]
  have hι : Continuous ι :=
    continuous_pi fun i => by fin_cases i <;> [exact continuous_id; exact continuous_sawtooth]
  let F : ℕ × ℚ × ℚ → Set ℝ := fun t =>
    if ∃ (V : Set (Fin 2 → ℝ)) (g : (Fin 2 → ℝ) → ℝ),
      IsOpen V ∧ ContDiffOn ℝ 1 g V ∧ (∀ z ∈ V, z ∈ M t.1 ↔ g z = 0) ∧
      ∀ x ∈ Icc (t.2.1 : ℝ) t.2.2, ι x ∈ V
    then {x ∈ Icc (t.2.1 : ℝ) t.2.2 | ι x ∈ M t.1}
    else ∅
  have hF_closed : ∀ t : ℕ × ℚ × ℚ, IsClosed (F t) := by
    rintro ⟨i, a, b⟩
    dsimp only [F]
    split_ifs with h
    · obtain ⟨V, g, _hV, hg, hMg, hsub⟩ := h
      have heq : {x ∈ Icc (a : ℝ) b | ι x ∈ M i} =
          Icc (a : ℝ) b ∩ {x ∈ Icc (a : ℝ) b | g (ι x) = 0} := by
        ext x
        simp only [mem_ofPred_eq, mem_inter_iff]
        constructor
        · rintro ⟨hx, hxM⟩
          exact ⟨hx, hx, (hMg (ι x) (hsub x hx)).mp hxM⟩
        · rintro ⟨hx, _, hxg⟩
          exact ⟨hx, (hMg (ι x) (hsub x hx)).mpr hxg⟩
      rw [heq]
      have hcont : ContinuousOn (fun x => g (ι x)) (Icc (a : ℝ) b) :=
        hg.continuousOn.comp hι.continuousOn (fun x hx => hsub x hx)
      exact isClosed_Icc.inter (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    · exact isClosed_empty
  let piece : Option (Option (ℕ × ℚ × ℚ)) → Set ℝ
    | none => Iic (-1)
    | some none => Ici 1
    | some (some t) => F t
  have hpiece_closed : ∀ s, IsClosed (piece s) := by
    rintro (_ | _ | t)
    · exact isClosed_Iic
    · exact isClosed_Ici
    · exact hF_closed t
  have hpiece_univ : (⋃ s, piece s) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx1 : x ≤ -1
    · exact ⟨none, hx1⟩
    · by_cases hx2 : 1 ≤ x
      · exact ⟨some none, hx2⟩
      · have hxIoo : x ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_not_ge hx1, lt_of_not_ge hx2⟩
        have hfr : ι x ∈ frontier U := mem_frontier_U hxIoo
        obtain ⟨i, hiM⟩ := mem_iUnion.mp (hcov hfr)
        obtain ⟨V, g, hV, hsub, hg, _hder, hMg⟩ := hM i (ι x) hiM
        have hopen : IsOpen (ι ⁻¹' V) := hV.preimage hι
        obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hopen x hsub
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - r < x by linarith)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x < x + r by linarith)
        refine ⟨some (some (i, a, b)), ?_⟩
        have hIcc : ∀ y ∈ Icc (a : ℝ) b, ι y ∈ V := by
          intro y hy
          apply hrsub
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hy.1, hy.2]
        change x ∈ F (i, a, b)
        dsimp only [F]
        rw [if_pos ⟨V, g, hV, hg, hMg, hIcc⟩]
        exact ⟨⟨ha2.le, hb1.le⟩, hiM⟩
  have hdense := dense_iUnion_interior_of_closed hpiece_closed hpiece_univ
  obtain ⟨x1, hx1_Ioo, hx1_int⟩ := hdense.inter_open_nonempty (Ioo (-1) 1) isOpen_Ioo ⟨0, by norm_num, by norm_num⟩
  obtain ⟨s, hs⟩ := mem_iUnion.mp hx1_int
  rcases s with _ | _ | ⟨i, a, b⟩
  · have hx1_le : x1 ∈ piece none := interior_subset hs
    change x1 ≤ -1 at hx1_le
    linarith [hx1_Ioo.1]
  · have hx1_ge : x1 ∈ piece (some none) := interior_subset hs
    change 1 ≤ x1 at hx1_ge
    linarith [hx1_Ioo.2]
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x1 hs
    obtain ⟨m, hm⟩ := exists_ratSeq_mem_Ioo (show x1 - ε < x1 + ε by linarith)
      (by linarith [hx1_Ioo.1]) (by linarith [hx1_Ioo.2])
    have hm_in : ratSeq m ∈ interior (F (i, a, b)) := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hm_M : ι (ratSeq m) ∈ M i := by
      have hmF : ratSeq m ∈ F (i, a, b) := interior_subset hm_in
      dsimp only [F] at hmF
      split_ifs at hmF with hcond
      · exact hmF.2
      · exact False.elim hmF
    obtain ⟨V, g, hV, hxV, hg, hder, hMg⟩ := hM i (ι (ratSeq m)) hm_M
    have hV_open : IsOpen (ι ⁻¹' V) := hV.preimage hι
    obtain ⟨δ1, hδ1, hball1⟩ := Metric.isOpen_iff.mp hV_open (ratSeq m) hxV
    obtain ⟨δ2, hδ2, hball2⟩ := Metric.isOpen_iff.mp isOpen_interior (ratSeq m) hm_in
    let h := min (δ1 / 2) (δ2 / 2)
    have hh : 0 < h := lt_min (half_pos hδ1) (half_pos hδ2)
    have h_eq : ∀ y, |y - ratSeq m| < min δ1 δ2 → g (ι y) = 0 := by
      intro y hy
      have hyV : ι y ∈ V := hball1 (by simpa [Metric.mem_ball, Real.dist_eq] using hy.trans_le (min_le_left _ _))
      have hyF : y ∈ F (i, a, b) := interior_subset (hball2 (by simpa [Metric.mem_ball, Real.dist_eq] using hy.trans_le (min_le_right _ _)))
      dsimp only [F] at hyF
      split_ifs at hyF with hcond
      · exact (hMg (ι y) hyV).mp hyF.2
      · exact False.elim hyF
    -- Now use differentiability of g at p₀ = ι (ratSeq m)
    let p₀ : Fin 2 → ℝ := ι (ratSeq m)
    let L : (Fin 2 → ℝ) →L[ℝ] ℝ := fderiv ℝ g p₀
    have hL_ne : L ≠ 0 := hder p₀ hxV
    have hg_diff : HasFDerivAt g L p₀ :=
      (hg.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hxV) |>.hasFDerivAt
    have hhas := hg_diff.isLittleO
    rw [Asymptotics.isLittleO_iff] at hhas
    have hL01 : L ![0, 1] = 0 := by
      by_contra h01
      let c := (2 : ℝ)⁻¹ ^ (m + 1) * |L ![0, 1]| / 4
      have hc : 0 < c := by positivity
      obtain ⟨r, hr, hro⟩ := Metric.eventually_nhds_iff.mp (hhas hc)
      let t := min h (min (r / 2) (min (δ1 / 2) (δ2 / 2)))
      have ht : 0 < t := lt_min hh (lt_min (half_pos hr) (lt_min (half_pos hδ1) (half_pos hδ2)))
      have h_norm_plus : ‖ι (ratSeq m + t) - p₀‖ ≤ t := by
        rw [pi_norm_le_iff_of_nonneg ht.le]
        intro j; fin_cases j
        · simp [ι, p₀, Real.norm_eq_abs, abs_of_pos ht]
        · simpa [ι, p₀, Real.norm_eq_abs] using (sawtooth_lipschitz (ratSeq m + t) (ratSeq m)).trans (by
            simp [abs_of_pos ht]; linarith)
      have h_norm_minus : ‖ι (ratSeq m - t) - p₀‖ ≤ t := by
        rw [pi_norm_le_iff_of_nonneg ht.le]
        intro j; fin_cases j
        · simp [ι, p₀, Real.norm_eq_abs, abs_of_pos ht]
        · simpa [ι, p₀, Real.norm_eq_abs] using (sawtooth_lipschitz (ratSeq m - t) (ratSeq m)).trans (by
            simp [abs_of_pos ht]; linarith)
      have h1_ball : dist (ι (ratSeq m + t)) p₀ < r := by
        rw [dist_eq_norm]
        exact h_norm_plus.trans_lt ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr)))
      have h2_ball : dist (ι (ratSeq m - t)) p₀ < r := by
        rw [dist_eq_norm]
        exact h_norm_minus.trans_lt ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr)))
      have ht1 : t < δ1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ1)))
      have ht2 : t < δ2 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ2)))
      have hp_zero : g (ι (ratSeq m + t)) = 0 := h_eq (ratSeq m + t) (by
        simp [abs_of_pos ht, ht1, ht2])
      have hm_zero : g (ι (ratSeq m - t)) = 0 := h_eq (ratSeq m - t) (by
        simp [abs_of_pos ht, ht1, ht2])
      have hp0_zero : g p₀ = 0 := (hMg p₀ hxV).mp hm_M
      have ho1 := hro h1_ball
      have ho2 := hro h2_ball
      rw [hp_zero, hp0_zero, sub_zero, zero_sub, norm_neg] at ho1
      rw [hm_zero, hp0_zero, sub_zero, zero_sub, norm_neg] at ho2
      have hsum_L : L (ι (ratSeq m + t) - p₀) + L (ι (ratSeq m - t) - p₀) =
          (sawtooth (ratSeq m + t) + sawtooth (ratSeq m - t) - 2 * sawtooth (ratSeq m)) * L ![0, 1] := by
        have hvec : (ι (ratSeq m + t) - p₀) + (ι (ratSeq m - t) - p₀) =
            (sawtooth (ratSeq m + t) + sawtooth (ratSeq m - t) - 2 * sawtooth (ratSeq m)) • ![0, 1] := by
          ext j; fin_cases j <;> simp [ι, p₀] <;> ring
        rw [← L.map_add, hvec, L.map_smul, smul_eq_mul]
      have hnorm_sum : ‖L (ι (ratSeq m + t) - p₀) + L (ι (ratSeq m - t) - p₀)‖ ≤ 2 * c * t := by
        calc ‖L (ι (ratSeq m + t) - p₀) + L (ι (ratSeq m - t) - p₀)‖
            ≤ ‖L (ι (ratSeq m + t) - p₀)‖ + ‖L (ι (ratSeq m - t) - p₀)‖ := norm_add_le _ _
          _ ≤ c * ‖ι (ratSeq m + t) - p₀‖ + c * ‖ι (ratSeq m - t) - p₀‖ := add_le_add ho1 ho2
          _ ≤ c * t + c * t := add_le_add (mul_le_mul_of_nonneg_left h_norm_plus hc.le)
              (mul_le_mul_of_nonneg_left h_norm_minus hc.le)
          _ = 2 * c * t := by ring
      rw [hsum_L, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm_sum
      have hcorn := sawtooth_corner m ht
      have hpos_corn : 0 ≤ sawtooth (ratSeq m + t) + sawtooth (ratSeq m - t) - 2 * sawtooth (ratSeq m) :=
        (mul_nonneg (by positivity) ht.le).trans hcorn
      rw [abs_of_nonneg hpos_corn] at hnorm_sum
      have hlower : (2 : ℝ)⁻¹ ^ (m + 1) * t * |L ![0, 1]| ≤
          (sawtooth (ratSeq m + t) + sawtooth (ratSeq m - t) - 2 * sawtooth (ratSeq m)) * |L ![0, 1]| :=
        mul_le_mul_of_nonneg_right hcorn (abs_nonneg _)
      have h2c : 2 * c * t = (2 : ℝ)⁻¹ ^ (m + 1) * t * |L ![0, 1]| / 2 := by
        dsimp [c]; ring
      have hprod_pos : 0 < (2 : ℝ)⁻¹ ^ (m + 1) * t * |L ![0, 1]| := by
        have : 0 < |L ![0, 1]| := abs_pos.mpr h01
        positivity
      linarith
    have hL10 : L ![1, 0] = 0 := by
      by_contra h10
      let c := |L ![1, 0]| / 2
      have hc : 0 < c := by positivity
      obtain ⟨r, hr, hro⟩ := Metric.eventually_nhds_iff.mp (hhas hc)
      let t := min h (min (r / 2) (min (δ1 / 2) (δ2 / 2)))
      have ht : 0 < t := lt_min hh (lt_min (half_pos hr) (lt_min (half_pos hδ1) (half_pos hδ2)))
      have h_norm_plus : ‖ι (ratSeq m + t) - p₀‖ ≤ t := by
        rw [pi_norm_le_iff_of_nonneg ht.le]
        intro j; fin_cases j
        · simp [ι, p₀, Real.norm_eq_abs, abs_of_pos ht]
        · simpa [ι, p₀, Real.norm_eq_abs] using (sawtooth_lipschitz (ratSeq m + t) (ratSeq m)).trans (by
            simp [abs_of_pos ht]; linarith)
      have h1_ball : dist (ι (ratSeq m + t)) p₀ < r := by
        rw [dist_eq_norm]
        exact h_norm_plus.trans_lt ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr)))
      have ht1 : t < δ1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ1)))
      have ht2 : t < δ2 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ2)))
      have hp_zero : g (ι (ratSeq m + t)) = 0 := h_eq (ratSeq m + t) (by
        simp [abs_of_pos ht, ht1, ht2])
      have hp0_zero : g p₀ = 0 := (hMg p₀ hxV).mp hm_M
      have ho1 := hro h1_ball
      rw [hp_zero, hp0_zero, sub_zero, zero_sub, norm_neg] at ho1
      have hvec : ι (ratSeq m + t) - p₀ = t • ![1, 0] + (sawtooth (ratSeq m + t) - sawtooth (ratSeq m)) • ![0, 1] := by
        ext j; fin_cases j <;> simp [ι, p₀]
      nth_rw 1 [hvec] at ho1
      rw [L.map_add, L.map_smul, L.map_smul, hL01, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at ho1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht] at ho1
      have hle : t * |L ![1, 0]| ≤ c * t := ho1.trans (mul_le_mul_of_nonneg_left h_norm_plus hc.le)
      have : 0 < t * |L ![1, 0]| := mul_pos ht (abs_pos.mpr h10)
      dsimp [c] at hle
      linarith
    apply hL_ne
    ext w
    have hw : w = w 0 • ![1, 0] + w 1 • ![0, 1] := by
      ext j; fin_cases j <;> simp
    rw [hw, L.map_add, L.map_smul, L.map_smul, hL10, hL01]
    simp
