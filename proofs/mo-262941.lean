import OMAStatements.S_mo_262941

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace OMA.P_mo_262941

open OMA.S_mo_262941

/-! ### 1. Side lengths, 1D Cantor intervals, and 2D Cantor squares -/

/-- Side length at level `j`: `s j = 1 / ((j + 1) * 4^j)`. -/
noncomputable def s (j : ℕ) : ℝ :=
  1 / (((j : ℝ) + 1) * (4 : ℝ) ^ j)

lemma s_pos (j : ℕ) : 0 < s j := by
  unfold s; positivity

lemma s_zero : s 0 = 1 := by
  simp [s]

lemma s_succ_lt (j : ℕ) : 4 * s (j + 1) < s j := by
  unfold s
  have h1 : (0 : ℝ) < ((j : ℝ) + 1) * (4 : ℝ) ^ j := by positivity
  have h2 : (0 : ℝ) < ((j : ℝ) + 2) * (4 : ℝ) ^ (j + 1) := by positivity
  rw [show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]
  rw [mul_one_div, div_lt_div_iff₀ h2 h1]
  have h4 : (4 : ℝ) ^ (j + 1) = 4 * (4 : ℝ) ^ j := by ring
  rw [h4]
  nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) j]

lemma s_antitone : Antitone s := by
  refine antitone_nat_of_succ_le fun j => ?_
  linarith [s_succ_lt j, s_pos (j + 1)]

lemma s_le_pow (j : ℕ) : s j ≤ (1 / 4 : ℝ) ^ j := by
  unfold s
  rw [one_div_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) j]

lemma s_tendsto_zero : Tendsto s atTop (𝓝 0) := by
  refine squeeze_zero (fun j => (s_pos j).le) s_le_pow ?_
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Step offset for bit `b` at level `j`: `s j / 8` for `false`, `5 * s j / 8` for `true`. -/
noncomputable def stepOffset (j : ℕ) (b : Bool) : ℝ :=
  if b then 5 / 8 * s j else 1 / 8 * s j

lemma stepOffset_nonneg (j : ℕ) (b : Bool) : 0 ≤ stepOffset j b := by
  cases b <;> simp [stepOffset] <;> linarith [s_pos j]

lemma stepOffset_le (j : ℕ) (b : Bool) : stepOffset j b ≤ 5 / 8 * s j := by
  cases b
  · simp [stepOffset]; linarith [s_pos j]
  · simp [stepOffset]

/-- Left endpoint of the level-`j` Cantor interval indexed by `u : Fin j → Bool`. -/
noncomputable def leftEnd (j : ℕ) (u : Fin j → Bool) : ℝ :=
  ∑ i : Fin j, stepOffset i.1 (u i)

lemma leftEnd_snoc {j : ℕ} (u : Fin j → Bool) (b : Bool) :
    leftEnd (j + 1) (Fin.snoc u b) = leftEnd j u + stepOffset j b := by
  unfold leftEnd
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Level-`j` 1D Cantor interval. -/
def cInterval (j : ℕ) (u : Fin j → Bool) : Set ℝ :=
  Icc (leftEnd j u) (leftEnd j u + s j)

lemma cInterval_snoc_subset {j : ℕ} (u : Fin j → Bool) (b : Bool) :
    cInterval (j + 1) (Fin.snoc u b) ⊆ cInterval j u := by
  intro x hx
  simp only [cInterval, mem_Icc, leftEnd_snoc] at hx ⊢
  have hs := s_succ_lt j
  cases b <;> simp only [stepOffset, Bool.false_eq_true, ↓reduceIte] at hx <;> constructor <;>
    linarith [s_pos j, s_pos (j + 1)]

/-- Restrict a level-`j` bit vector to level `k ≤ j`. -/
def takeBits {j : ℕ} (k : ℕ) (hk : k ≤ j) (u : Fin j → Bool) : Fin k → Bool :=
  fun i => u ⟨i.1, lt_of_lt_of_le i.2 hk⟩

lemma cInterval_subset_takeBits {k j : ℕ} (hk : k ≤ j) (u : Fin j → Bool) :
    cInterval j u ⊆ cInterval k (takeBits k hk u) := by
  induction j with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    intro x hx; exact hx
  | succ j ih =>
    rcases hk.eq_or_lt with rfl | hlt
    · intro x hx; exact hx
    · have hk' : k ≤ j := Nat.lt_succ_iff.mp hlt
      have h1 : cInterval (j + 1) u ⊆ cInterval j (Fin.init u) := by
        have := cInterval_snoc_subset (Fin.init u) (u (Fin.last j))
        rwa [Fin.snoc_init_self] at this
      have htake : takeBits k hk' (Fin.init u) = takeBits k hk u := by
        ext i; rfl
      exact h1.trans (htake ▸ ih hk' (Fin.init u))

lemma cInterval_disjoint {j : ℕ} {u v : Fin j → Bool} (huv : u ≠ v) :
    Disjoint (cInterval j u) (cInterval j v) := by
  induction j with
  | zero =>
    exact (huv (Subsingleton.elim u v)).elim
  | succ j ih =>
    by_cases hinit : Fin.init u = Fin.init v
    · have hlast : u (Fin.last j) ≠ v (Fin.last j) := by
        intro hEq
        apply huv
        rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, hinit, hEq]
      rw [← Fin.snoc_init_self u, ← Fin.snoc_init_self v, hinit]
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [cInterval, mem_Icc, leftEnd_snoc] at hx1 hx2
      have hs := s_succ_lt j
      rcases h1 : u (Fin.last j) <;> rcases h2 : v (Fin.last j)
      · exact hlast (h1.trans h2.symm)
      · simp only [h1, h2, stepOffset, Bool.false_eq_true, ↓reduceIte] at hx1 hx2; linarith
      · simp only [h1, h2, stepOffset, Bool.false_eq_true, ↓reduceIte] at hx1 hx2; linarith
      · exact hlast (h1.trans h2.symm)
    · have hdisj := ih hinit
      have hu : cInterval (j + 1) u ⊆ cInterval j (Fin.init u) := by
        have := cInterval_snoc_subset (Fin.init u) (u (Fin.last j))
        rwa [Fin.snoc_init_self] at this
      have hv : cInterval (j + 1) v ⊆ cInterval j (Fin.init v) := by
        have := cInterval_snoc_subset (Fin.init v) (v (Fin.last j))
        rwa [Fin.snoc_init_self] at this
      exact hdisj.mono hu hv

/-- 1D Cantor set `C`. -/
def cantor1D : Set ℝ :=
  ⋂ j : ℕ, ⋃ u : Fin j → Bool, cInterval j u

/-- Level-`j` 2D Cantor square in `EuclideanSpace ℝ (Fin 2)`. -/
def cSquare (j : ℕ) (w : (Fin j → Bool) × (Fin j → Bool)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ cInterval j w.1 ∧ p 1 ∈ cInterval j w.2}

/-- 2D Cantor set `E = C × C` in `EuclideanSpace ℝ (Fin 2)`. -/
def cantorE : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ cantor1D ∧ p 1 ∈ cantor1D}

lemma cantorE_subset_iUnion (j : ℕ) :
    cantorE ⊆ ⋃ w : (Fin j → Bool) × (Fin j → Bool), cSquare j w := by
  intro p hp
  have h0 := mem_iInter.mp hp.1 j
  have h1 := mem_iInter.mp hp.2 j
  rcases mem_iUnion.mp h0 with ⟨u, hu⟩
  rcases mem_iUnion.mp h1 with ⟨v, hv⟩
  exact mem_iUnion.mpr ⟨(u, v), hu, hv⟩

lemma isClosed_cantor1D : IsClosed cantor1D :=
  isClosed_iInter fun _ => isClosed_iUnion_of_finite fun _ => isClosed_Icc

lemma isClosed_cantorE : IsClosed cantorE :=
  (isClosed_cantor1D.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isClosed_cantor1D.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

lemma measurableSet_cantorE : MeasurableSet cantorE :=
  isClosed_cantorE.measurableSet

/-- Every level-`j` 1D interval meets `cantor1D`. -/
lemma exists_mem_cantor1D_inter (j : ℕ) (u : Fin j → Bool) :
    ∃ x ∈ cantor1D, x ∈ cInterval j u := by
  let ext : ℕ → Bool := fun i => if h : i < j then u ⟨i, h⟩ else false
  let f : ℕ → ℝ := fun i => stepOffset i (ext i)
  have hf_nonneg : ∀ i, 0 ≤ f i := fun i => stepOffset_nonneg i (ext i)
  have hf_le : ∀ i, f i ≤ (1 / 4 : ℝ) ^ i := fun i => by
    have := stepOffset_le i (ext i)
    have := s_le_pow i
    linarith [s_pos i]
  have hsum : Summable f :=
    Summable.of_nonneg_of_le hf_nonneg hf_le
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hmem : ∀ n : ℕ, (∑' i, f i) ∈ cInterval n (fun i : Fin n => ext i.1) := by
    intro n
    have hsplit := (hsum.sum_add_tsum_nat_add n).symm
    have hpref : ∑ i ∈ Finset.range n, f i = leftEnd n (fun i : Fin n => ext i.1) := by
      unfold leftEnd
      rw [← Fin.sum_univ_eq_sum_range f n]
    have htail_nonneg : 0 ≤ ∑' m, f (m + n) :=
      tsum_nonneg fun m => hf_nonneg (m + n)
    have htail_le : ∑' m, f (m + n) ≤ s n := by
      have hstep : ∀ m : ℕ, s (m + n) ≤ (1 / 4 : ℝ) ^ m * s n := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 : s (m + 1 + n) ≤ (1 / 4 : ℝ) * s (m + n) := by
            rw [show m + 1 + n = (m + n) + 1 by omega]
            linarith [s_succ_lt (m + n)]
          calc s (m + 1 + n) ≤ (1 / 4 : ℝ) * s (m + n) := h1
            _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ m * s n) := by nlinarith
            _ = (1 / 4 : ℝ) ^ (m + 1) * s n := by ring
      have hgeom : Summable (fun m : ℕ => (5 / 8 * s n) * (1 / 4 : ℝ) ^ m) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hle := (hsum.comp_injective (add_left_injective n)).tsum_le_tsum
        (fun m => by
          calc f (m + n) ≤ 5 / 8 * s (m + n) := stepOffset_le _ _
            _ ≤ 5 / 8 * ((1 / 4 : ℝ) ^ m * s n) := by nlinarith [hstep m]
            _ = (5 / 8 * s n) * (1 / 4 : ℝ) ^ m := by ring) hgeom
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
      change (∑' m, f (m + n)) ≤ _ at hle
      linarith [s_pos n]
    simp only [cInterval, mem_Icc, hsplit, hpref]
    exact ⟨by linarith, by linarith⟩
  refine ⟨∑' i, f i, mem_iInter.mpr fun n => mem_iUnion.mpr ⟨_, hmem n⟩, ?_⟩
  have hext : (fun i : Fin j => ext i.1) = u := by ext i; simp [ext, i.2]
  exact hext ▸ hmem j

lemma exists_mem_cantorE_inter (j : ℕ) (w : (Fin j → Bool) × (Fin j → Bool)) :
    ∃ p ∈ cantorE, p ∈ cSquare j w := by
  obtain ⟨x, hxC, hxI⟩ := exists_mem_cantor1D_inter j w.1
  obtain ⟨y, hyC, hyI⟩ := exists_mem_cantor1D_inter j w.2
  refine ⟨WithLp.toLp 2 ![x, y], ⟨hxC, hyC⟩, hxI, hyI⟩

/-! ### 2. Diameter and Hausdorff measure bounds -/

lemma dist_fin2_le (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ≤ |p 0 - q 0| + |p 1 - q 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [Real.dist_eq]
  have h0 : (p 0 - q 0) ^ 2 = |p 0 - q 0| ^ 2 := (sq_abs _).symm
  have h1 : (p 1 - q 1) ^ 2 = |p 1 - q 1| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg (p 0 - q 0), abs_nonneg (p 1 - q 1)]

lemma ediam_cSquare_le (j : ℕ) (w : (Fin j → Bool) × (Fin j → Bool)) :
    Metric.ediam (cSquare j w) ≤ ENNReal.ofReal (2 * s j) := by
  refine Metric.ediam_le_of_forall_dist_le fun p hp q hq => ?_
  have h0 : |p 0 - q 0| ≤ s j := by
    rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  have h1 : |p 1 - q 1| ≤ s j := by
    rw [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
  linarith [dist_fin2_le p q]

lemma ediam_prodSet_le {m n : ℕ} (A : Set (EuclideanSpace ℝ (Fin m)))
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    Metric.ediam (prodSet A B) ≤ Metric.ediam A + Metric.ediam B := by
  rw [Metric.ediam_le_iff]
  intro z₁ hz₁ z₂ hz₂
  let x₁ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => z₁ (Fin.castAdd n i)
  let x₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => z₂ (Fin.castAdd n i)
  let y₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j => z₁ (Fin.natAdd m j)
  let y₂ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j => z₂ (Fin.natAdd m j)
  have hdist : dist z₁ z₂ ≤ dist x₁ x₂ + dist y₁ y₂ := by
    rw [EuclideanSpace.dist_eq]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [Fin.sum_univ_add]
    have hsq1 : ∑ i : Fin m, dist (z₁ (Fin.castAdd n i)) (z₂ (Fin.castAdd n i)) ^ 2 =
        dist x₁ x₂ ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hsq2 : ∑ j : Fin n, dist (z₁ (Fin.natAdd m j)) (z₂ (Fin.natAdd m j)) ^ 2 =
        dist y₁ y₂ ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hsq1, hsq2]
    nlinarith [dist_nonneg (x := x₁) (y := x₂), dist_nonneg (x := y₁) (y := y₂)]
  calc edist z₁ z₂ = ENNReal.ofReal (dist z₁ z₂) := edist_dist z₁ z₂
    _ ≤ ENNReal.ofReal (dist x₁ x₂ + dist y₁ y₂) := ENNReal.ofReal_le_ofReal hdist
    _ = edist x₁ x₂ + edist y₁ y₂ := by
      rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, edist_dist, edist_dist]
    _ ≤ Metric.ediam A + Metric.ediam B :=
      add_le_add (Metric.edist_le_ediam_of_mem hz₁.1 hz₂.1)
        (Metric.edist_le_ediam_of_mem hz₁.2 hz₂.2)

lemma hausdorff_rectifiable_of_zero {m : ℕ} (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin m)))
    (h0 : μH[(d : ℝ)] S = 0) : IsHausdorffRectifiable d S := by
  refine ⟨⟨∅, ⟨fun _ => ∅, fun _ => ⟨∅, 0, fun _ => 0, Bornology.isBounded_empty,
    lipschitzOnWith_empty _ _, by simp⟩, by simp⟩, ?_⟩, by simp [h0]⟩
  simp [h0]

lemma hausdorff_cantorE_zero : μH[(1 : ℝ)] cantorE = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hr : Tendsto (fun j : ℕ => ENNReal.ofReal (2 * s j)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (by simpa using s_tendsto_zero.const_mul 2)
  have hle := Measure.hausdorffMeasure_le_liminf_sum (1 : ℝ) cantorE
    (fun j => ENNReal.ofReal (2 * s j)) hr (fun j w => cSquare j w)
    (Eventually.of_forall fun j w => ediam_cSquare_le j w)
    (Eventually.of_forall fun j => cantorE_subset_iUnion j)
  refine hle.trans ?_
  have hbound : ∀ j : ℕ,
      (∑ w : (Fin j → Bool) × (Fin j → Bool), Metric.ediam (cSquare j w) ^ (1 : ℝ)) ≤
        ENNReal.ofReal (2 / ((j : ℝ) + 1)) := by
    intro j
    calc ∑ w : (Fin j → Bool) × (Fin j → Bool), Metric.ediam (cSquare j w) ^ (1 : ℝ)
        ≤ ∑ _w : (Fin j → Bool) × (Fin j → Bool), ENNReal.ofReal (2 * s j) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [ENNReal.rpow_one]
          exact ediam_cSquare_le j w
      _ = (4 ^ j : ℕ) * ENNReal.ofReal (2 * s j) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
          rw [show (2 ^ j * 2 ^ j : ℕ) = 4 ^ j by rw [← mul_pow]; norm_num]
      _ = ENNReal.ofReal (2 / ((j : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          unfold s
          push_cast
          field_simp
  have htend : Tendsto (fun j : ℕ => ENNReal.ofReal (2 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact (Filter.liminf_le_liminf (Eventually.of_forall hbound)).trans (by rw [htend.liminf_eq])

lemma hausdorff_prod_cantorE_zero {l n : ℕ} (hl : 1 ≤ l)
    (F : Set (EuclideanSpace ℝ (Fin n))) (hF : μH[(l : ℝ)] F < ⊤) :
    μH[((1 + l : ℕ) : ℝ)] (prodSet cantorE F) = 0 := by
  rw [← nonpos_iff_eq_zero]
  obtain ⟨M, hMpos, hFM⟩ : ∃ M : ℝ, 0 < M ∧ μH[(l : ℝ)] F < ENNReal.ofReal M := by
    set r : ℝ := (μH[(l : ℝ)] F).toReal
    refine ⟨r + 1, by positivity, ?_⟩
    have hr : μH[(l : ℝ)] F = ENNReal.ofReal r := (ENNReal.ofReal_toReal hF.ne).symm
    rw [hr]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hcover : ∀ m : ℕ, ∃ t : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      F ⊆ ⋃ i, t i ∧ (∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal (s m)) ∧
      (∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (l : ℝ)) ≤ ENNReal.ofReal M := by
    intro m
    have hlt : (⨅ (t : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : F ⊆ ⋃ i, t i)
        (_ : ∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal (s m)),
        ∑' i, ⨆ _ : (t i).Nonempty, Metric.ediam (t i) ^ (l : ℝ)) < ENNReal.ofReal M := by
      refine lt_of_le_of_lt ?_ hFM
      rw [Measure.hausdorffMeasure_apply]
      exact le_iSup₂_of_le (ENNReal.ofReal (s m)) (ENNReal.ofReal_pos.mpr (s_pos m)) le_rfl
    rcases iInf_lt_iff.mp hlt with ⟨t, ht⟩
    rcases iInf_lt_iff.mp ht with ⟨hsub, ht⟩
    rcases iInf_lt_iff.mp ht with ⟨hdiam, hsum⟩
    exact ⟨t, hsub, hdiam, hsum.le⟩
  choose t ht_sub ht_diam ht_sum using hcover
  have hex_lvl : ∀ (d : ℝ), 0 < d → ∃ j : ℕ, s (j + 1) < d := fun d hd => by
    have h := (s_tendsto_zero.eventually (gt_mem_nhds hd)).exists
    rcases h with ⟨j, hj⟩
    exact ⟨j, lt_of_le_of_lt (s_antitone (Nat.le_succ j)) hj⟩
  let lvl (m i : ℕ) : ℕ :=
    if h : 0 < (Metric.ediam (t m i)).toReal then
      Nat.find (hex_lvl (Metric.ediam (t m i)).toReal h) + 1
    else
      m + i + 1
  let cov (m : ℕ) (p : Σ i : ℕ, (Fin (lvl m i) → Bool) × (Fin (lvl m i) → Bool)) :
      Set (EuclideanSpace ℝ (Fin (2 + n))) :=
    prodSet (cSquare (lvl m p.1) p.2) (t m p.1)
  have hcov_diam : ∀ m p, Metric.ediam (cov m p) ≤ ENNReal.ofReal (3 * s m) := by
    intro m ⟨i, w⟩
    refine (ediam_prodSet_le _ _).trans ?_
    have h1 := ediam_cSquare_le (lvl m i) w
    have h2 := ht_diam m i
    have hsl : s (lvl m i) ≤ s m := by
      refine s_antitone ?_
      dsimp only [lvl]
      split_ifs with hpos
      · by_contra hlt
        push Not at hlt
        have hlt' : Nat.find (hex_lvl _ hpos) + 1 ≤ m := by omega
        have hfind := Nat.find_spec (hex_lvl _ hpos)
        have hdm : (Metric.ediam (t m i)).toReal ≤ s m := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam m i)
          rwa [ENNReal.toReal_ofReal (s_pos m).le] at this
        have := s_antitone hlt'
        linarith
      · omega
    calc Metric.ediam (cSquare (lvl m i) w) + Metric.ediam (t m i)
        ≤ ENNReal.ofReal (2 * s (lvl m i)) + ENNReal.ofReal (s m) := add_le_add h1 h2
      _ ≤ ENNReal.ofReal (2 * s m) + ENNReal.ofReal (s m) :=
        add_le_add (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl
      _ = ENNReal.ofReal (3 * s m) := by
        rw [← ENNReal.ofReal_add (by linarith [s_pos m]) (s_pos m).le]; ring_nf
  have hcov_sub : ∀ m, prodSet cantorE F ⊆ ⋃ p, cov m p := by
    intro m z hz
    rcases mem_iUnion.mp (ht_sub m hz.2) with ⟨i, hi⟩
    rcases mem_iUnion.mp (cantorE_subset_iUnion (lvl m i) hz.1) with ⟨w, hw⟩
    exact mem_iUnion.mpr ⟨⟨i, w⟩, hw, hi⟩
  have hr : Tendsto (fun m : ℕ => ENNReal.ofReal (3 * s m)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (by simpa using s_tendsto_zero.const_mul 3)
  have hle := Measure.hausdorffMeasure_le_liminf_tsum ((1 + l : ℕ) : ℝ) (prodSet cantorE F)
    (fun m => ENNReal.ofReal (3 * s m)) hr cov
    (Eventually.of_forall hcov_diam) (Eventually.of_forall hcov_sub)
  refine hle.trans ?_
  let C : ℝ := 4 * (3 : ℝ) ^ (1 + l)
  have hterm : ∀ m : ℕ,
      (∑' p, Metric.ediam (cov m p) ^ ((1 + l : ℕ) : ℝ)) ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ m * (4 / 3) + C / ((m : ℝ) + 1) * M) := by
    intro m
    rw [ENNReal.tsum_sigma']
    have hinner : ∀ i : ℕ,
        (∑' w : (Fin (lvl m i) → Bool) × (Fin (lvl m i) → Bool),
            Metric.ediam (cov m ⟨i, w⟩) ^ ((1 + l : ℕ) : ℝ)) ≤
          ENNReal.ofReal ((1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) ^ i) +
            ENNReal.ofReal (C / ((m : ℝ) + 1)) *
              (⨆ _ : (t m i).Nonempty, Metric.ediam (t m i) ^ (l : ℝ)) := by
      intro i
      rw [tsum_fintype]
      have hcard : (Fintype.card ((Fin (lvl m i) → Bool) × (Fin (lvl m i) → Bool)) : ℝ≥0∞) =
          ENNReal.ofReal ((4 : ℝ) ^ (lvl m i)) := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [show (2 ^ lvl m i * 2 ^ lvl m i : ℕ) = 4 ^ lvl m i by rw [← mul_pow]; norm_num]
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      by_cases hpos : 0 < (Metric.ediam (t m i)).toReal
      · refine le_add_of_nonneg_of_le zero_le ?_
        have hne : (t m i).Nonempty := by
          by_contra hE
          rw [Set.not_nonempty_iff_eq_empty.mp hE, Metric.ediam_empty] at hpos
          simp at hpos
        have hfin : Metric.ediam (t m i) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam m i)
        set d : ℝ := (Metric.ediam (t m i)).toReal
        have hd_eq : Metric.ediam (t m i) = ENNReal.ofReal d := (ENNReal.ofReal_toReal hfin).symm
        set j := Nat.find (hex_lvl d hpos)
        have hlvl : lvl m i = j + 1 := dif_pos hpos
        have hj_spec : s (j + 1) < d := Nat.find_spec (hex_lvl d hpos)
        have hdm : d ≤ s m := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam m i)
          rwa [ENNReal.toReal_ofReal (s_pos m).le] at this
        have hj_ge : m ≤ j := by
          by_contra hlt; push Not at hlt
          have := s_antitone (Nat.succ_le_of_lt hlt)
          linarith
        have hd_le_sj : d ≤ s j := by
          rcases Nat.eq_zero_or_pos j with hj0 | hjpos
          · rw [hj0, s_zero]; linarith [hdm, s_le_pow m, pow_le_one₀ (by norm_num) (show (1 / 4 : ℝ) ≤ 1 by norm_num) (n := m)]
          · have hlt := Nat.find_min (hex_lvl d hpos) (Nat.sub_lt hjpos Nat.one_pos)
            push Not at hlt
            rwa [Nat.sub_add_cancel hjpos] at hlt
        have hdiam_each : ∀ w, Metric.ediam (cov m ⟨i, w⟩) ≤ ENNReal.ofReal (3 * d) := fun w => by
          refine (ediam_prodSet_le _ _).trans ?_
          rw [hd_eq]
          refine (add_le_add (ediam_cSquare_le (lvl m i) w) le_rfl).trans ?_
          rw [hlvl, ← ENNReal.ofReal_add (by linarith [s_pos (j + 1)]) hpos.le]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        calc ∑ w, Metric.ediam (cov m ⟨i, w⟩) ^ ((1 + l : ℕ) : ℝ)
            ≤ ∑ _w, ENNReal.ofReal (3 * d) ^ ((1 + l : ℕ) : ℝ) :=
              Finset.sum_le_sum fun w _ => ENNReal.rpow_le_rpow (hdiam_each w) (by positivity)
          _ = ENNReal.ofReal ((4 : ℝ) ^ (j + 1)) * ENNReal.ofReal ((3 * d) ^ (1 + l)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hlvl,
                ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity)]
          _ = ENNReal.ofReal ((4 : ℝ) ^ (j + 1) * (3 * d) ^ (1 + l)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (C / ((m : ℝ) + 1) * d ^ l) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h4j : (4 : ℝ) ^ (j + 1) * d ≤ 4 / ((m : ℝ) + 1) := by
                have h1 : (4 : ℝ) ^ (j + 1) * s j = 4 / ((j : ℝ) + 1) := by
                  unfold s; field_simp; ring
                have h2 : (4 : ℝ) / ((j : ℝ) + 1) ≤ 4 / ((m : ℝ) + 1) :=
                  div_le_div_of_nonneg_left (by norm_num) (by positivity)
                    (by exact_mod_cast Nat.add_le_add_right hj_ge 1)
                nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) (j + 1)]
              have hpow : (3 * d) ^ (1 + l) = (3 : ℝ) ^ (1 + l) * d * d ^ l := by
                rw [mul_pow, pow_add, pow_one]; ring
              rw [hpow]
              dsimp only [C]
              have hdl : 0 ≤ (3 : ℝ) ^ (1 + l) * d ^ l := by positivity
              calc (4 : ℝ) ^ (j + 1) * ((3 : ℝ) ^ (1 + l) * d * d ^ l)
                  = ((4 : ℝ) ^ (j + 1) * d) * ((3 : ℝ) ^ (1 + l) * d ^ l) := by ring
                _ ≤ (4 / ((m : ℝ) + 1)) * ((3 : ℝ) ^ (1 + l) * d ^ l) :=
                  mul_le_mul_of_nonneg_right h4j hdl
                _ = 4 * (3 : ℝ) ^ (1 + l) / ((m : ℝ) + 1) * d ^ l := by ring
          _ = ENNReal.ofReal (C / ((m : ℝ) + 1)) *
                (⨆ _ : (t m i).Nonempty, Metric.ediam (t m i) ^ (l : ℝ)) := by
              rw [ciSup_pos hne, hd_eq, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hpos.le,
                ENNReal.ofReal_mul (by positivity)]
      · refine le_add_of_le_of_nonneg ?_ zero_le
        have hfin : Metric.ediam (t m i) ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht_diam m i)
        have hzero : Metric.ediam (t m i) = 0 := by
          have hle0 : (Metric.ediam (t m i)).toReal ≤ 0 := not_lt.mp hpos
          have h0 : (Metric.ediam (t m i)).toReal = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
          exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hfin
        have hlvl : lvl m i = m + i + 1 := dif_neg hpos
        have h2s_le_1 : 2 * s (m + i + 1) ≤ 1 := by
          have h1 := s_le_pow (m + i + 1)
          have h2 : (1 / 4 : ℝ) ^ (m + i + 1) ≤ 1 / 4 := by
            rw [pow_succ']
            have : (1 / 4 : ℝ) ^ (m + i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
          linarith
        have hdiam_each : ∀ w, Metric.ediam (cov m ⟨i, w⟩) ≤ ENNReal.ofReal (2 * s (m + i + 1)) :=
          fun w => by
            have hsq := (ediam_cSquare_le (lvl m i) w).trans_eq (by rw [hlvl])
            refine (ediam_prodSet_le _ _).trans ?_
            rw [hzero, add_zero]
            exact hsq
        calc ∑ w, Metric.ediam (cov m ⟨i, w⟩) ^ ((1 + l : ℕ) : ℝ)
            ≤ ∑ _w, ENNReal.ofReal (2 * s (m + i + 1)) ^ ((1 + l : ℕ) : ℝ) :=
              Finset.sum_le_sum fun w _ => ENNReal.rpow_le_rpow (hdiam_each w) (by positivity)
          _ = ENNReal.ofReal ((4 : ℝ) ^ (m + i + 1) * (2 * s (m + i + 1)) ^ (1 + l)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hlvl,
                ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by linarith [s_pos (m + i + 1)]),
                ← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) ^ i) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hpow2 : (2 * s (m + i + 1)) ^ (1 + l) ≤ (2 * s (m + i + 1)) ^ 2 :=
                pow_le_pow_of_le_one (by linarith [s_pos (m + i + 1)]) h2s_le_1 (by omega)
              have hsq : (4 : ℝ) ^ (m + i + 1) * (2 * s (m + i + 1)) ^ 2 ≤
                  (1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) ^ i := by
                have hk : s (m + i + 1) ≤ (1 / 4 : ℝ) ^ (m + i + 1) := s_le_pow _
                have hsq1 : (2 * s (m + i + 1)) ^ 2 ≤ 4 * ((1 / 4 : ℝ) ^ (m + i + 1)) ^ 2 := by
                  nlinarith [s_pos (m + i + 1)]
                calc (4 : ℝ) ^ (m + i + 1) * (2 * s (m + i + 1)) ^ 2
                    ≤ (4 : ℝ) ^ (m + i + 1) * (4 * ((1 / 4 : ℝ) ^ (m + i + 1)) ^ 2) :=
                      mul_le_mul_of_nonneg_left hsq1 (by positivity)
                  _ = (1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) ^ i := by
                      simp only [one_div_pow, pow_add, pow_one]
                      field_simp
              exact (mul_le_mul_of_nonneg_left hpow2 (by positivity)).trans hsq
    calc ∑' i, ∑' w, Metric.ediam (cov m ⟨i, w⟩) ^ ((1 + l : ℕ) : ℝ)
        ≤ ∑' i, (ENNReal.ofReal ((1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) ^ i) +
            ENNReal.ofReal (C / ((m : ℝ) + 1)) *
              (⨆ _ : (t m i).Nonempty, Metric.ediam (t m i) ^ (l : ℝ))) :=
          ENNReal.tsum_le_tsum hinner
      _ = (∑' i, ENNReal.ofReal ((1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) ^ i)) +
            ENNReal.ofReal (C / ((m : ℝ) + 1)) *
              (∑' i, ⨆ _ : (t m i).Nonempty, Metric.ediam (t m i) ^ (l : ℝ)) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ m * (4 / 3)) +
            ENNReal.ofReal (C / ((m : ℝ) + 1)) * ENNReal.ofReal M := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left (ht_sum m) zero_le)
          have hgeom : Summable (fun i : ℕ => (1 / 4 : ℝ) ^ m * (1 / 4 : ℝ) ^ i) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
      _ = ENNReal.ofReal ((1 / 4 : ℝ) ^ m * (4 / 3) + C / ((m : ℝ) + 1) * M) := by
          rw [← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have htend : Tendsto
      (fun m : ℕ => ENNReal.ofReal ((1 / 4 : ℝ) ^ m * (4 / 3) + C / ((m : ℝ) + 1) * M))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun m : ℕ => (1 / 4 : ℝ) ^ m * (4 / 3)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        (show (1 / 4 : ℝ) < 1 by norm_num)).mul_const (4 / 3 : ℝ)
    have h2 : Tendsto (fun m : ℕ => C / ((m : ℝ) + 1) * M) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const M
    simpa using h1.add h2
  exact (Filter.liminf_le_liminf (Eventually.of_forall hterm)).trans (by rw [htend.liminf_eq])

/-! ### 3. `cantorE` is not countably 1-rectifiable -/

/-- Distance from a real number `x` to the closed interval `[c, d]`. -/
def idist (x c d : ℝ) : ℝ :=
  max (c - x) (max (x - d) 0)

lemma idist_nonneg (x c d : ℝ) : 0 ≤ idist x c d :=
  le_max_of_le_right (le_max_right _ _)

lemma abs_idist_sub_le (x y c d : ℝ) : |idist x c d - idist y c d| ≤ |x - y| := by
  have h1 : ∀ a b : ℝ, idist a c d ≤ idist b c d + |a - b| := fun a b => by
    unfold idist
    have hab := le_abs_self (a - b)
    have hba := neg_le_abs (a - b)
    refine max_le ?_ (max_le ?_ ?_)
    · linarith [le_max_left (c - b) (max (b - d) 0)]
    · linarith [le_max_right (c - b) (max (b - d) 0), le_max_left (b - d) 0]
    · linarith [le_max_right (c - b) (max (b - d) 0), le_max_right (b - d) 0, abs_nonneg (a - b)]
  rw [abs_le]
  exact ⟨by linarith [h1 y x, abs_sub_comm x y], by linarith [h1 x y]⟩

/-- 1D crossing lemma: an `L`-Lipschitz function crossing from `≤ 0` to `≥ δ` inside `[a, b]`
admits an open subinterval `(u₀, u₁) ⊆ [a, b]` of length `≥ δ / L` on which `0 < h < δ`. -/
lemma exists_crossing_interval_lt {h : ℝ → ℝ} {L a b t₀ t₁ δ : ℝ}
    (hL : 0 < L) (hlip : ∀ x y, |h x - h y| ≤ L * |x - y|)
    (hδ : 0 < δ) (ht0 : t₀ ∈ Icc a b) (ht1 : t₁ ∈ Icc a b) (hlt : t₀ < t₁)
    (h0 : h t₀ ≤ 0) (h1 : δ ≤ h t₁) :
    ∃ u₀ u₁ : ℝ, a ≤ u₀ ∧ u₀ < u₁ ∧ u₁ ≤ b ∧ δ / L ≤ u₁ - u₀ ∧
      ∀ t ∈ Ioo u₀ u₁, 0 < h t ∧ h t < δ := by
  have hcont : Continuous h := by
    refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε / L, div_pos hε hL, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |h y - h x| ≤ L * |y - x| := hlip y x
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hy hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  let S₁ : Set ℝ := {t ∈ Icc t₀ t₁ | δ ≤ h t}
  have hS1_cl : IsClosed S₁ := isClosed_Icc.inter (isClosed_le continuous_const hcont)
  have hS1_ne : S₁.Nonempty := ⟨t₁, ⟨hlt.le, le_rfl⟩, h1⟩
  have hS1_bdd : BddBelow S₁ := ⟨t₀, fun _ ht => ht.1.1⟩
  let u₁ := sInf S₁
  have hu1_mem : u₁ ∈ S₁ := hS1_cl.csInf_mem hS1_ne hS1_bdd
  have hu1_gt : t₀ < u₁ := lt_of_le_of_ne hu1_mem.1.1 (fun heq => by linarith [hu1_mem.2, heq ▸ h0])
  have hlt_δ : ∀ t ∈ Ico t₀ u₁, h t < δ := fun t ht => by
    by_contra hge; push Not at hge
    have hmem : t ∈ S₁ := ⟨⟨ht.1, ht.2.le.trans hu1_mem.1.2⟩, hge⟩
    linarith [csInf_le hS1_bdd hmem, ht.2]
  have hu1_eq : h u₁ = δ := by
    refine le_antisymm ?_ hu1_mem.2
    by_contra hgt; push Not at hgt
    obtain ⟨η, hη, hball⟩ := Metric.continuous_iff.mp hcont u₁ (h u₁ - δ) (by linarith)
    let t := max t₀ (u₁ - η / 2)
    have ht_mem : t ∈ Ico t₀ u₁ := ⟨le_max_left _ _, max_lt hu1_gt (by linarith)⟩
    have ht_dist : dist t u₁ < η := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht_mem.2])]
      linarith [le_max_right t₀ (u₁ - η / 2)]
    have := hball t ht_dist
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1, hlt_δ t ht_mem]
  let S₀ : Set ℝ := {t ∈ Icc t₀ u₁ | h t ≤ 0}
  have hS0_cl : IsClosed S₀ := isClosed_Icc.inter (isClosed_le hcont continuous_const)
  have hS0_ne : S₀.Nonempty := ⟨t₀, ⟨le_rfl, hu1_gt.le⟩, h0⟩
  have hS0_bdd : BddAbove S₀ := ⟨u₁, fun _ ht => ht.1.2⟩
  let u₀ := sSup S₀
  have hu0_mem : u₀ ∈ S₀ := hS0_cl.csSup_mem hS0_ne hS0_bdd
  have hu0_lt : u₀ < u₁ := lt_of_le_of_ne hu0_mem.1.2 (fun heq => by linarith [hu0_mem.2, heq ▸ hu1_eq])
  have hgt_0 : ∀ t ∈ Ioo u₀ u₁, 0 < h t := fun t ht => by
    by_contra hle; push Not at hle
    have hmem : t ∈ S₀ := ⟨⟨hu0_mem.1.1.trans ht.1.le, ht.2.le⟩, hle⟩
    linarith [le_csSup hS0_bdd hmem, ht.1]
  have hu0_eq : h u₀ = 0 := by
    refine le_antisymm hu0_mem.2 ?_
    by_contra hlt0; push Not at hlt0
    obtain ⟨η, hη, hball⟩ := Metric.continuous_iff.mp hcont u₀ (-h u₀) (by linarith)
    let t := (u₀ + min u₁ (u₀ + η)) / 2
    have hmin_gt : u₀ < min u₁ (u₀ + η) := lt_min hu0_lt (by linarith)
    have ht_mem : t ∈ Ioo u₀ u₁ := by
      dsimp only [t]
      exact ⟨by linarith, by linarith [min_le_left u₁ (u₀ + η)]⟩
    have ht_dist : dist t u₀ < η := by
      rw [Real.dist_eq, abs_of_pos (by linarith [ht_mem.1])]
      dsimp only [t]
      linarith [min_le_right u₁ (u₀ + η)]
    have := hball t ht_dist
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).2, hgt_0 t ht_mem]
  have hlen : δ / L ≤ u₁ - u₀ := by
    have := hlip u₁ u₀
    rw [hu1_eq, hu0_eq, sub_zero, abs_of_pos hδ, abs_of_pos (sub_pos.mpr hu0_lt)] at this
    exact (div_le_iff₀ hL).mpr (by linarith)
  exact ⟨u₀, u₁, ht0.1.trans hu0_mem.1.1, hu0_lt, hu1_mem.1.2.trans ht1.2, hlen,
    fun t ht => ⟨hgt_0 t ht, hlt_δ t ⟨hu0_mem.1.1.trans ht.1.le, ht.2⟩⟩⟩

lemma exists_crossing_interval {h : ℝ → ℝ} {L a b t₀ t₁ δ : ℝ}
    (hL : 0 < L) (hlip : ∀ x y, |h x - h y| ≤ L * |x - y|)
    (hδ : 0 < δ) (ht0 : t₀ ∈ Icc a b) (ht1 : t₁ ∈ Icc a b)
    (h0 : h t₀ ≤ 0) (h1 : δ ≤ h t₁) :
    ∃ u₀ u₁ : ℝ, a ≤ u₀ ∧ u₀ < u₁ ∧ u₁ ≤ b ∧ δ / L ≤ u₁ - u₀ ∧
      ∀ t ∈ Ioo u₀ u₁, 0 < h t ∧ h t < δ := by
  rcases lt_trichotomy t₀ t₁ with hlt | rfl | hgt
  · exact exists_crossing_interval_lt hL hlip hδ ht0 ht1 hlt h0 h1
  · linarith
  · have hlip' : ∀ x y, |h (-x) - h (-y)| ≤ L * |x - y| := fun x y => by
      have hxy := hlip (-x) (-y)
      have habs : |-x - -y| = |x - y| := by rw [← abs_neg]; ring_nf
      rwa [habs] at hxy
    obtain ⟨v₀, v₁, hv0, hltv, hv1, hlen, hmem⟩ :=
      exists_crossing_interval_lt (h := fun t => h (-t)) (a := -b) (b := -a)
        (t₀ := -t₀) (t₁ := -t₁) hL hlip' hδ
        ⟨by linarith [ht0.2], by linarith [ht0.1]⟩
        ⟨by linarith [ht1.2], by linarith [ht1.1]⟩ (by linarith)
        (by simpa using h0) (by simpa using h1)
    refine ⟨-v₁, -v₀, by linarith, by linarith, by linarith, by linarith, fun t ht => ?_⟩
    simpa using hmem (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Moat of a level-`j` square: points in `cSquare j w` outside all four child squares. -/
def moat (j : ℕ) (w : (Fin j → Bool) × (Fin j → Bool)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p ∈ cSquare j w ∧ ∀ b₀ b₁ : Bool, p ∉ cSquare (j + 1) (Fin.snoc w.1 b₀, Fin.snoc w.2 b₁)}

lemma moat_disjoint {j₁ j₂ : ℕ}
    {w₁ : (Fin j₁ → Bool) × (Fin j₁ → Bool)}
    {w₂ : (Fin j₂ → Bool) × (Fin j₂ → Bool)}
    (hne : (⟨j₁, w₁⟩ : Σ j, (Fin j → Bool) × (Fin j → Bool)) ≠ ⟨j₂, w₂⟩) :
    Disjoint (moat j₁ w₁) (moat j₂ w₂) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hsub1 : cInterval j₂ w₂.1 ⊆ cInterval (j₁ + 1) (takeBits (j₁ + 1) hlt w₂.1) :=
      cInterval_subset_takeBits hlt w₂.1
    have hsub2 : cInterval j₂ w₂.2 ⊆ cInterval (j₁ + 1) (takeBits (j₁ + 1) hlt w₂.2) :=
      cInterval_subset_takeBits hlt w₂.2
    have hp2' : p ∈ cSquare (j₁ + 1) (takeBits (j₁ + 1) hlt w₂.1, takeBits (j₁ + 1) hlt w₂.2) :=
      ⟨hsub1 hp2.1.1, hsub2 hp2.1.2⟩
    let u₁' := Fin.init (takeBits (j₁ + 1) hlt w₂.1)
    let v₁' := Fin.init (takeBits (j₁ + 1) hlt w₂.2)
    have hp2_j1 : p ∈ cSquare j₁ (u₁', v₁') :=
      ⟨by rw [← Fin.snoc_init_self (takeBits (j₁ + 1) hlt w₂.1)] at hp2'
          exact cInterval_snoc_subset _ _ hp2'.1,
       by rw [← Fin.snoc_init_self (takeBits (j₁ + 1) hlt w₂.2)] at hp2'
          exact cInterval_snoc_subset _ _ hp2'.2⟩
    have hu : w₁.1 = u₁' := by
      by_contra h; exact Set.disjoint_left.mp (cInterval_disjoint h) hp1.1.1 hp2_j1.1
    have hv : w₁.2 = v₁' := by
      by_contra h; exact Set.disjoint_left.mp (cInterval_disjoint h) hp1.1.2 hp2_j1.2
    refine hp1.2 (takeBits (j₁ + 1) hlt w₂.1 (Fin.last j₁))
      (takeBits (j₁ + 1) hlt w₂.2 (Fin.last j₁)) ?_
    rw [hu, hv]
    simpa [u₁', v₁', Fin.snoc_init_self] using hp2'
  · have hw : w₁ ≠ w₂ := fun h => hne (by subst h; rfl)
    by_cases hu : w₁.1 ≠ w₂.1
    · exact Set.disjoint_left.mp (cInterval_disjoint hu) hp1.1.1 hp2.1.1
    · push Not at hu
      have hv : w₁.2 ≠ w₂.2 := fun hv => hw (Prod.ext hu hv)
      exact Set.disjoint_left.mp (cInterval_disjoint hv) hp1.1.2 hp2.1.2
  · have hsub1 : cInterval j₁ w₁.1 ⊆ cInterval (j₂ + 1) (takeBits (j₂ + 1) hgt w₁.1) :=
      cInterval_subset_takeBits hgt w₁.1
    have hsub2 : cInterval j₁ w₁.2 ⊆ cInterval (j₂ + 1) (takeBits (j₂ + 1) hgt w₁.2) :=
      cInterval_subset_takeBits hgt w₁.2
    have hp1' : p ∈ cSquare (j₂ + 1) (takeBits (j₂ + 1) hgt w₁.1, takeBits (j₂ + 1) hgt w₁.2) :=
      ⟨hsub1 hp1.1.1, hsub2 hp1.1.2⟩
    let u₂' := Fin.init (takeBits (j₂ + 1) hgt w₁.1)
    let v₂' := Fin.init (takeBits (j₂ + 1) hgt w₁.2)
    have hp1_j2 : p ∈ cSquare j₂ (u₂', v₂') :=
      ⟨by rw [← Fin.snoc_init_self (takeBits (j₂ + 1) hgt w₁.1)] at hp1'
          exact cInterval_snoc_subset _ _ hp1'.1,
       by rw [← Fin.snoc_init_self (takeBits (j₂ + 1) hgt w₁.2)] at hp1'
          exact cInterval_snoc_subset _ _ hp1'.2⟩
    have hu : w₂.1 = u₂' := by
      by_contra h; exact Set.disjoint_left.mp (cInterval_disjoint h) hp2.1.1 hp1_j2.1
    have hv : w₂.2 = v₂' := by
      by_contra h; exact Set.disjoint_left.mp (cInterval_disjoint h) hp2.1.2 hp1_j2.2
    refine hp2.2 (takeBits (j₂ + 1) hgt w₁.1 (Fin.last j₂))
      (takeBits (j₂ + 1) hgt w₁.2 (Fin.last j₂)) ?_
    rw [hu, hv]
    simpa [u₂', v₂', Fin.snoc_init_self] using hp1'

/-- No Lipschitz curve `g : [a, b] → ℝ^2` can cover `cantorE ∩ cSquare j₀ w₀`. -/
lemma not_lipschitz_cover_square {a b L : ℝ} (hL : 0 < L)
    (g : ℝ → EuclideanSpace ℝ (Fin 2))
    (hg0 : ∀ x y, |g x 0 - g y 0| ≤ L * |x - y|)
    (hg1 : ∀ x y, |g x 1 - g y 1| ≤ L * |x - y|)
    (j₀ : ℕ) (w₀ : (Fin j₀ → Bool) × (Fin j₀ → Bool))
    (hcov : cantorE ∩ cSquare j₀ w₀ ⊆ g '' Icc a b) : False := by
  -- For every descendant `w` at level `j₀ + m`, extract an open interval in `[a, b]` mapped into `moat`.
  let desc (m : ℕ) (d : (Fin m → Bool) × (Fin m → Bool)) :
      (Fin (j₀ + m) → Bool) × (Fin (j₀ + m) → Bool) :=
    (Fin.append w₀.1 d.1, Fin.append w₀.2 d.2)
  have hdesc_sub : ∀ m d, cSquare (j₀ + m) (desc m d) ⊆ cSquare j₀ w₀ := fun m d p hp => by
    have h1 : takeBits j₀ (Nat.le_add_right j₀ m) (desc m d).1 = w₀.1 := by
      ext i; exact Fin.append_left w₀.1 d.1 i
    have h2 : takeBits j₀ (Nat.le_add_right j₀ m) (desc m d).2 = w₀.2 := by
      ext i; exact Fin.append_left w₀.2 d.2 i
    exact ⟨h1 ▸ cInterval_subset_takeBits (Nat.le_add_right j₀ m) _ hp.1,
           h2 ▸ cInterval_subset_takeBits (Nat.le_add_right j₀ m) _ hp.2⟩
  have hcross : ∀ (m : ℕ) (d : (Fin m → Bool) × (Fin m → Bool)),
      ∃ u₀ u₁ : ℝ, a ≤ u₀ ∧ u₀ < u₁ ∧ u₁ ≤ b ∧ s (j₀ + m) / (8 * L) ≤ u₁ - u₀ ∧
        ∀ t ∈ Ioo u₀ u₁, g t ∈ moat (j₀ + m) (desc m d) := by
    intro m d
    set j := j₀ + m
    set w := desc m d
    let c₀ := leftEnd (j + 1) (Fin.snoc w.1 false)
    let d₀ := c₀ + s (j + 1)
    let c₁ := leftEnd (j + 1) (Fin.snoc w.2 false)
    let d₁ := c₁ + s (j + 1)
    let h : ℝ → ℝ := fun t => max (idist (g t 0) c₀ d₀) (idist (g t 1) c₁ d₁)
    have hlip : ∀ x y, |h x - h y| ≤ L * |x - y| := fun x y => by
      have hle : ∀ u v, h u ≤ h v + L * |u - v| := fun u v => by
        have h0 := (abs_idist_sub_le (g u 0) (g v 0) c₀ d₀).trans (hg0 u v)
        have h1 := (abs_idist_sub_le (g u 1) (g v 1) c₁ d₁).trans (hg1 u v)
        exact max_le
          (by linarith [(abs_le.mp h0).2, le_max_left (idist (g v 0) c₀ d₀) (idist (g v 1) c₁ d₁)])
          (by linarith [(abs_le.mp h1).2, le_max_right (idist (g v 0) c₀ d₀) (idist (g v 1) c₁ d₁)])
      rw [abs_le]
      have hyx := hle y x
      rw [abs_sub_comm] at hyx
      exact ⟨by linarith, by linarith [hle x y]⟩
    obtain ⟨p₀, hp0E, hp0Q⟩ := exists_mem_cantorE_inter (j + 1) (Fin.snoc w.1 false, Fin.snoc w.2 false)
    obtain ⟨p₁, hp1E, hp1Q⟩ := exists_mem_cantorE_inter (j + 1) (Fin.snoc w.1 true, Fin.snoc w.2 false)
    have hp0_in : p₀ ∈ cantorE ∩ cSquare j₀ w₀ :=
      ⟨hp0E, hdesc_sub m d ⟨cInterval_snoc_subset _ _ hp0Q.1, cInterval_snoc_subset _ _ hp0Q.2⟩⟩
    have hp1_in : p₁ ∈ cantorE ∩ cSquare j₀ w₀ :=
      ⟨hp1E, hdesc_sub m d ⟨cInterval_snoc_subset _ _ hp1Q.1, cInterval_snoc_subset _ _ hp1Q.2⟩⟩
    obtain ⟨t₀, ht0_mem, ht0_eq⟩ := hcov hp0_in
    obtain ⟨t₁, ht1_mem, ht1_eq⟩ := hcov hp1_in
    have hh0 : h t₀ ≤ 0 := by
      dsimp only [h, idist]
      rw [ht0_eq]
      simp only [max_le_iff, sub_nonpos]
      exact ⟨⟨hp0Q.1.1, hp0Q.1.2, le_rfl⟩, ⟨hp0Q.2.1, hp0Q.2.2, le_rfl⟩⟩
    have hh1 : s j / 8 ≤ h t₁ := by
      have hge : s j / 8 ≤ g t₁ 0 - d₀ := by
        rw [ht1_eq]
        have h1 := hp1Q.1.1
        have hd0_eq : d₀ = leftEnd j w.1 + 1 / 8 * s j + s (j + 1) := by
          simp [d₀, c₀, leftEnd_snoc, stepOffset]
        simp only [leftEnd_snoc, stepOffset, ↓reduceIte] at h1
        rw [hd0_eq]
        linarith [s_succ_lt j, s_pos j]
      exact hge.trans ((le_max_left _ 0).trans ((le_max_right _ _).trans (le_max_left _ _)))
    obtain ⟨u₀, u₁, hau, hlt, hub, hlen, hmoat⟩ :=
      exists_crossing_interval hL hlip (by linarith [s_pos j]) ht0_mem ht1_mem hh0 hh1
    refine ⟨u₀, u₁, hau, hlt, hub, by rw [show s j / 8 / L = s j / (8 * L) by ring] at hlen; exact hlen,
      fun t ht => ?_⟩
    obtain ⟨hpos, hlt8⟩ := hmoat t ht
    have h0lt : idist (g t 0) c₀ d₀ < s j / 8 := lt_of_le_of_lt (le_max_left _ _) hlt8
    have h1lt : idist (g t 1) c₁ d₁ < s j / 8 := lt_of_le_of_lt (le_max_right _ _) hlt8
    have hs := s_succ_lt j
    have hc0 : c₀ = leftEnd j w.1 + 1 / 8 * s j := by
      simp [c₀, leftEnd_snoc, stepOffset]
    have hc1 : c₁ = leftEnd j w.2 + 1 / 8 * s j := by
      simp [c₁, leftEnd_snoc, stepOffset]
    have hg0_lo : leftEnd j w.1 ≤ g t 0 := by
      have := lt_of_le_of_lt (le_max_left (c₀ - g t 0) _) h0lt; linarith
    have hg0_hi : g t 0 < leftEnd j w.1 + 1 / 2 * s j := by
      have := lt_of_le_of_lt ((le_max_left (g t 0 - d₀) 0).trans (le_max_right _ _)) h0lt
      linarith [show d₀ = c₀ + s (j + 1) from rfl]
    have hg1_lo : leftEnd j w.2 ≤ g t 1 := by
      have := lt_of_le_of_lt (le_max_left (c₁ - g t 1) _) h1lt; linarith
    have hg1_hi : g t 1 < leftEnd j w.2 + 1 / 2 * s j := by
      have := lt_of_le_of_lt ((le_max_left (g t 1 - d₁) 0).trans (le_max_right _ _)) h1lt
      linarith [show d₁ = c₁ + s (j + 1) from rfl]
    refine ⟨⟨⟨hg0_lo, by linarith [s_pos j]⟩, ⟨hg1_lo, by linarith [s_pos j]⟩⟩, fun b₀ b₁ hmem => ?_⟩
    cases b₀ <;> cases b₁
    · have hle0 : h t ≤ 0 := by
        dsimp only [h, idist]; simp only [max_le_iff, sub_nonpos]
        exact ⟨⟨hmem.1.1, hmem.1.2, le_rfl⟩, ⟨hmem.2.1, hmem.2.2, le_rfl⟩⟩
      linarith
    · have := hmem.2.1; simp only [leftEnd_snoc, stepOffset, ↓reduceIte] at this; linarith [s_pos j]
    · have := hmem.1.1; simp only [leftEnd_snoc, stepOffset, ↓reduceIte] at this; linarith [s_pos j]
    · have := hmem.1.1; simp only [leftEnd_snoc, stepOffset, ↓reduceIte] at this; linarith [s_pos j]
  choose u₀ u₁ hu0 hlt hu1 hlen hmoat using hcross
  -- Sum lengths of pairwise disjoint open subintervals over levels `m = 0 .. N - 1`.
  have hsum_le : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, (1 : ℝ) / ((j₀ + m : ℕ) + 1)) ≤ (8 * L * (4 : ℝ) ^ j₀) * (b - a) := by
    intro N
    let idx := Finset.sigma (Finset.range N) (fun m => (Finset.univ : Finset ((Fin m → Bool) × (Fin m → Bool))))
    let J : (Σ m : ℕ, (Fin m → Bool) × (Fin m → Bool)) → Set ℝ := fun p => Ioo (u₀ p.1 p.2) (u₁ p.1 p.2)
    have hdisj : Set.PairwiseDisjoint (idx : Set _) J := by
      intro p _ q _ hpq
      rw [Function.onFun, Set.disjoint_left]
      intro t htp htq
      have hne : (⟨j₀ + p.1, desc p.1 p.2⟩ : Σ j, (Fin j → Bool) × (Fin j → Bool)) ≠
          ⟨j₀ + q.1, desc q.1 q.2⟩ := by
        intro heq
        apply hpq
        cases p with | mk m₁ d₁ =>
        cases q with | mk m₂ d₂ =>
        simp only [Sigma.mk.inj_iff] at heq ⊢
        have hm : m₁ = m₂ := Nat.add_left_cancel heq.1
        subst hm
        refine ⟨rfl, ?_⟩
        have hdw := eq_of_heq heq.2
        have h1 : d₁.1 = d₂.1 := by
          ext i
          have := congrArg (fun x => x.1 (Fin.natAdd j₀ i)) hdw
          simpa [desc, Fin.append_right] using this
        have h2 : d₁.2 = d₂.2 := by
          ext i
          have := congrArg (fun x => x.2 (Fin.natAdd j₀ i)) hdw
          simpa [desc, Fin.append_right] using this
        exact heq_of_eq (Prod.ext h1 h2)
      exact Set.disjoint_left.mp (moat_disjoint hne) (hmoat p.1 p.2 t htp) (hmoat q.1 q.2 t htq)
    have hsub : (⋃ p ∈ idx, J p) ⊆ Icc a b := by
      intro t ht
      rcases mem_iUnion₂.mp ht with ⟨p, _, htp⟩
      exact ⟨(hu0 p.1 p.2).trans htp.1.le, htp.2.le.trans (hu1 p.1 p.2)⟩
    have hvol : (∑ p ∈ idx, volume (J p)) ≤ volume (Icc a b) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioo)]
      exact measure_mono hsub
    have hvol_real : (∑ p ∈ idx, (u₁ p.1 p.2 - u₀ p.1 p.2)) ≤ b - a := by
      have hab : a ≤ b := by
        have := hu0 0 (Fin.elim0, Fin.elim0)
        have := hlt 0 (Fin.elim0, Fin.elim0)
        have := hu1 0 (Fin.elim0, Fin.elim0)
        linarith
      have h1 : (∑ p ∈ idx, ENNReal.ofReal (u₁ p.1 p.2 - u₀ p.1 p.2)) ≤ ENNReal.ofReal (b - a) := by
        simpa only [J, Real.volume_Ioo, Real.volume_Icc] using hvol
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => sub_nonneg.mpr (hlt p.1 p.2).le)] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab)).mp h1
    have hlower : (∑ m ∈ Finset.range N, (1 : ℝ) / ((j₀ + m : ℕ) + 1)) / (8 * L * (4 : ℝ) ^ j₀) ≤
        ∑ p ∈ idx, (u₁ p.1 p.2 - u₀ p.1 p.2) := by
      rw [Finset.sum_sigma, Finset.sum_div]
      refine Finset.sum_le_sum fun m _ => ?_
      calc (1 : ℝ) / ((j₀ + m : ℕ) + 1) / (8 * L * (4 : ℝ) ^ j₀)
          = ((4 : ℝ) ^ m) * (s (j₀ + m) / (8 * L)) := by
            unfold s; rw [pow_add]; field_simp
        _ = ∑ _d : (Fin m → Bool) × (Fin m → Bool), s (j₀ + m) / (8 * L) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
              Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
            rw [show (2 ^ m * 2 ^ m : ℕ) = 4 ^ m by rw [← mul_pow]; norm_num]; push_cast; rfl
        _ ≤ ∑ d : (Fin m → Bool) × (Fin m → Bool), (u₁ m d - u₀ m d) :=
            Finset.sum_le_sum fun d _ => hlen m d
    have hpos : (0 : ℝ) < 8 * L * (4 : ℝ) ^ j₀ := by positivity
    have hmul := (div_le_iff₀ hpos).mp (hlower.trans hvol_real)
    linarith
  have hsum_harm : Summable (fun m : ℕ => (1 : ℝ) / ((j₀ + m : ℕ) + 1)) :=
    summable_of_sum_range_le (fun _ => by positivity) hsum_le
  have hharm : Summable (fun m : ℕ => (1 : ℝ) / ((m + (j₀ + 1) : ℕ) : ℝ)) := by
    convert hsum_harm using 1; ext m; push_cast; ring_nf
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (j₀ + 1)).mp hharm)

lemma not_countably_rectifiable_cantorE : ¬ IsCountablyKRectifiable 1 cantorE := by
  rintro ⟨S, hS, hE⟩
  -- Extend each Lipschitz map `f_r` on bounded `C_r ⊆ ℝ^1` to `g_r : ℝ → ℝ^2` on `[-R_r, R_r]`.
  have hext : ∀ r : ℕ, ∃ (R L : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < L ∧ (∀ x y, |g x 0 - g y 0| ≤ L * |x - y|) ∧
      (∀ x y, |g x 1 - g y 1| ≤ L * |x - y|) ∧
      S r ⊆ g '' Icc (-R) R := by
    intro r
    obtain ⟨C, K, f, hC_bdd, hlip, hSr⟩ := hS r
    let embed : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => WithLp.toLp 2 (fun _ => t)
    have hembed_iso : Isometry embed := fun x y => by
      simp [embed, edist_dist, EuclideanSpace.dist_eq]
    let C' : Set ℝ := embed ⁻¹' C
    have hlip0 : LipschitzOnWith K (fun t => f (embed t) 0) C' := by
      intro x hx y hy
      have h1 := hlip hx hy
      have h2 : edist (f (embed x) 0) (f (embed y) 0) ≤ edist (f (embed x)) (f (embed y)) := by
        rw [edist_dist, edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        calc dist (f (embed x) 0) (f (embed y) 0)
            = Real.sqrt (dist (f (embed x) 0) (f (embed y) 0) ^ 2) :=
              (Real.sqrt_sq dist_nonneg).symm
          _ ≤ Real.sqrt (dist (f (embed x) 0) (f (embed y) 0) ^ 2 +
                dist (f (embed x) 1) (f (embed y) 1) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg (dist (f (embed x) 1) (f (embed y) 1))])
      exact h2.trans (h1.trans_eq (by rw [hembed_iso x y]))
    have hlip1 : LipschitzOnWith K (fun t => f (embed t) 1) C' := by
      intro x hx y hy
      have h1 := hlip hx hy
      have h2 : edist (f (embed x) 1) (f (embed y) 1) ≤ edist (f (embed x)) (f (embed y)) := by
        rw [edist_dist, edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        calc dist (f (embed x) 1) (f (embed y) 1)
            = Real.sqrt (dist (f (embed x) 1) (f (embed y) 1) ^ 2) :=
              (Real.sqrt_sq dist_nonneg).symm
          _ ≤ Real.sqrt (dist (f (embed x) 0) (f (embed y) 0) ^ 2 +
                dist (f (embed x) 1) (f (embed y) 1) ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [sq_nonneg (dist (f (embed x) 0) (f (embed y) 0))])
      exact h2.trans (h1.trans_eq (by rw [hembed_iso x y]))
    obtain ⟨g₀, hg0, hEq0⟩ := hlip0.extend_real
    obtain ⟨g₁, hg1, hEq1⟩ := hlip1.extend_real
    obtain ⟨R, hR⟩ := hC_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))
    let L : ℝ := (K : ℝ) + 1
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => WithLp.toLp 2 ![g₀ t, g₁ t]
    refine ⟨max R 0, L, g, by positivity, ?_, ?_, ?_⟩
    · intro x y
      have := hg0.dist_le_mul x y
      rw [Real.dist_eq, Real.dist_eq] at this
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    · intro x y
      have := hg1.dist_le_mul x y
      rw [Real.dist_eq, Real.dist_eq] at this
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    · rw [hSr]
      rintro _ ⟨v, hv, rfl⟩
      have hv_eq : embed (v 0) = v := by ext i; fin_cases i; rfl
      have hvC' : v 0 ∈ C' := by simp [C', hv_eq, hv]
      have hv_ball : |v 0| ≤ max R 0 := by
        have h1 : dist v 0 ≤ R := by simpa [Metric.mem_closedBall] using hR hv
        have h2 : |v 0| = dist v 0 := by
          rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq]
          simp
        exact (h2 ▸ h1).trans (le_max_left _ _)
      refine ⟨v 0, ⟨by linarith [(abs_le.mp hv_ball).1], (abs_le.mp hv_ball).2⟩, ?_⟩
      ext i; fin_cases i
      · simp [g, ← hEq0 hvC', hv_eq]
      · simp [g, ← hEq1 hvC', hv_eq]
  choose R L g hL hg0 hg1 hSub using hext
  -- Apply Baire Category Theorem to the complete metric space `cantorE`.
  have : CompleteSpace cantorE := isClosed_cantorE.completeSpace_coe
  have : Nonempty cantorE := by
    obtain ⟨p, hp, _⟩ := exists_mem_cantorE_inter 0 (Fin.elim0, Fin.elim0)
    exact ⟨⟨p, hp⟩⟩
  let A : ℕ → Set cantorE := fun r => ((↑) : cantorE → _) ⁻¹' (g r '' Icc (-R r) (R r))
  have hA_cl : ∀ r, IsClosed (A r) := fun r => by
    have hLr : 0 < L r := hL r
    have hg_cont : Continuous (g r) := by
      refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε / (2 * L r), by positivity, fun y hy => ?_⟩
      rw [Real.dist_eq] at hy
      have h0 := hg0 r y x
      have h1 := hg1 r y x
      have h2 := dist_fin2_le (g r y) (g r x)
      have : 2 * L r * |y - x| < ε := by
        have := mul_lt_mul_of_pos_left hy (show 0 < 2 * L r by positivity)
        rwa [mul_div_cancel₀ ε (by positivity)] at this
      linarith
    exact (isCompact_Icc.image hg_cont).isClosed.preimage continuous_subtype_val
  have hA_cov : (⋃ r, A r) = univ := by
    ext ⟨p, hp⟩
    simp only [mem_iUnion, mem_univ, iff_true, A, mem_preimage]
    rw [hE] at hp
    rcases mem_iUnion.mp hp with ⟨r, hr⟩
    exact ⟨r, hSub r hr⟩
  obtain ⟨r, ⟨⟨p₀, hp0E⟩, hp0_int⟩⟩ := nonempty_interior_of_iUnion_of_closed hA_cl hA_cov
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (⟨p₀, hp0E⟩ : cantorE) hp0_int
  obtain ⟨j₀, hj0⟩ := (s_tendsto_zero.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))).exists
  obtain ⟨w₀, hw₀⟩ := mem_iUnion.mp (cantorE_subset_iUnion j₀ hp0E)
  refine not_lipschitz_cover_square (a := -R r) (b := R r) (hL r) (g r) (hg0 r) (hg1 r) j₀ w₀ ?_
  intro p ⟨hpE, hpQ⟩
  have hdist : dist (⟨p, hpE⟩ : cantorE) ⟨p₀, hp0E⟩ < ε := by
    have h1 : dist p p₀ ≤ 2 * s j₀ := by
      have h0 : |p 0 - p₀ 0| ≤ s j₀ := by
        rw [abs_le]; constructor <;> linarith [hpQ.1.1, hpQ.1.2, hw₀.1.1, hw₀.1.2]
      have h1 : |p 1 - p₀ 1| ≤ s j₀ := by
        rw [abs_le]; constructor <;> linarith [hpQ.2.1, hpQ.2.2, hw₀.2.1, hw₀.2.2]
      linarith [dist_fin2_le p p₀]
    change dist p p₀ < ε
    linarith
  have hmem : (⟨p, hpE⟩ : cantorE) ∈ A r := interior_subset (hball hdist)
  exact hmem

end OMA.P_mo_262941

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_262941.main) := by
  intro h
  have hrect := h 1 2 le_rfl (by norm_num) OMA.P_mo_262941.cantorE
    OMA.P_mo_262941.measurableSet_cantorE
    (OMA.P_mo_262941.hausdorff_rectifiable_of_zero 1 _
      (by simpa using OMA.P_mo_262941.hausdorff_cantorE_zero))
    (fun l n hl _ F _ hF =>
      OMA.P_mo_262941.hausdorff_rectifiable_of_zero (1 + l) _
        (OMA.P_mo_262941.hausdorff_prod_cantorE_zero hl F hF.2))
  exact OMA.P_mo_262941.not_countably_rectifiable_cantorE hrect
