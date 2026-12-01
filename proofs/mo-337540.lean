import OMAStatements.S_mo_337540

namespace OMA.P_mo_337540

open OMA.S_mo_337540
open scoped BigOperators RealInnerProductSpace

abbrev R4 := EuclideanSpace ℝ (Fin 4)
abbrev R3 := EuclideanSpace ℝ (Fin 3)

private def Box (a b : Fin 4 → ℝ) : Set R4 :=
  {y | ∀ i : Fin 4, a i < y i ∧ y i < b i}

private def a1 : Fin 4 → ℝ := ![-2, -1, -1, 0]
private def b1 : Fin 4 → ℝ := ![0, 3, 1, 2]
private def a2 : Fin 4 → ℝ := ![0, -1, -1, 4]
private def b2 : Fin 4 → ℝ := ![2, 3, 1, 6]
private def a3 : Fin 4 → ℝ := ![-2, 1, -1, 0]
private def b3 : Fin 4 → ℝ := ![2, 3, 1, 6]

private def X : Set R4 := Box a1 b1 ∪ Box a2 b2 ∪ Box a3 b3

private lemma isOpen_box (a b : Fin 4 → ℝ) : IsOpen (Box a b) := by
  have h : Box a b = ⋂ i : Fin 4, {y : R4 | a i < y i ∧ y i < b i} := by
    ext y; simp [Box]
  rw [h]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i)).inter
    (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i) continuous_const)

private lemma convex_box (a b : Fin 4 → ℝ) : Convex ℝ (Box a b) := by
  intro x hx y hy u v hu hv huv i
  have hxi := hx i
  have hyi := hy i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · have hv1 : v = 1 := by linarith
    subst hv1
    constructor <;> linarith
  · constructor
    · calc a i = u * a i + v * a i := by linear_combination -a i * huv
        _ < u * x i + v * y i :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi.1 hu')
            (mul_le_mul_of_nonneg_left hyi.1.le hv)
    · calc u * x i + v * y i
          < u * b i + v * b i :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi.2 hu')
              (mul_le_mul_of_nonneg_left hyi.2.le hv)
        _ = b i := by linear_combination b i * huv

private lemma isConnected_box (a b : Fin 4 → ℝ) (hab : ∀ i, a i < b i) : IsConnected (Box a b) := by
  refine (convex_box a b).isConnected ⟨WithLp.toLp 2 (fun i => (a i + b i) / 2), fun i => ?_⟩
  have h := hab i
  simp only [WithLp.ofLp_toLp]
  constructor <;> linarith

private lemma union_isConnected {s t : Set R4} (hs : IsConnected s) (ht : IsConnected t)
    (hst : (s ∩ t).Nonempty) : IsConnected (s ∪ t) := by
  refine ⟨hs.nonempty.mono Set.subset_union_left, ?_⟩
  intro u v hu hv huv ⟨x, hxst, hxu⟩ ⟨y, hyst, hyv⟩
  obtain ⟨w, hws, hwt⟩ := hst
  rcases huv (Or.inl hws) with hwu | hwv
  · by_cases hxv : (s ∩ v).Nonempty
    · exact (hs.isPreconnected u v hu hv (Set.subset_union_left.trans huv) ⟨w, hws, hwu⟩ hxv).mono
        (Set.inter_subset_inter_left _ Set.subset_union_left)
    · have hyt : y ∈ t := hyst.elim (fun h => False.elim (hxv ⟨y, h, hyv⟩)) id
      exact (ht.isPreconnected u v hu hv (Set.subset_union_right.trans huv) ⟨w, hwt, hwu⟩
        ⟨y, hyt, hyv⟩).mono (Set.inter_subset_inter_left _ Set.subset_union_right)
  · by_cases hxu' : (s ∩ u).Nonempty
    · exact (hs.isPreconnected u v hu hv (Set.subset_union_left.trans huv) hxu' ⟨w, hws, hwv⟩).mono
        (Set.inter_subset_inter_left _ Set.subset_union_left)
    · have hxt : x ∈ t := hxst.elim (fun h => False.elim (hxu' ⟨x, h, hxu⟩)) id
      exact (ht.isPreconnected u v hu hv (Set.subset_union_right.trans huv) ⟨x, hxt, hxu⟩
        ⟨w, hwt, hwv⟩).mono (Set.inter_subset_inter_left _ Set.subset_union_right)

private lemma isConnected_X : IsConnected X := by
  have hc1 : IsConnected (Box a1 b1) :=
    isConnected_box a1 b1 (fun i => by fin_cases i <;> norm_num [a1, b1])
  have hc2 : IsConnected (Box a2 b2) :=
    isConnected_box a2 b2 (fun i => by fin_cases i <;> norm_num [a2, b2])
  have hc3 : IsConnected (Box a3 b3) :=
    isConnected_box a3 b3 (fun i => by fin_cases i <;> norm_num [a3, b3])
  have h13 : (Box a1 b1 ∩ Box a3 b3).Nonempty := by
    refine ⟨WithLp.toLp 2 ![-1, 2, 0, 1], ⟨fun i => ?_, fun i => ?_⟩⟩
    · fin_cases i <;> norm_num [a1, b1]
    · fin_cases i <;> norm_num [a3, b3]
  have h23 : (Box a2 b2 ∩ Box a3 b3).Nonempty := by
    refine ⟨WithLp.toLp 2 ![1, 2, 0, 5], ⟨fun i => ?_, fun i => ?_⟩⟩
    · fin_cases i <;> norm_num [a2, b2]
    · fin_cases i <;> norm_num [a3, b3]
  have h12 : ((Box a1 b1 ∪ Box a3 b3) ∩ Box a2 b2).Nonempty := by
    obtain ⟨w, hw2, hw3⟩ := h23
    exact ⟨w, Or.inr hw3, hw2⟩
  have hc13 : IsConnected (Box a1 b1 ∪ Box a3 b3) := union_isConnected hc1 hc3 h13
  have hXeq : X = (Box a1 b1 ∪ Box a3 b3) ∪ Box a2 b2 := by
    dsimp [X]; ext y; simp only [Set.mem_union]; tauto
  rw [hXeq]
  exact union_isConnected hc13 hc2 h12

private noncomputable def H : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • !![1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1; 1, 1, 1, 1]

private lemma H_col_orth (j k : Fin 4) :
    ∑ i : Fin 4, H i j * H i k = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_four, H] <;> norm_num

private lemma H_row_orth (i k : Fin 4) :
    ∑ j : Fin 4, H i j * H k j = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_four, H] <;> norm_num

private noncomputable def Qσ (σ : Fin 4 → ℝ) (hσ : ∀ i, σ i * σ i = 1) : R4 ≃ₗᵢ[ℝ] R4 where
  toFun y := WithLp.toLp 2 (fun i => ∑ j : Fin 4, H i j * (σ j * y j))
  invFun z := WithLp.toLp 2 (fun j => σ j * ∑ i : Fin 4, H i j * z i)
  map_add' x y := by
    ext i
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  left_inv x := by
    ext j
    change σ j * ∑ i : Fin 4, H i j * ∑ k : Fin 4, H i k * (σ k * x k) = x j
    have h0 : ∑ i : Fin 4, H i j * ∑ k : Fin 4, H i k * (σ k * x k) =
        ∑ k : Fin 4, (∑ i : Fin 4, H i j * H i k) * (σ k * x k) := by
      calc ∑ i : Fin 4, H i j * ∑ k : Fin 4, H i k * (σ k * x k)
          = ∑ i : Fin 4, ∑ k : Fin 4, (H i j * H i k) * (σ k * x k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin 4, ∑ i : Fin 4, (H i j * H i k) * (σ k * x k) := Finset.sum_comm
        _ = ∑ k : Fin 4, (∑ i : Fin 4, H i j * H i k) * (σ k * x k) := by
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    rw [h0]
    simp only [H_col_orth, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rw [← mul_assoc, hσ j, one_mul]
  right_inv z := by
    ext i
    change ∑ j : Fin 4, H i j * (σ j * (σ j * ∑ k : Fin 4, H k j * z k)) = z i
    have h1 : ∑ j : Fin 4, H i j * (σ j * (σ j * ∑ k : Fin 4, H k j * z k)) =
        ∑ k : Fin 4, (∑ j : Fin 4, H i j * H k j) * z k := by
      calc ∑ j : Fin 4, H i j * (σ j * (σ j * ∑ k : Fin 4, H k j * z k))
          = ∑ j : Fin 4, H i j * ∑ k : Fin 4, H k j * z k := by
              refine Finset.sum_congr rfl fun j _ => ?_
              calc H i j * (σ j * (σ j * ∑ k : Fin 4, H k j * z k))
                  = H i j * ((σ j * σ j) * ∑ k : Fin 4, H k j * z k) := by ring
                _ = H i j * ∑ k : Fin 4, H k j * z k := by rw [hσ j, one_mul]
        _ = ∑ j : Fin 4, ∑ k : Fin 4, (H i j * H k j) * z k := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin 4, ∑ j : Fin 4, (H i j * H k j) * z k := Finset.sum_comm
        _ = ∑ k : Fin 4, (∑ j : Fin 4, H i j * H k j) * z k := by
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    rw [h1]
    simp [H_row_orth]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    change ∑ i : Fin 4, (∑ j : Fin 4, H i j * (σ j * x j)) ^ 2 = ∑ j : Fin 4, x j ^ 2
    calc ∑ i : Fin 4, (∑ j : Fin 4, H i j * (σ j * x j)) ^ 2
        = ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
            (H i j * H i k) * ((σ j * x j) * (σ k * x k)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j : Fin 4, ∑ i : Fin 4, ∑ k : Fin 4,
            (H i j * H i k) * ((σ j * x j) * (σ k * x k)) := Finset.sum_comm
      _ = ∑ j : Fin 4, ∑ k : Fin 4, ∑ i : Fin 4,
            (H i j * H i k) * ((σ j * x j) * (σ k * x k)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin 4, ∑ k : Fin 4,
            (∑ i : Fin 4, H i j * H i k) * ((σ j * x j) * (σ k * x k)) := by
            refine Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
      _ = ∑ j : Fin 4, (σ j * x j) * (σ j * x j) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [H_col_orth]
      _ = ∑ j : Fin 4, x j ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            calc (σ j * x j) * (σ j * x j) = (σ j * σ j) * x j ^ 2 := by ring
              _ = x j ^ 2 := by rw [hσ j, one_mul]

private lemma Qσ_coord_formula (σ : Fin 4 → ℝ) (hσ : ∀ i, σ i * σ i = 1) (y : R4) (i : Fin 4) :
    σ i * y i =
      (1 / 2 : ℝ) * Qσ σ hσ y (Fin.last 3) +
        ∑ j : Fin 3, H j.castSucc i * Qσ σ hσ y j.castSucc := by
  have hy := congr_arg (fun v : R4 => σ i * v i) ((Qσ σ hσ).left_inv y)
  change σ i * (σ i * ∑ k : Fin 4, H k i * Qσ σ hσ y k) = σ i * y i at hy
  have hsi := hσ i
  have hLHS : σ i * (σ i * ∑ k : Fin 4, H k i * Qσ σ hσ y k) = ∑ k : Fin 4, H k i * Qσ σ hσ y k := by
    calc σ i * (σ i * ∑ k : Fin 4, H k i * Qσ σ hσ y k)
        = (σ i * σ i) * ∑ k : Fin 4, H k i * Qσ σ hσ y k := by ring
      _ = ∑ k : Fin 4, H k i * Qσ σ hσ y k := by rw [hsi, one_mul]
  have hmain : σ i * y i = ∑ k : Fin 4, H k i * Qσ σ hσ y k := hy.symm.trans hLHS
  have h3 : H 3 i = 1 / 2 := by
    fin_cases i <;> simp [H] <;> norm_num
  rw [hmain, Fin.sum_univ_four, Fin.sum_univ_three]
  change H 0 i * Qσ σ hσ y 0 + H 1 i * Qσ σ hσ y 1 + H 2 i * Qσ σ hσ y 2 + H 3 i * Qσ σ hσ y 3 =
    1 / 2 * Qσ σ hσ y 3 +
      (H 0 i * Qσ σ hσ y 0 + H 1 i * Qσ σ hσ y 1 + H 2 i * Qσ σ hσ y 2)
  rw [h3]
  ring

private noncomputable def aff (i : Fin 4) (c : ℝ) (u : R3) : ℝ :=
  2 * c - 2 * ∑ j : Fin 3, H j.castSucc i * u j

private lemma aff_iff (σ : Fin 4 → ℝ) (hσ : ∀ i, σ i * σ i = 1) (y : R4) (i : Fin 4) (c : ℝ) :
    c < σ i * y i ↔
      aff i c (WithLp.toLp 2 fun j : Fin 3 => Qσ σ hσ y j.castSucc) < Qσ σ hσ y (Fin.last 3) := by
  rw [Qσ_coord_formula σ hσ y i]
  unfold aff
  simp only [WithLp.ofLp_toLp]
  constructor <;> intro h <;> linarith

private lemma lipschitzWith_aff (i : Fin 4) (c : ℝ) : LipschitzWith 3 (aff i c) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [Real.dist_eq]
  have hH : ∀ j : Fin 3, |H j.castSucc i| = 1 / 2 := by
    intro j
    fin_cases i <;> fin_cases j <;> norm_num [H]
  have hcoord : ∀ j : Fin 3, |u j - v j| ≤ dist u v := by
    intro j
    rw [← Real.norm_eq_abs, ← PiLp.sub_apply, dist_eq_norm]
    exact PiLp.norm_apply_le (u - v) j
  have hdiff : aff i c u - aff i c v = -2 * ∑ j : Fin 3, H j.castSucc i * (u j - v j) := by
    dsimp [aff]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  calc (2 : ℝ) * |∑ j : Fin 3, H j.castSucc i * (u j - v j)|
      ≤ 2 * ∑ j : Fin 3, |H j.castSucc i * (u j - v j)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = 2 * ∑ j : Fin 3, (1 / 2 : ℝ) * |u j - v j| := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, hH j]
    _ ≤ 2 * ∑ j : Fin 3, (1 / 2 : ℝ) * dist u v := by
        gcongr with j _
        exact hcoord j
    _ = 3 * dist u v := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

private lemma box_closure_sub (a b : Fin 4 → ℝ) :
    closure (Box a b) ⊆ {y : R4 | ∀ i : Fin 4, a i ≤ y i ∧ y i ≤ b i} := by
  refine closure_minimal (fun y hy i => ⟨(hy i).1.le, (hy i).2.le⟩) ?_
  have h : {y : R4 | ∀ i : Fin 4, a i ≤ y i ∧ y i ≤ b i} =
      ⋂ i : Fin 4, {y : R4 | a i ≤ y i ∧ y i ≤ b i} := by
    ext y; simp
  rw [h]
  refine isClosed_iInter fun i => ?_
  exact (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i)).inter
    (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i) continuous_const)

private noncomputable def boxF (a b : Fin 4 → ℝ) (p : R4) (σ : Fin 4 → ℝ) (u : R3) : ℝ :=
  if ∀ i : Fin 4, a i - 1 / 2 < p i ∧ p i < b i + 1 / 2 then
    max (max (aff 0 (if σ 0 = 1 then a 0 else -b 0) u)
             (aff 1 (if σ 1 = 1 then a 1 else -b 1) u))
        (max (aff 2 (if σ 2 = 1 then a 2 else -b 2) u)
             (aff 3 (if σ 3 = 1 then a 3 else -b 3) u))
  else 100

private lemma lipschitzWith_boxF (a b : Fin 4 → ℝ) (p : R4) (σ : Fin 4 → ℝ) :
    LipschitzWith 3 (boxF a b p σ) := by
  classical
  unfold boxF
  by_cases h : ∀ i : Fin 4, a i - 1 / 2 < p i ∧ p i < b i + 1 / 2
  · simp only [if_pos h]
    exact (((lipschitzWith_aff _ _).max (lipschitzWith_aff _ _)).max
      ((lipschitzWith_aff _ _).max (lipschitzWith_aff _ _))).weaken (by norm_num)
  · simp only [if_neg h]
    exact (LipschitzWith.const 100).weaken (by norm_num)

private lemma boxF_iff (a b : Fin 4 → ℝ) (p : R4) (hp_norm : ‖p‖ < 13)
    (σ : Fin 4 → ℝ) (hσ_pm : ∀ i, σ i = 1 ∨ σ i = -1)
    (hσ : ∀ i, σ i * σ i = 1)
    (hact : (∀ i : Fin 4, a i - 1 / 2 < p i ∧ p i < b i + 1 / 2) →
      ∀ i : Fin 4, (σ i = 1 → p i + 1 / 2 ≤ b i) ∧ (σ i = -1 → a i ≤ p i - 1 / 2)) :
    ∀ y ∈ Metric.ball p (1 / 2),
      y ∈ Box a b ↔
        boxF a b p σ (WithLp.toLp 2 fun j : Fin 3 => Qσ σ hσ y j.castSucc) <
          Qσ σ hσ y (Fin.last 3) := by
  intro y hy
  have hdist : ‖y - p‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hcoord : ∀ i : Fin 4, |y i - p i| < 1 / 2 := fun i =>
    (PiLp.norm_apply_le (y - p) i).trans_lt hdist
  have hynorm : ‖Qσ σ hσ y‖ < 14 := by
    rw [(Qσ σ hσ).norm_map y]
    have htri : ‖y‖ ≤ ‖y - p‖ + ‖p‖ := by
      simpa using norm_add_le (y - p) p
    linarith
  have hy_last : Qσ σ hσ y (Fin.last 3) < 100 := by
    have h1 := PiLp.norm_apply_le (Qσ σ hσ y) (Fin.last 3)
    have h2 : Qσ σ hσ y (Fin.last 3) ≤ ‖Qσ σ hσ y‖ :=
      (le_abs_self _).trans h1
    linarith
  dsimp [boxF]
  by_cases ha : ∀ i : Fin 4, a i - 1 / 2 < p i ∧ p i < b i + 1 / 2
  · rw [if_pos ha]
    have hside := hact ha
    have hiff : ∀ i : Fin 4, (a i < y i ∧ y i < b i) ↔
        aff i (if σ i = 1 then a i else -b i)
          (WithLp.toLp 2 fun j : Fin 3 => Qσ σ hσ y j.castSucc) <
          Qσ σ hσ y (Fin.last 3) := by
      intro i
      rw [← aff_iff σ hσ y i]
      have hci := abs_lt.mp (hcoord i)
      rcases hσ_pm i with h1 | hm1
      · rw [h1, if_pos rfl, one_mul]
        have hpb := (hside i).1 h1
        constructor
        · intro h; exact h.1
        · intro h; exact ⟨h, by linarith⟩
      · rw [hm1, if_neg (by norm_num)]
        have hap := (hside i).2 hm1
        constructor
        · intro h; linarith
        · intro h; exact ⟨by linarith, by linarith⟩
    have hall : (∀ i : Fin 4, a i < y i ∧ y i < b i) ↔
        ((a 0 < y 0 ∧ y 0 < b 0) ∧ (a 1 < y 1 ∧ y 1 < b 1) ∧
         (a 2 < y 2 ∧ y 2 < b 2) ∧ (a 3 < y 3 ∧ y 3 < b 3)) :=
      ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => by fin_cases i <;> assumption⟩
    change (∀ i : Fin 4, a i < y i ∧ y i < b i) ↔ _
    rw [hall, hiff 0, hiff 1, hiff 2, hiff 3]
    simp only [max_lt_iff]
    tauto
  · rw [if_neg ha]
    push Not at ha
    constructor
    · intro hyb
      exfalso
      rcases ha with ⟨i, hi⟩
      have hci := abs_lt.mp (hcoord i)
      have hyi := hyb i
      linarith [hi (by linarith)]
    · intro hlt
      exfalso
      rw [show (Fin.last 3 : Fin 4) = 3 from rfl] at hy_last
      linarith

private lemma isLipschitzDomain_X : IsLipschitzDomain X := by
  refine ⟨((isOpen_box a1 b1).union (isOpen_box a2 b2)).union (isOpen_box a3 b3),
    isConnected_X, ?_⟩
  intro p hp
  have hp_cl : p ∈ closure X := hp.1
  have hp_box : p ∈ closure (Box a1 b1) ∨ p ∈ closure (Box a2 b2) ∨ p ∈ closure (Box a3 b3) := by
    simpa [X, closure_union, or_assoc] using hp_cl
  have hp_norm : ‖p‖ < 13 := by
    have hbd : ∀ a b : Fin 4 → ℝ, (∀ i, |a i| ≤ 6 ∧ |b i| ≤ 6) →
        p ∈ closure (Box a b) → ‖p‖ < 13 := by
      intro a b hab hpb
      have hmem := box_closure_sub a b hpb
      have hsq : ‖p‖ ^ 2 < 169 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hcomp : ∀ i : Fin 4, ‖p i‖ ^ 2 ≤ 36 := by
          intro i
          have h1 := hmem i
          have h2 := hab i
          rw [Real.norm_eq_abs, sq_abs]
          have ha : -6 ≤ p i := by linarith [(abs_le.mp h2.1).1]
          have hb : p i ≤ 6 := by linarith [(abs_le.mp h2.2).2]
          nlinarith
        calc ∑ i : Fin 4, ‖p i‖ ^ 2
            ≤ ∑ _i : Fin 4, (36 : ℝ) := Finset.sum_le_sum fun i _ => hcomp i
          _ = 144 := by norm_num
          _ < 169 := by norm_num
      nlinarith [norm_nonneg p]
    rcases hp_box with h1 | h2 | h3
    · exact hbd a1 b1 (fun i => by fin_cases i <;> (dsimp [a1, b1]; norm_num)) h1
    · exact hbd a2 b2 (fun i => by fin_cases i <;> (dsimp [a2, b2]; norm_num)) h2
    · exact hbd a3 b3 (fun i => by fin_cases i <;> (dsimp [a3, b3]; norm_num)) h3
  let σ : Fin 4 → ℝ := ![
    if p 0 < -1 then 1 else if 1 < p 0 then -1 else if p 3 ≤ 3 then -1 else 1,
    if p 1 < 2 then 1 else -1,
    if p 2 < 0 then 1 else -1,
    if p 3 < 1 then 1 else if p 3 < 3 then -1 else if p 3 < 5 then 1 else -1]
  have hσ_pm : ∀ i, σ i = 1 ∨ σ i = -1 := by
    intro i
    fin_cases i <;> dsimp [σ] <;> split_ifs <;> simp
  have hσ : ∀ i, σ i * σ i = 1 := by
    intro i
    rcases hσ_pm i with h | h <;> rw [h] <;> norm_num
  have hact1 : (∀ i : Fin 4, a1 i - 1 / 2 < p i ∧ p i < b1 i + 1 / 2) →
      ∀ i : Fin 4, (σ i = 1 → p i + 1 / 2 ≤ b1 i) ∧ (σ i = -1 → a1 i ≤ p i - 1 / 2) := by
    intro h i
    have hi := h i
    have h0 := h 0; have h3 := h 3
    fin_cases i <;> dsimp [σ, a1, b1] at hi h0 h3 ⊢
    · split_ifs with c1 c2 c3
      · constructor <;> intro hs <;> linarith
      · constructor <;> intro hs <;> linarith [hi.2]
      · constructor <;> intro hs <;> linarith
      · exfalso; linarith [h3.2]
    · split_ifs <;> constructor <;> intro hs <;> linarith
    · split_ifs <;> constructor <;> intro hs <;> linarith
    · split_ifs with c1 c2 c3 <;> constructor <;> intro hs <;> linarith
  have hact2 : (∀ i : Fin 4, a2 i - 1 / 2 < p i ∧ p i < b2 i + 1 / 2) →
      ∀ i : Fin 4, (σ i = 1 → p i + 1 / 2 ≤ b2 i) ∧ (σ i = -1 → a2 i ≤ p i - 1 / 2) := by
    intro h i
    have hi := h i
    have h3 := h 3
    fin_cases i <;> dsimp [σ, a2, b2] at hi h3 ⊢
    · split_ifs with c1 c2 c3
      · exfalso; linarith [hi.1]
      · constructor <;> intro hs <;> linarith
      · exfalso; linarith [h3.1]
      · constructor <;> intro hs <;> linarith
    · split_ifs <;> constructor <;> intro hs <;> linarith
    · split_ifs <;> constructor <;> intro hs <;> linarith
    · split_ifs with c1 c2 c3
      · exfalso; linarith [hi.1]
      · exfalso; linarith [hi.1]
      · constructor <;> intro hs <;> linarith
      · constructor <;> intro hs <;> linarith
  have hact3 : (∀ i : Fin 4, a3 i - 1 / 2 < p i ∧ p i < b3 i + 1 / 2) →
      ∀ i : Fin 4, (σ i = 1 → p i + 1 / 2 ≤ b3 i) ∧ (σ i = -1 → a3 i ≤ p i - 1 / 2) := by
    intro h i
    have hi := h i
    fin_cases i <;> dsimp [σ, a3, b3] at hi ⊢
    · split_ifs <;> constructor <;> intro hs <;> linarith
    · split_ifs <;> constructor <;> intro hs <;> linarith
    · split_ifs <;> constructor <;> intro hs <;> linarith
    · split_ifs <;> constructor <;> intro hs <;> linarith
  let F : R3 → ℝ := fun u => min (min (boxF a1 b1 p σ u) (boxF a2 b2 p σ u)) (boxF a3 b3 p σ u)
  have hF_lip : LipschitzWith 3 F :=
    (((lipschitzWith_boxF a1 b1 p σ).min (lipschitzWith_boxF a2 b2 p σ)).min
      (lipschitzWith_boxF a3 b3 p σ)).weaken (by norm_num)
  refine ⟨1 / 2, by norm_num, F, 3, hF_lip, Qσ σ hσ, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hyX, hyb⟩
    refine ⟨?_, hyb⟩
    dsimp [F]
    simp only [min_lt_iff]
    rcases hyX with (hy1 | hy2) | hy3
    · left; left; exact (boxF_iff a1 b1 p hp_norm σ hσ_pm hσ hact1 y hyb).mp hy1
    · left; right; exact (boxF_iff a2 b2 p hp_norm σ hσ_pm hσ hact2 y hyb).mp hy2
    · right; exact (boxF_iff a3 b3 p hp_norm σ hσ_pm hσ hact3 y hyb).mp hy3
  · rintro ⟨hyF, hyb⟩
    refine ⟨?_, hyb⟩
    dsimp [F] at hyF
    simp only [min_lt_iff] at hyF
    rcases hyF with (h1 | h2) | h3
    · left; left; exact (boxF_iff a1 b1 p hp_norm σ hσ_pm hσ hact1 y hyb).mpr h1
    · left; right; exact (boxF_iff a2 b2 p hp_norm σ hσ_pm hσ hact2 y hyb).mpr h2
    · right; exact (boxF_iff a3 b3 p hp_norm σ hσ_pm hσ hact3 y hyb).mpr h3

private def Wmat : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j => if i.val = j.val then 1 else 0

private lemma Wmat_orth : Wmat.transpose * Wmat = 1 := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [Wmat, Matrix.mul_apply, Fin.sum_univ_four]

private noncomputable def proj (x : R4) : R3 :=
  WithLp.toLp 2 (Wmat.transpose.mulVec (WithLp.ofLp x))

private lemma proj_apply (x : R4) (j : Fin 3) : proj x j = x j.castSucc := by
  dsimp [proj]
  change Wmat.transpose.mulVec x.ofLp j = x j.castSucc
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Wmat,
    Matrix.of_apply, Fin.sum_univ_four]
  fin_cases j <;> simp

private lemma not_isLipschitzDomain_Y (Y : Set R3)
    (hpos_mem : ∀ t : ℝ, 0 < t → t < 1 → WithLp.toLp 2 ![t, 0, 0] ∈ Y)
    (hneg_mem : ∀ t : ℝ, 0 < t → t < 1 → WithLp.toLp 2 ![-t, 0, 0] ∈ Y)
    (hzero_avoid : ∀ y ∈ Y ∩ Metric.ball (0 : R3) 1, y 0 ≠ 0) :
    ¬ IsLipschitzDomain Y := by
  intro hY
  have hzero_not_mem : (0 : R3) ∉ Y := fun h0 =>
    hzero_avoid 0 ⟨h0, Metric.mem_ball_self zero_lt_one⟩ rfl
  have hzero_cl : (0 : R3) ∈ closure Y := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t := min (ε / 2) (1 / 2)
    have ht0 : 0 < t := lt_min (by positivity) (by norm_num)
    have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨WithLp.toLp 2 ![t, 0, 0], hpos_mem t ht0 ht1, ?_⟩
    rw [dist_zero_left]
    have hnorm : ‖WithLp.toLp 2 ![t, 0, 0]‖ = t := by
      rw [← sq_eq_sq₀ (norm_nonneg _) ht0.le, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
    rw [hnorm]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hzero_fr : (0 : R3) ∈ frontier Y :=
    ⟨hzero_cl, fun h0 => hzero_not_mem (interior_subset h0)⟩
  obtain ⟨r, hr0, F, K, hF_lip, Q, hQ⟩ := hY.2.2 0 hzero_fr
  have hF0 : F 0 = 0 := by
    have hF_nonneg : 0 ≤ F 0 := by
      by_contra hlt
      push Not at hlt
      have h0_mem : (0 : R3) ∈ Y ∩ Metric.ball (0 : R3) r := by
        rw [hQ]
        refine ⟨?_, Metric.mem_ball_self hr0⟩
        simpa [show (WithLp.toLp 2 fun _ : Fin 2 => (0 : ℝ)) = 0 from rfl] using hlt
      exact hzero_not_mem h0_mem.1
    have hF_nonpos : F 0 ≤ 0 := by
      by_contra hgt
      push Not at hgt
      have hcont : Continuous fun y : R3 =>
          Q y (Fin.last 2) - F (WithLp.toLp 2 fun i : Fin 2 => Q y i.castSucc) :=
        (by fun_prop : Continuous fun y : R3 => Q y (Fin.last 2)).sub
          (hF_lip.continuous.comp (by fun_prop))
      have h0_lt : (Q 0 (Fin.last 2) - F (WithLp.toLp 2 fun i : Fin 2 => Q 0 i.castSucc)) < 0 := by
        simp [show (WithLp.toLp 2 fun _ : Fin 2 => (0 : ℝ)) = 0 from rfl]
        linarith
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
        (-(Q 0 (Fin.last 2) - F (WithLp.toLp 2 fun i : Fin 2 => Q 0 i.castSucc))) (by linarith)
      let t := min (min (δ / 2) (r / 2)) (1 / 2)
      have ht0 : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
      have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
      let y := WithLp.toLp 2 ![t, 0, 0]
      have hynorm : ‖y‖ = t := by
        rw [← sq_eq_sq₀ (norm_nonneg _) ht0.le, EuclideanSpace.norm_sq_eq]
        simp [y, Fin.sum_univ_three]
      have hy_r : y ∈ Metric.ball (0 : R3) r := by
        rw [Metric.mem_ball, dist_zero_right, hynorm]
        exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
      have hy_δ : dist y 0 < δ := by
        rw [dist_zero_right, hynorm]
        exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
      have hval := hδ hy_δ
      rw [Real.dist_eq, abs_lt] at hval
      have hy_in : y ∈ Y ∩ Metric.ball (0 : R3) r := ⟨hpos_mem t ht0 ht1, hy_r⟩
      rw [hQ] at hy_in
      have hyF := hy_in.1
      dsimp at hyF
      rw [show (2 : Fin 3) = Fin.last 2 from rfl] at hyF
      linarith [hval.2]
    exact le_antisymm hF_nonpos hF_nonneg
  let r' : ℝ := min r 1
  have hr' : 0 < r' := lt_min hr0 zero_lt_one
  let v : R3 := Q.symm (WithLp.toLp 2 ![0, 0, 1])
  have hv_norm : ‖v‖ = 1 := by
    rw [Q.symm.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  have hv_mem : (r' / 2) • v ∈ Y ∩ Metric.ball (0 : R3) 1 := by
    have hbr : (r' / 2) • v ∈ Metric.ball (0 : R3) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        hv_norm, mul_one]
      exact (div_lt_self hr' one_lt_two).trans_le (min_le_left r 1)
    have hb1 : (r' / 2) • v ∈ Metric.ball (0 : R3) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        hv_norm, mul_one]
      exact (div_lt_self hr' one_lt_two).trans_le (min_le_right r 1)
    have hY_mem : (r' / 2) • v ∈ Y ∩ Metric.ball (0 : R3) r := by
      rw [hQ]
      refine ⟨?_, hbr⟩
      change F (WithLp.toLp 2 fun i : Fin 2 => Q ((r' / 2) • v) i.castSucc) <
        Q ((r' / 2) • v) (Fin.last 2)
      have hQv : Q ((r' / 2) • v) = (r' / 2) • WithLp.toLp 2 ![0, 0, 1] := by
        rw [Q.map_smul]; simp [v]
      have hzero_arg : (WithLp.toLp 2 fun i : Fin 2 => Q ((r' / 2) • v) i.castSucc) = 0 := by
        ext i; fin_cases i <;> simp [hQv]
      rw [hzero_arg, hF0]
      simp [hQv]
      positivity
    exact ⟨hY_mem.1, hb1⟩
  have hv0 : v 0 ≠ 0 := by
    intro h0
    have := hzero_avoid ((r' / 2) • v) hv_mem
    simp [h0] at this
  let w : R3 := if 0 < v 0 then WithLp.toLp 2 ![1, 0, 0] else WithLp.toLp 2 ![-1, 0, 0]
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]; split_ifs <;>
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three]
  have hbw : ⟪v, w⟫ = |v 0| := by
    dsimp [w]
    split_ifs with hpv
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [abs_of_pos hpv]
    · rw [PiLp.inner_apply, Fin.sum_univ_three]
      have hnv : v 0 < 0 := lt_of_le_of_ne (not_lt.mp hpv) hv0
      simp [abs_of_neg hnv]
  let b : ℝ := Q w (Fin.last 2)
  have hb_eq : b = |v 0| := by
    have hin : ⟪WithLp.toLp 2 ![0, 0, 1], Q w⟫ = ⟪v, w⟫ := by
      simpa [v] using Q.inner_map_map v w
    rw [hbw] at hin
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hin
    simpa [b, Fin.last] using hin
  have hb_pos : 0 < b := hb_eq.symm ▸ abs_pos.mpr hv0
  have hub : Q w 0 ^ 2 + Q w 1 ^ 2 + b ^ 2 = 1 := by
    have hQw : ‖Q w‖ = 1 := by rw [Q.norm_map, hw_norm]
    have hsq := congr_arg (fun z => z ^ 2) hQw
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Fin.sum_univ_three, b, Fin.last] using hsq
  have hneg_w : ∀ t : ℝ, 0 < t → t < 1 → (-t) • w ∈ Y := by
    intro t ht0 ht1
    dsimp [w]
    split_ifs
    · convert hneg_mem t ht0 ht1 using 1
      ext j; fin_cases j <;> simp
    · convert hpos_mem t ht0 ht1 using 1
      ext j; fin_cases j <;> simp
  have hu_pos : 0 < Q w 0 ^ 2 + Q w 1 ^ 2 := by
    by_contra hle
    have h00_0 : Q w 0 = 0 := by nlinarith [sq_nonneg (Q w 0), sq_nonneg (Q w 1)]
    have h00_1 : Q w 1 = 0 := by nlinarith [sq_nonneg (Q w 0), sq_nonneg (Q w 1)]
    have hb_sq : b ^ 2 = 1 := by
      rw [h00_0, h00_1] at hub
      linarith
    have hb1 : b = 1 := by nlinarith [hb_pos]
    let t0 := r' / 2
    have ht0 : 0 < t0 := by positivity
    have ht1 : t0 < 1 := (div_lt_self hr' one_lt_two).trans_le (min_le_right r 1)
    have hmem : (-t0) • w ∈ Y ∩ Metric.ball (0 : R3) r := by
      refine ⟨hneg_w t0 ht0 ht1, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_neg, Real.norm_of_nonneg ht0.le,
        hw_norm, mul_one]
      exact (div_lt_self hr' one_lt_two).trans_le (min_le_left r 1)
    rw [hQ] at hmem
    have hmem1 := hmem.1
    have hQneg : Q ((-t0) • w) = (-t0) • Q w := Q.map_smul (-t0) w
    have hFneg : F (WithLp.toLp 2 fun i : Fin 2 => Q ((-t0) • w) i.castSucc) = 0 := by
      rw [show (WithLp.toLp 2 fun i : Fin 2 => Q ((-t0) • w) i.castSucc) = 0 by
        ext i; fin_cases i <;> simp [h00_0, h00_1]]
      exact hF0
    change F (WithLp.toLp 2 fun i : Fin 2 => Q ((-t0) • w) i.castSucc) <
      Q ((-t0) • w) (Fin.last 2) at hmem1
    rw [hFneg, hQneg] at hmem1
    have hQlast : ((-t0) • Q w) (Fin.last 2) = -t0 := by
      change -t0 * b = -t0
      rw [hb1, mul_one]
    rw [hQlast] at hmem1
    linarith
  let t : ℝ := min (r' / (4 * ((K : ℝ) + 1))) (b * r' / 4)
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have htr : t < r' / 2 := by
    have h1 : t ≤ r' / (4 * ((K : ℝ) + 1)) := min_le_left _ _
    have h2 : r' / (4 * ((K : ℝ) + 1)) ≤ r' / 4 := by
      gcongr
      linarith [show (0 : ℝ) ≤ K from K.coe_nonneg]
    linarith
  have ht1 : t < 1 := htr.trans_le ((div_le_self hr'.le one_le_two).trans (min_le_right r 1))
  have hneg_in : (-t) • w ∈ Y ∩ Metric.ball (0 : R3) r := by
    refine ⟨hneg_w t ht0 ht1, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_neg, Real.norm_of_nonneg ht0.le,
      hw_norm, mul_one]
    exact htr.trans_le ((div_le_self hr'.le one_le_two).trans (min_le_left r 1))
  rw [hQ] at hneg_in
  have hF_neg : F (WithLp.toLp 2 fun i : Fin 2 => (-t) * Q w i.castSucc) < -t * b := by
    simpa [Q.map_smul, b] using hneg_in.1
  let ys : ℝ → R3 := fun s =>
    Q.symm (WithLp.toLp 2 ![-t * Q w 0, -t * Q w 1, 0] + s • WithLp.toLp 2 ![0, 0, 1])
  let g : ℝ → ℝ := fun s => ⟪ys s, w⟫
  have hg_cont : Continuous g := by
    have hys : Continuous ys := Q.symm.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
    exact hys.inner continuous_const
  have hQys : ∀ s : ℝ, Q (ys s) = WithLp.toLp 2 ![-t * Q w 0, -t * Q w 1, s] := by
    intro s
    dsimp [ys]
    rw [Q.apply_symm_apply]
    ext i
    fin_cases i <;> simp
  have hg_val : ∀ s : ℝ, g s = -t * (Q w 0 ^ 2 + Q w 1 ^ 2) + s * b := by
    intro s
    have hin : ⟪ys s, w⟫ = ⟪Q (ys s), Q w⟫ := (Q.inner_map_map (ys s) w).symm
    dsimp [g]
    rw [hin, hQys s, PiLp.inner_apply, Fin.sum_univ_three]
    simp [b, Fin.last]
    ring
  have hg0 : g 0 < 0 := by
    rw [hg_val]
    nlinarith
  have hgr : 0 < g (r' / 2) := by
    rw [hg_val]
    have htb : t ≤ b * r' / 4 := min_le_right _ _
    have hu_le : Q w 0 ^ 2 + Q w 1 ^ 2 ≤ 1 := by linarith [sq_nonneg b]
    nlinarith
  have hIVT := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ r' / 2) hg_cont.continuousOn
    ⟨hg0.le, hgr.le⟩
  obtain ⟨s, hs_mem, hgs⟩ := hIVT
  have hys_norm : ‖ys s‖ < r' := by
    rw [← Q.norm_map (ys s), hQys s]
    have hsq : ‖WithLp.toLp 2 ![-t * Q w 0, -t * Q w 1, s]‖ ^ 2 < r' ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp_rw [Real.norm_eq_abs, sq_abs]
      change (-t * Q w 0) ^ 2 + (-t * Q w 1) ^ 2 + s ^ 2 < r' ^ 2
      have h1 : (-t * Q w 0) ^ 2 + (-t * Q w 1) ^ 2 = t ^ 2 * (Q w 0 ^ 2 + Q w 1 ^ 2) := by ring
      have hu_le : Q w 0 ^ 2 + Q w 1 ^ 2 ≤ 1 := by linarith [sq_nonneg b]
      have htsq : t ^ 2 < (r' / 2) ^ 2 := (sq_lt_sq₀ ht0.le (by positivity)).mpr htr
      have hssq : s ^ 2 ≤ (r' / 2) ^ 2 := (sq_le_sq₀ hs_mem.1 (by positivity)).mpr hs_mem.2
      have hprod : (-t * Q w 0) ^ 2 + (-t * Q w 1) ^ 2 ≤ t ^ 2 := by
        rw [h1]
        exact mul_le_of_le_one_right (sq_nonneg t) hu_le
      calc (-t * Q w 0) ^ 2 + (-t * Q w 1) ^ 2 + s ^ 2
          ≤ t ^ 2 + (r' / 2) ^ 2 := add_le_add hprod hssq
        _ < (r' / 2) ^ 2 + (r' / 2) ^ 2 := by linarith [htsq]
        _ < r' ^ 2 := by nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) hr'.le).mp hsq
  have hys_ball_r : ys s ∈ Metric.ball (0 : R3) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hys_norm.trans_le (min_le_left r 1)
  have hys_ball_1 : ys s ∈ Metric.ball (0 : R3) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hys_norm.trans_le (min_le_right r 1)
  have hys_Y : ys s ∈ Y ∩ Metric.ball (0 : R3) r := by
    rw [hQ]
    refine ⟨?_, hys_ball_r⟩
    change F (WithLp.toLp 2 fun i : Fin 2 => Q (ys s) i.castSucc) < Q (ys s) (Fin.last 2)
    have harg : (WithLp.toLp 2 fun i : Fin 2 => Q (ys s) i.castSucc) =
        WithLp.toLp 2 fun i : Fin 2 => (-t) * Q w i.castSucc := by
      ext i; fin_cases i <;> simp [hQys s]
    rw [harg]
    have hlast : Q (ys s) (Fin.last 2) = s := by simp [hQys s]
    rw [hlast]
    have hnb : -t * b < 0 := by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos ht0 hb_pos)
    exact hF_neg.trans (hnb.trans_le hs_mem.1)
  have hys_zero : ys s 0 = 0 := by
    dsimp [g] at hgs
    dsimp [w] at hgs
    split_ifs at hgs
    · rw [PiLp.inner_apply, Fin.sum_univ_three] at hgs
      simpa using hgs
    · rw [PiLp.inner_apply, Fin.sum_univ_three] at hgs
      simp at hgs
      exact hgs
  exact hzero_avoid (ys s) ⟨hys_Y.1, hys_ball_1⟩ hys_zero

theorem disproof :
    ¬ (∀ (n k : ℕ), 2 < k + 1 → k + 1 < n + 1 →
        ∀ X : Set (EuclideanSpace ℝ (Fin (n + 1))), IsLipschitzDomain X →
        ∀ W : Matrix (Fin (n + 1)) (Fin (k + 1)) ℝ, W.transpose * W = 1 →
          IsLipschitzDomain ((fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
            (WithLp.toLp 2 (W.transpose.mulVec (WithLp.ofLp x)) : EuclideanSpace ℝ (Fin (k + 1)))) ''
              X)) := by
  intro h
  have hY : IsLipschitzDomain (proj '' X) :=
    h 3 2 (by norm_num) (by norm_num) X isLipschitzDomain_X Wmat Wmat_orth
  let Y : Set R3 := proj '' X
  have hpos_mem : ∀ t : ℝ, 0 < t → t < 1 → WithLp.toLp 2 ![t, 0, 0] ∈ Y := by
    intro t ht0 ht1
    refine ⟨WithLp.toLp 2 ![t, 0, 0, 5], ?_, ?_⟩
    · left; right
      intro i
      fin_cases i <;> simp [a2, b2] <;> (constructor <;> linarith)
    · ext j
      rw [proj_apply]
      fin_cases j <;> simp
  have hneg_mem : ∀ t : ℝ, 0 < t → t < 1 → WithLp.toLp 2 ![-t, 0, 0] ∈ Y := by
    intro t ht0 ht1
    refine ⟨WithLp.toLp 2 ![-t, 0, 0, 1], ?_, ?_⟩
    · left; left
      intro i
      fin_cases i <;> simp [a1, b1] <;> (constructor <;> linarith)
    · ext j
      rw [proj_apply]
      fin_cases j <;> simp
  have hzero_avoid : ∀ y ∈ Y ∩ Metric.ball (0 : R3) 1, y 0 ≠ 0 := by
    rintro y ⟨⟨x, hx, rfl⟩, hyb⟩ hy0
    rw [proj_apply, show (Fin.castSucc 0 : Fin 4) = 0 from rfl] at hy0
    have hnorm : |x 1| < 1 := by
      have hdist : ‖proj x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hyb
      have h1 := PiLp.norm_apply_le (proj x) 1
      rw [proj_apply, Real.norm_eq_abs, show (Fin.castSucc 1 : Fin 4) = 1 from rfl] at h1
      linarith
    rcases hx with (hx1 | hx2) | hx3
    · have h0 := (hx1 0).2; dsimp [b1] at h0; linarith
    · have h0 := (hx2 0).1; dsimp [a2] at h0; linarith
    · have h1 := (hx3 1).1; dsimp [a3] at h1; linarith [(abs_lt.mp hnorm).2]
  exact not_isLipschitzDomain_Y Y hpos_mem hneg_mem hzero_avoid hY

end OMA.P_mo_337540

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337540.main) := OMA.P_mo_337540.disproof
