import OMAStatements.S_mo_272639

open MeasureTheory

namespace OMA.Proof_mo_272639

noncomputable def mJ : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) (volume : Measure ℝ)

lemma mJ_finite : IsFiniteMeasure mJ := by
  constructor
  have hemb : MeasurableEmbedding (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [mJ, hemb.comap_apply, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num

noncomputable def shear (q : ℚ) (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
  if _ : (p.1 : ℝ) < 1 ∧ (p.2 : ℝ) < 1 then
    (⟨Int.fract ((p.1 : ℝ) + (q : ℝ) * (p.2 : ℝ)),
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, p.2)
  else p

noncomputable def shearInv (q : ℚ) (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
  if _ : (p.1 : ℝ) < 1 ∧ (p.2 : ℝ) < 1 then
    (⟨Int.fract ((p.1 : ℝ) - (q : ℝ) * (p.2 : ℝ)),
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, p.2)
  else p

lemma fract_add_cancel_right (x a : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Int.fract (Int.fract (x + a) - a) = x := by
  have h : Int.fract (x + a) - a = x - ↑⌊x + a⌋ := by
    rw [Int.fract]; ring
  rw [h, Int.fract_sub_intCast, Int.fract_eq_self.mpr ⟨hx0, hx1⟩]

lemma fract_sub_cancel_right (x a : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Int.fract (Int.fract (x - a) + a) = x := by
  have h : Int.fract (x - a) + a = x - ↑⌊x - a⌋ := by
    rw [Int.fract]; ring
  rw [h, Int.fract_sub_intCast, Int.fract_eq_self.mpr ⟨hx0, hx1⟩]

lemma shear_bijective (q : ℚ) : Function.Bijective (shear q) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨shearInv q, ?_, ?_⟩
  · intro ⟨u, v⟩
    by_cases h : (u : ℝ) < 1 ∧ (v : ℝ) < 1
    · have h' : (⟨Int.fract ((u : ℝ) + (q : ℝ) * (v : ℝ)),
          Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : Set.Icc (0 : ℝ) 1).1 < 1 ∧ (v : ℝ) < 1 :=
        ⟨Int.fract_lt_one _, h.2⟩
      simp only [shear, shearInv, dif_pos h, dif_pos h']
      ext <;> simp only
      exact fract_add_cancel_right (u : ℝ) ((q : ℝ) * (v : ℝ)) u.2.1 h.1
    · simp only [shear, shearInv, dif_neg h]
  · intro ⟨x, y⟩
    by_cases h : (x : ℝ) < 1 ∧ (y : ℝ) < 1
    · have h' : (⟨Int.fract ((x : ℝ) - (q : ℝ) * (y : ℝ)),
          Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : Set.Icc (0 : ℝ) 1).1 < 1 ∧ (y : ℝ) < 1 :=
        ⟨Int.fract_lt_one _, h.2⟩
      simp only [shearInv, shear, dif_pos h, dif_pos h']
      ext <;> simp only
      exact fract_sub_cancel_right (x : ℝ) ((q : ℝ) * (y : ℝ)) x.2.1 h.1
    · simp only [shearInv, shear, dif_neg h]

lemma shear_measurable (q : ℚ) : Measurable (shear q) := by
  have hcond : MeasurableSet
      {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (p.1 : ℝ) < 1 ∧ (p.2 : ℝ) < 1} :=
    (measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const).inter
      (measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const)
  refine Measurable.ite hcond ?_ measurable_id
  refine Measurable.prodMk ?_ measurable_snd
  refine Measurable.subtype_mk ?_
  exact measurable_fract.comp ((measurable_subtype_coe.comp measurable_fst).add
    (measurable_const.mul (measurable_subtype_coe.comp measurable_snd)))

lemma volume_Ico_fract_add (c : ℝ) {B : Set ℝ} (hBm : MeasurableSet B) (hB : B ⊆ Set.Ico 0 1) :
    volume {u ∈ Set.Ico (0 : ℝ) 1 | Int.fract (u + c) ∈ B} = volume B := by
  let r := Int.fract c
  have hr0 : 0 ≤ r := Int.fract_nonneg c
  have hr1 : r < 1 := Int.fract_lt_one c
  have hsplit_set :
      {u ∈ Set.Ico (0 : ℝ) 1 | Int.fract (u + c) ∈ B} =
        ((fun u => u + r) ⁻¹' (B ∩ Set.Ico r 1)) ∪
          ((fun u => u + (r - 1)) ⁻¹' (B ∩ Set.Ico 0 r)) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, huB⟩
      by_cases hlt : u < 1 - r
      · left
        have hfr : Int.fract (u + c) = u + r := by
          have hc : u + c = (u + r) + ↑⌊c⌋ := by dsimp [r]; rw [Int.fract]; ring
          rw [hc, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        rw [hfr] at huB
        exact ⟨huB, by linarith, by linarith⟩
      · right
        have hfr : Int.fract (u + c) = u + (r - 1) := by
          have hc : u + c = (u + (r - 1)) + ↑(⌊c⌋ + 1) := by
            dsimp [r]; rw [Int.fract]; push_cast; ring
          rw [hc, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        rw [hfr] at huB
        exact ⟨huB, by linarith, by linarith⟩
    · rintro (⟨huB, hur, hu1⟩ | ⟨huB, hu0, hur⟩)
      · have hu_mem : 0 ≤ u ∧ u < 1 := ⟨by linarith, by linarith⟩
        have hfr : Int.fract (u + c) = u + r := by
          have hc : u + c = (u + r) + ↑⌊c⌋ := by dsimp [r]; rw [Int.fract]; ring
          rw [hc, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        exact ⟨hu_mem, by rw [hfr]; exact huB⟩
      · have hu_mem : 0 ≤ u ∧ u < 1 := ⟨by linarith, by linarith⟩
        have hfr : Int.fract (u + c) = u + (r - 1) := by
          have hc : u + c = (u + (r - 1)) + ↑(⌊c⌋ + 1) := by
            dsimp [r]; rw [Int.fract]; push_cast; ring
          rw [hc, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        exact ⟨hu_mem, by rw [hfr]; exact huB⟩
  have hdisj1 : Disjoint
      ((fun u => u + r) ⁻¹' (B ∩ Set.Ico r 1))
      ((fun u => u + (r - 1)) ⁻¹' (B ∩ Set.Ico 0 r)) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico] at h1 h2
    linarith
  have hm1 : MeasurableSet (B ∩ Set.Ico r 1) := hBm.inter measurableSet_Ico
  have hm2 : MeasurableSet (B ∩ Set.Ico 0 r) := hBm.inter measurableSet_Ico
  have hmp1 : MeasurePreserving (fun u : ℝ => u + r) volume volume :=
    measurePreserving_add_right volume r
  have hmp2 : MeasurePreserving (fun u : ℝ => u + (r - 1)) volume volume :=
    measurePreserving_add_right volume (r - 1)
  have hBsplit : B = (B ∩ Set.Ico r 1) ∪ (B ∩ Set.Ico 0 r) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · intro hx
      have hx' := hB hx
      rcases lt_or_ge x r with hlt | hge
      · right; exact ⟨hx, hx'.1, hlt⟩
      · left; exact ⟨hx, hge, hx'.2⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj2 : Disjoint (B ∩ Set.Ico r 1) (B ∩ Set.Ico 0 r) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2.1, h2.2.2]
  rw [hsplit_set, measure_union hdisj1 (hm2.preimage (measurable_id.add_const _))]
  rw [hmp1.measure_preimage hm1.nullMeasurableSet, hmp2.measure_preimage hm2.nullMeasurableSet]
  rw [← measure_union hdisj2 hm2, ← hBsplit]

lemma shear_measurePreserving (q : ℚ) :
    MeasurePreserving (shear q) (mJ.prod mJ) (mJ.prod mJ) := by
  have : IsFiniteMeasure mJ := mJ_finite
  refine ⟨shear_measurable q, ?_⟩
  ext A hA
  rw [Measure.map_apply (shear_measurable q) hA]
  rw [Measure.prod_apply_symm (hA.preimage (shear_measurable q)), Measure.prod_apply_symm hA]
  refine lintegral_congr fun v => ?_
  by_cases hv : (v : ℝ) < 1
  · have hemb : MeasurableEmbedding (fun u : Set.Icc (0 : ℝ) 1 => (u : ℝ)) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hmA : MeasurableSet {u : Set.Icc (0 : ℝ) 1 | (u, v) ∈ A} :=
      hA.preimage (measurable_id.prodMk measurable_const)
    let B : Set ℝ := Subtype.val ''
      ({u : Set.Icc (0 : ℝ) 1 | (u, v) ∈ A} ∩ {u : Set.Icc (0 : ℝ) 1 | (u : ℝ) < 1})
    have hmB : MeasurableSet B :=
      hemb.measurableSet_image.mpr
        (hmA.inter (measurableSet_lt measurable_subtype_coe measurable_const))
    have hBsub : B ⊆ Set.Ico 0 1 := by
      rintro x ⟨u, ⟨_, hu1⟩, rfl⟩
      exact ⟨u.2.1, hu1⟩
    have h_eq_vol : mJ {u : Set.Icc (0 : ℝ) 1 | (u, v) ∈ A} = volume B := by
      have hsub1 :
          mJ {u : Set.Icc (0 : ℝ) 1 | (u, v) ∈ A ∧ (u : ℝ) < 1} =
            mJ {u : Set.Icc (0 : ℝ) 1 | (u, v) ∈ A} := by
        have hsplit : {u : Set.Icc (0 : ℝ) 1 | (u, v) ∈ A} =
            {u : Set.Icc (0 : ℝ) 1 | (u, v) ∈ A ∧ (u : ℝ) < 1} ∪
              {u : Set.Icc (0 : ℝ) 1 | (u, v) ∈ A ∧ (u : ℝ) = 1} := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · intro hu
            rcases lt_or_eq_of_le u.2.2 with hlt | heq
            · left; exact ⟨hu, hlt⟩
            · right; exact ⟨hu, heq⟩
          · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
        have hnull : mJ {u : Set.Icc (0 : ℝ) 1 | (u, v) ∈ A ∧ (u : ℝ) = 1} = 0 := by
          refine measure_mono_null (fun u hu => show u ∈ Subtype.val ⁻¹' ({1} : Set ℝ) from hu.2) ?_
          rw [mJ, hemb.comap_apply]
          exact eq_bot_iff.mpr ((measure_mono (Set.image_preimage_subset _ _)).trans (by simp))
        exact le_antisymm
          (measure_mono fun u hu => hu.1)
          (by rw [hsplit]; exact (measure_union_le _ _).trans (by rw [hnull, add_zero]))
      rw [← hsub1, mJ, hemb.comap_apply]
      rfl
    have h_eq_pre :
        mJ ((fun u => (u, v)) ⁻¹' (shear q ⁻¹' A)) =
          volume {u ∈ Set.Ico (0 : ℝ) 1 | Int.fract (u + (q : ℝ) * (v : ℝ)) ∈ B} := by
      have hmS : MeasurableSet ((fun u => (u, v)) ⁻¹' (shear q ⁻¹' A)) :=
        (hA.preimage (shear_measurable q)).preimage (measurable_id.prodMk measurable_const)
      have hsub1 :
          mJ {u : Set.Icc (0 : ℝ) 1 | shear q (u, v) ∈ A ∧ (u : ℝ) < 1} =
            mJ ((fun u => (u, v)) ⁻¹' (shear q ⁻¹' A)) := by
        have hsplit : ((fun u => (u, v)) ⁻¹' (shear q ⁻¹' A)) =
            {u : Set.Icc (0 : ℝ) 1 | shear q (u, v) ∈ A ∧ (u : ℝ) < 1} ∪
              {u : Set.Icc (0 : ℝ) 1 | shear q (u, v) ∈ A ∧ (u : ℝ) = 1} := by
          ext u
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · intro hu
            rcases lt_or_eq_of_le u.2.2 with hlt | heq
            · left; exact ⟨hu, hlt⟩
            · right; exact ⟨hu, heq⟩
          · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
        have hnull : mJ {u : Set.Icc (0 : ℝ) 1 | shear q (u, v) ∈ A ∧ (u : ℝ) = 1} = 0 := by
          refine measure_mono_null (fun u hu => show u ∈ Subtype.val ⁻¹' ({1} : Set ℝ) from hu.2) ?_
          rw [mJ, hemb.comap_apply]
          exact eq_bot_iff.mpr ((measure_mono (Set.image_preimage_subset _ _)).trans (by simp))
        exact le_antisymm
          (measure_mono fun u hu => hu.1)
          (by rw [hsplit]; exact (measure_union_le _ _).trans (by rw [hnull, add_zero]))
      rw [← hsub1, mJ, hemb.comap_apply]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, B, Set.mem_inter_iff]
      constructor
      · rintro ⟨u, ⟨huA, hu1⟩, rfl⟩
        refine ⟨⟨u.2.1, hu1⟩, ?_⟩
        have huv : (u : ℝ) < 1 ∧ (v : ℝ) < 1 := ⟨hu1, hv⟩
        simp only [shear, dif_pos huv] at huA
        refine ⟨⟨Int.fract ((u : ℝ) + (q : ℝ) * (v : ℝ)),
            Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨huA, Int.fract_lt_one _⟩, rfl⟩
      · rintro ⟨⟨hx0, hx1⟩, w, ⟨hwA, hw1⟩, hwx⟩
        refine ⟨⟨x, hx0, hx1.le⟩, ⟨?_, hx1⟩, rfl⟩
        have hxv : (⟨x, hx0, hx1.le⟩ : Set.Icc (0 : ℝ) 1).1 < 1 ∧ (v : ℝ) < 1 := ⟨hx1, hv⟩
        simp only [shear, dif_pos hxv]
        have hweq : (⟨Int.fract (x + (q : ℝ) * (v : ℝ)),
            Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ : Set.Icc (0 : ℝ) 1) = w := by
          ext; exact hwx.symm
        rwa [hweq]
    rw [h_eq_pre, volume_Ico_fract_add ((q : ℝ) * (v : ℝ)) hmB hBsub]
    exact h_eq_vol.symm
  · have heq : ((fun u => (u, v)) ⁻¹' (shear q ⁻¹' A)) = ((fun u => (u, v)) ⁻¹' A) := by
      ext u
      simp only [Set.mem_preimage, shear]
      rw [dif_neg (fun h => hv h.2)]
    rw [heq]

lemma exists_rational_avoiding_support {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℚ ℝ)
    (F₁ : Finset ι) (x y : ℝ) :
    ∃ q : ℚ, ((b.repr x).support ∪ (b.repr y).support) \ F₁ ⊆ (b.repr (y - (q : ℝ) * x)).support := by
  let F := ((b.repr x).support ∪ (b.repr y).support) \ F₁
  let bad : Finset ℚ := F.image (fun i => b.repr y i / b.repr x i)
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset bad
  refine ⟨q, fun i hi => ?_⟩
  rw [Finsupp.mem_support_iff]
  have hiF : i ∈ (b.repr x).support ∪ (b.repr y).support := (Finset.mem_sdiff.mp hi).1
  have hsmul : (q : ℝ) * x = q • x := (Rat.smul_def q x).symm
  rw [hsmul, map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hx : b.repr x i = 0
  · have hy : b.repr y i ≠ 0 := by
      rcases Finset.mem_union.mp hiF with h1 | h2
      · exact absurd hx (Finsupp.mem_support_iff.mp h1)
      · exact Finsupp.mem_support_iff.mp h2
    simp [hx, hy]
  · intro hzero
    apply hq
    refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
    have hmul : q * b.repr x i = b.repr y i := by linarith
    field_simp [hx]
    linarith

lemma countable_support_subset {ι : Type*} (b : Module.Basis ι ℚ ℝ) (S₀ : Finset ι) :
    Set.Countable {x : ℝ | (b.repr x).support ⊆ S₀} := by
  rw [← Set.countable_coe_iff]
  refine Function.Injective.countable (f := fun x : {x : ℝ | (b.repr x).support ⊆ S₀} =>
      fun i : S₀ => b.repr x.1 i.1) ?_
  intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  ext1
  apply b.repr.injective
  ext i
  by_cases hi : i ∈ S₀
  · exact congr_fun hxy ⟨i, hi⟩
  · have hx0 : b.repr x i = 0 := by
      rw [← Finsupp.notMem_support_iff]
      exact fun h => hi (hx h)
    have hy0 : b.repr y i = 0 := by
      rw [← Finsupp.notMem_support_iff]
      exact fun h => hi (hy h)
    rw [hx0, hy0]

end OMA.Proof_mo_272639

theorem OMA.solution : type_of% @OMA.S_mo_272639.main := by
  classical
  dsimp only
  intro hfor
  let b := Module.Free.chooseBasis ℚ ℝ
  let F₁ : Finset (Module.Free.ChooseBasisIndex ℚ ℝ) := (b.repr 1).support
  let A (q : ℚ) (u : Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
    {x | (x : ℝ) < 1 ∧ ∃ y : Set.Icc (0 : ℝ) 1, (y : ℝ) < 1 ∧
      ((b.repr (x : ℝ)).support ∪ (b.repr (y : ℝ)).support) \ F₁ ⊆
        (b.repr ((y : ℝ) - (q : ℝ) * (x : ℝ))).support ∧
      Int.fract ((y : ℝ) - (q : ℝ) * (x : ℝ)) = (u : ℝ)}
  have hA_cnt : ∀ q u, (A q u).Countable := by
    intro q u
    refine Set.Countable.mono ?_
      ((OMA.Proof_mo_272639.countable_support_subset b (F₁ ∪ (b.repr (u : ℝ)).support)).preimage
        Subtype.val_injective)
    intro x hx
    rcases hx with ⟨_, y, _, hsub, hfr⟩
    change (b.repr (x : ℝ)).support ⊆ F₁ ∪ (b.repr (u : ℝ)).support
    intro i hi
    by_cases hi1 : i ∈ F₁
    · exact Finset.mem_union_left _ hi1
    · refine Finset.mem_union_right _ ?_
      have hi_diff : i ∈ (b.repr ((y : ℝ) - (q : ℝ) * (x : ℝ))).support :=
        hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hi, hi1⟩)
      have hdecomp : (y : ℝ) - (q : ℝ) * (x : ℝ) =
          (u : ℝ) + (⌊(y : ℝ) - (q : ℝ) * (x : ℝ)⌋ : ℚ) • (1 : ℝ) := by
        rw [← hfr, Int.fract, Rat.smul_def]
        push_cast
        ring
      rw [hdecomp, map_add, map_smul, Finsupp.mem_support_iff] at hi_diff
      rw [Finsupp.mem_support_iff]
      intro hu0
      apply hi_diff
      have h10 : b.repr 1 i = 0 := by
        rw [← Finsupp.notMem_support_iff]
        exact hi1
      simp [hu0, h10]
  let g : ℚ → Set.Icc (0 : ℝ) 1 → ℕ → Set.Icc (0 : ℝ) 1 := fun q u =>
    if h : (A q u).Nonempty then Classical.choose ((hA_cnt q u).exists_eq_range h)
    else fun _ => ⟨0, by norm_num, by norm_num⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℕ)
  let K : ℕ → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun n u => g (e n).1 u (e n).2
  let f : ℕ → (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 :=
    fun n => Prod.swap ∘ OMA.Proof_mo_272639.shear (e n).1
  have : IsFiniteMeasure OMA.Proof_mo_272639.mJ := OMA.Proof_mo_272639.mJ_finite
  have hf : ∀ n, Function.Bijective (f n) ∧
      MeasurePreserving (f n) (OMA.Proof_mo_272639.mJ.prod OMA.Proof_mo_272639.mJ)
        (OMA.Proof_mo_272639.mJ.prod OMA.Proof_mo_272639.mJ) := by
    intro n
    refine ⟨?_, ?_⟩
    · exact (Function.Involutive.bijective Prod.swap_swap).comp
        (OMA.Proof_mo_272639.shear_bijective (e n).1)
    · exact (MeasureTheory.Measure.measurePreserving_swap).comp
        (OMA.Proof_mo_272639.shear_measurePreserving (e n).1)
  let S : Set (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) :=
    {p | (p.1 : ℝ) < 1 ∧ (p.2 : ℝ) < 1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const).inter
      (measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const)
  have hS_cov : S ⊆ ⋃ n : ℕ, (f n) '' Set.range (fun x => (x, K n x)) := by
    rintro ⟨x, y⟩ ⟨hx1, hy1⟩
    obtain ⟨q, hq⟩ := OMA.Proof_mo_272639.exists_rational_avoiding_support b F₁ (x : ℝ) (y : ℝ)
    let u : Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract ((y : ℝ) - (q : ℝ) * (x : ℝ)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hxA : x ∈ A q u := ⟨hx1, y, hy1, hq, rfl⟩
    have hne : (A q u).Nonempty := ⟨x, hxA⟩
    have hrange : A q u = Set.range (g q u) := by
      dsimp only [g]
      rw [dif_pos hne]
      exact Classical.choose_spec ((hA_cnt q u).exists_eq_range hne)
    rw [hrange] at hxA
    obtain ⟨k, hk⟩ := hxA
    obtain ⟨n, hn⟩ := he (q, k)
    refine Set.mem_iUnion.mpr ⟨n, (u, K n u), ⟨u, rfl⟩, ?_⟩
    have hK : K n u = x := by
      dsimp only [K]
      rw [hn]
      exact hk
    have hu1 : (u : ℝ) < 1 := Int.fract_lt_one _
    have h_uv : (u : ℝ) < 1 ∧ (x : ℝ) < 1 := ⟨hu1, hx1⟩
    dsimp only [f, Function.comp_apply]
    rw [hn, hK]
    simp only [OMA.Proof_mo_272639.shear, dif_pos h_uv, Prod.swap_prod_mk]
    ext <;> simp only
    change Int.fract (Int.fract ((y : ℝ) - (q : ℝ) * (x : ℝ)) + (q : ℝ) * (x : ℝ)) = (y : ℝ)
    exact OMA.Proof_mo_272639.fract_sub_cancel_right (y : ℝ) ((q : ℝ) * (x : ℝ)) y.2.1 hy1
  have hS_pos : OMA.Proof_mo_272639.mJ.prod OMA.Proof_mo_272639.mJ S ≠ 0 := by
    let I01 : Set (Set.Icc (0 : ℝ) 1) := {u | (u : ℝ) < 1}
    have hS_prod : S = I01 ×ˢ I01 := rfl
    rw [hS_prod, Measure.prod_prod]
    have hemb : MeasurableEmbedding (fun u : Set.Icc (0 : ℝ) 1 => (u : ℝ)) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hm_eq : OMA.Proof_mo_272639.mJ I01 = 1 := by
      rw [OMA.Proof_mo_272639.mJ, hemb.comap_apply]
      have himg : Subtype.val '' I01 = Set.Ico (0 : ℝ) 1 := by
        ext r
        simp only [Set.mem_image, I01, Set.mem_ofPred_eq, Set.mem_Ico]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨u.2.1, hu⟩
        · rintro ⟨hr0, hr1⟩; exact ⟨⟨r, hr0, hr1.le⟩, hr1, rfl⟩
      rw [himg, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
    rw [hm_eq, one_mul]
    exact one_ne_zero
  exact hS_pos (hfor K f hf S hS_meas.nullMeasurableSet hS_cov)
