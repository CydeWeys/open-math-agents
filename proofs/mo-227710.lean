import OMAStatements.S_mo_227710

/-!
# Proof for MathOverflow #227710
Constructs a countable generating partition `P : X → ℕ` for any ergodic measure-preserving
`⊕_{n=0}^∞ ℤ/2ℤ`-action on a standard Borel probability space `(X, μ)`:
1. Ergodicity + commutativity fix a constant a.e. stabilizer `H`.
2. Finite `G/H`: `exists_eq_dirac` concentrates `μ` on one orbit; a 2-valued indicator generates.
3. Infinite `G/H`: nested finite subgroups `H_m` (`|H_m|=2^m`, `H_m∩H=0`) and measurable
   transversals `D_m` (`μ(D_m)=2^{-m}`) encode `(k(x), 1_{E_r}(T^h x))` into `ℕ`.
4. `Measurable.measurableEmbedding` provides the measurable left-inverse `ψ` and full `σ`-algebra.
-/

open OMA.S_mo_227710 MeasureTheory Set Filter Function
open scoped ENNReal

namespace OMA.P227710

private lemma z2_add_self (g : Z2Sum) : g + g = 0 := by
  ext i; simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [← two_mul, h2, zero_mul]

private lemma z2_neg (g : Z2Sum) : -g = g := neg_eq_iff_add_eq_zero.mpr (z2_add_self g)

private lemma measurable_leftInverse_of_injOn
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {S : Set X} (hS : MeasurableSet S) {φ : X → (Z2Sum → ℕ)} (hφ : Measurable φ) (hinj : InjOn φ S) :
    ∃ ψ : (Z2Sum → ℕ) → X, Measurable ψ ∧ ∀ x ∈ S, ψ (φ x) = x := by
  classical
  have : StandardBorelSpace S := hS.standardBorel
  have hEmb : MeasurableEmbedding (fun x : S => φ x.1) :=
    (hφ.comp measurable_subtype_coe).measurableEmbedding (injOn_iff_injective.mp hinj)
  let x0 : X := Classical.arbitrary X
  let f : S → (Z2Sum → ℕ) := fun x => φ x.1
  let ψ : (Z2Sum → ℕ) → X := fun y => if h : y ∈ range f then (Classical.choose h).1 else x0
  refine ⟨ψ, ?_, fun x hx => ?_⟩
  · intro B hB
    have heq : ψ ⁻¹' B = (f '' (Subtype.val ⁻¹' B)) ∪ (if x0 ∈ B then (range f)ᶜ else ∅) := by
      ext y; simp only [mem_preimage, mem_union, mem_image, mem_range, ψ]
      by_cases hy : ∃ a : S, f a = y
      · rw [dif_pos hy]; have hc : f (Classical.choose hy) = y := Classical.choose_spec hy
        constructor
        · intro hB'; exact Or.inl ⟨Classical.choose hy, hB', hc⟩
        · rintro (⟨a, haB, ha⟩ | h2)
          · rwa [hEmb.injective (hc.trans ha.symm)]
          · split_ifs at h2 with hx0 <;> simp_all
      · rw [dif_neg hy]; constructor
        · intro hx0B; exact Or.inr (by simp [hx0B, hy])
        · rintro (⟨a, _, ha⟩ | h2)
          · exact absurd ⟨a, ha⟩ hy
          · split_ifs at h2 with hx0 <;> [exact hx0; exact False.elim h2]
    rw [heq]; refine (hEmb.measurableSet_image.mpr (hB.preimage measurable_subtype_coe)).union ?_
    split_ifs <;> [exact hEmb.measurableSet_range.compl; exact MeasurableSet.empty]
  · have hy : φ x ∈ range f := ⟨⟨x, hx⟩, rfl⟩
    simp only [ψ, dif_pos hy]
    exact congr_arg Subtype.val (hEmb.injective (Classical.choose_spec hy) : Classical.choose hy = ⟨x, hx⟩)

private noncomputable def pickOut (H : AddSubgroup Z2Sum) [Infinite (Z2Sum ⧸ H)]
    (K : AddSubgroup Z2Sum) (hKf : (K : Set Z2Sum).Finite) : Z2Sum :=
  Quotient.out ((hKf.image (QuotientAddGroup.mk' H)).infinite_compl.nonempty.some)

private lemma pickOut_notMem (H : AddSubgroup Z2Sum) [Infinite (Z2Sum ⧸ H)]
    (K : AddSubgroup Z2Sum) (hKf : (K : Set Z2Sum).Finite) (h : Z2Sum) (hh : h ∈ K) :
    pickOut H K hKf + h ∉ H := by
  intro hm
  have hmem := (hKf.image (QuotientAddGroup.mk' H)).infinite_compl.nonempty.some_mem
  apply hmem; refine ⟨h, hh, ?_⟩
  have hq : QuotientAddGroup.mk' H (pickOut H K hKf) =
      (hKf.image (QuotientAddGroup.mk' H)).infinite_compl.nonempty.some := QuotientAddGroup.out_eq' _
  simp only [QuotientAddGroup.mk'_apply] at hq ⊢; rw [← hq, eq_comm, QuotientAddGroup.eq]
  simpa [z2_neg, add_comm] using hm

private noncomputable def adjoinSub (H : AddSubgroup Z2Sum) [Infinite (Z2Sum ⧸ H)]
    (K : AddSubgroup Z2Sum) (hKf : (K : Set Z2Sum).Finite) (hKH : ∀ x ∈ K, x ∈ H → x = 0) :
    Σ' K' : AddSubgroup Z2Sum, (K' : Set Z2Sum).Finite ∧ (∀ x ∈ K', x ∈ H → x = 0) :=
  let g := pickOut H K hKf
  let K' : AddSubgroup Z2Sum :=
    { carrier := (K : Set Z2Sum) ∪ {x | ∃ h ∈ K, x = g + h}
      zero_mem' := Or.inl K.zero_mem
      add_mem' := by
        rintro a b (ha | ⟨h₁, hh₁, rfl⟩) (hb | ⟨h₂, hh₂, rfl⟩)
        · exact Or.inl (K.add_mem ha hb)
        · exact Or.inr ⟨a + h₂, K.add_mem ha hh₂, by ac_rfl⟩
        · exact Or.inr ⟨h₁ + b, K.add_mem hh₁ hb, by ac_rfl⟩
        · exact Or.inl (by show (g + h₁) + (g + h₂) ∈ K; rw [add_add_add_comm, z2_add_self, zero_add]; exact K.add_mem hh₁ hh₂)
      neg_mem' := fun {x} hx => by rwa [z2_neg] }
  ⟨K', hKf.union ((hKf.image (fun h => g + h)).subset fun _ ⟨h, hh, heq⟩ => ⟨h, hh, heq.symm⟩), by
    rintro x (hx | ⟨h, hh, rfl⟩) hxH
    · exact hKH x hx hxH
    · exact absurd hxH (pickOut_notMem H K hKf h hh)⟩

private noncomputable def stepSub (H : AddSubgroup Z2Sum) [Infinite (Z2Sum ⧸ H)] :
    ℕ → Σ' K : AddSubgroup Z2Sum, (K : Set Z2Sum).Finite ∧ (∀ x ∈ K, x ∈ H → x = 0)
  | 0 => ⟨⊥, finite_singleton 0, fun _ hx _ => hx⟩
  | m + 1 => adjoinSub H (stepSub H m).1 (stepSub H m).2.1 (stepSub H m).2.2

private noncomputable def gs (H : AddSubgroup Z2Sum) [Infinite (Z2Sum ⧸ H)] (m : ℕ) : Z2Sum :=
  pickOut H (stepSub H m).1 (stepSub H m).2.1

private lemma stepSub_le (H : AddSubgroup Z2Sum) [Infinite (Z2Sum ⧸ H)] {m n : ℕ} (hmn : m ≤ n) :
    (stepSub H m).1 ≤ (stepSub H n).1 := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact le_rfl
  | succ n ih => rcases Nat.le_succ_iff.mp hmn with h | rfl; exact (ih h).trans fun _ hx => Or.inl hx; exact le_rfl

private lemma gs_mem_succ (H : AddSubgroup Z2Sum) [Infinite (Z2Sum ⧸ H)] (m : ℕ) :
    gs H m ∈ (stepSub H (m + 1)).1 := Or.inr ⟨0, (stepSub H m).1.zero_mem, by simp [gs]⟩

private noncomputable def evalMask (g : ℕ → Z2Sum) (j : ℕ) : Z2Sum := ((Nat.bitIndices j).map g).sum

private lemma evalMask_mem (H : AddSubgroup Z2Sum) [Infinite (Z2Sum ⧸ H)] {m j : ℕ} (hj : j < 2 ^ m) :
    evalMask (gs H) j ∈ (stepSub H m).1 := by
  refine AddSubgroup.list_sum_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have h2i : 2 ^ i < 2 ^ m := (Nat.two_pow_le_of_mem_bitIndices hi).trans_lt hj
  exact stepSub_le H ((Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp h2i) (gs_mem_succ H i)

private lemma mem_stepSub_iff (H : AddSubgroup Z2Sum) [Infinite (Z2Sum ⧸ H)] (m : ℕ) (h : Z2Sum) :
    h ∈ (stepSub H m).1 → ∃ j < 2 ^ m, h = evalMask (gs H) j := by
  induction m generalizing h with
  | zero => intro hx; simp only [stepSub, AddSubgroup.mem_bot] at hx; exact ⟨0, by norm_num, by simp [hx, evalMask]⟩
  | succ m ih =>
    rintro (hm | ⟨h', hh', rfl⟩)
    · obtain ⟨j, hj, rfl⟩ := ih h hm
      exact ⟨j, hj.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m)), rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih h' hh'
      have hsort : (j.bitIndices ++ [m]).SortedLT := by
        rw [List.sortedLT_iff_pairwise, List.pairwise_append]
        refine ⟨Nat.bitIndices_sorted.pairwise, by simp, fun i hi b hb => ?_⟩
        obtain rfl := List.mem_singleton.mp hb
        exact (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp ((Nat.two_pow_le_of_mem_bitIndices hi).trans_lt hj)
      have hbi : (j + 2 ^ m).bitIndices = j.bitIndices ++ [m] := by
        have hsum : ((j.bitIndices ++ [m]).map (fun i => 2 ^ i)).sum = j + 2 ^ m := by simp [Nat.sum_map_two_pow_bitIndices]
        rw [← hsum]; exact Nat.bitIndices_sum_map_two_pow hsort
      refine ⟨j + 2 ^ m, by rw [pow_succ]; omega, ?_⟩
      simp [evalMask, hbi, add_comm]; rfl

private lemma card_stepSub (H : AddSubgroup Z2Sum) [Infinite (Z2Sum ⧸ H)] (m : ℕ) :
    (stepSub H m).2.1.toFinset.card = 2 ^ m := by
  induction m with
  | zero => simp [stepSub]
  | succ m ih =>
    let S := (stepSub H m).2.1.toFinset
    let S' := (stepSub H (m + 1)).2.1.toFinset
    have hdisj : Disjoint S (S.image (gs H m + ·)) := by
      rw [Finset.disjoint_left]; intro x hxS hxIm
      obtain ⟨h, hhS, rfl⟩ := Finset.mem_image.mp hxIm
      have hdiff : gs H m ∈ (stepSub H m).1 := by
        simpa [add_assoc, z2_add_self] using (stepSub H m).1.add_mem ((Set.Finite.mem_toFinset _).mp hxS) ((Set.Finite.mem_toFinset _).mp hhS)
      exact pickOut_notMem H _ _ _ hdiff (by change gs H m + gs H m ∈ H; rw [z2_add_self]; exact H.zero_mem)
    have hEq : S' = S ∪ S.image (gs H m + ·) := by
      ext x; simp only [S', S, Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_image, stepSub, adjoinSub]
      constructor <;> rintro (hx | ⟨h, hh, rfl⟩) <;> [exact Or.inl hx; exact Or.inr ⟨h, hh, rfl⟩; exact Or.inl hx; exact Or.inr ⟨h, hh, rfl⟩]
    change S'.card = 2 ^ (m + 1)
    rw [hEq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun a b hab => add_left_cancel hab), ih, pow_succ]; ring

end OMA.P227710

open OMA.P227710 Classical in
theorem OMA.solution : type_of% @OMA.S_mo_227710.main := by
  intro X _ _ μ _ T hT0 hTa hTmp hErg
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  suffices hcore : ∃ P : X → ℕ, Measurable P ∧
      ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧ InjOn (fun x g => P (T g x)) S by
    obtain ⟨P, hP, S, hS, hSnull, hInj⟩ := hcore
    let φ : X → Z2Sum → ℕ := fun x g => P (T g x)
    have hφ : Measurable φ := measurable_pi_lambda _ fun g => hP.comp (hTmp g).measurable
    obtain ⟨ψ, hψ, hψ_inv⟩ := measurable_leftInverse_of_injOn hS hφ hInj
    refine ⟨P, hP, ⟨S, ψ, hS, hSnull, hψ, hψ_inv⟩, fun B hB => ⟨ψ ⁻¹' B, hB.preimage hψ, ?_⟩⟩
    refine measure_mono_null (fun x hx => ?_) hSnull
    by_contra hxS; rw [notMem_compl_iff] at hxS
    have hiff : x ∈ φ ⁻¹' (ψ ⁻¹' B) ↔ x ∈ B := by simp [hψ_inv x hxS]
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact h2 (hiff.mpr h1); exact h2 (hiff.mp h1)
  have hT_inv : ∀ g x, T g (T g x) = x := fun g x => by rw [← hTa, z2_add_self, hT0]
  have hT_inj : ∀ g, Injective (T g) := fun g => LeftInverse.injective (hT_inv g)
  let F : Z2Sum → Set X := fun g => {x | T g x = x}
  have hF_meas : ∀ g, MeasurableSet (F g) := fun g => measurableSet_eq_fun (hTmp g).measurable measurable_id
  have hF_inv : ∀ g h, T h ⁻¹' F g = F g := fun g h => by ext x; simp only [mem_preimage, mem_ofPred, F]; rw [show T g (T h x) = T h (T g x) by rw [← hTa, add_comm, hTa]]; exact (hT_inj h).eq_iff
  have hF_zo : ∀ g, μ (F g) = 0 ∨ μ (F g) = 1 := fun g => hErg (F g) (hF_meas g) fun h => by simp [hF_inv g h]
  let H : AddSubgroup Z2Sum :=
    { carrier := {g | μ (F g) = 1}
      zero_mem' := by simp [F, hT0]
      add_mem' := fun {a b} ha hb => by
        have hsub : F a ∩ F b ⊆ F (a + b) := fun x ⟨hxa, hxb⟩ => by dsimp [F] at hxa hxb ⊢; rw [hTa, hxb, hxa]
        have hc : μ (F a ∩ F b)ᶜ = 0 := by rw [compl_inter]; exact measure_union_null ((prob_compl_eq_zero_iff (hF_meas a)).mpr ha) ((prob_compl_eq_zero_iff (hF_meas b)).mpr hb)
        have hinter : μ (F a ∩ F b) = 1 := (prob_compl_eq_zero_iff ((hF_meas a).inter (hF_meas b))).mp hc
        exact le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ) (hinter ▸ measure_mono hsub)
      neg_mem' := fun {g} hg => by rwa [z2_neg] }
  let X₁ : Set X := (⋂ g ∈ H, F g) ∩ (⋂ g ∉ H, (F g)ᶜ)
  have hX1_meas : MeasurableSet X₁ := (MeasurableSet.biInter (to_countable _) fun g _ => hF_meas g).inter (MeasurableSet.biInter (to_countable _) fun g _ => (hF_meas g).compl)
  have hX1_null : μ X₁ᶜ = 0 := by
    rw [compl_inter, compl_iInter₂, compl_iInter₂]
    refine measure_union_null ((measure_biUnion_null_iff (to_countable _)).mpr fun g hg => (prob_compl_eq_zero_iff (hF_meas g)).mpr hg) ((measure_biUnion_null_iff (to_countable _)).mpr fun g hg => by simpa using (hF_zo g).resolve_right hg)
  have hX1_inv : ∀ g, T g ⁻¹' X₁ = X₁ := fun g => by simp only [X₁, preimage_inter, preimage_iInter, preimage_compl, hF_inv]
  have hX1_mem : ∀ g x, T g x ∈ X₁ ↔ x ∈ X₁ := fun g x => by rw [← mem_preimage, hX1_inv g]
  have hStab : ∀ x ∈ X₁, ∀ g, T g x = x ↔ g ∈ H := fun x hx g => by
    refine ⟨fun heq => ?_, fun hg => mem_iInter₂.mp hx.1 g hg⟩
    by_contra hng; exact (mem_iInter₂.mp hx.2 g hng) heq
  have hOrbEq : ∀ x ∈ X₁, ∀ g₁ g₂, T g₁ x = T g₂ x ↔ g₁ - g₂ ∈ H := fun x hx g₁ g₂ => by
    rw [← (hT_inj g₂).eq_iff, ← hTa, hT_inv g₂ x, add_comm g₂ g₁, hStab x hx, sub_eq_add_neg, z2_neg]
  have hOrbQ : ∀ x ∈ X₁, ∀ g₁ g₂ : Z2Sum, T g₁ x = T g₂ x ↔ QuotientAddGroup.mk' H g₁ = QuotientAddGroup.mk' H g₂ := by
    intro x hx g₁ g₂
    rw [hOrbEq x hx, sub_eq_add_neg, add_comm, ← QuotientAddGroup.eq]; exact eq_comm
  let f : X → ℝ := embeddingReal X
  have hf_meas : Measurable f := measurable_embeddingReal X
  have hf_inj : Injective f := (measurableEmbedding_embeddingReal X).injective
  by_cases hfin : Finite (Z2Sum ⧸ H)
  · have : Fintype (Z2Sum ⧸ H) := Fintype.ofFinite _
    have hq_self : ∀ q : Z2Sum ⧸ H, q + q = 0 := fun q => by
      rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.mk'_apply, ← map_add, z2_add_self, map_zero]
    let M : Set X := X₁ ∩ ⋂ q : Z2Sum ⧸ H, {x | f x ≤ f (T q.out x)}
    have hM_meas : MeasurableSet M := hX1_meas.inter (MeasurableSet.iInter fun q => measurableSet_le hf_meas (hf_meas.comp (hTmp q.out).measurable))
    have hM_disj : Pairwise fun q₁ q₂ : Z2Sum ⧸ H => Disjoint (T q₁.out ⁻¹' M) (T q₂.out ⁻¹' M) := by
      intro q₁ q₂ hne; rw [disjoint_left]; intro x hx₁ hx₂
      have hxX1 : x ∈ X₁ := (hX1_mem q₁.out x).mp hx₁.1
      have h1 : f (T q₁.out x) ≤ f (T (q₁ + q₂).out (T q₁.out x)) := mem_iInter.mp hx₁.2 (q₁ + q₂)
      have h2 : f (T q₂.out x) ≤ f (T (q₁ + q₂).out (T q₂.out x)) := mem_iInter.mp hx₂.2 (q₁ + q₂)
      have hq12 : T (q₁ + q₂).out (T q₁.out x) = T q₂.out x := by
        rw [← hTa, hOrbQ x hxX1]; simp only [map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.out_eq']; rw [add_assoc, add_comm q₂ q₁, ← add_assoc, hq_self q₁, zero_add]
      have hq21 : T (q₁ + q₂).out (T q₂.out x) = T q₁.out x := by
        rw [← hTa, hOrbQ x hxX1]; simp only [map_add, QuotientAddGroup.mk'_apply, QuotientAddGroup.out_eq']; rw [add_assoc, hq_self q₂, add_zero]
      rw [hq12] at h1; rw [hq21] at h2
      have heq : T q₁.out x = T q₂.out x := hf_inj (le_antisymm h1 h2)
      rw [hOrbQ x hxX1] at heq; exact hne (by simpa [QuotientAddGroup.mk'_apply, QuotientAddGroup.out_eq'] using heq)
    have hX1_eq : X₁ = ⋃ q : Z2Sum ⧸ H, T q.out ⁻¹' M := by
      ext x; constructor
      · intro hx
        obtain ⟨q₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun q : Z2Sum ⧸ H => f (T q.out x)) Finset.univ_nonempty
        refine mem_iUnion.mpr ⟨q₀, ⟨(hX1_mem _ _).mpr hx, mem_iInter.mpr fun q => ?_⟩⟩
        have hqr : T q.out (T q₀.out x) = T (q + q₀).out x := by rw [← hTa, hOrbQ x hx]; simp [QuotientAddGroup.mk'_apply]
        change f (T q₀.out x) ≤ f (T q.out (T q₀.out x)); rw [hqr]; exact hmin (q + q₀) (Finset.mem_univ _)
      · intro hx; obtain ⟨q, hq⟩ := mem_iUnion.mp hx; exact (hX1_mem q.out x).mp hq.1
    let k : ℕ := Fintype.card (Z2Sum ⧸ H)
    have hGB_meas_eq : ∀ B ⊆ M, MeasurableSet B →
        (μ (⋃ q : Z2Sum ⧸ H, T q.out ⁻¹' B) = 0 ∨ μ (⋃ q : Z2Sum ⧸ H, T q.out ⁻¹' B) = 1) ∧
          μ (⋃ q : Z2Sum ⧸ H, T q.out ⁻¹' B) = (k : ℝ≥0∞) * μ B := by
      intro B hBM hBm
      have hdisjB : Pairwise fun q₁ q₂ : Z2Sum ⧸ H => Disjoint (T q₁.out ⁻¹' B) (T q₂.out ⁻¹' B) :=
        hM_disj.mono fun q₁ q₂ hd => hd.mono (preimage_mono hBM) (preimage_mono hBM)
      have hBm_eq : μ (⋃ q : Z2Sum ⧸ H, T q.out ⁻¹' B) = (k : ℝ≥0∞) * μ B := by
        rw [measure_iUnion hdisjB (fun q => hBm.preimage (hTmp q.out).measurable), tsum_fintype]
        simp_rw [(hTmp _).measure_preimage hBm.nullMeasurableSet, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, k]
      have hinvB : ∀ g, T g ⁻¹' (⋃ q : Z2Sum ⧸ H, T q.out ⁻¹' B) = ⋃ q : Z2Sum ⧸ H, T q.out ⁻¹' B := fun g => by
        ext x; simp only [mem_preimage, mem_iUnion]; constructor <;> rintro ⟨q, hq⟩
        · have hxB : T (q.out + g) x ∈ B := by rwa [← hTa] at hq
          refine ⟨q + QuotientAddGroup.mk' H g, ?_⟩
          have heq : T (q + QuotientAddGroup.mk' H g).out x = T (q.out + g) x := by
            rw [hOrbQ x ((hX1_mem (q.out + g) x).mp (hBM hxB).1)]; simp [map_add, QuotientAddGroup.mk'_apply]
          rwa [heq]
        · refine ⟨q + QuotientAddGroup.mk' H g, ?_⟩
          have heq2 : T ((q + QuotientAddGroup.mk' H g).out + g) x = T q.out x := by
            rw [hOrbQ x ((hX1_mem q.out x).mp (hBM hq).1)]; simp [map_add, QuotientAddGroup.mk'_apply, add_assoc, hq_self]
          rwa [← hTa, heq2]
      refine ⟨hErg _ (MeasurableSet.iUnion fun q => hBm.preimage (hTmp q.out).measurable) fun g => by simp [hinvB g], hBm_eq⟩
    have hk_eq : (k : ℝ≥0∞) * μ M = 1 := by
      have h1 : μ X₁ = 1 := (prob_compl_eq_zero_iff hX1_meas).mp hX1_null
      rw [hX1_eq] at h1; rw [← (hGB_meas_eq M Subset.rfl hM_meas).2, h1]
    let ν : Measure X := (k : ℝ≥0∞) • μ.restrict M
    have hν_zo : IsZeroOneMeasure ν := ⟨fun A hA => by
      simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
      exact (hGB_meas_eq (A ∩ M) inter_subset_right (hA.inter hM_meas)).1.imp
        (fun h0 => by rw [(hGB_meas_eq _ inter_subset_right (hA.inter hM_meas)).2.symm, h0])
        (fun h1 => by rw [(hGB_meas_eq _ inter_subset_right (hA.inter hM_meas)).2.symm, h1])⟩
    have hν_ne : NeZero ν := ⟨fun h => by
      have h0 : ν univ = 0 := by rw [h]; rfl
      simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter, hk_eq, one_ne_zero] at h0⟩
    obtain ⟨x₀, hx₀⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := ν)
    have hkx₀ : (k : ℝ≥0∞) * μ ({x₀} ∩ M) = 1 := by simpa [ν, Measure.restrict_apply (measurableSet_singleton x₀)] using congr_arg (fun m : Measure X => m {x₀}) hx₀
    have hx₀M : x₀ ∈ M := by by_contra hnx₀; simp [singleton_inter_of_notMem hnx₀] at hkx₀
    have hx₀_meas : μ {x₀} = (k : ℝ≥0∞)⁻¹ := by rw [singleton_inter_of_mem hx₀M] at hkx₀; exact ENNReal.eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using hkx₀)
    let S : Set X := ⋃ q : Z2Sum ⧸ H, {T q.out x₀}
    have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun q => measurableSet_singleton _
    have hS_disj : Pairwise fun q₁ q₂ : Z2Sum ⧸ H => Disjoint ({T q₁.out x₀} : Set X) {T q₂.out x₀} := by
      intro q₁ q₂ hne; rw [disjoint_singleton]; intro heq
      rw [hOrbQ x₀ hx₀M.1] at heq; exact hne (by simpa [QuotientAddGroup.mk'_apply, QuotientAddGroup.out_eq'] using heq)
    have hS_null : μ Sᶜ = 0 := by
      refine (prob_compl_eq_zero_iff hS_meas).mpr ?_; rw [measure_iUnion hS_disj (fun _ => measurableSet_singleton _), tsum_fintype]
      have hterm : ∀ q : Z2Sum ⧸ H, μ {T q.out x₀} = (k : ℝ≥0∞)⁻¹ := fun q => by
        have hpre : T q.out ⁻¹' {x₀} = {T q.out x₀} := by ext y; simp only [mem_preimage, mem_singleton_iff]; exact ⟨fun hy => by rw [← hy, hT_inv], fun hy => by rw [hy, hT_inv]⟩
        rw [← hpre, (hTmp q.out).measure_preimage (measurableSet_singleton x₀).nullMeasurableSet, hx₀_meas]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; change (k : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹ = 1
      exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top k)
    refine ⟨fun x => if x = x₀ then 1 else 0, measurable_const.ite (measurableSet_singleton x₀) measurable_const, S, hS_meas, hS_null, ?_⟩
    intro x hx y hy hφeq; obtain ⟨q₁, rfl⟩ := mem_iUnion.mp hx; obtain ⟨q₂, rfl⟩ := mem_iUnion.mp hy
    have h1 := congr_fun hφeq q₁.out; simp only [hT_inv, if_true] at h1
    have h2 : T q₁.out (T q₂.out x₀) = x₀ := by by_contra hne; simp [hne] at h1
    rw [← hTa, hStab x₀ hx₀M.1, ← QuotientAddGroup.eq_zero_iff] at h2
    have hqeq : q₁ = q₂ := by
      have : q₁ + q₂ = 0 := by simpa [map_add, QuotientAddGroup.out_eq'] using h2
      simpa [add_assoc, hq_self q₂] using congr_arg (· + q₂) this
    simp [hqeq]
  · have : Infinite (Z2Sum ⧸ H) := not_finite_iff_infinite.mp hfin
    let D : ℕ → Set X := Nat.rec X₁ fun m Dm =>
      Dm ∩ ⋂ h ∈ (stepSub H m).2.1.toFinset, {x | T (h + gs H m) x ∈ Dm → f x < f (T (h + gs H m) x)}
    have hD_props : ∀ m, MeasurableSet (D m) ∧ D m ⊆ X₁ ∧ ∀ x ∈ X₁, ∃! h, h ∈ (stepSub H m).1 ∧ T h x ∈ D m := by
      intro m; induction m with
      | zero => exact ⟨hX1_meas, Subset.rfl, fun x hx => ⟨0, ⟨(stepSub H 0).1.zero_mem, by simpa [D, hT0]⟩, fun h ⟨hh, _⟩ => hh⟩⟩
      | succ m ih =>
        obtain ⟨hDm_meas, hDm_sub, hDm_tr⟩ := ih
        have hD_meas : MeasurableSet (D (m + 1)) := by
          dsimp only [D]; refine hDm_meas.inter (MeasurableSet.biInter (Finset.countable_toSet _) fun h _ => ?_)
          rw [show {x | T (h + gs H m) x ∈ D m → f x < f (T (h + gs H m) x)} =
            (T (h + gs H m) ⁻¹' D m)ᶜ ∪ {x | f x < f (T (h + gs H m) x)} by ext z; simp [imp_iff_not_or]]
          exact (hDm_meas.preimage (hTmp _).measurable).compl.union (measurableSet_lt hf_meas (hf_meas.comp (hTmp _).measurable))
        refine ⟨hD_meas, inter_subset_left.trans hDm_sub, fun x hx => ?_⟩
        obtain ⟨h₁, ⟨hh₁K, hx₁⟩, h₁u⟩ := hDm_tr x hx
        obtain ⟨h₂, ⟨hh₂K, hx₂⟩, h₂u⟩ := hDm_tr (T (gs H m) x) ((hX1_mem _ _).mpr hx)
        let y₁ := T h₁ x; let y₂ := T (gs H m + h₂) x
        have hy₂Dm : y₂ ∈ D m := by simpa [y₂, ← hTa, add_comm] using hx₂
        have hy_ne : y₁ ≠ y₂ := fun heq => by
          have : h₁ - (gs H m + h₂) ∈ H := (hOrbEq x hx _ _).mp heq
          exact pickOut_notMem H _ _ (h₁ + h₂) ((stepSub H m).1.add_mem hh₁K hh₂K)
            (by convert this using 1; rw [sub_eq_add_neg, z2_neg]; ac_rfl)
        have hfy_ne : f y₁ ≠ f y₂ := hf_inj.ne hy_ne
        have hy₁_mem : y₁ ∈ D (m + 1) ↔ f y₁ < f y₂ := by
          have h_y12 : T (h₁ + h₂ + gs H m) y₁ = y₂ := by
            simp only [y₁, y₂, ← hTa]; congr 1
            rw [show h₁ + h₂ + gs H m + h₁ = gs H m + h₂ + (h₁ + h₁) by ac_rfl, z2_add_self, add_zero]
          refine ⟨fun h => ?_, fun hlt => ⟨hx₁, mem_iInter₂.mpr fun h hh hmem => ?_⟩⟩
          · have hlt := mem_iInter₂.mp h.2 (h₁ + h₂) ((Set.Finite.mem_toFinset _).mpr ((stepSub H m).1.add_mem hh₁K hh₂K)) (by rwa [h_y12])
            rwa [h_y12] at hlt
          · have hT1 : T (h + gs H m) y₁ = T (h + h₁) (T (gs H m) x) := by simp only [y₁, ← hTa]; congr 1; ac_rfl
            rw [hT1] at hmem
            have heqh : h + h₁ = h₂ := h₂u _ ⟨(stepSub H m).1.add_mem ((Set.Finite.mem_toFinset _).mp hh) hh₁K, hmem⟩
            have hT2 : T (h + gs H m) y₁ = y₂ := by rw [hT1, heqh, ← hTa, add_comm h₂ (gs H m)]
            rwa [hT2]
        have hy₂_mem : y₂ ∈ D (m + 1) ↔ f y₂ < f y₁ := by
          have h_y21 : T (h₁ + h₂ + gs H m) y₂ = y₁ := by
            simp only [y₁, y₂, ← hTa]; congr 1
            rw [show h₁ + h₂ + gs H m + (gs H m + h₂) = h₁ + (h₂ + h₂) + (gs H m + gs H m) by ac_rfl, z2_add_self, z2_add_self, add_zero, add_zero]
          refine ⟨fun h => ?_, fun hlt => ⟨hy₂Dm, mem_iInter₂.mpr fun h hh hmem => ?_⟩⟩
          · have hlt := mem_iInter₂.mp h.2 (h₁ + h₂) ((Set.Finite.mem_toFinset _).mpr ((stepSub H m).1.add_mem hh₁K hh₂K)) (by rwa [h_y21])
            rwa [h_y21] at hlt
          · have hT_simp : T (h + gs H m) y₂ = T (h + h₂) x := by
              simp only [y₂, ← hTa]; congr 1; rw [show h + gs H m + (gs H m + h₂) = h + h₂ + (gs H m + gs H m) by ac_rfl, z2_add_self, add_zero]
            have heqh : h + h₂ = h₁ := h₁u _ ⟨(stepSub H m).1.add_mem ((Set.Finite.mem_toFinset _).mp hh) hh₂K, by rwa [← hT_simp]⟩
            rwa [hT_simp, heqh]
        have hex : (h₁ ∈ (stepSub H (m + 1)).1 ∧ T h₁ x ∈ D (m + 1)) ∨ (gs H m + h₂ ∈ (stepSub H (m + 1)).1 ∧ T (gs H m + h₂) x ∈ D (m + 1)) := by
          rcases lt_or_gt_of_ne hfy_ne with hlt | hgt
          · exact Or.inl ⟨Or.inl hh₁K, hy₁_mem.mpr hlt⟩
          · exact Or.inr ⟨Or.inr ⟨h₂, hh₂K, rfl⟩, hy₂_mem.mpr hgt⟩
        have huniq : ∀ u, u ∈ (stepSub H (m + 1)).1 ∧ T u x ∈ D (m + 1) → ∀ v, v ∈ (stepSub H (m + 1)).1 ∧ T v x ∈ D (m + 1) → u = v := by
          intro u ⟨huK, huD⟩ v ⟨hvK, hvD⟩
          rcases huK with hu | ⟨hu', hhu', rfl⟩ <;> rcases hvK with hv | ⟨hv', hhv', rfl⟩
          · exact (h₁u u ⟨hu, huD.1⟩).trans (h₁u v ⟨hv, hvD.1⟩).symm
          · have h_u := h₁u u ⟨hu, huD.1⟩; have h_v := h₂u hv' ⟨hhv', by rw [← hTa, add_comm]; exact hvD.1⟩
            subst h_u h_v; exact absurd (lt_trans (hy₁_mem.mp huD) (hy₂_mem.mp hvD)) (lt_irrefl _)
          · have h_u := h₂u hu' ⟨hhu', by rw [← hTa, add_comm]; exact huD.1⟩; have h_v := h₁u v ⟨hv, hvD.1⟩
            subst h_u h_v; exact absurd (lt_trans (hy₂_mem.mp huD) (hy₁_mem.mp hvD)) (lt_irrefl _)
          · have h_u := h₂u hu' ⟨hhu', by rw [← hTa, add_comm]; exact huD.1⟩
            have h_v := h₂u hv' ⟨hhv', by rw [← hTa, add_comm]; exact hvD.1⟩
            rw [h_u, h_v]
        rcases hex with h1 | h2
        · exact ⟨h₁, h1, fun v hv => huniq v hv h₁ h1⟩
        · exact ⟨gs H m + h₂, h2, fun v hv => huniq v hv _ h2⟩
    have hD_meas_le : ∀ m, μ (D m) = (2 ^ m : ℝ≥0∞)⁻¹ := fun m => by
      have hdisj : Pairwise fun a b : (stepSub H m).2.1.toFinset => Disjoint (T a.1 ⁻¹' D m) (T b.1 ⁻¹' D m) := by
        intro a b hab; rw [disjoint_left]; intro x hxa hxb
        obtain ⟨_, _, hu⟩ := (hD_props m).2.2 x ((hX1_mem a.1 x).mp ((hD_props m).2.1 hxa))
        exact hab (Subtype.ext ((hu a.1 ⟨(Set.Finite.mem_toFinset _).mp a.2, hxa⟩).trans (hu b.1 ⟨(Set.Finite.mem_toFinset _).mp b.2, hxb⟩).symm))
      have hX1_union : X₁ = ⋃ h : (stepSub H m).2.1.toFinset, T h.1 ⁻¹' D m := by
        ext x; constructor
        · intro hx; obtain ⟨h, ⟨hhK, hhD⟩, _⟩ := (hD_props m).2.2 x hx; exact mem_iUnion.mpr ⟨⟨h, (Set.Finite.mem_toFinset _).mpr hhK⟩, hhD⟩
        · intro hx; obtain ⟨h, hh⟩ := mem_iUnion.mp hx; exact (hX1_mem h.1 x).mp ((hD_props m).2.1 hh)
      have h1 : (1 : ℝ≥0∞) = (2 ^ m : ℝ≥0∞) * μ (D m) := by
        calc (1 : ℝ≥0∞) = μ X₁ := ((prob_compl_eq_zero_iff hX1_meas).mp hX1_null).symm
          _ = μ (⋃ h : (stepSub H m).2.1.toFinset, T h.1 ⁻¹' D m) := by rw [hX1_union]
          _ = ∑ h : (stepSub H m).2.1.toFinset, μ (T h.1 ⁻¹' D m) := by rw [measure_iUnion hdisj fun h => (hD_props m).1.preimage (hTmp h.1).measurable, tsum_fintype]
          _ = (2 ^ m : ℝ≥0∞) * μ (D m) := by simp_rw [(hTmp _).measure_preimage (hD_props m).1.nullMeasurableSet, Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_stepSub, nsmul_eq_mul]; norm_cast
      exact ENNReal.eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h1.symm)
    let N₀ : Set X := ⋂ m, D m
    have hN0_meas : MeasurableSet N₀ := MeasurableSet.iInter fun m => (hD_props m).1
    have hN0_null : μ N₀ = 0 := by
      refine le_antisymm (ge_of_tendsto (f := fun m : ℕ => ((2⁻¹ : ℝ≥0∞) ^ m)) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Eventually.of_forall fun m => ?_)) zero_le
      rw [← ENNReal.inv_pow]; exact (measure_mono (iInter_subset D m)).trans_eq (hD_meas_le m)
    let X₂ : Set X := X₁ \ ⋃ g : Z2Sum, T g ⁻¹' N₀
    have hX2_meas : MeasurableSet X₂ := hX1_meas.diff (MeasurableSet.iUnion fun g => hN0_meas.preimage (hTmp g).measurable)
    have hX2_null : μ X₂ᶜ = 0 := by
      dsimp only [X₂]; rw [Set.sdiff_eq, compl_inter, compl_compl]
      refine measure_union_null hX1_null (measure_iUnion_null fun g => ?_)
      rw [(hTmp g).measure_preimage hN0_meas.nullMeasurableSet]; exact hN0_null
    have hX2_inv : ∀ g x, x ∈ X₂ → T g x ∈ X₂ := fun g x ⟨hx1, hxN⟩ => by
      refine ⟨(hX1_mem g x).mpr hx1, fun hm => hxN ?_⟩
      obtain ⟨g', hg'⟩ := mem_iUnion.mp hm; exact mem_iUnion.mpr ⟨g' + g, by simpa [mem_preimage, hTa] using hg'⟩
    let E : ℕ → Set X := fun r => match Encodable.decode (α := ℚ) r with | some q => {x | f x ≤ q} | none => ∅
    have hE_meas : ∀ r, MeasurableSet (E r) := fun r => by
      dsimp [E]; cases Encodable.decode (α := ℚ) r with | none => exact MeasurableSet.empty | some q => exact measurableSet_le hf_meas measurable_const
    let codeList : ℕ → X → List Bool := fun k x => List.ofFn fun idx : Fin ((k + 1) * 2 ^ k) =>
      decide (T (evalMask (gs H) (idx.1 % 2 ^ k)) x ∈ E (idx.1 / 2 ^ k))
    let codeNat : ℕ → X → ℕ := fun k x => Encodable.encode (codeList k x)
    let S_k : ℕ → Set X := fun k => D k \ D (k + 1)
    have hSk_meas : ∀ k, MeasurableSet (S_k k) := fun k => (hD_props k).1.diff (hD_props (k + 1)).1
    have hSk_disj : Pairwise fun a b => Disjoint (S_k a) (S_k b) := by
      have hD_anti : ∀ {a b}, a ≤ b → D b ⊆ D a := fun hab => by induction hab with | refl => exact Subset.rfl | step _ ih => exact inter_subset_left.trans ih
      intro a b hab; rw [disjoint_left]; intro x hxa hxb
      rcases lt_or_gt_of_ne hab with hlt | hgt; exact hxa.2 (hD_anti hlt hxb.1); exact hxb.2 (hD_anti hgt hxa.1)
    let P : X → ℕ := fun x => @dite ℕ (∃ k, x ∈ S_k k) (Classical.propDecidable _)
      (fun h => Nat.pair (@Nat.find _ (Classical.decPred _) h) (codeNat (@Nat.find _ (Classical.decPred _) h) x) + 1) (fun _ => 0)
    have hP_pos : ∀ {x} (h : ∃ k, x ∈ S_k k), P x = Nat.pair (@Nat.find _ (Classical.decPred _) h) (codeNat (@Nat.find _ (Classical.decPred _) h) x) + 1 :=
      fun h => by dsimp only [P]; exact dif_pos h
    have hP_neg : ∀ {x} (h : ¬∃ k, x ∈ S_k k), P x = 0 := fun h => by dsimp only [P]; exact dif_neg h
    have hP_meas : Measurable P := by
      refine measurable_to_countable' fun n => ?_
      rcases n with _ | n
      · have heq : P ⁻¹' {0} = (⋃ k, S_k k)ᶜ := by
          ext x; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion]
          rcases Classical.em (∃ k, x ∈ S_k k) with h | h
          · rw [hP_pos h]; exact iff_of_false (Nat.succ_ne_zero _) (not_not.mpr h)
          · rw [hP_neg h]; exact iff_of_true rfl h
        rw [heq]; exact (MeasurableSet.iUnion hSk_meas).compl
      · have heq : P ⁻¹' {n + 1} = ⋃ k, S_k k ∩ {x | Nat.pair k (codeNat k x) = n} := by
          ext x; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred]
          constructor
          · intro hp; rcases Classical.em (∃ k, x ∈ S_k k) with h | h
            · rw [hP_pos h] at hp; exact ⟨@Nat.find _ (Classical.decPred _) h, (@Nat.find_spec _ (Classical.decPred _) h), Nat.succ_injective hp⟩
            · rw [hP_neg h] at hp; exact absurd hp (Nat.zero_ne_add_one n)
          · rintro ⟨k, hxk, hpk⟩; have h : ∃ j, x ∈ S_k j := ⟨k, hxk⟩
            have hfk : @Nat.find _ (Classical.decPred _) h = k := by by_contra hne; exact (disjoint_left.mp (hSk_disj hne)) (@Nat.find_spec _ (Classical.decPred _) h) hxk
            rw [hP_pos h, hfk, hpk]
        rw [heq]; refine MeasurableSet.iUnion fun k => (hSk_meas k).inter ?_
        have hcode_meas : Measurable (codeNat k) := by
          refine measurable_to_countable' fun c => ?_
          cases hc : Encodable.decode (α := List Bool) c with
          | none =>
            have hset : codeNat k ⁻¹' {c} = ∅ := by
              ext x; simp only [codeNat, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
              intro h; have hd := congr_arg (Encodable.decode (α := List Bool)) h; rw [Encodable.encodek, hc] at hd; cases hd
            rw [hset]; exact MeasurableSet.empty
          | some l =>
            by_cases he : Encodable.encode l = c ∧ l.length = (k + 1) * 2 ^ k
            · obtain ⟨rfl, hl⟩ := he
              have hset : codeNat k ⁻¹' {Encodable.encode l} = ⋂ idx : Fin ((k + 1) * 2 ^ k),
                  if l[idx.1]'(idx.2.trans_eq hl.symm) then T (evalMask (gs H) (idx.1 % 2 ^ k)) ⁻¹' E (idx.1 / 2 ^ k)
                  else (T (evalMask (gs H) (idx.1 % 2 ^ k)) ⁻¹' E (idx.1 / 2 ^ k))ᶜ := by
                ext x; simp only [codeNat, codeList, mem_preimage, mem_singleton_iff, mem_iInter]
                rw [Encodable.encode_injective.eq_iff, List.ext_getElem_iff]
                simp only [List.length_ofFn, List.getElem_ofFn]
                refine ⟨fun ⟨_, h⟩ idx => ?_, fun h => ⟨hl.symm, fun i hi1 hi2 => ?_⟩⟩
                · have := h idx.1 idx.2 (idx.2.trans_eq hl.symm); cases hb : l[idx.1]'(idx.2.trans_eq hl.symm) <;> simp only [hb, Bool.false_eq_true, if_true, if_false, mem_preimage, mem_compl_iff, decide_eq_true_eq, decide_eq_false_iff_not] at this ⊢ <;> exact this
                · have := h ⟨i, hi1⟩; cases hb : l[i] <;> simp only [hb, Bool.false_eq_true, if_true, if_false, mem_preimage, mem_compl_iff, decide_eq_true_eq, decide_eq_false_iff_not] at this ⊢ <;> exact this
              rw [hset]; refine MeasurableSet.iInter fun idx => ?_
              split_ifs <;> [exact (hE_meas _).preimage (hTmp _).measurable; exact ((hE_meas _).preimage (hTmp _).measurable).compl]
            · have hset : codeNat k ⁻¹' {c} = ∅ := by
                ext x; simp only [codeNat, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
                intro h; apply he; have hd : Encodable.decode (α := List Bool) (Encodable.encode (codeList k x)) = Encodable.decode c := congr_arg _ h
                rw [Encodable.encodek, hc] at hd; injection hd with hl
                exact ⟨hl ▸ h, hl ▸ (List.length_ofFn : (codeList k x).length = (k + 1) * 2 ^ k)⟩
              rw [hset]; exact MeasurableSet.empty
        exact ((measurable_from_top (f := Nat.pair k)).comp hcode_meas) (measurableSet_singleton n)
    refine ⟨P, hP_meas, X₂, hX2_meas, hX2_null, fun x hx y hy hφ => ?_⟩
    have hE_eq : ∀ r, x ∈ E r ↔ y ∈ E r := fun r => by
      obtain ⟨h, ⟨hhK, hDx⟩, _⟩ := (hD_props r).2.2 x hx.1; obtain ⟨j, hj, rfl⟩ := mem_stepSub_iff H r h hhK
      have hDx2 : T (evalMask (gs H) j) x ∈ X₂ := hX2_inv _ x hx
      have hex_k : ∃ k, T (evalMask (gs H) j) x ∈ S_k k := by
        have hnotAll : ∃ m, T (evalMask (gs H) j) x ∉ D m := by
          by_contra hall; simp only [not_exists, not_not] at hall
          exact hDx2.2 (mem_iUnion.mpr ⟨0, by dsimp only [N₀]; simpa [hT0] using mem_iInter.mpr hall⟩)
        let m₀ := Nat.find hnotAll
        have hm0_pos : 0 < m₀ := by
          by_contra h0; have hm0_zero : Nat.find hnotAll = 0 := Nat.le_zero.mp (not_lt.mp h0)
          exact (Nat.find_spec hnotAll) (by rw [hm0_zero]; dsimp only [D]; exact hDx2.1)
        refine ⟨m₀ - 1, not_not.mp (Nat.find_min hnotAll (Nat.sub_lt hm0_pos zero_lt_one)), ?_⟩
        rw [Nat.sub_add_cancel hm0_pos]; exact Nat.find_spec hnotAll
      let K := @Nat.find _ (Classical.decPred _) hex_k
      have hKr : r ≤ K := by
        by_contra hlt; have hk_succ : K + 1 ≤ r := Nat.succ_le_of_lt (not_le.mp hlt)
        have hD_anti : ∀ {a b}, a ≤ b → D b ⊆ D a := fun hab => by induction hab with | refl => exact Subset.rfl | step _ ih => exact inter_subset_left.trans ih
        exact (@Nat.find_spec _ (Classical.decPred _) hex_k).2 (by dsimp only [K] at hk_succ; exact hD_anti hk_succ hDx)
      have hp_eq := congr_fun hφ (evalMask (gs H) j); dsimp only at hp_eq
      have hxP : P (T (evalMask (gs H) j) x) = Nat.pair K (codeNat K (T (evalMask (gs H) j) x)) + 1 := hP_pos hex_k
      have hex_y : ∃ k, T (evalMask (gs H) j) y ∈ S_k k := by by_contra hn; rw [hxP, hP_neg hn] at hp_eq; exact Nat.succ_ne_zero _ hp_eq
      rw [hxP, hP_pos hex_y] at hp_eq
      have hpair := congr_arg Nat.unpair (Nat.succ_injective hp_eq)
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hpair
      have hKy : @Nat.find _ (Classical.decPred _) hex_y = K := hpair.1.symm
      have hlist : codeList K (T (evalMask (gs H) j) x) = codeList K (T (evalMask (gs H) j) y) :=
        Encodable.encode_injective (by have h2 := hpair.2; change codeNat K _ = codeNat (@Nat.find _ (Classical.decPred _) hex_y) _ at h2; rwa [hKy] at h2)
      have hjK : j < 2 ^ K := hj.trans_le (Nat.pow_le_pow_right (by norm_num) hKr)
      have hidx_lt : r * 2 ^ K + j < (K + 1) * 2 ^ K := by
        calc r * 2 ^ K + j < r * 2 ^ K + 2 ^ K := Nat.add_lt_add_left hjK _
          _ = (r + 1) * 2 ^ K := by ring
          _ ≤ (K + 1) * 2 ^ K := Nat.mul_le_mul_right _ (Nat.succ_le_succ hKr)
      have hbit := congr_fun (List.ofFn_injective hlist) ⟨r * 2 ^ K + j, hidx_lt⟩
      have hdiv : (r * 2 ^ K + j) / 2 ^ K = r := by rw [mul_comm r, Nat.mul_add_div (Nat.two_pow_pos K), Nat.div_eq_of_lt hjK, add_zero]
      have hmod : (r * 2 ^ K + j) % 2 ^ K = j := by rw [mul_comm r, Nat.mul_add_mod, Nat.mod_eq_of_lt hjK]
      simp only [hdiv, hmod, hT_inv] at hbit; exact decide_eq_decide.mp hbit
    refine hf_inj (le_antisymm ?_ ?_)
    · by_contra hlt; obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (not_le.mp hlt)
      have h2 : x ∈ E (Encodable.encode q) := (hE_eq _).mpr (by simpa [E, Encodable.encodek] using hq1.le)
      simp only [E, Encodable.encodek, mem_ofPred] at h2; linarith
    · by_contra hlt; obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (not_le.mp hlt)
      have h2 : y ∈ E (Encodable.encode q) := (hE_eq _).mp (by simpa [E, Encodable.encodek] using hq1.le)
      simp only [E, Encodable.encodek, mem_ofPred] at h2; linarith
