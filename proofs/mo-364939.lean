import OMAStatements.S_mo_364939

open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin
open OMA.S_mo_364939

namespace OMA.P364939

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma padicNorm_two : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := by
  simpa using (padicNorm.padicNorm_p (p := 2) (by norm_num))

private lemma padicNorm_two_pow (k : ℕ) : padicNorm 2 ((2 : ℚ) ^ k) = (2 : ℚ)⁻¹ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, padicNorm.mul, ih, padicNorm_two]

private def partialSum (g : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, if g i then (2 : ℤ) ^ i else 0

private lemma partialSum_sub_dvd (g : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    ((2 : ℤ) ^ m) ∣ (partialSum g n - partialSum g m) := by
  induction hmn with
  | refl => simp
  | @step k hmk ih =>
    have hstep : partialSum g (k + 1) - partialSum g m =
        (partialSum g k - partialSum g m) + (if g k then (2 : ℤ) ^ k else 0) := by
      simp only [partialSum, Finset.sum_range_succ]; ring
    rw [hstep]
    refine dvd_add ih ?_
    split_ifs
    · exact pow_dvd_pow (2 : ℤ) hmk
    · exact dvd_zero _

private lemma isCauSeq_partialSum (g : ℕ → Bool) :
    IsCauSeq (padicNorm 2) (fun n => (partialSum g n : ℚ)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℚ)⁻¹ < 1)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨q, hq⟩ := partialSum_sub_dvd g hn
  have hcast : ((partialSum g n : ℚ) - (partialSum g N : ℚ)) = (2 : ℚ) ^ N * (q : ℚ) := by
    exact_mod_cast hq
  rw [hcast, padicNorm.mul, padicNorm_two_pow]
  calc (2 : ℚ)⁻¹ ^ N * padicNorm 2 (q : ℚ)
      ≤ (2 : ℚ)⁻¹ ^ N * 1 := mul_le_mul_of_nonneg_left (padicNorm.of_int q) (by positivity)
    _ = (2 : ℚ)⁻¹ ^ N := mul_one _
    _ < ε := hN

private noncomputable def bitSeq (g : ℕ → Bool) : PadicSeq 2 :=
  ⟨fun n => (partialSum g n : ℚ), isCauSeq_partialSum g⟩

private noncomputable def fromBits (g : ℕ → Bool) : ℚ_[2] :=
  Padic.mk (bitSeq g)

private lemma fromBits_injective : Function.Injective fromBits := by
  classical
  intro g₁ g₂ heq
  by_contra hne
  have hex : ∃ k : ℕ, g₁ k ≠ g₂ k := Function.ne_iff.mp hne
  let k : ℕ := Nat.find hex
  have hk_ne : g₁ k ≠ g₂ k := Nat.find_spec hex
  have hk_min : ∀ i < k, g₁ i = g₂ i := fun i hi => by
    by_contra h
    exact Nat.find_min hex hi h
  have hprefix : partialSum g₁ k = partialSum g₂ k := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hk_min i (Finset.mem_range.mp hi)]
  have hlow : ∀ n : ℕ, k + 1 ≤ n →
      (2 : ℚ)⁻¹ ^ k ≤ padicNorm 2 ((partialSum g₁ n : ℚ) - (partialSum g₂ n : ℚ)) := by
    intro n hn
    obtain ⟨q₁, hq₁⟩ := partialSum_sub_dvd g₁ hn
    obtain ⟨q₂, hq₂⟩ := partialSum_sub_dvd g₂ hn
    let lead : ℤ := (if g₁ k then (2 : ℤ) ^ k else 0) - (if g₂ k then (2 : ℤ) ^ k else 0)
    have hdiff : partialSum g₁ n - partialSum g₂ n =
        lead + (2 : ℤ) ^ (k + 1) * (q₁ - q₂) := by
      have h1 : partialSum g₁ (k + 1) = partialSum g₁ k + (if g₁ k then (2 : ℤ) ^ k else 0) := by
        simp [partialSum, Finset.sum_range_succ]
      have h2 : partialSum g₂ (k + 1) = partialSum g₂ k + (if g₂ k then (2 : ℤ) ^ k else 0) := by
        simp [partialSum, Finset.sum_range_succ]
      dsimp only [lead]
      linarith
    have hlead_norm : padicNorm 2 (lead : ℚ) = (2 : ℚ)⁻¹ ^ k := by
      dsimp only [lead]
      cases hg1 : g₁ k <;> cases hg2 : g₂ k
      · exact absurd (hg1.trans hg2.symm) hk_ne
      · have hval : (((if false = true then (2 : ℤ) ^ k else 0) -
            (if true = true then (2 : ℤ) ^ k else 0) : ℤ) : ℚ) = -((2 : ℚ) ^ k) := by
          simp
        rw [hval, padicNorm.neg, padicNorm_two_pow]
      · have hval : (((if true = true then (2 : ℤ) ^ k else 0) -
            (if false = true then (2 : ℤ) ^ k else 0) : ℤ) : ℚ) = (2 : ℚ) ^ k := by
          simp
        rw [hval, padicNorm_two_pow]
      · exact absurd (hg1.trans hg2.symm) hk_ne
    have htail_norm : padicNorm 2 (-(((2 : ℤ) ^ (k + 1) * (q₁ - q₂) : ℤ) : ℚ)) ≤
        (2 : ℚ)⁻¹ ^ (k + 1) := by
      rw [padicNorm.neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, padicNorm.mul,
        padicNorm_two_pow]
      calc (2 : ℚ)⁻¹ ^ (k + 1) * padicNorm 2 ((q₁ - q₂ : ℤ) : ℚ)
          ≤ (2 : ℚ)⁻¹ ^ (k + 1) * 1 :=
            mul_le_mul_of_nonneg_left (padicNorm.of_int (q₁ - q₂)) (by positivity)
        _ = (2 : ℚ)⁻¹ ^ (k + 1) := mul_one _
    have htri : padicNorm 2 (lead : ℚ) ≤
        max (padicNorm 2 ((partialSum g₁ n : ℚ) - (partialSum g₂ n : ℚ)))
          (padicNorm 2 (-(((2 : ℤ) ^ (k + 1) * (q₁ - q₂) : ℤ) : ℚ))) := by
      have hcast : ((partialSum g₁ n : ℚ) - (partialSum g₂ n : ℚ)) =
          (lead : ℚ) + (((2 : ℤ) ^ (k + 1) * (q₁ - q₂) : ℤ) : ℚ) := by
        exact_mod_cast hdiff
      have hrewrite : (lead : ℚ) =
          ((partialSum g₁ n : ℚ) - (partialSum g₂ n : ℚ)) +
            (-(((2 : ℤ) ^ (k + 1) * (q₁ - q₂) : ℤ) : ℚ)) := by
        linarith
      rw [hrewrite]
      exact padicNorm.nonarchimedean
    have hstrict : (2 : ℚ)⁻¹ ^ (k + 1) < (2 : ℚ)⁻¹ ^ k := by
      rw [pow_succ]
      have hp : (0 : ℚ) < (2 : ℚ)⁻¹ ^ k := by positivity
      linarith
    rw [hlead_norm] at htri
    rcases le_max_iff.mp htri with h | h
    · exact h
    · linarith
  have hlim : CauSeq.LimZero (bitSeq g₁ - bitSeq g₂) := Quotient.exact heq
  obtain ⟨N, hN⟩ := hlim ((2 : ℚ)⁻¹ ^ k) (by positivity)
  have h1 := hN (max N (k + 1)) (le_max_left _ _)
  have h2 := hlow (max N (k + 1)) (le_max_right _ _)
  exact not_lt_of_ge h2 h1

private lemma not_countable_padic : ¬ Countable ℚ_[2] := by
  intro hcnt
  have hbits : Countable (ℕ → Bool) := fromBits_injective.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have hcontra := congrFun hn n
  cases h : f n n <;> simp [h] at hcontra

private lemma countable_finsupp {α β : Type*} [Countable α] [Countable β] [Zero β] :
    Countable (α →₀ β) := by
  classical
  let graph : (α →₀ β) → Finset (α × β) := fun f => f.support.image fun a => (a, f a)
  have hinj : Function.Injective graph := by
    intro f g hfg
    ext a
    by_cases hfa : a ∈ f.support
    · have hmem : (a, f a) ∈ graph g := by
        rw [← hfg]
        exact Finset.mem_image_of_mem _ hfa
      simp only [graph, Finset.mem_image] at hmem
      obtain ⟨b, _, hba⟩ := hmem
      have hab : b = a := (Prod.mk.inj hba).1
      have hval : g b = f a := (Prod.mk.inj hba).2
      rw [hab] at hval
      exact hval.symm
    · have hf0 : f a = 0 := Finsupp.notMem_support_iff.mp hfa
      by_cases hga : a ∈ g.support
      · have hmem : (a, g a) ∈ graph f := by
          rw [hfg]
          exact Finset.mem_image_of_mem _ hga
        simp only [graph, Finset.mem_image] at hmem
        obtain ⟨b, hb, hba⟩ := hmem
        have hab : b = a := (Prod.mk.inj hba).1
        rw [hab] at hb
        exact absurd hb hfa
      · rw [hf0, Finsupp.notMem_support_iff.mp hga]
  exact hinj.countable

private lemma exists_two_in_transcendenceBasis
    {B : Set ℚ_[2]} (hB : IsTranscendenceBasis ℚ ((↑) : B → ℚ_[2])) :
    ∃ b₁ b₂ : B, b₁ ≠ b₂ := by
  classical
  by_contra hno
  have hsub : Subsingleton B := ⟨fun a b => by
    by_contra hab
    exact hno ⟨a, b, hab⟩⟩
  let K := IntermediateField.adjoin ℚ (Set.range ((↑) : B → ℚ_[2]))
  have hK_cnt : Countable K := by
    have : Countable (B →₀ ℕ) := countable_finsupp
    have : Countable ((B →₀ ℕ) →₀ ℚ) := countable_finsupp
    have : Countable (MvPolynomial B ℚ) :=
      (show Function.Injective (AddMonoidAlgebra.coeff (R := ℚ) (M := B →₀ ℕ)) from
        fun ⟨_⟩ ⟨_⟩ h => congrArg AddMonoidAlgebra.ofCoeff h).countable
    have hrange_cnt : Countable (Algebra.adjoin ℚ (Set.range ((↑) : B → ℚ_[2]))) :=
      (hB.1.aevalEquiv.symm.injective).countable
    let S : Set ℚ_[2] := {x | ∃ a b : Algebra.adjoin ℚ (Set.range ((↑) : B → ℚ_[2])),
      b.1 ≠ 0 ∧ x = a.1 / b.1}
    have hK_sub : (K : Set ℚ_[2]) ⊆ S := by
      intro x hx
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj
        (nonZeroDivisors (Algebra.adjoin ℚ (Set.range ((↑) : B → ℚ_[2])))) (⟨x, hx⟩ : K)
      have hb_ne : (b.1 : ℚ_[2]) ≠ 0 := by
        intro hb0
        have hb0' : b.1 = 0 := Subtype.ext hb0
        have hmem := b.2
        rw [mem_nonZeroDivisors_iff_ne_zero] at hmem
        exact hmem hb0'
      refine ⟨a, b.1, hb_ne, ?_⟩
      have hab' : x * (b.1 : ℚ_[2]) = (a : ℚ_[2]) := congrArg Subtype.val hab
      exact eq_div_of_mul_eq hb_ne hab'
    have hS_cnt : Countable S := by
      let f : Algebra.adjoin ℚ (Set.range ((↑) : B → ℚ_[2])) ×
          Algebra.adjoin ℚ (Set.range ((↑) : B → ℚ_[2])) → ℚ_[2] :=
        fun p => p.1.1 / p.2.1
      have hsub_range : S ⊆ Set.range f := by
        rintro x ⟨a, b, _, rfl⟩
        exact ⟨(a, b), rfl⟩
      exact (Set.countable_range f).mono hsub_range |>.to_subtype
    exact (Set.countable_coe_iff.mp hS_cnt).mono hK_sub |>.to_subtype
  have halg : Algebra.IsAlgebraic K ℚ_[2] := hB.isAlgebraic_field
  have : Countable (ℕ →₀ K) := countable_finsupp
  have : Countable (AddMonoidAlgebra K ℕ) :=
    (show Function.Injective (AddMonoidAlgebra.coeff (R := K) (M := ℕ)) from
      fun ⟨_⟩ ⟨_⟩ h => congrArg AddMonoidAlgebra.ofCoeff h).countable
  have : Countable (Polynomial K) := (Polynomial.toFinsuppIso K).injective.countable
  have hcover : (Set.univ : Set ℚ_[2]) ⊆
      ⋃ P : {P : Polynomial K // P ≠ 0},
        ((P.1.map (algebraMap K ℚ_[2])).roots.toFinset : Set ℚ_[2]) := by
    intro x _
    obtain ⟨P, hPne, hPx⟩ := halg.isAlgebraic x
    refine Set.mem_iUnion.mpr ⟨⟨P, hPne⟩, ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hPne),
      Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map]
    exact hPx
  have huniv_cnt : (Set.univ : Set ℚ_[2]).Countable :=
    (Set.countable_iUnion fun P => (P.1.map (algebraMap K ℚ_[2])).roots.toFinset.countable_toSet).mono
      hcover
  exact not_countable_padic (Set.countable_univ_iff.mp huniv_cnt)

/-- Wrapper around `TrivSqZeroExt ℚ_[2] ℚ_[2]` with no pre-existing `Algebra K` instance. -/
private def DualQ2 : Type := TrivSqZeroExt ℚ_[2] ℚ_[2]

private noncomputable instance : CommRing DualQ2 :=
  inferInstanceAs (CommRing (TrivSqZeroExt ℚ_[2] ℚ_[2]))

private lemma exists_derivation_of_transcendenceBasis
    {B : Set ℚ_[2]} (hB : IsTranscendenceBasis ℚ ((↑) : B → ℚ_[2]))
    (w : B → ℚ_[2]) :
    ∃ D : ℚ_[2] → ℚ_[2],
      (∀ x y, D (x + y) = D x + D y) ∧
      (∀ x y, D (x * y) = x * D y + y * D x) ∧
      D 1 = 0 ∧
      (∀ b : B, D b.1 = w b) := by
  classical
  let A := Algebra.adjoin ℚ (Set.range ((↑) : B → ℚ_[2]))
  let K := IntermediateField.adjoin ℚ (Set.range ((↑) : B → ℚ_[2]))
  let φ₀ : MvPolynomial B ℚ →ₐ[ℚ] TrivSqZeroExt ℚ_[2] ℚ_[2] :=
    MvPolynomial.aeval (fun b : B => TrivSqZeroExt.inl b.1 + TrivSqZeroExt.inr (w b))
  let φ₁ : A →ₐ[ℚ] TrivSqZeroExt ℚ_[2] ℚ_[2] := φ₀.comp hB.1.aevalEquiv.symm.toAlgHom
  have hfst_φ₀ : (TrivSqZeroExt.fstHom ℚ ℚ_[2] ℚ_[2]).comp φ₀ =
      MvPolynomial.aeval ((↑) : B → ℚ_[2]) := by
    apply MvPolynomial.algHom_ext
    intro b
    simp [φ₀, TrivSqZeroExt.fst_add]
  have hfst_φ₁ : ∀ a : A, TrivSqZeroExt.fst (φ₁ a) = a.1 := by
    intro a
    have h1 := AlgHom.congr_fun hfst_φ₀ (hB.1.aevalEquiv.symm a)
    change TrivSqZeroExt.fst (φ₁ a) = MvPolynomial.aeval ((↑) : B → ℚ_[2]) (hB.1.aevalEquiv.symm a) at h1
    rw [h1]
    exact congrArg Subtype.val (hB.1.aevalEquiv.apply_symm_apply a)
  have hunit : ∀ y : nonZeroDivisors A, IsUnit (φ₁.toRingHom y.1) := by
    intro y
    have hy0 : (y.1 : ℚ_[2]) ≠ 0 := by
      intro h0
      have hy0' : y.1 = 0 := Subtype.ext h0
      exact (mem_nonZeroDivisors_iff_ne_zero.mp y.2) hy0'
    let u : TrivSqZeroExt ℚ_[2] ℚ_[2] := φ₁ y.1
    have hufst : TrivSqZeroExt.fst u = y.1.1 := hfst_φ₁ y.1
    let inv_u : TrivSqZeroExt ℚ_[2] ℚ_[2] := TrivSqZeroExt.inl (y.1.1)⁻¹ -
      TrivSqZeroExt.inr ((y.1.1)⁻¹ * (y.1.1)⁻¹ * TrivSqZeroExt.snd u)
    refine isUnit_iff_exists_inv.mpr ⟨inv_u, ?_⟩
    change u * inv_u = 1
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_one]
      dsimp only [inv_u]
      rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, sub_zero,
        hufst, mul_inv_cancel₀ hy0]
    · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one]
      dsimp only [inv_u]
      rw [TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, sub_zero,
        TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_sub, hufst]
      simp only [op_smul_eq_smul, smul_eq_mul]
      field_simp [hy0]
      ring
  let toDual : TrivSqZeroExt ℚ_[2] ℚ_[2] ≃+* DualQ2 := RingEquiv.refl _
  let φ₂ : K →+* DualQ2 :=
    toDual.toRingHom.comp (IsLocalization.lift (M := nonZeroDivisors A) (g := φ₁.toRingHom) hunit)
  have hφ₂_comp : ∀ a : A, toDual.symm (φ₂ (algebraMap A K a)) = φ₁ a :=
    fun a => IsLocalization.lift_eq (M := nonZeroDivisors A) hunit a
  let fstRing : DualQ2 →+* ℚ_[2] :=
    (TrivSqZeroExt.fstHom ℚ ℚ_[2] ℚ_[2]).toRingHom.comp toDual.symm.toRingHom
  have hfst_φ₂ : ∀ x : K, fstRing (φ₂ x) = x.1 := by
    have hcomp : fstRing.comp φ₂ = K.val.toRingHom := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors A)
      ext a
      simp only [RingHom.comp_apply, fstRing, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change TrivSqZeroExt.fst (toDual.symm (φ₂ (algebraMap A K a))) = a.1
      rw [hφ₂_comp a, hfst_φ₁ a]
    intro x
    exact RingHom.congr_fun hcomp x
  let : Algebra K DualQ2 := φ₂.toAlgebra
  let I : Ideal DualQ2 := RingHom.ker fstRing
  have hI_sq : I ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [Ideal.mem_bot]
    rw [RingHom.mem_ker] at ha hb
    change TrivSqZeroExt.fst (toDual.symm a) = 0 at ha
    change TrivSqZeroExt.fst (toDual.symm b) = 0 at hb
    apply toDual.symm.injective
    apply TrivSqZeroExt.ext <;> simp [ha, hb]
  have hI_nil : IsNilpotent I := ⟨2, hI_sq⟩
  have hfst_surj : Function.Surjective fstRing :=
    fun x => ⟨toDual (TrivSqZeroExt.inl x), by simp [fstRing]⟩
  let eRing : DualQ2 ⧸ I ≃+* ℚ_[2] := RingHom.quotientKerEquivOfSurjective hfst_surj
  have heRing_mk : ∀ s : DualQ2, eRing (Ideal.Quotient.mk I s) = fstRing s :=
    fun _ => rfl
  let gQuot : ℚ_[2] →ₐ[K] DualQ2 ⧸ I :=
    { eRing.symm.toRingHom with
      commutes' := fun x => by
        apply eRing.injective
        change eRing (eRing.symm x.1) = eRing (Ideal.Quotient.mk I (φ₂ x))
        rw [RingEquiv.apply_symm_apply, heRing_mk, hfst_φ₂ x] }
  have halg : Algebra.IsAlgebraic K ℚ_[2] := hB.isAlgebraic_field
  have : Algebra.IsSeparable K ℚ_[2] :=
    ⟨fun x => (minpoly.irreducible (halg.isAlgebraic x).isIntegral).separable⟩
  have : Algebra.FormallyEtale K ℚ_[2] := Algebra.FormallyEtale.of_isSeparable K ℚ_[2]
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift I hI_nil gQuot
  have hfst_g : ∀ x : ℚ_[2], TrivSqZeroExt.fst (toDual.symm (g x)) = x := by
    intro x
    have h1 := AlgHom.congr_fun hg x
    change Ideal.Quotient.mk I (g x) = eRing.symm x at h1
    have h2 := congrArg eRing h1
    rw [heRing_mk, RingEquiv.apply_symm_apply] at h2
    exact h2
  refine ⟨fun x => TrivSqZeroExt.snd (toDual.symm (g x)), ?_, ?_, ?_, ?_⟩
  · intro x y
    dsimp only
    rw [map_add, map_add, TrivSqZeroExt.snd_add]
  · intro x y
    dsimp only
    rw [map_mul, map_mul, TrivSqZeroExt.snd_mul, hfst_g x, hfst_g y]
    simp only [op_smul_eq_smul, smul_eq_mul]
  · dsimp only
    rw [map_one, map_one, TrivSqZeroExt.snd_one]
  · intro b
    dsimp only
    have hb_memA : b.1 ∈ A := Algebra.subset_adjoin ⟨b, rfl⟩
    have hb_memK : b.1 ∈ K := IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
    have hgb : g b.1 = φ₂ ⟨b.1, hb_memK⟩ := g.commutes ⟨b.1, hb_memK⟩
    have hφ2b : toDual.symm (φ₂ ⟨b.1, hb_memK⟩) = φ₁ ⟨b.1, hb_memA⟩ := hφ₂_comp ⟨b.1, hb_memA⟩
    have hφ1b : φ₁ ⟨b.1, hb_memA⟩ = TrivSqZeroExt.inl b.1 + TrivSqZeroExt.inr (w b) := by
      have hpre : hB.1.aevalEquiv.symm ⟨b.1, hb_memA⟩ = MvPolynomial.X b := by
        apply hB.1.aevalEquiv.injective
        apply Subtype.ext
        change (hB.1.aevalEquiv (hB.1.aevalEquiv.symm ⟨b.1, hb_memA⟩)).1 =
          MvPolynomial.aeval ((↑) : B → ℚ_[2]) (MvPolynomial.X b)
        simp
      simp [φ₁, φ₀, hpre]
    rw [hgb, hφ2b, hφ1b, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      zero_add]

private lemma derivation_nat_mul {D : ℚ_[2] → ℚ_[2]}
    (hadd : ∀ x y, D (x + y) = D x + D y) (h1 : D 1 = 0)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) (k : ℕ) (x : ℚ_[2]) :
    D ((k : ℚ_[2]) * x) = (k : ℚ_[2]) * D x := by
  have hDnat : ∀ n : ℕ, D (n : ℚ_[2]) = 0 := by
    intro n
    induction n with
    | zero =>
      have h0 : D 0 = 0 := by
        have := hadd 0 0; simp at this; exact this
      simpa using h0
    | succ n ih =>
      push_cast
      rw [hadd, ih, h1, add_zero]
  rw [hmul, hDnat, mul_zero, add_zero]

private lemma norm_two_padic : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 2))

private lemma exists_pow_two_mul_mem_padicInt (x : ℚ_[2]) :
    ∃ m : ℕ, ‖(2 : ℚ_[2]) ^ m * x‖ ≤ 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
  refine ⟨m, ?_⟩
  rw [norm_mul, norm_pow, norm_two_padic]
  have hpow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  have hle : ‖x‖ ≤ (2 : ℝ) ^ m := hm.le.trans hpow
  have hinv : ((2 : ℝ)⁻¹) ^ m * ‖x‖ = ‖x‖ / (2 : ℝ) ^ m := by
    rw [inv_pow, div_eq_inv_mul]
  rw [hinv, div_le_one (by positivity)]
  exact hle

private lemma padicInt_split_pow (a : ℤ_[2]) (N : ℕ) :
    ∃ (a₀ : ℤ) (a₁ : ℤ_[2]), a = (a₀ : ℤ_[2]) + (2 : ℤ_[2]) ^ N * a₁ := by
  let a₀ : ℤ := ((PadicInt.toZModPow N a).val : ℤ)
  have hker : a - (a₀ : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow N) := by
    rw [RingHom.mem_ker, map_sub, map_intCast, sub_eq_zero]
    dsimp only [a₀]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [PadicInt.ker_toZModPow N, Ideal.mem_span_singleton] at hker
  obtain ⟨a₁, ha₁⟩ := hker
  refine ⟨a₀, a₁, ?_⟩
  have h2 : ((2 : ℕ) : ℤ_[2]) ^ N = (2 : ℤ_[2]) ^ N := by norm_num
  rw [h2] at ha₁
  linear_combination ha₁

/-- Multiplication ring homomorphism `ℤ_[2] ⊗[ℤ] ℤ_[2] →+* ℤ_[2]`. -/
private noncomputable def mulHom : (ℤ_[2] ⊗[ℤ] ℤ_[2]) →+* ℤ_[2] :=
  (Algebra.TensorProduct.lift (AlgHom.id ℤ ℤ_[2]) (AlgHom.id ℤ ℤ_[2])
    (fun _ _ => Commute.all _ _)).toRingHom

private lemma mulHom_tmul (a b : ℤ_[2]) : mulHom (a ⊗ₜ[ℤ] b) = a * b := by
  simp [mulHom]

/-- `μQ : R →+* ℚ_[2]`. -/
private noncomputable def mulQ : (ℤ_[2] ⊗[ℤ] ℤ_[2]) →+* ℚ_[2] :=
  PadicInt.Coe.ringHom.comp mulHom

private lemma mulQ_tmul (a b : ℤ_[2]) : mulQ (a ⊗ₜ[ℤ] b) = (a : ℚ_[2]) * (b : ℚ_[2]) := by
  simp [mulQ, mulHom_tmul]
  rfl

private lemma norm_mulQ_le_one (r : ℤ_[2] ⊗[ℤ] ℤ_[2]) : ‖mulQ r‖ ≤ 1 := by
  change ‖(mulHom r : ℚ_[2])‖ ≤ 1
  exact (mulHom r).2

/-- Bilinear lift `δ D : ℤ_[2] ⊗[ℤ] ℤ_[2] →ₗ[ℤ] ℚ_[2]` sending `a ⊗ b ↦ D a * b`. -/
private noncomputable def deltaMap (D : ℚ_[2] → ℚ_[2])
    (hadd : ∀ x y, D (x + y) = D x + D y) : (ℤ_[2] ⊗[ℤ] ℤ_[2]) →ₗ[ℤ] ℚ_[2] :=
  TensorProduct.lift
    (LinearMap.mk₂ ℤ (fun (a b : ℤ_[2]) => D (a : ℚ_[2]) * (b : ℚ_[2]))
      (fun a₁ a₂ b => by simp [hadd, add_mul])
      (fun c a b => by
        have hcz : ∀ z : ℤ, ∀ x : ℚ_[2], D ((z : ℚ_[2]) * x) = (z : ℚ_[2]) * D x := by
          intro z x
          induction z using Int.induction_on with
          | zero =>
            have h0 : D 0 = 0 := by have := hadd 0 0; simp at this; exact this
            simp [h0]
          | succ n ih =>
            push_cast at ih ⊢
            rw [add_mul, one_mul, hadd, ih, add_mul, one_mul]
          | pred n ih =>
            have hneg : ∀ u : ℚ_[2], D (-u) = -D u := fun u => by
              have h0 : D 0 = 0 := by have := hadd 0 0; simp at this; exact this
              have := hadd u (-u); rw [add_neg_cancel, h0] at this; exact eq_neg_of_add_eq_zero_right this.symm
            push_cast at ih ⊢
            rw [sub_mul, one_mul, sub_eq_add_neg, hadd, ih, hneg, sub_mul, one_mul, sub_eq_add_neg]
        change D (((c • a : ℤ_[2]) : ℚ_[2])) * (b : ℚ_[2]) = c • (D (a : ℚ_[2]) * (b : ℚ_[2]))
        rw [zsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_intCast, hcz c (a : ℚ_[2]),
          zsmul_eq_mul, mul_assoc])
      (fun a b₁ b₂ => by simp [mul_add])
      (fun c a b => by
        change D (a : ℚ_[2]) * (((c • b : ℤ_[2]) : ℚ_[2])) = c • (D (a : ℚ_[2]) * (b : ℚ_[2]))
        rw [zsmul_eq_mul, PadicInt.coe_mul, PadicInt.coe_intCast, zsmul_eq_mul]
        ring))

private lemma deltaMap_tmul {D : ℚ_[2] → ℚ_[2]} (hadd : ∀ x y, D (x + y) = D x + D y)
    (a b : ℤ_[2]) : deltaMap D hadd (a ⊗ₜ[ℤ] b) = D (a : ℚ_[2]) * (b : ℚ_[2]) :=
  TensorProduct.lift.tmul _ _

private lemma deltaMap_mul {D : ℚ_[2] → ℚ_[2]}
    (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x)
    (r u : ℤ_[2] ⊗[ℤ] ℤ_[2]) :
    deltaMap D hadd (r * u) = deltaMap D hadd r * mulQ u + mulQ r * deltaMap D hadd u := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add r₁ r₂ ih₁ ih₂ =>
    rw [add_mul, map_add, map_add, map_add, ih₁, ih₂]
    ring
  | tmul a b =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ ih₁ ih₂ =>
      rw [mul_add, map_add, map_add, map_add, ih₁, ih₂]
      ring
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, deltaMap_tmul, deltaMap_tmul, deltaMap_tmul,
        mulQ_tmul, mulQ_tmul, PadicInt.coe_mul, PadicInt.coe_mul, hmul]
      ring

end OMA.P364939

open OMA.P364939 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_364939.main) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hmain
  have hcoh : IsCoherentRing (ℤ_[2] ⊗[ℤ] ℤ_[2]) := hmain 2
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℚ ℚ_[2]
  obtain ⟨b₁, b₂, hb_ne⟩ := exists_two_in_transcendenceBasis hB
  obtain ⟨D₁, hD1_add, hD1_mul, hD1_one, hD1_val⟩ :=
    exists_derivation_of_transcendenceBasis hB (fun b => if b = b₁ then (1 : ℚ_[2]) else 0)
  obtain ⟨D₂, hD2_add, hD2_mul, hD2_one, hD2_val⟩ :=
    exists_derivation_of_transcendenceBasis hB (fun b => if b = b₂ then (1 : ℚ_[2]) else 0)
  obtain ⟨m₁, hm₁⟩ := exists_pow_two_mul_mem_padicInt b₁.1
  obtain ⟨m₂, hm₂⟩ := exists_pow_two_mul_mem_padicInt b₂.1
  let t : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ m₁ * b₁.1, hm₁⟩
  let s : ℤ_[2] := ⟨(2 : ℚ_[2]) ^ m₂ * b₂.1, hm₂⟩
  have hD1_t : D₁ (t : ℚ_[2]) = (2 : ℚ_[2]) ^ m₁ := by
    change D₁ ((2 : ℚ_[2]) ^ m₁ * b₁.1) = (2 : ℚ_[2]) ^ m₁
    have hpow : ((2 ^ m₁ : ℕ) : ℚ_[2]) = (2 : ℚ_[2]) ^ m₁ := by norm_num
    rw [← hpow, derivation_nat_mul hD1_add hD1_one hD1_mul (2 ^ m₁) b₁.1, hD1_val b₁]
    simp [hpow]
  have hD1_s : D₁ (s : ℚ_[2]) = 0 := by
    change D₁ ((2 : ℚ_[2]) ^ m₂ * b₂.1) = 0
    have hpow : ((2 ^ m₂ : ℕ) : ℚ_[2]) = (2 : ℚ_[2]) ^ m₂ := by norm_num
    rw [← hpow, derivation_nat_mul hD1_add hD1_one hD1_mul (2 ^ m₂) b₂.1, hD1_val b₂]
    simp [hb_ne.symm]
  have hD2_s : D₂ (s : ℚ_[2]) = (2 : ℚ_[2]) ^ m₂ := by
    change D₂ ((2 : ℚ_[2]) ^ m₂ * b₂.1) = (2 : ℚ_[2]) ^ m₂
    have hpow : ((2 ^ m₂ : ℕ) : ℚ_[2]) = (2 : ℚ_[2]) ^ m₂ := by norm_num
    rw [← hpow, derivation_nat_mul hD2_add hD2_one hD2_mul (2 ^ m₂) b₂.1, hD2_val b₂]
    simp [hpow]
  let R := ℤ_[2] ⊗[ℤ] ℤ_[2]
  let x : R := t ⊗ₜ[ℤ] (1 : ℤ_[2]) - (1 : ℤ_[2]) ⊗ₜ[ℤ] t
  let y : R := s ⊗ₜ[ℤ] (1 : ℤ_[2]) - (1 : ℤ_[2]) ⊗ₜ[ℤ] s
  have hmulQ_x : mulQ x = 0 := by
    simp [x, map_sub, mulQ_tmul]
  have hmulQ_y : mulQ y = 0 := by
    simp [y, map_sub, mulQ_tmul]
  have hδ1_x : deltaMap D₁ hD1_add x = (2 : ℚ_[2]) ^ m₁ := by
    simp [x, map_sub, deltaMap_tmul, hD1_t, hD1_one]
  have hδ1_y : deltaMap D₁ hD1_add y = 0 := by
    simp [y, map_sub, deltaMap_tmul, hD1_s, hD1_one]
  have hδ2_y : deltaMap D₂ hD2_add y = (2 : ℚ_[2]) ^ m₂ := by
    simp [y, map_sub, deltaMap_tmul, hD2_s, hD2_one]
  let I : Ideal R := Ideal.span ({x, y} : Set R)
  have hI_fg : I.FG := ⟨{x, y}, by simp [I]⟩
  have hI_fp : Module.FinitePresentation R I := hcoh I hI_fg
  let φ : (Fin 2 → R) →ₗ[R] I :=
    { toFun := fun v => ⟨v 0 * x - v 1 * y,
        I.sub_mem (I.mul_mem_left (v 0) (Ideal.subset_span (by simp)))
          (I.mul_mem_left (v 1) (Ideal.subset_span (by simp)))⟩
      map_add' := fun v w => by ext; simp [add_mul]; ring
      map_smul' := fun r v => by ext; simp [mul_assoc, mul_sub] }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    rw [show I = Ideal.span {x, y} from rfl, Ideal.mem_span_pair] at hz
    obtain ⟨a, b, hab⟩ := hz
    refine ⟨![a, -b], ?_⟩
    ext
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination hab
  have hker_fg : (LinearMap.ker φ).FG := @Module.FinitePresentation.fg_ker R (Fin 2 → R) I
    _ _ _ _ _ inferInstance hI_fp φ hφ_surj
  obtain ⟨G, hG⟩ := hker_fg
  have hker_mulQ : ∀ v ∈ LinearMap.ker φ, mulQ (v 0) = 0 := by
    intro v hv
    have hv_eq : v 0 * x = v 1 * y := by
      have h0 : (φ v).1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
      exact sub_eq_zero.mp h0
    have hδ := congrArg (deltaMap D₁ hD1_add) hv_eq
    rw [deltaMap_mul hD1_add hD1_mul, deltaMap_mul hD1_add hD1_mul,
      hmulQ_x, hmulQ_y, hδ1_x, hδ1_y] at hδ
    simp only [mul_zero, zero_add] at hδ
    have h2ne : ((2 : ℚ_[2]) ^ m₁) ≠ 0 := pow_ne_zero m₁ (by norm_num)
    exact (mul_eq_zero.mp hδ).resolve_right h2ne
  let M : ℝ := ∑ g ∈ G, ‖deltaMap D₂ hD2_add (g 0)‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hker_bound : ∀ v ∈ LinearMap.ker φ, ‖deltaMap D₂ hD2_add (v 0)‖ ≤ M := by
    intro v hv
    rw [← hG, Submodule.mem_span_finset] at hv
    obtain ⟨c, hc_supp, hc_sum⟩ := hv
    have hv0 : v 0 = ∑ g ∈ G, c g * g 0 := by
      have h0 := congrFun hc_sum.symm 0
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    rw [hv0, map_sum]
    refine (norm_sum_le G _).trans ?_
    refine Finset.sum_le_sum fun g hg => ?_
    have hg_ker : g ∈ LinearMap.ker φ := by
      rw [← hG]; exact Submodule.subset_span hg
    rw [deltaMap_mul hD2_add hD2_mul, hker_mulQ g hg_ker, mul_zero, zero_add, norm_mul]
    calc ‖mulQ (c g)‖ * ‖deltaMap D₂ hD2_add (g 0)‖
        ≤ 1 * ‖deltaMap D₂ hD2_add (g 0)‖ :=
          mul_le_mul_of_nonneg_right (norm_mulQ_le_one (c g)) (norm_nonneg _)
      _ = ‖deltaMap D₂ hD2_add (g 0)‖ := one_mul _
  let N : ℕ := m₂ + Nat.ceil M + 1
  obtain ⟨t₀, t₁, ht_split⟩ := padicInt_split_pow t N
  obtain ⟨s₀, s₁, hs_split⟩ := padicInt_split_pow s N
  let xN : R := t₁ ⊗ₜ[ℤ] (1 : ℤ_[2]) - (1 : ℤ_[2]) ⊗ₜ[ℤ] t₁
  let yN : R := s₁ ⊗ₜ[ℤ] (1 : ℤ_[2]) - (1 : ℤ_[2]) ⊗ₜ[ℤ] s₁
  have hx_eq : x = ((2 : ℤ) ^ N) • xN := by
    have ht0 : (t₀ : ℤ_[2]) ⊗ₜ[ℤ] (1 : ℤ_[2]) = (1 : ℤ_[2]) ⊗ₜ[ℤ] (t₀ : ℤ_[2]) := by
      have h1 : (t₀ : ℤ_[2]) = t₀ • (1 : ℤ_[2]) := by simp
      rw [h1, TensorProduct.smul_tmul]
    have h2pow : ((2 : ℤ_[2]) ^ N) = ((2 : ℤ) ^ N) • (1 : ℤ_[2]) := by simp
    dsimp only [x, xN]
    rw [ht_split, TensorProduct.add_tmul, TensorProduct.tmul_add, ht0]
    have hmulL : ((2 : ℤ_[2]) ^ N * t₁) ⊗ₜ[ℤ] (1 : ℤ_[2]) =
        ((2 : ℤ) ^ N) • (t₁ ⊗ₜ[ℤ] (1 : ℤ_[2])) := by
      rw [h2pow, smul_mul_assoc, one_mul, TensorProduct.smul_tmul']
    have hmulR : (1 : ℤ_[2]) ⊗ₜ[ℤ] ((2 : ℤ_[2]) ^ N * t₁) =
        ((2 : ℤ) ^ N) • ((1 : ℤ_[2]) ⊗ₜ[ℤ] t₁) := by
      rw [h2pow, smul_mul_assoc, one_mul, TensorProduct.tmul_smul]
    rw [hmulL, hmulR, smul_sub]
    abel
  have hy_eq : y = ((2 : ℤ) ^ N) • yN := by
    have hs0 : (s₀ : ℤ_[2]) ⊗ₜ[ℤ] (1 : ℤ_[2]) = (1 : ℤ_[2]) ⊗ₜ[ℤ] (s₀ : ℤ_[2]) := by
      have h1 : (s₀ : ℤ_[2]) = s₀ • (1 : ℤ_[2]) := by simp
      rw [h1, TensorProduct.smul_tmul]
    have h2pow : ((2 : ℤ_[2]) ^ N) = ((2 : ℤ) ^ N) • (1 : ℤ_[2]) := by simp
    dsimp only [y, yN]
    rw [hs_split, TensorProduct.add_tmul, TensorProduct.tmul_add, hs0]
    have hmulL : ((2 : ℤ_[2]) ^ N * s₁) ⊗ₜ[ℤ] (1 : ℤ_[2]) =
        ((2 : ℤ) ^ N) • (s₁ ⊗ₜ[ℤ] (1 : ℤ_[2])) := by
      rw [h2pow, smul_mul_assoc, one_mul, TensorProduct.smul_tmul']
    have hmulR : (1 : ℤ_[2]) ⊗ₜ[ℤ] ((2 : ℤ_[2]) ^ N * s₁) =
        ((2 : ℤ) ^ N) • ((1 : ℤ_[2]) ⊗ₜ[ℤ] s₁) := by
      rw [h2pow, smul_mul_assoc, one_mul, TensorProduct.tmul_smul]
    rw [hmulL, hmulR, smul_sub]
    abel
  let vN : Fin 2 → R := ![yN, xN]
  have hvN_ker : vN ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker]
    ext
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, vN, Matrix.cons_val_zero, Matrix.cons_val_one,
      ZeroMemClass.coe_zero]
    rw [hx_eq, hy_eq, mul_smul_comm, mul_smul_comm, mul_comm yN xN, sub_self]
  have hnorm_le : ‖deltaMap D₂ hD2_add yN‖ ≤ M := hker_bound vN hvN_ker
  have hδ_scale : ((2 : ℚ_[2]) ^ N) * deltaMap D₂ hD2_add yN = (2 : ℚ_[2]) ^ m₂ := by
    have h1 := congrArg (deltaMap D₂ hD2_add) hy_eq
    rw [hδ2_y, map_zsmul, zsmul_eq_mul] at h1
    simpa using h1.symm
  have hnorm_eq : ((2 : ℝ)⁻¹) ^ N * ‖deltaMap D₂ hD2_add yN‖ = ((2 : ℝ)⁻¹) ^ m₂ := by
    have h1 := congrArg norm hδ_scale
    simpa [norm_mul, norm_pow, norm_two_padic] using h1
  have hnorm_val : ‖deltaMap D₂ hD2_add yN‖ = (2 : ℝ) ^ (Nat.ceil M + 1) := by
    have hN_eq : N = m₂ + (Nat.ceil M + 1) := by dsimp [N]; omega
    rw [hN_eq, pow_add, mul_assoc] at hnorm_eq
    have hpos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ m₂ := by positivity
    have hcancel : ((2 : ℝ)⁻¹) ^ (Nat.ceil M + 1) * ‖deltaMap D₂ hD2_add yN‖ = 1 := by
      have : ((2 : ℝ)⁻¹) ^ m₂ * (((2 : ℝ)⁻¹) ^ (Nat.ceil M + 1) * ‖deltaMap D₂ hD2_add yN‖) =
          ((2 : ℝ)⁻¹) ^ m₂ * 1 := by linarith
      exact mul_left_cancel₀ hpos.ne' this
    rw [inv_pow] at hcancel
    have hp : ((2 : ℝ) ^ (Nat.ceil M + 1)) ≠ 0 := by positivity
    have h2 : ‖deltaMap D₂ hD2_add yN‖ = (2 : ℝ) ^ (Nat.ceil M + 1) := by
      field_simp [hp] at hcancel
      linarith
    exact h2
  have hgt : M < (2 : ℝ) ^ (Nat.ceil M + 1) := by
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : (Nat.ceil M : ℝ) < (2 : ℝ) ^ (Nat.ceil M + 1) := by
      have : Nat.ceil M < 2 ^ (Nat.ceil M + 1) :=
        (Nat.lt_two_pow_self (n := Nat.ceil M)).trans
          (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
      exact_mod_cast this
    linarith
  linarith
