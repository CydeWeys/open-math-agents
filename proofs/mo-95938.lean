import OMAStatements.S_mo_95938

open OMA.S_mo_95938 Polynomial IsLocalRing

namespace MO95938Proof

noncomputable section

/-! ### Part 1: Any field of fractions of a complete DVR is uncountable -/

private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  let g : ℕ → Bool := fun n => !(f n n)
  obtain ⟨k, hk⟩ := hf g
  have hkk : f k k = !(f k k) := congrFun hk k
  cases hval : f k k <;> simp [hval] at hkk

private lemma not_countable_of_isCompleteField {L : Type} [Field L] (hL : IsCompleteField L) :
    ¬ Countable L := by
  rcases hL with ⟨S, _, _, _, _, _, hfrac⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible S
  have hmax : maximalIdeal S = Ideal.span {π} := hπ.maximalIdeal_eq
  let partialSum : (ℕ → Bool) → ℕ → S :=
    fun b n => ∑ k ∈ Finset.range n, (if b k then (1 : S) else 0) * π ^ k
  have hprec : ∀ b : ℕ → Bool,
      ∃ x : S, ∀ n : ℕ, partialSum b n - x ∈ Ideal.span {π ^ n} := by
    intro b
    have hcauchy : ∀ {m n : ℕ}, m ≤ n →
        partialSum b m ≡ partialSum b n [SMOD ((maximalIdeal S) ^ m • ⊤ : Submodule S S)] := by
      intro m n hmn
      rw [SModEq.sub_mem, ← Ideal.one_eq_top, smul_eq_mul, mul_one, hmax, Ideal.span_singleton_pow]
      have hdiff : partialSum b n - partialSum b m =
          ∑ k ∈ Finset.Ico m n, (if b k then (1 : S) else 0) * π ^ k := by
        dsimp only [partialSum]
        rw [← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left]
      have hmem_pos : partialSum b n - partialSum b m ∈ Ideal.span {π ^ m} := by
        rw [hdiff]
        refine Ideal.sum_mem _ fun k hk => ?_
        have hmk : m ≤ k := (Finset.mem_Ico.mp hk).1
        rw [Ideal.mem_span_singleton]
        exact dvd_mul_of_dvd_right (pow_dvd_pow π hmk) _
      have hneg : partialSum b m - partialSum b n = -(partialSum b n - partialSum b m) := by ring
      rw [hneg]
      exact (Ideal.neg_mem_iff _).mpr hmem_pos
    obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := maximalIdeal S) (M := S) (partialSum b) hcauchy
    refine ⟨x, fun n => ?_⟩
    have hxn := hx n
    rwa [SModEq.sub_mem, ← Ideal.one_eq_top, smul_eq_mul, mul_one, hmax,
      Ideal.span_singleton_pow] at hxn
  let lim : (ℕ → Bool) → S := fun b => Classical.choose (hprec b)
  have hlim : ∀ b n, partialSum b n - lim b ∈ Ideal.span {π ^ n} :=
    fun b => Classical.choose_spec (hprec b)
  have hinj : Function.Injective lim := by
    classical
    intro b c hbc
    by_contra hne
    have hex : ∃ k : ℕ, b k ≠ c k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let n := Nat.find hex
    have hn : b n ≠ c n := Nat.find_spec hex
    have hlt : ∀ k < n, b k = c k := fun k hk => by
      by_contra hkn
      exact Nat.find_min hex hk hkn
    have hsame : partialSum b n = partialSum c n := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hlt k (Finset.mem_range.mp hk)]
    have hdiff_eq : partialSum b (n + 1) - partialSum c (n + 1) =
        ((if b n then (1 : S) else 0) - (if c n then (1 : S) else 0)) * π ^ n := by
      dsimp only [partialSum] at hsame ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hsame]
      ring
    have hdiff_mem : partialSum b (n + 1) - partialSum c (n + 1) ∈ Ideal.span {π ^ (n + 1)} := by
      have heq : partialSum b (n + 1) - partialSum c (n + 1) =
          (partialSum b (n + 1) - lim b) - (partialSum c (n + 1) - lim c) := by
        rw [hbc]; ring
      rw [heq]
      exact Ideal.sub_mem _ (hlim b (n + 1)) (hlim c (n + 1))
    rw [hdiff_eq] at hdiff_mem
    have hpow_mem : π ^ n ∈ Ideal.span {π ^ (n + 1)} := by
      cases hbn : b n <;> cases hcn : c n
      · exact absurd (hbn.trans hcn.symm) hn
      · rw [hbn, hcn] at hdiff_mem
        simpa using hdiff_mem
      · rw [hbn, hcn] at hdiff_mem
        have : -(π ^ n) ∈ Ideal.span {π ^ (n + 1)} := by simpa using hdiff_mem
        exact (Ideal.neg_mem_iff _).mp this
      · exact absurd (hbn.trans hcn.symm) hn
    rw [Ideal.mem_span_singleton] at hpow_mem
    obtain ⟨r, hr⟩ := hpow_mem
    have h1 : π ^ n * 1 = π ^ n * (π * r) := by
      calc π ^ n * 1 = π ^ n := mul_one _
        _ = π ^ (n + 1) * r := hr
        _ = π ^ n * (π * r) := by rw [pow_succ]; ring
    have hunit : IsUnit π := by
      have hne0 : π ^ n ≠ 0 := pow_ne_zero n hπ.ne_zero
      have hpr : 1 = π * r := mul_left_cancel₀ hne0 h1
      exact ⟨⟨π, r, hpr.symm, by rw [mul_comm, ← hpr]⟩, rfl⟩
    exact hπ.not_isUnit hunit
  intro hcountL
  have hcountS : Countable S := (IsFractionRing.injective S L).countable
  have hcountB : Countable (ℕ → Bool) := hinj.countable
  exact not_countable_nat_bool hcountB

/-! ### Part 2: The countable Henselian field `ℚ_[2] ∩ ℚ̄` and its Henselian DVR `ℤ_[2] ∩ ℚ̄` -/

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The field of `2`-adic numbers algebraic over `ℚ`. -/
private abbrev AlgPadic : IntermediateField ℚ ℚ_[2] := algebraicClosure ℚ ℚ_[2]

/-- The ring of `2`-adic integers algebraic over `ℚ`. -/
private def AlgPadicInt : Subring ℤ_[2] :=
  AlgPadic.toSubring.comap PadicInt.Coe.ringHom

private lemma mem_algPadicInt {x : ℤ_[2]} : x ∈ AlgPadicInt ↔ (x : ℚ_[2]) ∈ AlgPadic := Iff.rfl

private lemma coe_two_padicInt : ((2 : ℤ_[2]) : ℚ_[2]) = 2 :=
  map_ofNat PadicInt.Coe.ringHom 2

private lemma countable_algPadic : Countable AlgPadic := by
  classical
  have hpoly_count : Countable (Polynomial ℚ) := by
    refine Function.Injective.countable
      (f := fun p : Polynomial ℚ => List.ofFn fun i : Fin (p.natDegree + 1) => p.coeff i) ?_
    intro p q hpq
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      simpa using congrArg List.length hpq
    ext n
    by_cases hn : n < p.natDegree + 1
    · have hget := congrArg (fun l => l[n]?) hpq
      simp only [List.getElem?_ofFn, dif_pos hn, dif_pos (hlen ▸ hn)] at hget
      exact Option.some.inj hget
    · have hp0 : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  have hsub : (AlgPadic : Set ℚ_[2]) ⊆
      ⋃ f ∈ {f : Polynomial ℚ | f ≠ 0}, {x : ℚ_[2] | Polynomial.aeval x f = 0} := by
    intro x hx
    rw [SetLike.mem_coe, mem_algebraicClosure_iff] at hx
    obtain ⟨f, hf0, hfx⟩ := hx
    exact Set.mem_biUnion hf0 hfx
  have hunion_count :
      (⋃ f ∈ {f : Polynomial ℚ | f ≠ 0}, {x : ℚ_[2] | Polynomial.aeval x f = 0}).Countable := by
    refine Set.Countable.biUnion (Set.to_countable _) fun f hf => ?_
    have hf0 : f ≠ 0 := hf
    let g : Polynomial ℚ_[2] := f.map (algebraMap ℚ ℚ_[2])
    have hg0 : g ≠ 0 := by
      intro h
      exact hf0 ((Polynomial.map_eq_zero_iff (algebraMap ℚ ℚ_[2]).injective).mp h)
    have hfin : ({x : ℚ_[2] | Polynomial.aeval x f = 0}).Finite := by
      refine (g.roots.toFinset.finite_toSet).subset fun x hx => ?_
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hg0,
        Polynomial.IsRoot.def, g]
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hx
    exact hfin.countable
  exact (hunion_count.mono hsub).to_subtype

private def toAlgPadic : AlgPadicInt →+* AlgPadic where
  toFun x := ⟨(x.1 : ℚ_[2]), x.2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private local instance : Algebra AlgPadicInt AlgPadic := toAlgPadic.toAlgebra

private lemma algebraMap_algPadicInt_apply (x : AlgPadicInt) :
    ((algebraMap AlgPadicInt AlgPadic x : AlgPadic) : ℚ_[2]) = (x.1 : ℚ_[2]) := rfl

private lemma two_pow_mem_algPadic (n : ℕ) : ((2 : ℚ_[2]) ^ n) ∈ AlgPadic := by
  have h2 : (2 : ℚ_[2]) ∈ AlgPadic := by
    have := AlgPadic.natCast_mem 2
    norm_cast at this
  exact pow_mem h2 n

private lemma isFractionRing_algPadicInt : IsFractionRing AlgPadicInt AlgPadic where
  map_units := fun ⟨x, hx⟩ => by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 : (x.1 : ℚ_[2]) = 0 := congrArg Subtype.val h0
    have h2 : x.1 = 0 := PadicInt.coe_eq_zero.mp h1
    have h3 : x = 0 := Subtype.ext h2
    exact nonZeroDivisors.ne_zero hx h3
  surj y := by
    by_cases hy : ‖(y : ℚ_[2])‖ ≤ 1
    · refine ⟨(⟨⟨y.1, hy⟩, y.2⟩, 1), ?_⟩
      apply Subtype.ext
      simp [algebraMap_algPadicInt_apply]
    · set n := Int.toNat (-(y : ℚ_[2]).valuation) with hn
      have hval_nonpos : (y : ℚ_[2]).valuation ≤ 0 := by
        rw [Padic.norm_le_one_iff_val_nonneg, not_le] at hy
        exact hy.le
      have hn_coe : (n : ℤ) = -(y : ℚ_[2]).valuation :=
        Int.toNat_of_nonneg (neg_nonneg.mpr hval_nonpos)
      set a : ℚ_[2] := (y : ℚ_[2]) * (2 : ℚ_[2]) ^ n with ha
      have hy0 : (y : ℚ_[2]) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hy
        exact hy zero_le_one
      have ha_norm : ‖a‖ = 1 := by
        have h2norm : ‖(2 : ℚ_[2])‖ = ((2 : ℕ) : ℝ)⁻¹ := by
          have := Padic.norm_p (p := 2)
          norm_cast at this ⊢
        have h2pow : ‖(2 : ℚ_[2]) ^ n‖ = ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) := by
          rw [norm_pow, h2norm, inv_pow, ← zpow_natCast, ← zpow_neg]
        rw [ha, norm_mul, h2pow, Padic.norm_eq_zpow_neg_valuation hy0,
          ← zpow_add₀ (by norm_num : ((2 : ℕ) : ℝ) ≠ 0), hn_coe, neg_neg, neg_add_cancel, zpow_zero]
      have ha_mem : a ∈ AlgPadic := AlgPadic.mul_mem y.2 (two_pow_mem_algPadic n)
      have h2n_ne : (2 : AlgPadicInt) ^ n ≠ 0 := by
        intro h0
        have h1 : ((2 : ℤ_[2]) ^ n : ℤ_[2]) = 0 := congrArg Subtype.val h0
        exact pow_ne_zero n (NeZero.ne (2 : ℤ_[2])) h1
      refine ⟨(⟨⟨a, le_of_eq ha_norm⟩, ha_mem⟩,
        ⟨(2 : AlgPadicInt) ^ n, mem_nonZeroDivisors_iff_ne_zero.mpr h2n_ne⟩), ?_⟩
      apply Subtype.ext
      change (y : ℚ_[2]) * (((2 : AlgPadicInt) ^ n).1 : ℚ_[2]) = a
      have h2sub : ((2 : AlgPadicInt) ^ n).1 = (2 : ℤ_[2]) ^ n := by
        exact map_pow AlgPadicInt.subtype 2 n
      rw [h2sub, PadicInt.coe_pow, coe_two_padicInt]
  exists_of_eq := by
    intro x y h
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, one_mul]
    have h1 : (x.1 : ℚ_[2]) = (y.1 : ℚ_[2]) := congrArg (fun z : AlgPadic => (z : ℚ_[2])) h
    exact Subtype.ext (Subtype.ext h1)

private lemma isUnit_algPadicInt_iff (x : AlgPadicInt) : IsUnit x ↔ IsUnit x.1 := by
  constructor
  · intro hx
    exact hx.map AlgPadicInt.subtype
  · intro hx
    obtain ⟨u, hu⟩ := hx
    have hinv_mem : (↑u⁻¹ : ℤ_[2]) ∈ AlgPadicInt := by
      rw [mem_algPadicInt]
      have hmul : (x.1 : ℚ_[2]) * ((↑u⁻¹ : ℤ_[2]) : ℚ_[2]) = 1 := by
        rw [← hu, ← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
      have heq : ((↑u⁻¹ : ℤ_[2]) : ℚ_[2]) = (x.1 : ℚ_[2])⁻¹ :=
        eq_inv_of_mul_eq_one_right hmul
      rw [heq]
      exact AlgPadic.inv_mem x.2
    refine ⟨⟨x, ⟨↑u⁻¹, hinv_mem⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change x.1 * ↑u⁻¹ = 1
      rw [← hu, Units.mul_inv]
    · apply Subtype.ext
      change ↑u⁻¹ * x.1 = 1
      rw [← hu, Units.inv_mul]

private lemma irreducible_two_algPadicInt : Irreducible (2 : AlgPadicInt) := by
  refine ⟨?_, ?_⟩
  · rw [isUnit_algPadicInt_iff]
    exact PadicInt.irreducible_p.not_isUnit
  · intro a b hab
    have h1 : (2 : ℤ_[2]) = a.1 * b.1 := congrArg Subtype.val hab
    rcases PadicInt.irreducible_p.isUnit_or_isUnit h1 with ha | hb
    · exact Or.inl ((isUnit_algPadicInt_iff a).mpr ha)
    · exact Or.inr ((isUnit_algPadicInt_iff b).mpr hb)

private lemma isDiscreteValuationRing_algPadicInt : IsDiscreteValuationRing AlgPadicInt := by
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨(2 : AlgPadicInt), irreducible_two_algPadicInt, ?_⟩
  intro x hx
  have hx1 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  let n : ℕ := x.1.valuation
  let u0 : ℤ_[2]ˣ := PadicInt.unitCoeff hx1
  have hspec : x.1 = (u0 : ℤ_[2]) * (2 : ℤ_[2]) ^ n := PadicInt.unitCoeff_spec hx1
  have hu0_mem : (u0 : ℤ_[2]) ∈ AlgPadicInt := by
    rw [mem_algPadicInt]
    have hq : (x.1 : ℚ_[2]) = ((u0 : ℤ_[2]) : ℚ_[2]) * (2 : ℚ_[2]) ^ n := by
      rw [hspec]; simp [PadicInt.coe_pow, coe_two_padicInt]
    have h2ne : (2 : ℚ_[2]) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have heq : ((u0 : ℤ_[2]) : ℚ_[2]) = (x.1 : ℚ_[2]) / (2 : ℚ_[2]) ^ n := by
      rw [hq, mul_div_cancel_right₀ _ h2ne]
    rw [heq]
    exact AlgPadic.div_mem x.2 (two_pow_mem_algPadic n)
  have hu_unit : IsUnit (⟨(u0 : ℤ_[2]), hu0_mem⟩ : AlgPadicInt) :=
    (isUnit_algPadicInt_iff _).mpr u0.isUnit
  refine ⟨n, hu_unit.unit, ?_⟩
  apply Subtype.ext
  change (2 : ℤ_[2]) ^ n * (u0 : ℤ_[2]) = x.1
  rw [mul_comm, ← hspec]

private lemma henselianLocalRing_algPadicInt :
    @HenselianLocalRing AlgPadicInt _ := by
  let _ : IsDiscreteValuationRing AlgPadicInt := isDiscreteValuationRing_algPadicInt
  have hmax : maximalIdeal AlgPadicInt = Ideal.span {(2 : AlgPadicInt)} :=
    irreducible_two_algPadicInt.maximalIdeal_eq
  refine { is_henselian := ?_ }
  intro f hf a₀ hf0 hf'
  let _ : Algebra AlgPadicInt ℤ_[2] := AlgPadicInt.subtype.toAlgebra
  have haeval_eq : ∀ (g : AlgPadicInt[X]) (b : AlgPadicInt),
      g.aeval b.1 = (g.eval b).1 := by
    intro g b
    have hhom := Polynomial.hom_eval₂ g (RingHom.id AlgPadicInt) AlgPadicInt.subtype b
    exact hhom.symm
  have hnorm_f : ‖f.aeval a₀.1‖ < 1 := by
    rw [haeval_eq f a₀, PadicInt.norm_lt_one_iff_dvd]
    rw [hmax, Ideal.mem_span_singleton] at hf0
    obtain ⟨c, hc⟩ := hf0
    exact ⟨c.1, congrArg Subtype.val hc⟩
  have hnorm_f' : ‖f.derivative.aeval a₀.1‖ = 1 := by
    rw [haeval_eq f.derivative a₀, ← PadicInt.isUnit_iff]
    exact (isUnit_algPadicInt_iff _).mp hf'
  have hcond : ‖f.aeval a₀.1‖ < ‖f.derivative.aeval a₀.1‖ ^ 2 := by
    rw [hnorm_f', one_pow]
    exact hnorm_f
  obtain ⟨z, hz_root, hz_dist, -, -⟩ := hensels_lemma hcond
  have hz_mem : z ∈ AlgPadicInt := by
    rw [mem_algPadicInt, mem_algebraicClosure_iff']
    have hz_int_K : IsIntegral AlgPadic (z : ℚ_[2]) := by
      refine ⟨f.map toAlgPadic, hf.map toAlgPadic, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap AlgPadic ℚ_[2]).comp toAlgPadic =
          PadicInt.Coe.ringHom.comp AlgPadicInt.subtype := by
        ext r; rfl
      rw [hcomp]
      change Polynomial.eval₂ (PadicInt.Coe.ringHom.comp AlgPadicInt.subtype)
          (PadicInt.Coe.ringHom z) f = 0
      rw [← Polynomial.hom_eval₂ f AlgPadicInt.subtype PadicInt.Coe.ringHom z]
      have hz0 : Polynomial.eval₂ AlgPadicInt.subtype z f = 0 := hz_root
      rw [hz0, map_zero]
    have hK_int : Algebra.IsIntegral ℚ AlgPadic :=
      ⟨fun x => isAlgebraic_iff_isIntegral.mp ((algebraicClosure.isAlgebraic ℚ ℚ_[2]).isAlgebraic x)⟩
    exact isIntegral_trans (R := ℚ) (A := AlgPadic) (z : ℚ_[2]) hz_int_K
  let zR : AlgPadicInt := ⟨z, hz_mem⟩
  refine ⟨zR, ?_, ?_⟩
  · show f.eval zR = 0
    apply Subtype.ext
    rw [← haeval_eq f zR]
    exact hz_root
  · rw [hmax, Ideal.mem_span_singleton]
    rw [hnorm_f'] at hz_dist
    rw [PadicInt.norm_lt_one_iff_dvd] at hz_dist
    obtain ⟨c, hc⟩ := hz_dist
    have hc_mem : c ∈ AlgPadicInt := by
      rw [mem_algPadicInt]
      have hq : (z : ℚ_[2]) - (a₀.1 : ℚ_[2]) = (2 : ℚ_[2]) * (c : ℚ_[2]) := by
        rw [← PadicInt.coe_sub, hc]; simp [coe_two_padicInt]
      have heq : (c : ℚ_[2]) = ((z : ℚ_[2]) - (a₀.1 : ℚ_[2])) / 2 := by
        rw [hq, mul_div_cancel_left₀ _ (by norm_num)]
      rw [heq]
      have h2 : (2 : ℚ_[2]) ∈ AlgPadic := by
        have := AlgPadic.natCast_mem 2
        norm_cast at this
      exact AlgPadic.div_mem (AlgPadic.sub_mem hz_mem a₀.2) h2
    refine ⟨⟨c, hc_mem⟩, ?_⟩
    exact Subtype.ext hc

private lemma isHenselianField_algPadic : IsHenselianField AlgPadic :=
  ⟨AlgPadicInt, inferInstance, inferInstance, isDiscreteValuationRing_algPadicInt,
    henselianLocalRing_algPadicInt, inferInstance, isFractionRing_algPadicInt⟩

end

end MO95938Proof

open MO95938Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95938.main) := by
  intro hmain
  obtain ⟨L, hLcomp, _⟩ := hmain AlgPadic isHenselianField_algPadic
  have hcountK : Countable AlgPadic := countable_algPadic
  have hcountL : Countable L := Subtype.countable
  exact not_countable_of_isCompleteField hLcomp hcountL
