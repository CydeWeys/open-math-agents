import OMAStatements.S_arxiv_2606_15125

open OMA.S_arxiv_2606_15125 MvPolynomial

namespace OMA_arxiv_2606_15125_Disproof

private abbrev R : Type := MvPolynomial (Fin 4) ℚ

/-- Adjacency relation of the 4-cycle `C_4` on `Fin 4` (`0-1-2-3-0`). -/
private def C4Adj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
  (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)

/-- The 4-cycle graph `C_4` on `Fin 4`. -/
private def C4 : SimpleGraph (Fin 4) where
  Adj := C4Adj
  symm := ⟨fun _ _ h => by unfold C4Adj at h ⊢; tauto⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp [C4Adj] at h⟩

private def centerFn : Fin 1 → Fin 4 := fun _ => 0

private def starFn : Fin 1 → Finset (Fin 4) := fun _ => {0, 1, 3}

private lemma isStar_C4 : ∀ i : Fin 1, IsStar C4 (centerFn i) (starFn i) := by
  intro i
  refine ⟨by simp [centerFn, starFn], fun v hv => ?_⟩
  change C4Adj 0 v at hv
  rcases hv with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ <;>
    first | exact absurd h (by decide) | simp [starFn]

private lemma pairwise_disjoint_starFn : Pairwise fun i j : Fin 1 => Disjoint (starFn i) (starFn j) := by
  intro i j hij
  exact absurd (Subsingleton.elim i j) hij

private lemma linearForm_eq :
    (∑ v ∈ starFn 0, (X v : R)) = X 0 + X 1 + X 3 := by
  have h : starFn 0 = {0, 1, 3} := rfl
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma X_mul_X_mem_edgeIdeal {u v : Fin 4} (h : C4.Adj u v) :
    (X u * X v : R) ∈ edgeIdeal ℚ C4 :=
  Ideal.subset_span ⟨u, v, h, rfl⟩

private lemma lin_mem_linearForms : (X 0 + X 1 + X 3 : R) ∈ linearForms ℚ starFn := by
  rw [← linearForm_eq]
  exact Ideal.subset_span ⟨0, rfl⟩

/-- The maximal ideal `P = (X 0, X 1, X 2, X 3) = ker (eval 0)`. -/
private noncomputable def Pmax : Ideal R := RingHom.ker (MvPolynomial.eval (0 : Fin 4 → ℚ))

private lemma Pmax_isPrime : Pmax.IsPrime := RingHom.ker_isPrime _

private lemma X_mem_Pmax (i : Fin 4) : (X i : R) ∈ Pmax := by
  simp [Pmax]

/-- Evaluation into `DualNumber ℚ` sending `X 0 ↦ ε`, `X 1 ↦ -ε`, `X 2 ↦ 0`, `X 3 ↦ 0`. -/
private noncomputable def dualEval : R →+* DualNumber ℚ :=
  MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℚ ℚ) fun i : Fin 4 =>
    match i with
    | 0 => DualNumber.eps
    | 1 => -DualNumber.eps
    | 2 => 0
    | 3 => 0

private lemma dualEval_fst (f : R) :
    TrivSqZeroExt.fst (dualEval f) = MvPolynomial.eval (0 : Fin 4 → ℚ) f := by
  have hhom : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom.comp dualEval = MvPolynomial.eval (0 : Fin 4 → ℚ) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dualEval,
        MvPolynomial.eval₂Hom_C, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.inlHom_apply,
        TrivSqZeroExt.fst_inl, MvPolynomial.eval_C]
    · intro i
      match i with
      | 0 =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dualEval,
          MvPolynomial.eval₂Hom_X', TrivSqZeroExt.fstHom_apply, DualNumber.eps,
          TrivSqZeroExt.fst_inr, MvPolynomial.eval_X, Pi.zero_apply]
      | 1 =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dualEval,
          MvPolynomial.eval₂Hom_X', TrivSqZeroExt.fstHom_apply, DualNumber.eps,
          TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_inr, neg_zero, MvPolynomial.eval_X, Pi.zero_apply]
      | 2 =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dualEval,
          MvPolynomial.eval₂Hom_X', TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_zero,
          MvPolynomial.eval_X, Pi.zero_apply]
      | 3 =>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, dualEval,
          MvPolynomial.eval₂Hom_X', TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_zero,
          MvPolynomial.eval_X, Pi.zero_apply]
  exact RingHom.congr_fun hhom f

private lemma I_le_ker_dualEval :
    edgeIdeal ℚ C4 ⊔ linearForms ℚ starFn ≤ RingHom.ker dualEval := by
  refine sup_le ?_ ?_
  · rw [edgeIdeal, Ideal.span_le]
    rintro p ⟨u, v, huv, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_mul]
    change C4Adj u v at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [dualEval, DualNumber.eps_mul_eps]
  · rw [linearForms, Ideal.span_le]
    rintro p ⟨i, rfl⟩
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    dsimp only
    rw [linearForm_eq]
    simp only [SetLike.mem_coe, RingHom.mem_ker, map_add, dualEval, MvPolynomial.eval₂Hom_X',
      add_neg_cancel, add_zero]

private lemma Pmax_mem_associatedPrimes :
    Pmax ∈ associatedPrimes R (R ⧸ (edgeIdeal ℚ C4 ⊔ linearForms ℚ starFn)) := by
  set I : Ideal R := edgeIdeal ℚ C4 ⊔ linearForms ℚ starFn
  have hcolon : Pmax = (⊥ : Submodule R (R ⧸ I)).colon {Ideal.Quotient.mk I (X 0)} := by
    ext f
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    have hsmul : f • Ideal.Quotient.mk I (X 0) = Ideal.Quotient.mk I (f * X 0) := rfl
    rw [hsmul, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hf
      have hX_mul : ∀ i : Fin 4, (X i * X 0 : R) ∈ I := by
        intro i
        have he01 : (X 0 * X 1 : R) ∈ I := Ideal.mem_sup_left (X_mul_X_mem_edgeIdeal (by simp [C4, C4Adj]))
        have he12 : (X 1 * X 2 : R) ∈ I := Ideal.mem_sup_left (X_mul_X_mem_edgeIdeal (by simp [C4, C4Adj]))
        have he23 : (X 2 * X 3 : R) ∈ I := Ideal.mem_sup_left (X_mul_X_mem_edgeIdeal (by simp [C4, C4Adj]))
        have he30 : (X 3 * X 0 : R) ∈ I := Ideal.mem_sup_left (X_mul_X_mem_edgeIdeal (by simp [C4, C4Adj]))
        have hlin : (X 0 + X 1 + X 3 : R) ∈ I := Ideal.mem_sup_right lin_mem_linearForms
        match i with
        | 0 =>
          have heq : (X 0 * X 0 : R) = X 0 * (X 0 + X 1 + X 3) - X 0 * X 1 - X 3 * X 0 := by ring
          rw [heq]; exact I.sub_mem (I.sub_mem (I.mul_mem_left _ hlin) he01) he30
        | 1 => rw [mul_comm]; exact he01
        | 2 =>
          have heq : (X 2 * X 0 : R) = X 2 * (X 0 + X 1 + X 3) - X 1 * X 2 - X 2 * X 3 := by ring
          rw [heq]; exact I.sub_mem (I.sub_mem (I.mul_mem_left _ hlin) he12) he23
        | 3 => exact he30
      have hP_le : Pmax ≤ Ideal.span (Set.range (X : Fin 4 → R)) := by
        intro g hg
        rw [MvPolynomial.as_sum g]
        refine Ideal.sum_mem _ fun m _ => ?_
        by_cases hm0 : m = 0
        · subst hm0
          have hcoeff : MvPolynomial.coeff 0 g = MvPolynomial.eval (0 : Fin 4 → ℚ) g := by
            rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
          have hg0 : MvPolynomial.eval (0 : Fin 4 → ℚ) g = 0 := hg
          rw [hcoeff, hg0, map_zero]
          exact Ideal.zero_mem _
        · have hex : ∃ i : Fin 4, m i ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hm0 (Finsupp.ext hall)
          rcases hex with ⟨i, hi⟩
          have hXi : (X i : R) ∈ Ideal.span (Set.range (X : Fin 4 → R)) :=
            Ideal.subset_span ⟨i, rfl⟩
          have hmon : MvPolynomial.monomial m (MvPolynomial.coeff m g) =
              MvPolynomial.monomial (m - Finsupp.single i 1) (MvPolynomial.coeff m g) * X i := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
              tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))]
          rw [hmon]
          exact Ideal.mul_mem_left _ _ hXi
      have hspan_mul : ∀ g ∈ Ideal.span (Set.range (X : Fin 4 → R)), g * X 0 ∈ I := by
        intro g hg
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨i, rfl⟩; exact hX_mul i
        · simp [I.zero_mem]
        · intro a b _ _ ha hb; rw [add_mul]; exact I.add_mem ha hb
        · intro r a _ ha; rw [smul_eq_mul, mul_assoc]; exact I.mul_mem_left r ha
      exact hspan_mul f (hP_le hf)
    · intro hmem
      have hker : dualEval (f * X 0) = 0 := I_le_ker_dualEval hmem
      rw [map_mul] at hker
      have hsnd := congrArg TrivSqZeroExt.snd hker
      rw [DualNumber.snd_mul, TrivSqZeroExt.snd_zero] at hsnd
      have hX0 : dualEval (X 0) = DualNumber.eps := by
        simp only [dualEval, MvPolynomial.eval₂Hom_X']
      rw [hX0] at hsnd
      simp only [DualNumber.eps, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr,
        mul_one, mul_zero, add_zero] at hsnd
      rw [dualEval_fst] at hsnd
      exact hsnd
  exact ⟨Pmax_isPrime, ⟨Ideal.Quotient.mk I (X 0), by rw [← hcolon, Pmax_isPrime.radical]⟩⟩

/-- Prime ideal `A = (X 0, X 2)` as kernel of setting `X 0 = X 2 = 0`. -/
private noncomputable def evalA : R →+* MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 4 =>
    match i with
    | 0 => 0
    | 1 => X 0
    | 2 => 0
    | 3 => X 1

/-- Prime ideal `B = (X 1, X 3)` as kernel of setting `X 1 = X 3 = 0`. -/
private noncomputable def evalB : R →+* MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i : Fin 4 =>
    match i with
    | 0 => X 0
    | 1 => 0
    | 2 => X 1
    | 3 => 0

private lemma edgeIdeal_le_ker_evalA : edgeIdeal ℚ C4 ≤ RingHom.ker evalA := by
  rw [edgeIdeal, Ideal.span_le]
  rintro p ⟨u, v, huv, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_mul]
  change C4Adj u v at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [evalA]

private lemma edgeIdeal_le_ker_evalB : edgeIdeal ℚ C4 ≤ RingHom.ker evalB := by
  rw [edgeIdeal, Ideal.span_le]
  rintro p ⟨u, v, huv, rfl⟩
  simp only [SetLike.mem_coe, RingHom.mem_ker, map_mul]
  change C4Adj u v at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [evalB]

private lemma evalA_monomial (n : Fin 4 →₀ ℕ) (c : ℚ) :
    evalA (MvPolynomial.monomial n c) =
      if n 0 = 0 ∧ n 2 = 0 then
        MvPolynomial.monomial (Finsupp.single 0 (n 1) + Finsupp.single 1 (n 3)) c
      else 0 := by
  simp only [evalA, MvPolynomial.eval₂Hom_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
  by_cases h : n 0 = 0 ∧ n 2 = 0
  · rw [if_pos h, h.1, h.2]
    dsimp only
    simp only [pow_zero, one_mul, mul_one]
    rw [show (X 0 : MvPolynomial (Fin 2) ℚ) ^ n 1 = MvPolynomial.monomial (Finsupp.single 0 (n 1)) 1 by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]]
    rw [show (X 1 : MvPolynomial (Fin 2) ℚ) ^ n 3 = MvPolynomial.monomial (Finsupp.single 1 (n 3)) 1 by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]]
    rw [MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial, mul_one, mul_one]
  · rw [if_neg h]
    by_cases h0 : n 0 = 0
    · have h2 : n 2 ≠ 0 := fun hc => h ⟨h0, hc⟩
      simp [zero_pow h2]
    · simp [zero_pow h0]

private lemma evalB_monomial (n : Fin 4 →₀ ℕ) (c : ℚ) :
    evalB (MvPolynomial.monomial n c) =
      if n 1 = 0 ∧ n 3 = 0 then
        MvPolynomial.monomial (Finsupp.single 0 (n 0) + Finsupp.single 1 (n 2)) c
      else 0 := by
  simp only [evalB, MvPolynomial.eval₂Hom_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
  by_cases h : n 1 = 0 ∧ n 3 = 0
  · rw [if_pos h, h.1, h.2]
    dsimp only
    simp only [pow_zero, mul_one]
    rw [show (X 0 : MvPolynomial (Fin 2) ℚ) ^ n 0 = MvPolynomial.monomial (Finsupp.single 0 (n 0)) 1 by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]]
    rw [show (X 1 : MvPolynomial (Fin 2) ℚ) ^ n 2 = MvPolynomial.monomial (Finsupp.single 1 (n 2)) 1 by
      rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]]
    rw [MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial, mul_one, mul_one]
  · rw [if_neg h]
    by_cases h1 : n 1 = 0
    · have h3 : n 3 ≠ 0 := fun hc => h ⟨h1, hc⟩
      simp [zero_pow h3]
    · simp [zero_pow h1]

private lemma ker_evalA_inf_ker_evalB_le_edgeIdeal :
    RingHom.ker evalA ⊓ RingHom.ker evalB ≤ edgeIdeal ℚ C4 := by
  intro f ⟨hfA, hfB⟩
  rw [MvPolynomial.as_sum f]
  refine Ideal.sum_mem _ fun m hm => ?_
  have hm_ne : MvPolynomial.coeff m f ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hA_or : m 0 ≠ 0 ∨ m 2 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h0, h2⟩
    let m' : Fin 2 →₀ ℕ := Finsupp.single 0 (m 1) + Finsupp.single 1 (m 3)
    have hcoeff : MvPolynomial.coeff m' (evalA f) = MvPolynomial.coeff m f := by
      conv_lhs => rw [MvPolynomial.as_sum f]
      rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single m]
      · rw [evalA_monomial, if_pos ⟨h0, h2⟩, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro n _ hnm
        rw [evalA_monomial]
        split_ifs with hn02
        · rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          apply hnm
          ext i
          match i with
          | 0 => exact hn02.1.trans h0.symm
          | 1 => have := Finsupp.ext_iff.mp heq 0; simpa [m'] using this
          | 2 => exact hn02.2.trans h2.symm
          | 3 => have := Finsupp.ext_iff.mp heq 1; simpa [m'] using this
        · exact MvPolynomial.coeff_zero m'
      · intro hnot; exact absurd hm hnot
    rw [RingHom.mem_ker.mp hfA, MvPolynomial.coeff_zero] at hcoeff
    exact hm_ne hcoeff.symm
  have hB_or : m 1 ≠ 0 ∨ m 3 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h1, h3⟩
    let m' : Fin 2 →₀ ℕ := Finsupp.single 0 (m 0) + Finsupp.single 1 (m 2)
    have hcoeff : MvPolynomial.coeff m' (evalB f) = MvPolynomial.coeff m f := by
      conv_lhs => rw [MvPolynomial.as_sum f]
      rw [map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single m]
      · rw [evalB_monomial, if_pos ⟨h1, h3⟩, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro n _ hnm
        rw [evalB_monomial]
        split_ifs with hn13
        · rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          apply hnm
          ext i
          match i with
          | 0 => have := Finsupp.ext_iff.mp heq 0; simpa [m'] using this
          | 1 => exact hn13.1.trans h1.symm
          | 2 => have := Finsupp.ext_iff.mp heq 1; simpa [m'] using this
          | 3 => exact hn13.2.trans h3.symm
        · exact MvPolynomial.coeff_zero m'
      · intro hnot; exact absurd hm hnot
    rw [RingHom.mem_ker.mp hfB, MvPolynomial.coeff_zero] at hcoeff
    exact hm_ne hcoeff.symm
  have hmon_mem : ∀ (u v : Fin 4), C4.Adj u v → m u ≠ 0 → m v ≠ 0 →
      MvPolynomial.monomial m (MvPolynomial.coeff m f) ∈ edgeIdeal ℚ C4 := by
    intro u v huv hu hv
    have hne : u ≠ v := huv.ne
    have hle : Finsupp.single u 1 + Finsupp.single v 1 ≤ m := by
      intro i
      by_cases hiu : i = u
      · subst hiu; simp [hne, Nat.one_le_iff_ne_zero.mpr hu]
      · by_cases hiv : i = v
        · subst hiv; simp [Ne.symm hne, Nat.one_le_iff_ne_zero.mpr hv]
        · simp [hiu, hiv]
    have hfac : MvPolynomial.monomial m (MvPolynomial.coeff m f) =
        MvPolynomial.monomial (m - (Finsupp.single u 1 + Finsupp.single v 1)) (MvPolynomial.coeff m f) *
          (X u * X v) := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, MvPolynomial.monomial_mul,
        one_mul, mul_one, tsub_add_cancel_of_le hle]
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (X_mul_X_mem_edgeIdeal huv)
  rcases hA_or with h0 | h2 <;> rcases hB_or with h1 | h3
  · exact hmon_mem 0 1 (by simp [C4, C4Adj]) h0 h1
  · exact hmon_mem 3 0 (by simp [C4, C4Adj]) h3 h0
  · exact hmon_mem 1 2 (by simp [C4, C4Adj]) h1 h2
  · exact hmon_mem 2 3 (by simp [C4, C4Adj]) h2 h3

private lemma no_associated_prime_lifting_Pmax :
    ¬ ∃ Q ∈ associatedPrimes R (R ⧸ edgeIdeal ℚ C4), Pmax = Q ⊔ linearForms ℚ starFn := by
  rintro ⟨Q, hQ, hPQ⟩
  rcases hQ.eq_radical_colon with ⟨y, hQrad⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨g, rfl⟩
  have hg_not_mem : g ∉ edgeIdeal ℚ C4 := by
    intro hg
    have hy0 : Ideal.Quotient.mk (edgeIdeal ℚ C4) g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hg
    have h1 : (1 : R) ∈ Q := by
      rw [hQrad]
      exact Ideal.le_radical (by simp [hy0])
    exact hQ.toIsPrime.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)
  have hnot_both : ¬ (g ∈ RingHom.ker evalA ∧ g ∈ RingHom.ker evalB) := fun h =>
    hg_not_mem (ker_evalA_inf_ker_evalB_le_edgeIdeal h)
  by_cases hgA : g ∈ RingHom.ker evalA
  · have hgB : g ∉ RingHom.ker evalB := fun h => hnot_both ⟨hgA, h⟩
    have hQB : Q ≤ RingHom.ker evalB := by
      intro f hf
      rw [hQrad] at hf
      rcases hf with ⟨n, hn⟩
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hn
      have hsmul : f ^ n • Ideal.Quotient.mk (edgeIdeal ℚ C4) g =
          Ideal.Quotient.mk (edgeIdeal ℚ C4) (f ^ n * g) := rfl
      rw [hsmul, Ideal.Quotient.eq_zero_iff_mem] at hn
      have hmemB : f ^ n * g ∈ RingHom.ker evalB := edgeIdeal_le_ker_evalB hn
      have hprimeB : (RingHom.ker evalB).IsPrime := RingHom.ker_isPrime _
      rcases hprimeB.mem_or_mem hmemB with hfn | hgB'
      · exact hprimeB.mem_of_pow_mem n hfn
      · exact absurd hgB' hgB
    -- Evaluate at (0, 0, 1, 0): vanishes on ker evalB and on X 0 + X 1 + X 3, not on X 2 ∈ Pmax
    let pt : Fin 4 → ℚ := ![0, 0, 1, 0]
    have hB_le : RingHom.ker evalB ≤ RingHom.ker (MvPolynomial.eval pt) := by
      have hcomp : (MvPolynomial.eval (![0, 1] : Fin 2 → ℚ)).comp evalB = MvPolynomial.eval pt := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [evalB]
        · intro i; fin_cases i <;> simp [evalB, pt]
      intro f hf
      rw [RingHom.mem_ker, ← hcomp, RingHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]
    have hlin_le : linearForms ℚ starFn ≤ RingHom.ker (MvPolynomial.eval pt) := by
      rw [linearForms, Ideal.span_le]
      rintro p ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      dsimp only
      rw [linearForm_eq]
      simp [pt]
    have hP_le : Pmax ≤ RingHom.ker (MvPolynomial.eval pt) := by
      rw [hPQ]; exact sup_le (hQB.trans hB_le) hlin_le
    have hX2 : MvPolynomial.eval pt (X 2) = 0 := hP_le (X_mem_Pmax 2)
    simp [pt] at hX2
  · have hQA : Q ≤ RingHom.ker evalA := by
      intro f hf
      rw [hQrad] at hf
      rcases hf with ⟨n, hn⟩
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot] at hn
      have hsmul : f ^ n • Ideal.Quotient.mk (edgeIdeal ℚ C4) g =
          Ideal.Quotient.mk (edgeIdeal ℚ C4) (f ^ n * g) := rfl
      rw [hsmul, Ideal.Quotient.eq_zero_iff_mem] at hn
      have hmemA : f ^ n * g ∈ RingHom.ker evalA := edgeIdeal_le_ker_evalA hn
      have hprimeA : (RingHom.ker evalA).IsPrime := RingHom.ker_isPrime _
      rcases hprimeA.mem_or_mem hmemA with hfn | hgA'
      · exact hprimeA.mem_of_pow_mem n hfn
      · exact absurd hgA' hgA
    -- Evaluate at (0, 1, 0, -1): vanishes on ker evalA and on X 0 + X 1 + X 3, not on X 1 ∈ Pmax
    let pt : Fin 4 → ℚ := ![0, 1, 0, -1]
    have hA_le : RingHom.ker evalA ≤ RingHom.ker (MvPolynomial.eval pt) := by
      have hcomp : (MvPolynomial.eval (![1, -1] : Fin 2 → ℚ)).comp evalA = MvPolynomial.eval pt := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [evalA]
        · intro i; fin_cases i <;> simp [evalA, pt]
      intro f hf
      rw [RingHom.mem_ker, ← hcomp, RingHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]
    have hlin_le : linearForms ℚ starFn ≤ RingHom.ker (MvPolynomial.eval pt) := by
      rw [linearForms, Ideal.span_le]
      rintro p ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      dsimp only
      rw [linearForm_eq]
      simp [pt]
    have hP_le : Pmax ≤ RingHom.ker (MvPolynomial.eval pt) := by
      rw [hPQ]; exact sup_le (hQA.trans hA_le) hlin_le
    have hX1 : MvPolynomial.eval pt (X 1) = 0 := hP_le (X_mem_Pmax 1)
    simp [pt] at hX1

end OMA_arxiv_2606_15125_Disproof

open OMA_arxiv_2606_15125_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2606_15125.main) := by
  intro hmain
  have hiff := hmain ℚ (Fin 4) C4 1 centerFn starFn isStar_C4 pairwise_disjoint_starFn Pmax
  exact no_associated_prime_lifting_Pmax (hiff.mp Pmax_mem_associatedPrimes)
