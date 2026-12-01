import OMAStatements.S_mo_470889

open OMA.S_mo_470889
open scoped BigOperators

private noncomputable def scalePoly (m : ℕ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Fin m) ℂ) :=
  MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X)

private lemma scalePoly_homogeneous {m d : ℕ} {r : MvPolynomial (Fin m) ℂ}
    (hr : r.IsHomogeneous d) :
    scalePoly m r = Polynomial.C r * Polynomial.X ^ d := by
  conv_lhs => rw [r.as_sum]
  rw [map_sum]
  have hterm : ∀ s ∈ r.support,
      scalePoly m (MvPolynomial.monomial s (r.coeff s)) =
        Polynomial.C (MvPolynomial.monomial s (r.coeff s)) * Polynomial.X ^ d := by
    intro s hs
    have hdeg : s.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hr (MvPolynomial.mem_support_iff.1 hs)
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : scalePoly m (MvPolynomial.C (r.coeff s)) =
        Polynomial.C (MvPolynomial.C (r.coeff s)) := by
      simp [scalePoly]
    have hprod : scalePoly m (s.prod fun i e => MvPolynomial.X i ^ e) =
        Polynomial.C (s.prod fun i e => MvPolynomial.X i ^ e) * Polynomial.X ^ d := by
      rw [map_finsuppProd]
      simp only [scalePoly, map_pow, MvPolynomial.aeval_X, mul_pow]
      simp_rw [← Polynomial.C_pow]
      rw [Finsupp.prod_mul, ← map_finsuppProd]
      congr 1
      simp only [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
      have hs_eq : (∑ x ∈ s.support, s x) = d := hdeg
      rw [hs_eq]
    rw [hC, hprod, ← mul_assoc, ← Polynomial.C_mul, ← MvPolynomial.monomial_eq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, ← r.as_sum]

private lemma scalePoly_eval_one {m : ℕ} (r : MvPolynomial (Fin m) ℂ) :
    (scalePoly m r).eval 1 = r := by
  induction r using MvPolynomial.induction_on with
  | C c => simp [scalePoly]
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    simp [scalePoly]

private lemma scalePoly_ne_zero {m : ℕ} {r : MvPolynomial (Fin m) ℂ} (hr : r ≠ 0) :
    scalePoly m r ≠ 0 := by
  intro h
  apply hr
  rw [← scalePoly_eval_one r, h, Polynomial.eval_zero]

private lemma scalePoly_coeff {m d : ℕ} (r : MvPolynomial (Fin m) ℂ) :
    (scalePoly m r).coeff d = MvPolynomial.homogeneousComponent d r := by
  by_cases hd : d ≤ r.totalDegree
  · conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent r]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hsum : ∀ i ∈ Finset.range (r.totalDegree + 1),
        (scalePoly m (MvPolynomial.homogeneousComponent i r)).coeff d =
          if i = d then MvPolynomial.homogeneousComponent d r else 0 := by
      intro i _
      rw [scalePoly_homogeneous (MvPolynomial.homogeneousComponent_isHomogeneous i r),
        Polynomial.coeff_C_mul_X_pow]
      by_cases hi : i = d
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]
  · have hcomp0 : MvPolynomial.homogeneousComponent d r = 0 := by
      ext s
      rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
      split_ifs with hs
      · by_contra hne
        have hle : s.degree ≤ r.totalDegree := by
          unfold MvPolynomial.totalDegree
          exact Finset.le_sup (f := fun s => s.sum (fun _ n => n)) (MvPolynomial.mem_support_iff.2 hne)
        have hsd : s.degree = d := by simpa [Finsupp.degree_eq_weight_one] using hs
        omega
      · rfl
    rw [hcomp0]
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent r]
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [scalePoly_homogeneous (MvPolynomial.homogeneousComponent_isHomogeneous i r),
      Polynomial.coeff_C_mul_X_pow, if_neg]
    have : i < r.totalDegree + 1 := Finset.mem_range.1 hi
    omega

private lemma scalePoly_natDegree {m : ℕ} {r : MvPolynomial (Fin m) ℂ} (hr : r ≠ 0) :
    (scalePoly m r).natDegree = r.totalDegree := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro d hd
    rw [scalePoly_coeff]
    ext s
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_zero]
    split_ifs with hs
    · by_contra hne
      have hle : s.degree ≤ r.totalDegree := by
        unfold MvPolynomial.totalDegree
        exact Finset.le_sup (f := fun s => s.sum (fun _ n => n)) (MvPolynomial.mem_support_iff.2 hne)
      have hsd : s.degree = d := by simpa [Finsupp.degree_eq_weight_one] using hs
      omega
    · rfl
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [scalePoly_coeff]
    have hsupp : r.support.Nonempty := MvPolynomial.support_nonempty.2 hr
    obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_sup _ hsupp (fun s => s.sum (fun _ n => n))
    have hdeg : s.degree = r.totalDegree := hseq.symm
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin m) ℂ => p.coeff s) h0
    rw [MvPolynomial.coeff_homogeneousComponent,
      if_pos (by simpa [Finsupp.degree_eq_weight_one] using hdeg),
      MvPolynomial.coeff_zero] at hc
    exact (MvPolynomial.mem_support_iff.1 hs) hc

private lemma totalDegree_mul_eq {m : ℕ} {a b : MvPolynomial (Fin m) ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).totalDegree = a.totalDegree + b.totalDegree := by
  rw [← scalePoly_natDegree (mul_ne_zero ha hb), ← scalePoly_natDegree ha,
    ← scalePoly_natDegree hb, map_mul,
    Polynomial.natDegree_mul (scalePoly_ne_zero ha) (scalePoly_ne_zero hb)]

private lemma isUnit_mvPoly_iff {m : ℕ} (u : MvPolynomial (Fin m) ℂ) :
    IsUnit u ↔ u ≠ 0 ∧ u.totalDegree = 0 := by
  constructor
  · intro hu
    refine ⟨hu.ne_zero, ?_⟩
    have h1 := Polynomial.natDegree_eq_zero_of_isUnit (hu.map (scalePoly m))
    rwa [scalePoly_natDegree hu.ne_zero] at h1
  · rintro ⟨hu0, hdeg⟩
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg
    rw [hdeg]
    have hc : MvPolynomial.coeff 0 u ≠ 0 := by
      intro h
      apply hu0
      rw [hdeg, h, map_zero]
    exact (IsUnit.mk0 _ hc).map MvPolynomial.C

private lemma irreducible_of_totalDegree_one {m : ℕ} {q : MvPolynomial (Fin m) ℂ}
    (hq : q.totalDegree = 1) : Irreducible q := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, MvPolynomial.totalDegree_zero] at hq
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    have := (isUnit_mvPoly_iff q).1 hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hq0 hab
    have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hq0 hab
    have hdeg := congrArg MvPolynomial.totalDegree hab
    rw [hq, totalDegree_mul_eq ha0 hb0] at hdeg
    rcases Nat.add_eq_one_iff.1 hdeg.symm with ⟨ha, _⟩ | ⟨_, hb⟩
    · left; exact (isUnit_mvPoly_iff a).2 ⟨ha0, ha⟩
    · right; exact (isUnit_mvPoly_iff b).2 ⟨hb0, hb⟩

private lemma associated_totalDegree_eq {m : ℕ} {a b : MvPolynomial (Fin m) ℂ}
    (h : Associated a b) : a.totalDegree = b.totalDegree := by
  obtain ⟨u, rfl⟩ := h
  by_cases ha : a = 0
  · subst ha; simp
  · have hu : IsUnit (u : MvPolynomial (Fin m) ℂ) := u.isUnit
    rw [totalDegree_mul_eq ha hu.ne_zero, ((isUnit_mvPoly_iff (u : MvPolynomial (Fin m) ℂ)).1 hu).2,
      add_zero]

private lemma totalDegree_multiset_prod {m : ℕ} (F : Multiset (MvPolynomial (Fin m) ℂ))
    (h0 : ∀ q ∈ F, q ≠ 0) :
    F.prod.totalDegree = (F.map MvPolynomial.totalDegree).sum := by
  induction F using Multiset.induction_on with
  | empty => simp
  | @cons a F ih =>
    have ha : a ≠ 0 := h0 a (Multiset.mem_cons_self a F)
    have hF : ∀ q ∈ F, q ≠ 0 := fun q hq => h0 q (Multiset.mem_cons_of_mem hq)
    have hFprod : F.prod ≠ 0 := Multiset.prod_ne_zero fun h => hF 0 h rfl
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, totalDegree_mul_eq ha hFprod,
      ih hF]

theorem OMA.solution : type_of% @OMA.S_mo_470889.main := by
  intro m n p hp0 hpHom
  constructor
  · rintro ⟨L, hL, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      simp
    · intro q hq
      let ML : Multiset (MvPolynomial (Fin m) ℂ) := ↑(List.ofFn L)
      have hLirr : ∀ x ∈ ML, Irreducible x := by
        intro x hx
        rw [Multiset.mem_coe, List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact irreducible_of_totalDegree_one ((hL i).2.totalDegree (hL i).1)
      have hFirr : ∀ x ∈ UniqueFactorizationMonoid.factors (∏ i, L i), Irreducible x :=
        fun x hx => UniqueFactorizationMonoid.irreducible_of_factor x hx
      have hassoc : Associated (UniqueFactorizationMonoid.factors (∏ i, L i)).prod ML.prod := by
        rw [Multiset.prod_coe, List.prod_ofFn]
        exact UniqueFactorizationMonoid.factors_prod hp0
      have hrel := UniqueFactorizationMonoid.factors_unique hFirr hLirr hassoc
      obtain ⟨y, hy, hqy⟩ := Multiset.exists_mem_of_rel_of_mem hrel hq
      rw [Multiset.mem_coe, List.mem_ofFn] at hy
      obtain ⟨i, rfl⟩ := hy
      rw [associated_totalDegree_eq hqy]
      exact (hL i).2.totalDegree (hL i).1
  · rintro ⟨hn0, hfac⟩
    by_cases hn : n = 0
    · subst hn
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp [hn0 rfl]⟩
    · let F := UniqueFactorizationMonoid.factors p
      have hF0 : ∀ q ∈ F, q ≠ 0 := fun q hq =>
        (UniqueFactorizationMonoid.irreducible_of_factor q hq).ne_zero
      have hFprod : F.prod ≠ 0 := Multiset.prod_ne_zero fun h => hF0 0 h rfl
      have hassoc : Associated F.prod p := UniqueFactorizationMonoid.factors_prod hp0
      obtain ⟨u, hu⟩ := hassoc
      have hu_eq : p = (u : MvPolynomial (Fin m) ℂ) * F.prod := by
        rw [← hu, mul_comm]
      have hpdeg : p.totalDegree = n := hpHom.totalDegree hp0
      have hFdeg : F.prod.totalDegree = F.card := by
        rw [totalDegree_multiset_prod F hF0]
        have hmap : F.map MvPolynomial.totalDegree = Multiset.replicate F.card 1 := by
          apply Multiset.eq_replicate.2
          refine ⟨by simp, fun d hd => ?_⟩
          obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hd
          exact hfac q hq
        rw [hmap, Multiset.sum_replicate, smul_eq_mul, mul_one]
      have hcard : F.card = n := by
        have h1 := congrArg MvPolynomial.totalDegree hu_eq
        rw [hpdeg, totalDegree_mul_eq u.isUnit.ne_zero hFprod,
          ((isUnit_mvPoly_iff (u : MvPolynomial (Fin m) ℂ)).1 u.isUnit).2, zero_add, hFdeg] at h1
        exact h1.symm
      have htrail_p : (scalePoly m p).natTrailingDegree = n := by
        rw [scalePoly_homogeneous hpHom,
          Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.2 hp0)
            (pow_ne_zero n Polynomial.X_ne_zero),
          Polynomial.natTrailingDegree_C, Polynomial.natTrailingDegree_X_pow, zero_add]
      have htrail_sum : (F.map (fun q => (scalePoly m q).natTrailingDegree)).sum = n := by
        have hmul : scalePoly m p =
            scalePoly m (u : MvPolynomial (Fin m) ℂ) * (F.map (scalePoly m)).prod := by
          rw [hu_eq, map_mul, map_multiset_prod]
        have hFmap0 : (F.map (scalePoly m)).prod ≠ 0 :=
          Multiset.prod_ne_zero fun h => by
            obtain ⟨q, hq, hq0⟩ := Multiset.mem_map.1 h
            exact scalePoly_ne_zero (hF0 q hq) hq0
        have hu0 : scalePoly m (u : MvPolynomial (Fin m) ℂ) ≠ 0 :=
          scalePoly_ne_zero u.isUnit.ne_zero
        have htr : (scalePoly m p).natTrailingDegree =
            (scalePoly m (u : MvPolynomial (Fin m) ℂ)).natTrailingDegree +
              (F.map (scalePoly m)).prod.natTrailingDegree := by
          rw [hmul, Polynomial.natTrailingDegree_mul hu0 hFmap0]
        have hu_tr : (scalePoly m (u : MvPolynomial (Fin m) ℂ)).natTrailingDegree = 0 := by
          have hle := Polynomial.natTrailingDegree_le_natDegree
            (scalePoly m (u : MvPolynomial (Fin m) ℂ))
          rw [scalePoly_natDegree u.isUnit.ne_zero,
            ((isUnit_mvPoly_iff (u : MvPolynomial (Fin m) ℂ)).1 u.isUnit).2] at hle
          omega
        have hprod_tr : ∀ G : Multiset (MvPolynomial (Fin m) ℂ),
            (∀ q ∈ G, q ≠ 0) →
            (G.map (scalePoly m)).prod.natTrailingDegree =
              (G.map (fun q => (scalePoly m q).natTrailingDegree)).sum := by
          intro G hG
          induction G using Multiset.induction_on with
          | empty => simp
          | @cons q G ih =>
            have hq : q ≠ 0 := hG q (Multiset.mem_cons_self q G)
            have hG' : ∀ r ∈ G, r ≠ 0 := fun r hr => hG r (Multiset.mem_cons_of_mem hr)
            have hGp : (G.map (scalePoly m)).prod ≠ 0 :=
              Multiset.prod_ne_zero fun h => by
                obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.1 h
                exact scalePoly_ne_zero (hG' r hr) hr0
            rw [Multiset.map_cons, Multiset.prod_cons,
              Polynomial.natTrailingDegree_mul (scalePoly_ne_zero hq) hGp,
              Multiset.map_cons, Multiset.sum_cons, ih hG']
        rw [htrail_p, hu_tr, zero_add, hprod_tr F hF0] at htr
        exact htr.symm
      have htrail_one : ∀ q ∈ F, (scalePoly m q).natTrailingDegree = 1 := by
        intro q hq
        have hle : ∀ r ∈ F, (scalePoly m r).natTrailingDegree ≤ 1 := by
          intro r hr
          have := Polynomial.natTrailingDegree_le_natDegree (scalePoly m r)
          rwa [scalePoly_natDegree (hF0 r hr), hfac r hr] at this
        by_contra hne
        have hlt : (scalePoly m q).natTrailingDegree < 1 := lt_of_le_of_ne (hle q hq) hne
        have hsum_lt : (F.map (fun r => (scalePoly m r).natTrailingDegree)).sum < F.card := by
          obtain ⟨F', hF'⟩ := Multiset.exists_cons_of_mem hq
          rw [hF', Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
          have hF'le : (F'.map (fun r => (scalePoly m r).natTrailingDegree)).sum ≤ F'.card := by
            have hmem : ∀ d ∈ F'.map (fun r => (scalePoly m r).natTrailingDegree), d ≤ 1 := by
              intro d hd
              obtain ⟨r, hr', rfl⟩ := Multiset.mem_map.1 hd
              exact hle r (hF'.symm ▸ Multiset.mem_cons_of_mem hr')
            simpa using Multiset.sum_le_card_nsmul _ 1 hmem
          omega
        omega
      have hqHom : ∀ q ∈ F, q.IsHomogeneous 1 := by
        intro q hq
        have hcomp0 : MvPolynomial.homogeneousComponent 0 q = 0 := by
          rw [← scalePoly_coeff]
          exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by rw [htrail_one q hq]; decide)
        have hsum := MvPolynomial.sum_homogeneousComponent q
        rw [hfac q hq, Finset.sum_range_succ, Finset.sum_range_one, hcomp0, zero_add] at hsum
        rw [← hsum]
        exact MvPolynomial.homogeneousComponent_isHomogeneous 1 q
      have hu_eqC : (u : MvPolynomial (Fin m) ℂ) =
          MvPolynomial.C (MvPolynomial.coeff 0 (u : MvPolynomial (Fin m) ℂ)) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
          ((isUnit_mvPoly_iff (u : MvPolynomial (Fin m) ℂ)).1 u.isUnit).2
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      let qs := F.toList
      have hqslen : qs.length = k + 1 := by simpa [qs] using hcard
      let L : Fin (k + 1) → MvPolynomial (Fin m) ℂ := fun i =>
        if i.1 = 0 then (u : MvPolynomial (Fin m) ℂ) * qs[i.1]'(by omega)
        else qs[i.1]'(by omega)
      refine ⟨L, fun i => ?_, ?_⟩
      · by_cases hi : i.1 = 0
        · simp only [L, hi, ↓reduceIte]
          have hqmem' : qs[0]'(by omega) ∈ F := Multiset.mem_toList.1 (List.getElem_mem _)
          refine ⟨mul_ne_zero u.isUnit.ne_zero (hF0 _ hqmem'), ?_⟩
          rw [hu_eqC]
          exact (hqHom _ hqmem').C_mul _
        · simp only [L, hi, ↓reduceIte]
          have hqmem : qs[i.1]'(by omega) ∈ F := Multiset.mem_toList.1 (List.getElem_mem _)
          exact ⟨hF0 _ hqmem, hqHom _ hqmem⟩
      · have hprodL : (∏ i : Fin (k + 1), L i) = (u : MvPolynomial (Fin m) ℂ) * qs.prod := by
          rw [Fin.prod_univ_succ]
          have h0 : L 0 = (u : MvPolynomial (Fin m) ℂ) * qs[0]'(by omega) := by simp [L]
          have htail : (∏ i : Fin k, L i.succ) =
              ∏ i : Fin k, qs[i.1 + 1]'(by omega) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            simp [L]
          rw [h0, htail, mul_assoc]
          congr 1
          have hqsprod : qs.prod = qs[0]'(by omega) * ∏ i : Fin k, qs[i.1 + 1]'(by omega) := by
            have hqsnil : qs ≠ [] := by intro h; rw [h] at hqslen; simp at hqslen
            have hcons : qs = qs[0]'(by omega) :: qs.tail := by
              simpa [List.head_eq_getElem] using (List.cons_head_tail hqsnil).symm
            conv_lhs => rw [hcons, List.prod_cons]
            congr 1
            have htlen : qs.tail.length = k := by simp [hqslen]
            rw [← List.prod_ofFn]
            refine congrArg List.prod (List.ext_getElem (by simp [htlen]) fun i hi1 hi2 => ?_)
            have hik : i < k := by simpa [htlen] using hi2
            simp [List.getElem_tail]
          exact hqsprod.symm
        rw [hprodL]
        have hFlist : qs.prod = F.prod := Multiset.prod_toList F
        rw [hFlist, ← hu_eq]
