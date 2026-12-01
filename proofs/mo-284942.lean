import OMAStatements.S_mo_284942

theorem OMA.solution : type_of% @OMA.S_mo_284942.main := by
  intro A _ hloc
  have hmax : ∀ p : Ideal A, p.IsPrime → p.IsMaximal := by
    intro p hp
    obtain ⟨m, hm_max, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
    have hm_prime : m.IsPrime := hm_max.isPrime
    have hjac : IsJacobsonRing (Localization.AtPrime m) := hloc m
    let S := Localization.AtPrime m
    have hdisj : Disjoint (m.primeCompl : Set A) (p : Set A) :=
      Set.disjoint_left.mpr fun x hxm hxp => hxm (hpm hxp)
    have hpS_prime : (Ideal.map (algebraMap A S) p).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl S p hp hdisj
    have hpS_jac : (Ideal.map (algebraMap A S) p).jacobson =
        Ideal.map (algebraMap A S) p :=
      hjac.out' _ hpS_prime.isRadical
    have hlocS : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S m
    have hpS_le : Ideal.map (algebraMap A S) p ≤ IsLocalRing.maximalIdeal S :=
      IsLocalRing.le_maximalIdeal hpS_prime.ne_top
    have hjac_eq : (Ideal.map (algebraMap A S) p).jacobson = IsLocalRing.maximalIdeal S := by
      apply le_antisymm
      · exact sInf_le ⟨hpS_le, IsLocalRing.maximalIdeal.isMaximal S⟩
      · refine le_sInf fun J ⟨_, hJmax⟩ => ?_
        rw [IsLocalRing.eq_maximalIdeal hJmax]
    have hpS_eq : Ideal.map (algebraMap A S) p = IsLocalRing.maximalIdeal S :=
      hpS_jac.symm.trans hjac_eq
    have hunder := congr_arg (Ideal.under A) hpS_eq
    rw [IsLocalization.under_map_of_isPrime_disjoint m.primeCompl S hp hdisj,
      IsLocalization.AtPrime.under_maximalIdeal S m] at hunder
    rwa [hunder]
  refine IsJacobsonRing.mk fun I hI => ?_
  have hset : {J : Ideal A | I ≤ J ∧ J.IsMaximal} = {J : Ideal A | I ≤ J ∧ J.IsPrime} := by
    ext J
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.isPrime⟩, fun ⟨h1, h2⟩ => ⟨h1, hmax J h2⟩⟩
  change sInf {J : Ideal A | I ≤ J ∧ J.IsMaximal} = I
  rw [hset, ← Ideal.radical_eq_sInf, hI.radical]
