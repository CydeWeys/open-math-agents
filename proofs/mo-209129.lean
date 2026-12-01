import OMAStatements.S_mo_209129

namespace OMA.Mo209129

open Polynomial NumberField

lemma exists_extension_of_dvd (L : IntermediateField ℚ ℂ) (k d : ℕ)
    (hk : Module.finrank ℚ L = k) (hk0 : 0 < k) (hd0 : 0 < d) (hd : k ∣ d) :
    ∃ K : IntermediateField ℚ ℂ, L ≤ K ∧ Module.finrank ℚ K = d := by
  have : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (hk ▸ hk0)
  have : NumberField L := ⟨⟩
  obtain ⟨m, rfl⟩ := hd
  have hm0 : 1 ≤ m := by
    rcases m with _ | m
    · simp at hd0
    · omega
  rcases eq_or_lt_of_le hm0 with hm1 | hm2
  · refine ⟨L, le_rfl, ?_⟩; simpa [← hm1] using hk
  · obtain ⟨q, hq_gt, hq_prime⟩ := Nat.exists_infinite_primes ((NumberField.discr L).natAbs + 1)
    have hq_not_dvd : ¬ ((q : ℤ) ∣ NumberField.discr L) := by
      intro hdvd
      have hle := Int.natAbs_dvd_natAbs.mpr hdvd
      have hdiscr_ne : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
      have hpos : 0 < (NumberField.discr L).natAbs := Int.natAbs_pos.mpr hdiscr_ne
      have := Nat.le_of_dvd hpos hle
      omega
    have hq_int_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
    let p : Ideal ℤ := Ideal.span {(q : ℤ)}
    have hp_prime : p.IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast hq_prime.ne_zero)).mpr hq_int_prime
    have hbot : Ideal.comap (algebraMap ℤ (𝓞 L)) ⊥ ≤ p := by
      rw [Ideal.comap_bot_of_injective _ (algebraMap ℤ (𝓞 L)).injective_int]
      exact bot_le
    obtain ⟨Q, -, hQ_prime, hQ_comap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) p ⊥ hbot
    have : Q.LiesOver p := ⟨hQ_comap.symm⟩
    have hq_mem_Q : (q : 𝓞 L) ∈ Q := by
      change algebraMap ℤ (𝓞 L) (q : ℤ) ∈ Q
      rw [← Ideal.mem_comap (f := algebraMap ℤ (𝓞 L)), hQ_comap]
      exact Ideal.subset_span rfl
    have h_unram : Algebra.IsUnramifiedAt ℤ Q :=
      (NumberField.not_dvd_discr_iff_forall_mem L (𝓞 L) hq_int_prime).mp hq_not_dvd Q hQ_prime hq_mem_Q
    have h_under : Ideal.under ℤ Q = p := hQ_comap
    have hp_ne_bot : p ≠ ⊥ := by simp [p, hq_prime.ne_zero]
    have h_under_max : (Ideal.under ℤ Q).IsMaximal := by
      rw [h_under]; exact Ideal.IsPrime.isMaximal hp_prime hp_ne_bot
    have : NeZero q := ⟨hq_prime.ne_zero⟩
    have : Finite (ℤ ⧸ Ideal.under ℤ Q) := by
      rw [h_under]
      exact Finite.of_equiv (ZMod q) (Int.quotientSpanNatEquivZMod q).symm.toEquiv
    have : Finite (Ideal.under ℤ Q).ResidueField := by
      have e : (ℤ ⧸ Ideal.under ℤ Q) ≃+* (Ideal.under ℤ Q).ResidueField :=
        (Ideal.quotientEquivAlgOfEq ℤ rfl).toRingEquiv.trans
          (RingEquiv.ofBijective _
            (@Ideal.bijective_algebraMap_quotient_residueField _ _ (Ideal.under ℤ Q) h_under_max))
      exact Finite.of_equiv _ e.toEquiv
    have : PerfectField (Ideal.under ℤ Q).ResidueField := inferInstance
    have hram1 : Q.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one_iff.mpr h_unram
    have hram'1 : p.ramificationIdx' Q = 1 := by
      rw [Ideal.ramificationIdx'_eq_ramificationIdx p Q hp_ne_bot, hram1]
    have hQ_ne_bot : Q ≠ ⊥ := by
      intro hbotQ
      rw [hbotQ] at hq_mem_Q
      have hq0 : (q : ℕ) = 0 := by exact_mod_cast (Ideal.mem_bot.mp hq_mem_Q)
      exact hq_prime.ne_zero hq0
    have hp_le_Q : Ideal.map (algebraMap ℤ (𝓞 L)) p ≤ Q := by
      rw [Ideal.map_le_iff_le_comap, hQ_comap]
    have h_map_eq :
        Ideal.map (algebraMap ℤ (Localization.AtPrime Q)) p =
          IsLocalRing.maximalIdeal (Localization.AtPrime Q) :=
      (Ideal.IsDedekindDomain.ramificationIdx'_eq_one_iff hQ_ne_bot hp_le_Q).mp hram'1
    have hq_not_mem_Q2 : (q : 𝓞 L) ∉ Q ^ 2 := by
      intro hmem
      have hle1 : Ideal.map (algebraMap ℤ (𝓞 L)) p ≤ Q ^ 2 := by
        rw [Ideal.map_span, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
        simpa using hmem
      let R := Localization.AtPrime Q
      let mI := IsLocalRing.maximalIdeal R
      have hle2 : mI ≤ mI ^ 2 := by
        dsimp only [mI]
        conv_lhs => rw [← h_map_eq, IsScalarTower.algebraMap_eq ℤ (𝓞 L) R, ← Ideal.map_map]
        calc Ideal.map (algebraMap (𝓞 L) R) (Ideal.map (algebraMap ℤ (𝓞 L)) p)
            ≤ Ideal.map (algebraMap (𝓞 L) R) (Q ^ 2) := Ideal.map_mono hle1
          _ = (Ideal.map (algebraMap (𝓞 L) R) Q) ^ 2 := Ideal.map_pow _ _ _
          _ = (IsLocalRing.maximalIdeal R) ^ 2 := by
              rw [IsLocalization.AtPrime.map_eq_maximalIdeal (p := Q)]
      rw [sq, ← smul_eq_mul] at hle2
      have hm_bot : mI = ⊥ :=
        Submodule.eq_bot_of_le_smul_of_le_jacobson_bot mI mI (IsNoetherian.noetherian mI) hle2
          (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top).symm)
      have hqR : algebraMap (𝓞 L) R (q : 𝓞 L) = 0 := by
        rw [← Ideal.mem_bot, ← hm_bot]
        dsimp only [mI]
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (p := Q)]
        exact Ideal.mem_map_of_mem _ hq_mem_Q
      have hinj := IsLocalization.injective R (Q.primeCompl_le_nonZeroDivisors)
      have hq0 : (q : 𝓞 L) = 0 := hinj (by simpa using hqR)
      have hq0' : (q : ℕ) = 0 := by exact_mod_cast hq0
      exact hq_prime.ne_zero hq0'
    let f : (𝓞 L)[X] := X ^ m - C (q : 𝓞 L)
    have hf_monic : f.Monic := monic_X_pow_sub_C _ (by omega)
    have hf_deg : f.natDegree = m := natDegree_X_pow_sub_C
    have hf_irred : Irreducible f := by
      apply irreducible_of_eisenstein_criterion hQ_prime
      · rw [hf_monic.leadingCoeff]
        exact fun h => hQ_prime.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
      · intro i hi
        have him : i < m := by
          rw [degree_eq_natDegree hf_monic.ne_zero, hf_deg] at hi
          exact WithBot.coe_lt_coe.mp hi
        dsimp [f]
        rw [coeff_sub, coeff_X_pow, coeff_C]
        rcases eq_or_ne i 0 with rfl | hi0
        · simp [show (0 : ℕ) ≠ m by omega, Q.neg_mem hq_mem_Q]
        · simp [show i ≠ m by omega, hi0]
      · rw [degree_eq_natDegree hf_monic.ne_zero, hf_deg]
        exact_mod_cast (show 0 < m by omega)
      · dsimp [f]
        simp only [coeff_sub, coeff_X_pow, coeff_C, ite_true, show (0 : ℕ) ≠ m by omega,
          ite_false, zero_sub, Ideal.neg_mem_iff]
        exact hq_not_mem_Q2
      · exact hf_monic.isPrimitive
    let fL : L[X] := f.map (algebraMap (𝓞 L) L)
    have hfL_monic : fL.Monic := hf_monic.map _
    have hfL_irred : Irreducible fL :=
      (hf_monic.irreducible_iff_irreducible_map_fraction_map (K := L)).mp hf_irred
    have hfL_deg : fL.natDegree = m := by
      rw [hf_monic.natDegree_map, hf_deg]
    let fC : ℂ[X] := fL.map (algebraMap L ℂ)
    have hfC_deg : fC.degree ≠ 0 := by
      rw [degree_eq_natDegree (hfL_monic.map (algebraMap L ℂ)).ne_zero,
        hfL_monic.natDegree_map, hfL_deg]
      exact_mod_cast (show m ≠ 0 by omega)
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root fC hfC_deg
    have hα_root : aeval α fL = 0 := by
      simpa [fC, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hα
    have hα_int : IsIntegral L α := ⟨fL, hfL_monic, hα_root⟩
    have hmin : minpoly L α = fL :=
      (minpoly.eq_of_irreducible_of_monic hfL_irred hα_root hfL_monic).symm
    let K' : IntermediateField (↥L) ℂ := IntermediateField.adjoin (↥L) {α}
    have hK'_fin : Module.finrank L K' = m := by
      rw [IntermediateField.adjoin.finrank hα_int, hmin, hfL_deg]
    let K : IntermediateField ℚ ℂ := K'.restrictScalars ℚ
    refine ⟨K, fun x hx => ?_, ?_⟩
    · exact K'.algebraMap_mem ⟨x, hx⟩
    · have hmul := Module.finrank_mul_finrank ℚ L K'
      rw [hk, hK'_fin] at hmul
      exact hmul.symm

lemma norm_coeff_list_prod_le (n : ℝ) (hn : 0 ≤ n) :
    ∀ (L : List ℂ), (∀ w ∈ L, ‖w‖ ≤ n) →
      ∀ i : ℕ, ‖(L.map (fun w => X - C w)).prod.coeff i‖ ≤
        (L.length.choose i : ℝ) * n ^ (L.length - i) := by
  intro L hL i
  induction L generalizing i with
  | nil =>
    simp only [List.map_nil, List.prod_nil, coeff_one, List.length_nil, Nat.zero_sub, pow_zero,
      mul_one]
    split_ifs with hi
    · subst hi; simp
    · simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
  | cons w ws ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hw : ‖w‖ ≤ n := hL w List.mem_cons_self
    have hws : ∀ u ∈ ws, ‖u‖ ≤ n := fun u hu => hL u (List.mem_cons_of_mem _ hu)
    let P := (ws.map (fun u => X - C u)).prod
    have hcoeff : ((X - C w) * P).coeff i =
        (if i = 0 then 0 else P.coeff (i - 1)) - w * P.coeff i := by
      rw [sub_mul, mul_comm X P, coeff_sub, coeff_C_mul]
      cases i with
      | zero => simp
      | succ j => simp [coeff_mul_X]
    rw [hcoeff]
    cases i with
    | zero =>
      simp only [ite_true, zero_sub, norm_neg, norm_mul, Nat.choose_zero_right, Nat.cast_one,
        one_mul, Nat.sub_zero]
      have ih0 := ih hws 0
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at ih0
      calc ‖w‖ * ‖P.coeff 0‖ ≤ n * n ^ ws.length := by gcongr
        _ = n ^ (ws.length + 1) := by rw [pow_succ']
    | succ j =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      have ihj := ih hws j
      have ihj1 := ih hws (j + 1)
      have htri : ‖P.coeff j - w * P.coeff (j + 1)‖ ≤ ‖P.coeff j‖ + ‖w‖ * ‖P.coeff (j + 1)‖ := by
        calc ‖P.coeff j - w * P.coeff (j + 1)‖
            ≤ ‖P.coeff j‖ + ‖w * P.coeff (j + 1)‖ := norm_sub_le _ _
          _ = ‖P.coeff j‖ + ‖w‖ * ‖P.coeff (j + 1)‖ := by rw [norm_mul]
      have hterm2 : ‖w‖ * ‖P.coeff (j + 1)‖ ≤
          (ws.length.choose (j + 1) : ℝ) * n ^ (ws.length - j) := by
        by_cases hj : j + 1 ≤ ws.length
        · have hsub : ws.length - j = (ws.length - (j + 1)) + 1 := by omega
          calc ‖w‖ * ‖P.coeff (j + 1)‖
              ≤ n * ((ws.length.choose (j + 1) : ℝ) * n ^ (ws.length - (j + 1))) := by gcongr
            _ = (ws.length.choose (j + 1) : ℝ) * (n * n ^ (ws.length - (j + 1))) := by ring
            _ = (ws.length.choose (j + 1) : ℝ) * n ^ (ws.length - j) := by
                rw [hsub, pow_succ']
        · have hzero : ws.length.choose (j + 1) = 0 :=
            Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)
          simp only [hzero, Nat.cast_zero, zero_mul] at ihj1 ⊢
          have : ‖P.coeff (j + 1)‖ = 0 := le_antisymm ihj1 (norm_nonneg _)
          simp [this]
      calc ‖P.coeff j - w * P.coeff (j + 1)‖
          ≤ ‖P.coeff j‖ + ‖w‖ * ‖P.coeff (j + 1)‖ := htri
        _ ≤ (ws.length.choose j : ℝ) * n ^ (ws.length - j) +
              (ws.length.choose (j + 1) : ℝ) * n ^ (ws.length - j) := add_le_add ihj hterm2
        _ = ((ws.length.choose j + ws.length.choose (j + 1) : ℕ) : ℝ) *
              n ^ (ws.length - j) := by push_cast; ring
        _ = ((ws.length + 1).choose (j + 1) : ℝ) * n ^ ((ws.length + 1) - (j + 1)) := by
            rw [Nat.choose_succ_succ, Nat.succ_sub_succ]

lemma coeff_ofFn {R : Type*} [CommRing R] [DecidableEq R] (m : ℕ) (v : Fin m → R) (i : ℕ) :
    (Polynomial.ofFn m v).coeff i = if h : i < m then v ⟨i, h⟩ else 0 := by
  by_cases h : i < m <;> simp [Polynomial.ofFn, h]

lemma mem_coefficientBox_of_monic (n k : ℕ) (p : ℤ[X]) (hp_monic : p.Monic)
    (hp_deg : p.natDegree = k) (hp_roots : ∀ w ∈ p.aroots ℂ, ‖w‖ = (n : ℝ)) :
    p ∈ (OMA.S_mo_209129.coefficientBox n k).image (Polynomial.ofFn (k + 1)) := by
  let pC : ℂ[X] := p.map (algebraMap ℤ ℂ)
  have hpC_monic : pC.Monic := hp_monic.map _
  have hpC_deg : pC.natDegree = k := by rw [hp_monic.natDegree_map, hp_deg]
  have hpC_splits : pC.Splits := IsAlgClosed.splits pC
  have hpC_prod : pC = (pC.roots.map (fun w => X - C w)).prod := by
    have h := hpC_splits.eq_prod_roots
    rw [hpC_monic.leadingCoeff, C_1, one_mul] at h
    exact h
  have hcard : pC.roots.card = k := by
    rw [← hpC_deg, hpC_splits.natDegree_eq_card_roots]
  have hlist_prod : pC = (pC.roots.toList.map (fun w => X - C w)).prod := by
    conv_lhs => rw [hpC_prod, ← Multiset.coe_toList pC.roots, Multiset.map_coe, Multiset.prod_coe]
  have hlist_len : pC.roots.toList.length = k := by
    simpa [Multiset.length_toList] using hcard
  have hroots_norm : ∀ w ∈ pC.roots.toList, ‖w‖ ≤ (n : ℝ) := by
    intro w hw
    have hw' : w ∈ p.aroots ℂ := Multiset.mem_toList.mp hw
    exact le_of_eq (hp_roots w hw')
  let v : Fin (k + 1) → ℤ := fun i => p.coeff i.val
  have hv_mem : v ∈ OMA.S_mo_209129.coefficientBox n k := by
    rw [OMA.S_mo_209129.coefficientBox, Fintype.mem_piFinset]
    intro i
    dsimp only
    rw [Finset.mem_image]
    have hbound := norm_coeff_list_prod_le (n : ℝ) (Nat.cast_nonneg n) pC.roots.toList hroots_norm i.val
    rw [← hlist_prod, hlist_len] at hbound
    have hcoeff_eq : pC.coeff i.val = ((v i : ℤ) : ℂ) := by
      simp [pC, v]
    rw [hcoeff_eq, Complex.norm_intCast] at hbound
    have hbound_nat : (v i).natAbs ≤ n ^ (k - i.val) * k.choose i.val := by
      have hreal : ((v i).natAbs : ℝ) ≤ ((n ^ (k - i.val) * k.choose i.val : ℕ) : ℝ) := by
        simpa [Int.cast_natCast, mul_comm] using hbound
      exact_mod_cast hreal
    set b : ℕ := n ^ (k - i.val) * k.choose i.val
    refine ⟨(v i + (b : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  refine Finset.mem_image.mpr ⟨v, hv_mem, ?_⟩
  ext i
  rw [coeff_ofFn]
  by_cases hi : i < k + 1
  · simp [v, hi]
  · have hdeg_lt : p.natDegree < i := by omega
    simp [hi, coeff_eq_zero_of_natDegree_lt hdeg_lt]

lemma Q_eq_enumerate (n d : ℕ) (_hn : 0 < n) (hd : 0 < d) :
    OMA.S_mo_209129.Q n d = (OMA.S_mo_209129.enumerate n d : Set ℂ) := by
  ext z
  simp only [OMA.S_mo_209129.Q, Set.mem_ofPred_eq, Finset.mem_coe, OMA.S_mo_209129.enumerate,
    Finset.mem_biUnion, Nat.mem_divisors, Finset.mem_filter, Multiset.mem_toFinset]
  constructor
  · rintro ⟨hz_int, ⟨K, hzK, hKd⟩, hz_norm⟩
    let p : ℤ[X] := minpoly ℤ z
    have hp_monic : p.Monic := minpoly.monic hz_int
    have hp_map : p.map (algebraMap ℤ ℚ) = minpoly ℚ z :=
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz_int).symm
    have hz_rat : IsIntegral ℚ z := hz_int.tower_top
    have hp_irred : Irreducible (p.map (algebraMap ℤ ℚ)) := by
      rw [hp_map]
      exact minpoly.irreducible hz_rat
    let k : ℕ := p.natDegree
    have hk_eq : (minpoly ℚ z).natDegree = k := by
      rw [← hp_map, hp_monic.natDegree_map]
    have hk_pos : 0 < k := by
      rw [← hk_eq]
      exact minpoly.natDegree_pos hz_rat
    have hL_le : IntermediateField.adjoin ℚ {z} ≤ K :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hzK)
    have hk_fin : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) = k := by
      rw [IntermediateField.adjoin.finrank hz_rat, hk_eq]
    have hk_dvd : k ∣ d := by
      rw [← hk_fin, ← hKd]
      exact IntermediateField.finrank_dvd_of_le_right hL_le
    have haroots_eq : p.aroots ℂ = (minpoly ℚ z).aroots ℂ := by
      simp only [aroots_def, ← hp_map, Polynomial.map_map]
      congr 2
    have hp_roots : ∀ w ∈ p.aroots ℂ, ‖w‖ = (n : ℝ) := by
      rw [haroots_eq]
      exact hz_norm
    have hz_root : z ∈ p.aroots ℂ := by
      rw [haroots_eq, mem_aroots]
      exact ⟨minpoly.ne_zero hz_rat, minpoly.aeval ℚ z⟩
    refine ⟨k, ⟨hk_dvd, hd.ne'⟩, p, ⟨mem_coefficientBox_of_monic n k p hp_monic rfl hp_roots,
      hp_monic, rfl, hp_irred, hp_roots⟩, hz_root⟩
  · rintro ⟨k, ⟨hk_dvd, -⟩, p, ⟨-, hp_monic, hp_deg, hp_irred, hp_roots⟩, hz_root⟩
    have hz_eval : aeval z p = 0 := (mem_aroots.mp hz_root).2
    have hz_int : IsIntegral ℤ z := ⟨p, hp_monic, hz_eval⟩
    have hpQ_monic : (p.map (algebraMap ℤ ℚ)).Monic := hp_monic.map _
    have hz_evalQ : aeval z (p.map (algebraMap ℤ ℚ)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := by
        exact Subsingleton.elim _ _
      rw [hcomp]
      exact hz_eval
    have hmin : minpoly ℚ z = p.map (algebraMap ℤ ℚ) :=
      (minpoly.eq_of_irreducible_of_monic hp_irred hz_evalQ hpQ_monic).symm
    have haroots_eq : (minpoly ℚ z).aroots ℂ = p.aroots ℂ := by
      simp only [aroots_def, hmin, Polynomial.map_map]
      congr 2
    have hz_rat : IsIntegral ℚ z := hz_int.tower_top
    have hk_pos : 0 < k := by
      rw [← hp_deg, ← hp_monic.natDegree_map (algebraMap ℤ ℚ), ← hmin]
      exact minpoly.natDegree_pos hz_rat
    have hk_fin : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) = k := by
      rw [IntermediateField.adjoin.finrank hz_rat, hmin, hp_monic.natDegree_map, hp_deg]
    obtain ⟨K, hLK, hKd⟩ :=
      exists_extension_of_dvd (IntermediateField.adjoin ℚ {z}) k d hk_fin hk_pos hd hk_dvd
    refine ⟨hz_int, ⟨K, hLK (IntermediateField.mem_adjoin_simple_self ℚ z), hKd⟩, ?_⟩
    rw [haroots_eq]
    exact hp_roots

lemma Q_one_pow_mem {d : ℕ} {z : ℂ} (hz : z ∈ OMA.S_mo_209129.Q 1 d) (r : ℕ) (_hr : 1 ≤ r) :
    z ^ r ∈ OMA.S_mo_209129.Q 1 d := by
  rcases hz with ⟨hz_int, ⟨K, hzK, hKd⟩, hz_norm⟩
  refine ⟨hz_int.pow r, ⟨K, K.pow_mem hzK r, hKd⟩, ?_⟩
  intro w hw
  have hz_rat : IsIntegral ℚ z := hz_int.tower_top
  have hzr_rat : IsIntegral ℚ (z ^ r) := hz_rat.pow r
  have hw_root : aeval w (minpoly ℚ (z ^ r)) = 0 := (mem_aroots.mp hw).2
  let L₁ := IntermediateField.adjoin ℚ {z ^ r}
  let e₁ : AdjoinRoot (minpoly ℚ (z ^ r)) ≃ₐ[ℚ] L₁ :=
    IntermediateField.adjoinRootEquivAdjoin ℚ hzr_rat
  have hw_eval2 : eval₂ (algebraMap ℚ ℂ) w (minpoly ℚ (z ^ r)) = 0 := by
    simpa [Polynomial.aeval_def] using hw_root
  let φ₀ : AdjoinRoot (minpoly ℚ (z ^ r)) →+* ℂ :=
    AdjoinRoot.lift (algebraMap ℚ ℂ) w hw_eval2
  let φ : L₁ →+* ℂ := φ₀.comp e₁.symm.toRingHom
  have hφ_rat : φ.comp (algebraMap ℚ L₁) = algebraMap ℚ ℂ := by
    ext q
    change φ₀ (e₁.symm (algebraMap ℚ L₁ q)) = algebraMap ℚ ℂ q
    have h1 : e₁.symm (algebraMap ℚ L₁ q) = AdjoinRoot.of (minpoly ℚ (z ^ r)) q := by
      rw [e₁.symm.commutes q]
      rfl
    rw [h1]
    exact AdjoinRoot.lift_of hw_eval2
  have hφ_zr : φ ⟨z ^ r, IntermediateField.mem_adjoin_simple_self ℚ (z ^ r)⟩ = w := by
    have hroot : e₁ (AdjoinRoot.root (minpoly ℚ (z ^ r))) =
        ⟨z ^ r, IntermediateField.mem_adjoin_simple_self ℚ (z ^ r)⟩ :=
      IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ hzr_rat
    rw [← hroot]
    change φ₀ (e₁.symm (e₁ (AdjoinRoot.root (minpoly ℚ (z ^ r))))) = w
    rw [e₁.symm_apply_apply]
    exact AdjoinRoot.lift_root hw_eval2
  have hz_L₁ : IsIntegral (↥L₁) z := hz_rat.tower_top
  let q : (↥L₁)[X] := minpoly (↥L₁) z
  have hq_monic : q.Monic := minpoly.monic hz_L₁
  have hq_dvd : q ∣ (minpoly ℚ z).map (algebraMap ℚ (↥L₁)) := by
    refine minpoly.dvd (↥L₁) z ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact minpoly.aeval ℚ z
  let qC : ℂ[X] := q.map φ
  have hqC_monic : qC.Monic := hq_monic.map φ
  have hqC_deg : qC.degree ≠ 0 := by
    rw [degree_eq_natDegree hqC_monic.ne_zero, hq_monic.natDegree_map]
    exact_mod_cast (minpoly.natDegree_pos hz_L₁).ne'
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root qC hqC_deg
  have hu_eval : eval₂ φ u q = 0 := by
    simpa [qC, Polynomial.IsRoot, Polynomial.eval_map] using hu
  have hu_min : u ∈ (minpoly ℚ z).aroots ℂ := by
    rw [mem_aroots]
    refine ⟨minpoly.ne_zero hz_rat, ?_⟩
    rcases hq_dvd with ⟨s, hs⟩
    have hmap : ((minpoly ℚ z).map (algebraMap ℚ (↥L₁))).map φ = qC * s.map φ := by
      rw [hs, Polynomial.map_mul]
    rw [Polynomial.map_map, hφ_rat] at hmap
    have heval : ((minpoly ℚ z).map (algebraMap ℚ ℂ)).eval u = 0 := by
      rw [hmap, eval_mul, hu, zero_mul]
    simpa [Polynomial.aeval_def, Polynomial.eval_map] using heval
  have hnorm1 : ‖u‖ = 1 := by simpa using hz_norm u hu_min
  let ψ : AdjoinRoot q →+* ℂ := AdjoinRoot.lift φ u hu_eval
  let e : AdjoinRoot q ≃ₐ[↥L₁] ↥(IntermediateField.adjoin (↥L₁) {z}) :=
    IntermediateField.adjoinRootEquivAdjoin (↥L₁) hz_L₁
  let z_el : ↥(IntermediateField.adjoin (↥L₁) {z}) :=
    ⟨z, IntermediateField.mem_adjoin_simple_self (↥L₁) z⟩
  have hpow_z : z_el ^ r = algebraMap (↥L₁) _ ⟨z ^ r, IntermediateField.mem_adjoin_simple_self ℚ (z ^ r)⟩ := by
    ext; simp [z_el]
  have he_z : e (AdjoinRoot.root q) = z_el := by
    rw [IntermediateField.adjoinRootEquivAdjoin_apply_root]
    rfl
  have hu_pow : u ^ r = w := by
    have h1 : ψ (AdjoinRoot.root q ^ r) = u ^ r := by
      rw [map_pow, AdjoinRoot.lift_root hu_eval]
    have h2 : AdjoinRoot.root q ^ r = e.symm (z_el ^ r) := by
      rw [← he_z, ← map_pow, e.symm_apply_apply]
    have h3 : e.symm (algebraMap (↥L₁) _ ⟨z ^ r, IntermediateField.mem_adjoin_simple_self ℚ (z ^ r)⟩) =
        AdjoinRoot.of q ⟨z ^ r, IntermediateField.mem_adjoin_simple_self ℚ (z ^ r)⟩ := by
      rw [e.symm.commutes]; rfl
    rw [← h1, h2, hpow_z, h3, AdjoinRoot.lift_of hu_eval, hφ_zr]
  simpa using (by rw [← hu_pow, norm_pow, hnorm1, one_pow] : ‖w‖ = 1)

lemma Q_one_iff (d : ℕ) (hd : 0 < d) (z : ℂ) :
    z ∈ OMA.S_mo_209129.Q 1 d ↔ ∃ m : ℕ, 0 < m ∧ m.totient ∣ d ∧ IsPrimitiveRoot z m := by
  constructor
  · intro hz
    have hfin : (OMA.S_mo_209129.Q 1 d).Finite := by
      rw [Q_eq_enumerate 1 d one_pos hd]
      exact Finset.finite_toSet _
    let f : ℕ → OMA.S_mo_209129.Q 1 d := fun r => ⟨z ^ (r + 1), Q_one_pow_mem hz (r + 1) (by omega)⟩
    have : Finite (OMA.S_mo_209129.Q 1 d) := hfin.to_subtype
    obtain ⟨r₁, r₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hpow : z ^ (r₁ + 1) = z ^ (r₂ + 1) := congrArg Subtype.val heq
    have hz_ne : z ≠ 0 := by
      rcases hz with ⟨hz_int, -, hz_norm⟩
      have hz_root : z ∈ (minpoly ℚ z).aroots ℂ :=
        mem_aroots.mpr ⟨minpoly.ne_zero hz_int.tower_top, minpoly.aeval ℚ z⟩
      have h1 : ‖z‖ = 1 := by simpa using hz_norm z hz_root
      intro h0
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hfin_order : IsOfFinOrder z := by
      rw [isOfFinOrder_iff_pow_eq_one]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨r₂ - r₁, by omega, ?_⟩
        have hsplit : z ^ (r₂ + 1) = z ^ (r₁ + 1) * z ^ (r₂ - r₁) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit, ← mul_one (z ^ (r₁ + 1))] at hpow
        have hpow' : z ^ (r₁ + 1) * z ^ (r₂ - r₁) = z ^ (r₁ + 1) * 1 := by
          simpa using hpow.symm
        exact mul_left_cancel₀ (pow_ne_zero (r₁ + 1) hz_ne) hpow'
      · refine ⟨r₁ - r₂, by omega, ?_⟩
        have hsplit : z ^ (r₁ + 1) = z ^ (r₂ + 1) * z ^ (r₁ - r₂) := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit] at hpow
        have hpow' : z ^ (r₂ + 1) * z ^ (r₁ - r₂) = z ^ (r₂ + 1) * 1 := by
          simpa using hpow
        exact mul_left_cancel₀ (pow_ne_zero (r₂ + 1) hz_ne) hpow'
    let m : ℕ := orderOf z
    have hm_pos : 0 < m := orderOf_pos_iff.mpr hfin_order
    have hprim : IsPrimitiveRoot z m := IsPrimitiveRoot.orderOf z
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hmin : minpoly ℚ z = cyclotomic m ℚ :=
      (hprim.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm_pos)).symm
    rcases hz with ⟨hz_int, ⟨K, hzK, hKd⟩, -⟩
    have hz_rat : IsIntegral ℚ z := hz_int.tower_top
    have hL_le : IntermediateField.adjoin ℚ {z} ≤ K :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hzK)
    have hmtot_dvd : m.totient ∣ d := by
      have hfin_L : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) = m.totient := by
        rw [IntermediateField.adjoin.finrank hz_rat, hmin, Polynomial.natDegree_cyclotomic]
      rw [← hfin_L, ← hKd]
      exact IntermediateField.finrank_dvd_of_le_right hL_le
    exact ⟨m, hm_pos, hmtot_dvd, hprim⟩
  · rintro ⟨m, hm_pos, hm_dvd, hprim⟩
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hz_int : IsIntegral ℤ z := by
      refine ⟨X ^ m - 1, monic_X_pow_sub_C 1 hm_pos.ne', ?_⟩
      simp [hprim.pow_eq_one]
    have hmin : minpoly ℚ z = cyclotomic m ℚ :=
      (hprim.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hm_pos)).symm
    have hz_rat : IsIntegral ℚ z := hz_int.tower_top
    have hmtot_pos : 0 < m.totient := Nat.totient_pos.mpr hm_pos
    have hfin_L : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) = m.totient := by
      rw [IntermediateField.adjoin.finrank hz_rat, hmin, Polynomial.natDegree_cyclotomic]
    obtain ⟨K, hLK, hKd⟩ :=
      exists_extension_of_dvd (IntermediateField.adjoin ℚ {z}) m.totient d hfin_L hmtot_pos hd hm_dvd
    refine ⟨hz_int, ⟨K, hLK (IntermediateField.mem_adjoin_simple_self ℚ z), hKd⟩, ?_⟩
    intro w hw
    rw [hmin, mem_aroots] at hw
    have hdvd : cyclotomic m ℚ ∣ X ^ m - 1 := Polynomial.cyclotomic.dvd_X_pow_sub_one m ℚ
    have hroot_pow : aeval w (X ^ m - 1 : ℚ[X]) = 0 := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq, map_mul, hw.2, zero_mul]
    have hw_pow : w ^ m = 1 := by
      simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at hroot_pow
      exact hroot_pow
    have hnorm_pow : ‖w‖ ^ m = 1 := by
      rw [← norm_pow, hw_pow, norm_one]
    simpa using (pow_eq_one_iff_of_nonneg (norm_nonneg w) hm_pos.ne').mp hnorm_pow

lemma Q_two_iff (n : ℕ) (hn : 0 < n) (z : ℂ) :
    z ∈ OMA.S_mo_209129.Q n 2 ↔
      ∃ t : ℤ, |t| ≤ 2 * (n : ℤ) ∧ z ^ 2 - (t : ℂ) * z + (n : ℂ) ^ 2 = 0 := by
  constructor
  · rintro ⟨hz_int, ⟨K, hzK, hK2⟩, hz_norm⟩
    have hz_rat : IsIntegral ℚ z := hz_int.tower_top
    have hL_le : IntermediateField.adjoin ℚ {z} ≤ K :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hzK)
    have hk_dvd : (minpoly ℚ z).natDegree ∣ 2 := by
      rw [← IntermediateField.adjoin.finrank hz_rat, ← hK2]
      exact IntermediateField.finrank_dvd_of_le_right hL_le
    have hk_pos : 0 < (minpoly ℚ z).natDegree := minpoly.natDegree_pos hz_rat
    have hz_root : z ∈ (minpoly ℚ z).aroots ℂ :=
      mem_aroots.mpr ⟨minpoly.ne_zero hz_rat, minpoly.aeval ℚ z⟩
    have hzn : ‖z‖ = (n : ℝ) := hz_norm z hz_root
    let p : ℤ[X] := minpoly ℤ z
    have hp_monic : p.Monic := minpoly.monic hz_int
    have hp_map : p.map (algebraMap ℤ ℚ) = minpoly ℚ z :=
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz_int).symm
    have hp_deg : p.natDegree = (minpoly ℚ z).natDegree := by
      rw [← hp_map, hp_monic.natDegree_map]
    have hp_eval : aeval z p = 0 := minpoly.aeval ℤ z
    have hk_cases : p.natDegree = 1 ∨ p.natDegree = 2 := by
      have hle : p.natDegree ≤ 2 := hp_deg ▸ Nat.le_of_dvd (by norm_num) hk_dvd
      omega
    rcases hk_cases with h1 | h2
    · have hp_eq : p = X + C (p.coeff 0) := by
        ext i
        rcases lt_trichotomy i 1 with hi0 | rfl | hi1
        · have : i = 0 := by omega
          subst this; simp
        · have hc1 : p.coeff 1 = 1 := by rw [← h1]; exact hp_monic.leadingCoeff
          rw [hc1]
          simp only [coeff_add, coeff_X, coeff_C]
          norm_num
        · have hlt : p.natDegree < i := by omega
          rw [coeff_eq_zero_of_natDegree_lt hlt]
          simp only [coeff_add, coeff_X, coeff_C]
          split_ifs <;> omega
      rw [hp_eq] at hp_eval
      simp only [map_add, aeval_X, aeval_C] at hp_eval
      change z + ((p.coeff 0 : ℤ) : ℂ) = 0 at hp_eval
      set z₀ : ℤ := -p.coeff 0
      have hz_eq : z = (z₀ : ℂ) := by
        change z = ((-p.coeff 0 : ℤ) : ℂ)
        push_cast
        linear_combination hp_eval
      have hz₀_abs : |z₀| = (n : ℤ) := by
        have hreal : |(z₀ : ℝ)| = (n : ℝ) := by
          simpa [hz_eq, Complex.norm_intCast] using hzn
        exact_mod_cast hreal
      rcases abs_eq (Nat.cast_nonneg n : (0 : ℤ) ≤ n) |>.mp hz₀_abs with hpos | hneg
      · refine ⟨2 * (n : ℤ), by rw [abs_of_nonneg (by omega)], ?_⟩
        rw [hz_eq, hpos]
        push_cast; ring
      · refine ⟨-2 * (n : ℤ),
          by rw [show (-2 * (n : ℤ)) = -(2 * (n : ℤ)) by ring, abs_neg, abs_of_nonneg (by omega)],
          ?_⟩
        rw [hz_eq, hneg]
        push_cast; ring
    · have hp_eq : p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
        ext i
        rcases lt_trichotomy i 2 with hi2 | rfl | hi2
        · interval_cases i
          · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
            norm_num
          · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
            norm_num
        · have hc2 : p.coeff 2 = 1 := by rw [← h2]; exact hp_monic.leadingCoeff
          rw [hc2]
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
          norm_num
        · have hlt : p.natDegree < i := by omega
          rw [coeff_eq_zero_of_natDegree_lt hlt]
          simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
          split_ifs <;> omega
      have hz_eval2 : z ^ 2 + (p.coeff 1 : ℂ) * z + (p.coeff 0 : ℂ) = 0 := by
        rw [hp_eq] at hp_eval
        simp only [map_add, map_mul, map_pow, aeval_X, aeval_C] at hp_eval
        change z ^ 2 + ((p.coeff 1 : ℤ) : ℂ) * z + ((p.coeff 0 : ℤ) : ℂ) = 0 at hp_eval
        exact hp_eval
      have him_ne : z.im ≠ 0 := by
        intro him0
        have hz_real : z = (z.re : ℂ) := Complex.ext rfl him0
        have hre_abs : |z.re| = (n : ℝ) := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hz_real, hzn]
        have hz_rat_val : z = (n : ℂ) ∨ z = -(n : ℂ) := by
          rcases abs_eq (Nat.cast_nonneg n : (0 : ℝ) ≤ n) |>.mp hre_abs with h | h
          · left; rw [hz_real, h]; simp
          · right; rw [hz_real, h]; simp
        have hdeg_le : (minpoly ℚ z).natDegree ≤ 1 := by
          rcases hz_rat_val with rfl | rfl
          · have hmin1 : minpoly ℚ (n : ℂ) = X - C (n : ℚ) := by
              refine (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C _) ?_ (monic_X_sub_C _)).symm
              simp
            rw [hmin1, natDegree_X_sub_C]
          · have hmin2 : minpoly ℚ (-(n : ℂ)) = X + C (n : ℚ) := by
              refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ ?_).symm
              · simpa [sub_neg_eq_add] using irreducible_X_sub_C (-(n : ℚ))
              · simp
              · simpa [sub_neg_eq_add] using monic_X_sub_C (-(n : ℚ))
            rw [hmin2]
            simpa [sub_neg_eq_add] using (natDegree_X_sub_C (-(n : ℚ))).le
        omega
      let zs : ℂ := star z
      have hzs_ne : zs ≠ z := by
        intro heq
        have := congrArg Complex.im heq
        simp only [zs, Complex.star_def, Complex.conj_im] at this
        exact him_ne (by linarith)
      have hzs_eval2 : zs ^ 2 + (p.coeff 1 : ℂ) * zs + (p.coeff 0 : ℂ) = 0 := by
        have hstar : star (z ^ 2 + (p.coeff 1 : ℂ) * z + (p.coeff 0 : ℂ)) = star (0 : ℂ) :=
          congrArg star hz_eval2
        simp only [star_add, star_mul, star_pow, Complex.star_def, map_intCast, star_zero] at hstar
        change zs ^ 2 + zs * (p.coeff 1 : ℂ) + (p.coeff 0 : ℂ) = 0 at hstar
        linear_combination hstar
      have hsum : z + zs = -(p.coeff 1 : ℂ) := by
        have hdiff : (z - zs) * (z + zs + (p.coeff 1 : ℂ)) = 0 := by
          linear_combination hz_eval2 - hzs_eval2
        rcases mul_eq_zero.mp hdiff with h0 | h0
        · exact absurd (sub_eq_zero.mp h0).symm hzs_ne
        · linear_combination h0
      have hprod : z * zs = (p.coeff 0 : ℂ) := by
        linear_combination -hz_eval2 + z * hsum
      have hc_eq : (p.coeff 0 : ℂ) = (n : ℂ) ^ 2 := by
        rw [← hprod]
        have hnsq : z * zs = (Complex.normSq z : ℂ) := by
          simp [zs, Complex.mul_conj]
        rw [hnsq, Complex.normSq_eq_norm_sq, hzn]
        push_cast; rfl
      refine ⟨-p.coeff 1, ?_, ?_⟩
      · have ht_real : (p.coeff 1 : ℝ) = -(2 * z.re) := by
          have hre := congrArg Complex.re hsum
          simp only [Complex.add_re, zs, Complex.star_def, Complex.conj_re, Complex.neg_re,
            Complex.intCast_re] at hre
          linarith
        have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        have hreal_abs : |((-p.coeff 1 : ℤ) : ℝ)| ≤ (2 * (n : ℤ) : ℝ) := by
          push_cast
          rw [abs_neg, ht_real, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [hre_le, hzn]
        exact_mod_cast hreal_abs
      · push_cast
        linear_combination hz_eval2 - hc_eq
  · rintro ⟨t, ht_abs, hz_eq⟩
    let p : ℤ[X] := X ^ 2 - C t * X + C ((n : ℤ) ^ 2)
    have hp_deg_le : p.natDegree ≤ 2 := by
      refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    have hp_coeff2 : p.coeff 2 = 1 := by
      simp only [p, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    have hp_monic : p.Monic :=
      monic_of_natDegree_le_of_coeff_eq_one 2 hp_deg_le hp_coeff2
    have hz_eval : aeval z p = 0 := by
      simpa [p, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, eq_intCast] using hz_eq
    have hz_int : IsIntegral ℤ z := ⟨p, hp_monic, hz_eval⟩
    have hz_rat : IsIntegral ℚ z := hz_int.tower_top
    by_cases ht_eq : |t| = 2 * (n : ℤ)
    · have hz_val : z = (n : ℂ) ∨ z = -(n : ℂ) := by
        rcases abs_eq (by positivity : (0 : ℤ) ≤ 2 * n) |>.mp ht_eq with hpos | hneg
        · left
          have hsq : (z - (n : ℂ)) ^ 2 = 0 := by
            rw [hpos] at hz_eq
            push_cast at hz_eq
            linear_combination hz_eq
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        · right
          have hsq : (z + (n : ℂ)) ^ 2 = 0 := by
            rw [hneg] at hz_eq
            push_cast at hz_eq
            linear_combination hz_eq
          exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq)
      have hmin : minpoly ℚ z = X - C (if z = (n : ℂ) then (n : ℚ) else -(n : ℚ)) := by
        rcases hz_val with rfl | rfl
        · rw [if_pos rfl]
          refine (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C _) (by simp)
            (monic_X_sub_C _)).symm
        · have hne : -(n : ℂ) ≠ (n : ℂ) := by
            intro h
            have : (n : ℂ) = 0 := by linear_combination -h / 2
            have : n = 0 := by exact_mod_cast this
            omega
          rw [if_neg hne]
          refine (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C _) (by simp)
            (monic_X_sub_C _)).symm
      have hfin_L : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) = 1 := by
        rw [IntermediateField.adjoin.finrank hz_rat, hmin, natDegree_X_sub_C]
      obtain ⟨K, hLK, hKd⟩ :=
        exists_extension_of_dvd (IntermediateField.adjoin ℚ {z}) 1 2 hfin_L one_pos (by norm_num)
          (one_dvd 2)
      refine ⟨hz_int, ⟨K, hLK (IntermediateField.mem_adjoin_simple_self ℚ z), hKd⟩, ?_⟩
      intro w hw
      rw [hmin, mem_aroots] at hw
      split_ifs at hw with hzn_if
      · have hweq : w = (n : ℂ) := by
          simpa [map_sub, aeval_X, aeval_C, sub_eq_zero] using hw.2
        simp [hweq]
      · have hweq : w = -(n : ℂ) := by
          have hw' : w + (n : ℂ) = 0 := by simpa [map_sub, aeval_X, aeval_C] using hw.2
          linear_combination hw'
        simp [hweq]
    · have ht_lt : |t| < 2 * (n : ℤ) := lt_of_le_of_ne ht_abs ht_eq
      have hdisc_neg : t ^ 2 < 4 * (n : ℤ) ^ 2 := by
        nlinarith [abs_lt.mp ht_lt]
      have hno_real_root : ∀ x : ℝ, x ^ 2 - (t : ℝ) * x + (n : ℝ) ^ 2 ≠ 0 := by
        intro x hx
        have hdisc_real : (t : ℝ) ^ 2 < 4 * (n : ℝ) ^ 2 := by exact_mod_cast hdisc_neg
        nlinarith [sq_nonneg (2 * x - (t : ℝ))]
      let pQ : ℚ[X] := p.map (algebraMap ℤ ℚ)
      have hpQ_monic : pQ.Monic := hp_monic.map _
      have hp_deg : p.natDegree = 2 := by
        apply le_antisymm hp_deg_le
        apply le_natDegree_of_ne_zero
        rw [hp_coeff2]; exact one_ne_zero
      have hpQ_deg : pQ.natDegree = 2 := by
        rw [hp_monic.natDegree_map, hp_deg]
      have hpQ_roots : pQ.roots = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro q hq
        have hq' : pQ.eval q = 0 := (mem_roots hpQ_monic.ne_zero).mp hq
        have hq_real : ((pQ.eval q : ℚ) : ℝ) = (q : ℝ) ^ 2 - (t : ℝ) * (q : ℝ) + (n : ℝ) ^ 2 := by
          rw [show pQ.eval q = q ^ 2 - (t : ℚ) * q + (n : ℚ) ^ 2 by simp [pQ, p]]
          push_cast
          ring
        have hreal : (q : ℝ) ^ 2 - (t : ℝ) * (q : ℝ) + (n : ℝ) ^ 2 = 0 := by
          rw [← hq_real, hq', Rat.cast_zero]
        exact hno_real_root (q : ℝ) hreal
      have hpQ_irred : Irreducible pQ :=
        (irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr hpQ_roots
      have hmin : minpoly ℚ z = pQ := by
        refine (minpoly.eq_of_irreducible_of_monic hpQ_irred ?_ hpQ_monic).symm
        simpa [pQ, p, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] using hz_eq
      have hK2 : Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) = 2 := by
        rw [IntermediateField.adjoin.finrank hz_rat, hmin, hpQ_deg]
      refine ⟨hz_int, ⟨IntermediateField.adjoin ℚ {z},
        IntermediateField.mem_adjoin_simple_self ℚ z, hK2⟩, ?_⟩
      intro w hw
      rw [hmin, mem_aroots] at hw
      have hw_eq : w ^ 2 - (t : ℂ) * w + (n : ℂ) ^ 2 = 0 := by
        simpa [pQ, p, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] using hw.2
      have hw_im : w.im ≠ 0 := by
        intro him0
        have hw_real : w = (w.re : ℂ) := Complex.ext rfl him0
        rw [hw_real] at hw_eq
        have hre : w.re ^ 2 - (t : ℝ) * w.re + (n : ℝ) ^ 2 = 0 := by
          exact_mod_cast hw_eq
        exact hno_real_root w.re hre
      let ws : ℂ := star w
      have hws_ne : ws ≠ w := by
        intro heq
        have := congrArg Complex.im heq
        simp only [ws, Complex.star_def, Complex.conj_im] at this
        exact hw_im (by linarith)
      have hws_eq : ws ^ 2 - (t : ℂ) * ws + (n : ℂ) ^ 2 = 0 := by
        have hstar := congrArg star hw_eq
        simp only [star_add, star_sub, star_mul, star_pow, Complex.star_def, map_intCast,
          map_natCast, star_zero] at hstar
        change ws ^ 2 - ws * (t : ℂ) + (n : ℂ) ^ 2 = 0 at hstar
        linear_combination hstar
      have hsum : w + ws = (t : ℂ) := by
        have hdiff : (w - ws) * (w + ws - (t : ℂ)) = 0 := by
          linear_combination hw_eq - hws_eq
        rcases mul_eq_zero.mp hdiff with h0 | h0
        · exact absurd (sub_eq_zero.mp h0).symm hws_ne
        · linear_combination h0
      have hprod : w * ws = (n : ℂ) ^ 2 := by
        linear_combination -hw_eq + w * hsum
      have hnormSq : Complex.normSq w = (n : ℝ) ^ 2 := by
        have h1 : (Complex.normSq w : ℂ) = w * ws := by
          simp [ws, Complex.mul_conj]
        rw [hprod] at h1
        exact_mod_cast h1
      rw [Complex.normSq_eq_norm_sq] at hnormSq
      exact (sq_eq_sq₀ (norm_nonneg w) (Nat.cast_nonneg n)).mp hnormSq

end OMA.Mo209129

theorem OMA.solution : type_of% @OMA.S_mo_209129.main :=
  ⟨OMA.Mo209129.Q_eq_enumerate, OMA.Mo209129.Q_one_iff, OMA.Mo209129.Q_two_iff⟩
