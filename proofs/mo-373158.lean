import OMAStatements.S_mo_373158

section Helpers

private lemma int_isJacobsonRing : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_sInf_maximal]
  intro I hI
  by_cases hI0 : I = ⊥
  · rw [hI0]
    refine ⟨{J : Ideal ℤ | J.IsMaximal}, fun _ h => Or.inl h, Eq.symm (le_antisymm ?_ bot_le)⟩
    intro x hx
    rw [Ideal.mem_sInf] at hx
    by_contra hx0
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    let M : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    have hM_prime : M.IsPrime := (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
    have hM_ne_bot : M ≠ ⊥ := by
      intro hbot
      have hmem : (p : ℤ) ∈ M := Ideal.subset_span (Set.mem_singleton _)
      rw [hbot, Ideal.mem_bot] at hmem
      exact hp_int.ne_zero hmem
    have hM_max : M.IsMaximal := hM_prime.isMaximal hM_ne_bot
    have hxM : x ∈ M := hx hM_max
    rw [Ideal.mem_span_singleton] at hxM
    have hdvd : p ∣ x.natAbs := Int.natCast_dvd.mp hxM
    have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
    have hle : p ≤ x.natAbs := Nat.le_of_dvd hpos hdvd
    omega
  · exact ⟨{I}, fun J hJ => Or.inl (by subst hJ; exact hI.isMaximal hI0), by simp⟩

private lemma finiteType_of_units_fg (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    (hfg : Group.FG Kˣ) : Algebra.FiniteType R K := by
  classical
  have hmfg : Monoid.FG Kˣ := Monoid.fg_of_group_fg
  obtain ⟨S, hS⟩ := hmfg
  refine ⟨⟨S.image Units.val, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · subst hx
    exact zero_mem _
  · have hmem : ∀ v : Kˣ, v ∈ Submonoid.closure (S : Set Kˣ) →
        (v : K) ∈ Algebra.adjoin R ((S.image Units.val : Finset K) : Set K) := by
      intro v hv
      induction hv using Submonoid.closure_induction with
      | mem y hy =>
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      | one =>
        exact one_mem _
      | mul a b _ _ iha ihb =>
        rw [Units.val_mul]
        exact mul_mem iha ihb
    have hu : Units.mk0 x hx ∈ Submonoid.closure (S : Set Kˣ) := by
      rw [hS]
      trivial
    simpa using hmem (Units.mk0 x hx) hu

private lemma not_module_finite_int_rat : ¬ Module.Finite ℤ ℚ := by
  intro hfin
  obtain ⟨T, hT⟩ := hfin.fg_top
  let D : ℕ := ∏ t ∈ T, t.den
  have hD_pos : 0 < D := Finset.prod_pos fun t _ => t.pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let q : ℚ := (1 : ℚ) / (2 * (D : ℚ))
  have hq : q ∈ Submodule.span ℤ (T : Set ℚ) := by
    rw [hT]
    trivial
  rw [Submodule.mem_span_finset] at hq
  rcases hq with ⟨c, -, hceq⟩
  have hhalf : (1 : ℚ) / 2 = ∑ t ∈ T, (c t : ℚ) * ((D : ℚ) * t) := by
    calc
      (1 : ℚ) / 2 = (D : ℚ) * q := by
        dsimp [q]
        field_simp [hD_ne]
      _ = (D : ℚ) * ∑ t ∈ T, c t • t := by rw [hceq]
      _ = ∑ t ∈ T, (c t : ℚ) * ((D : ℚ) * t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [zsmul_eq_mul]
        ring
  have hint_prod : ∀ t ∈ T, ∃ m : ℤ, (m : ℚ) = (D : ℚ) * t := by
    intro t ht
    have hdvd : t.den ∣ D := Finset.dvd_prod_of_mem _ ht
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨t.num * (k : ℤ), ?_⟩
    have hqt : t = (t.num : ℚ) / (t.den : ℚ) := (Rat.num_div_den t).symm
    have ht_ne : (t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.pos.ne'
    conv_rhs => rw [hqt]
    rw [hk]
    push_cast
    field_simp [ht_ne]
  choose m hm using fun t : {t // t ∈ T} => hint_prod t.1 t.2
  let M : ℤ := ∑ t ∈ T.attach, c t.1 * m t
  have hM : (M : ℚ) = (1 : ℚ) / 2 := by
    rw [hhalf]
    dsimp [M]
    push_cast
    rw [← Finset.sum_attach (s := T) (f := fun t => (c t : ℚ) * ((D : ℚ) * t))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [hm t]
  have h2M : (2 * M : ℤ) = 1 := by
    have : ((2 * M : ℤ) : ℚ) = (1 : ℚ) := by
      push_cast
      rw [hM]
      ring
    exact_mod_cast this
  omega

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_373158.main := by
  intro K _ hfg
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · exfalso
    haveI : CharZero K := CharP.charP_to_charZero K
    haveI : IsJacobsonRing ℤ := int_isJacobsonRing
    haveI : Algebra.FiniteType ℤ K := finiteType_of_units_fg ℤ K hfg
    haveI : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
    haveI : IsNoetherian ℤ K := isNoetherian_of_isNoetherianRing_of_finite ℤ K
    let f : ℚ →ₗ[ℤ] K := Algebra.linearMap ℚ K
    have hf_inj : Function.Injective f := RingHom.injective (algebraMap ℚ K)
    have hrange_fg : (LinearMap.range f).FG := IsNoetherian.noetherian _
    have hrat_fin : Module.Finite ℤ ℚ := by
      have e : ℚ ≃ₗ[ℤ] LinearMap.range f := LinearEquiv.ofInjective f hf_inj
      exact Module.Finite.equiv e.symm
    exact not_module_finite_int_rat hrat_fin
  · have hp_prime : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp_pos.ne'
    haveI : Fact p.Prime := ⟨hp_prime⟩
    letI : Algebra (ZMod p) K := ZMod.algebra K p
    haveI : Algebra.FiniteType (ZMod p) K := finiteType_of_units_fg (ZMod p) K hfg
    haveI : Module.Finite (ZMod p) K := finite_of_finite_type_of_isJacobsonRing (ZMod p) K
    exact Module.finite_of_finite (R := ZMod p)
