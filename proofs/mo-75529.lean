import OMAStatements.S_mo_75529

open scoped TensorProduct

namespace OMA.S_mo_75529

section Helpers

private lemma length_local_algebra_aux {A U : Type*} [CommRing A] [CommRing U] [Algebra A U]
    [IsLocalRing U] :
    ∀ (n : ℕ) (M : Type*) [AddCommGroup M] [Module U M] [Module A M] [IsScalarTower A U M]
      [IsArtinian U M] [IsNoetherian U M],
      Module.length U M = n →
      Module.length A M = (n : ℕ∞) * Module.length A (IsLocalRing.ResidueField U) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ _ _ hM
    have h_sub : Subsingleton M := Module.length_eq_zero_iff.mp (by simpa using hM)
    simp [Module.length_eq_zero]
  | succ n ih_rec =>
    intro M _ _ _ _ _ _ hM
    have hM_pos : 0 < Module.length U M := by rw [hM]; exact Nat.cast_pos.mpr (Nat.succ_pos n)
    have hM_nontriv : Nontrivial M := Module.length_pos_iff.mp hM_pos
    have h_art : IsArtinian U M := inferInstance
    obtain ⟨N, hN_ne, hN_min⟩ :=
      WellFounded.has_min ((isArtinian_iff U M).mp h_art) {N : Submodule U M | N ≠ ⊥} ⟨⊤, top_ne_bot⟩
    have hN_atom : IsAtom N := ⟨hN_ne, fun N' hlt => by
      by_contra hne
      exact hN_min N' hne hlt⟩
    have hN_simple : IsSimpleModule U N := isSimpleModule_iff_isAtom.mpr hN_atom
    obtain ⟨I, hI_max, ⟨eU⟩⟩ := isSimpleModule_iff_quot_maximal.mp hN_simple
    have hI_eq : I = IsLocalRing.maximalIdeal U := IsLocalRing.eq_maximalIdeal hI_max
    let eRes : (U ⧸ I) ≃ₗ[U] IsLocalRing.ResidueField U :=
      Submodule.quotEquivOfEq I (IsLocalRing.maximalIdeal U) hI_eq
    let eN : N ≃ₗ[U] IsLocalRing.ResidueField U := eU.trans eRes
    let N_A : Submodule A M := N.restrictScalars A
    let eNA_res : N_A ≃ₗ[A] IsLocalRing.ResidueField U :=
      { toFun := fun x => eN ⟨x.1, x.2⟩
        invFun := fun y => ⟨(eN.symm y).1, (eN.symm y).2⟩
        left_inv := fun x => Subtype.ext (congrArg Subtype.val (eN.left_inv ⟨x.1, x.2⟩))
        right_inv := fun y => eN.right_inv y
        map_add' := fun x y => eN.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
        map_smul' := fun a x => by
          have h1 : (⟨a • x.1, (N_A.smul_mem a x.2)⟩ : N) =
              (algebraMap A U a) • (⟨x.1, x.2⟩ : N) :=
            Subtype.ext (algebraMap_smul U a x.1).symm
          change eN ⟨a • x.1, _⟩ = a • eN ⟨x.1, x.2⟩
          rw [h1, eN.map_smul, algebraMap_smul] }
    have h_len_NA : Module.length A N_A = Module.length A (IsLocalRing.ResidueField U) :=
      eNA_res.length_eq
    have h_len_U_exact :
        Module.length U M = Module.length U N + Module.length U (M ⧸ N) :=
      Module.length_eq_add_of_exact N.subtype N.mkQ N.injective_subtype N.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N)
    have h_len_U_N : Module.length U N = 1 := Module.length_eq_one U N
    have h_len_U_quot : Module.length U (M ⧸ N) = n := by
      rw [hM, h_len_U_N, Nat.cast_add, Nat.cast_one, add_comm (1 : ℕ∞)] at h_len_U_exact
      exact WithTop.add_right_cancel (by decide : (1 : ℕ∞) ≠ ⊤) h_len_U_exact.symm
    have ih := ih_rec (M ⧸ N) h_len_U_quot
    have h_ker_eq : N_A = LinearMap.ker (N.mkQ.restrictScalars A) := by
      ext x
      simp [N_A]
    let eQ : (M ⧸ N_A) ≃ₗ[A] (M ⧸ N) :=
      (Submodule.quotEquivOfEq N_A (LinearMap.ker (N.mkQ.restrictScalars A)) h_ker_eq).trans
        (LinearMap.quotKerEquivOfSurjective (N.mkQ.restrictScalars A) N.mkQ_surjective)
    have h_len_Q : Module.length A (M ⧸ N_A) = Module.length A (M ⧸ N) := eQ.length_eq
    have h_len_A_exact :
        Module.length A M = Module.length A N_A + Module.length A (M ⧸ N_A) :=
      Module.length_eq_add_of_exact N_A.subtype N_A.mkQ N_A.injective_subtype N_A.mkQ_surjective
        (LinearMap.exact_subtype_mkQ N_A)
    rw [h_len_A_exact, h_len_NA, h_len_Q, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm]

private lemma length_local_algebra_eq_mul {A U : Type*} [CommRing A] [CommRing U] [Algebra A U]
    [IsLocalRing U] [IsArtinianRing U] :
    Module.length A U = Module.length U U * Module.length A (IsLocalRing.ResidueField U) := by
  have : IsNoetherian U U := inferInstance
  have h_ne_top : Module.length U U ≠ ⊤ := Module.length_ne_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h_ne_top
  rw [← hn]
  exact length_local_algebra_aux n U hn.symm

private lemma length_baseChange_artinian {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsArtinianRing A] (n : ℕ) (eBA : B ≃ₗ[A] (Fin n → A)) :
    (n : ℕ∞) * Module.length A A =
      ∑ᶠ q : PrimeSpectrum B,
        let U := Localization.AtPrime q.asIdeal
        Module.length U U * residueDegree A U := by
  have h_lhs : Module.length A B = (n : ℕ∞) * Module.length A A := by
    rw [eBA.length_eq, Module.length_pi_of_fintype]
    simp
  have : Module.Finite A B := Module.Finite.of_surjective eBA.symm.toLinearMap eBA.symm.surjective
  have : IsArtinian A B := isArtinian_of_tower A (M := B) inferInstance
  have : IsArtinianRing B := isArtinian_of_tower A (M := B) inferInstance
  have : Finite (PrimeSpectrum B) := inferInstance
  let _ : Fintype (PrimeSpectrum B) := Fintype.ofFinite _
  let toPi : B →ₗ[A] Π q : PrimeSpectrum B, Localization.AtPrime q.asIdeal :=
    { toFun := fun b q => algebraMap B (Localization.AtPrime q.asIdeal) b
      map_add' := fun x y => funext fun q => map_add _ x y
      map_smul' := fun a b => funext fun q => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, Pi.mul_apply]
        rfl }
  let ePi : B ≃ₗ[A] Π q : PrimeSpectrum B, Localization.AtPrime q.asIdeal :=
    LinearEquiv.ofBijective toPi PrimeSpectrum.toPiLocalization_bijective
  have h_rhs_len : Module.length A B =
      ∑ q : PrimeSpectrum B, Module.length A (Localization.AtPrime q.asIdeal) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype]
  rw [← h_lhs, h_rhs_len, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun q _ => length_local_algebra_eq_mul

end Helpers

end OMA.S_mo_75529

theorem OMA.solution : type_of% @OMA.S_mo_75529.main := by
  intro R S T _ _ _ _ _ _ _ _ _ _ p hp A B
  let K := FractionRing R
  have h_not_mem : ∀ r : R, r ≠ 0 → algebraMap R T r ∉ p.asIdeal := by
    intro r hr hmem
    have : IsNoetherianRing A := IsLocalization.isNoetherianRing p.asIdeal.primeCompl A inferInstance
    have : Subsingleton (PrimeSpectrum A) :=
      IsLocalization.subsingleton_primeSpectrum_of_mem_minimalPrimes p.asIdeal hp A
    have : Ring.KrullDimLE 0 A := Ring.KrullDimLE.mk₀ fun I hI => by
      have h_eq : (⟨I, hI⟩ : PrimeSpectrum A) = ⟨IsLocalRing.maximalIdeal A, inferInstance⟩ :=
        Subsingleton.elim _ _
      have hI_eq : I = IsLocalRing.maximalIdeal A := congrArg PrimeSpectrum.asIdeal h_eq
      rw [hI_eq]
      exact IsLocalRing.maximalIdeal.isMaximal A
    have h_nil : algebraMap R A r ∈ nilradical A := by
      rw [Ring.KrullDimLE.nilradical_eq_maximalIdeal]
      change algebraMap T A (algebraMap R T r) ∈ IsLocalRing.maximalIdeal A
      rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff A p.asIdeal]
    obtain ⟨k, hk⟩ := h_nil
    rw [← map_pow] at hk
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl A _).mp hk
    have h_inj_r : Function.Injective (fun x : R => r * x) := mul_right_injective₀ hr
    let f_r : R →ₗ[R] R := LinearMap.lsmul R R r
    have hf_r_inj : Function.Injective f_r := h_inj_r
    have hf_T_inj : Function.Injective (LinearMap.lTensor T f_r) :=
      Module.Flat.lTensor_preserves_injective_linearMap f_r hf_r_inj
    have h_mul_inj : Function.Injective (fun t : T => algebraMap R T r * t) := by
      let eT := TensorProduct.rid R T
      have h_eq : (fun t : T => algebraMap R T r * t) =
          fun t => eT (LinearMap.lTensor T f_r (eT.symm t)) := by
        ext t
        simp [eT, f_r, Algebra.smul_def, mul_comm]
      rw [h_eq]
      exact eT.injective.comp (hf_T_inj.comp eT.symm.injective)
    have h_pow_inj : Function.Injective (fun t : T => (algebraMap R T r) ^ k * t) := by
      have h_it : ∀ (m : ℕ) (t : T), (algebraMap R T r) ^ m * t = (fun t => algebraMap R T r * t)^[m] t := by
        intro m
        induction m with
        | zero => intro t; simp
        | succ m hm =>
          intro t
          simp only [Function.iterate_succ_apply', pow_succ']
          rw [← hm]
          ring
      have h_fun : (fun t : T => (algebraMap R T r) ^ k * t) = (fun t => algebraMap R T r * t)^[k] :=
        funext (h_it k)
      rw [h_fun]
      exact h_mul_inj.iterate k
    have hs0 : (s : T) = 0 := h_pow_inj (by simpa [mul_comm] using hs)
    exact s.2 (by rw [hs0]; exact p.asIdeal.zero_mem)
  have h_units : ∀ r : nonZeroDivisors R, IsUnit (algebraMap R A r) := by
    intro r
    have hr0 : (r : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp r.2
    have h_not_p : algebraMap R T (r : R) ∈ p.asIdeal.primeCompl := h_not_mem (r : R) hr0
    change IsUnit (algebraMap T A (algebraMap R T (r : R)))
    exact IsLocalization.map_units A ⟨algebraMap R T (r : R), h_not_p⟩
  let eHom : K →+* A := IsLocalization.lift h_units
  let e : K →ₐ[R] A :=
    { toRingHom := eHom
      commutes' := fun r => by simp [eHom, IsLocalization.lift_eq] }
  refine ⟨⟨e, ?_⟩, ?_⟩
  · let _ : Algebra K A := e.toRingHom.toAlgebra
    have : IsScalarTower R K A := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
    exact ⟨(Algebra.TensorProduct.cancelBaseChange R T A A S).trans
      (Algebra.TensorProduct.cancelBaseChange R K A A S).symm⟩
  · let _ : Algebra K A := e.toRingHom.toAlgebra
    have : IsScalarTower R K A := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
    let L := K ⊗[R] S
    let eBL : B ≃ₐ[A] A ⊗[K] L := (Algebra.TensorProduct.cancelBaseChange R K A A S).symm
    let b := Module.finBasis K L
    let n : ℕ := Module.finrank K L
    let eAL : (A ⊗[K] L) ≃ₗ[A] (Fin n → A) := (b.baseChange A).equivFun
    let eBA : B ≃ₗ[A] (Fin n → A) := eBL.toLinearEquiv.trans eAL
    have : IsNoetherianRing A := IsLocalization.isNoetherianRing p.asIdeal.primeCompl A inferInstance
    have : Subsingleton (PrimeSpectrum A) :=
      IsLocalization.subsingleton_primeSpectrum_of_mem_minimalPrimes p.asIdeal hp A
    have : Ring.KrullDimLE 0 A := Ring.KrullDimLE.mk₀ fun I hI => by
      have h_eq : (⟨I, hI⟩ : PrimeSpectrum A) = ⟨IsLocalRing.maximalIdeal A, inferInstance⟩ :=
        Subsingleton.elim _ _
      have hI_eq : I = IsLocalRing.maximalIdeal A := congrArg PrimeSpectrum.asIdeal h_eq
      rw [hI_eq]
      exact IsLocalRing.maximalIdeal.isMaximal A
    have : IsArtinianRing A := isArtinianRing_iff_krullDimLE_zero.mpr inferInstance
    exact OMA.S_mo_75529.length_baseChange_artinian n eBA
