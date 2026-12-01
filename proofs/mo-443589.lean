import OMAStatements.S_mo_443589

open MvPolynomial

private lemma ker_aeval_symmetricAlgebra {R : Type*} [CommRing R] (t : ℕ)
    (I : Ideal R) (v : Fin t → I)
    (h_span : Ideal.span (Set.range (fun i => (v i : R))) = I)
    (G : Set (Fin t → R))
    (hG : Submodule.span R G = LinearMap.ker (Fintype.linearCombination R v)) :
    RingHom.ker (MvPolynomial.aeval (R := R) (fun i => SymmetricAlgebra.ι R I (v i))).toRingHom =
      Ideal.span ((Fintype.linearCombination R (fun i : Fin t => (X i : MvPolynomial (Fin t) R))) '' G) := by
  let φ := MvPolynomial.aeval (R := R) (fun i => SymmetricAlgebra.ι R I (v i))
  let J : Ideal (MvPolynomial (Fin t) R) :=
    Ideal.span ((Fintype.linearCombination R (fun i : Fin t => (X i : MvPolynomial (Fin t) R))) '' G)
  change RingHom.ker φ.toRingHom = J
  refine le_antisymm ?_ ?_
  · let mkJ : MvPolynomial (Fin t) R →ₐ[R] MvPolynomial (Fin t) R ⧸ J := Ideal.Quotient.mkₐ R J
    let L₀ : (Fin t → R) →ₗ[R] (MvPolynomial (Fin t) R ⧸ J) :=
      mkJ.toLinearMap.comp (Fintype.linearCombination R (fun i : Fin t => (X i : MvPolynomial (Fin t) R)))
    have h_ker : LinearMap.ker (Fintype.linearCombination R v) ≤ LinearMap.ker L₀ := by
      rw [← hG, Submodule.span_le]
      intro g hg
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change Ideal.Quotient.mk J
        (Fintype.linearCombination R (fun i : Fin t => (X i : MvPolynomial (Fin t) R)) g) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_image_of_mem _ hg)
    have h_surj : Function.Surjective (Fintype.linearCombination R v) := by
      rintro ⟨x, hx⟩
      have hx_span : x ∈ Submodule.span R (Set.range (fun i => (v i : R))) := by
        rw [← h_span] at hx
        exact hx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hx_span
      refine ⟨c, Subtype.ext ?_⟩
      simp only [Fintype.linearCombination_apply, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum]
      simpa using hc
    let e : ((Fin t → R) ⧸ LinearMap.ker (Fintype.linearCombination R v)) ≃ₗ[R] I :=
      LinearMap.quotKerEquivOfSurjective (Fintype.linearCombination R v) h_surj
    let ψ₀ : I →ₗ[R] (MvPolynomial (Fin t) R ⧸ J) :=
      (Submodule.liftQ (LinearMap.ker (Fintype.linearCombination R v)) L₀ h_ker).comp e.symm.toLinearMap
    have hψ₀_v : ∀ i : Fin t, ψ₀ (v i) = mkJ (X i) := by
      intro i
      have h_single : v i = Fintype.linearCombination R v (Pi.single i 1) := by
        simp [Fintype.linearCombination_apply]
      have h_symm : e.symm (v i) = Submodule.Quotient.mk (Pi.single i 1) := by
        apply e.injective
        rw [e.apply_symm_apply, h_single]
        rfl
      change Submodule.liftQ _ L₀ h_ker (e.symm (v i)) = mkJ (X i)
      rw [h_symm, Submodule.liftQ_apply]
      simp [L₀, Fintype.linearCombination_apply]
    let ψ : SymmetricAlgebra R I →ₐ[R] (MvPolynomial (Fin t) R ⧸ J) :=
      SymmetricAlgebra.lift ψ₀
    have h_comp : ψ.comp φ = mkJ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.coe_comp, Function.comp_apply]
      change ψ (φ (X i)) = mkJ (X i)
      have hφX : φ (X i) = SymmetricAlgebra.ι R I (v i) := by simp [φ]
      rw [hφX]
      exact (SymmetricAlgebra.lift_ι_apply ψ₀ (v i)).trans (hψ₀_v i)
    intro p hp
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hp
    have h_mk : mkJ p = 0 := by
      rw [← h_comp]
      simp only [AlgHom.coe_comp, Function.comp_apply, hp, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h_mk
  · rw [Ideal.span_le]
    rintro p ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hg_ker : g ∈ LinearMap.ker (Fintype.linearCombination R v) := by
      rw [← hG]
      exact Submodule.subset_span hg
    rw [LinearMap.mem_ker] at hg_ker
    simp only [Fintype.linearCombination_apply, map_sum, map_smul]
    have hφX : ∀ i : Fin t, φ (X i) = SymmetricAlgebra.ι R I (v i) := fun i => by simp [φ]
    simp_rw [hφX, ← map_smul, ← map_sum]
    have h_eq0 : ∑ i : Fin t, g i • v i = 0 := by
      simpa [Fintype.linearCombination_apply] using hg_ker
    rw [h_eq0, map_zero]

theorem OMA.solution : type_of% @OMA.S_mo_443589.main := by
  intro k _ n t B _ d R m I v G hG φ
  exact ker_aeval_symmetricAlgebra t I v rfl G hG
