import OMAStatements.S_mo_275945

open OMA.S_mo_275945

namespace OMA.P_mo_275945

private noncomputable def sEx : Fin 2 ↪ (Fin 1 →₀ ℕ) where
  toFun i := if i = 0 then Finsupp.single 0 2 else 0
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all only [Fin.isValue]
    · have h0 := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hij
      simp at h0
    · have h0 := congrArg (fun f : Fin 1 →₀ ℕ => f 0) hij
      simp at h0

private noncomputable def c0Ex : Fin 2 → ℚ := ![1, 1]

private lemma equation_sEx (k : Type) [CommRing k] (c : Fin 2 → k) :
    equation sEx c = MvPolynomial.C (c 0) * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (c 1) := by
  unfold equation
  rw [Fin.sum_univ_two]
  have hs0 : sEx 0 = Finsupp.single 0 2 := rfl
  have hs1 : sEx 1 = 0 := rfl
  rw [hs0, hs1, MvPolynomial.monomial_zero']
  rw [show MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 2) (c 0) =
      MvPolynomial.C (c 0) * MvPolynomial.X 0 ^ 2 by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]]

private lemma isDomain_ex : IsDomain (hypersurfaceRing (equation sEx c0Ex)) := by
  have heq : equation sEx c0Ex = MvPolynomial.X 0 ^ 2 + 1 := by
    rw [equation_sEx]
    simp [c0Ex]
  let φ : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] ℂ := MvPolynomial.aeval fun _ => Complex.I
  let toPoly : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ := MvPolynomial.aeval fun _ => Polynomial.X
  let ofPoly : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 1) ℚ := Polynomial.aeval (MvPolynomial.X 0)
  have hof_to : ∀ f, ofPoly (toPoly f) = f := by
    intro f
    have hcomp : ofPoly.comp toPoly = AlgHom.id ℚ (MvPolynomial (Fin 1) ℚ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      simp [toPoly, ofPoly]
    exact AlgHom.congr_fun hcomp f
  have hφ_of : ∀ P : Polynomial ℚ, φ (ofPoly P) = Polynomial.aeval Complex.I P := by
    intro P
    have hcomp : φ.comp ofPoly = Polynomial.aeval Complex.I := by
      apply Polynomial.algHom_ext
      simp [φ, ofPoly]
    exact AlgHom.congr_fun hcomp P
  have hker : Ideal.span {equation sEx c0Ex} = RingHom.ker φ.toRingHom := by
    rw [heq]
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      simp [φ, Complex.I_sq]
    · intro f hf
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
      let P := toPoly f
      let Q0 : Polynomial ℚ := Polynomial.X ^ 2 + 1
      have hQ0_monic : Q0.Monic := Polynomial.monic_X_pow_add_C 1 (by norm_num)
      have hQ0_deg : Q0.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
      let R := P %ₘ Q0
      let D := P /ₘ Q0
      have hdiv : R + Q0 * D = P := Polynomial.modByMonic_add_div P Q0
      have hR_deg : R.natDegree < 2 := by
        by_cases hR0 : R = 0
        · simp [hR0]
        · have hlt := Polynomial.degree_modByMonic_lt P hQ0_monic
          rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hQ0_monic.ne_zero,
            hQ0_deg] at hlt
          exact Nat.cast_lt.mp hlt
      have hR_eq : R = Polynomial.C (R.coeff 1) * Polynomial.X + Polynomial.C (R.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
      have hφP : Polynomial.aeval Complex.I P = 0 := by
        rw [← hφ_of P, hof_to f]
        exact hf
      have hQ0_val : Polynomial.aeval Complex.I Q0 = 0 := by
        simp [Q0, Complex.I_sq]
      have hR_val : Polynomial.aeval Complex.I R = 0 := by
        have h := congrArg (Polynomial.aeval Complex.I) hdiv
        simp only [map_add, map_mul, hQ0_val, zero_mul, add_zero] at h
        rw [h, hφP]
      rw [hR_eq] at hR_val
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        eq_ratCast] at hR_val
      have him := congrArg Complex.im hR_val
      have hre := congrArg Complex.re hR_val
      simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_im, Complex.I_im,
        Complex.I_re, mul_one, add_zero, zero_add, Complex.zero_im,
        Complex.add_re, Complex.mul_re, Complex.ratCast_re, mul_zero, sub_zero,
        Complex.zero_re] at him hre
      have hc1 : R.coeff 1 = 0 := by exact_mod_cast him
      have hc0 : R.coeff 0 = 0 := by exact_mod_cast hre
      have hR0 : R = 0 := by rw [hR_eq, hc1, hc0]; simp
      rw [hR0, zero_add] at hdiv
      have hf_eq : f = (MvPolynomial.X 0 ^ 2 + 1) * ofPoly D := by
        calc
          f = ofPoly P := (hof_to f).symm
          _ = ofPoly (Q0 * D) := by rw [hdiv]
          _ = (MvPolynomial.X 0 ^ 2 + 1) * ofPoly D := by simp [ofPoly, Q0]
      rw [Ideal.mem_span_singleton]
      exact ⟨ofPoly D, hf_eq⟩
  let e1 : hypersurfaceRing (equation sEx c0Ex) ≃+*
      (MvPolynomial (Fin 1) ℚ ⧸ RingHom.ker φ.toRingHom) :=
    Ideal.quotEquivOfEq hker
  let e2 : (MvPolynomial (Fin 1) ℚ ⧸ RingHom.ker φ.toRingHom) ≃+* φ.toRingHom.range :=
    RingHom.quotientKerEquivRange φ.toRingHom
  exact Function.Injective.isDomain (e1.trans e2).toRingHom (e1.trans e2).injective

end OMA.P_mo_275945

open OMA.P_mo_275945 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275945.main) := by
  intro H
  have hc0 : ∀ i : Fin 2, c0Ex i ≠ 0 := by
    intro i; fin_cases i <;> norm_num [c0Ex]
  obtain ⟨U, hU_open, hU_mem, hU_irred⟩ := H ℚ 1 2 sEx c0Ex hc0 isDomain_ex
  obtain ⟨_, ⟨f, rfl⟩, hf_mem, hf_sub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU_open (parameterPoint c0Ex) hU_mem
  have hfc0 : MvPolynomial.eval c0Ex f ≠ 0 := by
    simpa [parameterPoint, PrimeSpectrum.mem_basicOpen, RingHom.mem_ker] using hf_mem
  let P : Polynomial ℚ := MvPolynomial.eval₂ Polynomial.C
    (fun i : Fin 2 => if i = 0 then (1 : Polynomial ℚ) else Polynomial.X) f
  have hP1 : P.eval 1 = MvPolynomial.eval c0Ex f := by
    change ((Polynomial.evalRingHom 1).comp
      (MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin 2 => if i = 0 then (1 : Polynomial ℚ) else Polynomial.X))) f =
      MvPolynomial.eval c0Ex f
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro q; simp
    · intro i; fin_cases i <;> simp [c0Ex]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hP1
    exact hfc0 hP1.symm
  have hinj : Function.Injective (fun m : ℕ => -(((m + 1 : ℕ) : ℚ) ^ 2)) := by
    intro m₁ m₂ hm
    have hsq : ((m₁ + 1 : ℕ) : ℚ) ^ 2 = ((m₂ + 1 : ℕ) : ℚ) ^ 2 := by linarith
    have heq := sq_eq_sq₀ (by positivity) (by positivity) |>.mp hsq
    have heq' : m₁ + 1 = m₂ + 1 := by exact_mod_cast heq
    omega
  let bad : Finset ℕ :=
    P.roots.toFinset.preimage (fun m : ℕ => -(((m + 1 : ℕ) : ℚ) ^ 2)) hinj.injOn
  let m₀ : ℕ := bad.sup id + 1
  have hm₀_not : m₀ ∉ bad := by
    intro hmem
    have hle : m₀ ≤ bad.sup id := Finset.le_sup (f := id) hmem
    omega
  let t : ℚ := ((m₀ + 1 : ℕ) : ℚ)
  have ht_ne : t ≠ 0 := by positivity
  have hPt : P.eval (-(t ^ 2)) ≠ 0 := by
    intro hev
    apply hm₀_not
    rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    exact hev
  let c1 : Fin 2 → ℚ := ![1, -(t ^ 2)]
  have hfc1 : MvPolynomial.eval c1 f ≠ 0 := by
    have heq : P.eval (-(t ^ 2)) = MvPolynomial.eval c1 f := by
      change ((Polynomial.evalRingHom (-(t ^ 2))).comp
        (MvPolynomial.eval₂Hom Polynomial.C
          (fun i : Fin 2 => if i = 0 then (1 : Polynomial ℚ) else Polynomial.X))) f =
        MvPolynomial.eval c1 f
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro q; simp
      · intro i; fin_cases i <;> simp [c1]
    rwa [← heq]
  let p := parameterPoint c1
  have hp_mem : p ∈ U := by
    apply hf_sub
    simpa [p, parameterPoint, PrimeSpectrum.mem_basicOpen, RingHom.mem_ker] using hfc1
  let K := p.asIdeal.ResidueField
  let toK : MvPolynomial (Fin 2) ℚ →+* K := algebraMap (MvPolynomial (Fin 2) ℚ) K
  let τ : K := toK (MvPolynomial.C t)
  have hτ_ne : τ ≠ 0 :=
    ((isUnit_iff_ne_zero.mpr ht_ne).map (toK.comp MvPolynomial.C)).ne_zero
  have h2τ_ne : (2 : K) * τ ≠ 0 := by
    have h2t : (2 : ℚ) * t ≠ 0 := by positivity
    have h2u : toK (MvPolynomial.C (2 * t)) ≠ 0 :=
      ((isUnit_iff_ne_zero.mpr h2t).map (toK.comp MvPolynomial.C)).ne_zero
    have h2eq : toK (MvPolynomial.C (2 * t)) = 2 * τ := by
      change (toK.comp MvPolynomial.C) (2 * t) = 2 * τ
      rw [map_mul, map_ofNat]
      rfl
    rwa [h2eq] at h2u
  have hfc_0 : fiberCoeff p 0 = 1 := by
    have hmem : MvPolynomial.X 0 - 1 ∈ p.asIdeal := by
      simp [p, parameterPoint, RingHom.mem_ker, c1]
    have hz := Ideal.algebraMap_residueField_eq_zero.mpr hmem
    change toK (MvPolynomial.X 0 - 1) = 0 at hz
    rw [map_sub, map_one] at hz
    exact sub_eq_zero.mp hz
  have hfc_1 : fiberCoeff p 1 = -(τ ^ 2) := by
    have hmem : MvPolynomial.X 1 + MvPolynomial.C (t ^ 2) ∈ p.asIdeal := by
      simp [p, parameterPoint, RingHom.mem_ker, c1]
    have hz := Ideal.algebraMap_residueField_eq_zero.mpr hmem
    change toK (MvPolynomial.X 1 + MvPolynomial.C (t ^ 2)) = 0 at hz
    rw [map_add, map_pow, map_pow] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hfc_ne : ∀ i : Fin 2, fiberCoeff p i ≠ 0 := by
    intro i
    fin_cases i
    · change fiberCoeff p 0 ≠ 0; rw [hfc_0]; exact one_ne_zero
    · change fiberCoeff p 1 ≠ 0; rw [hfc_1]; exact neg_ne_zero.mpr (pow_ne_zero 2 hτ_ne)
  have hirred := hU_irred p hp_mem hfc_ne
  let R' := hypersurfaceRing (equation sEx (fiberCoeff p))
  have heq_p : equation sEx (fiberCoeff p) =
      (MvPolynomial.X 0 - MvPolynomial.C τ) * (MvPolynomial.X 0 + MvPolynomial.C τ) := by
    rw [equation_sEx, hfc_0, hfc_1, map_one, one_mul, map_neg, map_pow]
    ring
  let q : MvPolynomial (Fin 1) K →+* R' := Ideal.Quotient.mk _
  let u1 : R' := q (MvPolynomial.X 0 - MvPolynomial.C τ)
  let u2 : R' := q (MvPolynomial.X 0 + MvPolynomial.C τ)
  have hu12 : u1 * u2 = 0 := by
    dsimp [u1, u2]
    rw [← map_mul, ← heq_p, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let U1 : Set (PrimeSpectrum R') := (PrimeSpectrum.basicOpen u1 : Set (PrimeSpectrum R'))
  let U2 : Set (PrimeSpectrum R') := (PrimeSpectrum.basicOpen u2 : Set (PrimeSpectrum R'))
  have hU1_open : IsOpen U1 := PrimeSpectrum.isOpen_basicOpen
  have hU2_open : IsOpen U2 := PrimeSpectrum.isOpen_basicOpen
  let ev1 : R' →+* K := Ideal.Quotient.lift _ (MvPolynomial.eval fun _ => τ) (by
    intro g hg
    rw [Ideal.mem_span_singleton] at hg
    obtain ⟨d, rfl⟩ := hg
    rw [map_mul, heq_p, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      sub_self, zero_mul, zero_mul])
  let Q1 : PrimeSpectrum R' := ⟨RingHom.ker ev1, RingHom.ker_isPrime _⟩
  have hQ1 : Q1 ∈ Set.univ ∩ U2 := by
    refine ⟨Set.mem_univ _, ?_⟩
    change u2 ∉ Q1.asIdeal
    intro hu2_in
    have hev : ev1 u2 = 0 := hu2_in
    dsimp [u2, ev1, q] at hev
    rw [Ideal.Quotient.lift_mk, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C] at hev
    have hzero : (2 : K) * τ = 0 := by
      calc
        (2 : K) * τ = τ + τ := by ring
        _ = 0 := hev
    exact h2τ_ne hzero
  let ev2 : R' →+* K := Ideal.Quotient.lift _ (MvPolynomial.eval fun _ => -τ) (by
    intro g hg
    rw [Ideal.mem_span_singleton] at hg
    obtain ⟨d, rfl⟩ := hg
    rw [map_mul, heq_p, map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
      neg_add_cancel, mul_zero, zero_mul])
  let Q2 : PrimeSpectrum R' := ⟨RingHom.ker ev2, RingHom.ker_isPrime _⟩
  have hQ2 : Q2 ∈ Set.univ ∩ U1 := by
    refine ⟨Set.mem_univ _, ?_⟩
    change u1 ∉ Q2.asIdeal
    intro hu1_in
    have hev : ev2 u1 = 0 := hu1_in
    dsimp [u1, ev2, q] at hev
    rw [Ideal.Quotient.lift_mk, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at hev
    have hzero : (2 : K) * τ = 0 := by
      have h := congrArg Neg.neg hev
      rw [neg_zero] at h
      calc
        (2 : K) * τ = -(-τ - τ) := by ring
        _ = 0 := h
    exact h2τ_ne hzero
  obtain ⟨Q, -, hQU1, hQU2⟩ :=
    hirred.isPreirreducible_univ U1 U2 hU1_open hU2_open ⟨Q2, hQ2⟩ ⟨Q1, hQ1⟩
  have hprod : u1 * u2 ∈ Q.asIdeal := by rw [hu12]; exact Q.asIdeal.zero_mem
  rcases Q.isPrime.mem_or_mem hprod with h1 | h2
  · exact hQU1 h1
  · exact hQU2 h2
