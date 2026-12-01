import OMAStatements.S_mo_411946

namespace OMA.P_mo_411946

open OMA.S_mo_411946 Polynomial TensorProduct

section Helpers

private lemma isReduced_polynomial {R : Type*} [CommRing R] [IsReduced R] :
    IsReduced R[X] := by
  constructor
  intro p ⟨n, hn⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [pow_zero] at hn
    have : Subsingleton R[X] := subsingleton_of_zero_eq_one hn.symm
    exact Subsingleton.elim p 0
  by_contra hp0
  have hlc : p.leadingCoeff ^ n ≠ 0 := by
    intro hpow
    exact (Polynomial.leadingCoeff_ne_zero.mpr hp0) (IsReduced.eq_zero _ ⟨n, hpow⟩)
  have hdeg : (p ^ n).leadingCoeff = p.leadingCoeff ^ n :=
    Polynomial.leadingCoeff_pow' hlc
  rw [hn, Polynomial.leadingCoeff_zero] at hdeg
  exact hlc hdeg.symm

private lemma reduced_quotient_of_monic_separable {R : Type*} [CommRing R] [IsReduced R]
    {P : R[X]} (hmon : P.Monic) (hsep : P.Separable) :
    IsReduced (R[X] ⧸ Ideal.span {P}) := by
  constructor
  intro x ⟨n, hn⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [pow_zero] at hn
    have htop : (Ideal.span {P} : Ideal R[X]) = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr ((Ideal.Quotient.eq_zero_iff_mem).mp hn)
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, htop]
    trivial
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases hP1 : P = 1
  · rw [Ideal.Quotient.eq_zero_iff_mem, hP1, Ideal.span_singleton_one]
    trivial
  let r : R[X] := g %ₘ P
  have hr_eq : Ideal.Quotient.mk (Ideal.span {P}) r = Ideal.Quotient.mk (Ideal.span {P}) g := by
    have hdiv : r + P * (g /ₘ P) = g := Polynomial.modByMonic_add_div g P
    have hP0 : Ideal.Quotient.mk (Ideal.span {P}) P = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [← hdiv, map_add, map_mul, hP0, zero_mul, add_zero]
  rw [← hr_eq] at hn ⊢
  have hdvd : P ∣ r ^ n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_pow]
    exact hn
  have hr_deg : r.natDegree < P.natDegree := Polynomial.natDegree_modByMonic_lt g hmon hP1
  have hr0 : r = 0 := by
    ext i
    rw [Polynomial.coeff_zero]
    have hnil : r.coeff i ∈ nilradical R := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro Q hQp
      letI : Q.IsPrime := hQp
      let F := FractionRing (R ⧸ Q)
      let π : R →+* F := (algebraMap (R ⧸ Q) F).comp (Ideal.Quotient.mk Q)
      have hP_sep : (P.map π).Separable := hsep.map
      have hP_sq : Squarefree (P.map π) := hP_sep.squarefree
      have h_dvd_pow : P.map π ∣ (r.map π) ^ n := by
        rw [← Polynomial.map_pow]
        exact Polynomial.map_dvd π hdvd
      have h_dvd : P.map π ∣ r.map π := (hP_sq.dvd_pow_iff_dvd hn0).mp h_dvd_pow
      have hr_map0 : r.map π = 0 := by
        by_contra hr_ne
        have h1 : (P.map π).natDegree ≤ (r.map π).natDegree :=
          Polynomial.natDegree_le_of_dvd h_dvd hr_ne
        have h2 : (P.map π).natDegree = P.natDegree := hmon.natDegree_map π
        have h3 : (r.map π).natDegree ≤ r.natDegree := Polynomial.natDegree_map_le
        omega
      have hcoeff0 : π (r.coeff i) = 0 := by
        rw [← Polynomial.coeff_map, hr_map0, Polynomial.coeff_zero]
      have hmk0 : Ideal.Quotient.mk Q (r.coeff i) = 0 :=
        (IsFractionRing.injective (R ⧸ Q) F) (by simpa [π] using hcoeff0)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
    rw [nilradical_eq_zero] at hnil
    exact hnil
  simp [hr0]

private lemma isReduced_algebraic_step {E : Type} [Field E] [CharZero E] [Algebra E ℂ]
    (a : ℂ) (ha : IsIntegral E a) {R' : Type} [CommRing R'] [Algebra E R'] [IsReduced R'] :
    IsReduced (↥(IntermediateField.adjoin E ({a} : Set ℂ)) ⊗[E] R') := by
  let p : E[X] := minpoly E a
  have hmon : p.Monic := minpoly.monic ha
  have hirr : Irreducible p := minpoly.irreducible ha
  have hsep : p.Separable := hirr.separable
  let P : R'[X] := p.map (algebraMap E R')
  have hPmon : P.Monic := hmon.map (algebraMap E R')
  have hPsep : P.Separable := hsep.map
  haveI : IsReduced (R'[X] ⧸ Ideal.span {P}) :=
    reduced_quotient_of_monic_separable hPmon hPsep
  let Q := R'[X] ⧸ Ideal.span {P}
  let mkQ : R'[X] →ₐ[R'] Q := Ideal.Quotient.mkₐ R' (Ideal.span {P})
  let iE : E →ₐ[E] Q := Algebra.ofId E Q
  have heval : p.eval₂ iE (mkQ X) = 0 := by
    have hcomp : (iE : E →+* Q) = (algebraMap R' Q).comp (algebraMap E R') := by
      ext e
      change algebraMap E Q e = algebraMap R' Q (algebraMap E R' e)
      rw [← IsScalarTower.algebraMap_apply E R' Q e]
    rw [hcomp, ← Polynomial.eval₂_map]
    change P.eval₂ (algebraMap R' Q) (mkQ X) = 0
    rw [← Polynomial.aeval_def]
    change (Polynomial.aeval (mkQ X)) P = 0
    rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left]
    change Ideal.Quotient.mk (Ideal.span {P}) P = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let fAdjoin : AdjoinRoot p →ₐ[E] Q := AdjoinRoot.liftAlgHom p iE (mkQ X) heval
  let fL : ↥(IntermediateField.adjoin E ({a} : Set ℂ)) →ₐ[E] Q :=
    fAdjoin.comp (IntermediateField.adjoinRootEquivAdjoin E ha).symm.toAlgHom
  let fR : R' →ₐ[E] Q := IsScalarTower.toAlgHom E R' Q
  let Φ : ↥(IntermediateField.adjoin E ({a} : Set ℂ)) ⊗[E] R' →ₐ[E] Q :=
    Algebra.TensorProduct.productMap fL fR
  refine isReduced_of_injective Φ.toRingHom ?_
  rw [injective_iff_map_eq_zero]
  intro z hz
  nontriviality R'
  let pb := IntermediateField.adjoin.powerBasis (K := E) ha
  let eFin := TensorProduct.equivFinsuppOfBasisLeft (R := E) pb.basis (N := R')
  let c : Fin pb.dim →₀ R' := eFin z
  have hz_eq : z = ∑ i : Fin pb.dim, pb.basis i ⊗ₜ[E] c i := by
    apply eFin.injective
    ext j
    dsimp only [c]
    rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    have hterm : ∀ i : Fin pb.dim,
        (eFin (pb.basis i ⊗ₜ[E] (eFin z) i)) j = if i = j then (eFin z) j else 0 := by
      intro i
      dsimp only [eFin]
      rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      split_ifs with h
      · subst h; simp
      · simp
    simp_rw [hterm]
    simp
  have hΦ_eq : Φ z = mkQ (∑ i : Fin pb.dim, Polynomial.C (c i) * X ^ (i : ℕ)) := by
    rw [hz_eq, map_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change Φ (pb.basis i ⊗ₜ[E] c i) = mkQ (Polynomial.C (c i) * X ^ (i : ℕ))
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    have hbi : pb.basis i = (IntermediateField.AdjoinSimple.gen E a) ^ (i : ℕ) := pb.basis_eq_pow i
    have hfL_gen : fL (IntermediateField.AdjoinSimple.gen E a) = mkQ X := by
      have h1 : (IntermediateField.adjoinRootEquivAdjoin E ha).symm
          (IntermediateField.AdjoinSimple.gen E a) = AdjoinRoot.root p := by
        simp [p]
      dsimp [fL]
      rw [h1]
      exact AdjoinRoot.liftAlgHom_root p iE (mkQ X) heval
    rw [hbi, map_pow, hfL_gen]
    have hfR : fR (c i) = mkQ (Polynomial.C (c i)) := by
      change algebraMap R' Q (c i) = mkQ (Polynomial.C (c i))
      rfl
    rw [hfR, ← map_pow, ← map_mul, mul_comm]
  change Φ z = 0 at hz
  rw [hΦ_eq] at hz
  let g : R'[X] := ∑ i : Fin pb.dim, Polynomial.C (c i) * X ^ (i : ℕ)
  have hdvd : P ∣ g := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have hg0 : g = 0 := by
    by_contra hg_ne
    have hdeg_le : P.natDegree ≤ g.natDegree := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq] at hg_ne ⊢
      have hq_ne : q ≠ 0 := fun hq0 => hg_ne (by simp [hq0])
      have hlc : P.leadingCoeff * q.leadingCoeff ≠ 0 := by
        rw [hPmon.leadingCoeff, one_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
      rw [Polynomial.natDegree_mul' hlc]
      omega
    have hP_deg : P.natDegree = pb.dim := by
      rw [hmon.natDegree_map (algebraMap E R')]
      rfl
    have hg_deg : g.natDegree < pb.dim := by
      have hdim_pos : 0 < pb.dim := by
        rw [show pb.dim = p.natDegree from rfl]
        exact minpoly.natDegree_pos ha
      have hg_le : g.natDegree ≤ pb.dim - 1 := by
        refine (Polynomial.natDegree_sum_le _ _).trans ((Finset.fold_max_le _).mpr ⟨Nat.zero_le _, ?_⟩)
        intro i _
        exact Nat.le_pred_of_lt
          (lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (c i) (i : ℕ)) i.isLt)
      omega
    omega
  have hc0 : c = 0 := by
    ext i
    have hgi : g.coeff (i : ℕ) = c i := by
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hij : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h).symm
        simp [hij]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    simp [← hgi, hg0]
  rw [hz_eq, hc0]
  simp

private lemma isReduced_transcendental_step {E : Type} [Field E] [Algebra E ℂ]
    (a : ℂ) (ha : ¬ IsIntegral E a) {R' : Type} [CommRing R'] [Algebra E R'] [IsReduced R'] :
    IsReduced (↥(IntermediateField.adjoin E ({a} : Set ℂ)) ⊗[E] R') := by
  have htrans : ∀ q : E[X], q ≠ 0 → Polynomial.aeval a q ≠ 0 := by
    intro q hq0 hq_eval
    exact ha (IsAlgebraic.isIntegral ⟨q, hq0, hq_eval⟩)
  let gen : ↥(IntermediateField.adjoin E ({a} : Set ℂ)) :=
    IntermediateField.AdjoinSimple.gen E a
  let g : E[X] →ₐ[E] ↥(IntermediateField.adjoin E ({a} : Set ℂ)) := Polynomial.aeval gen
  have hg_inj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra hq0
    have hval : (g q : ℂ) = Polynomial.aeval a q := by
      simp [g, gen]
    have h0 : (g q : ℂ) = 0 := by rw [hq]; simp
    exact htrans q hq0 (hval ▸ h0)
  let gT : E[X] ⊗[E] R' →ₐ[E] ↥(IntermediateField.adjoin E ({a} : Set ℂ)) ⊗[E] R' :=
    Algebra.TensorProduct.map g (AlgHom.id E R')
  have hgT_inj : Function.Injective gT :=
    Module.Flat.rTensor_preserves_injective_linearMap g.toLinearMap hg_inj
  have hred_poly : IsReduced (E[X] ⊗[E] R') := by
    haveI : IsReduced R'[X] := isReduced_polynomial
    let e := (Algebra.TensorProduct.comm E E[X] R').trans (polyEquivTensor E R').symm
    exact isReduced_of_injective e e.injective
  have hclear : ∀ z : ↥(IntermediateField.adjoin E ({a} : Set ℂ)) ⊗[E] R',
      ∃ q : E[X], q ≠ 0 ∧ ∃ w : E[X] ⊗[E] R', (g q ⊗ₜ[E] (1 : R')) * z = gT w := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
    | tmul x r =>
      obtain ⟨p, q, hxp⟩ := (IntermediateField.mem_adjoin_simple_iff E (x : ℂ)).mp x.2
      by_cases hq0 : q = 0
      · have hx0 : x = 0 := Subtype.ext (by simp [hxp, hq0])
        exact ⟨1, one_ne_zero, 0, by simp [hx0]⟩
      · refine ⟨q, hq0, p ⊗ₜ[E] r, ?_⟩
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        have hgx : g q * x = g p := by
          apply Subtype.ext
          have hgq : (g q : ℂ) = Polynomial.aeval a q := by
            simp [g, gen]
          have hgp : (g p : ℂ) = Polynomial.aeval a p := by
            simp [g, gen]
          change (g q : ℂ) * (x : ℂ) = (g p : ℂ)
          rw [hgq, hgp, hxp]
          exact mul_div_cancel₀ _ (htrans q hq0)
        rw [hgx]
        simp [gT]
    | add z₁ z₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨q₁, hq1, w₁, hw1⟩
      rcases ih₂ with ⟨q₂, hq2, w₂, hw2⟩
      refine ⟨q₁ * q₂, mul_ne_zero hq1 hq2, (q₂ ⊗ₜ[E] (1 : R')) * w₁ + (q₁ ⊗ₜ[E] (1 : R')) * w₂, ?_⟩
      have h1 : (g (q₁ * q₂) ⊗ₜ[E] (1 : R')) * z₁ =
          gT (q₂ ⊗ₜ[E] (1 : R')) * gT w₁ := by
        have hmul : g (q₁ * q₂) ⊗ₜ[E] (1 : R') =
            (g q₂ ⊗ₜ[E] (1 : R')) * (g q₁ ⊗ₜ[E] (1 : R')) := by
          rw [map_mul, mul_comm (g q₁), Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [hmul, mul_assoc, hw1]
        simp [gT]
      have h2 : (g (q₁ * q₂) ⊗ₜ[E] (1 : R')) * z₂ =
          gT (q₁ ⊗ₜ[E] (1 : R')) * gT w₂ := by
        have hmul : g (q₁ * q₂) ⊗ₜ[E] (1 : R') =
            (g q₁ ⊗ₜ[E] (1 : R')) * (g q₂ ⊗ₜ[E] (1 : R')) := by
          rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        rw [hmul, mul_assoc, hw2]
        simp [gT]
      rw [mul_add, h1, h2, map_add, map_mul, map_mul]
  constructor
  intro z ⟨m, hm⟩
  rcases hclear z with ⟨q, hq0, w, hw⟩
  have hwm : w ^ m = 0 := by
    apply hgT_inj
    have hpow : (g q ⊗ₜ[E] (1 : R') * z) ^ m = (g q ⊗ₜ[E] (1 : R')) ^ m * z ^ m :=
      mul_pow (g q ⊗ₜ[E] (1 : R')) z m
    have h1 : ∀ k : ℕ, gT (w ^ k) = (gT w) ^ k := by
      intro k
      induction k with
      | zero => simp [gT, Algebra.TensorProduct.one_def]
      | succ k ih => rw [pow_succ, pow_succ, map_mul, ih]
    have h2 : gT 0 = 0 := by simp [gT]
    rw [h1 m, h2, ← hw, hpow, hm, mul_zero]
  have hw0 : w = 0 := IsReduced.eq_zero w ⟨m, hwm⟩
  rw [hw0, map_zero] at hw
  have hgq0 : g q ≠ 0 := fun h => hq0 (hg_inj (by simpa using h))
  have h_inv : ((g q)⁻¹ ⊗ₜ[E] (1 : R')) * ((g q ⊗ₜ[E] (1 : R')) * z) = z := by
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hgq0, one_mul,
      ← Algebra.TensorProduct.one_def, one_mul]
  rw [← h_inv, hw, mul_zero]

private noncomputable def ratAlgHom {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (f : K →+* L) : K →ₐ[ℚ] L where
  __ := f
  commutes' q := by simp

private structure RingWrap (A : Type) where
  val : A

private def ringWrapEquiv (A : Type) : RingWrap A ≃ A :=
  ⟨RingWrap.val, RingWrap.mk, fun _ => rfl, fun _ => rfl⟩

private noncomputable instance instCommRingRingWrap {A : Type} [CommRing A] :
    CommRing (RingWrap A) :=
  (ringWrapEquiv A).commRing

private noncomputable def ringWrapRingEquiv {A : Type} [CommRing A] :
    RingWrap A ≃+* A :=
  (ringWrapEquiv A).ringEquiv

private noncomputable instance instAlgebraRingWrapTensor
    {E R : Type} [CommRing E] [Algebra ℚ E] [CommRing R] [Algebra ℚ R] :
    Algebra E (RingWrap (E ⊗[ℚ] R)) :=
  (ringWrapRingEquiv.symm.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom).toAlgebra

private lemma ringWrapRingEquiv_algebraMap
    {E R : Type} [CommRing E] [Algebra ℚ E] [CommRing R] [Algebra ℚ R] (e : E) :
    ringWrapRingEquiv (algebraMap E (RingWrap (E ⊗[ℚ] R)) e) = e ⊗ₜ[ℚ] (1 : R) := by
  have h1 : algebraMap E (RingWrap (E ⊗[ℚ] R)) e =
      ringWrapRingEquiv.symm (Algebra.TensorProduct.includeLeftRingHom e) := rfl
  rw [h1, ringWrapRingEquiv.apply_symm_apply, Algebra.TensorProduct.includeLeftRingHom_apply]

private lemma isReduced_baseChange_lift
    {E Ea R W : Type} [CommRing E] [CommRing Ea] [Algebra ℚ E] [Algebra ℚ Ea] [Algebra E Ea]
    [IsScalarTower ℚ E Ea] [CommRing R] [Algebra ℚ R] [CommRing W] [Algebra E W]
    (incEa : E →ₐ[ℚ] Ea) (hinc : ∀ e : E, incEa e = algebraMap E Ea e)
    (ew : W ≃+* E ⊗[ℚ] R) (hew : ∀ e : E, ew (algebraMap E W e) = e ⊗ₜ[ℚ] 1)
    (hEaW : IsReduced (Ea ⊗[E] W)) :
    IsReduced (Ea ⊗[ℚ] R) := by
  have : SMulCommClass E ℚ Ea :=
    ⟨fun e q x => by simp [Algebra.smul_def, mul_left_comm]⟩
  have : SMulCommClass ℚ E Ea :=
    ⟨fun q e x => by simp [Algebra.smul_def, mul_left_comm]⟩
  let f1 : Ea →ₐ[ℚ] Ea ⊗[E] W := Algebra.TensorProduct.includeLeft
  let f2 : R →ₐ[ℚ] Ea ⊗[E] W :=
    { toRingHom := (Algebra.TensorProduct.includeRight : W →ₐ[E] Ea ⊗[E] W).toRingHom.comp
        (ew.symm.toRingHom.comp (Algebra.TensorProduct.includeRight : R →ₐ[ℚ] E ⊗[ℚ] R).toRingHom)
      commutes' := fun q => by
        dsimp
        change (1 : Ea) ⊗ₜ[E] ew.symm ((1 : E) ⊗ₜ[ℚ] algebraMap ℚ R q) =
          algebraMap ℚ (Ea ⊗[E] W) q
        rw [← Algebra.TensorProduct.algebraMap_apply' (R := ℚ) (A := E) (B := R) q,
          Algebra.TensorProduct.algebraMap_apply (R := ℚ) (S := ℚ) (A := E) (B := R) q]
        have h_alg : ew.symm ((algebraMap ℚ E q) ⊗ₜ[ℚ] (1 : R)) =
            algebraMap E W (algebraMap ℚ E q) := by
          apply ew.injective
          rw [ew.apply_symm_apply, hew]
        rw [h_alg, ← Algebra.TensorProduct.algebraMap_apply' (R := E) (A := Ea) (B := W),
          Algebra.TensorProduct.algebraMap_apply,
          ← IsScalarTower.algebraMap_apply ℚ E Ea]
        rfl }
  have hf_comm : ∀ x r, Commute (f1 x) (f2 r) :=
    fun x r => show f1 x * f2 r = f2 r * f1 x from mul_comm (f1 x) (f2 r)
  let f : Ea ⊗[ℚ] R →ₐ[ℚ] Ea ⊗[E] W :=
    Algebra.TensorProduct.lift f1 f2 hf_comm
  let mapER : E ⊗[ℚ] R →ₐ[ℚ] Ea ⊗[ℚ] R :=
    Algebra.TensorProduct.map incEa (AlgHom.id ℚ R)
  let g1 : Ea →ₐ[E] Ea ⊗[ℚ] R := Algebra.TensorProduct.includeLeft
  let g2 : W →ₐ[E] Ea ⊗[ℚ] R :=
    { toRingHom := mapER.toRingHom.comp ew.toRingHom
      commutes' := fun e => by
        dsimp
        rw [hew, Algebra.TensorProduct.map_tmul]
        simp only [AlgHom.id_apply, hinc] }
  have hg_comm : ∀ x w, Commute (g1 x) (g2 w) :=
    fun x w => show g1 x * g2 w = g2 w * g1 x from mul_comm (g1 x) (g2 w)
  let g : Ea ⊗[E] W →ₐ[E] Ea ⊗[ℚ] R :=
    Algebra.TensorProduct.lift g1 g2 hg_comm
  have hgf : Function.LeftInverse g f := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x r =>
      have hfx : f (x ⊗ₜ[ℚ] r) = x ⊗ₜ[E] ew.symm (1 ⊗ₜ[ℚ] r) := by
        have h1 : f (x ⊗ₜ[ℚ] r) = f1 x * f2 r :=
          Algebra.TensorProduct.lift_tmul f1 f2 hf_comm x r
        rw [h1]
        change (x ⊗ₜ[E] (1 : W)) * ((1 : Ea) ⊗ₜ[E] ew.symm ((1 : E) ⊗ₜ[ℚ] r)) =
          x ⊗ₜ[E] ew.symm (1 ⊗ₜ[ℚ] r)
        have hmul : (x ⊗ₜ[E] (1 : W)) * ((1 : Ea) ⊗ₜ[E] ew.symm ((1 : E) ⊗ₜ[ℚ] r)) =
            (x * 1) ⊗ₜ[E] ((1 : W) * ew.symm ((1 : E) ⊗ₜ[ℚ] r)) :=
          Algebra.TensorProduct.tmul_mul_tmul x (1 : Ea) (1 : W) (ew.symm ((1 : E) ⊗ₜ[ℚ] r))
        rw [hmul, mul_one, one_mul]
      rw [hfx]
      have hgx : g (x ⊗ₜ[E] ew.symm (1 ⊗ₜ[ℚ] r)) = g1 x * g2 (ew.symm (1 ⊗ₜ[ℚ] r)) :=
        Algebra.TensorProduct.lift_tmul g1 g2 hg_comm x (ew.symm (1 ⊗ₜ[ℚ] r))
      rw [hgx]
      change (x ⊗ₜ[ℚ] (1 : R)) * mapER (ew (ew.symm ((1 : E) ⊗ₜ[ℚ] r))) = x ⊗ₜ[ℚ] r
      rw [ew.apply_symm_apply, Algebra.TensorProduct.map_tmul]
      simp only [map_one, AlgHom.id_apply]
      have hmul2 : (x ⊗ₜ[ℚ] (1 : R)) * ((1 : Ea) ⊗ₜ[ℚ] r) = (x * 1) ⊗ₜ[ℚ] ((1 : R) * r) :=
        Algebra.TensorProduct.tmul_mul_tmul x (1 : Ea) (1 : R) r
      rw [hmul2, mul_one, one_mul]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  exact isReduced_of_injective f.toRingHom hgf.injective

private lemma isReduced_adjoin_finset :
    ∀ (S : Finset ℂ) (R : Type) [CommRing R] [Algebra ℚ R] [IsReduced R],
      IsReduced (↥(IntermediateField.adjoin ℚ (S : Set ℂ)) ⊗[ℚ] R) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro R _ _ _
    let E0 := IntermediateField.adjoin ℚ ((∅ : Finset ℂ) : Set ℂ)
    have hbot : E0 = ⊥ := by simp [E0]
    let e0 : E0 ≃ₐ[ℚ] ℚ :=
      (IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv (F := ℚ) (E := ℂ))
    let e : E0 ⊗[ℚ] R ≃ₐ[ℚ] R :=
      (Algebra.TensorProduct.congr e0 AlgEquiv.refl).trans (Algebra.TensorProduct.lid ℚ R)
    exact isReduced_of_injective e.toRingEquiv e.injective
  | @insert a S ha ih =>
    intro R _ _ _
    let E := IntermediateField.adjoin ℚ (S : Set ℂ)
    let E' := IntermediateField.adjoin ℚ ((insert a S : Finset ℂ) : Set ℂ)
    have hsub : E ≤ E' := IntermediateField.adjoin_le_iff.mpr fun x hx =>
      IntermediateField.subset_adjoin ℚ ((insert a S : Finset ℂ) : Set ℂ)
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    let Ea := IntermediateField.adjoin E ({a} : Set ℂ)
    have hle1 : E'.toSubfield ≤ Ea.toSubfield := by
      change E' ≤ Ea.restrictScalars ℚ
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hy_eq | hyS
      · rw [hy_eq]
        exact IntermediateField.mem_adjoin_simple_self E a
      · exact Ea.algebraMap_mem ⟨y, IntermediateField.subset_adjoin ℚ (S : Set ℂ) hyS⟩
    have hle2 : Ea.toSubfield ≤ E'.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨e, rfl⟩ | hy)
      · exact hsub e.2
      · rw [Set.mem_singleton_iff.mp hy]
        exact IntermediateField.subset_adjoin ℚ ((insert a S : Finset ℂ) : Set ℂ)
          (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
    have hmem_iff : ∀ x : ℂ, x ∈ E' ↔ x ∈ Ea := fun x =>
      ⟨fun h => hle1 h, fun h => hle2 h⟩
    have : IsScalarTower ℚ E Ea :=
      IsScalarTower.of_algebraMap_eq fun q => Subtype.ext (by simp)
    let e_field : E' ≃ₐ[ℚ] Ea :=
      { toFun := fun x => ⟨x.1, (hmem_iff x.1).mp x.2⟩
        invFun := fun x => ⟨x.1, (hmem_iff x.1).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun q => by
          apply Subtype.ext
          change (q : ℂ) = (algebraMap ℚ Ea q : ℂ)
          simp }
    let W := RingWrap (E ⊗[ℚ] R)
    let ew : W ≃+* E ⊗[ℚ] R := ringWrapRingEquiv
    have : IsReduced (E ⊗[ℚ] R) := ih R
    have : IsReduced W := isReduced_of_injective ew.toRingHom ew.injective
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
    have hEaW : IsReduced (Ea ⊗[E] W) := by
      by_cases ha_int : IsIntegral E a
      · exact isReduced_algebraic_step a ha_int
      · exact isReduced_transcendental_step a ha_int
    let incEa : E →ₐ[ℚ] Ea := e_field.toAlgHom.comp (IntermediateField.inclusion hsub)
    have h_eaR : IsReduced (Ea ⊗[ℚ] R) :=
      isReduced_baseChange_lift incEa (fun _ => Subtype.ext rfl) ew
        ringWrapRingEquiv_algebraMap hEaW
    let e1 : E' ⊗[ℚ] R ≃ₐ[ℚ] Ea ⊗[ℚ] R :=
      Algebra.TensorProduct.congr e_field AlgEquiv.refl
    exact isReduced_of_injective e1.toRingHom e1.injective

private lemma isReduced_complex_tensor (R : Type) [CommRing R] [Algebra ℚ R] [IsReduced R] :
    IsReduced (ℂ ⊗[ℚ] R) := by
  have hmem : ∀ z : ℂ ⊗[ℚ] R, ∃ S : Finset ℂ,
      ∃ w : ↥(IntermediateField.adjoin ℚ (S : Set ℂ)) ⊗[ℚ] R,
        Algebra.TensorProduct.map
          (ratAlgHom (IntermediateField.adjoin ℚ (S : Set ℂ)).val.toRingHom)
          (AlgHom.id ℚ R) w = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨∅, 0, by simp⟩
    | tmul c r =>
      refine ⟨{c}, ⟨c, IntermediateField.subset_adjoin ℚ _ (Finset.mem_singleton_self c)⟩ ⊗ₜ[ℚ] r, ?_⟩
      simp [ratAlgHom]
    | add z₁ z₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨S₁, w₁, hw₁⟩
      rcases ih₂ with ⟨S₂, w₂, hw₂⟩
      classical
      let E₁ := IntermediateField.adjoin ℚ (S₁ : Set ℂ)
      let E₂ := IntermediateField.adjoin ℚ (S₂ : Set ℂ)
      let E := IntermediateField.adjoin ℚ ((S₁ ∪ S₂ : Finset ℂ) : Set ℂ)
      have h1 : E₁ ≤ E := IntermediateField.adjoin_le_iff.mpr fun x hx =>
        IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr (Finset.mem_union_left S₂ hx))
      have h2 : E₂ ≤ E := IntermediateField.adjoin_le_iff.mpr fun x hx =>
        IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr (Finset.mem_union_right S₁ hx))
      let i₁ : ↥E₁ →ₐ[ℚ] ↥E := ratAlgHom (IntermediateField.inclusion h1).toRingHom
      let i₂ : ↥E₂ →ₐ[ℚ] ↥E := ratAlgHom (IntermediateField.inclusion h2).toRingHom
      refine ⟨S₁ ∪ S₂,
        Algebra.TensorProduct.map i₁ (AlgHom.id ℚ R) w₁ +
          Algebra.TensorProduct.map i₂ (AlgHom.id ℚ R) w₂, ?_⟩
      rw [map_add]
      have hmap_comp : ∀ (A : IntermediateField ℚ ℂ) (hA : A ≤ E) (w : ↥A ⊗[ℚ] R),
          Algebra.TensorProduct.map (ratAlgHom E.val.toRingHom) (AlgHom.id ℚ R)
            (Algebra.TensorProduct.map (ratAlgHom (IntermediateField.inclusion hA).toRingHom)
              (AlgHom.id ℚ R) w) =
          Algebra.TensorProduct.map (ratAlgHom A.val.toRingHom) (AlgHom.id ℚ R) w := by
        intro A hA w
        induction w using TensorProduct.induction_on with
        | zero => simp
        | tmul x r => simp [ratAlgHom]
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      dsimp only [E, E₁, E₂, i₁, i₂]
      rw [hmap_comp E₁ h1 w₁, hmap_comp E₂ h2 w₂, hw₁, hw₂]
  constructor
  intro z ⟨m, hm⟩
  rcases hmem z with ⟨S, w, hw⟩
  let E := IntermediateField.adjoin ℚ (S : Set ℂ)
  let mapE : ↥E ⊗[ℚ] R →ₐ[ℚ] ℂ ⊗[ℚ] R :=
    Algebra.TensorProduct.map (ratAlgHom E.val.toRingHom) (AlgHom.id ℚ R)
  have hmapE_inj : Function.Injective mapE :=
    Module.Flat.rTensor_preserves_injective_linearMap (ratAlgHom E.val.toRingHom).toLinearMap
      Subtype.val_injective
  have hwm : w ^ m = 0 := by
    apply hmapE_inj
    change mapE (w ^ m) = mapE 0
    rw [map_pow, map_zero]
    change (Algebra.TensorProduct.map (ratAlgHom (IntermediateField.adjoin ℚ (S : Set ℂ)).val.toRingHom)
      (AlgHom.id ℚ R) w) ^ m = 0
    rw [hw, hm]
  have : IsReduced (↥E ⊗[ℚ] R) := isReduced_adjoin_finset S R
  have hw0 : w = 0 := IsReduced.eq_zero w ⟨m, hwm⟩
  rw [← hw, hw0, map_zero]

end Helpers

end OMA.P_mo_411946

open OMA.S_mo_411946 OMA.P_mo_411946 TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_411946.main := by
  intro n I ⟨J, hIJ⟩
  refine ⟨J.radical, ?_⟩
  let ι : MvPolynomial (Fin n) ℚ →+* MvPolynomial (Fin n) ℂ :=
    MvPolynomial.map (algebraMap ℚ ℂ)
  have h_le1 : J.radical.map ι ≤ I.radical := by
    rw [hIJ, Ideal.map_le_iff_le_comap]
    intro f ⟨m, hm⟩
    rw [Ideal.mem_comap]
    refine ⟨m, ?_⟩
    rw [← map_pow]
    exact Ideal.mem_map_of_mem ι hm
  have h_le2 : I.radical ≤ J.radical.map ι := by
    have hI_le : I ≤ J.radical.map ι := by
      rw [hIJ]
      exact Ideal.map_mono Ideal.le_radical
    let K := J.radical
    have hK : K.IsRadical := Ideal.radical_isRadical J
    suffices hKmap : (K.map ι).IsRadical by
      exact hKmap.radical_le_iff.mpr hI_le
    let R := MvPolynomial (Fin n) ℚ ⧸ K
    have : IsReduced R := (Ideal.isRadical_iff_quotient_reduced K).mp hK
    have : IsReduced (ℂ ⊗[ℚ] R) := isReduced_complex_tensor R
    let Φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ ⊗[ℚ] R :=
      MvPolynomial.aeval (fun i => (1 : ℂ) ⊗ₜ[ℚ] Ideal.Quotient.mk K (MvPolynomial.X i))
    have hΦ_comp : ∀ f : MvPolynomial (Fin n) ℚ,
        Φ (ι f) = (1 : ℂ) ⊗ₜ[ℚ] Ideal.Quotient.mk K f := by
      intro f
      induction f using MvPolynomial.induction_on with
      | C q =>
        simp only [ι, Φ, MvPolynomial.map_C, MvPolynomial.aeval_C]
        change algebraMap ℂ (ℂ ⊗[ℚ] R) (algebraMap ℚ ℂ q) =
          (1 : ℂ) ⊗ₜ[ℚ] Ideal.Quotient.mk K (MvPolynomial.C q)
        rw [← IsScalarTower.algebraMap_apply ℚ ℂ (ℂ ⊗[ℚ] R) q,
          Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
          ← TensorProduct.tmul_smul, ← Algebra.algebraMap_eq_smul_one]
        rfl
      | add f g hf hg =>
        simp only [map_add, hf, hg, TensorProduct.tmul_add]
      | mul_X f i hf =>
        simp only [map_mul, ι, MvPolynomial.map_X, hf, Φ, MvPolynomial.aeval_X,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hker : RingHom.ker Φ.toRingHom = K.map ι := by
      apply le_antisymm
      · intro f hf
        rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
        let ι_idx := Module.Free.ChooseBasisIndex ℚ ℂ
        let b : Module.Basis ι_idx ℚ ℂ := Module.Free.chooseBasis ℚ ℂ
        let s : Finset ι_idx := f.support.biUnion fun μ => (b.repr (f.coeff μ)).support
        let fα : ι_idx → MvPolynomial (Fin n) ℚ := fun α =>
          ∑ μ ∈ f.support, MvPolynomial.monomial μ (b.repr (f.coeff μ) α)
        have hf_eq : f = ∑ α ∈ s, MvPolynomial.C (b α) * ι (fα α) := by
          ext μ
          rw [MvPolynomial.coeff_sum]
          by_cases hμ : μ ∈ f.support
          · have hsub : (b.repr (f.coeff μ)).support ⊆ s :=
              Finset.subset_biUnion_of_mem (fun μ => (b.repr (f.coeff μ)).support) hμ
            have hsum_coeff : (∑ α ∈ s, (MvPolynomial.C (b α) * ι (fα α)).coeff μ) =
                ∑ α ∈ s, (b.repr (f.coeff μ) α) • b α := by
              refine Finset.sum_congr rfl fun α _ => ?_
              dsimp only [ι, fα]
              rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
                MvPolynomial.coeff_sum, Finset.sum_eq_single μ]
              · simp [Algebra.smul_def, mul_comm]
              · intro ν _ hνμ
                simp [MvPolynomial.coeff_monomial, hνμ]
              · intro habs
                exact absurd hμ habs
            rw [hsum_coeff, ← Finset.sum_subset hsub (fun α _ hα => by
              simp [Finsupp.notMem_support_iff.mp hα])]
            symm
            change (b.repr (f.coeff μ)).sum (fun α c => c • b α) = f.coeff μ
            rw [← Finsupp.linearCombination_apply]
            exact b.linearCombination_repr (f.coeff μ)
          · have h0 : f.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
            rw [h0]
            symm
            refine Finset.sum_eq_zero fun α _ => ?_
            dsimp only [ι, fα]
            rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
              MvPolynomial.coeff_sum, Finset.sum_eq_zero, map_zero, mul_zero]
            intro ν hν
            have hνμ : ν ≠ μ := fun h => hμ (h ▸ hν)
            simp [MvPolynomial.coeff_monomial, hνμ]
        have hΦf : Φ f = ∑ α ∈ s, (b α) ⊗ₜ[ℚ] Ideal.Quotient.mk K (fα α) := by
          nth_rw 1 [hf_eq]
          rw [map_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [map_mul, hΦ_comp]
          have hC : Φ (MvPolynomial.C (b α)) = (b α) ⊗ₜ[ℚ] (1 : R) := by
            simp [Φ, Algebra.TensorProduct.algebraMap_apply]
          rw [hC, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [hf] at hΦf
        let eLin := TensorProduct.equivFinsuppOfBasisLeft (R := ℚ) b (N := R)
        have he0 : eLin (∑ α ∈ s, (b α) ⊗ₜ[ℚ] Ideal.Quotient.mk K (fα α)) = 0 := by
          rw [← hΦf, map_zero]
        rw [map_sum] at he0
        have hfα_mem : ∀ α ∈ s, fα α ∈ K := by
          intro α hα
          have happly := DFunLike.congr_fun he0 α
          simp only [eLin, Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_finsetSum,
            Finset.sum_apply, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
            Module.Basis.repr_self, Finsupp.single_apply] at happly
          rw [Finset.sum_eq_single α] at happly
          · simp only [↓reduceIte, one_smul] at happly
            exact Ideal.Quotient.eq_zero_iff_mem.mp happly
          · intro β _ hβα
            simp [hβα]
          · intro habs
            exact absurd hα habs
        rw [hf_eq]
        exact Ideal.sum_mem _ fun α hα =>
          Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem ι (hfα_mem α hα))
      · rw [Ideal.map_le_iff_le_comap]
        intro f hf
        rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          hΦ_comp, Ideal.Quotient.eq_zero_iff_mem.mpr hf, TensorProduct.tmul_zero]
    intro x ⟨m, hm⟩
    rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine IsReduced.eq_zero (Φ x) ⟨m, ?_⟩
    rw [← map_pow]
    change x ^ m ∈ RingHom.ker Φ.toRingHom
    rw [hker]
    exact hm
  exact le_antisymm h_le2 h_le1
