import OMAStatements.S_mo_62145

open OMA.S_mo_62145

namespace OMA.P_mo_62145

noncomputable section

private def ev1 : R →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) 1

private lemma ev1_T (n : ℤ) : ev1 (LaurentPolynomial.T n) = 1 := by simp [ev1]
private lemma ev1_C (c : ℂ) : ev1 (LaurentPolynomial.C c) = c := by simp [ev1]

private def EvalR : Type := LaurentPolynomial ℂ
private instance : CommRing EvalR := inferInstanceAs (CommRing R)

private def toR : EvalR →+* R where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def ofR : R →+* EvalR where
  toFun x := x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma toR_ofR (x : R) : toR (ofR x) = x := rfl

private def baseEv : R →+* EvalR where
  toFun r := ofR (LaurentPolynomial.C (ev1 r))
  map_one' := by simp [ev1]
  map_mul' a b := by simp [map_mul]
  map_zero' := by simp
  map_add' a b := by simp [map_add]

private instance : Algebra R EvalR := RingHom.toAlgebra baseEv

private def phiGen (g : Gen) : EvalR :=
  match g with
  | Gen.L => ofR 1
  | Gen.Linv => ofR 1
  | Gen.M => ofR (LaurentPolynomial.T 1)
  | Gen.Minv => ofR (LaurentPolynomial.T (-1))

private def phiFree : FreeAlgebra R Gen →ₐ[R] EvalR := FreeAlgebra.lift R phiGen

private def phi : TAlg →+* R :=
  toR.comp (RingQuot.liftAlgHom R
    ⟨phiFree, by
      intro u v h
      cases h with
      | L_Linv => simp [phiFree, phiGen]
      | Linv_L => simp [phiFree, phiGen]
      | M_Minv =>
        simp only [phiFree, map_mul, FreeAlgebra.lift_ι_apply, phiGen, map_one]
        rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
      | Minv_M =>
        simp only [phiFree, map_mul, FreeAlgebra.lift_ι_apply, phiGen, map_one]
        rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
      | comm =>
        simp only [phiFree, map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, phiGen,
          Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        change ofR 1 * ofR (LaurentPolynomial.T 1) =
          ofR (LaurentPolynomial.C (ev1 (LaurentPolynomial.T 1))) *
            (ofR (LaurentPolynomial.T 1) * ofR 1)
        rw [ev1_T]; simp⟩).toRingHom

private def psiGen (g : Gen) : EvalR :=
  match g with
  | Gen.L => ofR (LaurentPolynomial.T 1)
  | Gen.Linv => ofR (LaurentPolynomial.T (-1))
  | Gen.M => ofR 1
  | Gen.Minv => ofR 1

private def psiFree : FreeAlgebra R Gen →ₐ[R] EvalR := FreeAlgebra.lift R psiGen

private def psiL : TAlg →+* R :=
  toR.comp (RingQuot.liftAlgHom R
    ⟨psiFree, by
      intro u v h
      cases h with
      | L_Linv =>
        simp only [psiFree, map_mul, FreeAlgebra.lift_ι_apply, psiGen, map_one]
        rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
      | Linv_L =>
        simp only [psiFree, map_mul, FreeAlgebra.lift_ι_apply, psiGen, map_one]
        rw [← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one]
      | M_Minv => simp [psiFree, psiGen]
      | Minv_M => simp [psiFree, psiGen]
      | comm =>
        simp only [psiFree, map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply, psiGen,
          Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        change ofR (LaurentPolynomial.T 1) * ofR 1 =
          ofR (LaurentPolynomial.C (ev1 (LaurentPolynomial.T 1))) *
            (ofR 1 * ofR (LaurentPolynomial.T 1))
        rw [ev1_T]; simp⟩).toRingHom

private lemma phi_gen (g : Gen) : phi (gen g) = toR (phiGen g) := by
  unfold phi gen
  simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [phiFree]; rfl

private lemma psiL_gen (g : Gen) : psiL (gen g) = toR (psiGen g) := by
  unfold psiL gen
  simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply]
  erw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [psiFree]; rfl

private lemma phi_algebraMap (r : R) : phi (algebraMap R TAlg r) = LaurentPolynomial.C (ev1 r) := by
  unfold phi
  simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
    AlgHom.commutes]
  rfl

private lemma psiL_algebraMap (r : R) : psiL (algebraMap R TAlg r) = LaurentPolynomial.C (ev1 r) := by
  unfold psiL
  simp only [RingHom.coe_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply,
    AlgHom.commutes]
  rfl

private lemma ev1_phi_eq_ev1_psiL (P : TAlg) : ev1 (phi P) = ev1 (psiL P) := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R Rel P
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, phi_algebraMap, psiL_algebraMap]
  | grade1 g =>
    change ev1 (phi (gen g)) = ev1 (psiL (gen g))
    cases g <;> simp [phi_gen, psiL_gen, phiGen, psiGen, toR_ofR, ev1_T]
  | mul a b ha hb => simp only [map_mul] at ha hb ⊢; rw [ha, hb]
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]

private def sigmaGen (g : Gen) : TAlg :=
  match g with
  | Gen.L => gen Gen.Linv
  | Gen.Linv => gen Gen.L
  | Gen.M => gen Gen.Minv
  | Gen.Minv => gen Gen.M

private lemma gen_L_mul_Linv : gen Gen.L * gen Gen.Linv = 1 := by
  simpa [gen] using RingQuot.mkAlgHom_rel R Rel.L_Linv
private lemma gen_Linv_mul_L : gen Gen.Linv * gen Gen.L = 1 := by
  simpa [gen] using RingQuot.mkAlgHom_rel R Rel.Linv_L
private lemma gen_M_mul_Minv : gen Gen.M * gen Gen.Minv = 1 := by
  simpa [gen] using RingQuot.mkAlgHom_rel R Rel.M_Minv
private lemma gen_Minv_mul_M : gen Gen.Minv * gen Gen.M = 1 := by
  simpa [gen] using RingQuot.mkAlgHom_rel R Rel.Minv_M
private lemma gen_comm :
    gen Gen.L * gen Gen.M = (LaurentPolynomial.T 1 : R) • (gen Gen.M * gen Gen.L) := by
  simpa [gen] using RingQuot.mkAlgHom_rel R Rel.comm

private def sigma : TAlg →ₐ[R] TAlg :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R sigmaGen, by
      intro u v h
      cases h with
      | L_Linv => simpa [sigmaGen] using gen_Linv_mul_L
      | Linv_L => simpa [sigmaGen] using gen_L_mul_Linv
      | M_Minv => simpa [sigmaGen] using gen_Minv_mul_M
      | Minv_M => simpa [sigmaGen] using gen_M_mul_Minv
      | comm =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply, sigmaGen]
        have hstep : gen Gen.M * gen Gen.Linv =
            (LaurentPolynomial.T 1 : R) • (gen Gen.Linv * gen Gen.M) := by
          calc gen Gen.M * gen Gen.Linv
              = gen Gen.Linv * (gen Gen.L * gen Gen.M) * gen Gen.Linv := by
                simp only [← mul_assoc, gen_Linv_mul_L, one_mul]
            _ = gen Gen.Linv * ((LaurentPolynomial.T 1 : R) • (gen Gen.M * gen Gen.L)) * gen Gen.Linv := by
                rw [gen_comm]
            _ = (LaurentPolynomial.T 1 : R) • (gen Gen.Linv * gen Gen.M * (gen Gen.L * gen Gen.Linv)) := by
                simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
            _ = (LaurentPolynomial.T 1 : R) • (gen Gen.Linv * gen Gen.M) := by
                rw [gen_L_mul_Linv, mul_one]
        calc gen Gen.Linv * gen Gen.Minv
            = gen Gen.Minv * (gen Gen.M * gen Gen.Linv) * gen Gen.Minv := by
              simp only [← mul_assoc, gen_Minv_mul_M, one_mul]
          _ = gen Gen.Minv * ((LaurentPolynomial.T 1 : R) • (gen Gen.Linv * gen Gen.M)) * gen Gen.Minv := by
              rw [hstep]
          _ = (LaurentPolynomial.T 1 : R) • (gen Gen.Minv * gen Gen.Linv * (gen Gen.M * gen Gen.Minv)) := by
              simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
          _ = (LaurentPolynomial.T 1 : R) • (gen Gen.Minv * gen Gen.Linv) := by
              rw [gen_M_mul_Minv, mul_one]⟩

private lemma sigma_gen (g : Gen) : sigma (gen g) = sigmaGen g := by
  unfold sigma gen; erw [RingQuot.liftAlgHom_mkAlgHom_apply]; simp

private lemma sigma_Lpow (x : ℤ) : sigma (Lpow x) = Lpow (-x) := by
  unfold Lpow; split_ifs with h1 h2
  · have : x = 0 := by omega
    subst this; simp [map_one]
  · simp [map_pow, sigma_gen, sigmaGen]
  · simp [map_pow, sigma_gen, sigmaGen]
  · have : x = 0 := by omega
    subst this; simp [map_one]

private lemma sigma_Mpow (y : ℤ) : sigma (Mpow y) = Mpow (-y) := by
  unfold Mpow; split_ifs with h1 h2
  · have : y = 0 := by omega
    subst this; simp [map_one]
  · simp [map_pow, sigma_gen, sigmaGen]
  · simp [map_pow, sigma_gen, sigmaGen]
  · have : y = 0 := by omega
    subst this; simp [map_one]

private lemma sigma_eq_self_of_mem_Tsym {P : TAlg} (hP : P ∈ Tsym) : sigma P = P := by
  unfold Tsym at hP
  refine Algebra.adjoin_induction ?_ (fun r => sigma.commutes r)
    (fun _ _ _ _ hx hy => by rw [map_add, hx, hy])
    (fun _ _ _ _ hx hy => by rw [map_mul, hx, hy]) hP
  rintro _ ⟨a, x, y, rfl⟩
  simp only [map_smul, map_add, map_mul, sigma_Lpow, sigma_Mpow, neg_neg]
  rw [add_comm]

private def uTinv : Rˣ where
  val := LaurentPolynomial.T (-1)
  inv := LaurentPolynomial.T 1
  val_inv := by rw [← LaurentPolynomial.T_add]; simp [LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add]; simp [LaurentPolynomial.T_zero]

private def flip : R →+* R := LaurentPolynomial.eval₂ LaurentPolynomial.C uTinv

private lemma flip_T (n : ℤ) : flip (LaurentPolynomial.T n) = LaurentPolynomial.T (-n) := by
  unfold flip; rw [LaurentPolynomial.eval₂_T]
  change (uTinv ^ n).val = LaurentPolynomial.T (-n)
  induction n using Int.induction_on with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, ih]
    change LaurentPolynomial.T (-↑k) * LaurentPolynomial.T (-1) = LaurentPolynomial.T (-(↑k + 1))
    rw [← LaurentPolynomial.T_add]; congr 1; omega
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ih]
    change LaurentPolynomial.T (-(-↑k)) * LaurentPolynomial.T 1 = LaurentPolynomial.T (-(-↑k - 1))
    rw [← LaurentPolynomial.T_add]; congr 1; omega

private lemma flip_C (c : ℂ) : flip (LaurentPolynomial.C c) = LaurentPolynomial.C c := by simp [flip]

private lemma phi_sigma (P : TAlg) : phi (sigma P) = flip (phi P) := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R Rel P
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, phi_algebraMap, flip_C]
  | grade1 g =>
    change phi (sigma (gen g)) = flip (phi (gen g))
    rw [sigma_gen]
    cases g <;> simp [sigmaGen, phi_gen, phiGen, toR_ofR, flip_T]
  | mul a b ha hb => simp only [map_mul] at ha hb ⊢; rw [ha, hb]
  | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]

private lemma T1_sub_one_dvd_T_sub_one (n : ℤ) :
    LaurentPolynomial.T 1 - 1 ∣ (LaurentPolynomial.T n : R) - 1 := by
  induction n using Int.induction_on with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k ih =>
    have h : (LaurentPolynomial.T (↑k + 1) : R) - 1 =
        LaurentPolynomial.T ↑k * (LaurentPolynomial.T 1 - 1) + (LaurentPolynomial.T ↑k - 1) := by
      rw [mul_sub, mul_one, ← LaurentPolynomial.T_add]; ring
    rw [h]; exact dvd_add (dvd_mul_left _ _) ih
  | pred k ih =>
    have h : (LaurentPolynomial.T (-↑k - 1) : R) - 1 =
        -LaurentPolynomial.T (-↑k - 1) * (LaurentPolynomial.T 1 - 1) +
          (LaurentPolynomial.T (-↑k) - 1) := by
      rw [neg_mul, mul_sub, mul_one, ← LaurentPolynomial.T_add]
      rw [show (-↑k - 1 : ℤ) + 1 = -↑k by omega]; ring
    rw [h]; exact dvd_add (dvd_mul_left _ _) ih

private lemma mem_span_sq_of_flip_eq_of_ev1_eq_zero {p : R} (hflip : flip p = p)
    (hev : ev1 p = 0) : p ∈ Ideal.span {((LaurentPolynomial.T 1 : R) - 1) ^ 2} := by
  have hmain : ∀ q : R, q + flip q - LaurentPolynomial.C (2 * ev1 q) ∈
      Ideal.span {((LaurentPolynomial.T 1 : R) - 1) ^ 2} := by
    intro q
    induction q using LaurentPolynomial.induction_on' with
    | add a b ha hb =>
      have h : (a + b) + flip (a + b) - LaurentPolynomial.C (2 * ev1 (a + b)) =
          (a + flip a - LaurentPolynomial.C (2 * ev1 a)) +
            (b + flip b - LaurentPolynomial.C (2 * ev1 b)) := by
        simp only [map_add, mul_add]; ring
      rw [h]; exact Ideal.add_mem _ ha hb
    | C_mul_T n a =>
      have h : LaurentPolynomial.C a * LaurentPolynomial.T n +
            flip (LaurentPolynomial.C a * LaurentPolynomial.T n) -
            LaurentPolynomial.C (2 * ev1 (LaurentPolynomial.C a * LaurentPolynomial.T n)) =
          LaurentPolynomial.C a * LaurentPolynomial.T (-n) * ((LaurentPolynomial.T n - 1 : R) ^ 2) := by
        simp only [map_mul, flip_C, flip_T, ev1_C, ev1_T, mul_one]
        have heq1 : LaurentPolynomial.T (-n) * (LaurentPolynomial.T n - 1 : R) ^ 2 =
            LaurentPolynomial.T n + LaurentPolynomial.T (-n) - 2 := by
          have hpow : (LaurentPolynomial.T n : R) ^ 2 = LaurentPolynomial.T (n + n) := by
            rw [sq, ← LaurentPolynomial.T_add]
          calc LaurentPolynomial.T (-n) * (LaurentPolynomial.T n - 1 : R) ^ 2
              = LaurentPolynomial.T (-n) * (LaurentPolynomial.T (n + n) - 2 * LaurentPolynomial.T n + 1) := by
                rw [sub_sq, one_pow, mul_one, hpow]
            _ = LaurentPolynomial.T (-n) * LaurentPolynomial.T (n + n) -
                  2 * (LaurentPolynomial.T (-n) * LaurentPolynomial.T n) + LaurentPolynomial.T (-n) := by ring
            _ = LaurentPolynomial.T n + LaurentPolynomial.T (-n) - 2 := by
                simp only [← LaurentPolynomial.T_add]
                rw [show -n + (n + n) = n by omega, show -n + n = 0 by omega, LaurentPolynomial.T_zero]
                ring
        rw [mul_assoc, heq1, map_ofNat]
        ring
      rw [h]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr
        (pow_dvd_pow_of_dvd (T1_sub_one_dvd_T_sub_one n) 2))
  have hp := hmain p
  rw [hflip, hev, mul_zero, map_zero, sub_zero] at hp
  have h2 : p = LaurentPolynomial.C (1 / 2 : ℂ) * (p + p) := by
    have : LaurentPolynomial.C (1 / 2 : ℂ) * (2 : R) = 1 := by
      rw [← map_ofNat LaurentPolynomial.C 2, ← map_mul]; norm_num
    calc p = 1 * p := (one_mul p).symm
      _ = LaurentPolynomial.C (1 / 2 : ℂ) * 2 * p := by rw [this]
      _ = LaurentPolynomial.C (1 / 2 : ℂ) * (p + p) := by ring
  rw [h2]; exact Ideal.mul_mem_left _ _ hp

private def evalSeq (g : ℤ → R) : ℤ → ℂ := fun i => ev1 (g i)

private def shiftOp : Module.End ℂ (ℤ → ℂ) where
  toFun g i := g (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def shiftInvOp : Module.End ℂ (ℤ → ℂ) where
  toFun g i := g (i - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def uShift : (Module.End ℂ (ℤ → ℂ))ˣ where
  val := shiftOp
  inv := shiftInvOp
  val_inv := by ext g i; simp [shiftOp, shiftInvOp]
  inv_val := by ext g i; simp [shiftOp, shiftInvOp]

private def shiftZpow : Multiplicative ℤ →* Module.End ℂ (ℤ → ℂ) where
  toFun n := (uShift ^ (Multiplicative.toAdd n)).val
  map_one' := by simp
  map_mul' a b := by simp [toAdd_mul, zpow_add]

private def shiftAct : R →+* Module.End ℂ (ℤ → ℂ) :=
  AddMonoidAlgebra.liftNCRingHom (algebraMap ℂ (Module.End ℂ (ℤ → ℂ))) shiftZpow
    (fun c n => by
      change Commute (algebraMap ℂ (Module.End ℂ (ℤ → ℂ)) c) _
      exact Algebra.commutes c _)

private lemma shiftAct_C_mul_T (c : ℂ) (n : ℤ) (g : ℤ → ℂ) (i : ℤ) :
    shiftAct (LaurentPolynomial.C c * LaurentPolynomial.T n) g i = c * g (i + n) := by
  have hsingle : LaurentPolynomial.C c * LaurentPolynomial.T n =
      (AddMonoidAlgebra.single n c : R) := (LaurentPolynomial.single_eq_C_mul_T c n).symm
  rw [hsingle, shiftAct, AddMonoidAlgebra.liftNCRingHom_single]
  clear hsingle
  simp only [Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
    Module.End.one_apply, Pi.smul_apply, smul_eq_mul, shiftZpow, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd]
  congr 1
  induction n using Int.induction_on generalizing g i with
  | zero => simp
  | succ k ih =>
    rw [zpow_add, zpow_one, Units.val_mul, Module.End.mul_apply]
    change (uShift ^ (k : ℤ)).val (shiftOp g) i = g (i + (↑k + 1))
    rw [ih (shiftOp g) i]; simp [shiftOp]; ring_nf
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, Module.End.mul_apply]
    change (uShift ^ (-k : ℤ)).val (shiftInvOp g) i = g (i + (-↑k - 1))
    rw [ih (shiftInvOp g) i]; simp [shiftInvOp]; ring_nf

private lemma shiftAct_p_apply (p : R) (g : ℤ → ℂ) (i : ℤ) :
    shiftAct p g i = ∑ n ∈ p.coeff.support, p.coeff n * g (i + n) := by
  have hp : p = ∑ n ∈ p.coeff.support, LaurentPolynomial.C (p.coeff n) * LaurentPolynomial.T n := by
    ext a
    simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_sum]
    rw [Finset.sum_apply', Finset.sum_eq_single a]
    · change p.coeff a = (Finsupp.single a (p.coeff a)) a
      simp
    · intro b _ hb
      change (Finsupp.single b (p.coeff b)) a = 0
      simp [Finsupp.single_eq_of_ne hb.symm]
    · intro ha
      change (Finsupp.single a (p.coeff a)) a = 0
      simp [Finsupp.notMem_support_iff.mp ha]
  conv_lhs => rw [hp]
  rw [map_sum]
  simp only [LinearMap.sum_apply, Finset.sum_apply, shiftAct_C_mul_T]

private lemma evalSeq_act (Q : TAlg) (f : ℤ → R) :
    evalSeq (act Q f) = shiftAct (psiL Q) (evalSeq f) := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective R Rel Q
  induction x using FreeAlgebra.induction generalizing f with
  | grade0 r =>
    rw [AlgHom.commutes]
    ext i
    have hact : act (algebraMap R TAlg r) f = r • f := by simp [act, AlgHom.commutes]
    rw [hact]
    simp only [evalSeq, Pi.smul_apply, smul_eq_mul, map_mul, psiL_algebraMap]
    have h1 := shiftAct_C_mul_T (ev1 r) 0 (evalSeq f) i
    rw [LaurentPolynomial.T_zero, mul_one, add_zero] at h1
    rw [h1]; rfl
  | grade1 g =>
    change evalSeq (act (gen g) f) = shiftAct (psiL (gen g)) (evalSeq f)
    ext i
    have hact : act (gen g) f = opGen g f := by
      unfold act actionHom gen; erw [RingQuot.liftAlgHom_mkAlgHom_apply]; simp [actionFree]
    rw [hact, psiL_gen]
    cases g with
    | L =>
      simp only [opGen, L_op, LinearMap.coe_mk, AddHom.coe_mk, psiGen, toR_ofR]
      have h1 := shiftAct_C_mul_T 1 1 (evalSeq f) i
      simp only [map_one, one_mul] at h1
      exact h1.symm
    | Linv =>
      simp only [opGen, Linv_op, LinearMap.coe_mk, AddHom.coe_mk, psiGen, toR_ofR]
      have h1 := shiftAct_C_mul_T 1 (-1) (evalSeq f) i
      simp only [map_one, one_mul] at h1
      rw [h1]
      simp only [evalSeq]
      rfl
    | M =>
      simp only [opGen, M_op, LinearMap.coe_mk, AddHom.coe_mk, evalSeq, psiGen,
        map_mul, ev1_T, one_mul, map_one, Module.End.one_apply]
    | Minv =>
      simp only [opGen, Minv_op, LinearMap.coe_mk, AddHom.coe_mk, evalSeq, psiGen,
        map_mul, ev1_T, one_mul, map_one, Module.End.one_apply]
  | mul a b ha hb =>
    have hm : act (RingQuot.mkAlgHom R Rel (a * b)) f =
        act (RingQuot.mkAlgHom R Rel a) (act (RingQuot.mkAlgHom R Rel b) f) := by
      simp [act, map_mul, Module.End.mul_apply]
    rw [hm, ha, hb]; simp only [map_mul, Module.End.mul_apply]
  | add a b ha hb =>
    have hadd : act (RingQuot.mkAlgHom R Rel (a + b)) f =
        act (RingQuot.mkAlgHom R Rel a) f + act (RingQuot.mkAlgHom R Rel b) f := by
      simp [act, map_add, LinearMap.add_apply]
    rw [hadd]; ext i
    simp only [evalSeq, Pi.add_apply, map_add]
    have ha' := congrFun (ha f) i
    have hb' := congrFun (hb f) i
    simp only [evalSeq] at ha' hb'
    rw [ha', hb']; simp [LinearMap.add_apply]

private def sumT (n : ℕ) : R :=
  ∑ j ∈ Finset.Ico (-(n : ℤ)) (n : ℤ), LaurentPolynomial.T j

private lemma T1_sub_one_mul_sumT (n : ℕ) :
    (LaurentPolynomial.T 1 - 1) * sumT n = LaurentPolynomial.T n - LaurentPolynomial.T (-n) := by
  induction n with
  | zero => simp [sumT]
  | succ k ih =>
    have hsplit : Finset.Ico (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-(k : ℤ) - 1) (insert (k : ℤ) (Finset.Ico (-(k : ℤ)) (k : ℤ))) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot1 : (k : ℤ) ∉ Finset.Ico (-(k : ℤ)) (k : ℤ) := by simp [Finset.mem_Ico]
    have hnot2 : (-(k : ℤ) - 1) ∉ insert (k : ℤ) (Finset.Ico (-(k : ℤ)) (k : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    unfold sumT
    rw [hsplit, Finset.sum_insert hnot2, Finset.sum_insert hnot1]
    change (LaurentPolynomial.T 1 - 1) *
        (LaurentPolynomial.T (-↑k - 1) + (LaurentPolynomial.T ↑k + sumT k)) = _
    rw [mul_add, mul_add, ih]
    simp only [sub_mul, one_mul, ← LaurentPolynomial.T_add]
    rw [show (1 : ℤ) + (-↑k - 1) = -↑k by omega, show (1 : ℤ) + ↑k = ↑(k + 1) by omega,
      show -((k + 1 : ℕ) : ℤ) = -↑k - 1 by omega]
    ring

private lemma ev1_sumT (n : ℕ) : ev1 (sumT n) = (2 * n : ℂ) := by
  unfold sumT; rw [map_sum]
  simp only [ev1_T, Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
  rw [show ((n : ℤ) - -(n : ℤ)).toNat = 2 * n by omega]; push_cast; ring

private def aSeq : ℕ → R
  | 0 => 1
  | 1 => -1 - sumT 1
  | k + 2 => aSeq k - sumT (2 * k + 3) * aSeq (k + 1)

private def bSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | k + 2 => bSeq k + 2 * (2 * k + 3) * bSeq (k + 1)

private lemma ev1_aSeq (k : ℕ) : ev1 (aSeq k) = ((-1 : ℂ) ^ k) * (bSeq k : ℂ) := by
  match k with
  | 0 => simp [aSeq, bSeq]
  | 1 => simp only [aSeq, bSeq, map_sub, map_neg, map_one, ev1_sumT]; push_cast; ring
  | k + 2 =>
    have ih0 := ev1_aSeq k; have ih1 := ev1_aSeq (k + 1)
    simp only [aSeq, bSeq, map_sub, map_mul, ih0, ih1, ev1_sumT]; push_cast
    rw [pow_succ, pow_succ]; ring

private lemma bSeq_pos (k : ℕ) : 1 ≤ bSeq k := by
  match k with
  | 0 => simp [bSeq]
  | 1 => simp [bSeq]
  | k + 2 => have h0 := bSeq_pos k; simp only [bSeq]; omega

private lemma bSeq_step (k : ℕ) : 2 * (2 * k + 1) * bSeq k ≤ bSeq (k + 1) := by
  match k with
  | 0 => simp [bSeq]
  | k + 1 => simp only [bSeq]; nlinarith

private lemma bSeq_mono {m n : ℕ} (h : m ≤ n) : bSeq m ≤ bSeq n := by
  induction h with
  | refl => exact le_rfl
  | @step n' _ ih => exact ih.trans (by nlinarith [bSeq_step n', bSeq_pos n'])

private def fEx (i : ℤ) : R :=
  if i % 2 = 0 then 0
  else if 0 ≤ i then aSeq ((i - 1) / 2).toNat
  else -aSeq ((-i - 1) / 2).toNat

private lemma fEx_odd (i : ℤ) : fEx i = -fEx (-i) := by
  unfold fEx
  by_cases he : i % 2 = 0
  · rw [if_pos he, if_pos (by omega : (-i) % 2 = 0), neg_zero]
  · rw [if_neg he, if_neg (by omega : (-i) % 2 ≠ 0)]
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · rw [if_neg (not_le.mpr hi), if_pos (neg_nonneg.mpr hi.le)]
    · omega
    · rw [if_pos hi.le, if_neg (not_le.mpr (neg_lt_zero.mpr hi)), neg_neg, neg_neg]

private lemma fEx_even_eq_zero {i : ℤ} (h : i % 2 = 0) : fEx i = 0 := by simp [fEx, h]

private lemma fEx_pos_odd (k : ℕ) : fEx (2 * (k : ℤ) + 1) = aSeq k := by
  unfold fEx
  rw [if_neg (by omega : (2 * (k : ℤ) + 1) % 2 ≠ 0),
    if_pos (by omega : (0 : ℤ) ≤ 2 * (k : ℤ) + 1),
    show ((2 * (k : ℤ) + 1 - 1) / 2).toNat = k by omega]

private lemma act_QEx_eq_zero :
    act ((gen Gen.M - gen Gen.Minv) +
      (LaurentPolynomial.T 1 - 1 : R) • (Lpow 2 - Lpow (-2))) fEx = 0 := by
  have hact_g : ∀ g f, act (gen g) f = opGen g f := fun g f => by
    unfold act actionHom gen; erw [RingQuot.liftAlgHom_mkAlgHom_apply]; simp [actionFree]
  have hL2 : act (Lpow 2) fEx = fun i => fEx (i + 2) := by
    have : Lpow 2 = gen Gen.L * gen Gen.L := by simp [Lpow, sq]
    rw [this, act, map_mul, Module.End.mul_apply]
    change act (gen Gen.L) (act (gen Gen.L) fEx) = _
    rw [hact_g, hact_g]; funext i; simp [opGen, L_op, add_assoc]
  have hLm2 : act (Lpow (-2)) fEx = fun i => fEx (i - 2) := by
    have : Lpow (-2) = gen Gen.Linv * gen Gen.Linv := by simp [Lpow, sq]
    rw [this, act, map_mul, Module.End.mul_apply]
    change act (gen Gen.Linv) (act (gen Gen.Linv) fEx) = _
    rw [hact_g, hact_g]; funext i; simp [opGen, Linv_op]; ring_nf
  have hpos : ∀ i : ℤ, 0 ≤ i →
      (LaurentPolynomial.T i - LaurentPolynomial.T (-i)) * fEx i +
        (LaurentPolynomial.T 1 - 1) * (fEx (i + 2) - fEx (i - 2)) = 0 := by
    intro i hi
    by_cases he : i % 2 = 0
    · simp [fEx_even_eq_zero he, fEx_even_eq_zero (by omega : (i + 2) % 2 = 0),
        fEx_even_eq_zero (by omega : (i - 2) % 2 = 0)]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = 2 * (k : ℤ) + 1 := ⟨((i - 1) / 2).toNat, by omega⟩
      rcases k with _ | _ | k
      · have hp0 : fEx 1 = aSeq 0 := by simpa using fEx_pos_odd 0
        have hp1 : fEx 3 = aSeq 1 := by simpa using fEx_pos_odd 1
        have hsum1 : (LaurentPolynomial.T 1 : R) - LaurentPolynomial.T (-1) =
            (LaurentPolynomial.T 1 - 1) * sumT 1 := by
          simpa using (T1_sub_one_mul_sumT 1).symm
        rw [Nat.cast_zero, mul_zero, zero_add, show (1 : ℤ) - 2 = -1 by omega,
          show (1 : ℤ) + 2 = 3 by omega, fEx_odd (-1), neg_neg, hp0, hp1, hsum1]
        simp only [aSeq]; ring
      · rw [show (2 * ((1 : ℕ) : ℤ) + 1 - 2 : ℤ) = 2 * ((0 : ℕ) : ℤ) + 1 by omega,
          show (2 * ((1 : ℕ) : ℤ) + 1 + 2 : ℤ) = 2 * ((2 : ℕ) : ℤ) + 1 by omega,
          fEx_pos_odd 1, fEx_pos_odd 2, fEx_pos_odd 0,
          show (2 * ((1 : ℕ) : ℤ) + 1 : ℤ) = ((2 * 0 + 3 : ℕ) : ℤ) by omega,
          (T1_sub_one_mul_sumT (2 * 0 + 3)).symm]
        simp only [aSeq]; ring
      · rw [show (2 * ((k + 2 : ℕ) : ℤ) + 1 - 2 : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) + 1 by omega,
          show (2 * ((k + 2 : ℕ) : ℤ) + 1 + 2 : ℤ) = 2 * ((k + 3 : ℕ) : ℤ) + 1 by omega,
          fEx_pos_odd (k + 2), fEx_pos_odd (k + 3), fEx_pos_odd (k + 1),
          show (2 * ((k + 2 : ℕ) : ℤ) + 1 : ℤ) = ((2 * (k + 1) + 3 : ℕ) : ℤ) by omega,
          (T1_sub_one_mul_sumT (2 * (k + 1) + 3)).symm]
        simp only [aSeq]; ring
  funext i
  have hact_eq : (act ((gen Gen.M - gen Gen.Minv) +
        (LaurentPolynomial.T 1 - 1 : R) • (Lpow 2 - Lpow (-2))) fEx) i =
      (LaurentPolynomial.T i - LaurentPolynomial.T (-i)) * fEx i +
        (LaurentPolynomial.T 1 - 1) * (fEx (i + 2) - fEx (i - 2)) := by
    have hsub1 : actionHom (gen Gen.M - gen Gen.Minv) =
        actionHom (gen Gen.M) - actionHom (gen Gen.Minv) := map_sub actionHom _ _
    have hsub2 : actionHom (Lpow 2 - Lpow (-2)) =
        actionHom (Lpow 2) - actionHom (Lpow (-2)) := map_sub actionHom _ _
    have : act ((gen Gen.M - gen Gen.Minv) +
          (LaurentPolynomial.T 1 - 1 : R) • (Lpow 2 - Lpow (-2))) fEx =
        (act (gen Gen.M) fEx - act (gen Gen.Minv) fEx) +
          (LaurentPolynomial.T 1 - 1 : R) • (act (Lpow 2) fEx - act (Lpow (-2)) fEx) := by
      unfold act
      rw [map_add, map_smul, hsub1, hsub2]; rfl
    rw [this]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hact_g, hL2, hLm2,
      opGen, M_op, Minv_op, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  rw [hact_eq]
  simp only [Pi.zero_apply]
  rcases le_or_gt 0 i with hi | hi
  · exact hpos i hi
  · have hp := hpos (-i) (neg_nonneg.mpr hi.le)
    rw [neg_neg] at hp
    have h1 : fEx (-i + 2) = -fEx (i - 2) := by
      rw [show -i + 2 = -(i - 2) by omega, fEx_odd (i - 2), neg_neg]
    have h2 : fEx (-i - 2) = -fEx (i + 2) := by
      rw [show -i - 2 = -(i + 2) by omega, fEx_odd (i + 2), neg_neg]
    rw [fEx_odd i]; rw [h1, h2] at hp; linear_combination hp

private lemma shiftAct_eq_zero_imp_eq_zero {p : R}
    (hp : shiftAct p (evalSeq fEx) = 0) : p = 0 := by
  by_contra hne
  have hsupp : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun hc => hne (by ext a; simp [hc]))
  set nmax := p.coeff.support.max' hsupp
  have hcnmax : p.coeff nmax ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsupp)
  let C : ℝ := ∑ n ∈ p.coeff.support.erase nmax, ‖p.coeff n‖
  obtain ⟨K, hK_ineq, i, hi_eq, hi_pos⟩ : ∃ K : ℕ, C < ‖p.coeff nmax‖ * (2 * (2 * (K : ℝ) + 1)) ∧
      ∃ i : ℤ, i + nmax = 2 * (K + 1 : ℤ) + 1 ∧ ∀ n ∈ p.coeff.support, 0 < i + n := by
    obtain ⟨nmin, hnmin⟩ : ∃ nmin : ℤ, ∀ n ∈ p.coeff.support, nmin ≤ n :=
      ⟨p.coeff.support.min' hsupp, fun n hn => Finset.min'_le _ _ hn⟩
    obtain ⟨K1, hK1⟩ := exists_nat_gt (C / (4 * ‖p.coeff nmax‖))
    let K := max K1 (Int.natAbs (nmax - nmin) + 1)
    refine ⟨K, ?_, 2 * (K + 1 : ℤ) + 1 - nmax, by omega, ?_⟩
    · have hpos : 0 < ‖p.coeff nmax‖ := norm_pos_iff.mpr hcnmax
      have hK1' : C / (4 * ‖p.coeff nmax‖) < K := lt_of_lt_of_le hK1 (Nat.cast_le.mpr (le_max_left _ _))
      have h4 : C < 4 * ‖p.coeff nmax‖ * K := by rw [div_lt_iff₀ (by positivity)] at hK1'; linarith
      nlinarith
    · intro n hn
      have h1 := hnmin n hn
      have h2 := Int.le_natAbs (a := nmax - nmin)
      have h3 : Int.natAbs (nmax - nmin) + 1 ≤ K := le_max_right _ _
      omega
  have hval := congrFun hp i
  rw [shiftAct_p_apply] at hval; simp only [Pi.zero_apply] at hval
  have hnmax_mem : nmax ∈ p.coeff.support := Finset.max'_mem _ hsupp
  rw [← Finset.add_sum_erase _ _ hnmax_mem] at hval
  have hnorm_eq : ‖p.coeff nmax * evalSeq fEx (i + nmax)‖ = ‖p.coeff nmax‖ * (bSeq (K + 1) : ℝ) := by
    rw [hi_eq, norm_mul]; congr 1
    simp only [evalSeq]
    rw [show 2 * ((K : ℤ) + 1) + 1 = 2 * ((K + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      fEx_pos_odd, ev1_aSeq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast]
  have hother : ‖∑ n ∈ p.coeff.support.erase nmax, p.coeff n * evalSeq fEx (i + n)‖ ≤
      C * (bSeq K : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_mem := Finset.mem_of_mem_erase hn
    have hn_lt : n < nmax := lt_of_le_of_ne (Finset.le_max' _ _ hn_mem) (Finset.ne_of_mem_erase hn)
    have hpos_n := hi_pos n hn_mem
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases he : (i + n) % 2 = 0
    · simp only [evalSeq, fEx_even_eq_zero he, map_zero, norm_zero]; positivity
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, i + n = 2 * (m : ℤ) + 1 := ⟨((i + n - 1) / 2).toNat, by omega⟩
      have hm_le : m ≤ K := by omega
      simp only [evalSeq, hm, fEx_pos_odd, ev1_aSeq, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, Complex.norm_natCast]
      exact Nat.cast_le.mpr (bSeq_mono hm_le)
  have hmain_eq : p.coeff nmax * evalSeq fEx (i + nmax) =
      -(∑ n ∈ p.coeff.support.erase nmax, p.coeff n * evalSeq fEx (i + n)) :=
    eq_neg_of_add_eq_zero_left hval
  have hbound : ‖p.coeff nmax‖ * (bSeq (K + 1) : ℝ) ≤ C * (bSeq K : ℝ) := by
    rw [← hnorm_eq, hmain_eq, norm_neg]; exact hother
  have hstep : (2 * (2 * (K : ℝ) + 1)) * (bSeq K : ℝ) ≤ (bSeq (K + 1) : ℝ) := by
    exact_mod_cast (bSeq_step K)
  have hbpos : (0 : ℝ) < (bSeq K : ℝ) := by exact_mod_cast (bSeq_pos K)
  have hcontra : C * (bSeq K : ℝ) < ‖p.coeff nmax‖ * (bSeq (K + 1) : ℝ) := by
    calc C * (bSeq K : ℝ)
        < (‖p.coeff nmax‖ * (2 * (2 * (K : ℝ) + 1))) * (bSeq K : ℝ) :=
          mul_lt_mul_of_pos_right hK_ineq hbpos
      _ = ‖p.coeff nmax‖ * ((2 * (2 * (K : ℝ) + 1)) * (bSeq K : ℝ)) := by ring
      _ ≤ ‖p.coeff nmax‖ * (bSeq (K + 1) : ℝ) := mul_le_mul_of_nonneg_left hstep (norm_nonneg _)
  linarith

end

end OMA.P_mo_62145

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62145.main) := by
  intro hmain
  let QEx : TAlg :=
    (gen Gen.M - gen Gen.Minv) + (LaurentPolynomial.T 1 - 1 : R) • (Lpow 2 - Lpow (-2))
  have hmem := hmain OMA.P_mo_62145.fEx OMA.P_mo_62145.fEx_odd QEx OMA.P_mo_62145.act_QEx_eq_zero
  have hspan : ∀ P ∈ Submodule.span TAlg { Q : TAlg | Q ∈ Tsym ∧ act Q OMA.P_mo_62145.fEx = 0 },
      OMA.P_mo_62145.phi P ∈ Ideal.span {((LaurentPolynomial.T 1 : R) - 1) ^ 2} := by
    intro P hP
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hx hy => by
      rw [map_add]; exact Ideal.add_mem _ hx hy) (fun a x _ hx => by
      change OMA.P_mo_62145.phi (a * x) ∈ _; rw [map_mul]; exact Ideal.mul_mem_left _ _ hx) hP
    rintro Q ⟨hQsym, hQact⟩
    have hflip : OMA.P_mo_62145.flip (OMA.P_mo_62145.phi Q) = OMA.P_mo_62145.phi Q := by
      rw [← OMA.P_mo_62145.phi_sigma, OMA.P_mo_62145.sigma_eq_self_of_mem_Tsym hQsym]
    have hshift : OMA.P_mo_62145.shiftAct (OMA.P_mo_62145.psiL Q)
        (OMA.P_mo_62145.evalSeq OMA.P_mo_62145.fEx) = 0 := by
      rw [← OMA.P_mo_62145.evalSeq_act, hQact]
      ext i; simp [OMA.P_mo_62145.evalSeq]
    have hpsi0 := OMA.P_mo_62145.shiftAct_eq_zero_imp_eq_zero hshift
    have hev0 : OMA.P_mo_62145.ev1 (OMA.P_mo_62145.phi Q) = 0 := by
      rw [OMA.P_mo_62145.ev1_phi_eq_ev1_psiL, hpsi0, map_zero]
    exact OMA.P_mo_62145.mem_span_sq_of_flip_eq_of_ev1_eq_zero hflip hev0
  have hQmem := hspan QEx hmem
  have hphiQ : OMA.P_mo_62145.phi QEx = LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) := by
    have hphi_sub : ∀ a b : TAlg, OMA.P_mo_62145.phi (a - b) =
        OMA.P_mo_62145.phi a - OMA.P_mo_62145.phi b := fun a b => map_sub _ a b
    have hL2 : OMA.P_mo_62145.phi (Lpow 2) = 1 := by
      have : Lpow 2 = gen Gen.L * gen Gen.L := by simp [Lpow, sq]
      rw [this, map_mul, OMA.P_mo_62145.phi_gen]; simp [OMA.P_mo_62145.phiGen]
    have hLm2 : OMA.P_mo_62145.phi (Lpow (-2)) = 1 := by
      have : Lpow (-2) = gen Gen.Linv * gen Gen.Linv := by simp [Lpow, sq]
      rw [this, map_mul, OMA.P_mo_62145.phi_gen]; simp [OMA.P_mo_62145.phiGen]
    have hsmul : OMA.P_mo_62145.phi ((LaurentPolynomial.T 1 - 1 : R) • (Lpow 2 - Lpow (-2))) = 0 := by
      rw [Algebra.smul_def, map_mul, hphi_sub, hL2, hLm2, sub_self, mul_zero]
    dsimp [QEx]
    rw [map_add, hphi_sub, OMA.P_mo_62145.phi_gen, OMA.P_mo_62145.phi_gen]
    simp only [OMA.P_mo_62145.phiGen, OMA.P_mo_62145.toR_ofR]
    rw [hsmul, add_zero]
  rw [hphiQ, Ideal.mem_span_singleton] at hQmem
  have hdvd : ((LaurentPolynomial.T 1 : R) - 1) ^ 2 ∣
      (LaurentPolynomial.T 1 - 1) * (LaurentPolynomial.T 1 + 1) := by
    have hmul : LaurentPolynomial.T 1 * ((LaurentPolynomial.T 1 : R) - LaurentPolynomial.T (-1)) =
        (LaurentPolynomial.T 1 - 1) * (LaurentPolynomial.T 1 + 1) := by
      rw [mul_sub, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add,
        show (1 : ℤ) + (-1 : ℤ) = 0 by omega, LaurentPolynomial.T_zero]
      have hsq : LaurentPolynomial.T (1 + 1) = (LaurentPolynomial.T 1 : R) * LaurentPolynomial.T 1 := by
        rw [LaurentPolynomial.T_add]
      rw [hsq]; ring
    rw [← hmul]; exact dvd_mul_of_dvd_right hQmem _
  have hne0 : (LaurentPolynomial.T 1 : R) - 1 ≠ 0 := by
    intro h
    have h0 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 (2 : ℂ) (by norm_num))) h
    simp at h0; norm_num at h0
  have hdvd1 : (LaurentPolynomial.T 1 : R) - 1 ∣ LaurentPolynomial.T 1 + 1 := by
    rw [sq] at hdvd; exact (mul_dvd_mul_iff_left hne0).mp hdvd
  rcases hdvd1 with ⟨w, hw⟩
  have h0 := congrArg OMA.P_mo_62145.ev1 hw
  simp only [map_add, map_sub, map_mul, map_one, OMA.P_mo_62145.ev1_T] at h0
  norm_num at h0
