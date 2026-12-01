import OMAStatements.S_mo_272196

namespace OMA.S_mo_272196

open scoped TensorProduct

section Proof

private lemma smulComm_R_L (R Λ M : Type*) [CommRing R] [Ring Λ] [Algebra R Λ]
    [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M] :
    SMulCommClass R Λ M where
  smul_comm r a m := calc
    r • (a • m) = (r • a) • m := (smul_assoc r a m).symm
    _ = (algebraMap R Λ r * a) • m := by rw [Algebra.smul_def]
    _ = (a * algebraMap R Λ r) • m := by rw [Algebra.commutes]
    _ = a • (algebraMap R Λ r • m) := mul_smul _ _ _
    _ = a • (r • m) := by rw [algebraMap_smul]

local instance (R Λ M : Type*) [CommRing R] [Ring Λ] [Algebra R Λ]
    [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M] :
    SMulCommClass Λ R M :=
  haveI := smulComm_R_L R Λ M
  SMulCommClass.symm R Λ M

private lemma baseChangeModule_smul (R S Λ M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ] [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M]
    (a : Λ) (s : S) (m : M) (t : S) :
    letI := baseChangeModule R S Λ M
    (a ⊗ₜ[R] s) • (m ⊗ₜ[R] t) = (a • m) ⊗ₜ[R] (s * t) := rfl

local instance instBC (R S Λ M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ] [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M] :
    Module (Λ ⊗[R] S) (M ⊗[R] S) :=
  baseChangeModule R S Λ M

local instance instBCR (R S Λ M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ] [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M] :
    SMulCommClass (Λ ⊗[R] S) R (M ⊗[R] S) where
  smul_comm x r y := by
    haveI := smulComm_R_L R Λ M
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a s =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul m t =>
        change (a ⊗ₜ[R] s) • (r • (m ⊗ₜ[R] t)) = r • ((a ⊗ₜ[R] s) • (m ⊗ₜ[R] t))
        rw [baseChangeModule_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          baseChangeModule_smul, smul_comm a r m]
      | add y1 y2 hy1 hy2 =>
        rw [smul_add, smul_add, hy1, hy2, ← smul_add, ← smul_add]
    | add x1 x2 hx1 hx2 =>
      rw [add_smul, add_smul, smul_add, hx1, hx2]

private def baseChangeMap {R S Λ N P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N]
    [AddCommGroup P] [Module Λ P] [Module R P] [IsScalarTower R Λ P]
    (g : N →ₗ[Λ] P) :
    (N ⊗[R] S) →ₗ[Λ ⊗[R] S] (P ⊗[R] S) where
  toFun := LinearMap.rTensor S (g.restrictScalars R)
  map_add' := fun x y => map_add _ x y
  map_smul' := fun u x => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a s =>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul n t =>
        change LinearMap.rTensor S (g.restrictScalars R) ((a ⊗ₜ[R] s) • (n ⊗ₜ[R] t)) =
          (a ⊗ₜ[R] s) • (LinearMap.rTensor S (g.restrictScalars R) (n ⊗ₜ[R] t))
        rw [baseChangeModule_smul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.restrictScalars_apply, map_smul, baseChangeModule_smul]
        rfl
      | add x1 x2 hx1 hx2 =>
        rw [smul_add, map_add, map_add, smul_add, hx1, hx2]
    | add u1 u2 hu1 hu2 =>
      simp only [RingHom.id_apply, add_smul, map_add] at hu1 hu2 ⊢
      rw [hu1, hu2]

private lemma baseChangeMap_apply {R S Λ N P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N]
    [AddCommGroup P] [Module Λ P] [Module R P] [IsScalarTower R Λ P]
    (g : N →ₗ[Λ] P) (x : N ⊗[R] S) :
    baseChangeMap g x = LinearMap.rTensor S (g.restrictScalars R) x := rfl

private def phiHom {R S Λ N P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N]
    [AddCommGroup P] [Module Λ P] [Module R P] [IsScalarTower R Λ P] :
    ((N →ₗ[Λ] P) ⊗[R] S) →ₗ[R] ((N ⊗[R] S) →ₗ[Λ ⊗[R] S] (P ⊗[R] S)) :=
  TensorProduct.lift
    { toFun := fun f =>
        { toFun := fun s =>
            { toFun := fun x => ((1 : Λ) ⊗ₜ[R] s) • (baseChangeMap f x)
              map_add' := fun x y => by rw [map_add, smul_add]
              map_smul' := fun u x => by
                change ((1 : Λ) ⊗ₜ[R] s) • baseChangeMap f (u • x) =
                  u • (((1 : Λ) ⊗ₜ[R] s) • baseChangeMap f x)
                rw [map_smul]
                induction u using TensorProduct.induction_on with
                | zero => simp
                | tmul a t =>
                  induction x using TensorProduct.induction_on with
                  | zero => simp
                  | tmul n q =>
                    change ((1 : Λ) ⊗ₜ[R] s) • ((a ⊗ₜ[R] t) • (f n ⊗ₜ[R] q)) =
                      (a ⊗ₜ[R] t) • (((1 : Λ) ⊗ₜ[R] s) • (f n ⊗ₜ[R] q))
                    rw [baseChangeModule_smul, baseChangeModule_smul,
                      baseChangeModule_smul, baseChangeModule_smul,
                      one_smul, one_smul, ← mul_assoc, mul_comm s t, mul_assoc]
                  | add x1 x2 hx1 hx2 =>
                    simp only [map_add, smul_add] at hx1 hx2 ⊢
                    rw [hx1, hx2]
                | add u1 u2 hu1 hu2 =>
                  simp only [add_smul, smul_add] at hu1 hu2 ⊢
                  rw [hu1, hu2] }
          map_add' := fun s1 s2 => by
            ext x; simp [TensorProduct.tmul_add, add_smul]
          map_smul' := fun r s => by
            ext x
            change ((1 : Λ) ⊗ₜ[R] (r • s)) • baseChangeMap f x =
              r • (((1 : Λ) ⊗ₜ[R] s) • baseChangeMap f x)
            induction x using TensorProduct.induction_on with
            | zero => simp
            | tmul n t =>
              change ((1 : Λ) ⊗ₜ[R] (r • s)) • (f n ⊗ₜ[R] t) =
                r • (((1 : Λ) ⊗ₜ[R] s) • (f n ⊗ₜ[R] t))
              rw [baseChangeModule_smul, baseChangeModule_smul, one_smul,
                smul_mul_assoc, TensorProduct.tmul_smul]
            | add x1 x2 hx1 hx2 =>
              rw [map_add, smul_add, smul_add, smul_add, hx1, hx2] }
      map_add' := fun f1 f2 => by
        ext s x
        change ((1 : Λ) ⊗ₜ[R] s) • (LinearMap.rTensor S ((f1 + f2).restrictScalars R) x) =
          ((1 : Λ) ⊗ₜ[R] s) • (LinearMap.rTensor S (f1.restrictScalars R) x) +
          ((1 : Λ) ⊗ₜ[R] s) • (LinearMap.rTensor S (f2.restrictScalars R) x)
        have hadd : (f1 + f2).restrictScalars R = f1.restrictScalars R + f2.restrictScalars R := rfl
        rw [hadd, LinearMap.rTensor_add, LinearMap.add_apply, smul_add]
      map_smul' := fun r f => by
        ext s x
        change ((1 : Λ) ⊗ₜ[R] s) • (LinearMap.rTensor S ((r • f).restrictScalars R) x) =
          r • (((1 : Λ) ⊗ₜ[R] s) • (LinearMap.rTensor S (f.restrictScalars R) x))
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul n t =>
          change ((1 : Λ) ⊗ₜ[R] s) • ((r • f n) ⊗ₜ[R] t) =
            r • (((1 : Λ) ⊗ₜ[R] s) • (f n ⊗ₜ[R] t))
          rw [baseChangeModule_smul, baseChangeModule_smul, one_smul, one_smul, TensorProduct.smul_tmul']
        | add x1 x2 hx1 hx2 =>
          rw [map_add, smul_add, map_add, smul_add, smul_add, hx1, hx2] }

private lemma phiHom_tmul {R S Λ N P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ]
    [AddCommGroup N] [Module Λ N] [Module R N] [IsScalarTower R Λ N]
    [AddCommGroup P] [Module Λ P] [Module R P] [IsScalarTower R Λ P]
    (f : N →ₗ[Λ] P) (s : S) (n : N) (t : S) :
    (phiHom (R := R) (S := S) (Λ := Λ) (f ⊗ₜ[R] s)) (n ⊗ₜ[R] t) = (f n) ⊗ₜ[R] (s * t) := by
  change ((1 : Λ) ⊗ₜ[R] s) • (f n ⊗ₜ[R] t) = (f n) ⊗ₜ[R] (s * t)
  rw [baseChangeModule_smul, one_smul]

private lemma phiHom_bijective_pi {R S Λ ι P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ] [Fintype ι] [DecidableEq ι]
    [AddCommGroup P] [Module Λ P] [Module R P] [IsScalarTower R Λ P] :
    Function.Bijective (phiHom (R := R) (S := S) (Λ := Λ) (N := ι → Λ) (P := P)) := by
  let e : ι → (ι → Λ) := fun i => Pi.single i 1
  let evalF : ((ι → Λ) →ₗ[Λ] P) →ₗ[R] (ι → P) :=
    { toFun := fun f i => f (e i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let liftF : (ι → P) →ₗ[R] ((ι → Λ) →ₗ[Λ] P) :=
    { toFun := fun v =>
        { toFun := fun u => ∑ i : ι, u i • v i
          map_add' := fun u1 u2 => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun a u => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_smul] }
      map_add' := fun v1 v2 => by
        apply LinearMap.ext; intro u; simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        apply LinearMap.ext; intro u
        change (∑ i : ι, u i • (r • v i)) = r • (∑ i : ι, u i • v i)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact smul_comm (u i) r (v i) }
  have h1 : ∀ f : (ι → Λ) →ₗ[Λ] P, liftF (evalF f) = f := by
    intro f; apply LinearMap.ext; intro u
    have hu : u = ∑ i : ι, u i • e i := by
      ext j
      simp [e, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hu]
    simp [liftF, evalF, map_sum, map_smul]
  have h2 : ∀ v : ι → P, evalF (liftF v) = v := by
    intro v; ext i
    simp [evalF, liftF, e, Pi.single_apply]
  let psi : ((ι → P) ⊗[R] S) →ₗ[R] (ι → (P ⊗[R] S)) :=
    TensorProduct.lift
      { toFun := fun v =>
          { toFun := fun s i => v i ⊗ₜ[R] s
            map_add' := fun s1 s2 => by ext i; simp [TensorProduct.tmul_add]
            map_smul' := fun r s => by ext i; simp }
        map_add' := fun v1 v2 => by ext s i; simp [TensorProduct.add_tmul]
        map_smul' := fun r v => by
          ext s i
          change (r • v i) ⊗ₜ[R] s = r • (v i ⊗ₜ[R] s)
          rw [TensorProduct.smul_tmul'] }
  let psiInv : (ι → (P ⊗[R] S)) →ₗ[R] ((ι → P) ⊗[R] S) :=
    { toFun := fun w => ∑ i : ι, LinearMap.rTensor S (LinearMap.single R (fun _ : ι => P) i) (w i)
      map_add' := fun w1 w2 => by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by simp [map_smul, Finset.smul_sum] }
  have hpsi1 : ∀ x : (ι → P) ⊗[R] S, psiInv (psi x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul v s =>
      dsimp [psiInv, psi]
      rw [← TensorProduct.sum_tmul]
      congr 1
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    | add x1 x2 hx1 hx2 => rw [map_add, map_add, hx1, hx2]
  have hpsi2 : ∀ w : ι → (P ⊗[R] S), psi (psiInv w) = w := by
    intro w; ext j
    dsimp [psiInv]
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ i : ι,
        (psi (LinearMap.rTensor S (LinearMap.single R (fun _ : ι => P) i) (w i))) j =
          if i = j then w i else 0 := by
      intro i
      induction (w i) using TensorProduct.induction_on with
      | zero => simp
      | tmul p s =>
        change (LinearMap.single R (fun _ : ι => P) i p j) ⊗ₜ[R] s = if i = j then p ⊗ₜ[R] s else 0
        rw [LinearMap.single_apply]
        split_ifs with hij
        · subst hij; simp
        · simp [hij]
      | add a b ha hb =>
        rw [map_add, map_add, Pi.add_apply, ha, hb]
        split_ifs <;> simp
    simp_rw [hterm]
    simp
  let evalG : (((ι → Λ) ⊗[R] S) →ₗ[Λ ⊗[R] S] (P ⊗[R] S)) → (ι → (P ⊗[R] S)) :=
    fun g i => g (e i ⊗ₜ[R] 1)
  have hevalG_inj : Function.Injective evalG := by
    intro g1 g2 heq
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul u s =>
      have hu : u = ∑ i : ι, u i • e i := by
        ext j; simp [e, Finset.sum_apply, Pi.single_apply, smul_eq_mul]
      have hus : u ⊗ₜ[R] s = ∑ i : ι, (u i ⊗ₜ[R] s) • (e i ⊗ₜ[R] (1 : S)) := by
        conv_lhs => rw [hu]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [baseChangeModule_smul, mul_one]
      rw [hus, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : g1 (e i ⊗ₜ[R] 1) = g2 (e i ⊗ₜ[R] 1) := congrFun heq i
      rw [map_smul, map_smul, hi]
    | add x1 x2 hx1 hx2 => rw [map_add, map_add, hx1, hx2]
  have hcomp : ∀ z : ((ι → Λ) →ₗ[Λ] P) ⊗[R] S,
      evalG (phiHom z) = psi (LinearMap.rTensor S evalF z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => ext i; simp [evalG]
    | tmul f s =>
      ext i
      dsimp [evalG, psi, evalF]
      rw [phiHom_tmul, mul_one]
    | add z1 z2 hz1 hz2 =>
      ext i
      have h1' := congrFun hz1 i
      have h2' := congrFun hz2 i
      dsimp [evalG] at h1' h2' ⊢
      rw [map_add, LinearMap.add_apply, h1', h2', map_add, map_add, Pi.add_apply]
  constructor
  · intro z1 z2 hz
    have hev : psi (LinearMap.rTensor S evalF z1) = psi (LinearMap.rTensor S evalF z2) := by
      rw [← hcomp z1, ← hcomp z2, hz]
    have hlin : LinearMap.rTensor S evalF z1 = LinearMap.rTensor S evalF z2 := by
      have := congrArg psiInv hev
      rwa [hpsi1, hpsi1] at this
    have := congrArg (LinearMap.rTensor S liftF) hlin
    have hcomp_id : (LinearMap.rTensor S liftF).comp (LinearMap.rTensor S evalF) = LinearMap.id := by
      ext f s
      change (liftF (evalF f)) ⊗ₜ[R] s = f ⊗ₜ[R] s
      rw [h1]
    have h1' : ((LinearMap.rTensor S liftF).comp (LinearMap.rTensor S evalF)) z1 = z1 := by
      rw [hcomp_id]; rfl
    have h2' : ((LinearMap.rTensor S liftF).comp (LinearMap.rTensor S evalF)) z2 = z2 := by
      rw [hcomp_id]; rfl
    rw [← h1', ← h2']
    exact this
  · intro g
    let w := evalG g
    let z := LinearMap.rTensor S liftF (psiInv w)
    refine ⟨z, ?_⟩
    apply hevalG_inj
    rw [hcomp]
    have heval_lift : (LinearMap.rTensor S evalF).comp (LinearMap.rTensor S liftF) = LinearMap.id := by
      apply LinearMap.ext
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul v s =>
        change (evalF (liftF v)) ⊗ₜ[R] s = v ⊗ₜ[R] s
        rw [h2]
      | add x1 x2 hx1 hx2 => simp [map_add, hx1, hx2]
    have hl : LinearMap.rTensor S evalF z = psiInv w := by
      change ((LinearMap.rTensor S evalF).comp (LinearMap.rTensor S liftF)) (psiInv w) = psiInv w
      rw [heval_lift]; rfl
    rw [hl, hpsi2]

private def precomp {R Λ N1 N2 P : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]
    [AddCommGroup N1] [Module Λ N1] [Module R N1] [IsScalarTower R Λ N1]
    [AddCommGroup N2] [Module Λ N2] [Module R N2] [IsScalarTower R Λ N2]
    [AddCommGroup P] [Module Λ P] [Module R P] [IsScalarTower R Λ P]
    (g : N1 →ₗ[Λ] N2) :
    (N2 →ₗ[Λ] P) →ₗ[R] (N1 →ₗ[Λ] P) where
  toFun := fun h => h.comp g
  map_add' := fun h1 h2 => by ext x; simp
  map_smul' := fun r h => by ext x; rfl

private def precompS {R S Λ N1 N2 P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ]
    [AddCommGroup N1] [Module Λ N1] [Module R N1] [IsScalarTower R Λ N1]
    [AddCommGroup N2] [Module Λ N2] [Module R N2] [IsScalarTower R Λ N2]
    [AddCommGroup P] [Module Λ P] [Module R P] [IsScalarTower R Λ P]
    (g : N1 →ₗ[Λ] N2) :
    ((N2 ⊗[R] S) →ₗ[Λ ⊗[R] S] (P ⊗[R] S)) →ₗ[R] ((N1 ⊗[R] S) →ₗ[Λ ⊗[R] S] (P ⊗[R] S)) where
  toFun := fun h => h.comp (baseChangeMap g)
  map_add' := fun h1 h2 => by ext x; simp
  map_smul' := fun r h => by ext x; rfl

private lemma phiHom_precomp {R S Λ N1 N2 P : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ]
    [AddCommGroup N1] [Module Λ N1] [Module R N1] [IsScalarTower R Λ N1]
    [AddCommGroup N2] [Module Λ N2] [Module R N2] [IsScalarTower R Λ N2]
    [AddCommGroup P] [Module Λ P] [Module R P] [IsScalarTower R Λ P]
    (g : N1 →ₗ[Λ] N2) (z : (N2 →ₗ[Λ] P) ⊗[R] S) :
    phiHom (LinearMap.rTensor S (precomp (R := R) g) z) = precompS g (phiHom z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f s =>
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul n1 t =>
      change (phiHom ((precomp (R := R) g f) ⊗ₜ[R] s)) (n1 ⊗ₜ[R] t) =
        (phiHom (f ⊗ₜ[R] s)) (baseChangeMap g (n1 ⊗ₜ[R] t))
      rw [baseChangeMap_apply, LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply,
        phiHom_tmul, phiHom_tmul]
      rfl
    | add x1 x2 hx1 hx2 =>
      rw [map_add, map_add, hx1, hx2]
  | add z1 z2 hz1 hz2 =>
    ext x
    have h1 := LinearMap.congr_fun hz1 x
    have h2 := LinearMap.congr_fun hz2 x
    rw [map_add, map_add, LinearMap.add_apply, h1, h2, map_add, map_add, LinearMap.add_apply]

private lemma phiHom_bijective_of_pres {R S Λ F1 F0 M P : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    [Ring Λ] [Algebra R Λ]
    [AddCommGroup F1] [Module Λ F1] [Module R F1] [IsScalarTower R Λ F1]
    [AddCommGroup F0] [Module Λ F0] [Module R F0] [IsScalarTower R Λ F0]
    [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M]
    [AddCommGroup P] [Module Λ P] [Module R P] [IsScalarTower R Λ P]
    (ρ : F1 →ₗ[Λ] F0) (π : F0 →ₗ[Λ] M)
    (hsurj : Function.Surjective π) (hex : Function.Exact ρ π)
    (hF0 : Function.Bijective (phiHom (R := R) (S := S) (Λ := Λ) (N := F0) (P := P)))
    (hF1 : Function.Bijective (phiHom (R := R) (S := S) (Λ := Λ) (N := F1) (P := P))) :
    Function.Bijective (phiHom (R := R) (S := S) (Λ := Λ) (N := M) (P := P)) := by
  have hpre_inj : Function.Injective (precomp (R := R) (P := P) π) := by
    intro h1 h2 heq
    ext m
    rcases hsurj m with ⟨x, rfl⟩
    exact LinearMap.congr_fun heq x
  have hpre_ex : Function.Exact (precomp (R := R) (P := P) π) (precomp (R := R) (P := P) ρ) := by
    intro g
    constructor
    · intro hg
      have hcomp0 : (g.comp ρ) = 0 := hg
      have hker : LinearMap.ker π ≤ LinearMap.ker g := by
        intro x hx
        rcases (hex x).mp hx with ⟨y, rfl⟩
        exact LinearMap.congr_fun hcomp0 y
      choose sec hsec using hsurj
      refine ⟨{
        toFun := fun m => g (sec m)
        map_add' := fun m1 m2 => by
          have hsub : sec (m1 + m2) - (sec m1 + sec m2) ∈ LinearMap.ker π := by
            simp [LinearMap.mem_ker, hsec]
          have := hker hsub
          simp only [LinearMap.mem_ker, map_sub, map_add, sub_eq_zero] at this
          exact this
        map_smul' := fun a m => by
          have hsub : sec (a • m) - a • sec m ∈ LinearMap.ker π := by
            simp [LinearMap.mem_ker, hsec]
          have := hker hsub
          simp only [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero] at this
          exact this }, ?_⟩
      ext x
      have hsub : sec (π x) - x ∈ LinearMap.ker π := by
        simp [LinearMap.mem_ker, hsec]
      have := hker hsub
      simp only [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
      exact this
    · rintro ⟨h, rfl⟩
      ext y
      change h (π (ρ y)) = 0
      have : π (ρ y) = 0 := (hex (ρ y)).mpr ⟨y, rfl⟩
      rw [this, map_zero]
  have hrT_inj : Function.Injective (LinearMap.rTensor S (precomp (R := R) (P := P) π)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hpre_inj
  have hrT_ex : Function.Exact
      (LinearMap.rTensor S (precomp (R := R) (P := P) π))
      (LinearMap.rTensor S (precomp (R := R) (P := P) ρ)) :=
    Module.Flat.rTensor_exact S hpre_ex
  have hπS_surj : Function.Surjective (baseChangeMap (R := R) (S := S) π) :=
    LinearMap.rTensor_surjective S hsurj
  have hρπS_ex : Function.Exact (baseChangeMap (R := R) (S := S) ρ) (baseChangeMap (R := R) (S := S) π) :=
    Module.Flat.rTensor_exact S hex
  have hpreS_inj : Function.Injective (precompS (R := R) (S := S) (P := P) π) := by
    intro h1 h2 heq
    ext x
    rcases hπS_surj x with ⟨y, rfl⟩
    exact LinearMap.congr_fun heq y
  constructor
  · intro x1 x2 hx
    apply hrT_inj
    apply hF0.1
    rw [phiHom_precomp, phiHom_precomp, hx]
  · intro y
    let y0 := precompS (R := R) (S := S) (P := P) π y
    rcases hF0.2 y0 with ⟨x0, hx0⟩
    have hx0_ker : LinearMap.rTensor S (precomp (R := R) (P := P) ρ) x0 = 0 := by
      apply hF1.1
      rw [phiHom_precomp, hx0, map_zero]
      ext z
      change y (baseChangeMap π (baseChangeMap ρ z)) = 0
      have hz : baseChangeMap π (baseChangeMap ρ z) = 0 := (hρπS_ex _).mpr ⟨z, rfl⟩
      rw [hz, map_zero]
    rcases (hrT_ex x0).mp hx0_ker with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    apply hpreS_inj
    rw [← phiHom_precomp, hx, hx0]

private def postcomp {R Λ M N1 N2 : Type*} [CommRing R] [Ring Λ] [Algebra R Λ]
    [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M]
    [AddCommGroup N1] [Module Λ N1] [Module R N1] [IsScalarTower R Λ N1]
    [AddCommGroup N2] [Module Λ N2] [Module R N2] [IsScalarTower R Λ N2]
    (g : N1 →ₗ[Λ] N2) :
    (M →ₗ[Λ] N1) →ₗ[R] (M →ₗ[Λ] N2) where
  toFun := fun h => g.comp h
  map_add' := fun h1 h2 => by ext x; simp
  map_smul' := fun r h => by ext x; simp

private def postcompS {R S Λ M N1 N2 : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ]
    [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M]
    [AddCommGroup N1] [Module Λ N1] [Module R N1] [IsScalarTower R Λ N1]
    [AddCommGroup N2] [Module Λ N2] [Module R N2] [IsScalarTower R Λ N2]
    (g : N1 →ₗ[Λ] N2) :
    ((M ⊗[R] S) →ₗ[Λ ⊗[R] S] (N1 ⊗[R] S)) →ₗ[R] ((M ⊗[R] S) →ₗ[Λ ⊗[R] S] (N2 ⊗[R] S)) where
  toFun := fun h => (baseChangeMap g).comp h
  map_add' := fun h1 h2 => by ext x; simp
  map_smul' := fun r h => by
    ext x
    change LinearMap.rTensor S (g.restrictScalars R) (r • h x) =
      r • LinearMap.rTensor S (g.restrictScalars R) (h x)
    rw [map_smul]

private lemma phiHom_postcomp {R S Λ M N1 N2 : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Ring Λ] [Algebra R Λ]
    [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M]
    [AddCommGroup N1] [Module Λ N1] [Module R N1] [IsScalarTower R Λ N1]
    [AddCommGroup N2] [Module Λ N2] [Module R N2] [IsScalarTower R Λ N2]
    (g : N1 →ₗ[Λ] N2) (z : (M →ₗ[Λ] N1) ⊗[R] S) :
    phiHom (LinearMap.rTensor S (postcomp (R := R) g) z) = postcompS g (phiHom z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul f s =>
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m t =>
      change (phiHom ((postcomp (R := R) g f) ⊗ₜ[R] s)) (m ⊗ₜ[R] t) =
        baseChangeMap g ((phiHom (f ⊗ₜ[R] s)) (m ⊗ₜ[R] t))
      rw [phiHom_tmul, phiHom_tmul, baseChangeMap_apply, LinearMap.rTensor_tmul,
        LinearMap.restrictScalars_apply]
      rfl
    | add x1 x2 hx1 hx2 =>
      rw [map_add, map_add, hx1, hx2]
  | add z1 z2 hz1 hz2 =>
    ext x
    have h1 := LinearMap.congr_fun hz1 x
    have h2 := LinearMap.congr_fun hz2 x
    rw [map_add, map_add, LinearMap.add_apply, h1, h2, map_add, map_add, LinearMap.add_apply]

lemma main_proof :
    ∀ (R S Λ M : Type)
      [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
      [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
      [Algebra R S] [Module.FaithfullyFlat R S]
      [Ring Λ] [Algebra R Λ] [Module.Finite R Λ]
      [AddCommGroup M] [Module Λ M] [Module R M] [IsScalarTower R Λ M]
      [Module.Finite Λ M],
      @Module.Projective (Λ ⊗[R] S) _ (M ⊗[R] S) _ (baseChangeModule R S Λ M) →
      Module.Projective Λ M := by
  intro R S Λ M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hproj
  classical
  rcases ‹Module.Finite Λ M›.fg_top with ⟨s, hs⟩
  let F0 := (s → Λ)
  let π : F0 →ₗ[Λ] M :=
    { toFun := fun f => ∑ i : s, f i • i.1
      map_add' := fun f1 f2 => by
        simp [F0, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        simp [F0, mul_smul, Finset.smul_sum] }
  have hπ_surj : Function.Surjective π := by
    intro m
    have hm : m ∈ Submodule.span Λ (s : Set M) := hs.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_finset] at hm
    rcases hm with ⟨c, -, rfl⟩
    refine ⟨fun i => c i.1, ?_⟩
    change (∑ i : s, c i.1 • i.1) = ∑ x ∈ s, c x • x
    exact Finset.sum_coe_sort s (fun x => c x • x)
  haveI : IsNoetherian R F0 := inferInstance
  let kerR : Submodule R F0 := LinearMap.ker (π.restrictScalars R)
  rcases IsNoetherian.noetherian kerR with ⟨t, ht⟩
  let F1 := (t → Λ)
  let ρ : F1 →ₗ[Λ] F0 :=
    { toFun := fun f => ∑ j : t, f j • j.1
      map_add' := fun f1 f2 => by
        simp [F1, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        simp [F1, mul_smul, Finset.smul_sum] }
  have hex : Function.Exact ρ π := by
    intro x
    constructor
    · intro hx
      have hxR : x ∈ kerR := hx
      rw [← ht, Submodule.mem_span_finset] at hxR
      rcases hxR with ⟨c, -, rfl⟩
      refine ⟨fun j => algebraMap R Λ (c j.1), ?_⟩
      change (∑ j : t, algebraMap R Λ (c j.1) • j.1) = ∑ y ∈ t, c y • y
      rw [← Finset.sum_coe_sort t (fun y => c y • y)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [algebraMap_smul]
    · rintro ⟨y, rfl⟩
      change π (∑ j : t, y j • j.1) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul]
      have hj : j.1 ∈ kerR := ht ▸ Submodule.subset_span j.2
      have hpj : π j.1 = 0 := hj
      rw [hpj, smul_zero]
  have hΦ_F0 : Function.Bijective (phiHom (R := R) (S := S) (Λ := Λ) (N := M) (P := F0)) :=
    phiHom_bijective_of_pres (P := F0) ρ π hπ_surj hex phiHom_bijective_pi phiHom_bijective_pi
  have hΦ_M : Function.Bijective (phiHom (R := R) (S := S) (Λ := Λ) (N := M) (P := M)) :=
    phiHom_bijective_of_pres (P := M) ρ π hπ_surj hex phiHom_bijective_pi phiHom_bijective_pi
  have hπS_surj : Function.Surjective (baseChangeMap (R := R) (S := S) π) :=
    LinearMap.rTensor_surjective S hπ_surj
  have hpostS_surj : Function.Surjective (postcompS (R := R) (S := S) (M := M) π) := by
    intro g
    rcases @Module.projective_lifting_property (Λ ⊗[R] S) _ (M ⊗[R] S) _ _
        (F0 ⊗[R] S) _ _ (M ⊗[R] S) _ _ hproj (baseChangeMap π) g hπS_surj with ⟨h, hh⟩
    exact ⟨h, hh⟩
  have hrT_surj : Function.Surjective (LinearMap.rTensor S (postcomp (R := R) (M := M) π)) := by
    intro y
    rcases hpostS_surj (phiHom y) with ⟨g, hg⟩
    rcases hΦ_F0.2 g with ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    apply hΦ_M.1
    rw [phiHom_postcomp, hg]
  have hrT_ex : Function.Exact
      (LinearMap.rTensor S (postcomp (R := R) (M := M) π))
      (LinearMap.rTensor S (0 : (M →ₗ[Λ] M) →ₗ[R] PUnit)) := by
    intro y
    constructor
    · intro _; exact hrT_surj y
    · intro _; simp
  have hpost_ex : Function.Exact
      (postcomp (R := R) (M := M) π)
      (0 : (M →ₗ[Λ] M) →ₗ[R] PUnit) :=
    Module.FaithfullyFlat.rTensor_reflects_exact R S _ _ hrT_ex
  rcases (hpost_ex LinearMap.id).mp rfl with ⟨sec, hsec⟩
  exact @Module.Projective.of_split Λ _ M _ _ F0 _ _ inferInstance sec π hsec

end Proof

end OMA.S_mo_272196

theorem OMA.solution : type_of% @OMA.S_mo_272196.main :=
  OMA.S_mo_272196.main_proof
