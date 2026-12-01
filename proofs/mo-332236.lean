import OMAStatements.S_mo_332236

namespace OMA.S_mo_332236.Proof

open OMA.S_mo_332236 AlgebraicGeometry CategoryTheory Limits

universe u

private noncomputable def R0 : CommRingCat.{u} :=
  CommRingCat.of (ULift.{u} ℤ)

private noncomputable def R1 : CommRingCat.{u} :=
  CommRingCat.of (Polynomial (ULift.{u} ℤ))

private noncomputable def C_hom : R0.{u} ⟶ R1.{u} :=
  CommRingCat.ofHom Polynomial.C

private noncomputable def S0 : Scheme.{u} :=
  Scheme.Spec.obj (Opposite.op R0.{u})

private noncomputable def G0 : Over S0.{u} :=
  Over.mk (Scheme.Spec.map C_hom.{u}.op)

private lemma ulift_int_ringHom_unique {B : Type u} [CommRing B]
    (f g : ULift.{u} ℤ →+* B) : f = g := by
  ext ⟨n⟩
  change f (n : ULift.{u} ℤ) = g (n : ULift.{u} ℤ)
  rw [map_intCast, map_intCast]

private lemma subsingleton_hom_S0 (X : Scheme.{u}) : Subsingleton (X ⟶ S0.{u}) := by
  refine ⟨fun f g => ?_⟩
  apply (ΓSpec.adjunction.homEquiv X (Opposite.op R0.{u})).symm.injective
  apply Quiver.Hom.unop_inj
  apply CommRingCat.hom_ext
  apply ulift_int_ringHom_unique

private noncomputable def evalX {B : CommRingCat.{u}} (φ : R1.{u} ⟶ B) : B :=
  φ.hom Polynomial.X

private noncomputable def mkPolyHom {B : CommRingCat.{u}} (b : B) : R1.{u} ⟶ B :=
  CommRingCat.ofHom (Polynomial.eval₂RingHom ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom) b)

private lemma evalX_mkPolyHom {B : CommRingCat.{u}} (b : B) :
    evalX (mkPolyHom b) = b :=
  Polynomial.eval₂_X _ _

private lemma mkPolyHom_evalX {B : CommRingCat.{u}} (φ : R1.{u} ⟶ B) :
    mkPolyHom (evalX φ) = φ := by
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply ulift_int_ringHom_unique
  · exact Polynomial.eval₂_X _ _

private lemma evalX_comp {B₁ B₂ : CommRingCat.{u}} (φ : R1.{u} ⟶ B₁) (ψ : B₁ ⟶ B₂) :
    evalX (φ ≫ ψ) = ψ.hom (evalX φ) :=
  rfl

private noncomputable def H_functor : (Over S0.{u})ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Multiplicative (Scheme.Γ.obj (Opposite.op T.unop.left)))
  map {T₁ T₂} f :=
    GrpCat.ofHom (AddMonoidHom.toMultiplicative (Scheme.Γ.map f.unop.left.op).hom.toAddMonoidHom)
  map_id T := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
    simp
    rfl
  map_comp {T₁ T₂ T₃} f g := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
    simp
    rfl

private noncomputable def K_functor : (Over S0.{u})ᵒᵖ ⥤ GrpCat.{u} where
  obj T := GrpCat.of (Multiplicative
    (AddSubgroup.zmultiples (1 : Scheme.Γ.obj (Opposite.op T.unop.left))))
  map {T₁ T₂} f :=
    GrpCat.ofHom (AddMonoidHom.toMultiplicative
      { toFun := fun x =>
          ⟨(Scheme.Γ.map f.unop.left.op).hom x.1, by
            rcases x.2 with ⟨n, hn⟩
            refine ⟨n, ?_⟩
            have hn' : n • (1 : Scheme.Γ.obj (Opposite.op T₁.unop.left)) = x.1 := hn
            have hmap := map_zsmul (Scheme.Γ.map f.unop.left.op).hom n
              (1 : Scheme.Γ.obj (Opposite.op T₁.unop.left))
            rw [hn', map_one] at hmap
            exact hmap.symm⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) })
  map_id T := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simp
    rfl
  map_comp {T₁ T₂ T₃} f g := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simp
    rfl

private noncomputable def i_nat : K_functor.{u} ⟶ H_functor.{u} where
  app T := GrpCat.ofHom (AddMonoidHom.toMultiplicative
    (AddSubgroup.subtype (AddSubgroup.zmultiples (1 : Scheme.Γ.obj (Opposite.op T.unop.left)))))
  naturality {T₁ T₂} f := by
    refine GrpCat.hom_ext (MonoidHom.ext fun x => ?_)
    rfl

private noncomputable def repIso_H :
    yoneda.obj G0.{u} ≅ H_functor.{u} ⋙ forget GrpCat.{u} :=
  NatIso.ofComponents
    (fun T =>
      { hom := TypeCat.ofHom (fun f =>
          Multiplicative.ofAdd (evalX ((ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})).symm f.left).unop))
        inv := TypeCat.ofHom (fun b =>
          @Over.homMk _ _ S0.{u} T.unop G0.{u}
            (ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})
              (Opposite.op (mkPolyHom (Multiplicative.toAdd b))))
            ((subsingleton_hom_S0 _).elim _ _))
        hom_inv_id := by
          ext f
          apply Over.OverMorphism.ext
          let g : T.unop.left ⟶ Scheme.Spec.obj (Opposite.op R1.{u}) := f.left
          have h1 : mkPolyHom (evalX ((ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})).symm g).unop) =
              ((ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})).symm g).unop :=
            mkPolyHom_evalX _
          have h2 : Opposite.op (mkPolyHom (evalX ((ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})).symm g).unop)) =
              (ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})).symm g := by
            rw [h1]
            rfl
          have h3 : ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})
              (Opposite.op (mkPolyHom (evalX ((ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})).symm g).unop))) = g := by
            rw [h2, Equiv.apply_symm_apply]
          exact h3
        inv_hom_id := by
          ext b
          let b' : Multiplicative (Scheme.Γ.obj (Opposite.op T.unop.left)) := b
          have h1 : (ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})).symm
              (ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})
                (Opposite.op (mkPolyHom (Multiplicative.toAdd b')))) =
              Opposite.op (mkPolyHom (Multiplicative.toAdd b')) :=
            Equiv.symm_apply_apply _ _
          have h2 : ((ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})).symm
              (ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})
                (Opposite.op (mkPolyHom (Multiplicative.toAdd b'))))).unop =
              mkPolyHom (Multiplicative.toAdd b') := by
            rw [h1]
            rfl
          have h3 : Multiplicative.ofAdd (evalX ((ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})).symm
              (ΓSpec.adjunction.homEquiv T.unop.left (Opposite.op R1.{u})
                (Opposite.op (mkPolyHom (Multiplicative.toAdd b'))))).unop) = b' := by
            rw [h2, evalX_mkPolyHom]
            rfl
          exact h3 })
    (fun {T₁ T₂} f => by
      ext φ
      dsimp [H_functor]
      set ψ := (ΓSpec.adjunction.homEquiv T₁.unop.left (Opposite.op R1.{u})).symm φ.left
      have hφ : φ.left = ΓSpec.adjunction.homEquiv T₁.unop.left (Opposite.op R1.{u}) ψ :=
        (Equiv.apply_symm_apply _ _).symm
      have hnat : (ΓSpec.adjunction.homEquiv T₂.unop.left (Opposite.op R1.{u})).symm (f.unop.left ≫ φ.left) =
          Scheme.Γ.rightOp.map f.unop.left ≫ ψ := by
        rw [hφ, ← ΓSpec.adjunction.homEquiv_naturality_left, Equiv.symm_apply_apply]
      change Multiplicative.ofAdd (evalX ((ΓSpec.adjunction.homEquiv T₂.unop.left (Opposite.op R1.{u})).symm
          (f.unop.left ≫ φ.left)).unop) =
        Multiplicative.ofAdd ((Scheme.Γ.map f.unop.left.op).hom (evalX ψ.unop))
      rw [hnat, unop_comp]
      exact congrArg Multiplicative.ofAdd (evalX_comp ψ.unop (Scheme.Γ.map f.unop.left.op)))

private lemma disproof_main : type_of% @OMA.S_mo_332236.main.{u} := by
  intro h
  obtain ⟨R, ⟨e⟩⟩ := h S0.{u} G0.{u} H_functor.{u} K_functor.{u} ⟨repIso_H.{u}⟩ i_nat.{u}
    (fun T => by
      rw [GrpCat.mono_iff_injective]
      intro a b hab
      exact Multiplicative.toAdd.injective (Subtype.ext (congrArg Multiplicative.toAdd hab)))
  let T1 : Over S0.{u} := Over.mk (𝟙 S0.{u})
  let T : Over S0.{u} := Over.mk (coprod.desc (𝟙 S0.{u}) (𝟙 S0.{u}))
  let ι1 : T1 ⟶ T := Over.homMk coprod.inl (coprod.inl_desc _ _)
  let ι2 : T1 ⟶ T := Over.homMk coprod.inr (coprod.inr_desc _ _)
  let a : K_functor.{u}.obj (Opposite.op T1) :=
    Multiplicative.ofAdd ⟨(1 : Scheme.Γ.obj (Opposite.op T1.left)), ⟨(1 : ℤ), one_zsmul 1⟩⟩
  let b : K_functor.{u}.obj (Opposite.op T1) :=
    Multiplicative.ofAdd ⟨(0 : Scheme.Γ.obj (Opposite.op T1.left)), ⟨(0 : ℤ), zero_zsmul 1⟩⟩
  let fa : T1 ⟶ R := e.inv.app (Opposite.op T1) a
  let fb : T1 ⟶ R := e.inv.app (Opposite.op T1) b
  let fab : T ⟶ R := Over.homMk (coprod.desc fa.left fb.left) (by
    refine coprod.hom_ext ?_ ?_
    · rw [← Category.assoc, coprod.inl_desc, Over.w fa]
      dsimp [T1, T]
      rw [coprod.inl_desc]
    · rw [← Category.assoc, coprod.inr_desc, Over.w fb]
      dsimp [T1, T]
      rw [coprod.inr_desc])
  have hι1 : ι1 ≫ fab = fa := Over.OverMorphism.ext (coprod.inl_desc _ _)
  have hι2 : ι2 ≫ fab = fb := Over.OverMorphism.ext (coprod.inr_desc _ _)
  let x : K_functor.{u}.obj (Opposite.op T) := e.hom.app (Opposite.op T) fab
  have hx1 : (K_functor.{u} ⋙ forget GrpCat.{u}).map ι1.op x = a := by
    have hnat := NatTrans.naturality_apply e.hom ι1.op fab
    have heq : (yoneda.obj R).map ι1.op fab = fa := hι1
    rw [heq] at hnat
    exact hnat.symm.trans (e.inv_hom_id_app_apply (Opposite.op T1) a)
  have hx2 : (K_functor.{u} ⋙ forget GrpCat.{u}).map ι2.op x = b := by
    have hnat := NatTrans.naturality_apply e.hom ι2.op fab
    have heq : (yoneda.obj R).map ι2.op fab = fb := hι2
    rw [heq] at hnat
    exact hnat.symm.trans (e.inv_hom_id_app_apply (Opposite.op T1) b)
  obtain ⟨n, hn⟩ := (Multiplicative.toAdd x).2
  have hn' : n • (1 : Scheme.Γ.obj (Opposite.op T.left)) = (Multiplicative.toAdd x).1 := hn
  have hn1 : (n : Scheme.Γ.obj (Opposite.op T1.left)) = 1 := by
    have h1 : (Scheme.Γ.map ι1.left.op).hom (Multiplicative.toAdd x).1 = 1 :=
      congrArg (fun z => (Multiplicative.toAdd z).1) hx1
    have hm := map_zsmul (Scheme.Γ.map ι1.left.op).hom n (1 : Scheme.Γ.obj (Opposite.op T.left))
    rw [hn', map_one] at hm
    exact (zsmul_one n).symm.trans (hm.symm.trans h1)
  have hn2 : (n : Scheme.Γ.obj (Opposite.op T1.left)) = 0 := by
    have h2 : (Scheme.Γ.map ι2.left.op).hom (Multiplicative.toAdd x).1 = 0 :=
      congrArg (fun z => (Multiplicative.toAdd z).1) hx2
    have hm := map_zsmul (Scheme.Γ.map ι2.left.op).hom n (1 : Scheme.Γ.obj (Opposite.op T.left))
    rw [hn', map_one] at hm
    exact (zsmul_one n).symm.trans (hm.symm.trans h2)
  have h01 : (0 : Scheme.Γ.obj (Opposite.op T1.left)) = 1 := hn2.symm.trans hn1
  have hiso : Scheme.Γ.obj (Opposite.op T1.left) ≅ R0.{u} := Scheme.ΓSpecIso R0.{u}
  have h01' : (0 : R0.{u}) = 1 := by
    have := congrArg hiso.hom.hom h01
    rwa [map_zero, map_one] at this
  have : (0 : ℤ) = 1 := congrArg ULift.down h01'
  omega

end OMA.S_mo_332236.Proof

theorem OMA.solution : type_of% @OMA.S_mo_332236.main :=
  OMA.S_mo_332236.Proof.disproof_main
