import OMAStatements.S_mo_299629

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_299629

private def mul2 : ZMod 4 →ₗ[ZMod 4] ZMod 4 :=
  LinearMap.mulLeft (ZMod 4) (2 : ZMod 4)

private lemma mul2_comp_mul2 : mul2.comp mul2 = 0 := by
  ext
  simp [mul2]
  decide

private lemma two_smul_ker_eq_zero (m : LinearMap.ker mul2) : (2 : ZMod 4) • m = 0 := by
  ext
  have hm := m.2
  simp only [LinearMap.mem_ker, mul2, LinearMap.mulLeft_apply] at hm
  simpa [smul_eq_mul] using hm

private noncomputable def FObj (n : ℤ) : ModuleCat.{0} (ZMod 4) :=
  if 0 ≤ n then ModuleCat.of (ZMod 4) (ZMod 4) else ModuleCat.of (ZMod 4) PUnit

private noncomputable def Fd (n : ℤ) : FObj n ⟶ FObj (n + 1) :=
  if h : 0 ≤ n then
    eqToHom (by dsimp [FObj]; rw [if_pos h]) ≫
      ModuleCat.ofHom mul2 ≫
      eqToHom (by dsimp [FObj]; rw [if_pos (by omega)])
  else 0

private lemma Fsq (n : ℤ) : Fd n ≫ Fd (n + 1) = 0 := by
  by_cases h : 0 ≤ n
  · have h1 : 0 ≤ n + 1 := by omega
    dsimp [Fd]
    rw [dif_pos h, dif_pos h1]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (ModuleCat.ofHom mul2), ← ModuleCat.ofHom_comp, mul2_comp_mul2,
      ModuleCat.ofHom_zero, zero_comp, comp_zero]
  · dsimp [Fd]
    rw [dif_neg h, zero_comp]

private noncomputable def FComplex : CochainComplex (ModuleCat.{0} (ZMod 4)) ℤ :=
  CochainComplex.of FObj Fd Fsq

private noncomputable def MMod : ModuleCat.{0} (ZMod 4) :=
  ModuleCat.of (ZMod 4) (LinearMap.ker mul2)

private noncomputable def ι0 : MMod ⟶ FComplex.X 0 :=
  ModuleCat.ofHom (LinearMap.ker mul2).subtype ≫
    eqToHom (by simp [FComplex, CochainComplex.of, FObj])

private noncomputable def ιMap :
    (HomologicalComplex.single (ModuleCat.{0} (ZMod 4)) (ComplexShape.up ℤ) 0).obj MMod ⟶
      FComplex where
  f n := if h : n = 0 then
    eqToHom (by subst h; rfl) ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 MMod).hom ≫
      ι0 ≫ eqToHom (by subst h; rfl)
    else 0
  comm' i j hij := by
    rw [HomologicalComplex.single_obj_d, zero_comp]
    by_cases hi : i = 0
    · subst hi
      have hj : j = 1 := by
        have h' : (0 : ℤ) + 1 = j := by simpa [ComplexShape.up] using hij
        omega
      subst hj
      dsimp
      simp only [Category.id_comp, Category.comp_id]
      change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 MMod).hom ≫ ι0) ≫
        FComplex.d 0 1 = 0
      rw [Category.assoc]
      suffices h0 : ι0 ≫ FComplex.d 0 1 = 0 by rw [h0, comp_zero]
      let e20 : FComplex.X 0 ≅ ModuleCat.of (ZMod 4) (ZMod 4) :=
        eqToIso (by simp [FComplex, CochainComplex.of, FObj])
      let e21 : FComplex.X 1 ≅ ModuleCat.of (ZMod 4) (ZMod 4) :=
        eqToIso (by simp [FComplex, CochainComplex.of, FObj])
      have hd01 : FComplex.d 0 1 = e20.hom ≫ ModuleCat.ofHom mul2 ≫ e21.inv := rfl
      rw [hd01]
      ext x
      have hx : e20.hom (ι0 x) = x.1 := rfl
      change e21.inv (mul2 (e20.hom (ι0 x))) = 0
      rw [hx, x.2, map_zero]
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 MMod i hi).eq_of_src _ _

private lemma isZero_FComplex_of_neg {i : ℤ} (hi : i < 0) : IsZero (FComplex.X i) := by
  have hneg : ¬ (0 ≤ i) := by omega
  let e : FComplex.X i ≅ ModuleCat.of (ZMod 4) PUnit :=
    eqToIso (by dsimp [FComplex, CochainComplex.of, FObj]; rw [if_neg hneg])
  refine Limits.IsZero.of_iso ?_ e
  refine { unique_to := fun Y => ⟨?_⟩, unique_from := fun Y => ⟨?_⟩ }
  · exact
      { default := 0
        uniq := fun g => by
          ext ⟨⟩
          rw [show PUnit.unit = (0 : PUnit) from rfl, map_zero, map_zero] }
  · exact
      { default := 0
        uniq := fun g => by ext x }

private lemma quasiIso_ιMap : QuasiIso ιMap := by
  constructor
  intro i
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · rw [quasiIsoAt_iff_exactAt _ i
      (HomologicalComplex.exactAt_single_obj _ 0 MMod i hi.ne)]
    exact HomologicalComplex.ExactAt.of_isZero (isZero_FComplex_of_neg hi)
  · rw [quasiIsoAt_iff' _ (-1) 0 1 (by simp) (by simp)]
    let S₁ := ((HomologicalComplex.single (ModuleCat.{0} (ZMod 4))
      (ComplexShape.up ℤ) 0).obj MMod).sc' (-1) 0 1
    let S₂ := FComplex.sc' (-1) 0 1
    let e₁ : S₁.X₂ ≅ MMod := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 MMod
    have hS₁g : S₁.g = 0 := rfl
    have hS₁f : S₁.f = 0 := rfl
    let h₁ : S₁.LeftHomologyData :=
      { K := MMod
        H := MMod
        i := e₁.inv
        π := 𝟙 MMod
        wi := by rw [hS₁g, comp_zero]
        hi := KernelFork.IsLimit.ofι e₁.inv (by rw [hS₁g, comp_zero])
          (fun k _ => k ≫ e₁.hom)
          (fun k _ => by simp)
          (fun k _ m hm => by
            rw [← hm, Category.assoc, e₁.inv_hom_id, Category.comp_id])
        wπ := by
          have hz : IsZero S₁.X₁ := by
            change IsZero (((HomologicalComplex.single (ModuleCat.{0} (ZMod 4))
              (ComplexShape.up ℤ) 0).obj MMod).X (-1))
            exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 MMod (-1) (by omega)
          exact hz.eq_of_src _ _
        hπ := CokernelCofork.IsColimit.ofπ (𝟙 MMod) (by
            have hz : IsZero S₁.X₁ := by
              change IsZero (((HomologicalComplex.single (ModuleCat.{0} (ZMod 4))
                (ComplexShape.up ℤ) 0).obj MMod).X (-1))
              exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 MMod (-1) (by omega)
            exact hz.eq_of_src _ _)
          (fun k _ => k)
          (fun k _ => Category.id_comp _)
          (fun k _ m hm => by simpa using hm) }
    let e₂ : FComplex.X 0 ≅ ModuleCat.of (ZMod 4) (ZMod 4) :=
      eqToIso (by simp [FComplex, CochainComplex.of, FObj])
    let e₂₁ : FComplex.X 1 ≅ ModuleCat.of (ZMod 4) (ZMod 4) :=
      eqToIso (by simp [FComplex, CochainComplex.of, FObj])
    have hS₂g : S₂.g = e₂.hom ≫ ModuleCat.ofHom mul2 ≫ e₂₁.inv := by
      rfl
    have hwi₂ : ι0 ≫ S₂.g = 0 := by
      rw [hS₂g]
      ext x
      have hx : e₂.hom (ι0 x) = x.1 := rfl
      change e₂₁.inv (mul2 (e₂.hom (ι0 x))) = 0
      rw [hx, x.2, map_zero]
    let h₂ : S₂.LeftHomologyData :=
      { K := MMod
        H := MMod
        i := ι0
        π := 𝟙 MMod
        wi := hwi₂
        hi := KernelFork.IsLimit.ofι ι0 hwi₂
          (fun k hk => ModuleCat.ofHom ((k ≫ e₂.hom).hom.codRestrict (LinearMap.ker mul2) (fun x => by
            have hcond : (k ≫ S₂.g) x = 0 := by rw [hk]; rfl
            rw [hS₂g] at hcond
            change (e₂₁.inv ((ModuleCat.ofHom mul2) ((e₂.hom (k x))))) = 0 at hcond
            exact (ModuleCat.mono_iff_injective e₂₁.inv).mp inferInstance (by simpa using hcond))))
          (fun k _ => by
            ext x
            exact (ModuleCat.mono_iff_injective e₂.hom).mp inferInstance rfl)
          (fun k _ m hm => by
            ext x
            have hmx : ι0 (m x) = k x := by rw [← hm]; rfl
            have hmx' : e₂.hom (ι0 (m x)) = e₂.hom (k x) := congrArg e₂.hom hmx
            change (m x).1 = e₂.hom (k x) at hmx'
            exact Subtype.ext hmx')
        wπ := (isZero_FComplex_of_neg (i := -1) (by omega)).eq_of_src _ _
        hπ := CokernelCofork.IsColimit.ofπ (𝟙 MMod)
          ((isZero_FComplex_of_neg (i := -1) (by omega)).eq_of_src _ _)
          (fun k _ => k)
          (fun k _ => Category.id_comp _)
          (fun k _ m hm => by simpa using hm) }
    let γ : ShortComplex.LeftHomologyMapData
        ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} (ZMod 4))
          (ComplexShape.up ℤ) (-1) 0 1).map ιMap) h₁ h₂ :=
      { φK := 𝟙 MMod
        φH := 𝟙 MMod
        commi := by
          ext x
          rfl
        commf' := by
          have hz : IsZero S₁.X₁ := by
            change IsZero (((HomologicalComplex.single (ModuleCat.{0} (ZMod 4))
              (ComplexShape.up ℤ) 0).obj MMod).X (-1))
            exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 MMod (-1) (by omega)
          exact hz.eq_of_src _ _
        commπ := by rfl }
    exact (γ.quasiIso_iff).mpr inferInstance
  · rw [quasiIsoAt_iff_exactAt _ i
      (HomologicalComplex.exactAt_single_obj _ 0 MMod i hi.ne')]
    rw [HomologicalComplex.exactAt_iff' _ (i - 1) i (i + 1) (by simp) (by simp)]
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change (FComplex.d i (i + 1)) x = 0 at hx
    let ei0 : FComplex.X (i - 1) ≅ ModuleCat.of (ZMod 4) (ZMod 4) :=
      eqToIso (by dsimp [FComplex, CochainComplex.of, FObj]; rw [if_pos (by omega)])
    let ei1 : FComplex.X i ≅ ModuleCat.of (ZMod 4) (ZMod 4) :=
      eqToIso (by dsimp [FComplex, CochainComplex.of, FObj]; rw [if_pos (by omega)])
    let ei2 : FComplex.X (i + 1) ≅ ModuleCat.of (ZMod 4) (ZMod 4) :=
      eqToIso (by dsimp [FComplex, CochainComplex.of, FObj]; rw [if_pos (by omega)])
    have hdi : FComplex.d i (i + 1) = ei1.hom ≫ ModuleCat.ofHom mul2 ≫ ei2.inv := by
      dsimp [FComplex, CochainComplex.of, CochainComplex.of.d, Fd]
      rw [if_pos rfl, dif_pos (by omega)]
      simp only [Category.comp_id]
      rfl
    have hdi0 : FComplex.d (i - 1) i = ei0.hom ≫ ModuleCat.ofHom mul2 ≫ ei1.inv := by
      dsimp [FComplex, CochainComplex.of, CochainComplex.of.d, Fd]
      rw [dif_pos (by omega), dif_pos (by omega)]
      simp only [Category.assoc, eqToHom_trans]
      rfl
    rw [hdi] at hx
    change ei2.inv (mul2 (ei1.hom x)) = 0 at hx
    have hx' : mul2 (ei1.hom x) = 0 :=
      (ModuleCat.mono_iff_injective ei2.inv).mp inferInstance (by simpa using hx)
    have hex : ∃ y : ZMod 4, mul2 y = ei1.hom x := by
      have : ∀ z : ZMod 4, mul2 z = 0 → ∃ y : ZMod 4, mul2 y = z := by
        intro z hz
        fin_cases z
        · exact ⟨0, by simp [mul2]; rfl⟩
        · exfalso; revert hz; simp [mul2]; decide
        · exact ⟨1, by simp [mul2]; rfl⟩
        · exfalso; revert hz; simp [mul2]; decide
      exact this (ei1.hom x) hx'
    obtain ⟨y, hy⟩ := hex
    refine ⟨ei0.inv y, ?_⟩
    change (FComplex.d (i - 1) i) (ei0.inv y) = x
    rw [hdi0]
    change ei1.inv (mul2 ((ei0.inv ≫ ei0.hom) y)) = x
    rw [Iso.inv_hom_id, ModuleCat.id_apply, hy]
    change (ei1.hom ≫ ei1.inv) x = x
    rw [Iso.hom_inv_id]
    rfl

end OMA.S_mo_299629

section
open OMA.S_mo_299629

theorem OMA.solution : type_of% @OMA.S_mo_299629.main := by
  intro h
  let _ := HasDerivedCategory.standard (ModuleCat.{0} (ZMod 4))
  have : QuasiIso ιMap := quasiIso_ιMap
  have hfree : ∀ n : ℤ, Module.Free (ZMod 4) (FComplex.X n) := by
    intro n
    by_cases hn : 0 ≤ n
    · let e : FComplex.X n ≅ ModuleCat.of (ZMod 4) (ZMod 4) :=
        eqToIso (by dsimp [FComplex, CochainComplex.of, FObj]; rw [if_pos hn])
      let l : ZMod 4 ≃ₗ[ZMod 4] FComplex.X n :=
        { toFun := e.inv
          invFun := e.hom
          map_add' := map_add _
          map_smul' := map_smul _
          left_inv := fun x => by change (e.inv ≫ e.hom) x = x; simp
          right_inv := fun x => by change (e.hom ≫ e.inv) x = x; simp }
      exact Module.Free.of_equiv l
    · let e : FComplex.X n ≅ ModuleCat.of (ZMod 4) PUnit :=
        eqToIso (by dsimp [FComplex, CochainComplex.of, FObj]; rw [if_neg hn])
      let l : PUnit ≃ₗ[ZMod 4] FComplex.X n :=
        { toFun := e.inv
          invFun := e.hom
          map_add' := map_add _
          map_smul' := map_smul _
          left_inv := fun x => by change (e.inv ≫ e.hom) x = x; simp
          right_inv := fun x => by change (e.hom ≫ e.inv) x = x; simp }
      have : Module.Free (ZMod 4) PUnit := Module.Free.of_subsingleton (ZMod 4) PUnit
      exact Module.Free.of_equiv l
  have hiso : Nonempty (DerivedCategory.Q.obj FComplex ≅ DerivedCategory.Q.obj
      ((HomologicalComplex.single (ModuleCat.{0} (ZMod 4)) (ComplexShape.up ℤ) 0).obj MMod)) :=
    ⟨(asIso (DerivedCategory.Q.map ιMap)).symm⟩
  obtain ⟨f, hf⟩ := h (ZMod 4) MMod FComplex hfree hiso
  have hcomp0 : ιMap ≫ f = 0 := by
    refine HomologicalComplex.from_single_hom_ext ?_
    ext x
    change (f.f 0) ((ιMap.f 0) x) = 0
    let eS := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 MMod
    let e2 : FComplex.X 0 ≅ ModuleCat.of (ZMod 4) (ZMod 4) :=
      eqToIso (by simp [FComplex, CochainComplex.of, FObj])
    let m : LinearMap.ker mul2 := eS.hom x
    have hm : mul2 m.1 = 0 := m.2
    have hex : ∃ y : ZMod 4, (2 : ZMod 4) • y = m.1 := by
      have : ∀ z : ZMod 4, mul2 z = 0 → ∃ y : ZMod 4, (2 : ZMod 4) • y = z := by
        intro z hz
        fin_cases z
        · exact ⟨0, by simp [smul_eq_mul]; rfl⟩
        · exfalso; revert hz; simp [mul2]; decide
        · exact ⟨1, by simp [smul_eq_mul]; rfl⟩
        · exfalso; revert hz; simp [mul2]; decide
      exact this m.1 hm
    obtain ⟨y, hy⟩ := hex
    have hι : (ιMap.f 0) x = (2 : ZMod 4) • e2.inv y := by
      apply (ModuleCat.mono_iff_injective e2.hom).mp inferInstance
      rw [map_smul]
      change e2.hom ((ιMap.f 0) x) = (2 : ZMod 4) • (e2.inv ≫ e2.hom) y
      have hleft : e2.hom ((ιMap.f 0) x) = m.1 := by
        rfl
      rw [Iso.inv_hom_id, ModuleCat.id_apply, hleft, ← hy]
    rw [hι, map_smul]
    apply (ModuleCat.mono_iff_injective eS.hom).mp inferInstance
    rw [map_smul, map_zero]
    exact two_smul_ker_eq_zero _
  have : QuasiIso (ιMap ≫ f) := inferInstance
  have hiso0 : IsIso (HomologicalComplex.homologyMap (ιMap ≫ f) 0) := inferInstance
  rw [hcomp0, HomologicalComplex.homologyMap_zero] at hiso0
  have hid0 : (𝟙 (((HomologicalComplex.single (ModuleCat.{0} (ZMod 4))
      (ComplexShape.up ℤ) 0).obj MMod).homology 0)) = 0 := by
    rw [← @IsIso.hom_inv_id _ _ _ _ (0 : (((HomologicalComplex.single (ModuleCat.{0} (ZMod 4))
      (ComplexShape.up ℤ) 0).obj MMod).homology 0) ⟶ (((HomologicalComplex.single (ModuleCat.{0} (ZMod 4))
      (ComplexShape.up ℤ) 0).obj MMod).homology 0)) hiso0, Limits.zero_comp]
  let twoKer : LinearMap.ker mul2 := ⟨2, show mul2 2 = 0 by simp [mul2]; decide⟩
  let isoH := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 MMod
  have hidM : (𝟙 MMod) = 0 := by
    calc
      𝟙 MMod = isoH.inv ≫ isoH.hom := isoH.inv_hom_id.symm
      _ = isoH.inv ≫ 𝟙 _ ≫ isoH.hom := by simp
      _ = isoH.inv ≫ 0 ≫ isoH.hom := by rw [hid0]
      _ = 0 := by simp
  have h2eq0 : twoKer = 0 := congrArg (fun (φ : MMod ⟶ MMod) => φ twoKer) hidM
  have h2val : (2 : ZMod 4) = 0 := congrArg Subtype.val h2eq0
  revert h2val
  decide

end
