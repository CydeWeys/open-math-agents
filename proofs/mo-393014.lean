import OMAStatements.S_mo_393014

open CategoryTheory Abelian Limits

def kill4Prop : ObjectProperty AddCommGrpCat.{0} :=
  fun X => (4 : ℤ) • (𝟙 X) = 0

lemma kill4Prop_eq (X : AddCommGrpCat.{0}) :
    kill4Prop X ↔ ∀ x : X, (4 : ℤ) • x = 0 := by
  constructor
  · intro h x
    exact congrArg (fun f : X ⟶ X => f x) h
  · intro h
    ext x
    exact h x

section
open ZeroObject
instance : kill4Prop.ContainsZero :=
  ⟨⟨0, Limits.isZero_zero AddCommGrpCat.{0}, (Limits.isZero_zero AddCommGrpCat.{0}).eq_of_src _ _⟩⟩
end

instance : kill4Prop.IsClosedUnderIsomorphisms where
  of_iso {X Y} e h := by
    dsimp [kill4Prop] at h ⊢
    calc (4 : ℤ) • (𝟙 Y)
        = (4 : ℤ) • (e.inv ≫ 𝟙 X ≫ e.hom) := by simp
      _ = e.inv ≫ ((4 : ℤ) • 𝟙 X) ≫ e.hom := by
          rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
      _ = 0 := by rw [h, zero_comp, comp_zero]

instance : kill4Prop.IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ h := by
    dsimp [kill4Prop] at h ⊢
    have hmul : ((4 : ℤ) • 𝟙 X) ≫ f = 0 ≫ f := by
      rw [Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id f,
        ← Preadditive.comp_zsmul, h, comp_zero, zero_comp]
    exact (cancel_mono f).mp hmul

instance : kill4Prop.IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ h := by
    dsimp [kill4Prop] at h ⊢
    have hmul : f ≫ ((4 : ℤ) • 𝟙 Y) = f ≫ 0 := by
      rw [Preadditive.comp_zsmul, Category.comp_id, ← Category.id_comp f,
        ← Preadditive.zsmul_comp, h, zero_comp, comp_zero]
    exact (cancel_epi f).mp hmul

instance : kill4Prop.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    ⟨by
      rintro X ⟨F, hF⟩
      change (4 : ℤ) • (𝟙 X) = 0
      refine F.isLimit.hom_ext fun j => ?_
      rw [Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id (F.cone.π.app j),
        ← Preadditive.comp_zsmul, hF j, comp_zero, zero_comp]⟩

theorem kill4PreservesHomology : kill4Prop.ι.PreservesHomology :=
  have := kill4Prop.preservesMonomorphisms_ι_of_isNormalEpiCategory
  have := kill4Prop.preservesCokernels_ι
  Functor.preservesHomology_of_preservesMonos_and_cokernels kill4Prop.ι

theorem kill4PreservesFiniteLimits : PreservesFiniteLimits kill4Prop.ι :=
  have := kill4PreservesHomology
  Functor.preservesFiniteLimits_of_preservesHomology kill4Prop.ι

theorem kill4PreservesFiniteColimits : PreservesFiniteColimits kill4Prop.ι :=
  have := kill4PreservesHomology
  Functor.preservesFiniteColimits_of_preservesHomology kill4Prop.ι

abbrev Z1 : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
abbrev Z2 : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)
abbrev Z4 : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 4)

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

lemma kill4_Z2 : kill4Prop Z2 := by
  rw [kill4Prop_eq]
  intro x
  fin_cases x <;> decide

lemma kill4_Z4 : kill4Prop Z4 := by
  rw [kill4Prop_eq]
  intro x
  fin_cases x <;> decide

abbrev Z2D : kill4Prop.FullSubcategory := ⟨Z2, kill4_Z2⟩
abbrev Z4D : kill4Prop.FullSubcategory := ⟨Z4, kill4_Z4⟩

lemma projective_Z1_aux {A B : AddCommGrpCat.{0}} (f : Z1 ⟶ B) (e : A ⟶ B) [Epi e] :
    ∃ g : Z1 ⟶ A, g ≫ e = f := by
  have hsurj : Function.Surjective e := (AddCommGrpCat.epi_iff_surjective e).mp inferInstance
  obtain ⟨x, hx⟩ := hsurj (f (1 : ℤ))
  let gHom : ℤ →+ A :=
    { toFun := fun n => n • x
      map_zero' := zero_zsmul x
      map_add' := by intro a b; exact add_zsmul x a b }
  refine ⟨AddCommGrpCat.ofHom gHom, ?_⟩
  apply ConcreteCategory.hom_ext
  intro n
  have h1 : (AddCommGrpCat.ofHom gHom ≫ e) (1 : ℤ) = f (1 : ℤ) := by
    simpa [gHom] using hx
  have hn : n • (1 : ℤ) = n := by simp
  have hlhs : (AddCommGrpCat.ofHom gHom ≫ e) n = n • (AddCommGrpCat.ofHom gHom ≫ e) (1 : ℤ) := by
    conv_lhs => rw [← hn]
    exact map_zsmul (AddCommGrpCat.ofHom gHom ≫ e).hom n (1 : ℤ)
  have hrhs : f n = n • f (1 : ℤ) := by
    conv_lhs => rw [← hn]
    exact map_zsmul f.hom n (1 : ℤ)
  rw [hlhs, hrhs, h1]

lemma projective_Z1 : Projective Z1 where
  factors f e _ := projective_Z1_aux f e

lemma projective_Z4D_aux {A B : kill4Prop.FullSubcategory} (f : Z4D ⟶ B) (e : A ⟶ B) [Epi e] :
    ∃ g : Z4D ⟶ A, g ≫ e = f := by
  have := kill4Prop.preservesEpimorphisms_ι_of_isNormalMonoCategory
  have he' : Epi (kill4Prop.ι.map e) := inferInstance
  have hsurj : Function.Surjective e.hom := (AddCommGrpCat.epi_iff_surjective e.hom).mp he'
  obtain ⟨x, hx⟩ := hsurj (f.hom (1 : ZMod 4))
  have hx4 : (4 : ℤ) • x = 0 := (kill4Prop_eq A.obj).mp A.property x
  have hx4n : (4 : ℕ) • x = 0 := by
    change ((4 : ℕ) : ℤ) • x = 0 at hx4
    rwa [natCast_zsmul] at hx4
  let gHom : ZMod 4 →+ A.obj :=
    { toFun := fun k => k.val • x
      map_zero' := by simp
      map_add' := fun a b => by
        have hdiv : (a + b).val + ((a.val + b.val) / 4) * 4 = a.val + b.val := by
          have hmod : (a + b).val = (a.val + b.val) % 4 := ZMod.val_add a b
          rw [hmod, mul_comm]
          exact Nat.mod_add_div (a.val + b.val) 4
        have hsmul : ((a + b).val + ((a.val + b.val) / 4) * 4) • x = (a.val + b.val) • x := by
          rw [hdiv]
        rw [add_smul, mul_smul, hx4n, smul_zero, add_zero] at hsmul
        rw [hsmul, add_smul] }
  refine ⟨kill4Prop.homMk (AddCommGrpCat.ofHom gHom), ?_⟩
  ext1
  apply ConcreteCategory.hom_ext
  intro k
  dsimp only [Z4D, Z4] at k
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective k
  have h1 : e.hom (gHom (1 : ZMod 4)) = f.hom (1 : ZMod 4) := by
    have hg1 : gHom (1 : ZMod 4) = x := by
      change (1 : ZMod 4).val • x = x
      have hval1 : (1 : ZMod 4).val = 1 := by decide
      rw [hval1, one_smul]
    rw [hg1, hx]
  have hn : n • (1 : ZMod 4) = (n : ZMod 4) := by simp
  have hLHS : ((AddCommGrpCat.ofHom gHom) ≫ e.hom) ((n : ZMod 4)) =
      n • e.hom (gHom (1 : ZMod 4)) := by
    conv_lhs => rw [← hn]
    exact map_zsmul ((AddCommGrpCat.ofHom gHom) ≫ e.hom).hom n (1 : ZMod 4)
  have hRHS : f.hom ((n : ZMod 4)) = n • f.hom (1 : ZMod 4) := by
    conv_lhs => rw [← hn]
    exact map_zsmul f.hom.hom n (1 : ZMod 4)
  change ((AddCommGrpCat.ofHom gHom) ≫ e.hom) (n : ZMod 4) = f.hom (n : ZMod 4)
  rw [hLHS, hRHS, h1]

lemma projective_Z4D : Projective Z4D where
  factors f e _ := projective_Z4D_aux f e

abbrev fC : Z1 ⟶ Z1 := (2 : ℤ) • 𝟙 Z1
abbrev gC : Z1 ⟶ Z2 := AddCommGrpCat.ofHom (Int.castAddHom (ZMod 2))

abbrev SC : ShortComplex AddCommGrpCat.{0} where
  X₁ := Z1
  X₂ := Z1
  X₃ := Z2
  f := fC
  g := gC
  zero := by
    apply ConcreteCategory.hom_ext
    intro x
    change (((2 : ℤ) * x : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_mul_right 2 (x : ℤ)

lemma SC_shortExact : SC.ShortExact where
  exact := by
    rw [ShortComplex.ab_exact_iff]
    intro x hx
    change ((x : ℤ) : ZMod 2) = 0 at hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, ?_⟩
    change (2 : ℤ) * y = (x : ℤ)
    norm_cast at hy
    linarith
  mono_f := by
    rw [AddCommGrpCat.mono_iff_injective]
    intro a b hab
    change (2 : ℤ) * a = (2 : ℤ) * b at hab
    linarith
  epi_g := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro y
    dsimp only [SC, Z2] at y
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨n, rfl⟩

def ι24Hom : ZMod 2 →+ ZMod 4 where
  toFun := fun x => 2 * (x.val : ZMod 4)
  map_zero' := by simp
  map_add' := fun a b => by fin_cases a <;> fin_cases b <;> decide

def π42Hom : ZMod 4 →+ ZMod 2 := ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)

abbrev SD : ShortComplex kill4Prop.FullSubcategory where
  X₁ := Z2D
  X₂ := Z4D
  X₃ := Z2D
  f := kill4Prop.homMk (AddCommGrpCat.ofHom ι24Hom)
  g := kill4Prop.homMk (AddCommGrpCat.ofHom π42Hom)
  zero := by
    ext1
    apply ConcreteCategory.hom_ext
    intro x
    dsimp only [Z2D, Z2] at x
    change π42Hom (ι24Hom x) = 0
    fin_cases x <;> decide

lemma SD_shortExact : SD.ShortExact := by
  refine ShortExact.reflects_shortExact_of_faithful kill4Prop.ι ?_
  exact
    { exact := by
        rw [ShortComplex.ab_exact_iff]
        intro x hx
        change π42Hom (x : ZMod 4) = 0 at hx
        rcases zmod4_cases x with h0 | h1 | h2 | h3
        · exact ⟨(0 : ZMod 2), by change ι24Hom 0 = _; rw [h0]; decide⟩
        · exfalso; rw [h1] at hx; revert hx; decide
        · exact ⟨(1 : ZMod 2), by change ι24Hom 1 = _; rw [h2]; decide⟩
        · exfalso; rw [h3] at hx; revert hx; decide
      mono_f := by
        rw [AddCommGrpCat.mono_iff_injective]
        intro a b hab
        change ι24Hom (a : ZMod 2) = ι24Hom (b : ZMod 2) at hab
        rcases zmod2_cases a with ha | ha <;> rcases zmod2_cases b with hb | hb
        · exact ha.trans hb.symm
        · exfalso; rw [ha, hb] at hab; revert hab; decide
        · exfalso; rw [ha, hb] at hab; revert hab; decide
        · exact ha.trans hb.symm
      epi_g := by
        rw [AddCommGrpCat.epi_iff_surjective]
        intro y
        rcases zmod2_cases y with hy | hy
        · exact ⟨(0 : ZMod 4), by change π42Hom 0 = _; rw [hy]; decide⟩
        · exact ⟨(1 : ZMod 4), by change π42Hom 1 = _; rw [hy]; decide⟩ }

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393014.main) := by
  intro hmain
  have : PreservesFiniteLimits kill4Prop.ι := kill4PreservesFiniteLimits
  have : PreservesFiniteColimits kill4Prop.ι := kill4PreservesFiniteColimits
  have : HasExt.{1} AddCommGrpCat.{0} := HasExt.standard AddCommGrpCat.{0}
  have : HasExt.{1} kill4Prop.FullSubcategory := HasExt.standard kill4Prop.FullSubcategory
  have hinj := hmain AddCommGrpCat.{0} kill4Prop Z2D Z2D 2
  have hC_zero : ∀ e : Ext.{1} Z2 Z2 2, e = 0 := by
    intro e
    have : Projective SC.X₁ := projective_Z1
    have : Projective SC.X₂ := projective_Z1
    have hcomp : (Ext.mk₀ SC.g).comp e (zero_add 2) = 0 :=
      Ext.eq_zero_of_projective _
    obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ (hS := SC_shortExact) (Y := Z2) e hcomp
      (n₀ := 1) rfl
    have hx₁0 : x₁ = 0 := Ext.eq_zero_of_projective x₁
    rw [← hx₁, hx₁0, Ext.comp_zero]
  let e2 : Ext.{1} Z2D Z2D 2 := SD_shortExact.extClass.comp SD_shortExact.extClass rfl
  have he2_ne : e2 ≠ 0 := by
    intro h0
    have : Projective SD.X₂ := projective_Z4D
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ (hS := SD_shortExact) (Y := Z2D)
      SD_shortExact.extClass (n₀ := 1) rfl h0
    have hx₂0 : x₂ = 0 := Ext.eq_zero_of_projective x₂
    have hext1 : SD_shortExact.extClass = 0 := by
      rw [← hx₂, hx₂0, Ext.comp_zero]
    have hcomp1 : SD_shortExact.extClass.comp (Ext.mk₀ (𝟙 Z2D)) (add_zero 1) = 0 := by
      rw [hext1, Ext.zero_comp]
    obtain ⟨rExt, hrExt⟩ := Ext.contravariant_sequence_exact₁ (hS := SD_shortExact) (Y := Z2D)
      (Ext.mk₀ (𝟙 Z2D)) (n₀ := 0) rfl hcomp1
    obtain ⟨r, hr⟩ := (Ext.mk₀_bijective (X := Z4D) (Y := Z2D)).surjective rExt
    have hmk : Ext.mk₀ (SD.f ≫ r) = Ext.mk₀ (𝟙 Z2D) := by
      rw [← Ext.mk₀_comp_mk₀, hr, hrExt]
    have hsplit : SD.f ≫ r = 𝟙 Z2D := (Ext.mk₀_bijective (X := Z2D) (Y := Z2D)).injective hmk
    have heval : r.hom (ι24Hom 1) = (1 : ZMod 2) :=
      congrArg (fun f : Z2D ⟶ Z2D => f.hom (1 : ZMod 2)) hsplit
    have h2 : ι24Hom (1 : ZMod 2) = (1 : ZMod 4) + (1 : ZMod 4) := by decide
    have hr2 : r.hom (ι24Hom 1) = 0 := by
      rw [h2, map_add]
      let y : ZMod 2 := r.hom (1 : ZMod 4)
      change y + y = 0
      rcases zmod2_cases y with hy | hy <;> rw [hy] <;> decide
    rw [hr2] at heval
    exact absurd heval (by decide)
  have hmap : e2.mapExactFunctor kill4Prop.ι = (0 : Ext.{1} Z2D Z2D 2).mapExactFunctor kill4Prop.ι := by
    rw [hC_zero (e2.mapExactFunctor kill4Prop.ι),
      hC_zero ((0 : Ext.{1} Z2D Z2D 2).mapExactFunctor kill4Prop.ι)]
  exact he2_ne (hinj hmap)
