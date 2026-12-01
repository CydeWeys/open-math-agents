import OMAStatements.S_mo_447433

open OMA.S_mo_447433 CategoryTheory MonoidalCategory

private noncomputable def twistScalar (X : FGModuleCat.{0} ℚ) : ℚ :=
  (-1 : ℚ) ^ (padicValNat 2 (Module.finrank ℚ X))

private lemma twistScalar_sq (X : FGModuleCat.{0} ℚ) :
    twistScalar X * twistScalar X = 1 := by
  simp only [twistScalar, ← pow_add, ← two_mul]
  simp

private noncomputable def myTwist (X : FGModuleCat.{0} ℚ) : X ≅ X where
  hom := twistScalar X • 𝟙 X
  inv := twistScalar X • 𝟙 X
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, twistScalar_sq, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, twistScalar_sq, one_smul]

private lemma myTwist_unit : (myTwist (𝟙_ (FGModuleCat.{0} ℚ))).hom = 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  have hdim : Module.finrank ℚ (𝟙_ (FGModuleCat.{0} ℚ)) = 1 :=
    Module.finrank_self ℚ
  simp [myTwist, twistScalar, hdim]

private lemma finrank_tensor (X Y : FGModuleCat.{0} ℚ) :
    Module.finrank ℚ ↑(X ⊗ Y) = Module.finrank ℚ ↑X * Module.finrank ℚ ↑Y := by
  change Module.finrank ℚ (TensorProduct ℚ ↑X ↑Y) = _
  exact Module.finrank_tensorProduct

private lemma myTwist_tensor (X Y : FGModuleCat.{0} ℚ) :
    (myTwist (X ⊗ Y)).hom =
      MonoidalCategoryStruct.tensorHom (myTwist X).hom (myTwist Y).hom ≫
        (BraidedCategory.braiding X Y).hom ≫ (BraidedCategory.braiding Y X).hom := by
  rw [SymmetricCategory.symmetry, Category.comp_id]
  simp only [myTwist]
  by_cases hX : Module.finrank ℚ ↑X = 0
  · have hXY : Module.finrank ℚ ↑(X ⊗ Y) = 0 := by rw [finrank_tensor, hX, zero_mul]
    have : Subsingleton ↑(X ⊗ Y) := Module.finrank_zero_iff.mp hXY
    apply FGModuleCat.hom_ext
    ext v
    exact Subsingleton.elim _ _
  by_cases hY : Module.finrank ℚ ↑Y = 0
  · have hXY : Module.finrank ℚ ↑(X ⊗ Y) = 0 := by rw [finrank_tensor, hY, mul_zero]
    have : Subsingleton ↑(X ⊗ Y) := Module.finrank_zero_iff.mp hXY
    apply FGModuleCat.hom_ext
    ext v
    exact Subsingleton.elim _ _
  have hs : twistScalar (X ⊗ Y) = twistScalar X * twistScalar Y := by
    simp only [twistScalar, finrank_tensor, padicValNat.mul hX hY, pow_add]
  rw [hs, MonoidalCategory.tensorHom_def]
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [← MonoidalCategory.tensorHom_def, MonoidalCategory.id_tensorHom_id,
    mul_comm (twistScalar X) (twistScalar Y)]

private lemma myTwist_dual (X : FGModuleCat.{0} ℚ) :
    (myTwist (HasRightDual.rightDual X)).hom = rightAdjointMate (myTwist X).hom := by
  have hdim : Module.finrank ℚ ↑(HasRightDual.rightDual X) = Module.finrank ℚ ↑X := by
    change Module.finrank ℚ (Module.Dual ℚ ↑X) = Module.finrank ℚ ↑X
    exact Subspace.dual_finrank_eq
  have hs : twistScalar (HasRightDual.rightDual X) = twistScalar X := by
    simp only [twistScalar, hdim]
  simp only [myTwist, hs]
  have hid : rightAdjointMate (𝟙 X) = 𝟙 (HasRightDual.rightDual X) := rightAdjointMate_id
  dsimp only [rightAdjointMate] at hid ⊢
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, hid]

theorem OMA.solution : type_of% @OMA.S_mo_447433.main := by
  intro h
  have htwist : IsTwist (myTwist : ∀ X : FGModuleCat.{0} ℚ, X ≅ X) :=
    ⟨myTwist_unit, myTwist_tensor, myTwist_dual⟩
  let X : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  let Y : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)
  let f : X ⟶ Y := FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) (fun _ => 1))
  have hnat := h (FGModuleCat.{0} ℚ) myTwist htwist X Y f
  have hdimX : Module.finrank ℚ ↑X = 1 := Module.finrank_self ℚ
  have hdimY : Module.finrank ℚ ↑Y = 2 := Module.finrank_fin_fun ℚ
  have hsX : twistScalar X = 1 := by simp [twistScalar, hdimX]
  have hsY : twistScalar Y = -1 := by simp [twistScalar, hdimY]
  have hnat' : -f = f := by
    simpa [myTwist, hsX, hsY, Preadditive.comp_neg] using hnat
  have h1 := congrArg (fun (g : X ⟶ Y) => (g.hom.hom (1 : ℚ)) 0) hnat'
  change -((f.hom.hom (1 : ℚ)) 0) = (f.hom.hom (1 : ℚ)) 0 at h1
  have hf1 : (f.hom.hom (1 : ℚ)) 0 = 1 := by
    change (LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ) (fun _ => 1) 1) 0 = 1
    simp
  rw [hf1] at h1
  norm_num at h1
