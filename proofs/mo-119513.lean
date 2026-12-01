import OMAStatements.S_mo_119513

/-!
# Proof of mo-119513 (Homotopy equivalence of mapping cones)
-/

open CategoryTheory CategoryTheory.Limits CochainComplex Pretriangulated

namespace OMA.P_mo_119513

open OMA.S_mo_119513

theorem main_proof : ∀ {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
    {X₁ X₁' X₂ X₂' : CochainComplex C ℤ}
    (e₁ : HomotopyEquiv X₁ X₁') (e₂ : HomotopyEquiv X₂ X₂') (f : X₁ ⟶ X₂),
    ∃ e : HomotopyEquiv (CochainComplex.mappingCone f)
        (CochainComplex.mappingCone (e₁.inv ≫ f ≫ e₂.hom)),
      e.hom = CochainComplex.mappingCone.mapOfHomotopy (squareHomotopy e₁ e₂ f) := by
  intro C _ _ _ _ X₁ X₁' X₂ X₂' e₁ e₂ f
  let H := squareHomotopy e₁ e₂ f
  let φ := mappingCone.trianglehMapOfHomotopy H
  have hT₁ : mappingCone.triangleh f ∈ distinguishedTriangles := ⟨_, _, _, ⟨Iso.refl _⟩⟩
  have hT₂ : mappingCone.triangleh (e₁.inv ≫ f ≫ e₂.hom) ∈ distinguishedTriangles :=
    ⟨_, _, _, ⟨Iso.refl _⟩⟩
  have h₁ : IsIso φ.hom₁ := by
    change IsIso (HomotopyCategory.isoOfHomotopyEquiv e₁).hom
    infer_instance
  have h₂ : IsIso φ.hom₂ := by
    change IsIso (HomotopyCategory.isoOfHomotopyEquiv e₂).hom
    infer_instance
  have h₃ : IsIso φ.hom₃ := Pretriangulated.isIso₃_of_isIso₁₂ φ hT₁ hT₂ h₁ h₂
  let i : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj (mappingCone f) ≅
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj (mappingCone (e₁.inv ≫ f ≫ e₂.hom)) :=
    @asIso _ _ _ _ φ.hom₃ h₃
  let e' := HomotopyCategory.homotopyEquivOfIso i
  have hmap : (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (mappingCone.mapOfHomotopy H) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map e'.hom := by
    change φ.hom₃ = (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map i.hom.out
    simp [i]
    rfl
  have hhom : Homotopy (mappingCone.mapOfHomotopy H) e'.hom :=
    HomotopyCategory.homotopyOfEq _ _ hmap
  refine ⟨⟨mappingCone.mapOfHomotopy H, e'.inv,
    (hhom.compRight e'.inv).trans e'.homotopyHomInvId,
    (hhom.compLeft e'.inv).trans e'.homotopyInvHomId⟩, rfl⟩

end OMA.P_mo_119513

theorem OMA.solution : type_of% @OMA.S_mo_119513.main := OMA.P_mo_119513.main_proof
