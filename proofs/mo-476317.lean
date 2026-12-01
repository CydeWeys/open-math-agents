import OMAStatements.S_mo_476317

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_476317.main := by
  intro C _ _ _ _ _ U D X _ i _ d h
  have : (tensorRight X).IsRightAdjoint := (tensorRightAdjunction (ᘁX) X).isRightAdjoint
  let e₁ : (kernel d) ⊗ X ≅ kernel (d ▷ X) := PreservesKernel.iso (tensorRight X) d
  have he₁ : e₁.hom ≫ kernel.ι (d ▷ X) = (kernel.ι d) ▷ X := by
    dsimp [e₁]
    rw [PreservesKernel.iso_hom]
    simpa using kernelComparison_comp_ι d (tensorRight X)
  let e₂ : kernel (d ▷ X) ≅ kernel h :=
    { hom := kernel.lift h (kernel.ι (d ▷ X) ≫ (λ_ X).hom) (by
        dsimp [h]
        rw [Category.assoc, Iso.hom_inv_id_assoc, kernel.condition])
      inv := kernel.lift (d ▷ X) (kernel.ι h ≫ (λ_ X).inv) (by
        simp [h])
      hom_inv_id := by ext; simp
      inv_hom_id := by ext; simp }
  refine ⟨e₁ ≪≫ e₂, ?_⟩
  simp only [Iso.trans_hom, Category.assoc, e₂, kernel.lift_ι]
  rw [← Category.assoc, he₁]
