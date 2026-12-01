import OMAStatements.S_mo_150703

namespace MO150703

theorem main_proof : ∀ (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [FirstCountableTopology G],
    letI := IsTopologicalAddGroup.rightUniformSpace G
    letI _ : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
    T2Space (UniformSpace.Completion G) ∧
      ∃ e : UniformSpace.Completion G ≃+ UniformSpace.Completion (UniformSpace.Completion G),
        Continuous e ∧ Continuous e.symm := by
  intro G _ _ _ _
  let := IsTopologicalAddGroup.rightUniformSpace G
  let : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  refine ⟨inferInstance, ?_⟩
  let H := UniformSpace.Completion G
  let toH : H →+ UniformSpace.Completion H := UniformSpace.Completion.toCompl
  let fromH : UniformSpace.Completion H →+ H :=
    (AddMonoidHom.id H).extension continuous_id
  have hleft : Function.LeftInverse fromH toH := fun x =>
    AddMonoidHom.extension_coe (AddMonoidHom.id H) continuous_id x
  have hright : Function.RightInverse fromH toH := by
    intro y
    refine UniformSpace.Completion.ext'
      (UniformSpace.Completion.continuous_toCompl.comp
        (AddMonoidHom.continuous_extension (AddMonoidHom.id H) continuous_id))
      continuous_id (fun x => ?_) y
    change toH (fromH (toH x)) = toH x
    rw [hleft x]
  refine ⟨⟨⟨toH, fromH, hleft, hright⟩, toH.map_add⟩,
    UniformSpace.Completion.continuous_toCompl,
    AddMonoidHom.continuous_extension (AddMonoidHom.id H) continuous_id⟩

end MO150703

theorem OMA.solution : type_of% @OMA.S_mo_150703.main :=
  MO150703.main_proof
