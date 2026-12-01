import OMAStatements.S_mo_242399

open AlgebraicGeometry CategoryTheory OMA.S_mo_242399

theorem OMA.solution : type_of% @OMA.S_mo_242399.main := by
  intro k K L Ω _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Y sX sY f _ _ x _ y _ hxf σ
  rw [Category.assoc, Category.assoc, hxf, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  ext a
  dsimp
  rw [← IsScalarTower.algebraMap_apply K L Ω]
  exact σ.commutes a
