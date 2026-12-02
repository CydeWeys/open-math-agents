import OMAStatements.S_mo_495702

namespace OMA.P495702

open CategoryTheory CategoryTheory.Limits

/-! ### Part 1: Forward direction `ModuleCat R ≌ ModuleCat S → FGModuleCat R ≌ FGModuleCat S` -/

/-- A family of morphisms `{f i : N i ⟶ M}` is jointly epimorphic. -/
private def IsJointlyEpi {C : Type*} [Category C] {ι : Type} {N : ι → C} {M : C}
    (f : ∀ i, N i ⟶ M) : Prop :=
  ∀ {Z : C} (g₁ g₂ : M ⟶ Z), (∀ i, f i ≫ g₁ = f i ≫ g₂) → g₁ = g₂

/-- Purely categorical characterization of finitely generated modules in `ModuleCat.{0} R`:
every jointly epimorphic small family into `M` has a finite jointly epimorphic subfamily. -/
private def IsCatFG {C : Type*} [Category C] (M : C) : Prop :=
  ∀ (ι : Type) (N : ι → C) (f : ∀ i, N i ⟶ M),
    IsJointlyEpi f → ∃ J : Finset ι, IsJointlyEpi (fun j : J => f j.1)

private lemma isCatFG_of_equiv {C D : Type*} [Category C] [Category D]
    (e : C ≌ D) {M : C} (hM : IsCatFG M) : IsCatFG (e.functor.obj M) := by
  intro ι N f hf
  let f' : ∀ i : ι, e.inverse.obj (N i) ⟶ M := fun i => e.inverse.map (f i) ≫ e.unitInv.app M
  have hf' : IsJointlyEpi f' := fun {Z} g₁ g₂ hg => by
    apply e.functor.map_injective
    refine hf (e.functor.map g₁) (e.functor.map g₂) fun i => ?_
    have hgi := congrArg e.functor.map (hg i)
    simp only [f', Category.assoc, e.functor.map_comp] at hgi
    have h1 := e.counitIso.hom.naturality (f i)
    simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at h1
    have htri : e.counitIso.hom.app (e.functor.obj M) = e.functor.map (e.unitInv.app M) := by
      apply (cancel_epi (e.functor.map (e.unit.app M))).mp
      rw [← e.functor.map_comp, e.unitIso.hom_inv_id_app M, e.functor.map_id]
      exact e.functor_unit_comp M
    rw [← htri] at hgi
    have h2 : e.counitIso.hom.app (N i) ≫ f i ≫ e.functor.map g₁ =
        e.counitIso.hom.app (N i) ≫ f i ≫ e.functor.map g₂ := by
      rw [← Category.assoc, ← h1, Category.assoc, hgi, ← Category.assoc, h1, Category.assoc]
    exact (cancel_epi (e.counitIso.hom.app (N i))).mp h2
  obtain ⟨J, hJ⟩ := hM ι (fun i => e.inverse.obj (N i)) f' hf'
  refine ⟨J, fun {Z} g₁ g₂ hg => ?_⟩
  apply e.inverse.map_injective
  have heq : e.unit.app M ≫ e.inverse.map g₁ = e.unit.app M ≫ e.inverse.map g₂ := by
    refine hJ _ _ fun j => ?_
    dsimp [f']
    rw [Category.assoc, ← Category.assoc (e.unitInv.app M), e.unitIso.inv_hom_id_app M,
      Category.id_comp, Category.assoc, ← Category.assoc (e.unitInv.app M),
      e.unitIso.inv_hom_id_app M, Category.id_comp, ← e.inverse.map_comp, ← e.inverse.map_comp,
      hg j]
  exact (cancel_epi (e.unit.app M)).mp heq

private lemma isCatFG_iff_finite {R : Type} [Ring R] (M : ModuleCat.{0} R) :
    IsCatFG M ↔ Module.Finite R M := by
  constructor
  · intro hM
    let f : ∀ _ : M, ModuleCat.of R R ⟶ M := fun m =>
      ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)
    have hf : IsJointlyEpi f := fun {Z} g₁ g₂ hg => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
      have hm := congrArg (fun φ : ModuleCat.of R R ⟶ Z => φ.hom 1) (hg m)
      simpa [f] using hm
    obtain ⟨J, hJ⟩ := hM M (fun _ => ModuleCat.of R R) f hf
    refine ⟨⟨J, eq_top_iff.mpr fun m _ => ?_⟩⟩
    let Q := ModuleCat.of R (M ⧸ Submodule.span R (J : Set M))
    let q : M ⟶ Q := ModuleCat.ofHom (Submodule.mkQ (Submodule.span R (J : Set M)))
    have hq0 : q = 0 := hJ q 0 fun j => by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
      change Submodule.mkQ (Submodule.span R (J : Set M)) (r • j.1) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem _ r (Submodule.subset_span j.2))
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg (fun φ : M ⟶ Q => φ.hom m) hq0)
  · intro hfin ι N f hf
    obtain ⟨G, hG⟩ := hfin.fg_top
    let S : Submodule R M := ⨆ i : ι, LinearMap.range (f i).hom
    have hS_top : S = ⊤ := by
      let Q := ModuleCat.of R (M ⧸ S)
      let q : M ⟶ Q := ModuleCat.ofHom (Submodule.mkQ S)
      have hq0 : q = 0 := hf q 0 fun i => by
        apply ModuleCat.hom_ext; ext x
        change Submodule.mkQ S ((f i).hom x) = 0
        exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_iSup_of_mem i ⟨x, rfl⟩)
      exact eq_top_iff.mpr fun m _ =>
        (Submodule.Quotient.mk_eq_zero _).mp (congrArg (fun φ : M ⟶ Q => φ.hom m) hq0)
    have hfin_each : ∀ m : G, ∃ K : Finset ι, m.1 ∈ ⨆ i ∈ K, LinearMap.range (f i).hom := fun m => by
      have hm : m.1 ∈ S := by rw [hS_top]; trivial
      exact (Submodule.mem_iSup_iff_exists_finset).mp hm
    choose K hK using hfin_each
    classical
    let J : Finset ι := G.attach.biUnion K
    refine ⟨J, fun {Z} g₁ g₂ hg => ?_⟩
    apply ModuleCat.hom_ext
    have hle : (⊤ : Submodule R M) ≤ LinearMap.ker (g₁.hom - g₂.hom) := by
      rw [← hG, Submodule.span_le]
      intro m hm
      have hmK : m ∈ ⨆ i ∈ K ⟨m, hm⟩, LinearMap.range (f i).hom := hK ⟨m, hm⟩
      have hsub : (⨆ i ∈ K ⟨m, hm⟩, LinearMap.range (f i).hom) ≤ LinearMap.ker (g₁.hom - g₂.hom) := by
        refine iSup₂_le fun i hi => ?_
        rintro _ ⟨x, rfl⟩
        have hiJ : i ∈ J := Finset.mem_biUnion.mpr ⟨⟨m, hm⟩, Finset.mem_attach _ _, hi⟩
        have hgi := congrArg (fun φ : N i ⟶ Z => φ.hom x) (hg ⟨i, hiJ⟩)
        change g₁.hom ((f i).hom x) - g₂.hom ((f i).hom x) = 0
        exact sub_eq_zero.mpr hgi
      exact hsub hmK
    ext m
    exact sub_eq_zero.mp (hle trivial)

private def restrictEquivToFG {R S : Type} [Ring R] [Ring S]
    (e : ModuleCat.{0} R ≌ ModuleCat.{0} S) : FGModuleCat.{0} R ≌ FGModuleCat.{0} S := by
  let F : FGModuleCat.{0} R ⥤ FGModuleCat.{0} S :=
    { obj := fun M => ⟨e.functor.obj M.obj,
        (isCatFG_iff_finite _).mp (isCatFG_of_equiv e ((isCatFG_iff_finite _).mpr M.property))⟩
      map := fun f => ObjectProperty.homMk (e.functor.map f.hom)
      map_id := fun M => by apply ObjectProperty.hom_ext; exact e.functor.map_id M.obj
      map_comp := fun f g => by apply ObjectProperty.hom_ext; exact e.functor.map_comp f.hom g.hom }
  let G : FGModuleCat.{0} S ⥤ FGModuleCat.{0} R :=
    { obj := fun N => ⟨e.inverse.obj N.obj,
        (isCatFG_iff_finite _).mp (isCatFG_of_equiv e.symm ((isCatFG_iff_finite _).mpr N.property))⟩
      map := fun f => ObjectProperty.homMk (e.inverse.map f.hom)
      map_id := fun N => by apply ObjectProperty.hom_ext; exact e.inverse.map_id N.obj
      map_comp := fun f g => by apply ObjectProperty.hom_ext; exact e.inverse.map_comp f.hom g.hom }
  refine CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents (fun M =>
      { hom := ObjectProperty.homMk (e.unitIso.app M.obj).hom
        inv := ObjectProperty.homMk (e.unitIso.app M.obj).inv
        hom_inv_id := by apply ObjectProperty.hom_ext; exact (e.unitIso.app M.obj).hom_inv_id
        inv_hom_id := by apply ObjectProperty.hom_ext; exact (e.unitIso.app M.obj).inv_hom_id })
      (fun f => by apply ObjectProperty.hom_ext; exact e.unitIso.hom.naturality f.hom))
    (NatIso.ofComponents (fun N =>
      { hom := ObjectProperty.homMk (e.counitIso.app N.obj).hom
        inv := ObjectProperty.homMk (e.counitIso.app N.obj).inv
        hom_inv_id := by apply ObjectProperty.hom_ext; exact (e.counitIso.app N.obj).hom_inv_id
        inv_hom_id := by apply ObjectProperty.hom_ext; exact (e.counitIso.app N.obj).inv_hom_id })
      (fun f => by apply ObjectProperty.hom_ext; exact e.counitIso.hom.naturality f.hom))

/-! ### Part 2: Backward direction — `FGModuleCat` epi characterization & additivity -/

private lemma fg_epi_iff_surjective {R : Type} [Ring R] {M N : FGModuleCat.{0} R} (f : M ⟶ N) :
    Epi f ↔ Function.Surjective f.hom.hom := by
  constructor
  · intro hf y
    let Qfg : FGModuleCat.{0} R := FGModuleCat.of R (N ⧸ LinearMap.range f.hom.hom)
    let q : N ⟶ Qfg := FGModuleCat.ofHom (Submodule.mkQ (LinearMap.range f.hom.hom))
    have hfq : f ≫ q = 0 := by
      apply FGModuleCat.hom_ext; ext x
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    have hq0 : q = 0 := hf.left_cancellation q 0 (by rw [hfq, comp_zero])
    exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg (fun g : N ⟶ Qfg => g.hom.hom y) hq0)
  · intro hsurj
    refine ⟨fun {Z} g₁ g₂ h => ?_⟩
    apply FGModuleCat.hom_ext; ext y
    obtain ⟨x, rfl⟩ := hsurj y
    exact congrArg (fun φ : M ⟶ Z => φ.hom.hom x) h

private lemma fg_hasBinaryProducts (R : Type) [Ring R] : HasBinaryProducts (FGModuleCat.{0} R) := by
  have : ∀ X Y : FGModuleCat.{0} R, HasLimit (pair X Y) := fun X Y => by
    let P : FGModuleCat.{0} R := FGModuleCat.of R (X × Y)
    let fan : BinaryFan X Y :=
      BinaryFan.mk (P := P) (FGModuleCat.ofHom (LinearMap.fst R X Y))
        (FGModuleCat.ofHom (LinearMap.snd R X Y))
    exact ⟨⟨fan, BinaryFan.isLimitMk
      (fun s => FGModuleCat.ofHom ((BinaryFan.fst s).hom.hom.prod (BinaryFan.snd s).hom.hom))
      (fun s => by apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)
      (fun s => by apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)
      (fun s m h1 h2 => by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
        exact Prod.ext (congrArg (fun φ => φ.hom.hom x) h1) (congrArg (fun φ => φ.hom.hom x) h2))⟩⟩
  exact hasBinaryProducts_of_hasLimit_pair (FGModuleCat.{0} R)

private lemma fg_isZero_punit (R : Type) [Ring R] :
    IsZero (FGModuleCat.of R PUnit : FGModuleCat.{0} R) := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => by
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
      have hx : x = 0 := Subsingleton.elim _ _
      rw [hx, map_zero]; rfl⟩⟩,
    fun X => ⟨⟨⟨0⟩, fun f => by
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact Subsingleton.elim _ _⟩⟩⟩

private lemma fg_preservesZeroMorphisms {R S : Type} [Ring R] [Ring S]
    (e : FGModuleCat.{0} R ≌ FGModuleCat.{0} S) : e.inverse.PreservesZeroMorphisms := by
  have hZ : IsZero (e.inverse.obj (FGModuleCat.of S PUnit)) := by
    have h0 := fg_isZero_punit S
    refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun X => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
    · apply e.functor.map_injective
      have := h0.eq_of_src ((e.counitIso.app (FGModuleCat.of S PUnit)).inv ≫ e.functor.map f)
        ((e.counitIso.app (FGModuleCat.of S PUnit)).inv ≫ e.functor.map 0)
      exact (cancel_epi (e.counitIso.app (FGModuleCat.of S PUnit)).inv).mp this
    · apply e.functor.map_injective
      have := h0.eq_of_tgt (e.functor.map f ≫ (e.counitIso.app (FGModuleCat.of S PUnit)).hom)
        (e.functor.map 0 ≫ (e.counitIso.app (FGModuleCat.of S PUnit)).hom)
      exact (cancel_mono (e.counitIso.app (FGModuleCat.of S PUnit)).hom).mp this
  refine ⟨fun X Y => ?_⟩
  have h0eq : (0 : X ⟶ Y) = (0 : X ⟶ FGModuleCat.of S PUnit) ≫ (0 : FGModuleCat.of S PUnit ⟶ Y) := by
    simp
  have h1 : e.inverse.map (0 : X ⟶ FGModuleCat.of S PUnit) = 0 := hZ.eq_of_tgt _ 0
  rw [h0eq, e.inverse.map_comp, h1, zero_comp]

private lemma fg_inverse_additive {R S : Type} [Ring R] [Ring S]
    (e : FGModuleCat.{0} R ≌ FGModuleCat.{0} S) : e.inverse.Additive := by
  have : HasBinaryProducts (FGModuleCat.{0} S) := fg_hasBinaryProducts S
  have : e.inverse.PreservesZeroMorphisms := fg_preservesZeroMorphisms e
  exact Functor.additive_of_preserves_binary_products e.inverse

/-! ### Part 3: Explicit Morita equivalence from a progenerator via dual bases -/

private def mulRightQ {R : Type} [Ring R] {P : Type} [AddCommGroup P] [Module R P]
    (φ : P →ₗ[R] R) (r : R) : P →ₗ[R] R where
  toFun x := φ x * r
  map_add' x y := by rw [map_add, add_mul]
  map_smul' a x := by simp [mul_assoc]

private def DualQ (R S P : Type) [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    (_ : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)) : Type := P →ₗ[R] R

private def DualQ.mk {R S P : Type} [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    (eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)) (q : P →ₗ[R] R) : DualQ R S P eEnd := q

private def DualQ.ev {R S P : Type} [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    {eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)} (q : DualQ R S P eEnd) : P →ₗ[R] R := q

private instance {R S P : Type} [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    {eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)} : AddCommGroup (DualQ R S P eEnd) :=
  inferInstanceAs (AddCommGroup (P →ₗ[R] R))

private instance {R S P : Type} [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    {eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)} : Module S (DualQ R S P eEnd) where
  smul s (q : P →ₗ[R] R) := q.comp (eEnd (MulOpposite.op s))
  one_smul (q : P →ₗ[R] R) := by apply LinearMap.ext; intro x; change q (eEnd (MulOpposite.op 1) x) = q x; rw [MulOpposite.op_one, map_one]; rfl
  mul_smul s₁ s₂ (q : P →ₗ[R] R) := by
    apply LinearMap.ext; intro x
    change q (eEnd (MulOpposite.op (s₁ * s₂)) x) = q (eEnd (MulOpposite.op s₂) (eEnd (MulOpposite.op s₁) x))
    have hmul : eEnd (MulOpposite.op (s₁ * s₂)) = eEnd (MulOpposite.op s₂) * eEnd (MulOpposite.op s₁) := by rw [← map_mul]; rfl
    rw [hmul]; rfl
  smul_zero s := by apply LinearMap.ext; intro x; change (0 : P →ₗ[R] R) (eEnd (MulOpposite.op s) x) = 0; simp
  smul_add s (a b : P →ₗ[R] R) := by apply LinearMap.ext; intro x; rfl
  add_smul s₁ s₂ (q : P →ₗ[R] R) := by
    apply LinearMap.ext; intro x
    change q (eEnd (MulOpposite.op (s₁ + s₂)) x) = q (eEnd (MulOpposite.op s₁) x) + q (eEnd (MulOpposite.op s₂) x)
    rw [MulOpposite.op_add, map_add]; simp
  zero_smul (q : P →ₗ[R] R) := by
    apply LinearMap.ext; intro x; change q (eEnd (MulOpposite.op (0 : S)) x) = 0; rw [MulOpposite.op_zero, map_zero]; simp

private def HomP (R S P M : Type) [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] (_ : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)) : Type := P →ₗ[R] M

private def HomP.ev {R S P M : Type} [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] {eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)} (a : HomP R S P M eEnd) : P →ₗ[R] M := a

private instance {R S P M : Type} [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] {eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)} : AddCommGroup (HomP R S P M eEnd) :=
  inferInstanceAs (AddCommGroup (P →ₗ[R] M))

private instance {R S P M : Type} [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] {eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)} : Module S (HomP R S P M eEnd) where
  smul s (a : P →ₗ[R] M) := a.comp (eEnd (MulOpposite.op s))
  one_smul (a : P →ₗ[R] M) := by apply LinearMap.ext; intro x; change a (eEnd (MulOpposite.op 1) x) = a x; rw [MulOpposite.op_one, map_one]; rfl
  mul_smul s₁ s₂ (a : P →ₗ[R] M) := by
    apply LinearMap.ext; intro x
    change a (eEnd (MulOpposite.op (s₁ * s₂)) x) = a (eEnd (MulOpposite.op s₂) (eEnd (MulOpposite.op s₁) x))
    have hmul : eEnd (MulOpposite.op (s₁ * s₂)) = eEnd (MulOpposite.op s₂) * eEnd (MulOpposite.op s₁) := by rw [← map_mul]; rfl
    rw [hmul]; rfl
  smul_zero s := by apply LinearMap.ext; intro x; change (0 : P →ₗ[R] M) (eEnd (MulOpposite.op s) x) = 0; simp
  smul_add s (a b : P →ₗ[R] M) := by apply LinearMap.ext; intro x; rfl
  add_smul s₁ s₂ (a : P →ₗ[R] M) := by
    apply LinearMap.ext; intro x
    change a (eEnd (MulOpposite.op (s₁ + s₂)) x) = a (eEnd (MulOpposite.op s₁) x) + a (eEnd (MulOpposite.op s₂) x)
    rw [MulOpposite.op_add, map_add]; simp
  zero_smul (a : P →ₗ[R] M) := by
    apply LinearMap.ext; intro x; change a (eEnd (MulOpposite.op (0 : S)) x) = 0; rw [MulOpposite.op_zero, map_zero]; simp

private def mulRightQHom {R S P : Type} [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    (eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)) (r : R) : DualQ R S P eEnd →ₗ[S] DualQ R S P eEnd where
  toFun (q : P →ₗ[R] R) := mulRightQ q r
  map_add' (a b : P →ₗ[R] R) := by apply LinearMap.ext; intro x; change (a x + b x) * r = a x * r + b x * r; exact add_mul _ _ _
  map_smul' s (q : P →ₗ[R] R) := by apply LinearMap.ext; intro x; rfl

private def HomQ (R S P N : Type) [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    [AddCommGroup N] [Module S N] (eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)) : Type :=
  DualQ R S P eEnd →ₗ[S] N

private def HomQ.ev {R S P N : Type} [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    [AddCommGroup N] [Module S N] {eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)} (a : HomQ R S P N eEnd) : DualQ R S P eEnd →ₗ[S] N := a

private instance {R S P N : Type} [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    [AddCommGroup N] [Module S N] {eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)} : AddCommGroup (HomQ R S P N eEnd) :=
  inferInstanceAs (AddCommGroup (DualQ R S P eEnd →ₗ[S] N))

private instance {R S P N : Type} [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    [AddCommGroup N] [Module S N] {eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P)} : Module R (HomQ R S P N eEnd) where
  smul r (a : DualQ R S P eEnd →ₗ[S] N) := a.comp (mulRightQHom eEnd r)
  one_smul (a : DualQ R S P eEnd →ₗ[S] N) := by
    apply LinearMap.ext; intro q; change a (mulRightQHom eEnd 1 q) = a q
    congr 1; apply LinearMap.ext; intro x; change q.ev x * 1 = q.ev x; exact mul_one _
  mul_smul r₁ r₂ (a : DualQ R S P eEnd →ₗ[S] N) := by
    apply LinearMap.ext; intro q; change a (mulRightQHom eEnd (r₁ * r₂) q) = a (mulRightQHom eEnd r₂ (mulRightQHom eEnd r₁ q))
    congr 1; apply LinearMap.ext; intro x; change q.ev x * (r₁ * r₂) = q.ev x * r₁ * r₂; exact (mul_assoc _ _ _).symm
  smul_zero r := by apply LinearMap.ext; intro q; change (0 : DualQ R S P eEnd →ₗ[S] N) (mulRightQHom eEnd r q) = 0; simp
  smul_add r (a b : DualQ R S P eEnd →ₗ[S] N) := by apply LinearMap.ext; intro q; rfl
  add_smul r₁ r₂ (a : DualQ R S P eEnd →ₗ[S] N) := by
    apply LinearMap.ext; intro q; change a (mulRightQHom eEnd (r₁ + r₂) q) = a (mulRightQHom eEnd r₁ q) + a (mulRightQHom eEnd r₂ q)
    rw [← map_add]; congr 1; apply LinearMap.ext; intro x; change q.ev x * (r₁ + r₂) = q.ev x * r₁ + q.ev x * r₂; exact mul_add _ _ _
  zero_smul (a : DualQ R S P eEnd →ₗ[S] N) := by
    apply LinearMap.ext; intro q; change a (mulRightQHom eEnd 0 q) = 0
    have hz : mulRightQHom eEnd 0 q = 0 := by apply LinearMap.ext; intro x; change q.ev x * 0 = 0; exact mul_zero _
    rw [hz, map_zero]

private noncomputable def moritaEquiv {R S P : Type} [Ring R] [Ring S] [AddCommGroup P] [Module R P]
    (eEnd : Sᵐᵒᵖ ≃+* (P →ₗ[R] P))
    {n m : ℕ} (v : Fin n → P) (μ : Fin n → (P →ₗ[R] R))
    (hvμ : ∀ y : P, ∑ i : Fin n, μ i y • v i = y)
    (u : Fin m → P) (lam : Fin m → (P →ₗ[R] R))
    (hulam : ∑ k : Fin m, lam k (u k) = 1) :
    ModuleCat.{0} R ≌ ModuleCat.{0} S := by
  let bracket : P → DualQ R S P eEnd → S := fun x q =>
    MulOpposite.unop (eEnd.symm (q.ev.smulRight x))
  have hbr_apply : ∀ (x : P) (q : DualQ R S P eEnd) (y : P),
      eEnd (MulOpposite.op (bracket x q)) y = q.ev y • x := fun x q y => by
    dsimp [bracket]; rw [eEnd.apply_symm_apply]; rfl
  have hbr_smul_q : ∀ (x : P) (s : S) (q : DualQ R S P eEnd),
      bracket x (s • q) = s * bracket x q := fun x s q => by
    apply MulOpposite.op_injective; apply eEnd.injective; ext y
    rw [hbr_apply]
    have hmul : eEnd (MulOpposite.op (s * bracket x q)) =
        eEnd (MulOpposite.op (bracket x q)) * eEnd (MulOpposite.op s) := by rw [← map_mul]; rfl
    rw [hmul, Module.End.mul_apply, hbr_apply]; rfl
  have hbr_add_q : ∀ (x : P) (q₁ q₂ : DualQ R S P eEnd),
      bracket x (q₁ + q₂) = bracket x q₁ + bracket x q₂ := fun x q₁ q₂ => by
    apply MulOpposite.op_injective; apply eEnd.injective; ext y
    rw [MulOpposite.op_add, map_add, LinearMap.add_apply, hbr_apply, hbr_apply, hbr_apply]
    exact add_smul (q₁.ev y) (q₂.ev y) x
  have hbr_add_x : ∀ (x₁ x₂ : P) (q : DualQ R S P eEnd),
      bracket (x₁ + x₂) q = bracket x₁ q + bracket x₂ q := fun x₁ x₂ q => by
    apply MulOpposite.op_injective; apply eEnd.injective; ext y
    rw [MulOpposite.op_add, map_add, LinearMap.add_apply, hbr_apply, hbr_apply, hbr_apply, smul_add]
  have hbr_smul_r : ∀ (r : R) (x : P) (q : DualQ R S P eEnd),
      bracket (r • x) q = bracket x (mulRightQHom eEnd r q) := fun r x q => by
    apply MulOpposite.op_injective; apply eEnd.injective; ext y
    rw [hbr_apply, hbr_apply]; change q.ev y • (r • x) = (q.ev y * r) • x; rw [mul_smul]
  have hbr_end : ∀ (s : S) (x : P) (q : DualQ R S P eEnd),
      bracket (eEnd (MulOpposite.op s) x) q = bracket x q * s := fun s x q => by
    apply MulOpposite.op_injective; apply eEnd.injective; ext y
    rw [hbr_apply]
    have hmul : eEnd (MulOpposite.op (bracket x q * s)) =
        eEnd (MulOpposite.op s) * eEnd (MulOpposite.op (bracket x q)) := by rw [← map_mul]; rfl
    rw [hmul, Module.End.mul_apply, hbr_apply, map_smul]
  have hsum_vμ : ∑ i : Fin n, bracket (v i) (DualQ.mk eEnd (μ i)) = 1 := by
    apply MulOpposite.op_injective; apply eEnd.injective; ext y
    have hop_sum : MulOpposite.op (∑ i : Fin n, bracket (v i) (DualQ.mk eEnd (μ i))) =
        ∑ i : Fin n, MulOpposite.op (bracket (v i) (DualQ.mk eEnd (μ i))) :=
      map_sum MulOpposite.opAddEquiv _ _
    rw [hop_sum, map_sum, LinearMap.sum_apply, MulOpposite.op_one, map_one, Module.End.one_apply]
    simp_rw [hbr_apply]; exact hvμ y
  let Phi : ModuleCat.{0} R ⥤ ModuleCat.{0} S :=
    { obj := fun M => ModuleCat.of S (HomP R S P M eEnd)
      map := fun {M₁ M₂} f => ModuleCat.ofHom
        { toFun := fun (a : HomP R S P M₁ eEnd) => (f.hom.comp a.ev : HomP R S P M₂ eEnd)
          map_add' := fun a b => by apply LinearMap.ext; intro x; exact map_add f.hom (a.ev x) (b.ev x)
          map_smul' := fun s a => by apply LinearMap.ext; intro x; rfl }
      map_id := fun M => by apply ModuleCat.hom_ext; ext a; apply LinearMap.ext; intro x; rfl
      map_comp := fun f g => by apply ModuleCat.hom_ext; ext a; apply LinearMap.ext; intro x; rfl }
  let Psi : ModuleCat.{0} S ⥤ ModuleCat.{0} R :=
    { obj := fun N => ModuleCat.of R (HomQ R S P N eEnd)
      map := fun {N₁ N₂} f => ModuleCat.ofHom
        { toFun := fun (a : HomQ R S P N₁ eEnd) => (f.hom.comp a.ev : HomQ R S P N₂ eEnd)
          map_add' := fun a b => by apply LinearMap.ext; intro q; exact map_add f.hom (a.ev q) (b.ev q)
          map_smul' := fun r a => by apply LinearMap.ext; intro q; rfl }
      map_id := fun N => by apply ModuleCat.hom_ext; ext a; apply LinearMap.ext; intro q; rfl
      map_comp := fun f g => by apply ModuleCat.hom_ext; ext a; apply LinearMap.ext; intro q; rfl }
  let unitEquiv (M : ModuleCat.{0} R) : M ≃ₗ[R] HomQ R S P (HomP R S P M eEnd) eEnd := by
    let f : M →ₗ[R] HomQ R S P (HomP R S P M eEnd) eEnd :=
      { toFun := fun x =>
          ({ toFun := fun (q : DualQ R S P eEnd) => (q.ev.smulRight x : HomP R S P M eEnd)
             map_add' := fun q₁ q₂ => by apply LinearMap.ext; intro y; exact add_smul (q₁.ev y) (q₂.ev y) x
             map_smul' := fun s q => by apply LinearMap.ext; intro y; rfl } :
             DualQ R S P eEnd →ₗ[S] HomP R S P M eEnd)
        map_add' := fun x₁ x₂ => by apply LinearMap.ext; intro q; apply LinearMap.ext; intro y; exact smul_add (q.ev y) x₁ x₂
        map_smul' := fun r x => by
          apply LinearMap.ext; intro q; apply LinearMap.ext; intro y
          change q.ev y • (r • x) = (q.ev y * r) • x; rw [mul_smul] }
    let g : HomQ R S P (HomP R S P M eEnd) eEnd → M :=
      fun Θ => ∑ k : Fin m, (Θ.ev (DualQ.mk eEnd (lam k))).ev (u k)
    have hfg : Function.LeftInverse g f := fun x => by
      change ∑ k : Fin m, lam k (u k) • x = x
      rw [← Finset.sum_smul, hulam, one_smul]
    have hgf : Function.RightInverse g f := fun Θ => by
      apply LinearMap.ext; intro q; apply LinearMap.ext; intro x
      change q.ev x • (∑ k : Fin m, (Θ.ev (DualQ.mk eEnd (lam k))).ev (u k)) = (Θ.ev q).ev x
      have hq_decomp : q = ∑ k : Fin m, bracket (u k) q • DualQ.mk eEnd (lam k) := by
        apply LinearMap.ext; intro y
        change q.ev y = (∑ k : Fin m, (bracket (u k) q • DualQ.mk eEnd (lam k)).ev) y
        rw [LinearMap.sum_apply]
        have hterm : ∀ k : Fin m,
            (bracket (u k) q • DualQ.mk eEnd (lam k)).ev y = q.ev y * lam k (u k) := fun k => by
          change lam k (eEnd (MulOpposite.op (bracket (u k) q)) y) = _
          rw [hbr_apply, map_smul, smul_eq_mul]
        simp_rw [hterm, ← Finset.mul_sum, hulam, mul_one]
      conv_rhs => rw [hq_decomp]
      rw [map_sum]
      change _ = (∑ k : Fin m, (Θ.ev (bracket (u k) q • DualQ.mk eEnd (lam k))).ev) x
      rw [LinearMap.sum_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      change q.ev x • (Θ.ev (DualQ.mk eEnd (lam k))).ev (u k) =
        (Θ.ev (DualQ.mk eEnd (lam k))).ev (eEnd (MulOpposite.op (bracket (u k) q)) x)
      rw [hbr_apply, map_smul]
    exact LinearEquiv.ofBijective f ⟨hfg.injective, hgf.surjective⟩
  let counitEquiv (N : ModuleCat.{0} S) : N ≃ₗ[S] HomP R S P (HomQ R S P N eEnd) eEnd := by
    let f : N →ₗ[S] HomP R S P (HomQ R S P N eEnd) eEnd :=
      { toFun := fun y =>
          ({ toFun := fun x =>
              ({ toFun := fun q => bracket x q • y
                 map_add' := fun q₁ q₂ => by rw [hbr_add_q, add_smul]
                 map_smul' := fun s q => by rw [hbr_smul_q, mul_smul]; rfl } :
                 DualQ R S P eEnd →ₗ[S] N)
             map_add' := fun x₁ x₂ => by
               apply LinearMap.ext; intro q
               change bracket (x₁ + x₂) q • y = bracket x₁ q • y + bracket x₂ q • y
               rw [hbr_add_x, add_smul]
             map_smul' := fun r x => by
               apply LinearMap.ext; intro q; exact congrArg (· • y) (hbr_smul_r r x q) } :
             P →ₗ[R] HomQ R S P N eEnd)
        map_add' := fun y₁ y₂ => by apply LinearMap.ext; intro x; apply LinearMap.ext; intro q; exact smul_add (bracket x q) y₁ y₂
        map_smul' := fun s y => by
          apply LinearMap.ext; intro x; apply LinearMap.ext; intro q
          change bracket x q • (s • y) = bracket (eEnd (MulOpposite.op s) x) q • y
          rw [hbr_end, mul_smul] }
    let g : HomP R S P (HomQ R S P N eEnd) eEnd → N :=
      fun Ξ => ∑ i : Fin n, (Ξ.ev (v i)).ev (DualQ.mk eEnd (μ i))
    have hfg : Function.LeftInverse g f := fun y => by
      change ∑ i : Fin n, bracket (v i) (DualQ.mk eEnd (μ i)) • y = y
      rw [← Finset.sum_smul, hsum_vμ, one_smul]
    have hgf : Function.RightInverse g f := fun Ξ => by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro q
      change bracket x q • (∑ i : Fin n, (Ξ.ev (v i)).ev (DualQ.mk eEnd (μ i))) = (Ξ.ev x).ev q
      have hbr_μ : ∀ i : Fin n,
          bracket x q • DualQ.mk eEnd (μ i) = mulRightQHom eEnd (μ i x) q := fun i => by
        apply LinearMap.ext; intro y
        change μ i (eEnd (MulOpposite.op (bracket x q)) y) = q.ev y * μ i x
        rw [hbr_apply, map_smul, smul_eq_mul]
      rw [Finset.smul_sum]
      calc ∑ i : Fin n, bracket x q • (Ξ.ev (v i)).ev (DualQ.mk eEnd (μ i))
          = ∑ i : Fin n, (Ξ.ev (v i)).ev (bracket x q • DualQ.mk eEnd (μ i)) := by
            refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).symm
        _ = ∑ i : Fin n, (Ξ.ev (v i)).ev (mulRightQHom eEnd (μ i x) q) := by simp_rw [hbr_μ]
        _ = (∑ i : Fin n, (μ i x • Ξ.ev (v i)).ev) q := by rw [LinearMap.sum_apply]; rfl
        _ = (Ξ.ev (∑ i : Fin n, μ i x • v i)).ev q := by
            have hsum : (∑ i : Fin n, (μ i x • Ξ.ev (v i)).ev) = (Ξ.ev (∑ i : Fin n, μ i x • v i)).ev := by
              change (∑ i : Fin n, μ i x • Ξ.ev (v i)) = Ξ.ev (∑ i : Fin n, μ i x • v i)
              rw [map_sum]; refine Finset.sum_congr rfl fun i _ => (map_smul Ξ.ev _ _).symm
            rw [hsum]
        _ = (Ξ.ev x).ev q := by rw [hvμ x]
    exact LinearEquiv.ofBijective f ⟨hfg.injective, hgf.surjective⟩
  let counitNat : 𝟭 (ModuleCat.{0} S) ≅ Psi ⋙ Phi :=
    NatIso.ofComponents (fun N => (counitEquiv N).toModuleIso)
      (fun {N₁ N₂} f => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro q
        change bracket x q • f.hom y = f.hom (bracket x q • y)
        exact (map_smul f.hom _ _).symm)
  refine CategoryTheory.Equivalence.mk Phi Psi
    (NatIso.ofComponents (fun M => (unitEquiv M).toModuleIso)
      (fun {M₁ M₂} f => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        apply LinearMap.ext; intro q; apply LinearMap.ext; intro y
        change q.ev y • f.hom x = f.hom (q.ev y • x)
        exact (map_smul f.hom _ _).symm))
    counitNat.symm

private lemma expandEquivFromFG {R S : Type} [Ring R] [Ring S]
    (e : FGModuleCat.{0} R ≌ FGModuleCat.{0} S) : Nonempty (ModuleCat.{0} R ≌ ModuleCat.{0} S) := by
  have : e.inverse.Additive := fg_inverse_additive e
  let Sfg : FGModuleCat.{0} S := FGModuleCat.of S S
  let Rfg : FGModuleCat.{0} R := FGModuleCat.of R R
  let Pfg : FGModuleCat.{0} R := e.inverse.obj Sfg
  let rMul (s : S) : Sfg ⟶ Sfg :=
    FGModuleCat.ofHom
      { toFun := fun x => x * s
        map_add' := fun x y => add_mul x y s
        map_smul' := fun a x => by simp [mul_assoc] }
  let eEndFun : Sᵐᵒᵖ →+* (Pfg →ₗ[R] Pfg) :=
    { toFun := fun s => (e.inverse.map (rMul (MulOpposite.unop s))).hom.hom
      map_one' := by
        have h1 : rMul 1 = 𝟙 Sfg := by apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; exact mul_one x
        rw [MulOpposite.unop_one, h1, e.inverse.map_id]; rfl
      map_mul' := fun s₁ s₂ => by
        have hcomp : rMul (MulOpposite.unop (s₁ * s₂)) =
            rMul (MulOpposite.unop s₂) ≫ rMul (MulOpposite.unop s₁) := by
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
          exact (mul_assoc x (MulOpposite.unop s₂) (MulOpposite.unop s₁)).symm
        rw [hcomp, e.inverse.map_comp]; rfl
      map_zero' := by
        have h0 : rMul 0 = 0 := by apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x; exact mul_zero x
        rw [MulOpposite.unop_zero, h0, e.inverse.map_zero]; rfl
      map_add' := fun s₁ s₂ => by
        have hadd : rMul (MulOpposite.unop (s₁ + s₂)) =
            rMul (MulOpposite.unop s₁) + rMul (MulOpposite.unop s₂) := by
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
          exact mul_add x (MulOpposite.unop s₁) (MulOpposite.unop s₂)
        rw [hadd, e.inverse.map_add]; rfl }
  have heEnd_bij : Function.Bijective eEndFun := by
    constructor
    · intro s₁ s₂ h
      have hr := e.inverse.map_injective (FGModuleCat.hom_ext h)
      have h1 : (rMul (MulOpposite.unop s₁)).hom.hom 1 = (rMul (MulOpposite.unop s₂)).hom.hom 1 :=
        congrArg (fun φ : Sfg ⟶ Sfg => φ.hom.hom 1) hr
      change 1 * MulOpposite.unop s₁ = 1 * MulOpposite.unop s₂ at h1
      rw [one_mul, one_mul] at h1
      exact MulOpposite.unop_injective h1
    · intro φ
      obtain ⟨ψ, hψ⟩ := e.inverse.map_surjective (FGModuleCat.ofHom φ : Pfg ⟶ Pfg)
      refine ⟨MulOpposite.op (ψ.hom.hom 1), ?_⟩
      have hψ_eq : ψ = rMul (ψ.hom.hom 1) := by
        apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
        change ψ.hom.hom x = x * ψ.hom.hom 1
        simpa using ψ.hom.hom.map_smul x 1
      change (e.inverse.map (rMul (ψ.hom.hom 1))).hom.hom = φ
      rw [← hψ_eq, hψ]; rfl
  let eEnd : Sᵐᵒᵖ ≃+* (Pfg →ₗ[R] Pfg) := RingEquiv.ofBijective eEndFun heEnd_bij
  -- Dual basis 1 (Pfg is a direct summand of R^n)
  obtain ⟨n, πlin, hπ_surj⟩ := Module.Finite.exists_fin' R Pfg
  let Rn : FGModuleCat.{0} R := FGModuleCat.of R (Fin n → R)
  let π : Rn ⟶ Pfg := FGModuleCat.ofHom πlin
  have hπ_epi : Epi π := (fg_epi_iff_surjective π).mpr hπ_surj
  let πS : e.functor.obj Rn ⟶ Sfg := e.functor.map π ≫ (e.counitIso.app Sfg).hom
  have hπS_epi : Epi πS := epi_comp _ _
  obtain ⟨w, hw⟩ := (fg_epi_iff_surjective πS).mp hπS_epi 1
  let secS : Sfg ⟶ e.functor.obj Rn :=
    FGModuleCat.ofHom (LinearMap.toSpanSingleton S (e.functor.obj Rn) w)
  have hsecS : secS ≫ πS = 𝟙 Sfg := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro s
    change πS.hom.hom (s • w) = s
    rw [map_smul, hw, smul_eq_mul, mul_one]
  have hfg_sum_apply : ∀ {T : Type} [Ring T] {A B : FGModuleCat.{0} T} {ι : Type}
      (s : Finset ι) (g : ι → (A ⟶ B)) (a : A), (∑ k ∈ s, g k).hom.hom a = ∑ k ∈ s, (g k).hom.hom a := by
    intro T _ A B ι s g a
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact congrArg ((g x).hom.hom a + ·) ih
  let secR : Pfg ⟶ Rn := e.inverse.map secS ≫ (e.unitIso.app Rn).inv
  have hsecR : secR ≫ π = 𝟙 Pfg := by
    have h1 := congrArg e.inverse.map hsecS
    rw [e.inverse.map_comp, e.inverse.map_comp, e.inverse.map_id] at h1
    have hnat := e.unitIso.inv.naturality π
    simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at hnat
    dsimp [secR]
    rw [Category.assoc, ← hnat, ← Category.assoc]
    have h2 : e.unitIso.inv.app Pfg = e.inverse.map (e.counitIso.app Sfg).hom :=
      e.unitInv_app_inverse Sfg
    rw [Category.assoc (e.inverse.map secS), h2, h1]
  let v : Fin n → Pfg := fun i => πlin (Pi.single i 1)
  let μ : Fin n → (Pfg →ₗ[R] R) := fun i => (LinearMap.proj i).comp secR.hom.hom
  have hvμ : ∀ y : Pfg, ∑ i : Fin n, μ i y • v i = y := fun y => by
    have hsec_y : πlin (secR.hom.hom y) = y := congrArg (fun φ : Pfg ⟶ Pfg => φ.hom.hom y) hsecR
    have hdecomp : secR.hom.hom y = ∑ i : Fin n, (secR.hom.hom y i) • Pi.single i (1 : R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [← hsec_y, hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => (map_smul πlin _ _).symm
  -- Dual basis 2 (R is a direct summand of Pfg^m)
  let FR : FGModuleCat.{0} S := e.functor.obj Rfg
  obtain ⟨m, σlin, hσ_surj⟩ := Module.Finite.exists_fin' S FR
  let Sm : FGModuleCat.{0} S := FGModuleCat.of S (Fin m → S)
  let σ : Sm ⟶ FR := FGModuleCat.ofHom σlin
  have hσ_epi : Epi σ := (fg_epi_iff_surjective σ).mpr hσ_surj
  let σR : e.inverse.obj Sm ⟶ Rfg := e.inverse.map σ ≫ (e.unitIso.app Rfg).inv
  have hσR_epi : Epi σR := epi_comp _ _
  obtain ⟨z, hz⟩ := (fg_epi_iff_surjective σR).mp hσR_epi 1
  let projS : Fin m → (Sm ⟶ Sfg) := fun k => FGModuleCat.ofHom (LinearMap.proj k)
  let inclS : Fin m → (Sfg ⟶ Sm) := fun k => FGModuleCat.ofHom (LinearMap.single S (fun _ => S) k)
  have hsum_Sm : ∑ k : Fin m, projS k ≫ inclS k = 𝟙 Sm := by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro c; ext j
    rw [hfg_sum_apply (Finset.univ : Finset (Fin m)) (fun k => projS k ≫ inclS k) c]
    change (∑ k : Fin m, (LinearMap.single S (fun _ => S) k) (c k)) j = c j
    simp [Finset.sum_apply, Pi.single_apply]
  let u : Fin m → Pfg := fun k => (e.inverse.map (projS k)).hom.hom z
  let lam : Fin m → (Pfg →ₗ[R] R) := fun k => (e.inverse.map (inclS k) ≫ σR).hom.hom
  have hulam : ∑ k : Fin m, lam k (u k) = 1 := by
    have hsumG : ∑ k : Fin m, e.inverse.map (projS k) ≫ e.inverse.map (inclS k) =
        𝟙 (e.inverse.obj Sm) := by
      have h1 := congrArg e.inverse.map hsum_Sm
      rw [e.inverse.map_sum, e.inverse.map_id] at h1
      simpa [e.inverse.map_comp] using h1
    have hsumG' : (∑ k : Fin m, (e.inverse.map (projS k) ≫ e.inverse.map (inclS k)) ≫ σR) = σR := by
      rw [← Preadditive.sum_comp, hsumG, Category.id_comp]
    have hval := congrArg (fun φ : e.inverse.obj Sm ⟶ Rfg => φ.hom.hom z) hsumG'
    rw [hz, hfg_sum_apply Finset.univ (fun k => (e.inverse.map (projS k) ≫ e.inverse.map (inclS k)) ≫ σR) z] at hval
    exact hval
  exact ⟨moritaEquiv eEnd v μ hvμ u lam hulam⟩

end OMA.P495702

open OMA.P495702 OMA.S_mo_495702 in
theorem OMA.solution : type_of% @OMA.S_mo_495702.main := by
  intro R S _ _
  exact ⟨fun ⟨e⟩ => ⟨restrictEquivToFG e⟩, fun ⟨e⟩ => expandEquivFromFG e⟩
