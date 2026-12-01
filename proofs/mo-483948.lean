import OMAStatements.S_mo_483948

/-!
# Derived tensor products and regular sequences

Source: https://mathoverflow.net/questions/483948
-/

open CategoryTheory

namespace OMA.P_mo_483948

universe u

private lemma isSMulRegular_of_projective {R : Type u} [CommRing R] (x : R)
    (hx : IsSMulRegular R x) (M : ModuleCat.{u} R) [Projective M] :
    IsSMulRegular M x := by
  have : Module.Projective R M := inferInstance
  obtain ⟨s, hs⟩ := Module.projective_def.mp this
  intro m₁ m₂ hm
  have h1 : s (x • m₁) = s (x • m₂) := congrArg s hm
  simp only [map_smul] at h1
  have h2 : s m₁ = s m₂ := by
    ext i
    have hi := congrArg (fun f => f i) h1
    simpa [Finsupp.smul_apply, smul_eq_mul] using hx hi
  have h3 := congrArg (Finsupp.linearCombination R id) h2
  simpa [hs m₁, hs m₂] using h3

private lemma isSMulRegular_single₀ {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (x : R) (hxA : IsSMulRegular A x) (n : ℕ) :
    IsSMulRegular (((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R A)).X n) x := by
  cases n with
  | zero => exact hxA
  | succ n =>
      intro a b _
      have hz : Limits.IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R A)).X (n + 1)) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 (ModuleCat.of R A) (n + 1)
          (Nat.succ_ne_zero n)
      have hzero : ∀ c : ((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R A)).X (n + 1), c = 0 := by
        intro c
        have h := congrArg (fun f => f c) (hz.eq_of_src (𝟙 _) 0)
        simpa using h
      rw [hzero a, hzero b]

private lemma solution_aux (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (x : R) (hxR : IsSMulRegular R x) (hxA : IsSMulRegular A x)
    (P : ProjectiveResolution (ModuleCat.of R A)) :
    QuasiIso (((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {x}))).mapHomologicalComplex
      (ComplexShape.down ℕ)).map P.π) := by
  let I : Ideal R := Ideal.span {x}
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  let F := ModuleCat.extendScalars.{u, u, u} π
  let G := ModuleCat.restrictScalars.{u, u, u} π
  have : F.Additive := ⟨fun {X Y f g} =>
    ModuleCat.ExtendScalars.hom_ext fun m => TensorProduct.tmul_add _ _ _⟩
  have : G.Additive := inferInstanceAs (ModuleCat.restrictScalars.{u, u, u} π).Additive
  have : G.PreservesHomology :=
    inferInstanceAs (ModuleCat.restrictScalars.{u, u, u} π).PreservesHomology
  have : G.ReflectsIsomorphisms :=
    inferInstanceAs (ModuleCat.restrictScalars.{u, u, u} π).ReflectsIsomorphisms
  let mulX : 𝟭 (ModuleCat.{u} R) ⟶ 𝟭 (ModuleCat.{u} R) :=
    { app := fun M => ModuleCat.ofHom
        { toFun := fun m => x • m
          map_add' := fun a b => smul_add x a b
          map_smul' := fun r m => by dsimp; exact (smul_comm r x m).symm }
      naturality := fun {M N} f => by
        ext m
        exact (f.hom.map_smul x m).symm }
  let unit : 𝟭 (ModuleCat.{u} R) ⟶ F ⋙ G := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} π).unit
  let S_R : ModuleCat.{u} R :=
    (ModuleCat.restrictScalars.{u, u, u} π).obj (ModuleCat.of (R ⧸ I) (R ⧸ I))
  have hcomp_zero : ∀ M : ModuleCat.{u} R, mulX.app M ≫ unit.app M = 0 := by
    intro M
    ext m
    change ((1 : R ⧸ I) : S_R) ⊗ₜ[R] (x • m) = 0
    rw [← TensorProduct.smul_tmul]
    have hxI : (x • ((1 : R ⧸ I) : S_R)) = 0 := by
      change π x * 1 = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [hxI, TensorProduct.zero_tmul]
  have hshort : ∀ (M : ModuleCat.{u} R) (hM : IsSMulRegular M x) (hzero : mulX.app M ≫ unit.app M = 0),
      (ShortComplex.mk (mulX.app M) (unit.app M) hzero).ShortExact := by
    intro M hM hzero
    refine ModuleCat.shortComplex_shortExact _ ?_ hM ?_
    · intro m
      constructor
      · intro hm
        let q : M →ₗ[R] (M ⧸ (I • (⊤ : Submodule R M))) := (I • (⊤ : Submodule R M)).mkQ
        let φ : R →+* Module.End R (M ⧸ (I • (⊤ : Submodule R M))) :=
          algebraMap R (Module.End R (M ⧸ (I • (⊤ : Submodule R M))))
        have hφ : ∀ r ∈ I, φ r = 0 := by
          intro r hr
          apply LinearMap.ext
          intro z
          obtain ⟨m', rfl⟩ := (I • (⊤ : Submodule R M)).mkQ_surjective z
          change r • q m' = 0
          rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.smul_mem_smul hr trivial
        let ψ : R ⧸ I →+* Module.End R (M ⧸ (I • (⊤ : Submodule R M))) :=
          Ideal.Quotient.lift I φ hφ
        have hadd : ∀ (a b : R ⧸ I) (m' : M), ψ (a + b) (q m') = ψ a (q m') + ψ b (q m') := by
          intro a b m'
          rw [map_add]
          rfl
        have hsmul : ∀ (r : R) (a : R ⧸ I) (m' : M), ψ (π r * a) (q m') = r • ψ a (q m') := by
          intro r a m'
          rw [map_mul, Ideal.Quotient.lift_mk]
          rfl
        let B : S_R →ₗ[R] (M →ₗ[R] (M ⧸ (I • (⊤ : Submodule R M)))) :=
          { toFun := fun s => (ψ s).comp q
            map_add' := fun s₁ s₂ => by ext m'; exact hadd s₁ s₂ m'
            map_smul' := fun r s => by ext m'; exact hsmul r s m' }
        let L : (F ⋙ G).obj M →ₗ[R] (M ⧸ (I • (⊤ : Submodule R M))) := TensorProduct.lift B
        have hL1 : L (unit.app M m) = q m := by
          change L (((1 : R ⧸ I) : S_R) ⊗ₜ[R] m) = q m
          dsimp only [L]
          erw [TensorProduct.lift.tmul]
          change ψ 1 (q m) = q m
          rw [map_one]
          rfl
        have he : q m = 0 := by
          rw [← hL1, hm, map_zero]
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
        rw [Submodule.ideal_span_singleton_smul x (⊤ : Submodule R M),
          Submodule.mem_smul_pointwise_iff_exists] at he
        obtain ⟨y, _, hy⟩ := he
        exact ⟨y, hy⟩
      · rintro ⟨y, rfl⟩
        exact congrArg (fun f => f y) (hcomp_zero M)
    · intro z
      change ∃ m : M, ((1 : R ⧸ I) : S_R) ⊗ₜ[R] m = z
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
      | tmul s m =>
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
          refine ⟨r • m, ?_⟩
          rw [← TensorProduct.smul_tmul]
          change ((π r * 1 : R ⧸ I) : S_R) ⊗ₜ[R] m = ((π r : R ⧸ I) : S_R) ⊗ₜ[R] m
          rw [mul_one]
      | add _ _ ih1 ih2 =>
          obtain ⟨m₁, rfl⟩ := ih1
          obtain ⟨m₂, rfl⟩ := ih2
          exact ⟨m₁ + m₂, TensorProduct.tmul_add _ _ _⟩
  let mulX_C := NatTrans.mapHomologicalComplex mulX (ComplexShape.down ℕ)
  let unit_C := NatTrans.mapHomologicalComplex unit (ComplexShape.down ℕ)
  have hcomp_C : ∀ K : ChainComplex (ModuleCat.{u} R) ℕ,
      mulX_C.app K ≫ unit_C.app K = 0 := by
    intro K
    apply HomologicalComplex.hom_ext
    intro n
    exact hcomp_zero (K.X n)
  let S₁ : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
    ShortComplex.mk (mulX_C.app P.complex) (unit_C.app P.complex) (hcomp_C P.complex)
  let A₀ := (ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R A)
  let S₂ : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
    ShortComplex.mk (mulX_C.app A₀) (unit_C.app A₀) (hcomp_C A₀)
  have hS₁ : S₁.ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact S₁ fun n => ?_
    exact hshort (P.complex.X n) (OMA.P_mo_483948.isSMulRegular_of_projective x hxR (P.complex.X n))
      (hcomp_zero (P.complex.X n))
  have hS₂ : S₂.ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact S₂ fun n => ?_
    exact hshort (A₀.X n) (OMA.P_mo_483948.isSMulRegular_single₀ x hxA n) (hcomp_zero (A₀.X n))
  let φ : S₁ ⟶ S₂ :=
    { τ₁ := P.π
      τ₂ := P.π
      τ₃ := ((F ⋙ G).mapHomologicalComplex (ComplexShape.down ℕ)).map P.π
      comm₁₂ := by
        apply HomologicalComplex.hom_ext
        intro n
        exact mulX.naturality (P.π.f n)
      comm₂₃ := by
        apply HomologicalComplex.hom_ext
        intro n
        exact unit.naturality (P.π.f n) }
  have hq : QuasiIso φ.τ₃ :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS₁ hS₂ P.quasiIso P.quasiIso
  let eIso := Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.down ℕ)
  have hq' : QuasiIso ((G.mapHomologicalComplex (ComplexShape.down ℕ)).map
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π)) := by
    refine (_root_.quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk (eIso.app P.complex) (eIso.app A₀) (eIso.hom.naturality P.π).symm)).mpr hq
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology
    ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map P.π) G).mp hq'

end OMA.P_mo_483948

theorem OMA.solution : type_of% @OMA.S_mo_483948.main := by
  intro R A _ _ _ x hxR hxA P
  exact OMA.P_mo_483948.solution_aux R A x hxR hxA P
