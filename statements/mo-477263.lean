import Mathlib

/-!
# When do quotients of G-vector bundles exist?

Let M be a smooth (paracompact, Hausdorff) manifold, G a Lie group acting smoothly on M,
E a smooth G-vector bundle on M, and E' a smooth G-subbundle of E. A sufficient condition
for the quotient vector bundle E / E' to inherit a smooth G-vector bundle structure
satisfying the universal property of the quotient in the category of smooth G-vector bundles
is that E' admit a smooth G-invariant complementary subbundle in E. Is this condition also
necessary?

Source: https://mathoverflow.net/questions/477263
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_477263

/-- A smooth G-vector bundle structure on a smooth real vector bundle E over M with fiber F,
lifting a smooth action of a Lie group G on M by fiberwise linear bundle automorphisms. -/
structure SmoothGVectorBundle
    {EM EG : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {M G : Type} [TopologicalSpace M] [ChartedSpace EM M]
    [TopologicalSpace G] [ChartedSpace EG G] [Group G] [MulAction G M]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : M → Type) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E] where
  toMulAction : MulAction G (Bundle.TotalSpace F E)
  proj_smul : ∀ (g : G) (v : Bundle.TotalSpace F E),
    (toMulAction.smul g v).proj = g • v.proj
  fiberLinear : ∀ (g : G) (x : M),
    ∃ L : E x →ₗ[ℝ] E (g • x),
      ∀ v : E x, toMulAction.smul g ⟨x, v⟩ = ⟨g • x, L v⟩
  contMDiff_smul :
    ContMDiff (𝓘(ℝ, EG).prod (𝓘(ℝ, EM).prod 𝓘(ℝ, F))) (𝓘(ℝ, EM).prod 𝓘(ℝ, F)) ∞
      (fun p : G × Bundle.TotalSpace F E => toMulAction.smul p.1 p.2)

/-- A family of fiber subspaces S x <= E x is a smooth G-subbundle of a smooth G-vector bundle E
if it is locally mapped onto a fixed model subspace F' <= F by smooth local gauge transformations
in trivializations of E, and is preserved by the G-action on E. -/
def IsSmoothGSubbundle
    {EM EG : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {M G : Type} [TopologicalSpace M] [ChartedSpace EM M]
    [TopologicalSpace G] [ChartedSpace EG G] [Group G] [MulAction G M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : M → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (actE : SmoothGVectorBundle (EM := EM) (EG := EG) (M := M) (G := G) F E)
    (S : ∀ x : M, Submodule ℝ (E x)) : Prop :=
  (∃ F' : Submodule ℝ F,
    ∀ x₀ : M, ∃ (U : Set M) (e : Bundle.Trivialization F (Bundle.TotalSpace.proj (F := F) (E := E)))
      (_ : MemTrivializationAtlas e)
      (A B : M → (F →L[ℝ] F)),
      IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.baseSet ∧
      ContMDiffOn 𝓘(ℝ, EM) 𝓘(ℝ, F →L[ℝ] F) ∞ A U ∧
      ContMDiffOn 𝓘(ℝ, EM) 𝓘(ℝ, F →L[ℝ] F) ∞ B U ∧
      (∀ x ∈ U, (A x).comp (B x) = ContinuousLinearMap.id ℝ F ∧
                (B x).comp (A x) = ContinuousLinearMap.id ℝ F) ∧
      (∀ x ∈ U, ∀ v : E x, v ∈ S x ↔ A x (e ⟨x, v⟩).2 ∈ F')) ∧
  (∀ (g : G) (x : M) (v : E x), v ∈ S x →
    ∀ w : E (g • x), actE.toMulAction.smul g ⟨x, v⟩ = ⟨g • x, w⟩ → w ∈ S (g • x))

/-- A morphism of smooth G-vector bundles over M (covering the identity on M). -/
structure SmoothGBundleHom
    {EM EG : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {M G : Type} [TopologicalSpace M] [ChartedSpace EM M]
    [TopologicalSpace G] [ChartedSpace EG G] [Group G] [MulAction G M]
    {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {E₁ : M → Type} [TopologicalSpace (Bundle.TotalSpace F₁ E₁)]
    [∀ x, TopologicalSpace (E₁ x)] [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module ℝ (E₁ x)]
    [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {E₂ : M → Type} [TopologicalSpace (Bundle.TotalSpace F₂ E₂)]
    [∀ x, TopologicalSpace (E₂ x)] [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module ℝ (E₂ x)]
    [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    (act₁ : SmoothGVectorBundle (EM := EM) (EG := EG) (M := M) (G := G) F₁ E₁)
    (act₂ : SmoothGVectorBundle (EM := EM) (EG := EG) (M := M) (G := G) F₂ E₂) where
  toFun : Bundle.TotalSpace F₁ E₁ → Bundle.TotalSpace F₂ E₂
  proj_toFun : ∀ v, (toFun v).proj = v.proj
  fiberLinear : ∀ x : M, ∃ L : E₁ x →ₗ[ℝ] E₂ x, ∀ v : E₁ x, toFun ⟨x, v⟩ = ⟨x, L v⟩
  equivariant : ∀ (g : G) (v : Bundle.TotalSpace F₁ E₁),
    toFun (act₁.toMulAction.smul g v) = act₂.toMulAction.smul g (toFun v)
  contMDiff :
    ContMDiff (𝓘(ℝ, EM).prod 𝓘(ℝ, F₁)) (𝓘(ℝ, EM).prod 𝓘(ℝ, F₂)) ∞ toFun

/-- A smooth G-vector bundle Q equipped with a smooth G-bundle morphism pi : E -> Q is a quotient
smooth G-vector bundle of E by a smooth G-subbundle E' if pi has fiberwise kernel E', is
fiberwise surjective, and satisfies the universal property of the quotient in the category of
smooth G-vector bundles over M. -/
def IsSmoothGQuotient
    {EM EG : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {M G : Type} [TopologicalSpace M] [ChartedSpace EM M]
    [TopologicalSpace G] [ChartedSpace EG G] [Group G] [MulAction G M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : M → Type} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (actE : SmoothGVectorBundle (EM := EM) (EG := EG) (M := M) (G := G) F E)
    (E' : ∀ x : M, Submodule ℝ (E x))
    {FQ : Type} [NormedAddCommGroup FQ] [NormedSpace ℝ FQ]
    {Q : M → Type} [TopologicalSpace (Bundle.TotalSpace FQ Q)]
    [∀ x, TopologicalSpace (Q x)] [∀ x, AddCommMonoid (Q x)] [∀ x, Module ℝ (Q x)]
    [FiberBundle FQ Q] [VectorBundle ℝ FQ Q]
    (actQ : SmoothGVectorBundle (EM := EM) (EG := EG) (M := M) (G := G) FQ Q)
    (pi : SmoothGBundleHom actE actQ) : Prop :=
  (∀ x (v : E x), pi.toFun ⟨x, v⟩ = ⟨x, 0⟩ ↔ v ∈ E' x) ∧
  (∀ x (q : Q x), ∃ v : E x, pi.toFun ⟨x, v⟩ = ⟨x, q⟩) ∧
  (∀ (FW : Type) [NormedAddCommGroup FW] [NormedSpace ℝ FW] [FiniteDimensional ℝ FW]
     (W : M → Type) [TopologicalSpace (Bundle.TotalSpace FW W)]
     [∀ x, TopologicalSpace (W x)] [∀ x, AddCommMonoid (W x)] [∀ x, Module ℝ (W x)]
     [FiberBundle FW W] [VectorBundle ℝ FW W] [ContMDiffVectorBundle ∞ FW W 𝓘(ℝ, EM)]
     (actW : SmoothGVectorBundle (EM := EM) (EG := EG) (M := M) (G := G) FW W)
     (φ : SmoothGBundleHom actE actW),
       (∀ x (v : E x), v ∈ E' x → φ.toFun ⟨x, v⟩ = ⟨x, 0⟩) →
       ∃! ψ : SmoothGBundleHom actQ actW,
         ∀ v : Bundle.TotalSpace F E, ψ.toFun (pi.toFun v) = φ.toFun v)

/-- Is the existence of a smooth G-invariant complementary subbundle E'' in E necessary for a
smooth G-subbundle E' of a smooth G-vector bundle E over a smooth paracompact Hausdorff manifold M
to admit a smooth quotient G-vector bundle satisfying the universal property? -/
theorem main :
    ∀ (EM EG F : Type)
      [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
      [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (M G : Type)
      [TopologicalSpace M] [T2Space M] [ParacompactSpace M] [Nonempty M] [ConnectedSpace M]
      [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
      [TopologicalSpace G] [T2Space G] [ParacompactSpace G] [ConnectedSpace G]
      [Group G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
      [MulAction G M] [ContMDiffSMul 𝓘(ℝ, EG) 𝓘(ℝ, EM) ∞ G M]
      (E : M → Type) [TopologicalSpace (Bundle.TotalSpace F E)]
      [∀ x, TopologicalSpace (E x)] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
      [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, EM)]
      (actE : SmoothGVectorBundle (EM := EM) (EG := EG) (M := M) (G := G) F E)
      (E' : ∀ x : M, Submodule ℝ (E x)),
        IsSmoothGSubbundle actE E' →
        (∃ (FQ : Type) (_ : NormedAddCommGroup FQ) (_ : NormedSpace ℝ FQ)
           (_ : FiniteDimensional ℝ FQ)
           (Q : M → Type) (_ : TopologicalSpace (Bundle.TotalSpace FQ Q))
           (_ : ∀ x, TopologicalSpace (Q x)) (_ : ∀ x, AddCommMonoid (Q x))
           (_ : ∀ x, Module ℝ (Q x))
           (_ : FiberBundle FQ Q) (_ : VectorBundle ℝ FQ Q)
           (_ : ContMDiffVectorBundle ∞ FQ Q 𝓘(ℝ, EM))
           (actQ : SmoothGVectorBundle (EM := EM) (EG := EG) (M := M) (G := G) FQ Q)
           (pi : SmoothGBundleHom actE actQ),
             IsSmoothGQuotient actE E' actQ pi) →
        ∃ E'' : ∀ x : M, Submodule ℝ (E x),
          IsSmoothGSubbundle actE E'' ∧ ∀ x : M, IsCompl (E' x) (E'' x) := by
  sorry

end OMA.S_mo_477263
