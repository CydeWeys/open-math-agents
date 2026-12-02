import OMAStatements.S_mo_477263

open scoped Manifold ContDiff
open OMA.S_mo_477263

/-!
# Counterexample to necessity of a G-invariant complement for quotient G-vector bundles

We take the smooth paracompact Hausdorff connected manifold M = R, the connected Lie group
G = (R, +) (wrapped as a multiplicative group `RealAddGroup`), acting trivially on M, and the
trivial rank-2 bundle E = M x (Fin 2 -> R) with the smooth shear action
  g . (x, v) = (x, ![v 0 + g * v 1, v 1]).
The line subbundle E' = {v | v 1 = 0} is a smooth G-subbundle. The trivial line bundle
Q = M x R with trivial G-action and projection pi(x, v) = (x, v 1) satisfies the exact
universal property of the quotient smooth G-vector bundle E / E' (via the smooth section
s(x, w) = (x, ![0, w])). However, E' admits no G-invariant complementary subbundle: at x = 0,
any G-invariant complement would contain some ![u, 1], hence ![u + 1, 1] and therefore
![1, 0] in E' 0 ∩ E'' 0, a contradiction.
-/

namespace OMA.Aux_mo_477263

/-- The additive Lie group (R, +) written multiplicatively. -/
structure RealAddGroup where
  val : ℝ

instance : Group RealAddGroup where
  mul a b := ⟨a.val + b.val⟩
  one := ⟨0⟩
  inv a := ⟨-a.val⟩
  div a b := ⟨a.val - b.val⟩
  mul_assoc a b c := by cases a; cases b; cases c; exact congrArg RealAddGroup.mk (add_assoc _ _ _)
  one_mul a := by cases a; exact congrArg RealAddGroup.mk (zero_add _)
  mul_one a := by cases a; exact congrArg RealAddGroup.mk (add_zero _)
  inv_mul_cancel a := by cases a; exact congrArg RealAddGroup.mk (neg_add_cancel _)
  div_eq_mul_inv a b := by cases a; cases b; exact congrArg RealAddGroup.mk (sub_eq_add_neg _ _)

lemma RealAddGroup.val_injective : Function.Injective RealAddGroup.val := by
  intro a b h; cases a; cases b; cases h; rfl

noncomputable instance : MetricSpace RealAddGroup :=
  MetricSpace.induced RealAddGroup.val RealAddGroup.val_injective inferInstance

def eG : RealAddGroup ≃ₜ ℝ where
  toFun := RealAddGroup.val
  invFun := RealAddGroup.mk
  left_inv a := by cases a; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : ConnectedSpace RealAddGroup :=
  eG.symm.surjective.connectedSpace eG.symm.continuous

noncomputable instance : ChartedSpace ℝ RealAddGroup :=
  eG.isOpenEmbedding.singletonChartedSpace

instance : IsManifold 𝓘(ℝ, ℝ) ∞ RealAddGroup :=
  eG.isOpenEmbedding.isManifold_singleton

lemma contMDiff_eG : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ eG :=
  contMDiff_isOpenEmbedding eG.isOpenEmbedding

instance : LieGroup 𝓘(ℝ, ℝ) ∞ RealAddGroup where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding eG.isOpenEmbedding
    have hcomp : (eG : RealAddGroup → ℝ) ∘ (fun p : RealAddGroup × RealAddGroup => p.1 * p.2) =
        (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun p : RealAddGroup × RealAddGroup => (eG p.1, eG p.2)) := by
      ext ⟨a, b⟩; rfl
    rw [hcomp]
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : RealAddGroup × RealAddGroup => (eG p.1, eG p.2)) :=
      (contMDiff_eG.comp contMDiff_fst).prodMk_space (contMDiff_eG.comp contMDiff_snd)
    exact (contMDiff_iff_contDiff.mpr contDiff_add).comp h1
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding eG.isOpenEmbedding
    have hcomp : (eG : RealAddGroup → ℝ) ∘ (fun g : RealAddGroup => g⁻¹) =
        (fun x : ℝ => -x) ∘ eG := by
      ext a; rfl
    rw [hcomp]
    exact (contMDiff_iff_contDiff.mpr contDiff_neg).comp contMDiff_eG

/-- Trivial smooth action of RealAddGroup on M = R. -/
instance : MulAction RealAddGroup ℝ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContMDiffSMul 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ RealAddGroup ℝ where
  contMDiff_smul := contMDiff_snd

abbrev F2 := Fin 2 → ℝ
abbrev E_bun := Bundle.Trivial ℝ F2
abbrev Q_bun := Bundle.Trivial ℝ ℝ

lemma triv_toProd_continuous (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun w : Bundle.TotalSpace F (Bundle.Trivial ℝ F) => (w.proj, w.2)) := by
  have h := (Bundle.Trivial.trivialization ℝ F).continuousOn_toFun
  rw [Bundle.Trivial.trivialization_source] at h
  exact continuousOn_univ.mp h

lemma triv_ofProd_continuous (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun p : ℝ × F => (⟨p.1, p.2⟩ : Bundle.TotalSpace F (Bundle.Trivial ℝ F))) := by
  have h := (Bundle.Trivial.trivialization ℝ F).continuousOn_invFun
  rw [Bundle.Trivial.trivialization_target] at h
  exact continuousOn_univ.mp h

/-- Any smooth map R x F₁ -> R x F₂ induces a smooth map between trivial bundles over R. -/
lemma triv_totalSpace_contMDiff {F₁ F₂ : Type}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (f : ℝ × F₁ → ℝ × F₂) (hf : ContDiff ℝ ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F₁)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F₂)) ∞
      (fun v : Bundle.TotalSpace F₁ (Bundle.Trivial ℝ F₁) =>
        (⟨(f (v.proj, v.2)).1, (f (v.proj, v.2)).2⟩ : Bundle.TotalSpace F₂ (Bundle.Trivial ℝ F₂))) := by
  rw [contMDiff_iff]
  refine ⟨(triv_ofProd_continuous F₂).comp (hf.continuous.comp (triv_toProd_continuous F₁)),
    fun v y => hf.contDiffOn.congr fun p _ => rfl⟩

/-- Shear action on F2 = Fin 2 -> R. -/
def shear (t : ℝ) (v : F2) : F2 :=
  fun i => if i = 0 then v 0 + t * v 1 else v 1

lemma shear_zero (v : F2) : shear 0 v = v := by
  funext i; fin_cases i <;> simp [shear]

lemma shear_add (t s : ℝ) (v : F2) : shear (t + s) v = shear t (shear s v) := by
  funext i; fin_cases i <;> simp [shear]; ring

/-- Shear smooth G-vector bundle structure on E = R x (Fin 2 -> R). -/
noncomputable def actE :
    SmoothGVectorBundle (EM := ℝ) (EG := ℝ) (M := ℝ) (G := RealAddGroup) F2 E_bun where
  toMulAction :=
    { smul := fun g v => ⟨v.proj, shear g.val v.2⟩
      one_smul := fun ⟨x, v⟩ => by
        show (⟨x, shear 0 v⟩ : Bundle.TotalSpace F2 E_bun) = ⟨x, v⟩
        rw [shear_zero]
      mul_smul := fun g h ⟨x, v⟩ => by
        show (⟨x, shear (g.val + h.val) v⟩ : Bundle.TotalSpace F2 E_bun) = ⟨x, shear g.val (shear h.val v)⟩
        rw [shear_add] }
  proj_smul _ _ := rfl
  fiberLinear g _ :=
    ⟨{ toFun := shear g.val
       map_add' := fun a b => by funext i; fin_cases i <;> simp [shear] <;> ring
       map_smul' := fun c a => by funext i; fin_cases i <;> simp [shear] <;> ring }, fun _ => rfl⟩
  contMDiff_smul := by
    have hto : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F2)) 𝓘(ℝ, ℝ × F2) ∞
        (fun w : Bundle.TotalSpace F2 E_bun => (w.proj, w.2)) := by
      rw [contMDiff_iff]
      exact ⟨triv_toProd_continuous F2, fun _ _ => contDiff_id.contDiffOn.congr fun _ _ => rfl⟩
    have hof : ContMDiff 𝓘(ℝ, ℝ × F2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F2)) ∞
        (fun p : ℝ × F2 => (⟨p.1, p.2⟩ : Bundle.TotalSpace F2 E_bun)) := by
      rw [contMDiff_iff]
      exact ⟨triv_ofProd_continuous F2, fun _ _ => contDiff_id.contDiffOn.congr fun _ _ => rfl⟩
    have hsmooth : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × F2) => (p.2.1, shear p.1 p.2.2)) := by
      refine contDiff_snd.fst.prodMk (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · simp only [shear]
        exact (contDiff_apply ℝ ℝ 0).comp contDiff_snd.snd |>.add
          (contDiff_fst.mul ((contDiff_apply ℝ ℝ 1).comp contDiff_snd.snd))
      · simp only [shear]
        exact (contDiff_apply ℝ ℝ 1).comp contDiff_snd.snd
    have hpair : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F2))) 𝓘(ℝ, ℝ × (ℝ × F2)) ∞
        (fun p : RealAddGroup × Bundle.TotalSpace F2 E_bun => (eG p.1, (p.2.proj, p.2.2))) :=
      (contMDiff_eG.comp contMDiff_fst).prodMk_space (hto.comp contMDiff_snd)
    exact hof.comp ((contMDiff_iff_contDiff.mpr hsmooth).comp hpair)

/-- Trivial smooth G-vector bundle structure on Q = R x R. -/
noncomputable def actQ :
    SmoothGVectorBundle (EM := ℝ) (EG := ℝ) (M := ℝ) (G := RealAddGroup) ℝ Q_bun where
  toMulAction :=
    { smul := fun _ v => v
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  proj_smul _ _ := rfl
  fiberLinear _ _ := ⟨LinearMap.id, fun _ => rfl⟩
  contMDiff_smul := contMDiff_snd

/-- The smooth G-subbundle E' = {v | v 1 = 0} of E. -/
def E_sub : ∀ x : ℝ, Submodule ℝ (E_bun x) :=
  fun _ => LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)

lemma E_sub_isSmoothGSubbundle : IsSmoothGSubbundle actE E_sub := by
  refine ⟨⟨LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1), fun x₀ => ?_⟩, ?_⟩
  · refine ⟨Set.univ, FiberBundle.trivializationAt F2 E_bun x₀, inferInstance,
      fun _ => ContinuousLinearMap.id ℝ F2, fun _ => ContinuousLinearMap.id ℝ F2,
      isOpen_univ, Set.mem_univ x₀, Set.subset_univ _,
      contMDiffOn_const, contMDiffOn_const, fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ => Iff.rfl⟩
  · intro g x v hmem w hsmul
    have hv1 : v 1 = 0 := hmem
    have hw : w = shear g.val v := (congrArg Bundle.TotalSpace.snd hsmul).symm
    change w 1 = 0
    rw [hw]; simp [shear, hv1]

/-- Projection pi : E -> Q, (x, v) |-> (x, v 1). -/
noncomputable def piHom : SmoothGBundleHom actE actQ where
  toFun v := ⟨v.proj, v.2 1⟩
  proj_toFun _ := rfl
  fiberLinear _ := ⟨LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1, fun _ => rfl⟩
  equivariant _ _ := rfl
  contMDiff := triv_totalSpace_contMDiff (fun p : ℝ × F2 => (p.1, p.2 1))
    (contDiff_fst.prodMk ((contDiff_apply ℝ ℝ 1).comp contDiff_snd))

/-- Smooth section s : Q -> E, (x, w) |-> (x, ![0, w]). -/
def secVec (w : ℝ) : F2 := fun i => if i = 0 then 0 else w

def secFun (q : Bundle.TotalSpace ℝ Q_bun) : Bundle.TotalSpace F2 E_bun :=
  ⟨q.proj, secVec q.2⟩

lemma secFun_contMDiff :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F2)) ∞ secFun := by
  refine triv_totalSpace_contMDiff (fun p : ℝ × ℝ => (p.1, secVec p.2)) ?_
  refine contDiff_fst.prodMk (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · simp only [secVec]; exact contDiff_const
  · simp only [secVec]; exact contDiff_snd

lemma piHom_isSmoothGQuotient : IsSmoothGQuotient actE E_sub actQ piHom := by
  refine ⟨?_, ?_, ?_⟩
  · intro x v
    constructor
    · intro h; exact congrArg Bundle.TotalSpace.snd h
    · intro hv1; change (⟨x, v 1⟩ : Bundle.TotalSpace ℝ Q_bun) = ⟨x, 0⟩; rw [show v 1 = 0 from hv1]
  · intro x q; exact ⟨secVec q, rfl⟩
  · intro FW _ _ _ W _ _ _ _ _ _ _ actW φ hφ_vanish
    have hφ_ker : ∀ (x : ℝ) (v : F2), v 1 = 0 → φ.toFun ⟨x, v⟩ = ⟨x, 0⟩ :=
      fun x v hv => hφ_vanish x v hv
    have hφ_shift : ∀ (x : ℝ) (v : F2), φ.toFun ⟨x, v⟩ = φ.toFun ⟨x, secVec (v 1)⟩ := by
      intro x v
      obtain ⟨L, hL⟩ := φ.fiberLinear x
      let d : F2 := v - secVec (v 1)
      have hd1 : d 1 = 0 := by simp [d, secVec]
      have h0 : L d = 0 := by
        have hker := hφ_ker x d hd1
        rw [hL d] at hker
        exact eq_of_heq (Bundle.TotalSpace.mk.inj hker).2
      have hLv : L v = L (secVec (v 1)) := by
        calc L v = L (d + secVec (v 1)) := by congr 1; simp [d]
          _ = L d + L (secVec (v 1)) := map_add L _ _
          _ = L (secVec (v 1)) := by rw [h0, zero_add]
      rw [hL v, hL (secVec (v 1)), hLv]
    let secLin : ℝ →ₗ[ℝ] F2 :=
      { toFun := secVec
        map_add' := fun a b => by funext i; fin_cases i <;> simp [secVec]
        map_smul' := fun c a => by funext i; fin_cases i <;> simp [secVec] }
    let ψ : SmoothGBundleHom actQ actW :=
      { toFun := fun q => φ.toFun (secFun q)
        proj_toFun := fun q => φ.proj_toFun (secFun q)
        fiberLinear := fun x => by
          obtain ⟨L, hL⟩ := φ.fiberLinear x
          exact ⟨L.comp secLin, fun w => hL (secVec w)⟩
        equivariant := fun g ⟨x, w⟩ => by
          have heq := φ.equivariant g ⟨x, secVec w⟩
          change φ.toFun ⟨x, secVec w⟩ = actW.toMulAction.smul g (φ.toFun ⟨x, secVec w⟩)
          rw [← heq]
          have h1 : (shear g.val (secVec w)) 1 = w := by simp [shear, secVec]
          have h2 := hφ_shift x (shear g.val (secVec w))
          rw [h1] at h2
          exact h2.symm
        contMDiff := φ.contMDiff.comp secFun_contMDiff }
    refine ⟨ψ, fun ⟨x, v⟩ => (hφ_shift x v).symm, fun ψ' hψ' => ?_⟩
    cases ψ'; congr 1; funext ⟨x, w⟩
    exact hψ' ⟨x, secVec w⟩

lemma no_G_complement :
    ¬ ∃ E'' : ∀ x : ℝ, Submodule ℝ (E_bun x),
      IsSmoothGSubbundle actE E'' ∧ ∀ x : ℝ, IsCompl (E_sub x) (E'' x) := by
  rintro ⟨E'', ⟨_, hGinv⟩, hcompl⟩
  have htop : secVec 1 ∈ E_sub 0 ⊔ E'' 0 := by
    rw [(hcompl 0).sup_eq_top]; exact Submodule.mem_top
  rw [Submodule.mem_sup] at htop
  obtain ⟨a, ha, b, hb, hsum⟩ := htop
  have ha1 : a 1 = 0 := ha
  have hb1 : b 1 = 1 := by
    have := congrFun hsum 1
    simpa [ha1, secVec] using this
  have hshift : shear 1 b ∈ E'' 0 := hGinv ⟨1⟩ 0 b hb (shear 1 b) rfl
  have hdiff : shear 1 b - b ∈ E'' 0 := (E'' 0).sub_mem hshift hb
  have hdiff1 : (shear 1 b - b) 1 = 0 := by simp [shear]
  have hmem_inf : shear 1 b - b ∈ E_sub 0 ⊓ E'' 0 := ⟨hdiff1, hdiff⟩
  rw [(hcompl 0).inf_eq_bot, Submodule.mem_bot] at hmem_inf
  have h0 : (shear 1 b - b) 0 = 0 := congrFun hmem_inf 0
  simp [shear, hb1] at h0

lemma disproof_aux : ¬ (type_of% @OMA.S_mo_477263.main) := by
  intro hmain
  exact no_G_complement
    (hmain ℝ ℝ F2 ℝ RealAddGroup E_bun actE E_sub E_sub_isSmoothGSubbundle
      ⟨ℝ, inferInstance, inferInstance, inferInstance, Q_bun, inferInstance,
       inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
       inferInstance, actQ, piHom, piHom_isSmoothGQuotient⟩)

end OMA.Aux_mo_477263

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477263.main) :=
  OMA.Aux_mo_477263.disproof_aux
