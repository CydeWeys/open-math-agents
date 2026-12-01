import OMAStatements.S_mo_405665

namespace OMA.S_mo_405665.Sol

open CategoryTheory CochainComplex.HomComplex OMA.S_mo_405665

universe u

section Helpers

variable {k : Type u} [Field k]

noncomputable def scIsoStd (K : CochainComplex (ModuleCat.{u} k) ℤ) (i : ℤ) :
    K.sc i ≅ K.sc' (i - 1) i (i + 1) := by
  have hp : (ComplexShape.up ℤ).prev i = i - 1 := CochainComplex.prev ℤ i
  have hn : (ComplexShape.up ℤ).next i = i + 1 := CochainComplex.next ℤ i
  change K.sc' ((ComplexShape.up ℤ).prev i) i ((ComplexShape.up ℤ).next i) ≅ K.sc' (i - 1) i (i + 1)
  generalize (ComplexShape.up ℤ).prev i = i₁ at hp ⊢
  generalize (ComplexShape.up ℤ).next i = i₃ at hn ⊢
  subst hp; subst hn
  exact Iso.refl _

noncomputable def homologyEquivQuot (K : CochainComplex (ModuleCat.{u} k) ℤ) (i : ℤ) :
    K.homology i ≃ₗ[k]
      (LinearMap.ker (ModuleCat.Hom.hom (K.d i (i + 1))) ⧸
        (K.sc' (i - 1) i (i + 1)).moduleCatToCycles.range) :=
  let iso1 : K.homology i ≅ (K.sc' (i - 1) i (i + 1)).homology :=
    ShortComplex.homologyMapIso (scIsoStd K i)
  let iso2 := ShortComplex.moduleCatHomologyIso (K.sc' (i - 1) i (i + 1))
  let iso := iso1 ≪≫ iso2
  let H0 := (K.sc' (i - 1) i (i + 1)).moduleCatLeftHomologyData.H
  { toFun := fun x => iso.hom.hom x
    map_add' := fun x y => (iso.hom.hom).map_add x y
    map_smul' := fun c x => (iso.hom.hom).map_smul c x
    invFun := fun y => iso.inv.hom y
    left_inv := fun x => by
      have h := congrArg (fun f : (K.homology i ⟶ K.homology i) => f.hom x) iso.hom_inv_id
      simp only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at h
      exact h
    right_inv := fun y => by
      have h := congrArg (fun f : (H0 ⟶ H0) => f.hom y) iso.inv_hom_id
      simp only [ModuleCat.hom_comp] at h
      exact h }

lemma isCompl_proj_add {E : Type*} [AddCommGroup E] [Module k E]
    (p q : Submodule k E) (h : IsCompl p q) (x : E) :
    (p.projectionOnto q h x : E) + (q.projectionOnto p h.symm x : E) = x := by
  have hx : x ∈ p ⊔ q := by rw [h.sup_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
  rw [map_add, map_add]
  have h1 : (p.projectionOnto q h a : E) = a :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left h ⟨a, ha⟩)
  have h2 : (p.projectionOnto q h b : E) = 0 :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_right h ⟨b, hb⟩)
  have h3 : (q.projectionOnto p h.symm a : E) = 0 :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_right h.symm ⟨a, ha⟩)
  have h4 : (q.projectionOnto p h.symm b : E) = b :=
    congrArg Subtype.val (Submodule.projectionOnto_apply_left h.symm ⟨b, hb⟩)
  simp [h1, h2, h3, h4]

lemma quotientEquivOfIsCompl_symm_mk {E : Type*} [AddCommGroup E] [Module k E]
    (p q : Submodule k E) (h : IsCompl p q) (y : q) :
    (Submodule.quotientEquivOfIsCompl p q h).symm y = p.mkQ y.1 := rfl

lemma cochain_ext {X Y : CochainComplex (ModuleCat.{u} k) ℤ} {n : ℤ}
    {f g : Cochain X Y n} (h : ∀ i : ℤ, f.v i (i + n) rfl = g.v i (i + n) rfl) : f = g := by
  ext p q hpq x
  subst hpq
  exact congrArg (fun m : (X.X p ⟶ Y.X (p + n)) => m.hom x) (h p)

noncomputable def castX (K : CochainComplex (ModuleCat.{u} k) ℤ) {a b : ℤ} (hab : a = b) :
    K.X a ≃ₗ[k] K.X b :=
  { toFun := fun x => (eqToHom (congrArg K.X hab)).hom x
    map_add' := fun x y => map_add _ x y
    map_smul' := fun c x => map_smul _ c x
    invFun := fun y => (eqToHom (congrArg K.X hab.symm)).hom y
    left_inv := fun x => by subst hab; simp [ModuleCat.hom_id]
    right_inv := fun y => by subst hab; simp [ModuleCat.hom_id] }

lemma castX_apply {K : CochainComplex (ModuleCat.{u} k) ℤ} {a : ℤ} (h : a = a) (x : K.X a) :
    castX K h x = x := by
  simp [castX, ModuleCat.hom_id]

lemma castX_comp {K : CochainComplex (ModuleCat.{u} k) ℤ} {a b c : ℤ}
    (hab : a = b) (hbc : b = c) (x : K.X a) :
    castX K hbc (castX K hab x) = castX K (hab.trans hbc) x := by
  subst hab; subst hbc; simp [castX_apply]

lemma cochain_v_cast {X Y : CochainComplex (ModuleCat.{u} k) ℤ} {n : ℤ} (f : Cochain X Y n)
    {p₁ p₂ q₁ q₂ : ℤ} (hp : p₁ = p₂) (hq : q₁ = q₂) (h₁ : p₁ + n = q₁) (h₂ : p₂ + n = q₂)
    (x : X.X p₁) :
    castX Y hq ((f.v p₁ q₁ h₁).hom x) = (f.v p₂ q₂ h₂).hom (castX X hp x) := by
  subst hp; subst hq
  rw [castX_apply, castX_apply]

lemma d_cast_eq (K : CochainComplex (ModuleCat.{u} k) ℤ) {a₁ b₁ a₂ b₂ : ℤ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (x : K.X a₁) :
    (K.d a₂ b₂).hom (castX K ha x) = castX K hb ((K.d a₁ b₁).hom x) := by
  subst ha; subst hb
  rw [castX_apply, castX_apply]

abbrev ZSub (K : CochainComplex (ModuleCat.{u} k) ℤ) (i : ℤ) : Submodule k (K.X i) :=
  LinearMap.ker (ModuleCat.Hom.hom (K.d i (i + 1)))

abbrev BSub (K : CochainComplex (ModuleCat.{u} k) ℤ) (i : ℤ) : Submodule k (ZSub K i) :=
  (K.sc' (i - 1) i (i + 1)).moduleCatToCycles.range

lemma mem_BSub_iff (K : CochainComplex (ModuleCat.{u} k) ℤ) (i : ℤ) (x : ZSub K i) :
    x ∈ BSub K i ↔ ∃ y : K.X (i - 1), (K.d (i - 1) i).hom y = x.1 := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

lemma cocycle_maps_Z (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ)
    (f : ZSub (linearHomComplex X Y) n) (i : ℤ) (x : ZSub X i) :
    (f.1.v i (i + n) rfl).hom x.1 ∈ ZSub Y (i + n) := by
  have hcoc := congrArg (fun φ : Cochain X Y (n + 1) =>
    (φ.v i (i + n + 1) (by omega)).hom x.1) f.2
  have hδ := δ_v n (n + 1) rfl f.1 i (i + n + 1) (by omega) (i + n) (i + 1)
    (by omega) (by omega)
  have h0 : (δ n (n + 1) f.1).v i (i + n + 1) (by omega) =
      (((linearHomComplex X Y).d n (n + 1)).hom f.1).v i (i + n + 1) (by omega) := rfl
  rw [h0] at hδ
  have hδx := congrArg (fun m : (X.X i ⟶ Y.X (i + n + 1)) => m.hom x.1) hδ
  have hx0 : (X.d i (i + 1)).hom x.1 = 0 := x.2
  simp only [ZSub, LinearMap.mem_ker]
  have hzero : ((Y.d (i + n) (i + n + 1)).hom ((f.1.v i (i + n) rfl).hom x.1)) +
      (n + 1).negOnePow • ((f.1.v (i + 1) (i + n + 1) (by omega)).hom
        ((X.d i (i + 1)).hom x.1)) = 0 := by
    have h0' : (((0 : Cochain X Y (n + 1)).v i (i + n + 1) (by omega)).hom x.1) = 0 := by
      change ((0 : X.X i ⟶ Y.X (i + n + 1)).hom x.1) = 0
      simp [ModuleCat.hom_zero]
    have hc : (((δ n (n + 1) f.1).v i (i + n + 1) (by omega)).hom x.1) = 0 := hcoc.trans h0'
    simpa [ModuleCat.hom_comp] using hδx.symm.trans hc
  rw [hx0, map_zero, smul_zero, add_zero] at hzero
  exact hzero

noncomputable def phiPre (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    ZSub (linearHomComplex X Y) n →ₗ[k]
      ∀ i : ℤ, (ZSub X i ⧸ BSub X i) →ₗ[k] (ZSub Y (i + n) ⧸ BSub Y (i + n)) where
  toFun f i :=
    let fc : Cochain X Y n := f.1
    Submodule.liftQ (BSub X i)
      { toFun := fun x => (BSub Y (i + n)).mkQ ⟨(fc.v i (i + n) rfl).hom x.1, cocycle_maps_Z X Y n f i x⟩
        map_add' := fun x y => by simp only [Submodule.coe_add, map_add]; rfl
        map_smul' := fun c x => by simp only [SetLike.val_smul, map_smul]; rfl }
      (by
        intro x hx
        change (BSub Y (i + n)).mkQ ⟨(fc.v i (i + n) rfl).hom x.1, cocycle_maps_Z X Y n f i x⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_BSub_iff Y (i + n)]
        obtain ⟨y, hy⟩ := (mem_BSub_iff X i x).mp hx
        have hcoc := congrArg (fun φ : Cochain X Y (n + 1) =>
          (φ.v (i - 1) (i + n) (by omega)).hom y) f.2
        have hδ := δ_v n (n + 1) rfl fc (i - 1) (i + n) (by omega) (i + n - 1) i
          (by omega) (by omega)
        have h0 : (δ n (n + 1) fc).v (i - 1) (i + n) (by omega) =
            (((linearHomComplex X Y).d n (n + 1)).hom f.1).v (i - 1) (i + n) (by omega) := rfl
        rw [h0] at hδ
        have hδy := congrArg (fun m : (X.X (i - 1) ⟶ Y.X (i + n)) => m.hom y) hδ
        have hrel : (Y.d (i + n - 1) (i + n)).hom ((fc.v (i - 1) (i + n - 1) (by omega)).hom y) +
            (n + 1).negOnePow • (fc.v i (i + n) rfl).hom ((X.d (i - 1) i).hom y) = 0 := by
          have h0' : (((0 : Cochain X Y (n + 1)).v (i - 1) (i + n) (by omega)).hom y) = 0 := by
            change ((0 : X.X (i - 1) ⟶ Y.X (i + n)).hom y) = 0
            simp [ModuleCat.hom_zero]
          have hc : (((δ n (n + 1) fc).v (i - 1) (i + n) (by omega)).hom y) = 0 := hcoc.trans h0'
          simpa [ModuleCat.hom_comp] using hδy.symm.trans hc
        refine ⟨(-(n + 1).negOnePow) • (fc.v (i - 1) (i + n - 1) (by omega)).hom y, ?_⟩
        change (Y.d (i + n - 1) (i + n)).hom
            ((-(n + 1).negOnePow) • (fc.v (i - 1) (i + n - 1) (by omega)).hom y) =
          (fc.v i (i + n) rfl).hom x.1
        have h1 : (n + 1).negOnePow * (n + 1).negOnePow = 1 := by
          rw [← Int.negOnePow_add]
          have : (n + 1) + (n + 1) = 2 * (n + 1) := by ring
          rw [this, Int.negOnePow_two_mul]
        have h2' : - (Y.d (i + n - 1) (i + n)).hom ((fc.v (i - 1) (i + n - 1) (by omega)).hom y) =
            (n + 1).negOnePow • ((fc.v i (i + n) rfl).hom ((X.d (i - 1) i).hom y)) :=
          (eq_neg_of_add_eq_zero_right hrel).symm
        rw [Units.smul_def, Units.val_neg, map_zsmul, neg_zsmul, ← Units.smul_def, ← smul_neg,
          h2', ← mul_smul, h1, one_smul, hy])
  map_add' f₁ f₂ := by
    ext i x
    rfl
  map_smul' c f := by
    ext i x
    rfl

lemma phiPre_le_ker (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    BSub (linearHomComplex X Y) n ≤ LinearMap.ker (phiPre X Y n) := by
  intro f hf
  obtain ⟨g, hg⟩ := (mem_BSub_iff (linearHomComplex X Y) n f).mp hf
  rw [LinearMap.mem_ker]
  ext i x
  change (BSub Y (i + n)).mkQ ⟨((f.1 : Cochain X Y n).v i (i + n) rfl).hom x.1, _⟩ = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_BSub_iff Y (i + n)]
  have hfg : (f.1 : Cochain X Y n) = δ (n - 1) n (g : Cochain X Y (n - 1)) := hg.symm
  have hδ := δ_v (n - 1) n (by omega) (g : Cochain X Y (n - 1)) i (i + n) rfl (i + n - 1) (i + 1)
    (by omega) (by omega)
  have hδx := congrArg (fun m : (X.X i ⟶ Y.X (i + n)) => m.hom x.1) hδ
  have hx0 : (X.d i (i + 1)).hom x.1 = 0 := x.2
  refine ⟨((g : Cochain X Y (n - 1)).v i (i + n - 1) (by omega)).hom x.1, ?_⟩
  change (Y.d (i + n - 1) (i + n)).hom
      (((g : Cochain X Y (n - 1)).v i (i + n - 1) (by omega)).hom x.1) =
    ((f.1 : Cochain X Y n).v i (i + n) rfl).hom x.1
  rw [hfg]
  simpa [ModuleCat.hom_comp, hx0] using hδx.symm

noncomputable def phiMap (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    (ZSub (linearHomComplex X Y) n ⧸ BSub (linearHomComplex X Y) n) →ₗ[k]
      ∀ i : ℤ, (ZSub X i ⧸ BSub X i) →ₗ[k] (ZSub Y (i + n) ⧸ BSub Y (i + n)) where
  toFun := Quotient.lift (phiPre X Y n) fun f₁ f₂ h => by
    have h' : (BSub (linearHomComplex X Y) n).mkQ (f₁ - f₂) = 0 := by
      rw [map_sub, sub_eq_zero, Submodule.mkQ_apply, Submodule.mkQ_apply]
      exact Quotient.sound h
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h'
    have hk := phiPre_le_ker X Y n h'
    rw [LinearMap.mem_ker, map_sub] at hk
    ext i x
    exact sub_eq_zero.mp (LinearMap.congr_fun (congrFun hk i) ((BSub X i).mkQ x))
  map_add' q₁ q₂ := by
    induction q₁ using Quotient.inductionOn
    induction q₂ using Quotient.inductionOn
    exact map_add (phiPre X Y n) _ _
  map_smul' c q := by
    induction q using Quotient.inductionOn
    exact map_smul (phiPre X Y n) c _

lemma phiMap_surj (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    Function.Surjective (phiMap X Y n) := by
  intro α
  have hCX_ex : ∀ i : ℤ, ∃ C : Submodule k (X.X i), IsCompl (ZSub X i) C :=
    fun i => Submodule.exists_isCompl (ZSub X i)
  choose CX hCX using hCX_ex
  have hHY_ex : ∀ j : ℤ, ∃ H' : Submodule k (ZSub Y j), IsCompl (BSub Y j) H' :=
    fun j => Submodule.exists_isCompl (BSub Y j)
  choose HY hHY using hHY_ex
  let f : Cochain X Y n := Cochain.mk fun p q hpq =>
    ModuleCat.ofHom
      ((castX Y (by omega : p + n = q)).toLinearMap ∘ₗ
        ((ZSub Y (p + n)).subtype ∘ₗ
          ((HY (p + n)).subtype ∘ₗ
            ((Submodule.quotientEquivOfIsCompl (BSub Y (p + n)) (HY (p + n)) (hHY (p + n))).toLinearMap ∘ₗ
              ((α p).comp ((BSub X p).mkQ.comp ((ZSub X p).projectionOnto (CX p) (hCX p))))))))
  have hf_v : ∀ (p q : ℤ) (hpq : p + n = q) (x : X.X p),
      (f.v p q hpq).hom x =
        castX Y hpq (((Submodule.quotientEquivOfIsCompl (BSub Y (p + n)) (HY (p + n)) (hHY (p + n)))
          (α p ((BSub X p).mkQ ((ZSub X p).projectionOnto (CX p) (hCX p) x)))).1.1) :=
    fun _ _ _ _ => rfl
  have hf_coc : (f : (linearHomComplex X Y).X n) ∈ ZSub (linearHomComplex X Y) n := by
    change δ_hom k X Y n (n + 1) f = 0
    apply cochain_ext
    intro p
    ext x
    have hδ := δ_v n (n + 1) rfl f p (p + (n + 1)) rfl (p + n) (p + 1) (by omega) (by omega)
    have hδx := congrArg (fun m : (X.X p ⟶ Y.X (p + (n + 1))) => m.hom x) hδ
    have h1 : (Y.d (p + n) (p + (n + 1))).hom ((f.v p (p + n) rfl).hom x) = 0 := by
      let z := ((Submodule.quotientEquivOfIsCompl (BSub Y (p + n)) (HY (p + n)) (hHY (p + n)))
        (α p ((BSub X p).mkQ ((ZSub X p).projectionOnto (CX p) (hCX p) x)))).1
      have hz : (f.v p (p + n) rfl).hom x = z.1 := by
        rw [hf_v p (p + n) rfl x, castX_apply]
      rw [hz]
      have hz' := z.2
      simp only [ZSub, LinearMap.mem_ker] at hz'
      rw [show p + (n + 1) = p + n + 1 by omega]
      exact hz'
    have h2 : (f.v (p + 1) (p + (n + 1)) (by omega)).hom ((X.d p (p + 1)).hom x) = 0 := by
      rw [hf_v]
      have hmemZ : (X.d p (p + 1)).hom x ∈ ZSub X (p + 1) := by
        simp only [ZSub, LinearMap.mem_ker]
        have hdd := congrArg (fun m : (X.X p ⟶ X.X (p + 1 + 1)) => m.hom x)
          (X.d_comp_d p (p + 1) (p + 1 + 1))
        rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hdd
        exact hdd
      have hmemB : (⟨(X.d p (p + 1)).hom x, hmemZ⟩ : ZSub X (p + 1)) ∈ BSub X (p + 1) := by
        rw [mem_BSub_iff X (p + 1)]
        refine ⟨(castX X (by omega : p = p + 1 - 1)) x, ?_⟩
        have heq : X.d (p + 1 - 1) (p + 1) = eqToHom (by congr 1; omega) ≫ X.d p (p + 1) := by
          simp
        rw [heq, ModuleCat.hom_comp, LinearMap.comp_apply]
        have hc : (eqToHom (congrArg X.X (by omega : p + 1 - 1 = p))).hom
            ((castX X (by omega : p = p + 1 - 1)) x) = x := by
          change castX X (by omega : p + 1 - 1 = p) (castX X (by omega : p = p + 1 - 1) x) = x
          rw [castX_comp, castX_apply]
        rw [hc]
      have hproj : (ZSub X (p + 1)).projectionOnto (CX (p + 1)) (hCX (p + 1)) ((X.d p (p + 1)).hom x) =
          ⟨(X.d p (p + 1)).hom x, hmemZ⟩ :=
        Submodule.projectionOnto_apply_left (hCX (p + 1)) ⟨_, hmemZ⟩
      rw [hproj, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (BSub X (p + 1))).mpr hmemB]
      simp only [map_zero, Submodule.coe_zero]
    exact (by simpa [ModuleCat.hom_comp, h1, h2] using hδx :
      ((δ n (n + 1) f).v p (p + (n + 1)) rfl).hom x = 0)
  refine ⟨Submodule.Quotient.mk ⟨f, hf_coc⟩, ?_⟩
  ext i x
  change (BSub Y (i + n)).mkQ ⟨(f.v i (i + n) rfl).hom x.1, cocycle_maps_Z X Y n ⟨f, hf_coc⟩ i x⟩ =
    α i ((BSub X i).mkQ x)
  have hval : (⟨(f.v i (i + n) rfl).hom x.1, cocycle_maps_Z X Y n ⟨f, hf_coc⟩ i x⟩ : ZSub Y (i + n)) =
      ((Submodule.quotientEquivOfIsCompl (BSub Y (i + n)) (HY (i + n)) (hHY (i + n)))
        (α i ((BSub X i).mkQ x))).1 := by
    apply Subtype.ext
    change (f.v i (i + n) rfl).hom x.1 = _
    rw [hf_v i (i + n) rfl x.1, castX_apply, Submodule.projectionOnto_apply_left (hCX i) x]
  rw [hval]
  have hmk := quotientEquivOfIsCompl_symm_mk (BSub Y (i + n)) (HY (i + n)) (hHY (i + n))
    (Submodule.quotientEquivOfIsCompl (BSub Y (i + n)) (HY (i + n)) (hHY (i + n)) (α i ((BSub X i).mkQ x)))
  rw [LinearEquiv.symm_apply_apply] at hmk
  exact hmk.symm

lemma phiMap_inj (X Y : CochainComplex (ModuleCat.{u} k) ℤ) (n : ℤ) :
    Function.Injective (phiMap X Y n) := by
  rw [injective_iff_map_eq_zero]
  intro qf hqf
  induction qf using Quotient.inductionOn with
  | _ f =>
    change phiMap X Y n (Submodule.Quotient.mk f) = 0 at hqf
    change Submodule.Quotient.mk f = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have hCX_ex : ∀ i : ℤ, ∃ C : Submodule k (X.X i), IsCompl (ZSub X i) C :=
      fun i => Submodule.exists_isCompl (ZSub X i)
    choose CX hCX using hCX_ex
    have hHX_ex : ∀ i : ℤ, ∃ H' : Submodule k (ZSub X i), IsCompl (BSub X i) H' :=
      fun i => Submodule.exists_isCompl (BSub X i)
    choose HX hHX using hHX_ex
    have hsY_ex : ∀ j : ℤ, ∃ sY : BSub Y j →ₗ[k] Y.X (j - 1),
        ∀ b : BSub Y j, (Y.d (j - 1) j).hom (sY b) = b.1.1 := by
      intro j
      obtain ⟨sY, hsY⟩ := LinearMap.exists_rightInverse_of_surjective
        (Y.sc' (j - 1) j (j + 1)).moduleCatToCycles.rangeRestrict (LinearMap.range_rangeRestrict _)
      refine ⟨sY, fun b => congrArg (fun x : BSub Y j => x.1.1) (LinearMap.congr_fun hsY b)⟩
    choose sY hsY using hsY_ex
    let dCX : ∀ i : ℤ, CX i →ₗ[k] BSub X (i + 1) := fun i =>
      { toFun := fun c => ⟨⟨(X.d i (i + 1)).hom c.1, by
            simp only [ZSub, LinearMap.mem_ker]
            have hdd := congrArg (fun m : (X.X i ⟶ X.X (i + 1 + 1)) => m.hom c.1)
              (X.d_comp_d i (i + 1) (i + 1 + 1))
            rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hdd
            exact hdd⟩,
          by
            rw [mem_BSub_iff X (i + 1)]
            refine ⟨castX X (by omega : i = i + 1 - 1) c.1, ?_⟩
            have heq : X.d (i + 1 - 1) (i + 1) = eqToHom (by congr 1; omega) ≫ X.d i (i + 1) := by
              simp
            rw [heq, ModuleCat.hom_comp, LinearMap.comp_apply]
            have hc : (eqToHom (congrArg X.X (by omega : i + 1 - 1 = i))).hom
                (castX X (by omega : i = i + 1 - 1) c.1) = c.1 := by
              change castX X (by omega : i + 1 - 1 = i) (castX X (by omega : i = i + 1 - 1) c.1) = c.1
              rw [castX_comp, castX_apply]
            rw [hc]⟩
        map_add' := fun a b => by ext; simp [map_add]
        map_smul' := fun r a => by ext; simp [map_smul] }
    have hdCX_bij : ∀ i : ℤ, Function.Bijective (dCX i) := by
      intro i
      constructor
      · intro a b hab
        have hab' : (X.d i (i + 1)).hom (a.1 - b.1) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg (fun z : BSub X (i + 1) => z.1.1) hab
        have hbot : a.1 - b.1 ∈ ZSub X i ⊓ CX i := ⟨hab', (CX i).sub_mem a.2 b.2⟩
        rw [(hCX i).inf_eq_bot, Submodule.mem_bot] at hbot
        exact Subtype.ext (sub_eq_zero.mp hbot)
      · intro b
        obtain ⟨y, hy⟩ := (mem_BSub_iff X (i + 1) b.1).mp b.2
        let y' : X.X i := castX X (by omega : i + 1 - 1 = i) y
        have hy' : (X.d i (i + 1)).hom y' = b.1.1 := by
          have heq : X.d i (i + 1) = eqToHom (by congr 1; omega) ≫ X.d (i + 1 - 1) (i + 1) := by
            simp
          rw [heq, ModuleCat.hom_comp, LinearMap.comp_apply]
          have hcc : (eqToHom (congrArg X.X (by omega : i = i + 1 - 1))).hom y' = y := by
            change castX X (by omega : i = i + 1 - 1) (castX X (by omega : i + 1 - 1 = i) y) = y
            rw [castX_comp, castX_apply]
          rw [hcc, hy]
        let yZ := (ZSub X i).projectionOnto (CX i) (hCX i) y'
        let yC := (CX i).projectionOnto (ZSub X i) (hCX i).symm y'
        have hy_sum : yZ.1 + yC.1 = y' := isCompl_proj_add (ZSub X i) (CX i) (hCX i) y'
        have hyZ0 : (X.d i (i + 1)).hom yZ.1 = 0 := yZ.2
        refine ⟨yC, Subtype.ext (Subtype.ext ?_)⟩
        calc (X.d i (i + 1)).hom yC.1
            = (X.d i (i + 1)).hom yZ.1 + (X.d i (i + 1)).hom yC.1 := by rw [hyZ0, zero_add]
          _ = (X.d i (i + 1)).hom (yZ.1 + yC.1) := (map_add _ _ _).symm
          _ = (X.d i (i + 1)).hom y' := by rw [hy_sum]
          _ = b.1.1 := hy'
    let inv_dX : ∀ i : ℤ, BSub X (i + 1) ≃ₗ[k] CX i :=
      fun i => (LinearEquiv.ofBijective (dCX i) (hdCX_bij i)).symm
    have hf_in_BY : ∀ (i : ℤ) (x : ZSub X i),
        (⟨(f.1.v i (i + n) rfl).hom x.1, cocycle_maps_Z X Y n f i x⟩ : ZSub Y (i + n)) ∈
          BSub Y (i + n) := by
      intro i x
      have hzero := LinearMap.congr_fun (congrFun hqf i) ((BSub X i).mkQ x)
      change (BSub Y (i + n)).mkQ ⟨(f.1.v i (i + n) rfl).hom x.1, cocycle_maps_Z X Y n f i x⟩ = 0 at hzero
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hzero
      exact hzero
    let f_to_BY : ∀ i : ℤ, ZSub X i →ₗ[k] BSub Y (i + n) := fun i =>
      { toFun := fun x => ⟨_, hf_in_BY i x⟩
        map_add' := fun a b => by ext; simp [map_add]
        map_smul' := fun r a => by ext; simp [map_smul] }
    let gB_succ : ∀ i : ℤ, BSub X (i + 1) →ₗ[k] Y.X (i + n) := fun i =>
      { toFun := fun b => n.negOnePow • (f.1.v i (i + n) rfl).hom (inv_dX i b).1
        map_add' := fun a b => by simp [map_add, smul_add]
        map_smul' := fun r a => by
          simp only [map_smul, SetLike.val_smul, RingHom.id_apply]
          rw [smul_comm r n.negOnePow] }
    have hgB_succ_d : ∀ (i : ℤ) (c : CX i),
        gB_succ i (dCX i c) = n.negOnePow • (f.1.v i (i + n) rfl).hom c.1 := by
      intro i c
      simp only [gB_succ, LinearMap.coe_mk, AddHom.coe_mk, inv_dX,
        LinearEquiv.ofBijective_symm_apply_apply]
    let bCast : ∀ i : ℤ, BSub X i →ₗ[k] BSub X (i - 1 + 1) := fun i =>
      { toFun := fun b => ⟨⟨castX X (by omega : i = i - 1 + 1) b.1.1, by
            have heq : X.d (i - 1 + 1) (i - 1 + 1 + 1) =
                eqToHom (by congr 1; omega) ≫ X.d i (i + 1) ≫ eqToHom (by congr 1; omega) := by
              simp
            simp only [ZSub, LinearMap.mem_ker, heq, ModuleCat.hom_comp, LinearMap.comp_apply]
            have hcc : (eqToHom (congrArg X.X (by omega : i - 1 + 1 = i))).hom
                (castX X (by omega : i = i - 1 + 1) b.1.1) = b.1.1 := by
              change castX X (by omega : i - 1 + 1 = i) (castX X (by omega : i = i - 1 + 1) b.1.1) = b.1.1
              rw [castX_comp, castX_apply]
            have hbZ : (X.d i (i + 1)).hom b.1.1 = 0 := b.1.2
            rw [hcc, hbZ, map_zero]⟩, by
            rw [mem_BSub_iff X (i - 1 + 1)]
            obtain ⟨y, hy⟩ := (mem_BSub_iff X i b.1).mp b.2
            refine ⟨castX X (by omega : i - 1 = i - 1 + 1 - 1) y, ?_⟩
            have heq : X.d (i - 1 + 1 - 1) (i - 1 + 1) =
                eqToHom (by congr 1; omega) ≫ X.d (i - 1) i ≫ eqToHom (by congr 1; omega) := by
              simp
            rw [heq, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
            have hc1 : (eqToHom (congrArg X.X (by omega : i - 1 + 1 - 1 = i - 1))).hom
                (castX X (by omega : i - 1 = i - 1 + 1 - 1) y) = y := by
              change castX X (by omega : i - 1 + 1 - 1 = i - 1)
                (castX X (by omega : i - 1 = i - 1 + 1 - 1) y) = y
              rw [castX_comp, castX_apply]
            rw [hc1, hy]
            rfl⟩
        map_add' := fun a b => by ext; simp [map_add]
        map_smul' := fun r a => by ext; simp [map_smul] }
    let g_ZX : ∀ i : ℤ, ZSub X i →ₗ[k] Y.X (i + n - 1) := fun i =>
      let pB := (BSub X i).projectionOnto (HX i) (hHX i)
      let pH := (HX i).projectionOnto (BSub X i) (hHX i).symm
      let gB : BSub X i →ₗ[k] Y.X (i + n - 1) :=
        (castX Y (by omega : (i - 1) + n = i + n - 1)).toLinearMap.comp
          ((gB_succ (i - 1)).comp (bCast i))
      let gH : HX i →ₗ[k] Y.X (i + n - 1) :=
        ((sY (i + n)).comp (f_to_BY i)).comp (HX i).subtype
      gB.comp pB + gH.comp pH
    let gX : ∀ i : ℤ, X.X i →ₗ[k] Y.X (i + n - 1) := fun i =>
      (g_ZX i).comp ((ZSub X i).projectionOnto (CX i) (hCX i))
    let g : Cochain X Y (n - 1) := Cochain.mk fun p q hpq =>
      ModuleCat.ofHom ((castX Y (by omega : p + n - 1 = q)).toLinearMap.comp (gX p))
    have hg_v : ∀ (i q : ℤ) (hiq : i + (n - 1) = q) (x : X.X i),
        (g.v i q hiq).hom x = castX Y (by omega : i + n - 1 = q) (gX i x) := fun _ _ _ _ => rfl
    have h_gen_c : ∀ (i i' : ℤ) (h : i' = i) (c : CX i) (b : BSub X (i' + 1)),
        b.1.1 = castX X (by omega : i + 1 = i' + 1) (dCX i c).1.1 →
        castX Y (by omega : i' + n = i + n) (gB_succ i' b) =
          n.negOnePow • (f.1.v i (i + n) rfl).hom c.1 := by
      intro i i' h c b hb
      subst h
      rw [castX_apply] at hb ⊢
      have hbeq : b = dCX i' c := Subtype.ext (Subtype.ext hb)
      rw [hbeq, hgB_succ_d]
    have h_gen_b : ∀ (i i' : ℤ) (h : i' + 1 = i) (b : BSub X i) (b' : BSub X (i' + 1)),
        b'.1.1 = castX X (by omega : i = i' + 1) b.1.1 →
        (Y.d (i + n - 1) (i + n)).hom
          (castX Y (by omega : i' + n = i + n - 1) (gB_succ i' b')) =
        (f.1.v i (i + n) rfl).hom b.1.1 := by
      intro i i' h b b' hb'
      let c' : CX i' := inv_dX i' b'
      have hc'_d : (X.d i' (i' + 1)).hom c'.1 = b'.1.1 :=
        congrArg (fun z : BSub X (i' + 1) => z.1.1)
          ((LinearEquiv.ofBijective (dCX i') (hdCX_bij i')).apply_symm_apply b')
      have cast_usmul : ∀ {a b : ℤ} (hab : a = b) (u : ℤˣ) (v : Y.X a),
          castX Y hab (u • v) = u • castX Y hab v :=
        fun hab u v => by rw [Units.smul_def, map_zsmul, ← Units.smul_def]
      have yd_usmul : ∀ (u : ℤˣ) (v : Y.X (i + n - 1)),
          (Y.d (i + n - 1) (i + n)).hom (u • v) = u • (Y.d (i + n - 1) (i + n)).hom v :=
        fun u v => by rw [Units.smul_def, map_zsmul, ← Units.smul_def]
      have hg_val : gB_succ i' b' = n.negOnePow • (f.1.v i' (i' + n) rfl).hom c'.1 := rfl
      rw [hg_val, cast_usmul _ n.negOnePow _, yd_usmul]
      have hcoc := congrArg (fun φ : Cochain X Y (n + 1) =>
        (φ.v i' (i' + n + 1) (by omega)).hom c'.1) f.2
      have hδ := δ_v n (n + 1) rfl f.1 i' (i' + n + 1) (by omega) (i' + n) (i' + 1)
        (by omega) (by omega)
      have h0 : (δ n (n + 1) f.1).v i' (i' + n + 1) (by omega) =
          (((linearHomComplex X Y).d n (n + 1)).hom f.1).v i' (i' + n + 1) (by omega) := rfl
      rw [h0] at hδ
      have hδc := congrArg (fun m : (X.X i' ⟶ Y.X (i' + n + 1)) => m.hom c'.1) hδ
      have hrel : (Y.d (i' + n) (i' + n + 1)).hom ((f.1.v i' (i' + n) rfl).hom c'.1) +
          (n + 1).negOnePow • (f.1.v (i' + 1) (i' + n + 1) (by omega)).hom ((X.d i' (i' + 1)).hom c'.1) = 0 := by
        have h0' : (((0 : Cochain X Y (n + 1)).v i' (i' + n + 1) (by omega)).hom c'.1) = 0 := by
          change ((0 : X.X i' ⟶ Y.X (i' + n + 1)).hom c'.1) = 0
          simp [ModuleCat.hom_zero]
        have hc : (((δ n (n + 1) f.1).v i' (i' + n + 1) (by omega)).hom c'.1) = 0 := hcoc.trans h0'
        simpa [ModuleCat.hom_comp] using hδc.symm.trans hc
      have hYd : (Y.d (i + n - 1) (i + n)).hom
          (castX Y (by omega : i' + n = i + n - 1) ((f.1.v i' (i' + n) rfl).hom c'.1)) =
          castX Y (by omega : i' + n + 1 = i + n)
            ((Y.d (i' + n) (i' + n + 1)).hom ((f.1.v i' (i' + n) rfl).hom c'.1)) :=
        d_cast_eq Y (by omega) (by omega) ((f.1.v i' (i' + n) rfl).hom c'.1)
      rw [hYd]
      have hrel2 : (Y.d (i' + n) (i' + n + 1)).hom ((f.1.v i' (i' + n) rfl).hom c'.1) =
          n.negOnePow • (f.1.v (i' + 1) (i' + n + 1) (by omega)).hom b'.1.1 := by
        rw [hc'_d] at hrel
        have hsign : -(n + 1).negOnePow = n.negOnePow := by
          rw [Int.negOnePow_succ, neg_neg]
        rw [eq_neg_of_add_eq_zero_left hrel, Units.smul_def, ← neg_zsmul, ← Units.val_neg,
          ← Units.smul_def, hsign]
      rw [hrel2, cast_usmul _ n.negOnePow _, ← mul_smul]
      have hnn : n.negOnePow * n.negOnePow = 1 := by
        rw [← Int.negOnePow_add]
        have : n + n = 2 * n := by ring
        rw [this, Int.negOnePow_two_mul]
      rw [hnn, one_smul, hb']
      have hcv := cochain_v_cast f.1 (by omega : i' + 1 = i) (by omega : i' + n + 1 = i + n)
        (by omega) rfl (castX X (by omega : i = i' + 1) b.1.1)
      have hcc : castX X (by omega : i' + 1 = i) (castX X (by omega : i = i' + 1) b.1.1) = b.1.1 := by
        rw [castX_comp, castX_apply]
      rw [hcv, hcc]
    refine ⟨g, Subtype.ext ?_⟩
    change δ (n - 1) n g = f.1
    apply cochain_ext
    intro i
    ext x
    have hδ := δ_v (n - 1) n (by omega) g i (i + n) rfl (i + n - 1) (i + 1) (by omega) (by omega)
    have hδx := congrArg (fun m : (X.X i ⟶ Y.X (i + n)) => m.hom x) hδ
    let L : X.X i →ₗ[k] Y.X (i + n) :=
      { toFun := fun x =>
          (Y.d (i + n - 1) (i + n)).hom (gX i x) +
            n.negOnePow • castX Y (by omega : i + 1 + n - 1 = i + n)
              (gX (i + 1) ((X.d i (i + 1)).hom x))
        map_add' := fun x y => by simp [map_add, smul_add]; abel
        map_smul' := fun r x => by
          simp only [map_smul, smul_add, RingHom.id_apply]
          rw [smul_comm r n.negOnePow] }
    have hL_eq : ((δ (n - 1) n g).v i (i + n) rfl).hom x = L x := by
      have h1 : (g.v i (i + n - 1) (by omega)).hom x = gX i x := by
        rw [hg_v, castX_apply]
      have h2 : (g.v (i + 1) (i + n) (by omega)).hom ((X.d i (i + 1)).hom x) =
          castX Y (by omega : i + 1 + n - 1 = i + n) (gX (i + 1) ((X.d i (i + 1)).hom x)) := by
        rw [hg_v]
      simpa [L, ModuleCat.hom_comp, h1, h2] using hδx
    rw [hL_eq]
    have hLR : ∀ z : X.X i, L z = (f.1.v i (i + n) rfl).hom z := by
      intro z
      let zZ := (ZSub X i).projectionOnto (CX i) (hCX i) z
      let zC := (CX i).projectionOnto (ZSub X i) (hCX i).symm z
      let zB := (BSub X i).projectionOnto (HX i) (hHX i) zZ
      let zH := (HX i).projectionOnto (BSub X i) (hHX i).symm zZ
      have hz1 : zZ.1 + zC.1 = z := isCompl_proj_add (ZSub X i) (CX i) (hCX i) z
      have hz2 : zB.1 + zH.1 = zZ := isCompl_proj_add (BSub X i) (HX i) (hHX i) zZ
      have hz_sum : zB.1.1 + zH.1.1 + zC.1 = z := by
        calc zB.1.1 + zH.1.1 + zC.1 = (zB.1 + zH.1).1 + zC.1 := rfl
          _ = zZ.1 + zC.1 := by rw [hz2]
          _ = z := hz1
      have hLB : L zB.1.1 = (f.1.v i (i + n) rfl).hom zB.1.1 := by
        have hzB0 : (X.d i (i + 1)).hom zB.1.1 = 0 := zB.1.2
        have hgB : gX i zB.1.1 =
            castX Y (by omega : (i - 1) + n = i + n - 1) (gB_succ (i - 1) (bCast i zB)) := by
          simp only [gX, g_ZX, LinearMap.comp_apply, LinearMap.add_apply,
            Submodule.projectionOnto_apply_left (hCX i) zB.1,
            Submodule.projectionOnto_apply_left (hHX i) zB]
          have hpH0 : (HX i).projectionOnto (BSub X i) (hHX i).symm zB.1 = 0 :=
            Submodule.projectionOnto_apply_right (hHX i).symm zB
          rw [hpH0]
          simp only [map_zero, add_zero]
          rfl
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, hzB0, map_zero, smul_zero, add_zero, hgB]
        exact h_gen_b i (i - 1) (by omega) zB (bCast i zB) rfl
      have hLH : L zH.1.1 = (f.1.v i (i + n) rfl).hom zH.1.1 := by
        have hzH0 : (X.d i (i + 1)).hom zH.1.1 = 0 := zH.1.2
        have hgH : gX i zH.1.1 = sY (i + n) (f_to_BY i zH.1) := by
          simp only [gX, g_ZX, LinearMap.comp_apply, LinearMap.add_apply,
            Submodule.projectionOnto_apply_left (hCX i) zH.1,
            Submodule.projectionOnto_apply_left (hHX i).symm zH]
          have hpB0 : (BSub X i).projectionOnto (HX i) (hHX i) zH.1 = 0 :=
            Submodule.projectionOnto_apply_right (hHX i) zH
          rw [hpB0]
          simp only [map_zero, zero_add]
          rfl
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, hzH0, map_zero, smul_zero, add_zero, hgH]
        exact hsY (i + n) (f_to_BY i zH.1)
      have hLC : L zC.1 = (f.1.v i (i + n) rfl).hom zC.1 := by
        have hgC0 : gX i zC.1 = 0 := by
          simp only [gX, LinearMap.comp_apply]
          have h0 : (ZSub X i).projectionOnto (CX i) (hCX i) zC.1 = 0 :=
            Submodule.projectionOnto_apply_right (hCX i) zC
          rw [h0, map_zero]
        have hgC1 : gX (i + 1) ((X.d i (i + 1)).hom zC.1) =
            castX Y (by omega : (i + 1 - 1) + n = i + 1 + n - 1)
              (gB_succ (i + 1 - 1) (bCast (i + 1) (dCX i zC))) := by
          have h1 : (ZSub X (i + 1)).projectionOnto (CX (i + 1)) (hCX (i + 1)) (dCX i zC).1.1 =
              (dCX i zC).1 :=
            Submodule.projectionOnto_apply_left (hCX (i + 1)) (dCX i zC).1
          have h2 : (BSub X (i + 1)).projectionOnto (HX (i + 1)) (hHX (i + 1)) (dCX i zC).1 =
              dCX i zC :=
            Submodule.projectionOnto_apply_left (hHX (i + 1)) (dCX i zC)
          have h3 : (HX (i + 1)).projectionOnto (BSub X (i + 1)) (hHX (i + 1)).symm (dCX i zC).1 = 0 :=
            Submodule.projectionOnto_apply_right (hHX (i + 1)).symm (dCX i zC)
          change g_ZX (i + 1) ((ZSub X (i + 1)).projectionOnto (CX (i + 1)) (hCX (i + 1)) (dCX i zC).1.1) = _
          rw [h1]
          change castX Y (by omega : (i + 1 - 1) + n = i + 1 + n - 1)
                (gB_succ (i + 1 - 1) (bCast (i + 1)
                  ((BSub X (i + 1)).projectionOnto (HX (i + 1)) (hHX (i + 1)) (dCX i zC).1))) +
              sY (i + 1 + n) (f_to_BY (i + 1) ((HX (i + 1)).subtype
                ((HX (i + 1)).projectionOnto (BSub X (i + 1)) (hHX (i + 1)).symm (dCX i zC).1))) = _
          rw [h2, h3]
          simp only [map_zero, add_zero]
        have hL_c : L zC.1 = (Y.d (i + n - 1) (i + n)).hom (gX i zC.1) +
            n.negOnePow • castX Y (by omega : i + 1 + n - 1 = i + n)
              (gX (i + 1) ((X.d i (i + 1)).hom zC.1)) := rfl
        have hyd0 : (Y.d (i + n - 1) (i + n)).hom 0 = 0 := map_zero _
        rw [hL_c, hgC0, hyd0, zero_add, hgC1]
        have hcast_trans : castX Y (by omega : i + 1 + n - 1 = i + n)
            (castX Y (by omega : (i + 1 - 1) + n = i + 1 + n - 1)
              (gB_succ (i + 1 - 1) (bCast (i + 1) (dCX i zC)))) =
            castX Y (by omega : (i + 1 - 1) + n = i + n)
              (gB_succ (i + 1 - 1) (bCast (i + 1) (dCX i zC))) :=
          castX_comp _ _ _
        rw [hcast_trans, h_gen_c i (i + 1 - 1) (by omega) zC (bCast (i + 1) (dCX i zC)) rfl,
          ← mul_smul]
        have hnn : n.negOnePow * n.negOnePow = 1 := by
          rw [← Int.negOnePow_add]
          have : n + n = 2 * n := by ring
          rw [this, Int.negOnePow_two_mul]
        rw [hnn, one_smul]
      calc L z = L (zB.1.1 + zH.1.1 + zC.1) := congrArg L hz_sum.symm
        _ = L zB.1.1 + L zH.1.1 + L zC.1 := by rw [map_add, map_add]
        _ = (f.1.v i (i + n) rfl).hom zB.1.1 + (f.1.v i (i + n) rfl).hom zH.1.1 +
              (f.1.v i (i + n) rfl).hom zC.1 := congrArg₂ (· + ·) (congrArg₂ (· + ·) hLB hLH) hLC
        _ = (f.1.v i (i + n) rfl).hom (zB.1.1 + zH.1.1 + zC.1) := by rw [← map_add, ← map_add]
        _ = (f.1.v i (i + n) rfl).hom z := congrArg (f.1.v i (i + n) rfl).hom hz_sum
    exact hLR x

noncomputable def homCongr {A₁ A₂ B₁ B₂ : Type u} [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup B₁] [AddCommGroup B₂] [Module k A₁] [Module k A₂] [Module k B₁] [Module k B₂]
    (e₁ : A₁ ≃ₗ[k] A₂) (e₂ : B₁ ≃ₗ[k] B₂) :
    (A₁ →ₗ[k] B₁) ≃ₗ[k] (A₂ →ₗ[k] B₂) where
  toFun f := e₂.toLinearMap.comp (f.comp e₁.symm.toLinearMap)
  map_add' f₁ f₂ := by ext x; simp
  map_smul' c f := by ext x; simp
  invFun g := e₂.symm.toLinearMap.comp (g.comp e₁.toLinearMap)
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp

end Helpers

end OMA.S_mo_405665.Sol

open CategoryTheory CochainComplex.HomComplex OMA.S_mo_405665 OMA.S_mo_405665.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_405665.main := by
  intro k _ X Y n
  let e1 := homologyEquivQuot (linearHomComplex X Y) n
  let e2 := LinearEquiv.ofBijective (phiMap X Y n) ⟨phiMap_inj X Y n, phiMap_surj X Y n⟩
  let e3 : (∀ i : ℤ, (ZSub X i ⧸ BSub X i) →ₗ[k] (ZSub Y (i + n) ⧸ BSub Y (i + n))) ≃ₗ[k]
      (∀ i : ℤ, X.homology i →ₗ[k] Y.homology (i + n)) :=
    LinearEquiv.piCongrRight fun i =>
      homCongr (homologyEquivQuot X i).symm (homologyEquivQuot Y (i + n)).symm
  exact ⟨(e1.trans e2).trans e3⟩
