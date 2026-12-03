import OMAStatements.S_mo_143277

open CategoryTheory CategoryTheory.Limits OMA.S_mo_143277

namespace OMA.P_mo_143277

private def W : MorphismProperty AddCommGrpCat.{0} := fun {_ _} f =>
  Function.Injective f.hom ∧ f.hom.range.FiniteIndex

private lemma index_nsmul_mem {G : Type} [AddCommGroup G] (H : AddSubgroup G) [H.FiniteIndex]
    (x : G) : H.index • x ∈ H := by
  have := AddSubgroup.finite_quotient_of_finiteIndex (H := H)
  let q : G ⧸ H := QuotientAddGroup.mk x
  obtain ⟨k, hk⟩ := addOrderOf_dvd_natCard q
  have h0 : H.index • q = 0 := by
    change Nat.card (G ⧸ H) • q = 0
    rw [hk, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h0
  exact h0

private lemma w_id (X : AddCommGrpCat.{0}) : W (𝟙 X) :=
  ⟨fun _ _ h => h, by
    change (AddMonoidHom.id X).range.FiniteIndex
    rw [AddMonoidHom.range_eq_top.mpr Function.surjective_id]
    infer_instance⟩

private lemma w_hasRightCalculusOfFractions : W.HasRightCalculusOfFractions where
  id_mem := w_id
  comp_mem f g hf hg := ⟨hg.1.comp hf.1, by
    have hr : (f ≫ g).hom.range = f.hom.range.map g.hom := by
      ext z; simp [AddSubgroup.mem_map, AddMonoidHom.mem_range]
    have him := AddSubgroup.index_map_of_injective (H := f.hom.range) hg.1
    refine ⟨?_⟩
    rw [hr, him]
    exact mul_ne_zero hf.2.index_ne_zero hg.2.index_ne_zero⟩
  exists_rightFraction X Y φ := by
    let diff : (X × Y) →+ _ :=
      { toFun := fun p => φ.f.hom p.1 - φ.s.hom p.2
        map_zero' := by simp
        map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }
    let P : AddCommGrpCat.{0} := AddCommGrpCat.of diff.ker
    let ps : P ⟶ X := AddCommGrpCat.ofHom { toFun := fun p => p.1.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
    let pf : P ⟶ Y := AddCommGrpCat.ofHom { toFun := fun p => p.1.2, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hker : ∀ p : P, φ.f.hom p.1.1 = φ.s.hom p.1.2 := fun p =>
      sub_eq_zero.mp (AddMonoidHom.mem_ker.mp p.2)
    have hps_inj : Function.Injective ps.hom := fun p₁ p₂ h => Subtype.ext <| Prod.ext h <|
      φ.hs.1 ((hker p₁).symm.trans ((congrArg φ.f.hom h).trans (hker p₂)))
    have hps_fin : ps.hom.range.FiniteIndex := by
      have := φ.hs.2
      have := AddSubgroup.finite_quotient_of_finiteIndex (H := φ.s.hom.range)
      have hsub : φ.s.hom.range.comap φ.f.hom ≤ ps.hom.range := fun x ⟨y, hy⟩ =>
        ⟨⟨(x, y), AddMonoidHom.mem_ker.mpr (sub_eq_zero.mpr hy.symm)⟩, rfl⟩
      have hinj : Function.Injective (QuotientAddGroup.map (φ.s.hom.range.comap φ.f.hom)
          φ.s.hom.range φ.f.hom (fun _ hx => hx)) := by
        intro q₁ q₂ hq
        induction q₁ using QuotientAddGroup.induction_on with | _ x₁ =>
        induction q₂ using QuotientAddGroup.induction_on with | _ x₂ =>
        simp only [QuotientAddGroup.map_mk, QuotientAddGroup.eq, AddSubgroup.mem_comap] at hq ⊢
        simpa only [map_add, map_neg] using hq
      have : Finite (X ⧸ (φ.s.hom.range.comap φ.f.hom)) := Finite.of_injective _ hinj
      have : (φ.s.hom.range.comap φ.f.hom).FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
      exact AddSubgroup.finiteIndex_of_le hsub
    exact ⟨⟨ps, ⟨hps_inj, hps_fin⟩, pf⟩, by ext p; exact hker p⟩
  ext X _ _ _ _ s hs eq :=
    ⟨X, 𝟙 X, w_id X, by ext x; exact hs.1 (congrArg (fun g : X ⟶ _ => g.hom x) eq)⟩

private lemma ab_isRegularCategory : IsRegularCategory AddCommGrpCat.{0} where
  hasFiniteLimits := inferInstance
  hasCoequalizer_kernelPair _ := inferInstance
  regularEpi_pullback_stable _ _ _ := IsRegularEpiCategory.regularEpiOfEpi _

private abbrev QAb : AddCommGrpCat.{0} := AddCommGrpCat.of ℚ
private abbrev ZQAb : AddCommGrpCat.{0} := AddCommGrpCat.of (ℤ × ℚ)

private lemma w_on_Q_bijective {A : AddCommGrpCat.{0}} (s : A ⟶ QAb) (hs : W s) :
    Function.Bijective s.hom := by
  refine ⟨hs.1, fun x => ?_⟩
  have := hs.2
  let m := s.hom.range.index
  have hmem := index_nsmul_mem s.hom.range (x / (m : ℚ))
  have hm_eq : m • (x / (m : ℚ)) = x := by
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hs.2.index_ne_zero)]
  rwa [hm_eq] at hmem

private noncomputable def isoOfWToQ {A : AddCommGrpCat.{0}} (s : A ⟶ QAb) (hs : W s) : QAb ⟶ A :=
  AddCommGrpCat.ofHom (AddEquiv.ofBijective s.hom (w_on_Q_bijective s hs)).symm.toAddMonoidHom

private lemma isoOfWToQ_comp {A : AddCommGrpCat.{0}} (s : A ⟶ QAb) (hs : W s) :
    isoOfWToQ s hs ≫ s = 𝟙 QAb := by
  ext x; exact (AddEquiv.ofBijective s.hom (w_on_Q_bijective s hs)).right_inv x

private noncomputable def p₁ : ZQAb ⟶ QAb :=
  AddCommGrpCat.ofHom { toFun := fun p => p.2 + (p.1 : ℚ), map_zero' := by simp, map_add' := fun a b => by simp; ring }

private noncomputable def p₂ : ZQAb ⟶ QAb :=
  AddCommGrpCat.ofHom { toFun := fun p => p.2, map_zero' := rfl, map_add' := fun _ _ => rfl }

private def q : QAb ⟶ AddCommGrpCat.of (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :=
  AddCommGrpCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))

private lemma p_cond : p₁ ≫ q = p₂ ≫ q := by
  ext ⟨n, x⟩
  change QuotientAddGroup.mk (x + (n : ℚ)) = QuotientAddGroup.mk x
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  exact ⟨-n, by simp [zsmul_eq_mul]⟩

private lemma zq_joint_mono {A : AddCommGrpCat.{0}} (h₁ h₂ : A ⟶ ZQAb)
    (e₁ : h₁ ≫ p₁ = h₂ ≫ p₁) (e₂ : h₁ ≫ p₂ = h₂ ≫ p₂) : h₁ = h₂ := by
  ext a
  · have h2 : (h₁.hom a).2 = (h₂.hom a).2 := congrArg (fun g : A ⟶ QAb => g.hom a) e₂
    have h1 : (h₁.hom a).2 + ((h₁.hom a).1 : ℚ) = (h₂.hom a).2 + ((h₂.hom a).1 : ℚ) :=
      congrArg (fun g : A ⟶ QAb => g.hom a) e₁
    rw [h2] at h1
    exact Int.cast_injective (add_left_cancel h1)
  · exact congrArg (fun g : A ⟶ QAb => g.hom a) e₂

private noncomputable def zq_lift {A : AddCommGrpCat.{0}} (f₁ f₂ : A ⟶ QAb)
    (hf : f₁ ≫ q = f₂ ≫ q) : { h : A ⟶ ZQAb // h ≫ p₁ = f₁ ∧ h ≫ p₂ = f₂ } := by
  have hmem : ∀ a : A, ∃ n : ℤ, (n : ℚ) = f₁.hom a - f₂.hom a := fun a => by
    have ha : QuotientAddGroup.mk (f₁.hom a) = QuotientAddGroup.mk (f₂.hom a) :=
      congrArg (fun g : A ⟶ _ => g.hom a) hf
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at ha
    obtain ⟨n, hn⟩ := ha
    rw [zsmul_eq_mul, mul_one] at hn
    exact ⟨-n, by rw [Int.cast_neg, hn]; ring⟩
  choose n hn using hmem
  refine ⟨AddCommGrpCat.ofHom
    { toFun := fun a => (n a, f₂.hom a)
      map_zero' := Prod.ext
        (Int.cast_injective (α := ℚ) (by
          change ((n 0 : ℤ) : ℚ) = ((0 : ℤ) : ℚ)
          rw [hn 0, map_zero, map_zero, sub_self, Int.cast_zero]))
        (map_zero f₂.hom)
      map_add' := fun a b => Prod.ext
        (Int.cast_injective (α := ℚ) (by
          change ((n (a + b) : ℤ) : ℚ) = ((n a + n b : ℤ) : ℚ)
          rw [hn, Int.cast_add, hn, hn, map_add, map_add]
          ring))
        (map_add f₂.hom a b) },
    ?_, ?_⟩
  · ext a; change f₂.hom a + (n a : ℚ) = f₁.hom a; linarith [hn a]
  · ext a; rfl

private lemma loc_pullback_exists_unique (L : AddCommGrpCat.{0} ⥤ W.Localization)
    [L.IsLocalization W] [W.HasRightCalculusOfFractions]
    {Z0 : AddCommGrpCat.{0}} (a b : L.obj Z0 ⟶ L.obj QAb) (hab : a ≫ L.map q = b ≫ L.map q) :
    ∃! l : L.obj Z0 ⟶ L.obj ZQAb, l ≫ L.map p₁ = a ∧ l ≫ L.map p₂ = b := by
  obtain ⟨φ₁, rfl⟩ := Localization.exists_rightFraction L W a
  obtain ⟨φ₂, rfl⟩ := Localization.exists_rightFraction L W b
  obtain ⟨ψ, hψ⟩ := MorphismProperty.HasRightCalculusOfFractions.exists_rightFraction ⟨φ₁.s, φ₂.s, φ₂.hs⟩
  change ψ.s ≫ φ₁.s = ψ.f ≫ φ₂.s at hψ
  let t := ψ.s ≫ φ₁.s
  have ht : W t := W.comp_mem _ _ ψ.hs φ₁.hs
  have := Localization.inverts L W t ht
  have ha' : L.map t ≫ φ₁.map L (Localization.inverts L W) = L.map (ψ.s ≫ φ₁.f) := by
    dsimp [t]; rw [L.map_comp, Category.assoc, φ₁.map_s_comp_map, L.map_comp]
  have hb' : L.map t ≫ φ₂.map L (Localization.inverts L W) = L.map (ψ.f ≫ φ₂.f) := by
    dsimp [t]; rw [hψ, L.map_comp, Category.assoc, φ₂.map_s_comp_map, L.map_comp]
  have hfq : L.map ((ψ.s ≫ φ₁.f) ≫ q) = L.map ((ψ.f ≫ φ₂.f) ≫ q) := by
    have h := congrArg (fun g => L.map t ≫ g) hab
    rw [← Category.assoc, ha', ← Category.assoc, hb', ← L.map_comp, ← L.map_comp] at h
    exact h
  obtain ⟨V, v, hv, hvf⟩ := (MorphismProperty.map_eq_iff_precomp L W _ _).mp hfq
  obtain ⟨h, hh₁, hh₂⟩ := zq_lift (v ≫ ψ.s ≫ φ₁.f) (v ≫ ψ.f ≫ φ₂.f) (by simpa [Category.assoc] using hvf)
  let χ : W.RightFraction Z0 ZQAb := ⟨v ≫ t, W.comp_mem _ _ hv ht, h⟩
  have hl_ex₁ : χ.map L (Localization.inverts L W) ≫ L.map p₁ = φ₁.map L (Localization.inverts L W) := by
    have := Localization.inverts L W (v ≫ t) (W.comp_mem _ _ hv ht)
    rw [← cancel_epi (L.map (v ≫ t)), ← Category.assoc, χ.map_s_comp_map, ← L.map_comp, hh₁,
      L.map_comp v (ψ.s ≫ φ₁.f), ← ha', ← Category.assoc, ← L.map_comp]
  have hl_ex₂ : χ.map L (Localization.inverts L W) ≫ L.map p₂ = φ₂.map L (Localization.inverts L W) := by
    have := Localization.inverts L W (v ≫ t) (W.comp_mem _ _ hv ht)
    rw [← cancel_epi (L.map (v ≫ t)), ← Category.assoc, χ.map_s_comp_map, ← L.map_comp, hh₂,
      L.map_comp v (ψ.f ≫ φ₂.f), ← hb', ← Category.assoc, ← L.map_comp]
  refine ⟨χ.map L (Localization.inverts L W), ⟨hl_ex₁, hl_ex₂⟩, ?_⟩
  · intro l' ⟨hl₁, hl₂⟩
    obtain ⟨χ', rfl⟩ := Localization.exists_rightFraction L W l'
    obtain ⟨ξ, hξ⟩ := MorphismProperty.HasRightCalculusOfFractions.exists_rightFraction ⟨χ'.s, χ.s, χ.hs⟩
    change ξ.s ≫ χ'.s = ξ.f ≫ χ.s at hξ
    let u := ξ.s ≫ χ'.s
    have hu : W u := W.comp_mem _ _ ξ.hs χ'.hs
    have := Localization.inverts L W u hu
    have hl'u : L.map u ≫ χ'.map L (Localization.inverts L W) = L.map (ξ.s ≫ χ'.f) := by
      dsimp [u]; rw [L.map_comp, Category.assoc, χ'.map_s_comp_map, L.map_comp]
    have hlu : L.map u ≫ χ.map L (Localization.inverts L W) = L.map (ξ.f ≫ χ.f) := by
      dsimp [u]; rw [hξ, L.map_comp, Category.assoc, χ.map_s_comp_map, L.map_comp]
    have hp₁ : L.map ((ξ.s ≫ χ'.f) ≫ p₁) = L.map ((ξ.f ≫ χ.f) ≫ p₁) := by
      rw [L.map_comp, ← hl'u, Category.assoc, hl₁, ← hl_ex₁, ← Category.assoc, hlu, ← L.map_comp]
    have hp₂ : L.map ((ξ.s ≫ χ'.f) ≫ p₂) = L.map ((ξ.f ≫ χ.f) ≫ p₂) := by
      rw [L.map_comp, ← hl'u, Category.assoc, hl₂, ← hl_ex₂, ← Category.assoc, hlu, ← L.map_comp]
    obtain ⟨U₁, w₁, hw₁, heq₁⟩ := (MorphismProperty.map_eq_iff_precomp L W _ _).mp hp₁
    obtain ⟨U₂, w₂, hw₂, heq₂⟩ := (MorphismProperty.map_eq_iff_precomp L W _ _).mp hp₂
    obtain ⟨η, hη⟩ := MorphismProperty.HasRightCalculusOfFractions.exists_rightFraction ⟨w₁, w₂, hw₂⟩
    change η.s ≫ w₁ = η.f ≫ w₂ at hη
    let w := η.s ≫ w₁
    have hw : W w := W.comp_mem _ _ η.hs hw₁
    have := Localization.inverts L W w hw
    have hw_eq : w ≫ ξ.s ≫ χ'.f = w ≫ ξ.f ≫ χ.f := by
      apply zq_joint_mono
      · simpa [w, Category.assoc] using congrArg (fun g => η.s ≫ g) heq₁
      · have hη_eq₁ : w ≫ (ξ.s ≫ χ'.f) ≫ p₂ = (η.f ≫ w₂) ≫ (ξ.s ≫ χ'.f) ≫ p₂ := by
          dsimp [w]; rw [← Category.assoc, hη, Category.assoc]
        have hη_eq₂ : w ≫ (ξ.f ≫ χ.f) ≫ p₂ = (η.f ≫ w₂) ≫ (ξ.f ≫ χ.f) ≫ p₂ := by
          dsimp [w]; rw [← Category.assoc, hη, Category.assoc]
        simpa [Category.assoc] using hη_eq₁.trans ((congrArg (fun g => η.f ≫ g) heq₂).trans hη_eq₂.symm)
    rw [← cancel_epi (L.map u), hl'u, hlu, ← cancel_epi (L.map w), ← L.map_comp, ← L.map_comp, hw_eq]

private lemma comp_isoOfWToQ {A : AddCommGrpCat.{0}} (s : A ⟶ QAb) (hs : W s) :
    s ≫ isoOfWToQ s hs = 𝟙 A := by
  ext x; exact (AddEquiv.ofBijective s.hom (w_on_Q_bijective s hs)).left_inv x

private lemma p_cond_loc :
    W.Q.map p₁ ≫ W.Q.map q = W.Q.map p₂ ≫ W.Q.map q := by
  rw [← W.Q.map_comp, ← W.Q.map_comp, p_cond]

private noncomputable def kernelPair_isLimit_in_loc :
    IsLimit (PullbackCone.mk (W.Q.map p₁) (W.Q.map p₂) p_cond_loc) := by
  haveI : W.HasRightCalculusOfFractions := w_hasRightCalculusOfFractions
  haveI : W.Q.IsLocalization W := inferInstance
  refine PullbackCone.IsLimit.mk _ (fun s => ?_) ?_ ?_ ?_
  · exact (W.Q.objObjPreimageIso s.pt).inv ≫
      (loc_pullback_exists_unique W.Q
        ((W.Q.objObjPreimageIso s.pt).hom ≫ s.fst)
        ((W.Q.objObjPreimageIso s.pt).hom ≫ s.snd)
        (by simpa [Category.assoc] using congrArg (fun g => (W.Q.objObjPreimageIso s.pt).hom ≫ g) s.condition)).choose
  · intro s
    have hs := (loc_pullback_exists_unique W.Q
      ((W.Q.objObjPreimageIso s.pt).hom ≫ s.fst)
      ((W.Q.objObjPreimageIso s.pt).hom ≫ s.snd)
      (by simpa [Category.assoc] using congrArg (fun g => (W.Q.objObjPreimageIso s.pt).hom ≫ g) s.condition)).choose_spec.1.1
    rw [Category.assoc, hs, Iso.inv_hom_id_assoc]
  · intro s
    have hs := (loc_pullback_exists_unique W.Q
      ((W.Q.objObjPreimageIso s.pt).hom ≫ s.fst)
      ((W.Q.objObjPreimageIso s.pt).hom ≫ s.snd)
      (by simpa [Category.assoc] using congrArg (fun g => (W.Q.objObjPreimageIso s.pt).hom ≫ g) s.condition)).choose_spec.1.2
    rw [Category.assoc, hs, Iso.inv_hom_id_assoc]
  · intro s m hm₁ hm₂
    have huniq := (loc_pullback_exists_unique W.Q
      ((W.Q.objObjPreimageIso s.pt).hom ≫ s.fst)
      ((W.Q.objObjPreimageIso s.pt).hom ≫ s.snd)
      (by simpa [Category.assoc] using congrArg (fun g => (W.Q.objObjPreimageIso s.pt).hom ≫ g) s.condition)).choose_spec.2
      ((W.Q.objObjPreimageIso s.pt).hom ≫ m)
      ⟨by rw [Category.assoc, hm₁], by rw [Category.assoc, hm₂]⟩
    rw [← huniq, Iso.inv_hom_id_assoc]

private lemma no_coequalizer_in_loc :
    HasCoequalizer (W.Q.map p₁) (W.Q.map p₂) → False := by
  intro hcoeq
  have : W.HasRightCalculusOfFractions := w_hasRightCalculusOfFractions
  have : W.Q.IsLocalization W := inferInstance
  let C0 := coequalizer (W.Q.map p₁) (W.Q.map p₂)
  let Y := W.Q.objPreimage C0
  let eY : W.Q.obj Y ≅ C0 := W.Q.objObjPreimageIso C0
  let c₀ : W.Q.obj QAb ⟶ W.Q.obj Y := coequalizer.π (W.Q.map p₁) (W.Q.map p₂) ≫ eY.inv
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction W.Q W c₀
  let f₀ : QAb ⟶ Y := isoOfWToQ φ.s φ.hs ≫ φ.f
  have hc₀ : c₀ = W.Q.map f₀ := by
    have := Localization.inverts W.Q W φ.s φ.hs
    rw [← cancel_epi (W.Q.map φ.s), hφ, φ.map_s_comp_map, ← W.Q.map_comp]
    congr 1
    dsimp [f₀]
    rw [← Category.assoc, comp_isoOfWToQ, Category.id_comp]
  have hfp : W.Q.map (p₁ ≫ f₀) = W.Q.map (p₂ ≫ f₀) := by
    rw [W.Q.map_comp p₁ f₀, W.Q.map_comp p₂ f₀, ← hc₀]
    dsimp [c₀]
    rw [← Category.assoc, ← Category.assoc, coequalizer.condition]
  obtain ⟨V, v, hv, hvf⟩ := (MorphismProperty.map_eq_iff_precomp W.Q W _ _).mp hfp
  let m : ℕ := v.hom.range.index
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hv.2.index_ne_zero
  have hm_mem : m • ((1 : ℤ), (0 : ℚ)) ∈ v.hom.range := by
    have := hv.2
    exact index_nsmul_mem v.hom.range ((1 : ℤ), (0 : ℚ))
  obtain ⟨u, hu⟩ := hm_mem
  have hfu : f₀.hom (m : ℚ) = 0 := by
    have hev := congrArg (fun g : V ⟶ Y => g.hom u) hvf
    have hu_eq : v.hom u = ((m : ℤ), (0 : ℚ)) := by
      simpa [Prod.smul_mk, nsmul_eq_mul, mul_one] using hu
    change f₀.hom (p₁.hom (v.hom u)) = f₀.hom (p₂.hom (v.hom u)) at hev
    rw [hu_eq] at hev
    change f₀.hom (0 + ((m : ℤ) : ℚ)) = f₀.hom 0 at hev
    simpa [map_zero] using hev
  let H : AddSubgroup ℚ := AddSubgroup.zmultiples ((2 * m : ℤ) : ℚ)
  let Q2m := AddCommGrpCat.of (ℚ ⧸ H)
  let g₀ : QAb ⟶ Q2m := AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  let ι : ZQAb ⟶ ZQAb := AddCommGrpCat.ofHom
    { toFun := fun p => ((2 * m : ℤ) * p.1, p.2)
      map_zero' := Prod.ext (by simp) rfl
      map_add' := fun a b => Prod.ext (by simp [mul_add]) rfl }
  have hι : W ι := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      change ((2 * m : ℤ) * a.1, a.2) = ((2 * m : ℤ) * b.1, b.2) at hab
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      dsimp at h1 h2
      have h2m : (2 * (m : ℤ)) ≠ 0 := by omega
      exact Prod.ext (mul_left_cancel₀ h2m h1) h2
    · have hsurj : Function.Surjective (fun k : Fin (2 * m) =>
          QuotientAddGroup.mk (s := ι.hom.range) ((k.1 : ℤ), (0 : ℚ))) := by
        intro q
        obtain ⟨⟨n, x⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
        have h2m_pos : (0 : ℤ) < (2 * m : ℤ) := by omega
        let r : ℤ := n % (2 * m : ℤ)
        have hr0 : 0 ≤ r := Int.emod_nonneg n (ne_of_gt h2m_pos)
        have hrlt : r < (2 * m : ℤ) := Int.emod_lt_of_pos n h2m_pos
        refine ⟨⟨r.toNat, by omega⟩, ?_⟩
        rw [QuotientAddGroup.eq, AddSubgroup.mem_mk]
        refine ⟨(n / (2 * m : ℤ), x), ?_⟩
        simp only [ι, AddCommGrpCat.hom_ofHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Prod.neg_mk, Prod.mk_add_mk]
        apply Prod.ext
        · dsimp
          rw [Int.toNat_of_nonneg hr0]
          dsimp [r]
          rw [Int.emod_def]
          ring
        · dsimp; ring
      have : Finite (↑ZQAb ⧸ ι.hom.range) := Finite.of_surjective _ hsurj
      exact AddSubgroup.finiteIndex_of_finite_quotient
  have hg₀_eq : W.Q.map p₁ ≫ W.Q.map g₀ = W.Q.map p₂ ≫ W.Q.map g₀ := by
    have := Localization.inverts W.Q W ι hι
    rw [← cancel_epi (W.Q.map ι), ← Category.assoc, ← Category.assoc,
      ← W.Q.map_comp, ← W.Q.map_comp, ← W.Q.map_comp, ← W.Q.map_comp]
    congr 1
    ext ⟨n, x⟩
    change QuotientAddGroup.mk (x + (((2 * m : ℤ) * n : ℤ) : ℚ)) = QuotientAddGroup.mk x
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-n, ?_⟩
    simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_neg]
    ring
  let h : W.Q.obj Y ⟶ W.Q.obj Q2m := eY.hom ≫ coequalizer.desc (W.Q.map g₀) hg₀_eq
  have hfh : W.Q.map f₀ ≫ h = W.Q.map g₀ := by
    rw [← hc₀]
    dsimp [c₀, h]
    rw [Category.assoc, Iso.inv_hom_id_assoc, coequalizer.π_desc]
  obtain ⟨χ, hχ⟩ := Localization.exists_rightFraction W.Q W h
  obtain ⟨ξ, hξ⟩ := w_hasRightCalculusOfFractions.exists_rightFraction ⟨f₀, χ.s, χ.hs⟩
  have hq_eq : W.Q.map (ξ.s ≫ g₀) = W.Q.map (ξ.f ≫ χ.f) := by
    rw [W.Q.map_comp, ← hfh, ← Category.assoc, ← W.Q.map_comp, hξ, W.Q.map_comp, Category.assoc,
      hχ, χ.map_s_comp_map, W.Q.map_comp]
  obtain ⟨T, t, ht, hteq⟩ := (MorphismProperty.map_eq_iff_precomp W.Q W _ _).mp hq_eq
  obtain ⟨a₀, ha₀⟩ := (w_on_Q_bijective (t ≫ ξ.s) (W.comp_mem _ _ ht ξ.hs)).2 (m : ℚ)
  have hχs0 : χ.s.hom ((t ≫ ξ.f).hom a₀) = 0 := by
    change (t ≫ ξ.f ≫ χ.s).hom a₀ = 0
    rw [← hξ, ← Category.assoc]
    change f₀.hom ((t ≫ ξ.s).hom a₀) = 0
    rw [ha₀, hfu]
  have htf0 : (t ≫ ξ.f).hom a₀ = 0 := χ.hs.1 (by simpa [map_zero] using hχs0)
  have hg₀m : g₀.hom (m : ℚ) = 0 := by
    rw [← ha₀]
    change (t ≫ ξ.s ≫ g₀).hom a₀ = 0
    rw [hteq]
    change χ.f.hom ((t ≫ ξ.f).hom a₀) = 0
    rw [htf0, map_zero]
  change QuotientAddGroup.mk (s := H) (m : ℚ) = 0 at hg₀m
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hg₀m
  obtain ⟨k, hk⟩ := hg₀m
  rw [zsmul_eq_mul] at hk
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  have hk2 : (k : ℚ) * 2 = 1 := by
    apply mul_right_cancel₀ hm0
    push_cast at hk
    linarith
  have hk2z : k * 2 = 1 := Int.cast_injective (α := ℚ) (by push_cast; exact hk2)
  omega

end OMA.P_mo_143277

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143277.main) := by
  intro hmain
  let hreg := hmain AddCommGrpCat.{0} OMA.P_mo_143277.W.Localization
    OMA.P_mo_143277.W OMA.P_mo_143277.W.Q
    OMA.P_mo_143277.ab_isRegularCategory
    OMA.P_mo_143277.w_hasRightCalculusOfFractions
    inferInstance
  have := hreg.hasFiniteLimits
  let qLoc := OMA.P_mo_143277.W.Q.map OMA.P_mo_143277.q
  have hcoeq := hreg.hasCoequalizer_kernelPair qLoc
  let iso : OMA.P_mo_143277.W.Q.obj OMA.P_mo_143277.ZQAb ≅ pullback qLoc qLoc :=
    IsLimit.conePointUniqueUpToIso OMA.P_mo_143277.kernelPair_isLimit_in_loc (pullback.isLimit qLoc qLoc)
  have hfst : iso.hom ≫ pullback.fst qLoc qLoc = OMA.P_mo_143277.W.Q.map OMA.P_mo_143277.p₁ :=
    IsLimit.conePointUniqueUpToIso_hom_comp OMA.P_mo_143277.kernelPair_isLimit_in_loc (pullback.isLimit qLoc qLoc) .left
  have hsnd : iso.hom ≫ pullback.snd qLoc qLoc = OMA.P_mo_143277.W.Q.map OMA.P_mo_143277.p₂ :=
    IsLimit.conePointUniqueUpToIso_hom_comp OMA.P_mo_143277.kernelPair_isLimit_in_loc (pullback.isLimit qLoc qLoc) .right
  have hcoeq' : HasCoequalizer (OMA.P_mo_143277.W.Q.map OMA.P_mo_143277.p₁)
      (OMA.P_mo_143277.W.Q.map OMA.P_mo_143277.p₂) := by
    refine HasColimit.mk ⟨Cofork.ofπ (coequalizer.π (pullback.fst qLoc qLoc) (pullback.snd qLoc qLoc)) ?_, ?_⟩
    · rw [← hfst, ← hsnd, Category.assoc, Category.assoc, coequalizer.condition]
    · have hdesc (s : Cofork (OMA.P_mo_143277.W.Q.map OMA.P_mo_143277.p₁)
          (OMA.P_mo_143277.W.Q.map OMA.P_mo_143277.p₂)) :
          pullback.fst qLoc qLoc ≫ s.π = pullback.snd qLoc qLoc ≫ s.π := by
        rw [← cancel_epi iso.hom, ← Category.assoc, ← Category.assoc, hfst, hsnd, s.condition]
      refine Cofork.IsColimit.mk _ (fun s => coequalizer.desc s.π (hdesc s)) ?_ ?_
      · intro s; exact coequalizer.π_desc _ _
      · intro s m hm
        change coequalizer.π (pullback.fst qLoc qLoc) (pullback.snd qLoc qLoc) ≫ m = s.π at hm
        exact coequalizer.hom_ext (f := pullback.fst qLoc qLoc) (g := pullback.snd qLoc qLoc)
          (k := m) (l := coequalizer.desc s.π (hdesc s)) (by rw [coequalizer.π_desc, hm])
  exact OMA.P_mo_143277.no_coequalizer_in_loc hcoeq'
