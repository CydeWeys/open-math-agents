import OMAStatements.S_mo_356603

section Helpers

universe u

private def FourPt : Type u := ULift.{u} (Fin 4)

private def p0 : FourPt.{u} := ULift.up 0
private def p1 : FourPt.{u} := ULift.up 1
private def p2 : FourPt.{u} := ULift.up 2
private def p3 : FourPt.{u} := ULift.up 3

private def fourPtOpen (U : Set (FourPt.{u})) : Prop :=
  (p1 ∈ U → p0 ∈ U ∧ p2 ∈ U) ∧ (p3 ∈ U → p0 ∈ U ∧ p2 ∈ U)

private instance instFourPtTop : TopologicalSpace (FourPt.{u}) where
  IsOpen := fourPtOpen
  isOpen_univ := ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩
  isOpen_inter _s _t hs ht :=
    ⟨fun ⟨h1s, h1t⟩ => ⟨⟨(hs.1 h1s).1, (ht.1 h1t).1⟩, ⟨(hs.1 h1s).2, (ht.1 h1t).2⟩⟩,
     fun ⟨h3s, h3t⟩ => ⟨⟨(hs.2 h3s).1, (ht.2 h3t).1⟩, ⟨(hs.2 h3s).2, (ht.2 h3t).2⟩⟩⟩
  isOpen_sUnion _S hS :=
    ⟨fun ⟨t, htS, h1t⟩ => ⟨⟨t, htS, ((hS t htS).1 h1t).1⟩, ⟨t, htS, ((hS t htS).1 h1t).2⟩⟩,
     fun ⟨t, htS, h3t⟩ => ⟨⟨t, htS, ((hS t htS).2 h3t).1⟩, ⟨t, htS, ((hS t htS).2 h3t).2⟩⟩⟩

private lemma p_ne_01 : (p0 : FourPt.{u}) ≠ p1 := by intro h; cases h
private lemma p_ne_02 : (p0 : FourPt.{u}) ≠ p2 := by intro h; cases h
private lemma p_ne_03 : (p0 : FourPt.{u}) ≠ p3 := by intro h; cases h
private lemma p_ne_12 : (p1 : FourPt.{u}) ≠ p2 := by intro h; cases h
private lemma p_ne_13 : (p1 : FourPt.{u}) ≠ p3 := by intro h; cases h
private lemma p_ne_23 : (p2 : FourPt.{u}) ≠ p3 := by intro h; cases h

private lemma isOpen_p0 : IsOpen ({p0} : Set (FourPt.{u})) :=
  ⟨fun h => False.elim (p_ne_01 h.symm), fun h => False.elim (p_ne_03 h.symm)⟩

private lemma isOpen_p2 : IsOpen ({p2} : Set (FourPt.{u})) :=
  ⟨fun h => False.elim (p_ne_12 h), fun h => False.elim (p_ne_23 h.symm)⟩

private lemma isOpen_012 : IsOpen ({p0, p1, p2} : Set (FourPt.{u})) :=
  ⟨fun _ => ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩,
   fun h => by
     rcases h with h | h | h
     · exact False.elim (p_ne_03 h.symm)
     · exact False.elim (p_ne_13 h.symm)
     · exact False.elim (p_ne_23 h.symm)⟩

private lemma isOpen_023 : IsOpen ({p0, p2, p3} : Set (FourPt.{u})) :=
  ⟨fun h => by
     rcases h with h | h | h
     · exact False.elim (p_ne_01 h.symm)
     · exact False.elim (p_ne_12 h)
     · exact False.elim (p_ne_13 h),
   fun _ => ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩⟩

private lemma fourPt_cases (y : FourPt.{u}) : y = p0 ∨ y = p1 ∨ y = p2 ∨ y = p3 := by
  rcases y with ⟨y⟩
  fin_cases y
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma isClosed_p1 : IsClosed ({p1} : Set (FourPt.{u})) := by
  rw [← isOpen_compl_iff]
  have heq : ({p1} : Set (FourPt.{u}))ᶜ = {p0, p2, p3} := by
    ext y
    rcases fourPt_cases y with rfl | rfl | rfl | rfl <;>
      simp [p_ne_01, p_ne_01.symm, p_ne_12, p_ne_12.symm, p_ne_13, p_ne_13.symm]
  rw [heq]
  exact isOpen_023

private lemma isClosed_p3 : IsClosed ({p3} : Set (FourPt.{u})) := by
  rw [← isOpen_compl_iff]
  have heq : ({p3} : Set (FourPt.{u}))ᶜ = {p0, p1, p2} := by
    ext y
    rcases fourPt_cases y with rfl | rfl | rfl | rfl <;>
      simp [p_ne_03, p_ne_03.symm, p_ne_13, p_ne_13.symm, p_ne_23, p_ne_23.symm]
  rw [heq]
  exact isOpen_012

private lemma isClosed_013 : IsClosed ({p0, p1, p3} : Set (FourPt.{u})) := by
  rw [← isOpen_compl_iff]
  have heq : ({p0, p1, p3} : Set (FourPt.{u}))ᶜ = {p2} := by
    ext y
    rcases fourPt_cases y with rfl | rfl | rfl | rfl <;>
      simp [p_ne_02, p_ne_02.symm, p_ne_12, p_ne_12.symm, p_ne_23, p_ne_23.symm]
  rw [heq]
  exact isOpen_p2

private lemma isClosed_213 : IsClosed ({p2, p1, p3} : Set (FourPt.{u})) := by
  rw [← isOpen_compl_iff]
  have heq : ({p2, p1, p3} : Set (FourPt.{u}))ᶜ = {p0} := by
    ext y
    rcases fourPt_cases y with rfl | rfl | rfl | rfl <;>
      simp [p_ne_01, p_ne_01.symm, p_ne_02, p_ne_02.symm, p_ne_03, p_ne_03.symm]
  rw [heq]
  exact isOpen_p0

private instance instPreconnectedFourPt : PreconnectedSpace (FourPt.{u}) := by
  refine ⟨fun U V hU hV huniv hUne hVne => ?_⟩
  by_contra hUV_empty
  have hdisj : U ∩ V = ∅ := by
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    exact hUV_empty ⟨y, trivial, hy⟩
  have hp1 : p1 ∈ U ∪ V := huniv (Set.mem_univ p1)
  rcases hp1 with h1U | h1V
  · have h0U : p0 ∈ U := (hU.1 h1U).1
    have h2U : p2 ∈ U := (hU.1 h1U).2
    have h0nV : p0 ∉ V := fun h0V => by
      have : p0 ∈ U ∩ V := ⟨h0U, h0V⟩
      rw [hdisj] at this; exact this
    have h2nV : p2 ∉ V := fun h2V => by
      have : p2 ∈ U ∩ V := ⟨h2U, h2V⟩
      rw [hdisj] at this; exact this
    have h1nV : p1 ∉ V := fun h1V => h0nV (hV.1 h1V).1
    have h3nV : p3 ∉ V := fun h3V => h0nV (hV.2 h3V).1
    rcases hVne with ⟨y, _, hyV⟩
    rcases fourPt_cases y with rfl | rfl | rfl | rfl
    · exact h0nV hyV
    · exact h1nV hyV
    · exact h2nV hyV
    · exact h3nV hyV
  · have h0V : p0 ∈ V := (hV.1 h1V).1
    have h2V : p2 ∈ V := (hV.1 h1V).2
    have h0nU : p0 ∉ U := fun h0U => by
      have : p0 ∈ U ∩ V := ⟨h0U, h0V⟩
      rw [hdisj] at this; exact this
    have h2nU : p2 ∉ U := fun h2U => by
      have : p2 ∈ U ∩ V := ⟨h2U, h2V⟩
      rw [hdisj] at this; exact this
    have h1nU : p1 ∉ U := fun h1U => h0nU (hU.1 h1U).1
    have h3nU : p3 ∉ U := fun h3U => h0nU (hU.2 h3U).1
    rcases hUne with ⟨y, _, hyU⟩
    rcases fourPt_cases y with rfl | rfl | rfl | rfl
    · exact h0nU hyU
    · exact h1nU hyU
    · exact h2nU hyU
    · exact h3nU hyU

private lemma fourPt_not_contractible (y₀ : FourPt.{u}) :
    ¬ ContinuousMap.Homotopic (ContinuousMap.id (FourPt.{u}))
      (ContinuousMap.const (FourPt.{u}) y₀) := by
  rintro ⟨H⟩
  let A : Set unitInterval := {t | ∀ y : FourPt.{u}, H (t, y) = y}
  have h0A : (0 : unitInterval) ∈ A := fun y => H.apply_zero y
  have h1nA : (1 : unitInterval) ∉ A := by
    intro h1
    have hp0 := h1 p0
    have hp1 := h1 p1
    rw [H.apply_one] at hp0 hp1
    exact p_ne_01 (hp0.symm.trans hp1)
  have hA_open : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro t₀ ht₀
    let U0 : Set unitInterval := (fun t => H (t, p0)) ⁻¹' {p0}
    let U2 : Set unitInterval := (fun t => H (t, p2)) ⁻¹' {p2}
    let U1 : Set unitInterval := (fun t => H (t, p1)) ⁻¹' {p0, p1, p2}
    let U3 : Set unitInterval := (fun t => H (t, p3)) ⁻¹' {p0, p2, p3}
    have hU0 : IsOpen U0 :=
      isOpen_p0.preimage (H.continuous.comp (Continuous.prodMk_left p0))
    have hU2 : IsOpen U2 :=
      isOpen_p2.preimage (H.continuous.comp (Continuous.prodMk_left p2))
    have hU1 : IsOpen U1 :=
      isOpen_012.preimage (H.continuous.comp (Continuous.prodMk_left p1))
    have hU3 : IsOpen U3 :=
      isOpen_023.preimage (H.continuous.comp (Continuous.prodMk_left p3))
    refine ⟨U0 ∩ U2 ∩ U1 ∩ U3, ?_, ((hU0.inter hU2).inter hU1).inter hU3, ?_⟩
    · intro t ⟨⟨⟨ht0, ht2⟩, ht1⟩, ht3⟩ y
      have ht0' : H (t, p0) = p0 := ht0
      have ht2' : H (t, p2) = p2 := ht2
      have ht1' : H (t, p1) ∈ ({p0, p1, p2} : Set (FourPt.{u})) := ht1
      have ht3' : H (t, p3) ∈ ({p0, p2, p3} : Set (FourPt.{u})) := ht3
      have hf : Continuous (fun z : FourPt.{u} => H (t, z)) :=
        H.continuous.comp (Continuous.prodMk_right t)
      have hp1_eq : H (t, p1) = p1 := by
        rcases ht1' with h | h | h
        · have hpre : IsOpen ((fun z => H (t, z)) ⁻¹' {p0}) := isOpen_p0.preimage hf
          have h2 : H (t, p2) = p0 := (hpre.1 h).2
          exact False.elim (p_ne_02 (h2.symm.trans ht2'))
        · exact h
        · have hpre : IsOpen ((fun z => H (t, z)) ⁻¹' {p2}) := isOpen_p2.preimage hf
          have h0 : H (t, p0) = p2 := (hpre.1 h).1
          exact False.elim (p_ne_02 (ht0'.symm.trans h0))
      have hp3_eq : H (t, p3) = p3 := by
        rcases ht3' with h | h | h
        · have hpre : IsOpen ((fun z => H (t, z)) ⁻¹' {p0}) := isOpen_p0.preimage hf
          have h2 : H (t, p2) = p0 := (hpre.2 h).2
          exact False.elim (p_ne_02 (h2.symm.trans ht2'))
        · have hpre : IsOpen ((fun z => H (t, z)) ⁻¹' {p2}) := isOpen_p2.preimage hf
          have h0 : H (t, p0) = p2 := (hpre.2 h).1
          exact False.elim (p_ne_02 (ht0'.symm.trans h0))
        · exact h
      rcases fourPt_cases y with rfl | rfl | rfl | rfl
      · exact ht0'
      · exact hp1_eq
      · exact ht2'
      · exact hp3_eq
    · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact ht₀ p0
      · exact ht₀ p2
      · change H (t₀, p1) ∈ ({p0, p1, p2} : Set (FourPt.{u}))
        rw [ht₀ p1]; exact Or.inr (Or.inl rfl)
      · change H (t₀, p3) ∈ ({p0, p2, p3} : Set (FourPt.{u}))
        rw [ht₀ p3]; exact Or.inr (Or.inr rfl)
  have hA_closed : IsClosed A := by
    let C : Set unitInterval :=
      ((fun t => H (t, p1)) ⁻¹' {p1}) ∩
      ((fun t => H (t, p3)) ⁻¹' {p3}) ∩
      ((fun t => H (t, p0)) ⁻¹' {p0, p1, p3}) ∩
      ((fun t => H (t, p2)) ⁻¹' {p2, p1, p3})
    have hC_closed : IsClosed C := by
      refine (((isClosed_p1.preimage (H.continuous.comp (Continuous.prodMk_left p1))).inter
        (isClosed_p3.preimage (H.continuous.comp (Continuous.prodMk_left p3)))).inter
        (isClosed_013.preimage (H.continuous.comp (Continuous.prodMk_left p0)))).inter
        (isClosed_213.preimage (H.continuous.comp (Continuous.prodMk_left p2)))
    have hAC : A = C := by
      ext t
      constructor
      · intro ht
        refine ⟨⟨⟨ht p1, ht p3⟩, ?_⟩, ?_⟩
        · change H (t, p0) ∈ ({p0, p1, p3} : Set (FourPt.{u})); rw [ht p0]; exact Or.inl rfl
        · change H (t, p2) ∈ ({p2, p1, p3} : Set (FourPt.{u})); rw [ht p2]; exact Or.inl rfl
      · rintro ⟨⟨⟨ht1, ht3⟩, ht0⟩, ht2⟩ y
        have ht1' : H (t, p1) = p1 := ht1
        have ht3' : H (t, p3) = p3 := ht3
        have ht0' : H (t, p0) ∈ ({p0, p1, p3} : Set (FourPt.{u})) := ht0
        have ht2' : H (t, p2) ∈ ({p2, p1, p3} : Set (FourPt.{u})) := ht2
        have hf : Continuous (fun z : FourPt.{u} => H (t, z)) :=
          H.continuous.comp (Continuous.prodMk_right t)
        have hpre012 : IsOpen ((fun z => H (t, z)) ⁻¹' {p0, p1, p2}) := isOpen_012.preimage hf
        have hpre023 : IsOpen ((fun z => H (t, z)) ⁻¹' {p0, p2, p3}) := isOpen_023.preimage hf
        have hp1_in : p1 ∈ (fun z => H (t, z)) ⁻¹' ({p0, p1, p2} : Set (FourPt.{u})) := by
          change H (t, p1) ∈ ({p0, p1, p2} : Set (FourPt.{u}))
          rw [ht1']; exact Or.inr (Or.inl rfl)
        have hp3_in : p3 ∈ (fun z => H (t, z)) ⁻¹' ({p0, p2, p3} : Set (FourPt.{u})) := by
          change H (t, p3) ∈ ({p0, p2, p3} : Set (FourPt.{u}))
          rw [ht3']; exact Or.inr (Or.inr rfl)
        have hp0_012 : H (t, p0) ∈ ({p0, p1, p2} : Set (FourPt.{u})) := (hpre012.1 hp1_in).1
        have hp2_012 : H (t, p2) ∈ ({p0, p1, p2} : Set (FourPt.{u})) := (hpre012.1 hp1_in).2
        have hp0_023 : H (t, p0) ∈ ({p0, p2, p3} : Set (FourPt.{u})) := (hpre023.2 hp3_in).1
        have hp2_023 : H (t, p2) ∈ ({p0, p2, p3} : Set (FourPt.{u})) := (hpre023.2 hp3_in).2
        have hp0_eq : H (t, p0) = p0 := by
          rcases ht0' with h | h | h
          · exact h
          · exfalso
            rw [h] at hp0_023
            rcases hp0_023 with h' | h' | h'
            · exact p_ne_01 h'.symm
            · exact p_ne_12 h'
            · exact p_ne_13 h'
          · exfalso
            rw [h] at hp0_012
            rcases hp0_012 with h' | h' | h'
            · exact p_ne_03 h'.symm
            · exact p_ne_13 h'.symm
            · exact p_ne_23 h'.symm
        have hp2_eq : H (t, p2) = p2 := by
          rcases ht2' with h | h | h
          · exact h
          · exfalso
            rw [h] at hp2_023
            rcases hp2_023 with h' | h' | h'
            · exact p_ne_01 h'.symm
            · exact p_ne_12 h'
            · exact p_ne_13 h'
          · exfalso
            rw [h] at hp2_012
            rcases hp2_012 with h' | h' | h'
            · exact p_ne_03 h'.symm
            · exact p_ne_13 h'.symm
            · exact p_ne_23 h'.symm
        rcases fourPt_cases y with rfl | rfl | rfl | rfl
        · exact hp0_eq
        · exact ht1'
        · exact hp2_eq
        · exact ht3'
    rw [hAC]
    exact hC_closed
  have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ ⟨0, h0A⟩
  have h1A : (1 : unitInterval) ∈ A := by rw [hA_univ]; trivial
  exact h1nA h1A

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_356603.main := by
  intro hall
  let X : TopCat := TopCat.of PUnit
  let Y : TopCat := TopCat.of FourPt
  let i : ContinuousMap X Y := ContinuousMap.const X p0
  have hmon : ∀ (Z : TopCat) (f g : ContinuousMap Z X),
      ContinuousMap.Homotopic (i.comp f) (i.comp g) → ContinuousMap.Homotopic f g := by
    intro Z f g _
    have hfg : f = g := by ext z
    rw [hfg]
  obtain ⟨W, e, r, hre, _her, hei⟩ := hall X Y i hmon
  let leftSet : Set (X ⊕ W) := {q | q.isLeft}
  have hleft_open : IsOpen leftSet := by
    rw [isOpen_sum_iff]
    constructor
    · convert isOpen_univ
      ext x; simp [leftSet]
    · convert isOpen_empty
      ext w; simp [leftSet]
  have hleft_closed : IsClosed leftSet := by
    rw [← isOpen_compl_iff, isOpen_sum_iff]
    constructor
    · convert isOpen_empty
      ext x; simp [leftSet]
    · convert isOpen_univ
      ext w; simp [leftSet]
  have hp0_left : e p0 ∈ leftSet := by
    rcases hei with ⟨H⟩
    let B : Set unitInterval := {t | H (t, PUnit.unit) ∈ leftSet}
    have hB_open : IsOpen B :=
      hleft_open.preimage (H.continuous.comp (Continuous.prodMk_left PUnit.unit))
    have hB_closed : IsClosed B :=
      hleft_closed.preimage (H.continuous.comp (Continuous.prodMk_left PUnit.unit))
    have h1B : (1 : unitInterval) ∈ B := by
      change H (1, PUnit.unit) ∈ leftSet
      rw [H.apply_one]
      simp [leftSet]
    have hB_univ : B = Set.univ := IsClopen.eq_univ ⟨hB_closed, hB_open⟩ ⟨1, h1B⟩
    have h0B : (0 : unitInterval) ∈ B := by rw [hB_univ]; trivial
    change H (0, PUnit.unit) ∈ leftSet at h0B
    rw [H.apply_zero] at h0B
    exact h0B
  have he_pre : e ⁻¹' leftSet = Set.univ := by
    refine IsClopen.eq_univ ⟨hleft_closed.preimage e.continuous, hleft_open.preimage e.continuous⟩
      ⟨p0, hp0_left⟩
  have he_eq : ∀ y : Y, e y = Sum.inl PUnit.unit := by
    intro y
    have hy : e y ∈ leftSet := by
      change y ∈ e ⁻¹' leftSet
      rw [he_pre]
      trivial
    cases h : e y with
    | inl x => rfl
    | inr w => simp [leftSet, h] at hy
  let y₀ : FourPt := r (Sum.inl PUnit.unit)
  have hre_const : r.comp e = ContinuousMap.const Y y₀ := by
    ext y
    change r (e y) = r (Sum.inl PUnit.unit)
    rw [he_eq y]
  rw [hre_const] at hre
  exact fourPt_not_contractible y₀ hre.symm
