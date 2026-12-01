import OMAStatements.S_mo_382205

open OMA.S_mo_382205
open scoped Classical

private lemma booleanInterval_iff_antichain {L : Type*} [DistribLattice L] [BoundedOrder L]
    [Fintype L] (lo hi : L) :
    BooleanInterval lo hi ↔
      ((OrderIso.lowerSetSupIrred (α := L) lo : Set {p : L // SupIrred p}) ⊆
        (OrderIso.lowerSetSupIrred (α := L) hi : Set {p : L // SupIrred p})) ∧
      IsAntichain (· ≤ ·)
        ((OrderIso.lowerSetSupIrred (α := L) hi : Set {p : L // SupIrred p}) \
          (OrderIso.lowerSetSupIrred (α := L) lo : Set {p : L // SupIrred p})) := by
  let P := {p : L // SupIrred p}
  let e := OrderIso.lowerSetSupIrred (α := L)
  let I : L → Set P := fun x => (e x : Set P)
  change BooleanInterval lo hi ↔ I lo ⊆ I hi ∧ IsAntichain (· ≤ ·) (I hi \ I lo)
  constructor
  · rintro ⟨hle, hcomp⟩
    have hsub : I lo ⊆ I hi := (e.le_iff_le.mpr hle)
    refine ⟨hsub, fun x hx y hy hxy hle_xy => ?_⟩
    have hlt_xy : x < y := lt_of_le_of_ne hle_xy hxy
    let J : LowerSet P :=
      ⟨I lo ∪ {z | z ≤ x}, fun a b hab hb => by
        rcases hb with hb | hb
        · exact Or.inl ((e lo).lower hab hb)
        · exact Or.inr (hab.trans hb)⟩
    have hJ_lo : lo ≤ e.symm J := by
      rw [← e.le_iff_le, e.apply_symm_apply]
      intro z hz
      exact Or.inl hz
    have hJ_hi : e.symm J ≤ hi := by
      rw [← e.le_iff_le, e.apply_symm_apply]
      rintro z (hz | hz)
      · exact hsub hz
      · exact (e hi).lower hz hx.1
    obtain ⟨v, hv_inf, hv_sup⟩ := hcomp (e.symm J) hJ_lo hJ_hi
    have he_inf : (J : Set P) ∩ I v = I lo := by
      have := congrArg (fun z : L => (e z : Set P)) hv_inf
      simpa [I, e.map_inf, e.apply_symm_apply] using this
    have he_sup : (J : Set P) ∪ I v = I hi := by
      have := congrArg (fun z : L => (e z : Set P)) hv_sup
      simpa [I, e.map_sup, e.apply_symm_apply] using this
    have hy_in : y ∈ (J : Set P) ∪ I v := he_sup.symm ▸ hy.1
    have hy_not_J : y ∉ (J : Set P) := by
      rintro (hy_lo | hy_x)
      · exact hy.2 hy_lo
      · exact hlt_xy.not_ge hy_x
    have hy_v : y ∈ I v := hy_in.resolve_left hy_not_J
    have hx_v : x ∈ I v := (e v).lower hle_xy hy_v
    have hx_in : x ∈ (J : Set P) ∩ I v := ⟨Or.inr le_rfl, hx_v⟩
    rw [he_inf] at hx_in
    exact hx.2 hx_in
  · rintro ⟨hsub, hanti⟩
    have hle : lo ≤ hi := e.le_iff_le.mp hsub
    refine ⟨hle, fun u hlu huh => ?_⟩
    have hIu_lo : I lo ⊆ I u := e.le_iff_le.mpr hlu
    have hIu_hi : I u ⊆ I hi := e.le_iff_le.mpr huh
    let J : LowerSet P :=
      ⟨I lo ∪ (I hi \ I u), fun a b hab ha => by
        rcases ha with ha | ⟨ha_hi, ha_nu⟩
        · exact Or.inl ((e lo).lower hab ha)
        · have hb_hi : b ∈ I hi := (e hi).lower hab ha_hi
          by_cases hb_u : b ∈ I u
          · by_cases hb_lo : b ∈ I lo
            · exact Or.inl hb_lo
            · exfalso
              have hne : b ≠ a := fun h => ha_nu (h ▸ hb_u)
              exact hanti ⟨hb_hi, hb_lo⟩ ⟨ha_hi, fun h => ha_nu (hIu_lo h)⟩ hne hab
          · exact Or.inr ⟨hb_hi, hb_u⟩⟩
    refine ⟨e.symm J, ?_, ?_⟩
    · apply e.injective
      ext p
      have he_J : (e (e.symm J) : Set P) = (J : Set P) := by rw [e.apply_symm_apply]
      simp only [e.map_inf, LowerSet.coe_inf, Set.mem_inter_iff, he_J]
      change p ∈ I u ∧ (p ∈ I lo ∨ p ∈ I hi ∧ p ∉ I u) ↔ p ∈ I lo
      constructor
      · rintro ⟨hp_u, hp_lo | ⟨_, hp_nu⟩⟩
        · exact hp_lo
        · exact absurd hp_u hp_nu
      · intro hp_lo
        exact ⟨hIu_lo hp_lo, Or.inl hp_lo⟩
    · apply e.injective
      ext p
      have he_J : (e (e.symm J) : Set P) = (J : Set P) := by rw [e.apply_symm_apply]
      simp only [e.map_sup, LowerSet.coe_sup, Set.mem_union, he_J]
      change p ∈ I u ∨ (p ∈ I lo ∨ p ∈ I hi ∧ p ∉ I u) ↔ p ∈ I hi
      constructor
      · rintro (hp_u | hp_lo | ⟨hp_hi, _⟩)
        · exact hIu_hi hp_u
        · exact hsub hp_lo
        · exact hp_hi
      · intro hp_hi
        by_cases hp_u : p ∈ I u
        · exact Or.inl hp_u
        · exact Or.inr (Or.inr ⟨hp_hi, hp_u⟩)

theorem OMA.solution : type_of% @OMA.S_mo_382205.main := by
  intro L _ _ _ a
  let instF : Fintype L := Fintype.ofFinite L
  let e := OrderIso.lowerSetSupIrred (α := L)
  let P := {p : L // SupIrred p}
  let I : L → Set P := fun x => (e x : Set P)
  let A : Set P := {q : P | Maximal (fun r : P => (r : L) ≤ a) q}
  have hA_sub : A ⊆ I a := fun q hq => hq.1
  have hA_anti : IsAntichain (· ≤ ·) A := by
    intro p hp q hq hpq hle
    exact hpq (le_antisymm hle (hp.2 hq.1 hle))
  let lo0Lower : LowerSet P :=
    ⟨I a \ A, fun p q hpq ⟨hp_a, hp_nA⟩ => by
      refine ⟨(e a).lower hpq hp_a, fun hq_A => hp_nA ?_⟩
      have heq : p = q := le_antisymm (hq_A.2 hp_a hpq) hpq
      exact heq ▸ hq_A⟩
  let lo0 : L := e.symm lo0Lower
  have hI_lo0 : I lo0 = I a \ A := by
    change (e (e.symm lo0Lower) : Set P) = I a \ A
    rw [e.apply_symm_apply]
    rfl
  have hdiff_lo0 : I a \ I lo0 = A := by
    rw [hI_lo0]
    ext p
    simp only [Set.mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hp_a, hp⟩ => hp hp_a, fun hp_A => ⟨hA_sub hp_A, fun _ => hp_A⟩⟩
  have hbool_lo0 : BooleanInterval lo0 a := by
    rw [booleanInterval_iff_antichain]
    refine ⟨?_, ?_⟩
    · change I lo0 ⊆ I a; rw [hI_lo0]; exact Set.sdiff_subset
    · change IsAntichain (· ≤ ·) (I a \ I lo0); rw [hdiff_lo0]; exact hA_anti
  constructor
  · intro hmax
    refine ⟨lo0, hbool_lo0, fun lo' hi' hbool' hlo' hhi' => ?_⟩
    rw [booleanInterval_iff_antichain] at hbool'
    rcases hbool' with ⟨hsub', hanti'⟩
    have hI_lo' : I lo' ⊆ I lo0 := e.le_iff_le.mpr hlo'
    have hI_hi' : I a ⊆ I hi' := e.le_iff_le.mpr hhi'
    have hA_sub' : A ⊆ I hi' \ I lo' := by
      intro q hq
      have hq' := hdiff_lo0 ▸ hq
      exact ⟨hI_hi' hq'.1, fun h => hq'.2 (hI_lo' h)⟩
    have hdiff_eq : I hi' \ I lo' = A := by
      refine Set.Subset.antisymm (fun p ⟨hp_hi, hp_nlo⟩ => ?_) hA_sub'
      obtain ⟨q, hqA, hcomp⟩ := hmax p
      have hq' : q ∈ I hi' \ I lo' := hA_sub' hqA
      have hpq : p = q := by
        by_contra hne
        rcases hcomp with hle | hle
        · exact hanti' ⟨hp_hi, hp_nlo⟩ hq' hne hle
        · exact hanti' hq' ⟨hp_hi, hp_nlo⟩ (Ne.symm hne) hle
      exact hpq ▸ hqA
    have hhi_eq : I hi' = I a := by
      ext p
      constructor
      · intro hp
        by_cases hp_lo : p ∈ I lo'
        · exact Set.sdiff_subset (hI_lo0 ▸ hI_lo' hp_lo)
        · exact hA_sub (hdiff_eq ▸ ⟨hp, hp_lo⟩)
      · exact fun hp => hI_hi' hp
    have hlo_eq : I lo' = I lo0 := by
      ext p
      constructor
      · exact fun hp => hI_lo' hp
      · intro hp
        have hp_a : p ∈ I a := (hI_lo0 ▸ hp).1
        have hp_nA : p ∉ A := (hI_lo0 ▸ hp).2
        have hp_hi : p ∈ I hi' := hI_hi' hp_a
        by_contra hp_nlo
        exact hp_nA (hdiff_eq ▸ ⟨hp_hi, hp_nlo⟩)
    exact ⟨e.injective (SetLike.coe_injective hlo_eq), e.injective (SetLike.coe_injective hhi_eq)⟩
  · rintro ⟨lo, hbool, hmax_int⟩ p0
    rw [booleanInterval_iff_antichain] at hbool
    rcases hbool with ⟨hsub_lo, hanti_lo⟩
    by_contra hnone
    push Not at hnone
    have hp0_nI : p0 ∉ I a := by
      intro hp0_I
      obtain ⟨q, hpq, hqmax⟩ := (I a).toFinite.exists_le_maximal hp0_I
      exact (hnone q hqmax).1 hpq
    let S : Set P := {r : P | r ∉ I a ∧ ∀ q : P, Maximal (fun r : P => (r : L) ≤ a) q → ¬(r ≤ q ∨ q ≤ r)}
    have hp0_S : p0 ∈ S := ⟨hp0_nI, fun q hq h => h.elim (hnone q hq).1 (hnone q hq).2⟩
    obtain ⟨p, hp_S, hp_min⟩ := S.toFinite.exists_minimal ⟨p0, hp0_S⟩
    have hbelow : ∀ r : P, r < p → r ∈ I a := by
      intro r hr
      by_contra hr_nI
      have hr_S : r ∈ S := by
        refine ⟨hr_nI, fun q hq hcomp => ?_⟩
        rcases hcomp with hle | hle
        · exact hr_nI ((e a).lower hle hq.1)
        · exact hp_S.2 q hq (Or.inr (hle.trans hr.le))
      exact hr.not_ge (hp_min hr_S hr.le)
    let hi'Lower : LowerSet P :=
      ⟨I a ∪ {p}, fun r s hrs hs => by
        rcases hs with hs | rfl
        · exact Or.inl ((e a).lower hrs hs)
        · rcases eq_or_lt_of_le hrs with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl (hbelow s hlt)⟩
    let hi' : L := e.symm hi'Lower
    have hI_hi' : I hi' = I a ∪ {p} := by
      change (e (e.symm hi'Lower) : Set P) = I a ∪ {p}
      rw [e.apply_symm_apply]
      rfl
    have ha_le_hi' : a ≤ hi' := by
      rw [← e.le_iff_le]
      change I a ⊆ I hi'
      rw [hI_hi']
      exact Set.subset_union_left
    have ha_ne_hi' : hi' ≠ a := by
      intro heq
      have hp_mem : p ∈ I hi' := by rw [hI_hi']; exact Or.inr rfl
      rw [heq] at hp_mem
      exact hp_S.1 hp_mem
    have hdiff_lo_sub : I a \ I lo ⊆ A := by
      intro r ⟨hr_a, hr_nlo⟩
      refine ⟨hr_a, fun s hs hrs => ?_⟩
      by_cases hs_lo : s ∈ I lo
      · exact absurd ((e lo).lower hrs hs_lo) hr_nlo
      · by_contra hs_nle
        have hne : r ≠ s := fun h => hs_nle (h ▸ le_rfl)
        exact hanti_lo ⟨hr_a, hr_nlo⟩ ⟨hs, hs_lo⟩ hne hrs
    have hbool_hi' : BooleanInterval lo hi' := by
      rw [booleanInterval_iff_antichain]
      refine ⟨hsub_lo.trans (by change I a ⊆ I hi'; rw [hI_hi']; exact Set.subset_union_left), ?_⟩
      have hdiff' : I hi' \ I lo = (I a \ I lo) ∪ {p} := by
        rw [hI_hi']
        ext r
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hr_a | rfl, hr_nlo⟩
          · exact Or.inl ⟨hr_a, hr_nlo⟩
          · exact Or.inr rfl
        · rintro (⟨hr_a, hr_nlo⟩ | rfl)
          · exact ⟨Or.inl hr_a, hr_nlo⟩
          · exact ⟨Or.inr rfl, fun hp_lo => hp_S.1 (hsub_lo hp_lo)⟩
      change IsAntichain (· ≤ ·) (I hi' \ I lo)
      rw [hdiff']
      intro r hr s hs hrs hle
      rcases hr with hr | rfl <;> rcases hs with hs | rfl
      · exact hanti_lo hr hs hrs hle
      · exact hp_S.2 r (hdiff_lo_sub hr) (Or.inr hle)
      · exact hp_S.2 s (hdiff_lo_sub hs) (Or.inl hle)
      · exact hrs rfl
    exact ha_ne_hi' (hmax_int lo hi' hbool_hi' le_rfl ha_le_hi').2
