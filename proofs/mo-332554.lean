import OMAStatements.S_mo_332554

namespace OMA.P_mo_332554

open OMA.S_mo_332554

private lemma w_nonneg {V : Type} (w : V → V → ℝ)
    (hw0 : ∀ a, w a a = 0) (hwsym : ∀ a b, w a b = w b a)
    (hwtri : ∀ a b c, w a c ≤ w a b + w b c) (a b : V) : 0 ≤ w a b := by
  have h := hwtri a b a
  rw [hw0, hwsym b a] at h
  linarith

private noncomputable def edgeLoad {V : Type} [Fintype V] [DecidableEq V] (v₀ : V)
    (y : Finset V → ℝ) (a b : V) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ (a ∈ S ↔ b ∉ S)), y S

private def T_cut {V : Type} [Fintype V] [DecidableEq V] (v₀ v : V) : Finset V :=
  if v = v₀ then Finset.univ.erase v₀ else {v}

private lemma isCut_T {V : Type} [Fintype V] [DecidableEq V] (v₀ v : V)
    (heven : Even (Fintype.card V)) : IsCut v₀ (T_cut v₀ v) := by
  unfold IsCut T_cut
  split_ifs with hv
  · refine ⟨?_, Finset.notMem_erase v₀ _⟩
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
    rcases heven with ⟨k, hk⟩
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  · simp [Ne.symm hv]

private lemma isTrivial_T {V : Type} [Fintype V] [DecidableEq V] (v₀ v : V) :
    IsTrivial (T_cut v₀ v) := by
  unfold IsTrivial T_cut
  split_ifs with hv
  · right
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  · left; simp

private lemma T_cut_inj {V : Type} [Fintype V] [DecidableEq V] (v₀ : V)
    (h4 : 4 ≤ Fintype.card V) {u v : V} (h : T_cut v₀ u = T_cut v₀ v) : u = v := by
  unfold T_cut at h
  split_ifs at h with hu hv hv
  · exact hu.trans hv.symm
  · have hc := congrArg Finset.card h
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Finset.card_singleton] at hc
    omega
  · have hc := congrArg Finset.card h
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Finset.card_singleton] at hc
    omega
  · simpa using Finset.singleton_injective h

private lemma trivial_eq_T_cut {V : Type} [Fintype V] [DecidableEq V] (v₀ : V)
    {S : Finset V} (hcut : IsCut v₀ S) (htriv : IsTrivial S) : ∃ v : V, S = T_cut v₀ v := by
  rcases htriv with h1 | h2
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    have hv : v ≠ v₀ := fun h => hcut.2 (h ▸ Finset.mem_singleton_self v)
    exact ⟨v, by simp [T_cut, hv]⟩
  · refine ⟨v₀, ?_⟩
    simp only [T_cut, ↓reduceIte]
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hcut.2 (h ▸ hx), Finset.mem_univ x⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
      omega

private lemma crosses_T_cut_iff {V : Type} [Fintype V] [DecidableEq V] (v₀ v a b : V)
    (hab : a ≠ b) : (a ∈ T_cut v₀ v ↔ b ∉ T_cut v₀ v) ↔ v = a ∨ v = b := by
  unfold T_cut
  split_ifs with hv
  · subst hv
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, not_not]
    constructor
    · intro h
      by_cases ha : a = v
      · exact Or.inl ha.symm
      · right; exact (h.mp ha).symm
    · rintro (rfl | rfl)
      · simp [hab, hab.symm]
      · simp [hab, hab.symm]
  · simp only [Finset.mem_singleton]
    constructor
    · intro h
      by_cases ha : a = v
      · exact Or.inl ha.symm
      · right; by_contra hb; exact ha (h.mpr (Ne.symm hb))
    · rintro (rfl | rfl)
      · simp [hab, hab.symm]
      · simp [hab, hab.symm]

private lemma edgeLoad_eq_of_feasible {V : Type} [Fintype V] [DecidableEq V] (v₀ : V)
    (w : V → V → ℝ) (y : Finset V → ℝ) :
    Feasible v₀ w y ↔
      (∀ S : Finset V, IsCut v₀ S → ¬ IsTrivial S → 0 ≤ y S) ∧
        ∀ a b : V, a ≠ b → edgeLoad v₀ y a b ≤ w a b := Iff.rfl

private lemma edgeLoad_symm {V : Type} [Fintype V] [DecidableEq V] (v₀ : V)
    (y : Finset V → ℝ) (a b : V) : edgeLoad v₀ y a b = edgeLoad v₀ y b a := by
  simp only [edgeLoad]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ =>
    ⟨fun h => ⟨fun hb ha => (h.mp ha) hb, fun hna => by_contra fun ha => hna (h.mpr ha)⟩,
     fun h => ⟨fun ha hb => (h.mp hb) ha, fun hnb => by_contra fun hb => hnb (h.mpr hb)⟩⟩

private lemma exists_opt_from {V : Type} [Fintype V] [DecidableEq V] (v₀ : V)
    (w : V → V → ℝ) (heven : Even (Fintype.card V))
    (hw0 : ∀ a, w a a = 0) (hwsym : ∀ a b, w a b = w b a)
    (hwtri : ∀ a b c, w a c ≤ w a b + w b c)
    (y₀ : Finset V → ℝ) (hy₀ : Feasible v₀ w y₀) :
    ∃ y : Finset V → ℝ, Feasible v₀ w y ∧ obj v₀ y₀ ≤ obj v₀ y ∧ (∀ S, IsCut v₀ S → 0 ≤ y S) := by
  classical
  let lb : Finset V → ℝ := fun S => if IsCut v₀ S then (if IsTrivial S then min (y₀ S) 0 else 0) else 0
  let y₀' : Finset V → ℝ := fun S => if IsCut v₀ S then y₀ S else 0
  have hy₀'_feas : Feasible v₀ w y₀' := by
    refine ⟨fun S hS ht => ?_, fun a b hab => ?_⟩
    · simp only [y₀', if_pos hS]; exact hy₀.1 S hS ht
    · have h1 : (∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ (a ∈ S ↔ b ∉ S)), y₀' S) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ (a ∈ S ↔ b ∉ S)), y₀ S := by
        refine Finset.sum_congr rfl fun S hS => ?_
        exact if_pos (Finset.mem_filter.mp hS).2.1
      rw [h1]; exact hy₀.2 a b hab
  have hy₀'_obj : obj v₀ y₀' = obj v₀ y₀ := by
    refine Finset.sum_congr rfl fun S hS => ?_
    exact if_pos (Finset.mem_filter.mp hS).2
  let W : ℝ := ∑ p : V × V, |w p.1 p.2|
  let B : ℝ := ∑ S : Finset V, |lb S|
  let ub : ℝ := W + B
  let Fset : Set (Finset V → ℝ) :=
    {y | Feasible v₀ w y ∧ (∀ S, IsCut v₀ S → lb S ≤ y S) ∧ (∀ S, ¬ IsCut v₀ S → y S = 0)}
  have hbox : Fset ⊆ Set.pi Set.univ (fun S => Set.Icc (lb S) ub) := by
    intro y hy S _
    rw [Set.mem_Icc]
    by_cases hcut : IsCut v₀ S
    · refine ⟨hy.2.1 S hcut, ?_⟩
      have h1 : 1 ≤ S.card := by have := hcut.1; omega
      have h2 : S.card < Fintype.card V := by
        have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun he => by
          have := he ▸ Finset.mem_univ v₀
          exact hcut.2 this
        simpa [Finset.card_univ] using Finset.card_lt_card hss
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hne_univ : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have := Finset.sdiff_eq_empty_iff_subset.mp h0
        have := Finset.card_le_card this
        rw [Finset.card_univ] at this
        omega
      obtain ⟨b, hb⟩ := hne_univ
      rw [Finset.mem_sdiff] at hb
      have hab : a ≠ b := fun h => hb.2 (h ▸ ha)
      have hed := hy.1.2 a b hab
      let Filt := Finset.univ.filter (fun S' : Finset V => IsCut v₀ S' ∧ (a ∈ S' ↔ b ∉ S'))
      have hSmem : S ∈ Filt := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcut, by simp [ha, hb.2]⟩
      have hsplit := Finset.add_sum_erase Filt y hSmem
      have hrem : -B ≤ ∑ S' ∈ Filt.erase S, y S' := by
        have h1 : ∑ S' ∈ Filt.erase S, lb S' ≤ ∑ S' ∈ Filt.erase S, y S' := by
          refine Finset.sum_le_sum fun S' hS' => ?_
          have hS'cut := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hS')).2.1
          exact hy.2.1 S' hS'cut
        have h2 : -B ≤ ∑ S' ∈ Filt.erase S, lb S' := by
          have h3 : -(∑ S' ∈ Filt.erase S, |lb S'|) ≤ ∑ S' ∈ Filt.erase S, lb S' := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_le_sum fun S' _ => neg_abs_le (lb S')
          have h4 : ∑ S' ∈ Filt.erase S, |lb S'| ≤ B :=
            Finset.sum_le_univ_sum_of_nonneg (fun S' => abs_nonneg (lb S'))
          linarith
        linarith
      have hwab : w a b ≤ W :=
        le_trans (le_abs_self _) (Finset.single_le_sum (f := fun p : V × V => |w p.1 p.2|)
          (fun p _ => abs_nonneg _) (Finset.mem_univ (a, b)))
      linarith
    · have h0 : y S = 0 := hy.2.2 S hcut
      have hlb0 : lb S = 0 := by simp [lb, hcut]
      have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
      rw [h0, hlb0]
      exact ⟨le_rfl, by linarith⟩
  have hF_closed : IsClosed Fset := by
    have h1 : IsClosed {y : Finset V → ℝ | ∀ S, IsCut v₀ S → ¬ IsTrivial S → 0 ≤ y S} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply S)
    have h2 : IsClosed {y : Finset V → ℝ | ∀ a b : V, a ≠ b →
        (∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ (a ∈ S ↔ b ∉ S)), y S) ≤ w a b} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le (continuous_finsetSum _ fun S _ => continuous_apply S) continuous_const
    have h3 : IsClosed {y : Finset V → ℝ | ∀ S, IsCut v₀ S → lb S ≤ y S} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply S)
    have h4 : IsClosed {y : Finset V → ℝ | ∀ S, ¬ IsCut v₀ S → y S = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply S) continuous_const
    convert ((h1.inter h2).inter h3).inter h4
    ext y
    simp only [Fset, Feasible, edgeLoad, Set.mem_inter_iff, Set.mem_setOf_eq, and_assoc]
  have hF_compact : IsCompact Fset :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hF_closed hbox
  have hy₀'_mem : y₀' ∈ Fset := by
    refine ⟨hy₀'_feas, fun S hS => ?_, fun S hS => ?_⟩
    · simp only [lb, if_pos hS, y₀', if_pos hS]
      split_ifs with htriv
      · exact min_le_left _ _
      · exact hy₀.1 S hS htriv
    · simp [y₀', hS]
  have hF_ne : Fset.Nonempty := ⟨y₀', hy₀'_mem⟩
  let negDef : (Finset V → ℝ) → ℝ := fun y =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ IsTrivial S), max (-y S) 0
  let L1 : (Finset V → ℝ) → ℝ := fun y =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S), y S * (S.card : ℝ)
  let L2 : (Finset V → ℝ) → ℝ := fun y =>
    ∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S), y S * (S.card : ℝ) ^ 2
  have hobj_cont : Continuous (obj v₀) :=
    continuous_finset_sum _ fun S _ => continuous_apply S
  have hneg_cont : Continuous negDef :=
    continuous_finset_sum _ fun S _ => ((continuous_apply S).neg.max continuous_const)
  have hL1_cont : Continuous L1 :=
    continuous_finset_sum _ fun S _ => (continuous_apply S).mul continuous_const
  have hL2_cont : Continuous L2 :=
    continuous_finset_sum _ fun S _ => (continuous_apply S).mul continuous_const
  obtain ⟨y1, hy1_mem, hy1_max⟩ := hF_compact.exists_isMaxOn hF_ne hobj_cont.continuousOn
  let S1 : Set (Finset V → ℝ) := Fset ∩ {y | obj v₀ y = obj v₀ y1}
  have hS1_compact : IsCompact S1 :=
    hF_compact.inter_right (isClosed_eq hobj_cont continuous_const)
  obtain ⟨y2, hy2_mem, hy2_min⟩ := hS1_compact.exists_isMinOn ⟨y1, hy1_mem, rfl⟩ hneg_cont.continuousOn
  let S2 : Set (Finset V → ℝ) := S1 ∩ {y | negDef y = negDef y2}
  have hS2_compact : IsCompact S2 :=
    hS1_compact.inter_right (isClosed_eq hneg_cont continuous_const)
  obtain ⟨y3, hy3_mem, hy3_min⟩ := hS2_compact.exists_isMinOn ⟨y2, hy2_mem, rfl⟩ hL1_cont.continuousOn
  let S3 : Set (Finset V → ℝ) := S2 ∩ {y | L1 y = L1 y3}
  have hS3_compact : IsCompact S3 :=
    hS2_compact.inter_right (isClosed_eq hL1_cont continuous_const)
  obtain ⟨y, hy_mem, hy_max⟩ := hS3_compact.exists_isMaxOn ⟨y3, hy3_mem, rfl⟩ hL2_cont.continuousOn
  have hy_F : y ∈ Fset := hy_mem.1.1.1
  have hy_obj_max : obj v₀ y = obj v₀ y1 := hy_mem.1.1.2
  have hy_neg_min : negDef y = negDef y2 := hy_mem.1.2
  have hy_L1_min : L1 y = L1 y3 := hy_mem.2
  have hy_ge_y0 : obj v₀ y₀ ≤ obj v₀ y := by
    rw [hy_obj_max, ← hy₀'_obj]
    exact hy1_max hy₀'_mem
  refine ⟨y, hy_F.1, hy_ge_y0, ?_⟩
  -- Prove y S ≥ 0 for all odd cuts S
  have hcard2_or_4 : Fintype.card V = 2 ∨ 4 ≤ Fintype.card V := by
    rcases heven with ⟨m, hm⟩
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  rcases hcard2_or_4 with hcard2 | hcard4
  · intro S hcut
    by_contra hlt
    rw [not_le] at hlt
    have hS_eq : S = Finset.univ.erase v₀ := by
      have hsub : S ⊆ Finset.univ.erase v₀ := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hcut.2 (h ▸ hx), Finset.mem_univ x⟩
      have hcs : S.card = (Finset.univ.erase v₀).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard2]
        have := hcut.1
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard2] at this
        omega
      exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcs.symm)
    let y' : Finset V → ℝ := Function.update y S 0
    have hy'_F : y' ∈ Fset := by
      refine ⟨⟨fun S' hS' htriv' => ?_, fun a b hab => ?_⟩, fun S' hS' => ?_, fun S' hS' => ?_⟩
      · have hne : S' ≠ S := by
          intro heq
          apply htriv'
          rw [heq, hS_eq]
          right
          rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard2]
        simp only [y', Function.update_of_ne hne]
        exact hy_F.1.1 S' hS' htriv'
      · have hsum_le : edgeLoad v₀ y' a b ≤ w a b := by
          have hfilt : Finset.univ.filter (fun S' : Finset V => IsCut v₀ S' ∧ (a ∈ S' ↔ b ∉ S')) = {S} := by
            ext S'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨hS'c, _⟩
              have hsub : S' ⊆ Finset.univ.erase v₀ := fun x hx =>
                Finset.mem_erase.mpr ⟨fun h => hS'c.2 (h ▸ hx), Finset.mem_univ x⟩
              have hcs : S'.card = (Finset.univ.erase v₀).card := by
                have := hS'c.1
                have := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hcard2] at this ⊢
                omega
              exact (Finset.eq_of_subset_of_card_le hsub hcs.ge).trans hS_eq.symm
            · rintro rfl
              refine ⟨hcut, ?_⟩
              have heq := hS_eq
              rw [heq]
              have hvab : a = v₀ ∨ b = v₀ := by
                have h2 := Finset.card_eq_two.mp hcard2
                rcases h2 with ⟨x, z, hxz, huniv⟩
                have hax : a ∈ Finset.univ := Finset.mem_univ a
                have hbx : b ∈ Finset.univ := Finset.mem_univ b
                have hvx : v₀ ∈ Finset.univ := Finset.mem_univ v₀
                rw [huniv] at hax hbx hvx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hax hbx hvx
                rcases hvx with rfl | rfl <;> rcases hax with rfl | rfl <;> rcases hbx with rfl | rfl <;>
                  first | contradiction | exact Or.inl rfl | exact Or.inr rfl
              rcases hvab with rfl | rfl
              · simp [hab, hab.symm]
              · simp [hab, hab.symm]
          simp only [edgeLoad, hfilt, Finset.sum_singleton, y', Function.update_self]
          exact w_nonneg w hw0 hwsym hwtri a b
        exact hsum_le
      · by_cases heq : S' = S
        · rw [heq]; simp only [y', Function.update_self]; exact le_trans (hy_F.2.1 S hcut) hlt.le
        · simp only [y', Function.update_of_ne heq]; exact hy_F.2.1 S' hS'
      · have hne : S' ≠ S := fun h => hS' (h ▸ hcut)
        simp only [y', Function.update_of_ne hne]; exact hy_F.2.2 S' hS'
    have hobj_lt : obj v₀ y < obj v₀ y' := by
      simp only [obj]
      have hSmem : S ∈ Finset.univ.filter (fun S' : Finset V => IsCut v₀ S') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcut⟩
      rw [← Finset.add_sum_erase _ y hSmem, ← Finset.add_sum_erase _ y' hSmem]
      have hrem : ∑ S' ∈ (Finset.univ.filter (fun S' : Finset V => IsCut v₀ S')).erase S, y' S' =
          ∑ S' ∈ (Finset.univ.filter (fun S' : Finset V => IsCut v₀ S')).erase S, y S' := by
        refine Finset.sum_congr rfl fun S' hS' => ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hS') _ _
      rw [hrem]
      simp only [y', Function.update_self]
      linarith
    exact absurd (hy_obj_max ▸ hy1_max hy'_F) (not_le_of_gt hobj_lt)
  -- Case 4 ≤ |V|
  -- Step A: Laminarity of non-trivial support of y
  have hlaminar : ∀ A B : Finset V, IsCut v₀ A → IsCut v₀ B → ¬ IsTrivial A → ¬ IsTrivial B →
      0 < y A → 0 < y B → A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
    intro A B hAc hBc hAnt hBnt hyA hyB
    by_contra hcross
    push Not at hcross
    rcases hcross with ⟨hAnB, hBnA, hndisj⟩
    rw [Finset.not_disjoint_iff] at hndisj
    have hAneB : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr hAnB
    have hBneA : (B \ A).Nonempty := Finset.sdiff_nonempty.mpr hBnA
    have hAB_ne : (A ∩ B).Nonempty := by
      rcases hndisj with ⟨x, hxA, hxB⟩; exact ⟨x, Finset.mem_inter.mpr ⟨hxA, hxB⟩⟩
    have hAB_ne_diff : A ≠ B := fun h => hAnB (h ▸ le_rfl)
    let δ : ℝ := min (y A) (y B)
    have hδ_pos : 0 < δ := lt_min hyA hyB
    rcases Nat.even_or_odd (A ∩ B).card with heven_inter | hodd_inter
    · -- Case 2: |A ∩ B| is even, so A \ B and B \ A are odd cuts
      have h1cut : IsCut v₀ (A \ B) := by
        refine ⟨?_, fun h => hAc.2 (Finset.mem_sdiff.mp h).1⟩
        have hsub := Finset.card_sdiff_add_card_inter A B
        have := hAc.1
        rcases heven_inter with ⟨m, hm⟩
        omega
      have h2cut : IsCut v₀ (B \ A) := by
        refine ⟨?_, fun h => hBc.2 (Finset.mem_sdiff.mp h).1⟩
        have hsub := Finset.card_sdiff_add_card_inter B A
        rw [Finset.inter_comm] at hsub
        have := hBc.1
        rcases heven_inter with ⟨m, hm⟩
        omega
      let y' : Finset V → ℝ := fun S =>
        y S - (if S = A then δ else 0) - (if S = B then δ else 0) +
          (if S = A \ B then δ else 0) + (if S = B \ A then δ else 0)
      have hdistinct : A ≠ A \ B ∧ A ≠ B \ A ∧ B ≠ A \ B ∧ B ≠ B \ A ∧ A \ B ≠ B \ A := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro h; obtain ⟨x, hx⟩ := hAB_ne; have h1 : x ∈ A \ B := h ▸ (Finset.mem_inter.mp hx).1
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hx).2
        · intro h; obtain ⟨x, hx⟩ := hAB_ne; have h1 : x ∈ B \ A := h ▸ (Finset.mem_inter.mp hx).1
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hx).1
        · intro h; obtain ⟨x, hx⟩ := hAB_ne; have h1 : x ∈ A \ B := h ▸ (Finset.mem_inter.mp hx).2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hx).2
        · intro h; obtain ⟨x, hx⟩ := hAB_ne; have h1 : x ∈ B \ A := h ▸ (Finset.mem_inter.mp hx).2
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hx).1
        · intro h; obtain ⟨x, hx⟩ := hAneB; have h1 : x ∈ B \ A := h ▸ hx
          exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp hx).1
      have hy'_feas_and_lb : y' ∈ Fset := by
        refine ⟨⟨fun S hS htriv => ?_, fun a b hab => ?_⟩, fun S hS => ?_, fun S hS => ?_⟩
        · have hge_y : S ≠ A → S ≠ B → y S ≤ y' S := by
            intro hA hB; simp only [y', if_neg hA, if_neg hB, sub_zero]
            linarith [show (0 : ℝ) ≤ if S = A \ B then δ else 0 by split_ifs <;> linarith,
                      show (0 : ℝ) ≤ if S = B \ A then δ else 0 by split_ifs <;> linarith]
          by_cases hA : S = A
          · subst hA
            simp only [y', ↓reduceIte, if_neg hAB_ne_diff, if_neg hdistinct.1, if_neg hdistinct.2.1, sub_zero, add_zero]
            exact le_trans (sub_nonneg.mpr (min_le_left _ _)) le_rfl
          · by_cases hB : S = B
            · subst hB
              simp only [y', if_neg hAB_ne_diff.symm, ↓reduceIte, if_neg hdistinct.2.2.1, if_neg hdistinct.2.2.2.1, sub_zero, add_zero]
              exact le_trans (sub_nonneg.mpr (min_le_right _ _)) le_rfl
            · exact le_trans (hy_F.1.1 S hS htriv) (hge_y hA hB)
        · have hload_le : edgeLoad v₀ y' a b ≤ edgeLoad v₀ y a b := by
            simp only [edgeLoad]
            let Filt := Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ (a ∈ S ↔ b ∉ S))
            have hsum_eq : (∑ S ∈ Filt, y' S) = (∑ S ∈ Filt, y S) +
                ((if A \ B ∈ Filt then δ else 0) + (if B \ A ∈ Filt then δ else 0) -
                  (if A ∈ Filt then δ else 0) - (if B ∈ Filt then δ else 0)) := by
              simp only [y']
              simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
              ring
            rw [hsum_eq]
            have hineq : (if A \ B ∈ Filt then δ else 0) + (if B \ A ∈ Filt then δ else 0) ≤
                (if A ∈ Filt then δ else 0) + (if B ∈ Filt then δ else 0) := by
              simp only [Filt, Finset.mem_filter, Finset.mem_univ, true_and,
                eq_true hAc, eq_true hBc, eq_true h1cut, eq_true h2cut, Finset.mem_sdiff]
              by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;>
                by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B <;>
                simp [haA, hbA, haB, hbB] <;> linarith [hδ_pos]
            linarith
          exact le_trans hload_le (hy_F.1.2 a b hab)
        · by_cases hA : S = A
          · rw [hA]
            have h0 : lb A = 0 := by simp [lb, hAc, hAnt]
            rw [h0]
            simp only [y', ↓reduceIte, if_neg hAB_ne_diff, if_neg hdistinct.1, if_neg hdistinct.2.1, sub_zero, add_zero]
            exact sub_nonneg.mpr (min_le_left _ _)
          · by_cases hB : S = B
            · rw [hB]
              have h0 : lb B = 0 := by simp [lb, hBc, hBnt]
              rw [h0]
              simp only [y', if_neg hAB_ne_diff.symm, ↓reduceIte, if_neg hdistinct.2.2.1, if_neg hdistinct.2.2.2.1, sub_zero, add_zero]
              exact sub_nonneg.mpr (min_le_right _ _)
            · have hge : y S ≤ y' S := by
                simp only [y', if_neg hA, if_neg hB, sub_zero]
                linarith [show (0 : ℝ) ≤ if S = A \ B then δ else 0 by split_ifs <;> linarith,
                          show (0 : ℝ) ≤ if S = B \ A then δ else 0 by split_ifs <;> linarith]
              exact le_trans (hy_F.2.1 S hS) hge
        · have hne1 : S ≠ A := fun h => hS (h ▸ hAc)
          have hne2 : S ≠ B := fun h => hS (h ▸ hBc)
          have hne3 : S ≠ A \ B := fun h => hS (h ▸ h1cut)
          have hne4 : S ≠ B \ A := fun h => hS (h ▸ h2cut)
          simp only [y', if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4, sub_zero, add_zero]
          exact hy_F.2.2 S hS
      have hy'_obj : obj v₀ y' = obj v₀ y := by
        simp only [obj, y', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        have hAm : A ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAc⟩
        have hBm : B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBc⟩
        have h1m : A \ B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1cut⟩
        have h2m : B \ A ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2cut⟩
        simp only [hAm, hBm, h1m, h2m, ↓reduceIte]
        ring
      have hy'_neg : negDef y' ≤ negDef y := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hnt : S ≠ A ∧ S ≠ B := not_or.mp <| by
          have htriv := (Finset.mem_filter.mp hS).2.2
          rintro (rfl | rfl) <;> contradiction
        have hge : y S ≤ y' S := by
          simp only [y', if_neg hnt.1, if_neg hnt.2, sub_zero]
          linarith [show (0 : ℝ) ≤ if S = A \ B then δ else 0 by split_ifs <;> linarith,
                    show (0 : ℝ) ≤ if S = B \ A then δ else 0 by split_ifs <;> linarith]
        exact max_le_max_right 0 (neg_le_neg hge)
      have hy'_neg_eq : negDef y' = negDef y := by
        have h1 : y' ∈ S1 := ⟨hy'_feas_and_lb, hy'_obj.trans hy_obj_max⟩
        have hmin := hy2_min h1
        rw [← hy_neg_min] at hmin
        exact le_antisymm hy'_neg hmin
      have hy'_L1 : L1 y' < L1 y := by
        simp only [L1]
        have hsplit_eq : (∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S), y' S * (S.card : ℝ)) =
            (∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S), y S * (S.card : ℝ)) +
            δ * ((A \ B).card + (B \ A).card - A.card - B.card) := by
          have hmul : ∀ S : Finset V, y' S * (S.card : ℝ) = y S * (S.card : ℝ) -
              (if S = A then δ * (S.card : ℝ) else 0) - (if S = B then δ * (S.card : ℝ) else 0) +
              (if S = A \ B then δ * (S.card : ℝ) else 0) + (if S = B \ A then δ * (S.card : ℝ) else 0) := by
            intro S; simp only [y']; split_ifs <;> ring
          simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          have hAm : A ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAc⟩
          have hBm : B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBc⟩
          have h1m : A \ B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1cut⟩
          have h2m : B \ A ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2cut⟩
          simp only [hAm, hBm, h1m, h2m, ↓reduceIte]
          ring
        rw [hsplit_eq]
        have hcard_lt : ((A \ B).card : ℝ) + (B \ A).card - A.card - B.card < 0 := by
          have h1 := Finset.card_sdiff_add_card_inter A B
          have h2 := Finset.card_sdiff_add_card_inter B A
          rw [Finset.inter_comm] at h2
          have hpos : 0 < (A ∩ B).card := Finset.card_pos.mpr hAB_ne
          have h1r : ((A \ B).card : ℝ) + (A ∩ B).card = A.card := by exact_mod_cast h1
          have h2r : ((B \ A).card : ℝ) + (A ∩ B).card = B.card := by exact_mod_cast h2
          have hposr : (0 : ℝ) < (A ∩ B).card := by exact_mod_cast hpos
          linarith
        nlinarith
      have h2 : y' ∈ S2 := ⟨⟨hy'_feas_and_lb, hy'_obj.trans hy_obj_max⟩, hy'_neg_eq.trans hy_neg_min⟩
      exact absurd (hy_L1_min ▸ hy3_min h2) (not_le_of_gt hy'_L1)
    · -- Case 1: |A ∩ B| is odd, so A ∩ B and A ∪ B are odd cuts
      have h1cut : IsCut v₀ (A ∩ B) := by
        refine ⟨Nat.odd_iff.mp hodd_inter, fun h => hAc.2 (Finset.mem_inter.mp h).1⟩
      have h2cut : IsCut v₀ (A ∪ B) := by
        refine ⟨?_, fun h => by
          rcases Finset.mem_union.mp h with h | h
          · exact hAc.2 h
          · exact hBc.2 h⟩
        have hadd := Finset.card_union_add_card_inter A B
        have := hAc.1
        have := hBc.1
        have := Nat.odd_iff.mp hodd_inter
        omega
      let y' : Finset V → ℝ := fun S =>
        y S - (if S = A then δ else 0) - (if S = B then δ else 0) +
          (if S = A ∩ B then δ else 0) + (if S = A ∪ B then δ else 0)
      have hdistinct : A ≠ A ∩ B ∧ A ≠ A ∪ B ∧ B ≠ A ∩ B ∧ B ≠ A ∪ B ∧ A ∩ B ≠ A ∪ B := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro h; apply hAnB; intro x hx; have hx1 : x ∈ A ∩ B := h ▸ hx; exact (Finset.mem_inter.mp hx1).2
        · intro h; apply hBnA; intro x hx; have hx1 : x ∈ A ∪ B := Finset.mem_union_right _ hx; rw [← h] at hx1; exact hx1
        · intro h; apply hBnA; intro x hx; have hx1 : x ∈ A ∩ B := h ▸ hx; exact (Finset.mem_inter.mp hx1).1
        · intro h; apply hAnB; intro x hx; have hx1 : x ∈ A ∪ B := Finset.mem_union_left _ hx; rw [← h] at hx1; exact hx1
        · intro h; apply hAnB; intro x hx; have hx1 : x ∈ A ∪ B := Finset.mem_union_left _ hx; rw [← h] at hx1; exact (Finset.mem_inter.mp hx1).2
      have hy'_feas_and_lb : y' ∈ Fset := by
        refine ⟨⟨fun S hS htriv => ?_, fun a b hab => ?_⟩, fun S hS => ?_, fun S hS => ?_⟩
        · have hge_y : S ≠ A → S ≠ B → y S ≤ y' S := by
            intro hA hB; simp only [y', if_neg hA, if_neg hB, sub_zero]
            linarith [show (0 : ℝ) ≤ if S = A ∩ B then δ else 0 by split_ifs <;> linarith,
                      show (0 : ℝ) ≤ if S = A ∪ B then δ else 0 by split_ifs <;> linarith]
          by_cases hA : S = A
          · rw [hA]
            simp only [y', ↓reduceIte, if_neg hAB_ne_diff, if_neg hdistinct.1, if_neg hdistinct.2.1, sub_zero, add_zero]
            exact sub_nonneg.mpr (min_le_left _ _)
          · by_cases hB : S = B
            · rw [hB]
              simp only [y', if_neg hAB_ne_diff.symm, ↓reduceIte, if_neg hdistinct.2.2.1, if_neg hdistinct.2.2.2.1, sub_zero, add_zero]
              exact sub_nonneg.mpr (min_le_right _ _)
            · exact le_trans (hy_F.1.1 S hS htriv) (hge_y hA hB)
        · have hload_le : edgeLoad v₀ y' a b ≤ edgeLoad v₀ y a b := by
            simp only [edgeLoad]
            let Filt := Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ (a ∈ S ↔ b ∉ S))
            have hsum_eq : (∑ S ∈ Filt, y' S) = (∑ S ∈ Filt, y S) +
                ((if A ∩ B ∈ Filt then δ else 0) + (if A ∪ B ∈ Filt then δ else 0) -
                  (if A ∈ Filt then δ else 0) - (if B ∈ Filt then δ else 0)) := by
              simp only [y']
              simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
              ring
            rw [hsum_eq]
            have hineq : (if A ∩ B ∈ Filt then δ else 0) + (if A ∪ B ∈ Filt then δ else 0) ≤
                (if A ∈ Filt then δ else 0) + (if B ∈ Filt then δ else 0) := by
              simp only [Filt, Finset.mem_filter, Finset.mem_univ, true_and,
                eq_true hAc, eq_true hBc, eq_true h1cut, eq_true h2cut,
                Finset.mem_inter, Finset.mem_union]
              by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;>
                by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B <;>
                simp [haA, hbA, haB, hbB] <;> linarith [hδ_pos]
            linarith
          exact le_trans hload_le (hy_F.1.2 a b hab)
        · by_cases hA : S = A
          · rw [hA]
            have h0 : lb A = 0 := by simp [lb, hAc, hAnt]
            rw [h0]
            simp only [y', ↓reduceIte, if_neg hAB_ne_diff, if_neg hdistinct.1, if_neg hdistinct.2.1, sub_zero, add_zero]
            exact sub_nonneg.mpr (min_le_left _ _)
          · by_cases hB : S = B
            · rw [hB]
              have h0 : lb B = 0 := by simp [lb, hBc, hBnt]
              rw [h0]
              simp only [y', if_neg hAB_ne_diff.symm, ↓reduceIte, if_neg hdistinct.2.2.1, if_neg hdistinct.2.2.2.1, sub_zero, add_zero]
              exact sub_nonneg.mpr (min_le_right _ _)
            · have hge : y S ≤ y' S := by
                simp only [y', if_neg hA, if_neg hB, sub_zero]
                linarith [show (0 : ℝ) ≤ if S = A ∩ B then δ else 0 by split_ifs <;> linarith,
                          show (0 : ℝ) ≤ if S = A ∪ B then δ else 0 by split_ifs <;> linarith]
              exact le_trans (hy_F.2.1 S hS) hge
        · have hne1 : S ≠ A := fun h => hS (h ▸ hAc)
          have hne2 : S ≠ B := fun h => hS (h ▸ hBc)
          have hne3 : S ≠ A ∩ B := fun h => hS (h ▸ h1cut)
          have hne4 : S ≠ A ∪ B := fun h => hS (h ▸ h2cut)
          simp only [y', if_neg hne1, if_neg hne2, if_neg hne3, if_neg hne4, sub_zero, add_zero]
          exact hy_F.2.2 S hS
      have hy'_obj : obj v₀ y' = obj v₀ y := by
        simp only [obj, y', Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        have hAm : A ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAc⟩
        have hBm : B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBc⟩
        have h1m : A ∩ B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1cut⟩
        have h2m : A ∪ B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2cut⟩
        simp only [hAm, hBm, h1m, h2m, ↓reduceIte]
        ring
      have hy'_neg : negDef y' ≤ negDef y := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hnt : S ≠ A ∧ S ≠ B := not_or.mp <| by
          have htriv := (Finset.mem_filter.mp hS).2.2
          rintro (rfl | rfl) <;> contradiction
        have hge : y S ≤ y' S := by
          simp only [y', if_neg hnt.1, if_neg hnt.2, sub_zero]
          linarith [show (0 : ℝ) ≤ if S = A ∩ B then δ else 0 by split_ifs <;> linarith,
                    show (0 : ℝ) ≤ if S = A ∪ B then δ else 0 by split_ifs <;> linarith]
        exact max_le_max_right 0 (neg_le_neg hge)
      have hy'_neg_eq : negDef y' = negDef y := by
        have h1 : y' ∈ S1 := ⟨hy'_feas_and_lb, hy'_obj.trans hy_obj_max⟩
        have hmin := hy2_min h1
        rw [← hy_neg_min] at hmin
        exact le_antisymm hy'_neg hmin
      have hy'_L1 : L1 y' = L1 y := by
        simp only [L1]
        have hsplit_eq : (∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S), y' S * (S.card : ℝ)) =
            (∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S), y S * (S.card : ℝ)) +
            δ * ((A ∩ B).card + (A ∪ B).card - A.card - B.card) := by
          have hmul : ∀ S : Finset V, y' S * (S.card : ℝ) = y S * (S.card : ℝ) -
              (if S = A then δ * (S.card : ℝ) else 0) - (if S = B then δ * (S.card : ℝ) else 0) +
              (if S = A ∩ B then δ * (S.card : ℝ) else 0) + (if S = A ∪ B then δ * (S.card : ℝ) else 0) := by
            intro S; simp only [y']; split_ifs <;> ring
          simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          have hAm : A ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAc⟩
          have hBm : B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBc⟩
          have h1m : A ∩ B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1cut⟩
          have h2m : A ∪ B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2cut⟩
          simp only [hAm, hBm, h1m, h2m, ↓reduceIte]
          ring
        rw [hsplit_eq]
        have hadd : ((A ∩ B).card : ℝ) + (A ∪ B).card = A.card + B.card := by
          have h := Finset.card_union_add_card_inter A B
          have hr : ((A ∪ B).card : ℝ) + (A ∩ B).card = A.card + B.card := by exact_mod_cast h
          linarith
        have hzero : ((A ∩ B).card : ℝ) + (A ∪ B).card - A.card - B.card = 0 := by linarith
        rw [hzero, mul_zero, add_zero]
      have hy'_L2 : L2 y < L2 y' := by
        simp only [L2]
        have hsplit_eq : (∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S), y' S * (S.card : ℝ) ^ 2) =
            (∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S), y S * (S.card : ℝ) ^ 2) +
            δ * (((A ∩ B).card : ℝ) ^ 2 + ((A ∪ B).card : ℝ) ^ 2 - (A.card : ℝ) ^ 2 - (B.card : ℝ) ^ 2) := by
          have hmul : ∀ S : Finset V, y' S * (S.card : ℝ) ^ 2 = y S * (S.card : ℝ) ^ 2 -
              (if S = A then δ * (S.card : ℝ) ^ 2 else 0) - (if S = B then δ * (S.card : ℝ) ^ 2 else 0) +
              (if S = A ∩ B then δ * (S.card : ℝ) ^ 2 else 0) + (if S = A ∪ B then δ * (S.card : ℝ) ^ 2 else 0) := by
            intro S; simp only [y']; split_ifs <;> ring
          simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          have hAm : A ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAc⟩
          have hBm : B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBc⟩
          have h1m : A ∩ B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1cut⟩
          have h2m : A ∪ B ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2cut⟩
          simp only [hAm, hBm, h1m, h2m, ↓reduceIte]
          ring
        rw [hsplit_eq]
        have hlt1 : (A ∩ B).card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, hdistinct.1.symm⟩)
        have hlt2 : (A ∩ B).card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_right, hdistinct.2.2.1.symm⟩)
        have hadd : ((A ∩ B).card : ℝ) + (A ∪ B).card = A.card + B.card := by
          have h := Finset.card_union_add_card_inter A B
          have hr : ((A ∪ B).card : ℝ) + (A ∩ B).card = A.card + B.card := by exact_mod_cast h
          linarith
        have hsq : 0 < ((A ∩ B).card : ℝ) ^ 2 + ((A ∪ B).card : ℝ) ^ 2 - (A.card : ℝ) ^ 2 - (B.card : ℝ) ^ 2 := by
          have hlt1r : ((A ∩ B).card : ℝ) < A.card := by exact_mod_cast hlt1
          have hlt2r : ((A ∩ B).card : ℝ) < B.card := by exact_mod_cast hlt2
          nlinarith
        nlinarith
      have h3 : y' ∈ S3 := ⟨⟨⟨hy'_feas_and_lb, hy'_obj.trans hy_obj_max⟩, hy'_neg_eq.trans hy_neg_min⟩,
        hy'_L1.trans hy_L1_min⟩
      exact absurd (hy_max h3) (not_le_of_gt hy'_L2)
  -- Step B: Show no cut S has y S < 0
  intro S hcut
  by_contra hlt
  rw [not_le] at hlt
  have htriv : IsTrivial S := by
    by_contra hnt
    exact absurd (hy_F.1.1 S hcut hnt) (not_le.mpr hlt)
  obtain ⟨u, rfl⟩ := trivial_eq_T_cut v₀ hcut htriv
  let E_tight : Finset V := (Finset.univ.erase u).filter (fun a => edgeLoad v₀ y u a = w u a)
  let slackSet : Finset ℝ := ((Finset.univ.erase u).filter (fun a => edgeLoad v₀ y u a < w u a)).image
    (fun a => w u a - edgeLoad v₀ y u a)
  -- Helper: if E_tight = ∅, increase y (T_cut v₀ u)
  have hEtight_ne : E_tight.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq0
    have hslack_pos : ∀ a, a ≠ u → 0 < w u a - edgeLoad v₀ y u a := by
      intro a ha
      have hle := hy_F.1.2 u a ha.symm
      have hna : a ∉ E_tight := by rw [heq0]; exact Finset.notMem_empty a
      simp only [E_tight, Finset.mem_filter, Finset.mem_erase, ne_eq, ha, not_false_eq_true,
        Finset.mem_univ, and_true, true_and] at hna
      exact sub_pos.mpr (lt_of_le_of_ne hle hna)
    let cand := ({-y (T_cut v₀ u)} ∪ ((Finset.univ.erase u).image (fun a => w u a - edgeLoad v₀ y u a)))
    have hcand_pos : ∀ r ∈ cand, 0 < r := by
      intro r hr
      simp only [cand, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase] at hr
      rcases hr with rfl | ⟨a, ⟨ha, _⟩, rfl⟩
      · linarith
      · exact hslack_pos a ha
    let δ : ℝ := cand.min' (Finset.union_nonempty.mpr (Or.inl (Finset.singleton_nonempty _)))
    have hδ_pos : 0 < δ := hcand_pos δ (Finset.min'_mem _ _)
    let y' : Finset V → ℝ := Function.update y (T_cut v₀ u) (y (T_cut v₀ u) + δ)
    have hy'_F : y' ∈ Fset := by
      refine ⟨⟨fun S' hS' hnt' => ?_, fun a b hab => ?_⟩, fun S' hS' => ?_, fun S' hS' => ?_⟩
      · have hne : S' ≠ T_cut v₀ u := by rintro rfl; exact hnt' (isTrivial_T v₀ u)
        simp only [y', Function.update_of_ne hne]; exact hy_F.1.1 S' hS' hnt'
      · by_cases hcross : a ∈ T_cut v₀ u ↔ b ∉ T_cut v₀ u
        · have huv : u = a ∨ u = b := (crosses_T_cut_iff v₀ u a b hab).mp hcross
          have hload_eq : edgeLoad v₀ y' a b = edgeLoad v₀ y a b + δ := by
            simp only [edgeLoad]
            let Filt := Finset.univ.filter (fun S' : Finset V => IsCut v₀ S' ∧ (a ∈ S' ↔ b ∉ S'))
            change (∑ S' ∈ Filt, y' S') = (∑ S' ∈ Filt, y S') + δ
            have hTmem : T_cut v₀ u ∈ Filt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut, hcross⟩
            rw [← Finset.add_sum_erase Filt y' hTmem, ← Finset.add_sum_erase Filt y hTmem]
            have hrem : ∑ S' ∈ Filt.erase (T_cut v₀ u), y' S' = ∑ S' ∈ Filt.erase (T_cut v₀ u), y S' :=
              Finset.sum_congr rfl fun S' hS' => Function.update_of_ne (Finset.ne_of_mem_erase hS') _ _
            rw [hrem]
            simp only [y', Function.update_self]
            ring
          change edgeLoad v₀ y' a b ≤ w a b
          rw [hload_eq]
          rcases huv with hua | hub
          · rw [← hua] at hab ⊢
            have hδ_le : δ ≤ w u b - edgeLoad v₀ y u b :=
              Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨b, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩, rfl⟩))
            linarith
          · have hed_sym : edgeLoad v₀ y a b = edgeLoad v₀ y b a := edgeLoad_symm v₀ y a b
            rw [hwsym a b, hed_sym]
            rw [← hub] at hab ⊢
            have hδ_le : δ ≤ w u a - edgeLoad v₀ y u a :=
              Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩, rfl⟩))
            linarith
        · have hload_eq : edgeLoad v₀ y' a b = edgeLoad v₀ y a b := by
            simp only [edgeLoad]
            refine Finset.sum_congr rfl fun S' hS' => ?_
            have hne : S' ≠ T_cut v₀ u := by
              rintro rfl
              exact hcross (Finset.mem_filter.mp hS').2.2
            exact Function.update_of_ne hne _ _
          change edgeLoad v₀ y' a b ≤ w a b
          rw [hload_eq]
          exact hy_F.1.2 a b hab
      · by_cases heq : S' = T_cut v₀ u
        · rw [heq]; simp only [y', Function.update_self]; linarith [hy_F.2.1 (T_cut v₀ u) hcut]
        · simp only [y', Function.update_of_ne heq]; exact hy_F.2.1 S' hS'
      · have hne : S' ≠ T_cut v₀ u := fun h => hS' (h ▸ hcut)
        simp only [y', Function.update_of_ne hne]; exact hy_F.2.2 S' hS'
    have hobj_lt : obj v₀ y < obj v₀ y' := by
      simp only [obj]
      have hTmem : T_cut v₀ u ∈ Finset.univ.filter (fun S' : Finset V => IsCut v₀ S') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut⟩
      rw [← Finset.add_sum_erase _ y hTmem, ← Finset.add_sum_erase _ y' hTmem]
      have hrem : ∑ S' ∈ (Finset.univ.filter (fun S' : Finset V => IsCut v₀ S')).erase (T_cut v₀ u), y' S' =
          ∑ S' ∈ (Finset.univ.filter (fun S' : Finset V => IsCut v₀ S')).erase (T_cut v₀ u), y S' :=
        Finset.sum_congr rfl fun S' hS' => Function.update_of_ne (Finset.ne_of_mem_erase hS') _ _
      rw [hrem]
      simp only [y', Function.update_self]
      linarith
    exact absurd (hy_obj_max ▸ hy1_max hy'_F) (not_le_of_gt hobj_lt)
  -- Helper: shift +δ on T_cut v₀ u and -δ on another cut S*
  have hshift_to : ∀ Sstar : Finset V, IsCut v₀ Sstar → Sstar ≠ T_cut v₀ u →
      0 < y Sstar →
      (∀ x ∈ E_tight, (u ∈ Sstar ↔ x ∉ Sstar)) →
      False := by
    intro Sstar hScut hSne hyS_pos hS_cov
    have hslack_pos : ∀ x : V, x ≠ u → x ∉ E_tight → 0 < w u x - edgeLoad v₀ y u x := by
      intro x hxu hxnt
      have hle := hy_F.1.2 u x hxu.symm
      simp only [E_tight, Finset.mem_filter, Finset.mem_erase, ne_eq, hxu, not_false_eq_true,
        Finset.mem_univ, and_true, true_and] at hxnt
      exact sub_pos.mpr (lt_of_le_of_ne hle hxnt)
    let extra := ((Finset.univ.erase u).filter (fun x => x ∉ E_tight)).image (fun x => w u x - edgeLoad v₀ y u x)
    let cand : Finset ℝ := {-y (T_cut v₀ u), y Sstar} ∪ extra
    have hcand_ne : cand.Nonempty := Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _))
    have hcand_pos : ∀ r ∈ cand, 0 < r := by
      intro r hr
      simp only [cand, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, extra,
        Finset.mem_image, Finset.mem_filter, Finset.mem_erase] at hr
      rcases hr with (rfl | rfl) | ⟨x, ⟨⟨hxu, _⟩, hxnt⟩, rfl⟩
      · linarith
      · exact hyS_pos
      · exact hslack_pos x hxu hxnt
    let δ : ℝ := cand.min' hcand_ne
    have hδ_pos : 0 < δ := hcand_pos δ (Finset.min'_mem _ _)
    let y' : Finset V → ℝ := fun S' =>
      y S' + (if S' = T_cut v₀ u then δ else 0) - (if S' = Sstar then δ else 0)
    have hy'_F : y' ∈ Fset := by
      refine ⟨⟨fun S' hS' hnt' => ?_, fun a b hab => ?_⟩, fun S' hS' => ?_, fun S' hS' => ?_⟩
      · by_cases hS : S' = Sstar
        · rw [hS]
          simp only [y', if_neg hSne, ↓reduceIte, add_zero]
          have hδ_le : δ ≤ y Sstar := Finset.min'_le _ _ (Finset.mem_union_left _ (by simp))
          linarith
        · have hge : y S' ≤ y' S' := by
            simp only [y', if_neg hS, sub_zero]
            split_ifs <;> linarith
          exact le_trans (hy_F.1.1 S' hS' hnt') hge
      · have hload_eq : edgeLoad v₀ y' a b = edgeLoad v₀ y a b +
            (if (a ∈ T_cut v₀ u ↔ b ∉ T_cut v₀ u) then δ else 0) -
            (if (a ∈ Sstar ↔ b ∉ Sstar) then δ else 0) := by
          simp only [edgeLoad, y']
          let Filt := Finset.univ.filter (fun S' : Finset V => IsCut v₀ S' ∧ (a ∈ S' ↔ b ∉ S'))
          change (∑ S' ∈ Filt, (y S' + (if S' = T_cut v₀ u then δ else 0) - (if S' = Sstar then δ else 0))) =
            (∑ S' ∈ Filt, y S') + (if (a ∈ T_cut v₀ u ↔ b ∉ T_cut v₀ u) then δ else 0) -
            (if (a ∈ Sstar ↔ b ∉ Sstar) then δ else 0)
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
          have h1 : (T_cut v₀ u ∈ Filt) ↔ (a ∈ T_cut v₀ u ↔ b ∉ T_cut v₀ u) := by
            simp only [Filt, Finset.mem_filter, Finset.mem_univ, true_and]
            exact and_iff_right hcut
          have h2 : (Sstar ∈ Filt) ↔ (a ∈ Sstar ↔ b ∉ Sstar) := by
            simp only [Filt, Finset.mem_filter, Finset.mem_univ, true_and]
            exact and_iff_right hScut
          simp [h1, h2]
        change edgeLoad v₀ y' a b ≤ w a b
        rw [hload_eq]
        by_cases hT : (a ∈ T_cut v₀ u ↔ b ∉ T_cut v₀ u)
        · have huv := (crosses_T_cut_iff v₀ u a b hab).mp hT
          have hsym_load : edgeLoad v₀ y a b = edgeLoad v₀ y b a := edgeLoad_symm v₀ y a b
          rcases huv with hua | hub
          · by_cases hbE : b ∈ E_tight
            · have hSc : a ∈ Sstar ↔ b ∉ Sstar := by rw [← hua]; exact hS_cov b hbE
              simp [hT, hSc]
              exact hy_F.1.2 a b hab
            · have hδ_le : δ ≤ w a b - edgeLoad v₀ y a b := by
                rw [← hua]
                exact Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(hua ▸ hab).symm, Finset.mem_univ _⟩, hbE⟩, rfl⟩))
              by_cases hSc : a ∈ Sstar ↔ b ∉ Sstar <;> simp [hT, hSc] <;> linarith
          · by_cases haE : a ∈ E_tight
            · have hSc : b ∈ Sstar ↔ a ∉ Sstar := by rw [← hub]; exact hS_cov a haE
              have hSc' : a ∈ Sstar ↔ b ∉ Sstar :=
                ⟨fun ha hb => (hSc.mp hb) ha, fun hb => by_contra fun ha => absurd (hSc.mpr ha) hb⟩
              simp [hT, hSc']
              exact hy_F.1.2 a b hab
            · have hδ_le : δ ≤ w b a - edgeLoad v₀ y b a := by
                rw [← hub]
                exact Finset.min'_le _ _ (Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hub ▸ hab, Finset.mem_univ _⟩, haE⟩, rfl⟩))
              rw [hwsym a b, hsym_load]
              by_cases hSc : a ∈ Sstar ↔ b ∉ Sstar <;> simp [hT, hSc] <;> linarith
        · simp only [hT, ↓reduceIte, add_zero]
          have hsub : edgeLoad v₀ y a b - (if a ∈ Sstar ↔ b ∉ Sstar then δ else 0) ≤ edgeLoad v₀ y a b := by
            split_ifs <;> linarith
          exact le_trans hsub (hy_F.1.2 a b hab)
      · by_cases hS : S' = Sstar
        · rw [hS]
          simp only [y', if_neg hSne, ↓reduceIte, add_zero]
          have hδ_le : δ ≤ y Sstar := Finset.min'_le _ _ (Finset.mem_union_left _ (by simp))
          have hlb_le : lb Sstar ≤ 0 := by
            simp only [lb, if_pos hScut]
            split_ifs
            · exact min_le_right _ _
            · exact le_rfl
          linarith
        · have hge : y S' ≤ y' S' := by
            simp only [y', if_neg hS, sub_zero]
            split_ifs <;> linarith
          exact le_trans (hy_F.2.1 S' hS') hge
      · have hne1 : S' ≠ T_cut v₀ u := fun h => hS' (h ▸ hcut)
        have hne2 : S' ≠ Sstar := fun h => hS' (h ▸ hScut)
        simp only [y', if_neg hne1, if_neg hne2, add_zero, sub_zero]
        exact hy_F.2.2 S' hS'
    have hy'_obj : obj v₀ y' = obj v₀ y := by
      simp only [obj, y', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
      have hm1 : T_cut v₀ u ∈ Finset.univ.filter (fun S' : Finset V => IsCut v₀ S') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut⟩
      have hm2 : Sstar ∈ Finset.univ.filter (fun S' : Finset V => IsCut v₀ S') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScut⟩
      simp only [hm1, hm2, ↓reduceIte]
      ring
    have hy'_neg : negDef y' < negDef y := by
      let Trivs := Finset.univ.filter (fun S' : Finset V => IsCut v₀ S' ∧ IsTrivial S')
      have hm1 : T_cut v₀ u ∈ Trivs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut, htriv⟩
      have hδ_le_u : δ ≤ -y (T_cut v₀ u) := Finset.min'_le _ _ (Finset.mem_union_left _ (by simp))
      have hterm_u : max (-y' (T_cut v₀ u)) 0 < max (-y (T_cut v₀ u)) 0 := by
        simp only [y', ↓reduceIte, if_neg hSne.symm, sub_zero]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        linarith
      have hterm_other : ∀ S' ∈ Trivs.erase (T_cut v₀ u), max (-y' S') 0 ≤ max (-y S') 0 := by
        intro S' hS'
        have hne : S' ≠ T_cut v₀ u := Finset.ne_of_mem_erase hS'
        by_cases hS : S' = Sstar
        · rw [hS]
          simp only [y', if_neg hSne, ↓reduceIte, add_zero]
          have hδ_le : δ ≤ y Sstar := Finset.min'_le _ _ (Finset.mem_union_left _ (by simp))
          rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        · simp only [y', if_neg hne, if_neg hS, add_zero, sub_zero]
          exact le_rfl
      simp only [negDef]
      rw [← Finset.add_sum_erase Trivs _ hm1, ← Finset.add_sum_erase Trivs _ hm1]
      have hsum_le : ∑ S' ∈ Trivs.erase (T_cut v₀ u), max (-y' S') 0 ≤
          ∑ S' ∈ Trivs.erase (T_cut v₀ u), max (-y S') 0 :=
        Finset.sum_le_sum hterm_other
      linarith
    have h1 : y' ∈ S1 := ⟨hy'_F, hy'_obj.trans hy_obj_max⟩
    exact absurd (hy_neg_min ▸ hy2_min h1) (not_le_of_gt hy'_neg)
  -- Define K(S) = side of S not containing u
  let K : Finset V → Finset V := fun S' => if u ∈ S' then Finset.univ \ S' else S'
  have hK_cross : ∀ (S' : Finset V) (x : V), (u ∈ S' ↔ x ∉ S') ↔ x ∈ K S' := by
    intro S' x
    simp only [K]
    split_ifs with hu
    · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hu, true_iff]
    · simp only [hu, false_iff, not_not]
  have hK_lam : ∀ A B : Finset V, IsCut v₀ A → IsCut v₀ B → ¬ IsTrivial A → ¬ IsTrivial B →
      0 < y A → 0 < y B → K A ⊆ K B ∨ K B ⊆ K A ∨ Disjoint (K A) (K B) := by
    intro A B hAc hBc hAnt hBnt hyA hyB
    have hlam := hlaminar A B hAc hBc hAnt hBnt hyA hyB
    simp only [K]
    split_ifs with huA huB huB
    · rcases hlam with hAB | hBA | hdisj
      · right; left; exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hAB
      · left; exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hBA
      · exfalso; exact Finset.disjoint_left.mp hdisj huA huB
    · rcases hlam with hAB | hBA | hdisj
      · exfalso; exact huB (hAB huA)
      · right; right; exact Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx1).2 (hBA hx2)
      · right; left; exact Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj.symm⟩
    · rcases hlam with hAB | hBA | hdisj
      · right; right; exact Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp hx2).2 (hAB hx1)
      · exfalso; exact huA (hBA huB)
      · left; exact Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hdisj⟩
    · exact hlam
  -- Check if any non-trivial cut S* with y S* > 0 has E_tight ⊆ K S*
  by_cases hcov : ∃ Sstar : Finset V, IsCut v₀ Sstar ∧ ¬ IsTrivial Sstar ∧ 0 < y Sstar ∧ E_tight ⊆ K Sstar
  · rcases hcov with ⟨Sstar, hSc, hSnt, hyS, hSK⟩
    have hSne : Sstar ≠ T_cut v₀ u := fun h => hSnt (h ▸ isTrivial_T v₀ u)
    exact hshift_to Sstar hSc hSne hyS (fun x hx => (hK_cross Sstar x).mpr (hSK hx))
  -- Otherwise, find two tight neighbors a, b (or single neighbor a with y(T_a) ≤ 0)
  have hno_pair : ∃ a ∈ E_tight, ∃ b ∈ E_tight, a ≠ b ∧
      ∀ S' : Finset V, IsCut v₀ S' → ¬ IsTrivial S' → 0 < y S' → ¬ (a ∈ K S' ∧ b ∈ K S') := by
    obtain ⟨a, haE⟩ := hEtight_ne
    have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp haE).1).1
    let Cands := Finset.univ.filter (fun S' : Finset V =>
      IsCut v₀ S' ∧ ¬ IsTrivial S' ∧ 0 < y S' ∧ a ∈ K S')
    by_cases hCempty : Cands = ∅
    · have h_not_only_a : ∃ b ∈ E_tight, b ≠ a := by
        by_contra honly
        push Not at honly
        have hTa_ne : T_cut v₀ a ≠ T_cut v₀ u := fun h => hau (T_cut_inj v₀ hcard4 h)
        by_cases hyTa : 0 < y (T_cut v₀ a)
        · exact hshift_to (T_cut v₀ a) (isCut_T v₀ a heven) hTa_ne hyTa fun x hx => by
            have hxa : x = a := honly x hx
            rw [hxa]
            exact (crosses_T_cut_iff v₀ a u a hau.symm).mpr (Or.inr rfl)
        · rw [not_lt] at hyTa
          have hload_eq : edgeLoad v₀ y u a = y (T_cut v₀ u) + y (T_cut v₀ a) +
              ∑ S' ∈ Finset.univ.filter (fun S' : Finset V =>
                IsCut v₀ S' ∧ ¬ IsTrivial S' ∧ (u ∈ S' ↔ a ∉ S')), y S' := by
            simp only [edgeLoad]
            let Filt := Finset.univ.filter (fun S' : Finset V => IsCut v₀ S' ∧ (u ∈ S' ↔ a ∉ S'))
            let TrivFilt := Filt.filter (fun S' => IsTrivial S')
            let NonTrivFilt := Filt.filter (fun S' => ¬ IsTrivial S')
            have hsplit := Finset.sum_filter_add_sum_filter_not Filt (fun S' => IsTrivial S') (f := y)
            have hT_eq : TrivFilt = {T_cut v₀ u, T_cut v₀ a} := by
              ext S'
              simp only [TrivFilt, Filt, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨hS'c, hS'cross⟩, hS'triv⟩
                obtain ⟨v, rfl⟩ := trivial_eq_T_cut v₀ hS'c hS'triv
                rcases (crosses_T_cut_iff v₀ v u a hau.symm).mp hS'cross with rfl | rfl <;> simp
              · rintro (rfl | rfl)
                · exact ⟨⟨hcut, (crosses_T_cut_iff v₀ u u a hau.symm).mpr (Or.inl rfl)⟩, isTrivial_T v₀ u⟩
                · exact ⟨⟨isCut_T v₀ a heven, (crosses_T_cut_iff v₀ a u a hau.symm).mpr (Or.inr rfl)⟩, isTrivial_T v₀ a⟩
            have hNT_eq : NonTrivFilt = Finset.univ.filter (fun S' : Finset V =>
                IsCut v₀ S' ∧ ¬ IsTrivial S' ∧ (u ∈ S' ↔ a ∉ S')) := by
              ext S'; simp only [NonTrivFilt, Filt, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
            have htriv_sum : ∑ S' ∈ TrivFilt, y S' = y (T_cut v₀ u) + y (T_cut v₀ a) := by
              rw [hT_eq, Finset.sum_pair hTa_ne.symm]
            change ∑ S' ∈ Filt, y S' = _
            rw [← hsplit]
            change ∑ S' ∈ TrivFilt, y S' + ∑ S' ∈ NonTrivFilt, y S' = _
            rw [htriv_sum, hNT_eq]
          have hsum_nonneg : 0 ≤ edgeLoad v₀ y u a := by
            have := (Finset.mem_filter.mp haE).2
            linarith [w_nonneg w hw0 hwsym hwtri u a]
          have hNT_zero : ∑ S' ∈ Finset.univ.filter (fun S' : Finset V =>
              IsCut v₀ S' ∧ ¬ IsTrivial S' ∧ (u ∈ S' ↔ a ∉ S')), y S' = 0 := by
            refine Finset.sum_eq_zero fun S' hS' => ?_
            have hS'm := Finset.mem_filter.mp hS'
            have hy0 := hy_F.1.1 S' hS'm.2.1 hS'm.2.2.1
            by_contra hne0
            have hypos : 0 < y S' := lt_of_le_of_ne hy0 (Ne.symm hne0)
            have hmemC : S' ∈ Cands := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hS'm.2.1, hS'm.2.2.1, hypos, (hK_cross S' a).mp hS'm.2.2.2⟩
            rw [hCempty] at hmemC
            exact Finset.notMem_empty _ hmemC
          rw [hNT_zero, add_zero] at hload_eq
          linarith
      rcases h_not_only_a with ⟨b, hbE, hba⟩
      refine ⟨a, haE, b, hbE, hba.symm, fun S' hS'c hS'nt hyS' ⟨haK, _⟩ => ?_⟩
      have hmemC : S' ∈ Cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'c, hS'nt, hyS', haK⟩
      rw [hCempty] at hmemC
      exact Finset.notMem_empty _ hmemC
    · obtain ⟨S1, hS1m, hS1max⟩ := Cands.exists_max_image (fun S' => (K S').card)
        (Finset.nonempty_iff_ne_empty.mpr hCempty)
      have hS1p := Finset.mem_filter.mp hS1m
      have hnot_cov1 : ¬ (E_tight ⊆ K S1) := fun hsub =>
        hcov ⟨S1, hS1p.2.1, hS1p.2.2.1, hS1p.2.2.2.1, hsub⟩
      rw [Finset.not_subset] at hnot_cov1
      rcases hnot_cov1 with ⟨b, hbE, hbK⟩
      have hba : a ≠ b := fun h => hbK (h ▸ hS1p.2.2.2.2)
      refine ⟨a, haE, b, hbE, hba, fun S' hS'c hS'nt hyS' ⟨haK, hbK'⟩ => ?_⟩
      have hlam := hK_lam S1 S' hS1p.2.1 hS'c hS1p.2.2.1 hS'nt hS1p.2.2.2.1 hyS'
      rcases hlam with h1 | h2 | hdisj
      · have hmemC : S' ∈ Cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS'c, hS'nt, hyS', haK⟩
        have hcle := hS1max S' hmemC
        have heq := Finset.eq_of_subset_of_card_le h1 hcle
        exact hbK (heq ▸ hbK')
      · exact hbK (h2 hbK')
      · exact Finset.disjoint_left.mp hdisj hS1p.2.2.2.2 haK
  rcases hno_pair with ⟨a, haE, b, hbE, hab, hnoS⟩
  have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp haE).1).1
  have hbu : b ≠ u := (Finset.mem_erase.mp (Finset.mem_filter.mp hbE).1).1
  have hwa : edgeLoad v₀ y u a = w u a := (Finset.mem_filter.mp haE).2
  have hwb : edgeLoad v₀ y u b = w u b := (Finset.mem_filter.mp hbE).2
  have hwab : edgeLoad v₀ y a b ≤ w a b := hy_F.1.2 a b hab
  have htri : 0 ≤ w u a + w u b - w a b := by linarith [hwtri a u b, hwsym a u, hwsym b u]
  have hcomb : edgeLoad v₀ y u a + edgeLoad v₀ y u b - edgeLoad v₀ y a b ≤ 2 * y (T_cut v₀ u) := by
    simp only [edgeLoad]
    have hfilt_eq : ∀ x z : V, x ≠ z →
        (∑ S' ∈ Finset.univ.filter (fun S' : Finset V => IsCut v₀ S' ∧ (x ∈ S' ↔ z ∉ S')), y S') =
        ∑ S' ∈ Finset.univ.filter (fun S' : Finset V => IsCut v₀ S'),
          if (x ∈ S' ↔ z ∉ S') then y S' else 0 := by
      intro x z _
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S' _ => ?_
      by_cases h1 : IsCut v₀ S' <;> by_cases h2 : (x ∈ S' ↔ z ∉ S') <;> simp [h1, h2]
    rw [hfilt_eq u a hau.symm, hfilt_eq u b hbu.symm, hfilt_eq a b hab]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    have hTmem : T_cut v₀ u ∈ Finset.univ.filter (fun S' : Finset V => IsCut v₀ S') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut⟩
    rw [← Finset.add_sum_erase _ _ hTmem]
    have hTu_val : ((if u ∈ T_cut v₀ u ↔ a ∉ T_cut v₀ u then y (T_cut v₀ u) else 0) +
        (if u ∈ T_cut v₀ u ↔ b ∉ T_cut v₀ u then y (T_cut v₀ u) else 0) -
        (if a ∈ T_cut v₀ u ↔ b ∉ T_cut v₀ u then y (T_cut v₀ u) else 0)) = 2 * y (T_cut v₀ u) := by
      have h1 := (crosses_T_cut_iff v₀ u u a hau.symm).mpr (Or.inl rfl)
      have h2 := (crosses_T_cut_iff v₀ u u b hbu.symm).mpr (Or.inl rfl)
      have h3 : ¬ (a ∈ T_cut v₀ u ↔ b ∉ T_cut v₀ u) := by
        rw [crosses_T_cut_iff v₀ u a b hab]
        rintro (rfl | rfl) <;> contradiction
      rw [if_pos h1, if_pos h2, if_neg h3]
      ring
    have hrest_zero : ∑ S' ∈ (Finset.univ.filter (fun S' : Finset V => IsCut v₀ S')).erase (T_cut v₀ u),
        ((if u ∈ S' ↔ a ∉ S' then y S' else 0) + (if u ∈ S' ↔ b ∉ S' then y S' else 0) -
          (if a ∈ S' ↔ b ∉ S' then y S' else 0)) ≤ 0 := by
      refine Finset.sum_nonpos fun S' hS' => ?_
      have hS'm := Finset.mem_filter.mp (Finset.mem_of_mem_erase hS')
      have hS'ne : S' ≠ T_cut v₀ u := Finset.ne_of_mem_erase hS'
      by_cases hS'triv : IsTrivial S'
      · obtain ⟨v, rfl⟩ := trivial_eq_T_cut v₀ hS'm.2 hS'triv
        have hvu : v ≠ u := fun h => hS'ne (h ▸ rfl)
        by_cases hva : v = a
        · rw [hva]
          have h1 := (crosses_T_cut_iff v₀ a u a hau.symm).mpr (Or.inr rfl)
          have h2 : ¬ (u ∈ T_cut v₀ a ↔ b ∉ T_cut v₀ a) := by
            rw [crosses_T_cut_iff v₀ a u b hbu.symm]; rintro (rfl | rfl) <;> contradiction
          have h3 := (crosses_T_cut_iff v₀ a a b hab).mpr (Or.inl rfl)
          rw [if_pos h1, if_neg h2, if_pos h3]; linarith
        · by_cases hvb : v = b
          · rw [hvb]
            have h1 : ¬ (u ∈ T_cut v₀ b ↔ a ∉ T_cut v₀ b) := by
              rw [crosses_T_cut_iff v₀ b u a hau.symm]; rintro (rfl | rfl) <;> contradiction
            have h2 := (crosses_T_cut_iff v₀ b u b hbu.symm).mpr (Or.inr rfl)
            have h3 := (crosses_T_cut_iff v₀ b a b hab).mpr (Or.inr rfl)
            rw [if_neg h1, if_pos h2, if_pos h3]; linarith
          · have h1 : ¬ (u ∈ T_cut v₀ v ↔ a ∉ T_cut v₀ v) := by
              rw [crosses_T_cut_iff v₀ v u a hau.symm]; rintro (rfl | rfl) <;> contradiction
            have h2 : ¬ (u ∈ T_cut v₀ v ↔ b ∉ T_cut v₀ v) := by
              rw [crosses_T_cut_iff v₀ v u b hbu.symm]; rintro (rfl | rfl) <;> contradiction
            have h3 : ¬ (a ∈ T_cut v₀ v ↔ b ∉ T_cut v₀ v) := by
              rw [crosses_T_cut_iff v₀ v a b hab]; rintro (rfl | rfl) <;> contradiction
            rw [if_neg h1, if_neg h2, if_neg h3]; norm_num
      · have hy0 := hy_F.1.1 S' hS'm.2 hS'triv
        by_cases hypos : 0 < y S'
        · have hna : ¬ ((u ∈ S' ↔ a ∉ S') ∧ (u ∈ S' ↔ b ∉ S')) := by
            intro ⟨h1, h2⟩
            exact hnoS S' hS'm.2 hS'triv hypos ⟨(hK_cross S' a).mp h1, (hK_cross S' b).mp h2⟩
          by_cases huS : u ∈ S' <;> by_cases haS : a ∈ S' <;> by_cases hbS : b ∈ S' <;>
            simp [huS, haS, hbS] at hna ⊢ <;> linarith
        · have hyeq : y S' = 0 := le_antisymm (not_lt.mp hypos) hy0
          simp [hyeq]
    linarith
  linarith

end OMA.P_mo_332554

open OMA.S_mo_332554 OMA.P_mo_332554

theorem OMA.solution : type_of% @OMA.S_mo_332554.main := by
  classical
  intro V _ _ v₀ w heven hw0 hwsym hwtri
  let W : ℝ := ∑ p : V × V, |w p.1 p.2|
  let Fpos : Set (Finset V → ℝ) :=
    {y | Feasible v₀ w y ∧ (∀ S, IsCut v₀ S → 0 ≤ y S) ∧ (∀ S, ¬ IsCut v₀ S → y S = 0)}
  have hbox : Fpos ⊆ Set.pi Set.univ (fun _ => Set.Icc 0 W) := by
    intro y hy S _
    rw [Set.mem_Icc]
    by_cases hcut : IsCut v₀ S
    · refine ⟨hy.2.1 S hcut, ?_⟩
      have h1 : 1 ≤ S.card := by have := hcut.1; omega
      have hne_univ : (Finset.univ \ S).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h0
        have := Finset.sdiff_eq_empty_iff_subset.mp h0
        exact hcut.2 (this (Finset.mem_univ v₀))
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      obtain ⟨b, hb⟩ := hne_univ
      rw [Finset.mem_sdiff] at hb
      have hab : a ≠ b := fun h => hb.2 (h ▸ ha)
      have hed := hy.1.2 a b hab
      let Filt := Finset.univ.filter (fun S' : Finset V => IsCut v₀ S' ∧ (a ∈ S' ↔ b ∉ S'))
      have hSmem : S ∈ Filt := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcut, by simp [ha, hb.2]⟩
      have hy_le_w : y S ≤ w a b := by
        have hsingle : y S ≤ ∑ S' ∈ Filt, y S' :=
          Finset.single_le_sum (fun S' hS' => hy.2.1 S' (Finset.mem_filter.mp hS').2.1) hSmem
        exact le_trans hsingle hed
      have hwab : w a b ≤ W :=
        le_trans (le_abs_self _) (Finset.single_le_sum (f := fun p : V × V => |w p.1 p.2|)
          (fun p _ => abs_nonneg _) (Finset.mem_univ (a, b)))
      exact le_trans hy_le_w hwab
    · rw [hy.2.2 S hcut]
      exact ⟨le_rfl, Finset.sum_nonneg fun _ _ => abs_nonneg _⟩
  have hF_closed : IsClosed Fpos := by
    have h1 : IsClosed {y : Finset V → ℝ | ∀ S, IsCut v₀ S → ¬ IsTrivial S → 0 ≤ y S} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply S)
    have h2 : IsClosed {y : Finset V → ℝ | ∀ a b : V, a ≠ b →
        (∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ (a ∈ S ↔ b ∉ S)), y S) ≤ w a b} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le (continuous_finsetSum _ fun S _ => continuous_apply S) continuous_const
    have h3 : IsClosed {y : Finset V → ℝ | ∀ S, IsCut v₀ S → 0 ≤ y S} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply S)
    have h4 : IsClosed {y : Finset V → ℝ | ∀ S, ¬ IsCut v₀ S → y S = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply S) continuous_const
    convert ((h1.inter h2).inter h3).inter h4
    ext y
    simp only [Fpos, Feasible, edgeLoad, Set.mem_inter_iff, Set.mem_setOf_eq, and_assoc]
  have hF_compact : IsCompact Fpos :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hF_closed hbox
  have h0_mem : (0 : Finset V → ℝ) ∈ Fpos := by
    refine ⟨⟨fun _ _ _ => le_rfl, fun a b _ => ?_⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
    simp only [Pi.zero_apply, Finset.sum_const_zero]
    exact w_nonneg w hw0 hwsym hwtri a b
  have hobj_cont : Continuous (obj v₀) :=
    continuous_finsetSum _ fun S _ => continuous_apply S
  obtain ⟨yopt, hyopt_mem, hyopt_max⟩ := hF_compact.exists_isMaxOn ⟨0, h0_mem⟩ hobj_cont.continuousOn
  refine ⟨yopt, hyopt_mem.1, hyopt_mem.2.1, ?_⟩
  intro y' hy'
  obtain ⟨y_pos, hy_pos_feas, hy_pos_le, hy_pos_nonneg⟩ :=
    exists_opt_from v₀ w heven hw0 hwsym hwtri y' hy'
  let y_pos' : Finset V → ℝ := fun S => if IsCut v₀ S then y_pos S else 0
  have hy_pos'_mem : y_pos' ∈ Fpos := by
    refine ⟨⟨fun S hS ht => ?_, fun a b hab => ?_⟩, fun S hS => ?_, fun S hS => ?_⟩
    · simp only [y_pos', if_pos hS]; exact hy_pos_feas.1 S hS ht
    · have h1 : (∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ (a ∈ S ↔ b ∉ S)), y_pos' S) =
          ∑ S ∈ Finset.univ.filter (fun S : Finset V => IsCut v₀ S ∧ (a ∈ S ↔ b ∉ S)), y_pos S := by
        refine Finset.sum_congr rfl fun S hS => ?_
        exact if_pos (Finset.mem_filter.mp hS).2.1
      rw [h1]; exact hy_pos_feas.2 a b hab
    · simp only [y_pos', if_pos hS]; exact hy_pos_nonneg S hS
    · simp [y_pos', hS]
  have hy_pos'_obj : obj v₀ y_pos' = obj v₀ y_pos := by
    refine Finset.sum_congr rfl fun S hS => ?_
    exact if_pos (Finset.mem_filter.mp hS).2
  exact le_trans hy_pos_le (hy_pos'_obj ▸ hyopt_max hy_pos'_mem)
