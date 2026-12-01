import OMAStatements.S_mo_402670

namespace OMA.Proof_mo_402670

open OMA.S_mo_402670

private lemma le_foldr_min_iff (m s : ℕ) (L : List ℕ) :
    m ≤ L.foldr min s ↔ m ≤ s ∧ ∀ x ∈ L, m ≤ x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, le_min_iff, List.mem_cons, forall_eq_or_imp, ih]
    tauto

private lemma hookBase_add_ge {P R : Multiset ℕ} {p c : ℕ}
    (hR : ∀ q ∈ R, p ≤ q) :
    hookBase (R + P) p c = hookBase P p c := by
  simp only [hookBase, Multiset.filter_add]
  have hzero : R.filter (fun q => c ≤ q ∧ q < p) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [Multiset.mem_filter] at hq
    have := hR q hq.1
    omega
  rw [hzero, zero_add]

private lemma hookBase_self (Q : Multiset ℕ) (p : ℕ) :
    hookBase Q p p = 1 := by
  simp only [hookBase]
  have hzero : Q.filter (fun q => p ≤ q ∧ q < p) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [Multiset.mem_filter] at hq
    omega
  rw [hzero, Multiset.card_zero]
  omega

private lemma room_spec {s p : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p) (Q : Multiset ℕ) (m : ℕ) :
    (∀ c, 1 ≤ c → c ≤ p → ∀ r < m,
      hookBase Q p c + r ≠ s ∧ hookBase Q p c + r ≠ s + 1) ↔ m ≤ room s p Q := by
  unfold room
  rw [le_foldr_min_iff]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    have hself := h p hp le_rfl
    have hb1 : hookBase Q p p = 1 := hookBase_self Q p
    have hm_le_s1 : m ≤ s - 1 := by
      by_contra hlt
      push Not at hlt
      have hr : s - 1 < m := hlt
      have hbad := hself (s - 1) hr
      rw [hb1] at hbad
      omega
    refine ⟨by omega, fun j hj => ?_⟩
    set b := hookBase Q p (j + 1)
    have hc := h (j + 1) (by omega) (by omega)
    by_cases hb : b ≤ s + 1
    · rw [if_pos hb]
      by_contra hlt
      push Not at hlt
      by_cases hbs : b ≤ s
      · have hbad := hc (s - b) hlt
        omega
      · have hbeq : b = s + 1 := by omega
        have hbad := hc 0 (by omega)
        omega
    · rw [if_neg hb]
      omega
  · rintro ⟨hms, hmap⟩ c hc1 hcp r hr
    have hj_mem : c - 1 < p := by omega
    have hbound := hmap (c - 1) hj_mem
    rw [show c - 1 + 1 = c by omega] at hbound
    by_cases hb : hookBase Q p c ≤ s + 1
    · rw [if_pos hb] at hbound
      omega
    · rw [if_neg hb] at hbound
      omega

private lemma no_large_part {s : ℕ} (hs : 1 ≤ s) {P : Multiset ℕ} (hP : IsBinaryCore s P)
    {p : ℕ} (hp : p ∈ P) :
    ∃ j < Nat.log 2 (2 * s - 1) + 1, p = 2 ^ j := by
  rcases hP.1 p hp with ⟨i, rfl⟩
  refine ⟨i, ?_, rfl⟩
  by_contra hle
  push Not at hle
  have hlog : 2 * s - 1 < 2 ^ (Nat.log 2 (2 * s - 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) (2 * s - 1)
  have hpow_le : 2 ^ (Nat.log 2 (2 * s - 1) + 1) ≤ 2 ^ i :=
    Nat.pow_le_pow_right (by norm_num) hle
  have hp_ge : 2 * s ≤ 2 ^ i := by omega
  have hi_pos : 1 ≤ i := by
    by_contra hi0
    have : i = 0 := by omega
    subst this
    omega
  set half := 2 ^ (i - 1)
  have h2half : 2 ^ i = 2 * half := by
    rw [show i = (i - 1) + 1 by omega, pow_succ']
  have hs_le_half : s ≤ half := by omega
  set c := 2 ^ i - s + 1
  have hc1 : 1 ≤ c := by omega
  have hcp : c ≤ 2 ^ i := by omega
  have hhalf_lt_c : half < c := by omega
  have hzero : P.filter (fun q => c ≤ q ∧ q < 2 ^ i) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [Multiset.mem_filter] at hq
    rcases hP.1 q hq.1 with ⟨j, rfl⟩
    have hj1 : 2 ^ (i - 1) < 2 ^ j := lt_of_lt_of_le hhalf_lt_c hq.2.1
    have hj2 : 2 ^ j < 2 ^ i := hq.2.2
    have hlt1 : i - 1 < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hj1
    have hlt2 : j < i := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hj2
    omega
  have hhb : hookBase P (2 ^ i) c = s := by
    simp only [hookBase, hzero, Multiset.card_zero]
    omega
  have hr : 0 < P.count (2 ^ i) := Multiset.count_pos.mpr hp
  have hcore := hP.2 (2 ^ i) hp c hc1 hcp 0 hr
  rw [hhb, add_zero] at hcore
  exact hcore.1 rfl

private def Ext (s d i : ℕ) (Q : Multiset ℕ) : Set (Multiset ℕ) :=
  {R : Multiset ℕ |
    (∀ p ∈ R, ∃ j, i ≤ j ∧ j < i + d ∧ p = 2 ^ j) ∧
    (∀ p ∈ R, ∀ c, 1 ≤ c → c ≤ p → ∀ r < (R + Q).count p,
      hookBase (R + Q) p c + r ≠ s ∧ hookBase (R + Q) p c + r ≠ s + 1)}

private lemma ext_zero_eq (s i : ℕ) (Q : Multiset ℕ) :
    Ext s 0 i Q = {0} := by
  ext R
  simp only [Ext, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hR, _⟩
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro p hp
    rcases hR p hp with ⟨j, hj1, hj2, _⟩
    omega
  · rintro rfl
    simp

private lemma ext_succ_eq {s : ℕ} (hs : 1 ≤ s) (d i : ℕ) (Q : Multiset ℕ)
    (hQ : ∀ q ∈ Q, q < 2 ^ i) :
    Ext s (d + 1) i Q =
      ⋃ m ∈ (Finset.range (room s (2 ^ i) Q + 1) : Finset ℕ),
        (fun R' => Multiset.replicate m (2 ^ i) + R') ''
          Ext s d (i + 1) (Multiset.replicate m (2 ^ i) + Q) := by
  ext R
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_image, exists_prop]
  constructor
  · intro hR
    set p0 := 2 ^ i
    set m := R.count p0
    set R' := R.filter (· ≠ p0)
    have hR_split : R = Multiset.replicate m p0 + R' := by
      ext q
      by_cases hq : q = p0
      · subst hq
        simp [m, R']
      · simp only [Multiset.count_add, Multiset.count_replicate, if_neg (Ne.symm hq), zero_add,
          R', Multiset.count_filter, if_pos hq]
    have hR'_supp : ∀ p ∈ R', ∃ j, i + 1 ≤ j ∧ j < i + 1 + d ∧ p = 2 ^ j := by
      intro p hp
      have hpR : p ∈ R := (Multiset.mem_filter.mp hp).1
      have hpne : p ≠ p0 := (Multiset.mem_filter.mp hp).2
      rcases hR.1 p hpR with ⟨j, hj1, hj2, hjp⟩
      have hj_ne : j ≠ i := by
        intro hji
        apply hpne
        rw [hjp, hji]
      exact ⟨j, by omega, by omega, hjp⟩
    have hR_ge : ∀ p ∈ R, p0 ≤ p := by
      intro p hp
      rcases hR.1 p hp with ⟨j, hj1, _, rfl⟩
      exact Nat.pow_le_pow_right (by norm_num) hj1
    have hQ_not_p0 : Q.count p0 = 0 := by
      rw [Multiset.count_eq_zero]
      intro hp0
      have := hQ p0 hp0
      omega
    have hm_le : m ≤ room s p0 Q := by
      rw [← room_spec hs (Nat.one_le_pow i 2 (by norm_num)) Q m]
      intro c hc1 hcp r hr
      have hm_pos : 0 < m := by omega
      have hp0_mem : p0 ∈ R := Multiset.count_pos.mp hm_pos
      have hcnt : (R + Q).count p0 = m := by
        rw [Multiset.count_add, hQ_not_p0, add_zero]
      have hhb : hookBase (R + Q) p0 c = hookBase Q p0 c := hookBase_add_ge hR_ge
      rw [← hhb]
      exact hR.2 p0 hp0_mem c hc1 hcp r (by rw [hcnt]; exact hr)
    refine ⟨m, by omega, R', ⟨hR'_supp, ?_⟩, hR_split.symm⟩
    intro p hp c hc1 hcp r hr
    have hpR : p ∈ R := (Multiset.mem_filter.mp hp).1
    have hsum_eq : R' + (Multiset.replicate m p0 + Q) = R + Q := by
      rw [← add_assoc, add_comm R' (Multiset.replicate m p0), ← hR_split]
    rw [hsum_eq] at hr ⊢
    exact hR.2 p hpR c hc1 hcp r hr
  · rintro ⟨m, hm, R', hR', rfl⟩
    set p0 := 2 ^ i
    have hR'_ge : ∀ p ∈ R', 2 ^ (i + 1) ≤ p := by
      intro p hp
      rcases hR'.1 p hp with ⟨j, hj1, _, rfl⟩
      exact Nat.pow_le_pow_right (by norm_num) hj1
    have hsupp : ∀ p ∈ Multiset.replicate m p0 + R', ∃ j, i ≤ j ∧ j < i + (d + 1) ∧ p = 2 ^ j := by
      intro p hp
      rcases Multiset.mem_add.mp hp with hp1 | hp2
      · rw [Multiset.mem_replicate] at hp1
        exact ⟨i, le_rfl, by omega, hp1.2⟩
      · rcases hR'.1 p hp2 with ⟨j, hj1, hj2, rfl⟩
        exact ⟨j, by omega, by omega, rfl⟩
    refine ⟨hsupp, ?_⟩
    intro p hp c hc1 hcp r hr
    have hsum_eq : Multiset.replicate m p0 + R' + Q = R' + (Multiset.replicate m p0 + Q) := by
      abel
    rw [hsum_eq] at hr ⊢
    by_cases hp0 : p = p0
    · subst hp0
      have hR'_not : R'.count p0 = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        have := hR'_ge p0 hmem
        have hlt : p0 < 2 ^ (i + 1) := by
          dsimp [p0]; rw [pow_succ]; omega
        omega
      have hQ_not : Q.count p0 = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        have := hQ p0 hmem
        omega
      have hcnt : (R' + (Multiset.replicate m p0 + Q)).count p0 = m := by
        rw [Multiset.count_add, Multiset.count_add, hR'_not, hQ_not, Multiset.count_replicate,
          if_pos rfl, zero_add, add_zero]
      rw [hcnt] at hr
      have hge_all : ∀ q ∈ R' + Multiset.replicate m p0, p0 ≤ q := by
        intro q hq
        rcases Multiset.mem_add.mp hq with hq1 | hq2
        · have := hR'_ge q hq1
          have : p0 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · rw [(Multiset.mem_replicate.mp hq2).2]
      have hhb : hookBase (R' + (Multiset.replicate m p0 + Q)) p0 c = hookBase Q p0 c := by
        rw [← add_assoc]
        exact hookBase_add_ge hge_all
      rw [hhb]
      have hm_le_room : m ≤ room s p0 Q := Nat.lt_succ_iff.mp hm
      have hroom := (room_spec hs (Nat.one_le_pow i 2 (by norm_num)) Q m).mpr hm_le_room
      exact hroom c hc1 hcp r hr
    · have hpR' : p ∈ R' := by
        rcases Multiset.mem_add.mp hp with h1 | h2
        · exfalso; exact hp0 (Multiset.mem_replicate.mp h1).2
        · exact h2
      exact hR'.2 p hpR' c hc1 hcp r hr

private lemma ncard_biUnion_finset_eq {α : Type*} (S : Finset ℕ) (f : ℕ → Set α)
    (hfin : ∀ m ∈ S, (f m).Finite)
    (hdisj : (S : Set ℕ).PairwiseDisjoint f) :
    (⋃ m ∈ S, f m).ncard = ∑ m ∈ S, (f m).ncard := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ m ∈ S, f m) := by
      rw [Set.disjoint_iUnion₂_right]
      intro m hm
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hm)) (fun h => ha (h ▸ hm))
    have hfin_S : (⋃ m ∈ S, f m).Finite :=
      (Finset.finite_toSet S).biUnion fun m hm => hfin m (Finset.mem_insert_of_mem hm)
    rw [Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a S)) hfin_S]
    congr 1
    exact ih (fun m hm => hfin m (Finset.mem_insert_of_mem hm))
      (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a S)))

private lemma sum_range_eq_list_sum (N : ℕ) (f : ℕ → ℕ) :
    ∑ m ∈ Finset.range N, f m = ((List.range N).map f).sum := by
  induction N with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, List.range_succ, ih]

private lemma ext_finite_and_ncard {s : ℕ} (hs : 1 ≤ s) (d i : ℕ) (Q : Multiset ℕ)
    (hQ : ∀ q ∈ Q, q < 2 ^ i) :
    (Ext s d i Q).Finite ∧ (Ext s d i Q).ncard = countFrom s d i Q := by
  induction d generalizing i Q with
  | zero =>
    rw [ext_zero_eq]
    simp [countFrom]
  | succ d ih =>
    rw [ext_succ_eq hs d i Q hQ]
    have hchild : ∀ m ∈ Finset.range (room s (2 ^ i) Q + 1),
        (Ext s d (i + 1) (Multiset.replicate m (2 ^ i) + Q)).Finite ∧
        (Ext s d (i + 1) (Multiset.replicate m (2 ^ i) + Q)).ncard =
          countFrom s d (i + 1) (Multiset.replicate m (2 ^ i) + Q) := by
      intro m _
      apply ih (i + 1) (Multiset.replicate m (2 ^ i) + Q)
      intro q hq
      rcases Multiset.mem_add.mp hq with hq1 | hq2
      · rw [(Multiset.mem_replicate.mp hq1).2, pow_succ]
        have : 0 < 2 ^ i := Nat.pow_pos (by norm_num)
        omega
      · have := hQ q hq2
        rw [pow_succ]
        omega
    have hfin : (⋃ m ∈ (Finset.range (room s (2 ^ i) Q + 1) : Finset ℕ),
        (fun R' => Multiset.replicate m (2 ^ i) + R') ''
          Ext s d (i + 1) (Multiset.replicate m (2 ^ i) + Q)).Finite := by
      refine (Finset.finite_toSet _).biUnion fun m hm => ?_
      exact (hchild m hm).1.image _
    refine ⟨hfin, ?_⟩
    have hdisj : (Finset.range (room s (2 ^ i) Q + 1) : Set ℕ).PairwiseDisjoint
        (fun m => (fun R' => Multiset.replicate m (2 ^ i) + R') ''
          Ext s d (i + 1) (Multiset.replicate m (2 ^ i) + Q)) := by
      intro m1 _ m2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro R ⟨R1, hR1, rfl⟩ ⟨R2, hR2, heq⟩
      have hcnt1 : (Multiset.replicate m1 (2 ^ i) + R1).count (2 ^ i) = m1 := by
        have hnot : R1.count (2 ^ i) = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          rcases hR1.1 (2 ^ i) hmem with ⟨j, hj1, _, hpow⟩
          have hlt : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        simp [Multiset.count_add, hnot]
      have hcnt2 : (Multiset.replicate m2 (2 ^ i) + R2).count (2 ^ i) = m2 := by
        have hnot : R2.count (2 ^ i) = 0 := by
          rw [Multiset.count_eq_zero]
          intro hmem
          rcases hR2.1 (2 ^ i) hmem with ⟨j, hj1, _, hpow⟩
          have hlt : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) (by omega)
          omega
        simp [Multiset.count_add, hnot]
      dsimp only at heq
      rw [← heq] at hcnt1
      exact hne (hcnt1.symm.trans hcnt2)
    rw [ncard_biUnion_finset_eq (Finset.range (room s (2 ^ i) Q + 1)) _
      (fun m hm => (hchild m hm).1.image _) hdisj]
    have hcard_eq : ∀ m ∈ Finset.range (room s (2 ^ i) Q + 1),
        ((fun R' => Multiset.replicate m (2 ^ i) + R') ''
          Ext s d (i + 1) (Multiset.replicate m (2 ^ i) + Q)).ncard =
        countFrom s d (i + 1) (Multiset.replicate m (2 ^ i) + Q) := by
      intro m hm
      rw [Set.ncard_image_of_injective _ (add_right_injective _), (hchild m hm).2]
    rw [Finset.sum_congr rfl hcard_eq, sum_range_eq_list_sum]
    rfl

private lemma total_eq_ncard {s : ℕ} (hs : 1 ≤ s) :
    {P : Multiset ℕ | IsBinaryCore s P}.ncard = total s := by
  have hset : {P : Multiset ℕ | IsBinaryCore s P} = Ext s (Nat.log 2 (2 * s - 1) + 1) 0 0 := by
    ext P
    simp only [Set.mem_ofPred_eq, Ext, add_zero, zero_le, true_and]
    constructor
    · intro hP
      refine ⟨fun p hp => ?_, hP.2⟩
      simpa only [zero_add] using no_large_part hs hP hp
    · rintro ⟨hsupp, hcore⟩
      refine ⟨fun p hp => ?_, hcore⟩
      rcases hsupp p hp with ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
  rw [hset, total]
  exact (ext_finite_and_ncard hs (Nat.log 2 (2 * s - 1) + 1) 0 0 (fun _ h => absurd h (Multiset.notMem_zero _))).2

end OMA.Proof_mo_402670

theorem OMA.solution : type_of% @OMA.S_mo_402670.main := by
  refine ⟨fun s hs => OMA.Proof_mo_402670.total_eq_ncard hs, ?_⟩
  rfl
