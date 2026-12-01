import OMAStatements.S_mo_408765

open OMA.S_mo_408765 Finset

section Helpers

private def descSet {w : ℕ} (p : Tour w) : Finset (Fin (w + 1)) :=
  (Finset.univ.filter fun i : Fin w => p i.succ < p i.castSucc).image fun i => p i.castSucc

private lemma first_iff_descSet_subset {w : ℕ} (S : Finset (Fin (w + 1))) (p : Tour w) :
    First S p ↔ descSet p ⊆ S := by
  constructor
  · intro h x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    exact h i (Finset.mem_filter.mp hi).2
  · intro h i hi
    exact h (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)

private lemma second_iff_descSet_eq {w : ℕ} (B : Finset (Fin (w + 1))) (p : Tour w) :
    Second B p ↔ descSet p = B := by
  constructor
  · intro ⟨hlast, hiff⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact (hiff i).mp (Finset.mem_filter.mp hi).2
    · intro hx
      obtain ⟨j, rfl⟩ := p.surjective x
      by_cases hjl : j = Fin.last w
      · exfalso
        rw [hjl] at hx
        exact hlast hx
      · let i : Fin w := ⟨j.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2) (fun h => hjl (Fin.ext h))⟩
        have hij : i.castSucc = j := Fin.ext rfl
        rw [← hij] at hx ⊢
        exact Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff i).mpr hx⟩, rfl⟩
  · intro heq
    subst heq
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      have hcast : i.castSucc = Fin.last w := p.injective hi
      exact Fin.castSucc_ne_last i hcast
    · intro i
      constructor
      · intro hlt
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨j, hj, hij⟩
        have heqi : j = i := Fin.castSucc_injective w (p.injective hij)
        subst heqi
        exact (Finset.mem_filter.mp hj).2

private lemma powerset_neg_one_sum {α : Type*} [DecidableEq α] (A : Finset α) :
    ∑ T ∈ A.powerset, (-1 : ℤ) ^ T.card = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hsum : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card =
            - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ, mul_neg_one]
        rw [hsum, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
      · intro x hx y hy hxy
        have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hay : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        have h1 : (insert a x).erase a = (insert a y).erase a := congrArg (fun t => t.erase a) hxy
        simpa [Finset.erase_insert hax, Finset.erase_insert hay] using h1
    · rw [Finset.disjoint_left]
      intro T hT hTim
      rcases Finset.mem_image.mp hTim with ⟨x, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT (Finset.mem_insert_self a x))

private lemma neg_one_sub_pow {a b : ℕ} (hab : b ≤ a) :
    (-1 : ℤ) ^ (a - b) = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b := by
  have h1 : (-1 : ℤ) ^ a = (-1 : ℤ) ^ (a - b) * (-1 : ℤ) ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  rw [h1, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_408765.main := by
  intro w B
  constructor
  · intro p
    rw [second_iff_descSet_eq]
    simp_rw [first_iff_descSet_subset]
    constructor
    · rintro rfl
      refine ⟨descSet p, ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩, ?_⟩
      rintro S ⟨hSB, hDS⟩
      exact Finset.Subset.antisymm hSB hDS
    · rintro ⟨S, ⟨hSB, hDS⟩, huniq⟩
      have hDB : descSet p ⊆ B := hDS.trans hSB
      have h1 : descSet p = S := huniq (descSet p) ⟨hDB, Finset.Subset.refl _⟩
      have h2 : B = S := huniq B ⟨Finset.Subset.refl _, hDB⟩
      exact h1.trans h2.symm
  · classical
    have hcard_first : ∀ S : Finset (Fin (w + 1)),
        firstCount S = ∑ p : Tour w, if First S p then (1 : ℤ) else 0 := by
      intro S
      rw [firstCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      simp [Finset.sum_boole]
    have hcard_second : (Nat.card {p : Tour w // Second B p} : ℤ) =
        ∑ p : Tour w, if Second B p then (1 : ℤ) else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      simp [Finset.sum_boole]
    rw [hcard_second]
    simp_rw [hcard_first, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp_rw [mul_ite, mul_one, mul_zero, first_iff_descSet_subset]
    rw [← Finset.sum_filter]
    by_cases hDB : descSet p ⊆ B
    · have hfilter : B.powerset.filter (fun S => descSet p ⊆ S) =
          (B \ descSet p).powerset.image (fun T => descSet p ∪ T) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        constructor
        · rintro ⟨hSB, hDS⟩
          refine ⟨S \ descSet p, ?_, Finset.union_sdiff_of_subset hDS⟩
          exact Finset.sdiff_subset_sdiff hSB (Finset.Subset.refl _)
        · rintro ⟨T, hT, rfl⟩
          refine ⟨Finset.union_subset hDB (hT.trans Finset.sdiff_subset), Finset.subset_union_left⟩
      rw [hfilter, Finset.sum_image]
      · have h_inner : ∑ T ∈ (B \ descSet p).powerset, (-1 : ℤ) ^ (B.card - (descSet p ∪ T).card) =
            (-1 : ℤ) ^ (B \ descSet p).card *
              ∑ T ∈ (B \ descSet p).powerset, (-1 : ℤ) ^ T.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => ?_
          have hTsub : T ⊆ B \ descSet p := Finset.mem_powerset.mp hT
          have hdisj : Disjoint (descSet p) T :=
            Finset.disjoint_left.mpr fun x hxD hxT => (Finset.mem_sdiff.mp (hTsub hxT)).2 hxD
          have hcard1 : (descSet p ∪ T).card = (descSet p).card + T.card :=
            Finset.card_union_of_disjoint hdisj
          have hcard2 : (B \ descSet p).card = B.card - (descSet p).card :=
            Finset.card_sdiff_of_subset hDB
          have hTcard : T.card ≤ (B \ descSet p).card := Finset.card_le_card hTsub
          rw [hcard1, show B.card - ((descSet p).card + T.card) = (B \ descSet p).card - T.card by
            omega]
          exact neg_one_sub_pow hTcard
        rw [h_inner, powerset_neg_one_sum]
        by_cases h_emp : B \ descSet p = ∅
        · have hBD : B = descSet p :=
            Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h_emp) hDB
          rw [if_pos ((second_iff_descSet_eq B p).mpr hBD.symm), if_pos h_emp,
            h_emp, Finset.card_empty, pow_zero, mul_one]
        · have hBD : ¬ Second B p := by
            rw [second_iff_descSet_eq]
            intro h_eq
            apply h_emp
            rw [h_eq, Finset.sdiff_self]
          rw [if_neg hBD, if_neg h_emp, mul_zero]
      · intro T₁ hT₁ T₂ hT₂ heq
        dsimp only at heq
        ext x
        constructor <;> intro hx
        · have hx' : x ∈ descSet p ∪ T₂ := heq ▸ Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hx' with hxD | hx2
          · exfalso
            exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ hx)).2 hxD
          · exact hx2
        · have hx' : x ∈ descSet p ∪ T₁ := heq.symm ▸ Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hx' with hxD | hx1
          · exfalso
            exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ hx)).2 hxD
          · exact hx1
    · have h_empty : B.powerset.filter (fun S => descSet p ⊆ S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S hS hDS
        exact hDB (hDS.trans (Finset.mem_powerset.mp hS))
      have hnot2 : ¬ Second B p := by
        rw [second_iff_descSet_eq]
        intro heq
        exact hDB heq.le
      rw [h_empty, Finset.sum_empty, if_neg hnot2]
