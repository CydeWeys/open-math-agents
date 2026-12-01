import OMAStatements.S_mo_426999
import Mathlib

open OMA.S_mo_426999
open Finset Polynomial

private lemma rowPrefix_length (bound k : ℕ) (mon acc : Polynomial ℕ)
    (vs : List (Polynomial ℕ)) :
    (rowPrefix bound k mon acc vs).length = vs.length := by
  induction vs generalizing k mon acc with
  | nil => rfl
  | cons v vs ih => simp [rowPrefix, ih]

private lemma areaTable_length (bs : List ℕ) (width : ℕ) :
    (areaTable bs width).length = width + 1 := by
  induction bs with
  | nil => simp [areaTable]
  | cons b bs ih => simp [areaTable, rowPrefix_length, ih]

private lemma rowPrefix_getD (vs : List (Polynomial ℕ)) :
    ∀ (bound k : ℕ) (acc : Polynomial ℕ) (i : ℕ), i < vs.length →
      (rowPrefix bound k (X ^ k) acc vs).getD i 0 =
        acc + ∑ j ∈ range (i + 1), if k + j ≤ bound then X ^ (k + j) * vs.getD j 0 else 0 := by
  induction vs with
  | nil => intro _ _ _ i hi; simp at hi
  | cons v vs ih =>
    intro bound k acc i hi
    cases i with
    | zero =>
      simp [rowPrefix]
    | succ i =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      have hmul : (X : Polynomial ℕ) ^ k * X = X ^ (k + 1) := by ring
      have hstep : (rowPrefix bound k (X ^ k) acc (v :: vs)).getD (i + 1) 0 =
          (rowPrefix bound (k + 1) (X ^ (k + 1))
            (acc + if k ≤ bound then X ^ k * v else 0) vs).getD i 0 := by
        simp [rowPrefix, hmul]
      rw [hstep, ih bound (k + 1) _ i hi]
      conv_rhs => rw [Finset.sum_range_succ']
      have h0 : (if k + 0 ≤ bound then X ^ (k + 0) * (v :: vs).getD 0 0 else 0) =
          if k ≤ bound then X ^ k * v else 0 := by simp
      have hs : (∑ j ∈ range (i + 1),
          if k + 1 + j ≤ bound then X ^ (k + 1 + j) * vs.getD j 0 else 0) =
          ∑ j ∈ range (i + 1),
            if k + (j + 1) ≤ bound then X ^ (k + (j + 1)) * (v :: vs).getD (j + 1) 0 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hidx : k + 1 + j = k + (j + 1) := by omega
        simp [hidx]
      rw [h0, ← hs]
      ring

private lemma areaTable_getD (bs : List ℕ) (width : ℕ) :
    ∀ h ≤ width, (areaTable bs width).getD h 0 = rowPolynomial bs h := by
  induction bs with
  | nil =>
    intro h hh
    simp [areaTable, rowPolynomial, List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hh]
  | cons b bs ih =>
    intro h hh
    have hlt : h < (areaTable bs width).length := by
      rw [areaTable_length]; omega
    have h1 : (1 : Polynomial ℕ) = X ^ 0 := by simp
    change (rowPrefix b 0 1 0 (areaTable bs width)).getD h 0 = rowPolynomial (b :: bs) h
    rw [h1, rowPrefix_getD _ b 0 0 h hlt, zero_add]
    have hcongr : (∑ j ∈ range (h + 1),
        if 0 + j ≤ b then X ^ (0 + j) * (areaTable bs width).getD j 0 else 0) =
        ∑ j ∈ range (h + 1), if j ≤ b then X ^ j * rowPolynomial bs j else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjh : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [zero_add, ih j (hjh.trans hh)]
    rw [hcongr, rowPolynomial]
    have hfilt : (range (h + 1)).filter (· ≤ b) = range (min b h + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hfilt]

private lemma forall₂_le_finite (bs : List ℕ) :
    {w : List ℕ | List.Forall₂ (· ≤ ·) w bs}.Finite := by
  induction bs with
  | nil =>
    have h : {w : List ℕ | List.Forall₂ (· ≤ ·) w []} = {[]} := by
      ext w
      cases w <;> simp
    rw [h]
    exact Set.finite_singleton []
  | cons b bs ih =>
    have hsub : {w : List ℕ | List.Forall₂ (· ≤ ·) w (b :: bs)} ⊆
        ⋃ t ∈ Set.Iic b, (fun w' => t :: w') '' {w' : List ℕ | List.Forall₂ (· ≤ ·) w' bs} := by
      intro w hw
      cases w with
      | nil => cases hw
      | cons t w' =>
        cases hw with
        | cons h1 h2 => exact Set.mem_biUnion h1 ⟨w', h2, rfl⟩
    exact ((Set.finite_Iic b).biUnion fun t _ => ih.image _).subset hsub

private lemma fits_sum_finite (bs : List ℕ) (cap x : ℕ) :
    {w : List ℕ | Fits bs cap w ∧ w.sum = x}.Finite :=
  (forall₂_le_finite bs).subset fun _ hw => hw.1.1

private lemma fits_cons_iff (b : ℕ) (bs : List ℕ) (cap t : ℕ) (w' : List ℕ) :
    Fits (b :: bs) cap (t :: w') ↔ t ≤ b ∧ t ≤ cap ∧ Fits bs t w' := by
  simp only [Fits, List.forall₂_cons, List.pairwise_cons, List.mem_cons,
    forall_eq_or_imp, ge_iff_le]
  constructor
  · rintro ⟨⟨htb, hfor⟩, ⟨htcap, _⟩, hpw⟩
    exact ⟨htb, htcap, hfor, hpw⟩
  · rintro ⟨htb, htcap, hfor, hpw⟩
    exact ⟨⟨htb, hfor⟩, ⟨htcap, fun a ha => (hpw.1 a ha).trans htcap⟩, hpw⟩

private lemma rowPolynomial_coeff (bs : List ℕ) :
    ∀ (cap x : ℕ), (rowPolynomial bs cap).coeff x = shapeCount bs cap x := by
  induction bs with
  | nil =>
    intro cap x
    simp only [rowPolynomial, shapeCount, Polynomial.coeff_one]
    by_cases hx : x = 0
    · subst hx
      have hset : {w : List ℕ | Fits [] cap w ∧ w.sum = 0} = {[]} := by
        ext w
        cases w with
        | nil => simp [Fits]
        | cons a w' => simp [Fits]
      rw [hset]
      simp
    · have hset : {w : List ℕ | Fits [] cap w ∧ w.sum = x} = ∅ := by
        ext w
        cases w with
        | nil => simp [Fits, Ne.symm hx]
        | cons a w' => simp [Fits]
      rw [hset]
      simp [hx]
  | cons b bs ih =>
    intro cap x
    simp only [rowPolynomial, Polynomial.finsetSum_coeff]
    have hcoeff : ∀ t : ℕ, ((X : Polynomial ℕ) ^ t * rowPolynomial bs t).coeff x =
        if t ≤ x then (rowPolynomial bs t).coeff (x - t) else 0 := by
      intro t
      rw [Polynomial.coeff_X_pow_mul']
    simp_rw [hcoeff, ← Finset.sum_filter]
    let T : Finset ℕ := (range (min b cap + 1)).filter (· ≤ x)
    have hsum : (∑ t ∈ T, (rowPolynomial bs t).coeff (x - t)) =
        ∑ t ∈ T, shapeCount bs t (x - t) :=
      Finset.sum_congr rfl fun t _ => ih t (x - t)
    rw [hsum]
    let S : ℕ → Set (List ℕ) :=
      fun t => (fun w' => t :: w') '' {w' : List ℕ | Fits bs t w' ∧ w'.sum = x - t}
    have hset : {w : List ℕ | Fits (b :: bs) cap w ∧ w.sum = x} = ⋃ t ∈ (T : Set ℕ), S t := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_range, S, Set.mem_image, T]
      constructor
      · rintro ⟨hw, hsum⟩
        cases w with
        | nil => simp [Fits] at hw
        | cons t w' =>
          rw [fits_cons_iff] at hw
          rcases hw with ⟨htb, htcap, hfits'⟩
          simp only [List.sum_cons] at hsum
          refine ⟨t, ⟨by omega, by omega⟩, w', ⟨hfits', by omega⟩, rfl⟩
      · rintro ⟨t, ⟨ht1, ht2⟩, w', ⟨hfits', hsum'⟩, rfl⟩
        refine ⟨(fits_cons_iff b bs cap t w').2 ⟨by omega, by omega, hfits'⟩, ?_⟩
        simp only [List.sum_cons]
        omega
    have hfin : ∀ t ∈ (T : Set ℕ), (S t).Finite := fun t _ => (fits_sum_finite bs t (x - t)).image _
    have hdisj : (T : Set ℕ).PairwiseDisjoint S := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro _ ⟨w₁, _, rfl⟩ ⟨w₂, _, heq⟩
      exact hne (List.cons.inj heq).1.symm
    have hbiFin : (⋃ t ∈ (T : Set ℕ), S t).Finite := T.finite_toSet.biUnion hfin
    rw [shapeCount, hset, Set.ncard_eq_toFinset_card _ hbiFin]
    have htoFin : hbiFin.toFinset = T.biUnion (fun t => if h : t ∈ (T : Set ℕ) then (hfin t h).toFinset else ∅) := by
      ext w
      simp only [Set.Finite.mem_toFinset, Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_coe]
      constructor
      · rintro ⟨t, ht, hw⟩
        exact ⟨t, ht, by simp [ht, hw]⟩
      · rintro ⟨t, ht, hw⟩
        have h' : w ∈ S t := by simpa [ht] using hw
        exact ⟨t, ht, h'⟩
    rw [htoFin, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht' : t ∈ (T : Set ℕ) := ht
      simp only [ht', ↓reduceDIte, ← Set.ncard_eq_toFinset_card _ (hfin t ht')]
      exact (Set.ncard_image_of_injective _ fun _ _ h => (List.cons.inj h).2).symm
    · intro t₁ ht₁ t₂ ht₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have h1 : w ∈ S t₁ := by simpa [Finset.mem_coe.mpr ht₁] using hw₁
      have h2 : w ∈ S t₂ := by simpa [Finset.mem_coe.mpr ht₂] using hw₂
      exact Set.disjoint_left.mp (hdisj ht₁ ht₂ hne) h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_426999.main := by
  intro m n _ _ _ x
  rw [areaPolynomial, areaTable_getD _ n n le_rfl, rowPolynomial_coeff]
