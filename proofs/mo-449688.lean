import OMAStatements.S_mo_449688

open scoped BigOperators
open Polynomial Matrix Complex OMA.S_mo_449688

namespace OMA.P_mo_449688

/-! ### Section 1: Finite set of ordered partitions and `P n m` as a sum over partitions -/

private lemma nodup_list_finite (n : ℕ) : ({l : List (Fin n) | l.Nodup}).Finite := by
  have hfin : Finite {l : List (Fin n) // l.Nodup} := by
    refine Finite.of_injective
      (fun x : {l : List (Fin n) // l.Nodup} =>
        (fun i : Fin (n + 1) => x.1[i.val]?)) ?_
    intro x y hxy
    apply Subtype.ext
    refine List.ext_getElem? fun k => ?_
    by_cases hk : k < n + 1
    · exact congrFun hxy ⟨k, hk⟩
    · have hx : x.1.length ≤ k := by
        have := x.2.length_le_card
        simp only [Fintype.card_fin] at this
        omega
      have hy : y.1.length ≤ k := by
        have := y.2.length_le_card
        simp only [Fintype.card_fin] at this
        omega
      rw [List.getElem?_eq_none hx, List.getElem?_eq_none hy]
  exact Set.finite_coe_iff.mp hfin

private noncomputable def ordPartFinset (n m : ℕ) : Finset (Finset (List (Fin n))) := by
  classical
  exact ((nodup_list_finite n).toFinset.powerset).filter (IsOrderedPartition m)

private lemma mem_ordPartFinset {n m : ℕ} {S : Finset (List (Fin n))} :
    S ∈ ordPartFinset n m ↔ IsOrderedPartition m S := by
  classical
  simp only [ordPartFinset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨fun l hl => (h.2.1 l hl).2, h⟩⟩

private lemma sum_length_eq {n m : ℕ} {S : Finset (List (Fin n))}
    (hS : IsOrderedPartition m S) :
    ∑ l ∈ S, l.length = n := by
  classical
  have hdisj : (S : Set (List (Fin n))).PairwiseDisjoint List.toFinset := by
    intro l₁ hl₁ l₂ hl₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact hS.2.2.1 l₁ hl₁ l₂ hl₂ hne i (List.mem_toFinset.mp hi₁) (List.mem_toFinset.mp hi₂)
  have huniv : S.biUnion List.toFinset = Finset.univ := by
    ext i
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hS.2.2.2 i
  have hcard : (S.biUnion List.toFinset).card = ∑ l ∈ S, l.toFinset.card :=
    Finset.card_biUnion hdisj
  rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
  exact (Finset.sum_congr rfl fun l hl => (List.toFinset_card_of_nodup (hS.2.1 l hl).2).symm).trans
    hcard.symm

private lemma card_le_of_isOrderedPartition {n m : ℕ} {S : Finset (List (Fin n))}
    (hS : IsOrderedPartition m S) : m ≤ n := by
  have hlen : ∑ l ∈ S, 1 ≤ ∑ l ∈ S, l.length := by
    refine Finset.sum_le_sum fun l hl => ?_
    exact List.length_pos_of_ne_nil (hS.2.1 l hl).1
  simpa [hS.1, sum_length_eq hS] using hlen

private lemma blockWeight_add_one_le_length {n : ℕ} {l : List (Fin n)} (hl : l ≠ []) :
    blockWeight l + 1 ≤ l.length := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a t =>
    simp only [blockWeight, List.length_cons]
    exact Nat.add_le_add_right (List.length_filter_le _ _) 1

private lemma weight_le_of_isOrderedPartition {n m : ℕ} {S : Finset (List (Fin n))}
    (hS : IsOrderedPartition m S) : weight S ≤ n - m := by
  have hsum : ∑ l ∈ S, (blockWeight l + 1) ≤ ∑ l ∈ S, l.length :=
    Finset.sum_le_sum fun l hl => blockWeight_add_one_le_length (hS.2.1 l hl).1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hS.1,
    sum_length_eq hS] at hsum
  exact Nat.le_sub_of_add_le hsum

private lemma W_eq_card_filter (ℓ n m : ℕ) :
    W ℓ n m = ((ordPartFinset n m).filter (fun S => weight S = ℓ)).card := by
  classical
  rw [W, ← Set.ncard_coe_finset]
  congr 1
  ext S
  simp [mem_ordPartFinset]

private lemma P_eq_sum (n m : ℕ) :
    P n m = ∑ S ∈ ordPartFinset n m, (Polynomial.X : Polynomial ℂ) ^ (weight S) := by
  classical
  have hmaps : ∀ S ∈ ordPartFinset n m, weight S ∈ Finset.range (n - m + 1) := by
    intro S hS
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (weight_le_of_isOrderedPartition (mem_ordPartFinset.mp hS))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, P]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hcongr : ∑ S ∈ (ordPartFinset n m).filter (fun S => weight S = ℓ),
      (Polynomial.X : Polynomial ℂ) ^ weight S =
      ∑ _S ∈ (ordPartFinset n m).filter (fun S => weight S = ℓ),
        (Polynomial.X : Polynomial ℂ) ^ ℓ :=
    Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← W_eq_card_filter, Polynomial.C_eq_natCast]

private lemma P_zero_left (n : ℕ) (hn : 1 ≤ n) : P n 0 = 0 := by
  rw [P_eq_sum]
  have hempty : ordPartFinset n 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    have hP := mem_ordPartFinset.mp hS
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hP.1
    obtain ⟨l, hl, _⟩ := hP.2.2.2 ⟨0, hn⟩
    simp [hSempty] at hl
  simp [hempty]

private lemma P_of_lt {n m : ℕ} (h : n < m) : P n m = 0 := by
  rw [P_eq_sum]
  have hempty : ordPartFinset n m = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    exact absurd (card_le_of_isOrderedPartition (mem_ordPartFinset.mp hS)) (not_le_of_gt h)
  simp [hempty]

private lemma P_self (n : ℕ) : P n n = 1 := by
  classical
  rw [P_eq_sum]
  let S₀ : Finset (List (Fin n)) := Finset.univ.image (fun i : Fin n => [i])
  have hS₀_part : IsOrderedPartition n S₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_univ,
        Fintype.card_fin]
    · intro l hl
      rcases Finset.mem_image.mp hl with ⟨i, _, rfl⟩
      simp
    · intro l₁ hl₁ l₂ hl₂ hne i hi₁ hi₂
      rcases Finset.mem_image.mp hl₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨b, _, rfl⟩
      simp only [List.mem_singleton] at hi₁ hi₂
      subst hi₁; subst hi₂
      exact hne rfl
    · intro i
      exact ⟨[i], Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, by simp⟩
  have huniq : ordPartFinset n n = {S₀} := by
    ext S
    rw [mem_ordPartFinset, Finset.mem_singleton]
    refine ⟨fun hS => ?_, fun h => h ▸ hS₀_part⟩
    have hlen1 : ∀ l ∈ S, l.length = 1 := by
      have hge : ∀ l ∈ S, 1 ≤ l.length := fun l hl => List.length_pos_of_ne_nil (hS.2.1 l hl).1
      have hsum : ∑ l ∈ S, l.length = ∑ _l ∈ S, 1 := by
        rw [sum_length_eq hS, Finset.sum_const, smul_eq_mul, mul_one, hS.1]
      intro l hl
      by_contra hne
      have hgt : 1 < l.length := lt_of_le_of_ne (hge l hl) (Ne.symm hne)
      have hlt : ∑ x ∈ S, 1 < ∑ x ∈ S, x.length :=
        Finset.sum_lt_sum (fun x hx => hge x hx) ⟨l, hl, hgt⟩
      omega
    ext l
    simp only [S₀, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hl
      have h1 := hlen1 l hl
      cases l with
      | nil => simp at h1
      | cons a t =>
        cases t with
        | nil => exact ⟨a, rfl⟩
        | cons _ _ => simp at h1
    · rintro ⟨i, rfl⟩
      obtain ⟨l', hl', hi⟩ := hS.2.2.2 i
      have h1 := hlen1 l' hl'
      cases l' with
      | nil => simp at h1
      | cons a t =>
        cases t with
        | nil =>
          simp only [List.mem_singleton] at hi
          subst hi
          exact hl'
        | cons _ _ => simp at h1
  have hw0 : weight S₀ = 0 := by
    rw [weight]
    refine Finset.sum_eq_zero fun l hl => ?_
    rcases Finset.mem_image.mp hl with ⟨i, _, rfl⟩
    simp [blockWeight]
  rw [huniq, Finset.sum_singleton, hw0, pow_zero]

/-! ### Section 2: Combinatorial recurrence for `P n m` via two explicit bijections -/

private noncomputable def lastHeadFinset (n m : ℕ) : Finset (Finset (List (Fin (n + 1)))) := by
  classical
  exact (ordPartFinset (n + 1) m).filter (fun S => ∃ l ∈ S, l.head? = some (Fin.last n))

private noncomputable def notLastHeadFinset (n m : ℕ) : Finset (Finset (List (Fin (n + 1)))) := by
  classical
  exact (ordPartFinset (n + 1) m).filter (fun S => ¬ ∃ l ∈ S, l.head? = some (Fin.last n))

private noncomputable def F (n m : ℕ) : Polynomial ℂ :=
  ∑ S ∈ lastHeadFinset n m, (Polynomial.X : Polynomial ℂ) ^ (weight S)

private def insertAfter {n : ℕ} (p : Fin n) : List (Fin n) → List (Fin (n + 1))
  | [] => []
  | a :: t =>
    if a = p then Fin.castSucc a :: Fin.last n :: insertAfter p t
    else Fin.castSucc a :: insertAfter p t

private def eraseLast {n : ℕ} (l : List (Fin (n + 1))) : List (Fin n) :=
  l.filterMap fun x => if h : x.val < n then some ⟨x.val, h⟩ else none

private def predOfLast {n : ℕ} : List (Fin (n + 1)) → Option (Fin n)
  | [] => none
  | [_] => none
  | a :: b :: t =>
    if b = Fin.last n then
      if h : a.val < n then some ⟨a.val, h⟩ else none
    else predOfLast (b :: t)

private lemma eraseLast_insertAfter {n : ℕ} (p : Fin n) (l : List (Fin n)) :
    eraseLast (insertAfter p l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [insertAfter, eraseLast]
    split_ifs with h
    · simp only [List.filterMap_cons, Fin.val_castSucc, a.isLt, dite_true, Fin.val_last,
        lt_self_iff_false, dite_false]
      exact congrArg (a :: ·) ih
    · simp only [List.filterMap_cons, Fin.val_castSucc, a.isLt, dite_true]
      exact congrArg (a :: ·) ih

private lemma mem_insertAfter_castSucc {n : ℕ} (p : Fin n) (l : List (Fin n)) (y : Fin n) :
    Fin.castSucc y ∈ insertAfter p l ↔ y ∈ l := by
  induction l with
  | nil => simp [insertAfter]
  | cons a t ih =>
    simp only [insertAfter]
    split_ifs with h
    · simp only [List.mem_cons, Fin.castSucc_inj, (Fin.castSucc_lt_last y).ne, false_or]
      rw [ih]
    · simp only [List.mem_cons, Fin.castSucc_inj]
      rw [ih]

private lemma mem_insertAfter_last {n : ℕ} (p : Fin n) (l : List (Fin n)) :
    Fin.last n ∈ insertAfter p l ↔ p ∈ l := by
  induction l with
  | nil => simp [insertAfter]
  | cons a t ih =>
    simp only [insertAfter]
    split_ifs with h
    · subst h
      simp
    · simp only [List.mem_cons, (Fin.castSucc_lt_last a).ne', false_or, Ne.symm h]
      exact ih

private lemma nodup_insertAfter {n : ℕ} {p : Fin n} {l : List (Fin n)} (hl : l.Nodup) :
    (insertAfter p l).Nodup := by
  induction l with
  | nil => simp [insertAfter]
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨hat, ht⟩
    simp only [insertAfter]
    split_ifs with h
    · subst h
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ih ht⟩
      · simp [List.mem_cons, (Fin.castSucc_lt_last a).ne, mem_insertAfter_castSucc, hat]
      · simp [mem_insertAfter_last, hat]
    · rw [List.nodup_cons]
      exact ⟨by simp [mem_insertAfter_castSucc, hat], ih ht⟩

private lemma head?_insertAfter {n : ℕ} (p : Fin n) (l : List (Fin n)) :
    (insertAfter p l).head? = l.head?.map Fin.castSucc := by
  cases l with
  | nil => rfl
  | cons a t =>
    simp only [insertAfter]
    split_ifs <;> rfl

private lemma filter_lt_insertAfter_length {n : ℕ} (p a : Fin n) (t : List (Fin n)) :
    ((insertAfter p t).filter fun i => decide (i < Fin.castSucc a)).length =
      (t.filter fun i => decide (i < a)).length := by
  induction t with
  | nil => rfl
  | cons b t' ih =>
    simp only [insertAfter]
    split_ifs with h
    · simp only [List.filter_cons, Fin.castSucc_lt_castSucc_iff,
        show ¬ (Fin.last n < Fin.castSucc a) from not_lt_of_ge (Fin.le_last _),
        decide_false, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp [ih]
    · simp only [List.filter_cons, Fin.castSucc_lt_castSucc_iff]
      split_ifs <;> simp [ih]

private lemma blockWeight_insertAfter {n : ℕ} (p : Fin n) (l : List (Fin n)) :
    blockWeight (insertAfter p l) = blockWeight l := by
  cases l with
  | nil => rfl
  | cons a t =>
    simp only [insertAfter]
    split_ifs with h
    · simp only [blockWeight, List.filter_cons,
        show ¬ (Fin.last n < Fin.castSucc a) from not_lt_of_ge (Fin.le_last _),
        decide_false, Bool.false_eq_true, ↓reduceIte]
      exact filter_lt_insertAfter_length p a t
    · simp only [blockWeight]
      exact filter_lt_insertAfter_length p a t

private lemma predOfLast_insertAfter {n : ℕ} {p : Fin n} {l : List (Fin n)}
    (hl : l.Nodup) (hp : p ∈ l) : predOfLast (insertAfter p l) = some p := by
  induction l with
  | nil => simp at hp
  | cons a t ih =>
    rcases List.nodup_cons.mp hl with ⟨hat, ht⟩
    simp only [insertAfter]
    split_ifs with h
    · subst h
      simp [predOfLast]
    · have hpt : p ∈ t := (List.mem_cons.mp hp).resolve_left (Ne.symm h)
      have hne : insertAfter p t ≠ [] := by
        cases t with
        | nil => simp at hpt
        | cons b u => simp only [insertAfter]; split_ifs <;> simp
      cases hcons : insertAfter p t with
      | nil => exact (hne hcons).elim
      | cons x xs =>
        have hx : x ≠ Fin.last n := by
          have hhd := head?_insertAfter p t
          rw [hcons] at hhd
          cases t with
          | nil => simp at hpt
          | cons b u =>
            simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhd
            rw [hhd]
            exact (Fin.castSucc_lt_last b).ne
        simp only [predOfLast, hx, ↓reduceIte]
        rw [← hcons]
        exact ih ht hpt

private lemma mem_eraseLast_iff {n : ℕ} {l : List (Fin (n + 1))} {y : Fin n} :
    y ∈ eraseLast l ↔ Fin.castSucc y ∈ l := by
  unfold eraseLast
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, hsome⟩
    split_ifs at hsome with hlt
    simp only [Option.some.injEq] at hsome
    have hxeq : x = Fin.castSucc y := Fin.ext (by simpa using congrArg Fin.val hsome)
    rwa [← hxeq]
  · intro hy
    exact ⟨Fin.castSucc y, hy, by simp⟩

private lemma nodup_eraseLast {n : ℕ} {l : List (Fin (n + 1))} (hl : l.Nodup) :
    (eraseLast l).Nodup := by
  unfold eraseLast
  refine hl.filterMap ?_
  intro a b c ha hb
  split_ifs at ha hb with ha' hb'
  · simp only [Option.mem_def, Option.some.injEq] at ha hb
    have h1 := congrArg Fin.val ha
    have h2 := congrArg Fin.val hb
    dsimp at h1 h2
    exact Fin.ext (by omega)
  · simp at hb
  · simp at ha
  · simp at ha

private lemma eraseLast_cons_of_lt {n : ℕ} {a : Fin (n + 1)} (ha : a.val < n)
    (t : List (Fin (n + 1))) :
    eraseLast (a :: t) = ⟨a.val, ha⟩ :: eraseLast t := by
  simp [eraseLast, ha]

private lemma eraseLast_cons_last {n : ℕ} (t : List (Fin (n + 1))) :
    eraseLast (Fin.last n :: t) = eraseLast t := by
  simp [eraseLast]

private lemma insertAfter_eraseLast_of_not_mem {n : ℕ} (p : Fin n) {l : List (Fin (n + 1))}
    (hlast : Fin.last n ∉ l) (hp : Fin.castSucc p ∉ l) :
    insertAfter p (eraseLast l) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha_ne : a ≠ Fin.last n := fun h => hlast (h ▸ List.mem_cons_self)
    have ha_lt : a.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) (fun h => ha_ne (Fin.ext h))
    have ha_ne_p : (⟨a.val, ha_lt⟩ : Fin n) ≠ p := fun h =>
      hp (by
        have : a = Fin.castSucc p := Fin.ext (by simpa using congrArg Fin.val h)
        exact this ▸ List.mem_cons_self)
    have hlast_t : Fin.last n ∉ t := fun h => hlast (List.mem_cons_of_mem _ h)
    have hp_t : Fin.castSucc p ∉ t := fun h => hp (List.mem_cons_of_mem _ h)
    rw [eraseLast_cons_of_lt ha_lt]
    simp only [insertAfter, if_neg ha_ne_p]
    have hcast : Fin.castSucc (⟨a.val, ha_lt⟩ : Fin n) = a := Fin.ext rfl
    rw [hcast]
    exact congrArg (a :: ·) (ih hlast_t hp_t)

private lemma exists_predOfLast_and_insertAfter {n : ℕ} {l : List (Fin (n + 1))}
    (hl : l.Nodup) (hmem : Fin.last n ∈ l) (hhead : l.head? ≠ some (Fin.last n)) :
    ∃ p : Fin n, predOfLast l = some p ∧ Fin.castSucc p ∈ l ∧ insertAfter p (eraseLast l) = l := by
  induction l with
  | nil => simp at hmem
  | cons a t ih =>
    have ha_ne : a ≠ Fin.last n := by simpa using hhead
    have ha_lt : a.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) (fun h => ha_ne (Fin.ext h))
    rcases List.nodup_cons.mp hl with ⟨hat, ht⟩
    have hmem_t : Fin.last n ∈ t := (List.mem_cons.mp hmem).resolve_left (Ne.symm ha_ne)
    cases t with
    | nil => simp at hmem_t
    | cons b u =>
      by_cases hb : b = Fin.last n
      · subst hb
        refine ⟨⟨a.val, ha_lt⟩, by simp [predOfLast, ha_lt], ?_, ?_⟩
        · exact List.mem_cons_self
        · have hlast_u : Fin.last n ∉ u := (List.nodup_cons.mp ht).1
          have ha_u : a ∉ u := fun h => hat (List.mem_cons_of_mem _ h)
          have ha_cast : Fin.castSucc (⟨a.val, ha_lt⟩ : Fin n) = a := Fin.ext rfl
          rw [eraseLast_cons_of_lt ha_lt, eraseLast_cons_last]
          simp only [insertAfter, ↓reduceIte, ha_cast]
          have := insertAfter_eraseLast_of_not_mem ⟨a.val, ha_lt⟩ hlast_u (by rwa [ha_cast])
          exact congrArg (fun r => a :: Fin.last n :: r) this
      · have hhead_bu : (b :: u).head? ≠ some (Fin.last n) := by simpa using hb
        obtain ⟨p, hpred, hp_mem, hins⟩ := ih ht hmem_t hhead_bu
        have ha_ne_p : (⟨a.val, ha_lt⟩ : Fin n) ≠ p := fun h => by
          have : a = Fin.castSucc p := Fin.ext (by simpa using congrArg Fin.val h)
          exact hat (this ▸ hp_mem)
        refine ⟨p, by simp [predOfLast, hb, hpred], List.mem_cons_of_mem _ hp_mem, ?_⟩
        rw [eraseLast_cons_of_lt ha_lt]
        simp only [insertAfter, if_neg ha_ne_p]
        have ha_cast : Fin.castSucc (⟨a.val, ha_lt⟩ : Fin n) = a := Fin.ext rfl
        rw [ha_cast]
        exact congrArg (a :: ·) hins

private lemma sum_notLastHead (n m : ℕ) :
    ∑ S ∈ notLastHeadFinset n m, (Polynomial.X : Polynomial ℂ) ^ (weight S) =
      (n : Polynomial ℂ) * P n m := by
  classical
  rw [P_eq_sum]
  have hmul : (n : Polynomial ℂ) * ∑ S ∈ ordPartFinset n m, (Polynomial.X : Polynomial ℂ) ^ weight S =
      ∑ x ∈ ordPartFinset n m ×ˢ (Finset.univ : Finset (Fin n)),
        (Polynomial.X : Polynomial ℂ) ^ weight x.1 := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  rw [hmul]
  symm
  refine Finset.sum_nbij (fun x => x.1.image (insertAfter x.2)) ?_ ?_ ?_ ?_
  · intro ⟨S', p⟩ hx
    simp only [Finset.mem_product, mem_ordPartFinset, Finset.mem_univ, and_true] at hx
    simp only [notLastHeadFinset, Finset.mem_filter, mem_ordPartFinset]
    have hinj : Function.Injective (insertAfter p) :=
      Function.LeftInverse.injective (eraseLast_insertAfter p)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, hx.1]
    · intro l hl
      rcases Finset.mem_image.mp hl with ⟨l', hl', rfl⟩
      refine ⟨?_, nodup_insertAfter (hx.2.1 l' hl').2⟩
      cases l' with
      | nil => exact ((hx.2.1 [] hl').1 rfl).elim
      | cons a t => simp only [insertAfter]; split_ifs <;> simp
    · intro l₁ hl₁ l₂ hl₂ hne i hi₁ hi₂
      rcases Finset.mem_image.mp hl₁ with ⟨l₁', hl₁', rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨l₂', hl₂', rfl⟩
      have hne' : l₁' ≠ l₂' := fun h => hne (congrArg _ h)
      by_cases hlast : i = Fin.last n
      · subst hlast
        rw [mem_insertAfter_last] at hi₁ hi₂
        exact hx.2.2.1 l₁' hl₁' l₂' hl₂' hne' p hi₁ hi₂
      · have hlt : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hlast (Fin.ext h))
        have hi : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
        rw [hi, mem_insertAfter_castSucc] at hi₁ hi₂
        exact hx.2.2.1 l₁' hl₁' l₂' hl₂' hne' ⟨i.val, hlt⟩ hi₁ hi₂
    · intro i
      by_cases hlast : i = Fin.last n
      · subst hlast
        obtain ⟨l', hl', hp⟩ := hx.2.2.2 p
        exact ⟨insertAfter p l', Finset.mem_image_of_mem _ hl', (mem_insertAfter_last p l').mpr hp⟩
      · have hlt : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hlast (Fin.ext h))
        obtain ⟨l', hl', hi'⟩ := hx.2.2.2 ⟨i.val, hlt⟩
        have hi : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
        exact ⟨insertAfter p l', Finset.mem_image_of_mem _ hl',
          hi ▸ (mem_insertAfter_castSucc p l' ⟨i.val, hlt⟩).mpr hi'⟩
    · rintro ⟨l, hl, hhd⟩
      rcases Finset.mem_image.mp hl with ⟨l', hl', rfl⟩
      rw [head?_insertAfter] at hhd
      cases l' with
      | nil => simp at hhd
      | cons a t =>
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhd
        exact (Fin.castSucc_lt_last a).ne hhd
  · intro ⟨S₁, p₁⟩ hx₁ ⟨S₂, p₂⟩ hx₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, mem_ordPartFinset, Finset.mem_univ,
      and_true] at hx₁ hx₂
    have hS : S₁ = S₂ := by
      have h1 : (S₁.image (insertAfter p₁)).image eraseLast = S₁ := by
        rw [Finset.image_image]
        have : eraseLast ∘ insertAfter p₁ = id := funext (eraseLast_insertAfter p₁)
        simp [this]
      have h2 : (S₂.image (insertAfter p₂)).image eraseLast = S₂ := by
        rw [Finset.image_image]
        have : eraseLast ∘ insertAfter p₂ = id := funext (eraseLast_insertAfter p₂)
        simp [this]
      rw [← h1, heq, h2]
    subst hS
    obtain ⟨l₁, hl₁, hp₁⟩ := hx₁.2.2.2 p₁
    have hmem : insertAfter p₁ l₁ ∈ S₁.image (insertAfter p₂) := by
      rw [← heq]; exact Finset.mem_image_of_mem _ hl₁
    rcases Finset.mem_image.mp hmem with ⟨l₂, hl₂, hl_eq⟩
    have hlast_in : Fin.last n ∈ insertAfter p₂ l₂ := by
      rw [hl_eq, mem_insertAfter_last]; exact hp₁
    have hp₂ : p₂ ∈ l₂ := (mem_insertAfter_last p₂ l₂).mp hlast_in
    have hpred1 : predOfLast (insertAfter p₁ l₁) = some p₁ :=
      predOfLast_insertAfter (hx₁.2.1 l₁ hl₁).2 hp₁
    have hpred2 : predOfLast (insertAfter p₂ l₂) = some p₂ :=
      predOfLast_insertAfter (hx₁.2.1 l₂ hl₂).2 hp₂
    rw [hl_eq] at hpred2
    have hp_eq : p₁ = p₂ := Option.some.inj (hpred1.symm.trans hpred2)
    exact Prod.ext rfl hp_eq
  · intro S hS
    simp only [Finset.mem_coe, notLastHeadFinset, Finset.mem_filter, mem_ordPartFinset] at hS
    obtain ⟨hP, hnothead⟩ := hS
    obtain ⟨l₀, hl₀, hlast_l₀⟩ := hP.2.2.2 (Fin.last n)
    have hhd₀ : l₀.head? ≠ some (Fin.last n) := fun h => hnothead ⟨l₀, hl₀, h⟩
    obtain ⟨p, _, hp_in_l₀, hins₀⟩ :=
      exists_predOfLast_and_insertAfter (hP.2.1 l₀ hl₀).2 hlast_l₀ hhd₀
    let S' : Finset (List (Fin n)) := S.image eraseLast
    have hreconstruct : ∀ l ∈ S, insertAfter p (eraseLast l) = l := by
      intro l hl
      by_cases hll₀ : l = l₀
      · subst hll₀; exact hins₀
      · have hlast_not : Fin.last n ∉ l := hP.2.2.1 l₀ hl₀ l hl (Ne.symm hll₀) (Fin.last n) hlast_l₀
        have hp_not : Fin.castSucc p ∉ l := hP.2.2.1 l₀ hl₀ l hl (Ne.symm hll₀) (Fin.castSucc p) hp_in_l₀
        exact insertAfter_eraseLast_of_not_mem p hlast_not hp_not
    have hS'_part : IsOrderedPartition m S' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hP.1]
        refine Finset.card_image_of_injOn fun l₁ hl₁ l₂ hl₂ h => ?_
        rw [← hreconstruct l₁ hl₁, ← hreconstruct l₂ hl₂, h]
      · intro l' hl'
        rcases Finset.mem_image.mp hl' with ⟨l, hl, rfl⟩
        refine ⟨?_, nodup_eraseLast (hP.2.1 l hl).2⟩
        intro hemp
        have := hreconstruct l hl
        rw [hemp] at this
        exact (hP.2.1 l hl).1 this.symm
      · intro l₁' hl₁' l₂' hl₂' hne i hi₁ hi₂
        rcases Finset.mem_image.mp hl₁' with ⟨l₁, hl₁, rfl⟩
        rcases Finset.mem_image.mp hl₂' with ⟨l₂, hl₂, rfl⟩
        have hne' : l₁ ≠ l₂ := fun h => hne (congrArg _ h)
        exact hP.2.2.1 l₁ hl₁ l₂ hl₂ hne' (Fin.castSucc i)
          (mem_eraseLast_iff.mp hi₁) (mem_eraseLast_iff.mp hi₂)
      · intro i
        obtain ⟨l, hl, hi⟩ := hP.2.2.2 (Fin.castSucc i)
        exact ⟨eraseLast l, Finset.mem_image_of_mem _ hl, mem_eraseLast_iff.mpr hi⟩
    refine ⟨(S', p), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, mem_ordPartFinset, Finset.mem_univ, and_true]
      exact hS'_part
    · ext l
      simp only [S', Finset.image_image, Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨l', hl', rfl⟩
        rwa [hreconstruct l' hl']
      · intro hl
        exact ⟨l, hl, hreconstruct l hl⟩
  · intro ⟨S', p⟩ _
    congr 1
    have hinj : Function.Injective (insertAfter p) :=
      Function.LeftInverse.injective (eraseLast_insertAfter p)
    rw [weight, weight, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    exact (Finset.sum_congr rfl fun l _ => blockWeight_insertAfter p l).symm

private lemma P_succ_eq_F_add (n m : ℕ) :
    P (n + 1) m = F n m + (n : Polynomial ℂ) * P n m := by
  classical
  rw [P_eq_sum, ← Finset.sum_filter_add_sum_filter_not (ordPartFinset (n + 1) m)
    (fun S => ∃ l ∈ S, l.head? = some (Fin.last n))]
  exact congrArg₂ (· + ·) rfl (sum_notLastHead n m)

private lemma F_zero_right (n : ℕ) : F n 0 = 0 := by
  classical
  rw [F]
  have hempty : lastHeadFinset n 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    have hP := mem_ordPartFinset.mp (Finset.mem_filter.mp hS).1
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hP.1
    rcases (Finset.mem_filter.mp hS).2 with ⟨l, hl, _⟩
    simp [hSempty] at hl
  simp [hempty]

private lemma blockWeight_map_orderEmb {n k : ℕ} (f : Fin n ↪o Fin k) (l : List (Fin n)) :
    blockWeight (l.map f) = blockWeight l := by
  cases l with
  | nil => rfl
  | cons a t =>
    simp only [List.map_cons, blockWeight]
    induction t with
    | nil => rfl
    | cons b t' ih =>
      simp only [List.map_cons, List.filter_cons, f.lt_iff_lt]
      split_ifs <;> simp [ih]

private lemma sum_lastSingleton (n m : ℕ) :
    ∑ S ∈ (lastHeadFinset n (m + 1)).filter (fun S => [Fin.last n] ∈ S),
      (Polynomial.X : Polynomial ℂ) ^ weight S = P n m := by
  classical
  rw [P_eq_sum]
  symm
  refine Finset.sum_nbij (fun S' => insert [Fin.last n] (S'.image (List.map Fin.castSucc))) ?_ ?_ ?_ ?_
  · intro S' hS'
    have hP := mem_ordPartFinset.mp hS'
    have hnotmem : [Fin.last n] ∉ S'.image (List.map Fin.castSucc) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨l', _, hl'⟩
      cases l' with
      | nil => simp at hl'
      | cons a t =>
        simp only [List.map_cons, List.cons.injEq] at hl'
        exact (Fin.castSucc_lt_last a).ne hl'.1
    have hinj : Function.Injective (List.map (Fin.castSucc : Fin n → Fin (n + 1))) :=
      List.map_injective_iff.mpr (Fin.castSucc_injective _)
    simp only [Finset.mem_filter, lastHeadFinset, mem_ordPartFinset, Finset.mem_insert, true_or,
      and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨[Fin.last n], Or.inl rfl, rfl⟩⟩
    · rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj, hP.1]
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · simp
      · rcases Finset.mem_image.mp hl' with ⟨l', hl'', rfl⟩
        exact ⟨by simpa using (hP.2.1 l' hl'').1, (hP.2.1 l' hl'').2.map (Fin.castSucc_injective _)⟩
    · intro l₁ hl₁ l₂ hl₂ hne i hi₁ hi₂
      rcases Finset.mem_insert.mp hl₁ with rfl | hl₁'
      · rcases Finset.mem_insert.mp hl₂ with rfl | hl₂'
        · exact hne rfl
        · simp only [List.mem_singleton] at hi₁
          subst hi₁
          rcases Finset.mem_image.mp hl₂' with ⟨l₂', _, rfl⟩
          rcases List.mem_map.mp hi₂ with ⟨a, _, ha⟩
          exact (Fin.castSucc_lt_last a).ne ha
      · rcases Finset.mem_insert.mp hl₂ with rfl | hl₂'
        · simp only [List.mem_singleton] at hi₂
          subst hi₂
          rcases Finset.mem_image.mp hl₁' with ⟨l₁', _, rfl⟩
          rcases List.mem_map.mp hi₁ with ⟨a, _, ha⟩
          exact (Fin.castSucc_lt_last a).ne ha
        · rcases Finset.mem_image.mp hl₁' with ⟨l₁', hl₁'', rfl⟩
          rcases Finset.mem_image.mp hl₂' with ⟨l₂', hl₂'', rfl⟩
          have hne' : l₁' ≠ l₂' := fun h => hne (congrArg _ h)
          rcases List.mem_map.mp hi₁ with ⟨a, ha₁, rfl⟩
          rcases List.mem_map.mp hi₂ with ⟨b, hb₂, hba⟩
          have hab : a = b := Fin.castSucc_injective _ hba.symm
          subst hab
          exact hP.2.2.1 l₁' hl₁'' l₂' hl₂'' hne' a ha₁ hb₂
    · intro i
      by_cases hlast : i = Fin.last n
      · subst hlast
        exact ⟨[Fin.last n], Finset.mem_insert_self _ _, by simp⟩
      · have hlt : i.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h => hlast (Fin.ext h))
        obtain ⟨l', hl', hi'⟩ := hP.2.2.2 ⟨i.val, hlt⟩
        have hi : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
        exact ⟨l'.map Fin.castSucc, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hl'),
          hi ▸ List.mem_map_of_mem hi'⟩
  · intro S₁ _ S₂ _ heq
    have hnot1 : [Fin.last n] ∉ S₁.image (List.map Fin.castSucc) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨l', _, hl'⟩
      cases l' with
      | nil => simp at hl'
      | cons a t => simp only [List.map_cons, List.cons.injEq] at hl'; exact (Fin.castSucc_lt_last a).ne hl'.1
    have hnot2 : [Fin.last n] ∉ S₂.image (List.map Fin.castSucc) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨l', _, hl'⟩
      cases l' with
      | nil => simp at hl'
      | cons a t => simp only [List.map_cons, List.cons.injEq] at hl'; exact (Fin.castSucc_lt_last a).ne hl'.1
    have himg : S₁.image (List.map Fin.castSucc) = S₂.image (List.map Fin.castSucc) := by
      have := congrArg (fun T => T.erase [Fin.last n]) heq
      simpa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] using this
    have hinj : Function.Injective (List.map (Fin.castSucc : Fin n → Fin (n + 1))) :=
      List.map_injective_iff.mpr (Fin.castSucc_injective _)
    exact Finset.image_injective hinj himg
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, lastHeadFinset, mem_ordPartFinset] at hS
    obtain ⟨⟨hP, _⟩, hsing⟩ := hS
    let S' : Finset (List (Fin n)) := (S.erase [Fin.last n]).image eraseLast
    have hmap_erase : ∀ l ∈ S.erase [Fin.last n], (eraseLast l).map Fin.castSucc = l := by
      intro l hl
      have hlS : l ∈ S := Finset.mem_of_mem_erase hl
      have hlne : l ≠ [Fin.last n] := (Finset.mem_erase.mp hl).1
      have hlast_not : Fin.last n ∉ l :=
        hP.2.2.1 [Fin.last n] hsing l hlS (Ne.symm hlne) (Fin.last n) List.mem_cons_self
      clear hl hlS hlne
      induction l with
      | nil => rfl
      | cons a t ih =>
        have ha_ne : a ≠ Fin.last n := fun h => hlast_not (h ▸ List.mem_cons_self)
        have ha_lt : a.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt) (fun h => ha_ne (Fin.ext h))
        have ht_not : Fin.last n ∉ t := fun h => hlast_not (List.mem_cons_of_mem _ h)
        rw [eraseLast_cons_of_lt ha_lt, List.map_cons]
        have ha_cast : Fin.castSucc (⟨a.val, ha_lt⟩ : Fin n) = a := Fin.ext rfl
        rw [ha_cast]
        exact congrArg (a :: ·) (ih ht_not)
    have hS'_part : IsOrderedPartition m S' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hcard_er : (S.erase [Fin.last n]).card = m := by
          rw [Finset.card_erase_of_mem hsing, hP.1]; omega
        rw [← hcard_er]
        refine Finset.card_image_of_injOn fun l₁ hl₁ l₂ hl₂ h => ?_
        rw [← hmap_erase l₁ hl₁, ← hmap_erase l₂ hl₂, h]
      · intro l' hl'
        rcases Finset.mem_image.mp hl' with ⟨l, hl, rfl⟩
        refine ⟨?_, nodup_eraseLast (hP.2.1 l (Finset.mem_of_mem_erase hl)).2⟩
        intro hemp
        have := hmap_erase l hl
        rw [hemp] at this
        exact (hP.2.1 l (Finset.mem_of_mem_erase hl)).1 this.symm
      · intro l₁' hl₁' l₂' hl₂' hne i hi₁ hi₂
        rcases Finset.mem_image.mp hl₁' with ⟨l₁, hl₁, rfl⟩
        rcases Finset.mem_image.mp hl₂' with ⟨l₂, hl₂, rfl⟩
        have hne' : l₁ ≠ l₂ := fun h => hne (congrArg _ h)
        exact hP.2.2.1 l₁ (Finset.mem_of_mem_erase hl₁) l₂ (Finset.mem_of_mem_erase hl₂) hne'
          (Fin.castSucc i) (mem_eraseLast_iff.mp hi₁) (mem_eraseLast_iff.mp hi₂)
      · intro i
        obtain ⟨l, hl, hi⟩ := hP.2.2.2 (Fin.castSucc i)
        have hlne : l ≠ [Fin.last n] := by
          intro h; subst h; simp only [List.mem_singleton] at hi
          exact (Fin.castSucc_lt_last i).ne hi
        exact ⟨eraseLast l, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hlne, hl⟩),
          mem_eraseLast_iff.mpr hi⟩
    refine ⟨S', mem_ordPartFinset.mpr hS'_part, ?_⟩
    ext l
    simp only [S', Finset.mem_insert, Finset.image_image, Finset.mem_image, Function.comp_apply]
    constructor
    · rintro (rfl | ⟨l', hl', rfl⟩)
      · exact hsing
      · rw [hmap_erase l' hl']
        exact Finset.mem_of_mem_erase hl'
    · intro hl
      by_cases h : l = [Fin.last n]
      · exact Or.inl h
      · exact Or.inr ⟨l, Finset.mem_erase.mpr ⟨h, hl⟩, hmap_erase l (Finset.mem_erase.mpr ⟨h, hl⟩)⟩
  · intro S' _
    congr 1
    have hnotmem : [Fin.last n] ∉ S'.image (List.map Fin.castSucc) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨l', _, hl'⟩
      cases l' with
      | nil => simp at hl'
      | cons a t => simp only [List.map_cons, List.cons.injEq] at hl'; exact (Fin.castSucc_lt_last a).ne hl'.1
    have hinj : Function.Injective (List.map (Fin.castSucc : Fin n → Fin (n + 1))) :=
      List.map_injective_iff.mpr (Fin.castSucc_injective _)
    rw [weight, weight, Finset.sum_insert hnotmem, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have h0 : blockWeight [Fin.last n] = 0 := by simp [blockWeight]
    rw [h0, zero_add]
    exact (Finset.sum_congr rfl fun l _ =>
      blockWeight_map_orderEmb (OrderEmbedding.ofStrictMono Fin.castSucc Fin.strictMono_castSucc) l).symm

private def insertSecond {k : ℕ} (b : Fin (k + 1)) : List (Fin (k + 1)) → List (Fin (k + 2))
  | [] => []
  | a :: t =>
    if a = Fin.last k then
      Fin.last (k + 1) :: b.castSucc :: t.map b.castSucc.succAbove
    else
      b.castSucc.succAbove a :: t.map b.castSucc.succAbove

private def removeSecond {k : ℕ} (b : Fin (k + 1)) (l : List (Fin (k + 2))) : List (Fin (k + 1)) :=
  (l.erase b.castSucc).map b.predAbove

private lemma succAbove_castSucc_last {k : ℕ} (b : Fin (k + 1)) :
    b.castSucc.succAbove (Fin.last k) = Fin.last (k + 1) := by
  rw [Fin.succAbove_castSucc_of_le b (Fin.last k) (Fin.le_last b)]
  rfl

private lemma predAbove_last {k : ℕ} (b : Fin (k + 1)) :
    b.predAbove (Fin.last (k + 1)) = Fin.last k := by
  rw [← succAbove_castSucc_last b, Fin.predAbove_succAbove]

private lemma removeSecond_last_cons {k : ℕ} (b : Fin (k + 1)) (t : List (Fin (k + 2))) :
    removeSecond b (Fin.last (k + 1) :: b.castSucc :: t) = Fin.last k :: t.map b.predAbove := by
  have hne : (Fin.last (k + 1) == b.castSucc) = false :=
    beq_false_of_ne (Fin.castSucc_lt_last b).ne'
  simp [removeSecond, hne]

private lemma removeSecond_insertSecond {k : ℕ} (b : Fin (k + 1)) (l : List (Fin (k + 1))) :
    removeSecond b (insertSecond b l) = l := by
  cases l with
  | nil => rfl
  | cons a t =>
    simp only [insertSecond]
    split_ifs with h
    · subst h
      rw [removeSecond_last_cons, List.map_map]
      congr 1
      have : b.predAbove ∘ b.castSucc.succAbove = id := funext (Fin.predAbove_succAbove b)
      simp [this]
    · unfold removeSecond
      have hnot : b.castSucc ∉ (a :: t).map b.castSucc.succAbove := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
        exact Fin.succAbove_ne b.castSucc x hx
      rw [← List.map_cons, List.erase_of_not_mem hnot, List.map_map]
      have : b.predAbove ∘ b.castSucc.succAbove = id := funext (Fin.predAbove_succAbove b)
      simp [this]

private lemma mem_insertSecond_castSucc {k : ℕ} (b : Fin (k + 1)) (l : List (Fin (k + 1))) :
    b.castSucc ∈ insertSecond b l ↔ l.head? = some (Fin.last k) := by
  cases l with
  | nil => simp [insertSecond]
  | cons a t =>
    simp only [insertSecond]
    split_ifs with h
    · simp [h]
    · simp only [List.head?_cons, Option.some.injEq, h, iff_false]
      intro hmem
      rw [← List.map_cons] at hmem
      rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
      exact Fin.succAbove_ne b.castSucc x hx

private lemma mem_insertSecond_succAbove {k : ℕ} (b : Fin (k + 1)) (l : List (Fin (k + 1)))
    (x : Fin (k + 1)) :
    b.castSucc.succAbove x ∈ insertSecond b l ↔ x ∈ l := by
  cases l with
  | nil => simp [insertSecond]
  | cons a t =>
    simp only [insertSecond]
    split_ifs with h
    · subst h
      simp only [List.mem_cons, Fin.succAbove_ne, false_or,
        ← succAbove_castSucc_last b, (Fin.succAbove_right_injective).eq_iff,
        List.mem_map, exists_eq_right]
    · rw [← List.map_cons, List.mem_map_of_injective Fin.succAbove_right_injective]

private lemma nodup_insertSecond {k : ℕ} (b : Fin (k + 1)) {l : List (Fin (k + 1))}
    (hl : l.Nodup) : (insertSecond b l).Nodup := by
  cases l with
  | nil => simp [insertSecond]
  | cons a t =>
    simp only [insertSecond]
    split_ifs with h
    · subst h
      rcases List.nodup_cons.mp hl with ⟨hnot, ht⟩
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ht.map Fin.succAbove_right_injective⟩
      · simp only [List.mem_cons, ← succAbove_castSucc_last b, Fin.succAbove_ne, false_or,
          List.mem_map_of_injective Fin.succAbove_right_injective]
        exact hnot
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
        exact Fin.succAbove_ne b.castSucc x hx
    · rw [← List.map_cons]
      exact hl.map Fin.succAbove_right_injective

private lemma blockWeight_insertSecond {k : ℕ} (b : Fin (k + 1)) {l : List (Fin (k + 1))}
    (hl : l.Nodup) :
    blockWeight (insertSecond b l) =
      blockWeight l + if l.head? = some (Fin.last k) then 1 else 0 := by
  cases l with
  | nil => simp [insertSecond, blockWeight]
  | cons a t =>
    simp only [insertSecond, List.head?_cons, Option.some.injEq]
    by_cases h : a = Fin.last k
    · subst h
      rcases List.nodup_cons.mp hl with ⟨hnot, _⟩
      have h1 : (t.filter fun i => decide (i < Fin.last k)).length = t.length := by
        rw [List.filter_eq_self.mpr]
        intro x hx
        simp only [decide_eq_true_eq]
        exact lt_of_le_of_ne (Fin.le_last x) (fun h => hnot (h ▸ hx))
      have h2 : ((t.map b.castSucc.succAbove).filter fun i => decide (i < Fin.last (k + 1))).length =
          t.length := by
        rw [List.filter_eq_self.mpr, List.length_map]
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        simp only [decide_eq_true_eq, ← succAbove_castSucc_last b,
          Fin.succAbove_lt_succAbove_iff]
        exact lt_of_le_of_ne (Fin.le_last x) (fun h => hnot (h ▸ hx))
      simp only [↓reduceIte, blockWeight, List.filter_cons, Fin.castSucc_lt_last, decide_true,
        List.length_cons]
      rw [h1, h2]
    · simp only [h, ↓reduceIte, add_zero]
      rw [← List.map_cons]
      exact blockWeight_map_orderEmb (Fin.succAboveOrderEmb b.castSucc) (a :: t)

private lemma sum_lastLong_zero (m : ℕ) :
    ∑ S ∈ (lastHeadFinset 0 (m + 1)).filter (fun S => [Fin.last 0] ∉ S),
      (Polynomial.X : Polynomial ℂ) ^ weight S = 0 := by
  classical
  have hempty : (lastHeadFinset 0 (m + 1)).filter (fun S => [Fin.last 0] ∉ S) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro S hS
    simp only [Finset.mem_filter, lastHeadFinset, mem_ordPartFinset] at hS
    rcases hS.1.2 with ⟨l, hl, hhd⟩
    have hnodup := (hS.1.1.2.1 l hl).2
    cases l with
    | nil => simp at hhd
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hhd
      cases t with
      | nil => exact hS.2 hl
      | cons b u =>
        have hba : b = Fin.last 0 := Fin.ext (by omega)
        subst hba
        exact (List.nodup_cons.mp hnodup).1 List.mem_cons_self
  rw [hempty]
  simp

private lemma sum_lastLong_succ (k m : ℕ) :
    ∑ S ∈ (lastHeadFinset (k + 1) (m + 1)).filter (fun S => [Fin.last (k + 1)] ∉ S),
      (Polynomial.X : Polynomial ℂ) ^ weight S =
      ((k + 1 : ℕ) : Polynomial ℂ) * Polynomial.X * F k (m + 1) := by
  classical
  rw [F]
  have hmul : ((k + 1 : ℕ) : Polynomial ℂ) * Polynomial.X *
      ∑ S' ∈ lastHeadFinset k (m + 1), (Polynomial.X : Polynomial ℂ) ^ weight S' =
      ∑ x ∈ lastHeadFinset k (m + 1) ×ˢ (Finset.univ : Finset (Fin (k + 1))),
        (Polynomial.X : Polynomial ℂ) ^ (weight x.1 + 1) := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum,
      pow_succ]
    refine Finset.sum_congr rfl fun S' _ => by ring
  rw [hmul]
  symm
  refine Finset.sum_nbij (fun x => x.1.image (insertSecond x.2)) ?_ ?_ ?_ ?_
  · intro ⟨S', b⟩ hx
    simp only [Finset.mem_product, lastHeadFinset, Finset.mem_filter, mem_ordPartFinset,
      Finset.mem_univ, and_true] at hx
    obtain ⟨hP, l₀, hl₀, hhd₀⟩ := hx
    have hinj : Function.Injective (insertSecond b) :=
      Function.LeftInverse.injective (removeSecond_insertSecond b)
    simp only [Finset.mem_filter, lastHeadFinset, mem_ordPartFinset]
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, hP.1]
    · intro l hl
      rcases Finset.mem_image.mp hl with ⟨l', hl', rfl⟩
      refine ⟨?_, nodup_insertSecond b (hP.2.1 l' hl').2⟩
      cases l' with
      | nil => exact ((hP.2.1 [] hl').1 rfl).elim
      | cons a t => simp only [insertSecond]; split_ifs <;> simp
    · intro l₁ hl₁ l₂ hl₂ hne i hi₁ hi₂
      rcases Finset.mem_image.mp hl₁ with ⟨l₁', hl₁', rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨l₂', hl₂', rfl⟩
      have hne' : l₁' ≠ l₂' := fun h => hne (congrArg _ h)
      by_cases hb : i = b.castSucc
      · subst hb
        rw [mem_insertSecond_castSucc] at hi₁ hi₂
        have h1 : Fin.last k ∈ l₁' := by
          cases l₁' with
          | nil => simp at hi₁
          | cons a t => simp only [List.head?_cons, Option.some.injEq] at hi₁; simp [hi₁]
        have h2 : Fin.last k ∈ l₂' := by
          cases l₂' with
          | nil => simp at hi₂
          | cons a t => simp only [List.head?_cons, Option.some.injEq] at hi₂; simp [hi₂]
        exact hP.2.2.1 l₁' hl₁' l₂' hl₂' hne' (Fin.last k) h1 h2
      · have hi : i = b.castSucc.succAbove (b.predAbove i) := (Fin.succAbove_predAbove hb).symm
        rw [hi, mem_insertSecond_succAbove] at hi₁ hi₂
        exact hP.2.2.1 l₁' hl₁' l₂' hl₂' hne' (b.predAbove i) hi₁ hi₂
    · intro i
      by_cases hb : i = b.castSucc
      · subst hb
        exact ⟨insertSecond b l₀, Finset.mem_image_of_mem _ hl₀,
          (mem_insertSecond_castSucc b l₀).mpr hhd₀⟩
      · obtain ⟨l', hl', hi'⟩ := hP.2.2.2 (b.predAbove i)
        have hi : i = b.castSucc.succAbove (b.predAbove i) := (Fin.succAbove_predAbove hb).symm
        exact ⟨insertSecond b l', Finset.mem_image_of_mem _ hl',
          hi ▸ (mem_insertSecond_succAbove b l' (b.predAbove i)).mpr hi'⟩
    · refine ⟨insertSecond b l₀, Finset.mem_image_of_mem _ hl₀, ?_⟩
      cases l₀ with
      | nil => simp at hhd₀
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hhd₀
        subst hhd₀
        simp [insertSecond]
    · intro hsing
      rcases Finset.mem_image.mp hsing with ⟨l', hl', hl'eq⟩
      cases l' with
      | nil => exact (hP.2.1 [] hl').1 rfl
      | cons a t =>
        simp only [insertSecond] at hl'eq
        split_ifs at hl'eq with ha
        · simp at hl'eq
        · simp only [List.cons.injEq] at hl'eq
          have hlast := hl'eq.1
          rw [← succAbove_castSucc_last b] at hlast
          exact ha (Fin.succAbove_right_injective hlast)
  · intro ⟨S₁, b₁⟩ hx₁ ⟨S₂, b₂⟩ hx₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, lastHeadFinset, Finset.mem_filter,
      mem_ordPartFinset, Finset.mem_univ, and_true] at hx₁ hx₂
    obtain ⟨hP₁, l₁, hl₁, hhd₁⟩ := hx₁
    have hmem : insertSecond b₁ l₁ ∈ S₂.image (insertSecond b₂) := by
      rw [← heq]; exact Finset.mem_image_of_mem _ hl₁
    rcases Finset.mem_image.mp hmem with ⟨l₂, hl₂, hl_eq⟩
    have hb_eq : b₁ = b₂ := by
      cases l₁ with
      | nil => simp at hhd₁
      | cons a₁ t₁ =>
        simp only [List.head?_cons, Option.some.injEq] at hhd₁
        subst hhd₁
        cases l₂ with
        | nil => simp [insertSecond] at hl_eq
        | cons a₂ t₂ =>
          simp only [insertSecond] at hl_eq
          simp only [↓reduceIte] at hl_eq
          split_ifs at hl_eq with ha₂
          · simp only [List.cons.injEq] at hl_eq
            exact Fin.castSucc_injective _ hl_eq.2.1.symm
          · simp only [List.cons.injEq] at hl_eq
            rw [← succAbove_castSucc_last b₂] at hl_eq
            exact (ha₂ (Fin.succAbove_right_injective hl_eq.1)).elim
    subst hb_eq
    have hinj : Function.Injective (insertSecond b₁) :=
      Function.LeftInverse.injective (removeSecond_insertSecond b₁)
    have hS : S₁ = S₂ := Finset.image_injective hinj heq
    exact Prod.ext hS rfl
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, lastHeadFinset, mem_ordPartFinset] at hS
    obtain ⟨⟨hP, l₀, hl₀, hhd₀⟩, hnsing⟩ := hS
    have hl₀_form : ∃ (b : Fin (k + 1)) (t : List (Fin (k + 2))),
        l₀ = Fin.last (k + 1) :: b.castSucc :: t := by
      cases l₀ with
      | nil => simp at hhd₀
      | cons a r =>
        simp only [List.head?_cons, Option.some.injEq] at hhd₀
        subst hhd₀
        cases r with
        | nil => exact (hnsing hl₀).elim
        | cons c t =>
          have hne : c ≠ Fin.last (k + 1) := by
            intro hc; subst hc
            exact (List.nodup_cons.mp (hP.2.1 _ hl₀).2).1 List.mem_cons_self
          have hlt : c.val < k + 1 :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp c.isLt) (fun h => hne (Fin.ext h))
          exact ⟨⟨c.val, hlt⟩, t, by congr 1⟩
    obtain ⟨b, t, hl₀_eq⟩ := hl₀_form
    let S' : Finset (List (Fin (k + 1))) := S.image (removeSecond b)
    have hreconstruct : ∀ l ∈ S, insertSecond b (removeSecond b l) = l := by
      intro l hl
      by_cases hll₀ : l = l₀
      · subst hll₀
        rw [hl₀_eq]
        have hnodup := (hP.2.1 _ hl₀).2
        rw [hl₀_eq] at hnodup
        have hb_not_t : b.castSucc ∉ t := (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
        rw [removeSecond_last_cons]
        simp only [insertSecond, ↓reduceIte, List.map_map]
        congr 2
        conv_rhs => rw [← List.map_id t]
        refine List.map_congr_left fun x hx => ?_
        have hxne : x ≠ b.castSucc := fun h => hb_not_t (h ▸ hx)
        exact Fin.succAbove_predAbove hxne
      · have hb_not : b.castSucc ∉ l :=
          hP.2.2.1 l₀ hl₀ l hl (Ne.symm hll₀) b.castSucc (hl₀_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hlast_not : Fin.last (k + 1) ∉ l :=
          hP.2.2.1 l₀ hl₀ l hl (Ne.symm hll₀) (Fin.last (k + 1)) (hl₀_eq ▸ List.mem_cons_self)
        cases l with
        | nil => exact ((hP.2.1 [] hl).1 rfl).elim
        | cons a u =>
          unfold removeSecond
          rw [List.erase_of_not_mem hb_not, List.map_cons]
          have ha_ne_last : b.predAbove a ≠ Fin.last k := by
            intro ha
            have ha_ne_b : a ≠ b.castSucc := fun h => hb_not (h ▸ List.mem_cons_self)
            have := congrArg b.castSucc.succAbove ha
            rw [Fin.succAbove_predAbove ha_ne_b, succAbove_castSucc_last] at this
            exact hlast_not (this ▸ List.mem_cons_self)
          simp only [insertSecond]
          rw [if_neg ha_ne_last, ← List.map_cons, ← List.map_cons, List.map_map]
          conv_rhs => rw [← List.map_id (a :: u)]
          refine List.map_congr_left fun x hx => ?_
          have hxne : x ≠ b.castSucc := fun h => hb_not (h ▸ hx)
          exact Fin.succAbove_predAbove hxne
    have hS'_part : IsOrderedPartition (m + 1) S' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hP.1]
        refine Finset.card_image_of_injOn fun l₁ hl₁ l₂ hl₂ h => ?_
        rw [← hreconstruct l₁ hl₁, ← hreconstruct l₂ hl₂, h]
      · intro l' hl'
        rcases Finset.mem_image.mp hl' with ⟨l, hl, rfl⟩
        refine ⟨?_, ?_⟩
        · intro hemp
          have := hreconstruct l hl
          rw [hemp] at this
          exact (hP.2.1 l hl).1 this.symm
        · have hnodup := (hP.2.1 l hl).2
          have her : (l.erase b.castSucc).Nodup := hnodup.erase _
          have hb_not_er : b.castSucc ∉ l.erase b.castSucc := hnodup.not_mem_erase
          unfold removeSecond
          rw [List.nodup_map_iff_inj_on her]
          intro x hx y hy hxy
          have hxne : x ≠ b.castSucc := fun h => hb_not_er (h ▸ hx)
          have hyne : y ≠ b.castSucc := fun h => hb_not_er (h ▸ hy)
          rw [← Fin.succAbove_predAbove hxne, ← Fin.succAbove_predAbove hyne, hxy]
      · intro l₁' hl₁' l₂' hl₂' hne i hi₁ hi₂
        rcases Finset.mem_image.mp hl₁' with ⟨l₁, hl₁, rfl⟩
        rcases Finset.mem_image.mp hl₂' with ⟨l₂, hl₂, rfl⟩
        have hne' : l₁ ≠ l₂ := fun h => hne (congrArg _ h)
        have h1 : b.castSucc.succAbove i ∈ l₁ := by
          rw [← hreconstruct l₁ hl₁, mem_insertSecond_succAbove]; exact hi₁
        have h2 : b.castSucc.succAbove i ∈ l₂ := by
          rw [← hreconstruct l₂ hl₂, mem_insertSecond_succAbove]; exact hi₂
        exact hP.2.2.1 l₁ hl₁ l₂ hl₂ hne' (b.castSucc.succAbove i) h1 h2
      · intro i
        obtain ⟨l, hl, hi⟩ := hP.2.2.2 (b.castSucc.succAbove i)
        refine ⟨removeSecond b l, Finset.mem_image_of_mem _ hl, ?_⟩
        rw [← mem_insertSecond_succAbove b, hreconstruct l hl]
        exact hi
    have hS'_head : ∃ l' ∈ S', l'.head? = some (Fin.last k) := by
      refine ⟨removeSecond b l₀, Finset.mem_image_of_mem _ hl₀, ?_⟩
      rw [hl₀_eq]
      have hne : (Fin.last (k + 1) == b.castSucc) = false :=
        beq_false_of_ne (Fin.castSucc_lt_last b).ne'
      simp [removeSecond, hne]
    refine ⟨(S', b), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, lastHeadFinset, Finset.mem_filter,
        mem_ordPartFinset, Finset.mem_univ, and_true]
      exact ⟨hS'_part, hS'_head⟩
    · ext l
      simp only [S', Finset.image_image, Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨l', hl', rfl⟩
        rwa [hreconstruct l' hl']
      · intro hl
        exact ⟨l, hl, hreconstruct l hl⟩
  · intro ⟨S', b⟩ hx
    simp only [Finset.mem_product, lastHeadFinset, Finset.mem_filter, mem_ordPartFinset,
      Finset.mem_univ, and_true] at hx
    obtain ⟨hP, l₀, hl₀, hhd₀⟩ := hx
    congr 1
    have hinj : Function.Injective (insertSecond b) :=
      Function.LeftInverse.injective (removeSecond_insertSecond b)
    rw [weight, weight, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    have hsum : ∑ l ∈ S', blockWeight (insertSecond b l) =
        ∑ l ∈ S', (blockWeight l + if l.head? = some (Fin.last k) then 1 else 0) :=
      Finset.sum_congr rfl fun l hl => blockWeight_insertSecond b (hP.2.1 l hl).2
    rw [hsum, Finset.sum_add_distrib]
    have huniq_head : ∀ l ∈ S', l.head? = some (Fin.last k) ↔ l = l₀ := by
      intro l hl
      refine ⟨fun hhd => ?_, fun h => h ▸ hhd₀⟩
      by_contra hne
      have h1 : Fin.last k ∈ l := by
        cases l with
        | nil => simp at hhd
        | cons a t => simp only [List.head?_cons, Option.some.injEq] at hhd; simp [hhd]
      have h2 : Fin.last k ∈ l₀ := by
        cases l₀ with
        | nil => simp at hhd₀
        | cons a t => simp only [List.head?_cons, Option.some.injEq] at hhd₀; simp [hhd₀]
      exact hP.2.2.1 l hl l₀ hl₀ hne (Fin.last k) h1 h2
    have hones : ∑ l ∈ S', (if l.head? = some (Fin.last k) then 1 else 0) = 1 := by
      rw [Finset.sum_congr rfl (fun l hl => by rw [if_congr (huniq_head l hl) rfl rfl])]
      simp [hl₀]
    rw [hones]

private lemma F_zero_succ (m : ℕ) : F 0 (m + 1) = P 0 m := by
  classical
  rw [F, ← Finset.sum_filter_add_sum_filter_not (lastHeadFinset 0 (m + 1))
    (fun S => [Fin.last 0] ∈ S), sum_lastSingleton, sum_lastLong_zero, add_zero]

private lemma F_succ_succ (k m : ℕ) :
    F (k + 1) (m + 1) = P (k + 1) m + ((k + 1 : ℕ) : Polynomial ℂ) * Polynomial.X * F k (m + 1) := by
  classical
  rw [F, ← Finset.sum_filter_add_sum_filter_not (lastHeadFinset (k + 1) (m + 1))
    (fun S => [Fin.last (k + 1)] ∈ S), sum_lastSingleton, sum_lastLong_succ]

private lemma P_recurrence (k m : ℕ) :
    P (k + 2) (m + 1) = P (k + 1) m +
      ((k + 1 : ℕ) : Polynomial ℂ) * (1 + Polynomial.X) * P (k + 1) (m + 1) -
      ((k + 1 : ℕ) : Polynomial ℂ) * (k : Polynomial ℂ) * Polynomial.X * P k (m + 1) := by
  have h1 := P_succ_eq_F_add (k + 1) (m + 1)
  have h2 := F_succ_succ k m
  have h3 := P_succ_eq_F_add k (m + 1)
  have hF : F k (m + 1) = P (k + 1) (m + 1) - (k : Polynomial ℂ) * P k (m + 1) :=
    eq_sub_of_add_eq h3.symm
  rw [h1, h2, hF]
  ring

/-! ### Section 3: Tridiagonal matrix representation and Cayley transform -/

private noncomputable def R_poly (n : ℕ) (ξ : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range n,
    Polynomial.C ((2 : ℂ) ^ j * (ξ - Complex.I) ^ (n - 1 - j) *
      (P n (j + 1)).eval ((ξ + Complex.I) / (ξ - Complex.I))) * Polynomial.X ^ j

private lemma R_poly_coeff (n : ℕ) (ξ : ℂ) (j : ℕ) :
    (R_poly n ξ).coeff j =
      if j < n then
        (2 : ℂ) ^ j * (ξ - Complex.I) ^ (n - 1 - j) *
          (P n (j + 1)).eval ((ξ + Complex.I) / (ξ - Complex.I))
      else 0 := by
  classical
  rw [R_poly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

private lemma R_poly_one (ξ : ℂ) : R_poly 1 ξ = 1 := by
  ext j
  rw [R_poly_coeff]
  cases j with
  | zero => simp [P_self]
  | succ j => simp [Polynomial.coeff_one]

private lemma P_two_one : P 2 1 = 1 + Polynomial.X := by
  have h1 := P_succ_eq_F_add 1 1
  have h2 := F_succ_succ 0 0
  have h3 := F_zero_succ 0
  have h4 := P_self 0
  have h5 := P_self 1
  have h6 := P_zero_left 1 le_rfl
  rw [h1, h2, h3, h4, h5, h6]
  ring

private lemma R_poly_two {ξ : ℂ} (hξ : ξ - Complex.I ≠ 0) :
    R_poly 2 ξ = Polynomial.C 2 * Polynomial.X + Polynomial.C (2 * ξ) := by
  ext j
  rw [R_poly_coeff]
  match j with
  | 0 =>
    simp [P_two_one]
    field_simp [hξ]
    ring
  | 1 =>
    simp [P_self]
  | j + 2 =>
    simp

private lemma R_poly_recurrence (k : ℕ) (hk : 1 ≤ k) {ξ : ℂ} (hξ : ξ - Complex.I ≠ 0) :
    R_poly (k + 2) ξ =
      (Polynomial.C 2 * Polynomial.X + Polynomial.C (2 * (k + 1 : ℂ) * ξ)) * R_poly (k + 1) ξ -
      Polynomial.C ((k : ℂ) * (k + 1 : ℂ) * (ξ ^ 2 + 1)) * R_poly k ξ := by
  set z : ℂ := (ξ + Complex.I) / (ξ - Complex.I)
  have h1z : (ξ - Complex.I) * (1 + z) = 2 * ξ := by
    simp only [z]; field_simp [hξ]; ring
  have h2z : (ξ - Complex.I) ^ 2 * z = ξ ^ 2 + 1 := by
    simp only [z]; field_simp [hξ]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -hI
  ext j
  rw [R_poly_coeff, Polynomial.coeff_sub, Polynomial.coeff_C_mul, add_mul,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc (Polynomial.C 2),
    Polynomial.coeff_C_mul]
  by_cases hj : j < k + 2
  · rw [if_pos hj]
    have hrec := congrArg (Polynomial.eval z) (P_recurrence k j)
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast,
      Polynomial.eval_one, Polynomial.eval_X] at hrec
    rw [hrec]
    -- Term 1: P (k + 1) j
    have ht1 : (2 : ℂ) ^ j * (ξ - Complex.I) ^ (k + 2 - 1 - j) * (P (k + 1) j).eval z =
        2 * (if j = 0 then 0 else (R_poly (k + 1) ξ).coeff (j - 1)) := by
      cases j with
      | zero =>
        simp [P_zero_left (k + 1) (by omega)]
      | succ j' =>
        have hj' : j' < k + 1 := by omega
        rw [if_neg (Nat.succ_ne_zero j'), Nat.add_sub_cancel, R_poly_coeff, if_pos hj']
        have hexp : k + 2 - 1 - (j' + 1) = k + 1 - 1 - j' := by omega
        rw [hexp, pow_succ]
        ring
    -- Term 2: (k + 1) * (1 + z) * P (k + 1) (j + 1)
    have ht2 : (2 : ℂ) ^ j * (ξ - Complex.I) ^ (k + 2 - 1 - j) *
        (((k + 1 : ℕ) : ℂ) * (1 + z) * (P (k + 1) (j + 1)).eval z) =
        2 * (k + 1 : ℂ) * ξ * (R_poly (k + 1) ξ).coeff j := by
      rw [R_poly_coeff]
      by_cases hj1 : j < k + 1
      · rw [if_pos hj1]
        have hexp : k + 2 - 1 - j = (k + 1 - 1 - j) + 1 := by omega
        rw [hexp, pow_succ, Nat.cast_add, Nat.cast_one]
        calc (2 : ℂ) ^ j * ((ξ - Complex.I) ^ (k + 1 - 1 - j) * (ξ - Complex.I)) *
            ((↑k + 1) * (1 + z) * (P (k + 1) (j + 1)).eval z)
            = (2 : ℂ) ^ j * (ξ - Complex.I) ^ (k + 1 - 1 - j) * (↑k + 1) *
              ((ξ - Complex.I) * (1 + z)) * (P (k + 1) (j + 1)).eval z := by ring
          _ = (2 : ℂ) ^ j * (ξ - Complex.I) ^ (k + 1 - 1 - j) * (↑k + 1) *
              (2 * ξ) * (P (k + 1) (j + 1)).eval z := by rw [h1z]
          _ = 2 * (↑k + 1) * ξ *
              ((2 : ℂ) ^ j * (ξ - Complex.I) ^ (k + 1 - 1 - j) * (P (k + 1) (j + 1)).eval z) := by
              ring
      · rw [if_neg hj1, mul_zero]
        have hlt : k + 1 < j + 1 := by omega
        simp [P_of_lt hlt]
    -- Term 3: (k + 1) * k * z * P k (j + 1)
    have ht3 : (2 : ℂ) ^ j * (ξ - Complex.I) ^ (k + 2 - 1 - j) *
        (((k + 1 : ℕ) : ℂ) * (k : ℂ) * z * (P k (j + 1)).eval z) =
        (k : ℂ) * (k + 1 : ℂ) * (ξ ^ 2 + 1) * (R_poly k ξ).coeff j := by
      rw [R_poly_coeff]
      by_cases hj0 : j < k
      · rw [if_pos hj0]
        have hexp : k + 2 - 1 - j = (k - 1 - j) + 2 := by omega
        rw [hexp, pow_add, Nat.cast_add, Nat.cast_one]
        calc (2 : ℂ) ^ j * ((ξ - Complex.I) ^ (k - 1 - j) * (ξ - Complex.I) ^ 2) *
            ((↑k + 1) * ↑k * z * (P k (j + 1)).eval z)
            = (2 : ℂ) ^ j * (ξ - Complex.I) ^ (k - 1 - j) * ((↑k + 1) * ↑k) *
              ((ξ - Complex.I) ^ 2 * z) * (P k (j + 1)).eval z := by ring
          _ = (2 : ℂ) ^ j * (ξ - Complex.I) ^ (k - 1 - j) * ((↑k + 1) * ↑k) *
              (ξ ^ 2 + 1) * (P k (j + 1)).eval z := by rw [h2z]
          _ = ↑k * (↑k + 1) * (ξ ^ 2 + 1) *
              ((2 : ℂ) ^ j * (ξ - Complex.I) ^ (k - 1 - j) * (P k (j + 1)).eval z) := by ring
      · rw [if_neg hj0, mul_zero]
        have hlt : k < j + 1 := by omega
        simp [P_of_lt hlt]
    have hsplit : (2 : ℂ) ^ j * (ξ - Complex.I) ^ (k + 2 - 1 - j) *
        ((P (k + 1) j).eval z +
          ((k + 1 : ℕ) : ℂ) * (1 + z) * (P (k + 1) (j + 1)).eval z -
          ((k + 1 : ℕ) : ℂ) * (k : ℂ) * z * (P k (j + 1)).eval z) =
        (2 : ℂ) ^ j * (ξ - Complex.I) ^ (k + 2 - 1 - j) * (P (k + 1) j).eval z +
        (2 : ℂ) ^ j * (ξ - Complex.I) ^ (k + 2 - 1 - j) *
          (((k + 1 : ℕ) : ℂ) * (1 + z) * (P (k + 1) (j + 1)).eval z) -
        (2 : ℂ) ^ j * (ξ - Complex.I) ^ (k + 2 - 1 - j) *
          (((k + 1 : ℕ) : ℂ) * (k : ℂ) * z * (P k (j + 1)).eval z) := by ring
    rw [hsplit, ht1, ht2, ht3]
    cases j with
    | zero => simp
    | succ j' => simp [Polynomial.coeff_X_mul]
  · rw [if_neg hj]
    have hj1 : ¬ (j < k + 1) := by omega
    have hj0 : ¬ (j < k) := by omega
    have hjm1 : ¬ (j - 1 < k + 1) := by omega
    cases j with
    | zero => omega
    | succ j' =>
      simp only [Polynomial.coeff_X_mul, R_poly_coeff, if_neg hj1, if_neg hj0,
        if_neg (show ¬ (j' < k + 1) by omega)]
      ring

private noncomputable def T_mat (r : ℕ) (ξ : ℂ) : Matrix (Fin r) (Fin r) (Polynomial ℂ) :=
  Matrix.of fun i j =>
    if i.val = j.val then
      Polynomial.C 2 * Polynomial.X + Polynomial.C (2 * ((i.val + 1 : ℕ) : ℂ) * ξ)
    else if i.val + 1 = j.val then
      Polynomial.C ((Real.sqrt (((i.val + 1) * (i.val + 2) : ℕ) : ℝ) : ℂ) * (ξ + Complex.I))
    else if j.val + 1 = i.val then
      Polynomial.C ((Real.sqrt (((j.val + 1) * (j.val + 2) : ℕ) : ℝ) : ℂ) * (ξ - Complex.I))
    else 0

private lemma det_T_mat_zero (ξ : ℂ) : (T_mat 0 ξ).det = 1 := by
  simp

private lemma det_T_mat_one (ξ : ℂ) :
    (T_mat 1 ξ).det = Polynomial.C 2 * Polynomial.X + Polynomial.C (2 * ξ) := by
  rw [Matrix.det_fin_one]
  simp [T_mat]

private lemma det_T_mat_succ_succ (k : ℕ) (ξ : ℂ) :
    (T_mat (k + 2) ξ).det =
      (Polynomial.C 2 * Polynomial.X + Polynomial.C (2 * ((k + 2 : ℕ) : ℂ) * ξ)) *
        (T_mat (k + 1) ξ).det -
      Polynomial.C (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * (ξ ^ 2 + 1)) *
        (T_mat k ξ).det := by
  rw [Matrix.det_succ_row (T_mat (k + 2) ξ) (Fin.last (k + 1))]
  let jprev : Fin (k + 2) := (Fin.last k).castSucc
  have hne : jprev ≠ Fin.last (k + 1) := by
    intro h
    have := congrArg Fin.val h
    simp [jprev] at this
  have hsum :
      ∑ j : Fin (k + 2), (-1 : Polynomial ℂ) ^ ((Fin.last (k + 1) : ℕ) + (j : ℕ)) *
          T_mat (k + 2) ξ (Fin.last (k + 1)) j *
          ((T_mat (k + 2) ξ).submatrix (Fin.last (k + 1)).succAbove j.succAbove).det =
        (-1 : Polynomial ℂ) ^ ((Fin.last (k + 1) : ℕ) + (Fin.last (k + 1) : ℕ)) *
          T_mat (k + 2) ξ (Fin.last (k + 1)) (Fin.last (k + 1)) *
          ((T_mat (k + 2) ξ).submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove).det +
        (-1 : Polynomial ℂ) ^ ((Fin.last (k + 1) : ℕ) + (jprev : ℕ)) *
          T_mat (k + 2) ξ (Fin.last (k + 1)) jprev *
          ((T_mat (k + 2) ξ).submatrix (Fin.last (k + 1)).succAbove jprev.succAbove).det := by
    have hsubset : ({Fin.last (k + 1), jprev} : Finset (Fin (k + 2))) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsubset]
    · rw [Finset.sum_pair (Ne.symm hne)]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj1 : j.val ≠ k + 1 := fun h => hj.1 (Fin.ext h)
      have hj2 : j.val ≠ k := fun h => hj.2 (Fin.ext h)
      have hzero : T_mat (k + 2) ξ (Fin.last (k + 1)) j = 0 := by
        simp only [T_mat, Matrix.of_apply, Fin.val_last]
        rw [if_neg (Ne.symm hj1), if_neg (by omega), if_neg (by omega)]
      simp [hzero]
  rw [hsum]
  -- Simplify first minor: submatrix (last (k+1)).succAbove (last (k+1)).succAbove = T_mat (k + 1) ξ
  have hsub1 :
      (T_mat (k + 2) ξ).submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove =
        T_mat (k + 1) ξ := by
    ext i j
    simp [T_mat, Fin.succAbove_last]
  have hsign1 : (-1 : Polynomial ℂ) ^ ((Fin.last (k + 1) : ℕ) + (Fin.last (k + 1) : ℕ)) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  have hentry1 : T_mat (k + 2) ξ (Fin.last (k + 1)) (Fin.last (k + 1)) =
      Polynomial.C 2 * Polynomial.X + Polynomial.C (2 * ((k + 2 : ℕ) : ℂ) * ξ) := by
    simp only [T_mat, Matrix.of_apply, Fin.val_last, ↓reduceIte]
  -- Simplify second minor by expanding along its last column (Fin.last k)
  let M2 : Matrix (Fin (k + 1)) (Fin (k + 1)) (Polynomial ℂ) :=
    (T_mat (k + 2) ξ).submatrix (Fin.last (k + 1)).succAbove jprev.succAbove
  have hM2_det : M2.det =
      Polynomial.C ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ) * (ξ + Complex.I)) *
        (T_mat k ξ).det := by
    rw [Matrix.det_succ_column M2 (Fin.last k)]
    rw [Finset.sum_eq_single (Fin.last k)]
    · have hsign : (-1 : Polynomial ℂ) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have hentry : M2 (Fin.last k) (Fin.last k) =
          Polynomial.C ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ) * (ξ + Complex.I)) := by
        have hcol : jprev.succAbove (Fin.last k) = Fin.last (k + 1) := by
          simp [jprev]
        simp only [M2, Matrix.submatrix_apply, Fin.succAbove_last, hcol, T_mat, Matrix.of_apply,
          Fin.val_castSucc, Fin.val_last, if_neg (show ¬ (k = k + 1) by omega), ↓reduceIte]
      have hsub2 : M2.submatrix (Fin.last k).succAbove (Fin.last k).succAbove = T_mat k ξ := by
        ext i j
        have hcol : jprev.succAbove j.castSucc = j.castSucc.castSucc := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [jprev, Fin.lt_def])]
        simp [M2, Fin.succAbove_last, hcol, T_mat]
      rw [hsign, one_mul, hentry, hsub2]
    · intro i _ hi
      have hcol : jprev.succAbove (Fin.last k) = Fin.last (k + 1) := by
        simp [jprev]
      have hi_val : i.val ≠ k := fun h => hi (Fin.ext h)
      have hzero : M2 i (Fin.last k) = 0 := by
        simp only [M2, Matrix.submatrix_apply, Fin.succAbove_last, hcol, T_mat, Matrix.of_apply,
          Fin.val_castSucc, Fin.val_last]
        rw [if_neg (show ¬ (i.val = k + 1) by omega), if_neg (show ¬ (i.val + 1 = k + 1) by omega),
          if_neg (show ¬ (k + 1 + 1 = i.val) by omega)]
      simp [hzero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsign2 : (-1 : Polynomial ℂ) ^ ((Fin.last (k + 1) : ℕ) + (jprev : ℕ)) = -1 := by
    simp only [Fin.val_last, jprev, Fin.val_castSucc]
    have : k + 1 + k = 2 * k + 1 := by omega
    rw [this, pow_succ, pow_mul]
    norm_num
  have hentry2 : T_mat (k + 2) ξ (Fin.last (k + 1)) jprev =
      Polynomial.C ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ) * (ξ - Complex.I)) := by
    simp only [T_mat, Matrix.of_apply, Fin.val_last, jprev, Fin.val_castSucc,
      if_neg (show ¬ (k + 1 = k) by omega), if_neg (show ¬ (k + 1 + 1 = k) by omega), ↓reduceIte]
  rw [hsign1, one_mul, hentry1, hsub1, hsign2, hentry2, hM2_det]
  have hprod :
      ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ) * (ξ - Complex.I)) *
      ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ) * (ξ + Complex.I)) =
        ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * (ξ ^ 2 + 1) := by
    have hsq : (Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ) *
        (Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ) =
        (((k + 1) * (k + 2) : ℕ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ) * (ξ - Complex.I)) *
        ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ) * (ξ + Complex.I))
        = ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ) *
            (Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ)) * (ξ ^ 2 - Complex.I ^ 2) := by ring
      _ = (((k + 1) * (k + 2) : ℕ) : ℂ) * (ξ ^ 2 - (-1)) := by rw [hsq, hI]
      _ = ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * (ξ ^ 2 + 1) := by push_cast; ring
  have hC :
      Polynomial.C ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ) * (ξ - Complex.I)) *
      Polynomial.C ((Real.sqrt (((k + 1) * (k + 2) : ℕ) : ℝ) : ℂ) * (ξ + Complex.I)) =
      Polynomial.C (((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) * (ξ ^ 2 + 1)) := by
    rw [← Polynomial.C_mul, hprod]
  linear_combination (T_mat k ξ).det * (-hC)

private lemma R_poly_eq_det_T_mat (r : ℕ) {ξ : ℂ} (hξ : ξ - Complex.I ≠ 0) :
    R_poly (r + 1) ξ = (T_mat r ξ).det := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    match r with
    | 0 => rw [R_poly_one, det_T_mat_zero]
    | 1 => rw [R_poly_two hξ, det_T_mat_one]
    | k + 2 =>
      rw [R_poly_recurrence (k + 1) (by omega) hξ, det_T_mat_succ_succ,
        ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      ring

/-! ### Section 4: Positive definiteness of `A`, Hermiticity of `B`, and zero-free half-planes -/

private noncomputable def evalT (r : ℕ) (ξ η : ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (T_mat r ξ).map (Polynomial.evalRingHom η)

private noncomputable def A_mat (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j =>
    if i.val = j.val then (2 * ((i.val + 1 : ℕ) : ℂ))
    else if i.val + 1 = j.val then (Real.sqrt (((i.val + 1) * (i.val + 2) : ℕ) : ℝ) : ℂ)
    else if j.val + 1 = i.val then (Real.sqrt (((j.val + 1) * (j.val + 2) : ℕ) : ℝ) : ℂ)
    else 0

private noncomputable def B_mat (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j =>
    if i.val = j.val then 0
    else if i.val + 1 = j.val then (Real.sqrt (((i.val + 1) * (i.val + 2) : ℕ) : ℝ) : ℂ) * Complex.I
    else if j.val + 1 = i.val then -((Real.sqrt (((j.val + 1) * (j.val + 2) : ℕ) : ℝ) : ℂ) * Complex.I)
    else 0

private lemma evalT_eq_decomp (r : ℕ) (ξ η : ℂ) :
    evalT r ξ η = (2 * η) • (1 : Matrix (Fin r) (Fin r) ℂ) + ξ • A_mat r + B_mat r := by
  ext i j
  simp only [evalT, Matrix.map_apply, T_mat, A_mat, B_mat, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Polynomial.coe_evalRingHom]
  by_cases h1 : i.val = j.val
  · have hij : i = j := Fin.ext h1
    simp [hij]
    ring
  · have hij : i ≠ j := fun h => h1 (congrArg Fin.val h)
    by_cases h2 : i.val + 1 = j.val
    · simp [h1, h2, hij]
      ring
    · by_cases h3 : j.val + 1 = i.val
      · simp [h1, h2, h3, hij]
        ring
      · simp [h1, h2, h3, hij]

private lemma quad_B_im_zero (r : ℕ) (v : Fin r → ℂ) :
    (dotProduct (star v) (B_mat r *ᵥ v)).im = 0 := by
  have hHerm : ∀ i j : Fin r, B_mat r j i = star (B_mat r i j) := by
    intro i j
    simp only [B_mat, Matrix.of_apply]
    by_cases h1 : i.val = j.val
    · simp [h1]
    · by_cases h2 : i.val + 1 = j.val
      · rw [if_neg (Ne.symm h1), if_neg (show ¬ (j.val + 1 = i.val) by omega), if_pos h2,
          if_neg h1, if_pos h2]
        simp
      · by_cases h3 : j.val + 1 = i.val
        · rw [if_neg (Ne.symm h1), if_pos h3, if_neg h1, if_neg h2, if_pos h3]
          simp
        · rw [if_neg (Ne.symm h1), if_neg h3, if_neg h2, if_neg h1, if_neg h2, if_neg h3]
          simp
  have hconj : star (dotProduct (star v) (B_mat r *ᵥ v)) = dotProduct (star v) (B_mat r *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Finset.mul_sum, Pi.star_apply,
      star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hHerm j i]
    ring
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)

private noncomputable def qA_real : (r : ℕ) → (Fin r → ℂ) → ℝ
  | 0, _ => 0
  | s + 1, v =>
    Complex.normSq (v 0) + ((s + 1 : ℕ) : ℝ) * Complex.normSq (v (Fin.last s)) +
      ∑ k : Fin s, Complex.normSq
        ((Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) * v k.castSucc +
          (Real.sqrt ((k.val + 2 : ℕ) : ℝ) : ℂ) * v k.succ)

private lemma quad_A_eq_ofReal (s : ℕ) (v : Fin (s + 1) → ℂ) :
    dotProduct (star v) (A_mat (s + 1) *ᵥ v) = (qA_real (s + 1) v : ℂ) := by
  -- Expand LHS into diagonal + superdiagonal + subdiagonal
  have hLHS : dotProduct (star v) (A_mat (s + 1) *ᵥ v) =
      (∑ i : Fin (s + 1), 2 * ((i.val + 1 : ℕ) : ℂ) * (Complex.normSq (v i) : ℂ)) +
      (∑ k : Fin s, (Real.sqrt (((k.val + 1) * (k.val + 2) : ℕ) : ℝ) : ℂ) *
        (star (v k.castSucc) * v k.succ + star (v k.succ) * v k.castSucc)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    have hsplit : ∀ i : Fin (s + 1),
        ∑ j : Fin (s + 1), star (v i) * (A_mat (s + 1) i j * v j) =
        (2 * ((i.val + 1 : ℕ) : ℂ) * (Complex.normSq (v i) : ℂ)) +
        (if h : i.val + 1 < s + 1 then
          (Real.sqrt (((i.val + 1) * (i.val + 2) : ℕ) : ℝ) : ℂ) *
            (star (v i) * v ⟨i.val + 1, h⟩) else 0) +
        (if h : 0 < i.val then
          (Real.sqrt ((i.val * (i.val + 1) : ℕ) : ℝ) : ℂ) *
            (star (v i) * v ⟨i.val - 1, by omega⟩) else 0) := by
      intro i
      -- Rewrite A_mat as sum of 3 indicator terms
      have hterm : ∀ j : Fin (s + 1),
          star (v i) * (A_mat (s + 1) i j * v j) =
          (if j = i then 2 * ((i.val + 1 : ℕ) : ℂ) * (Complex.normSq (v i) : ℂ) else 0) +
          (if i.val + 1 = j.val then
            (Real.sqrt (((i.val + 1) * (i.val + 2) : ℕ) : ℝ) : ℂ) * (star (v i) * v j) else 0) +
          (if j.val + 1 = i.val then
            (Real.sqrt (((j.val + 1) * (j.val + 2) : ℕ) : ℝ) : ℂ) * (star (v i) * v j) else 0) := by
        intro j
        simp only [A_mat, Matrix.of_apply]
        by_cases h1 : i.val = j.val
        · have hij : j = i := Fin.ext h1.symm
          subst hij
          have hne_succ : ¬ (j.val + 1 = j.val) := by omega
          simp only [↓reduceIte, hne_succ, add_zero]
          have hns : (Complex.normSq (v j) : ℂ) = star (v j) * v j := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj]
          rw [hns]; ring
        · have hij : j ≠ i := fun h => h1 (congrArg Fin.val h).symm
          by_cases h2 : i.val + 1 = j.val
          · have h3 : ¬ (j.val + 1 = i.val) := by omega
            simp only [h1, h2, h3, hij, ↓reduceIte, zero_add, add_zero]
            ring
          · by_cases h3 : j.val + 1 = i.val
            · simp only [h1, h2, h3, hij, ↓reduceIte, zero_add, add_zero]
              ring
            · simp [h1, h2, h3, hij]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · simp
        · split_ifs with hlt
          · rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
            · simp
            · intro j _ hne
              rw [if_neg (fun (h : i.val + 1 = j.val) => hne (Fin.ext h.symm))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · refine Finset.sum_eq_zero fun j _ => ?_
            rw [if_neg (show ¬ (i.val + 1 = j.val) by omega)]
      · split_ifs with hpos
        · rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
          · have h1 : i.val - 1 + 1 = i.val := by omega
            have h2 : i.val - 1 + 2 = i.val + 1 := by omega
            simp [h1, h2]
          · intro j _ hne
            rw [if_neg (fun (h : j.val + 1 = i.val) => hne (Fin.ext (by dsimp; omega)))]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · refine Finset.sum_eq_zero fun j _ => ?_
          rw [if_neg (show ¬ (j.val + 1 = i.val) by omega)]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsup : ∑ i : Fin (s + 1),
        (if h : i.val + 1 < s + 1 then
          (Real.sqrt (((i.val + 1) * (i.val + 2) : ℕ) : ℝ) : ℂ) *
            (star (v i) * v ⟨i.val + 1, h⟩) else 0) =
        ∑ k : Fin s, (Real.sqrt (((k.val + 1) * (k.val + 2) : ℕ) : ℝ) : ℂ) *
          (star (v k.castSucc) * v k.succ) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : k.castSucc.val + 1 < s + 1 := by simp
      rw [dif_pos hk]
      rfl
    have hsub : ∑ i : Fin (s + 1),
        (if h : 0 < i.val then
          (Real.sqrt ((i.val * (i.val + 1) : ℕ) : ℝ) : ℂ) *
            (star (v i) * v ⟨i.val - 1, by omega⟩) else 0) =
        ∑ k : Fin s, (Real.sqrt (((k.val + 1) * (k.val + 2) : ℕ) : ℝ) : ℂ) *
          (star (v k.succ) * v k.castSucc) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : 0 < k.succ.val := by simp
      rw [dif_pos hk]
      rfl
    rw [add_assoc, hsup, hsub, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hLHS]
  -- Expand RHS (qA_real (s + 1) v : ℂ)
  simp only [qA_real, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_sum]
  have hnorm_expand : ∀ k : Fin s,
      (Complex.normSq
        ((Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) * v k.castSucc +
          (Real.sqrt ((k.val + 2 : ℕ) : ℝ) : ℂ) * v k.succ) : ℂ) =
      ((k.val + 1 : ℕ) : ℂ) * (Complex.normSq (v k.castSucc) : ℂ) +
      ((k.val + 2 : ℕ) : ℂ) * (Complex.normSq (v k.succ) : ℂ) +
      (Real.sqrt (((k.val + 1) * (k.val + 2) : ℕ) : ℝ) : ℂ) *
        (star (v k.castSucc) * v k.succ + star (v k.succ) * v k.castSucc) := by
    intro k
    have hns : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [hns, hns, hns]
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq1 : (Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) =
        ((k.val + 1 : ℕ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have hsq2 : (Real.sqrt ((k.val + 2 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((k.val + 2 : ℕ) : ℝ) : ℂ) =
        ((k.val + 2 : ℕ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have hsq12 : (Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) * (Real.sqrt ((k.val + 2 : ℕ) : ℝ) : ℂ) =
        (Real.sqrt (((k.val + 1) * (k.val + 2) : ℕ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_mul]
    linear_combination
      (starRingEnd ℂ (v k.castSucc) * v k.castSucc) * hsq1 +
      (starRingEnd ℂ (v k.succ) * v k.succ) * hsq2 +
      (starRingEnd ℂ (v k.castSucc) * v k.succ + starRingEnd ℂ (v k.succ) * v k.castSucc) * hsq12
  simp_rw [hnorm_expand, Finset.sum_add_distrib]
  have hsum1 : ∑ i : Fin (s + 1), ((i.val + 1 : ℕ) : ℂ) * (Complex.normSq (v i) : ℂ) =
      (∑ k : Fin s, ((k.val + 1 : ℕ) : ℂ) * (Complex.normSq (v k.castSucc) : ℂ)) +
      ((s + 1 : ℕ) : ℂ) * (Complex.normSq (v (Fin.last s)) : ℂ) := by
    rw [Fin.sum_univ_castSucc]
    simp
  have hsum2 : ∑ i : Fin (s + 1), ((i.val + 1 : ℕ) : ℂ) * (Complex.normSq (v i) : ℂ) =
      (Complex.normSq (v 0) : ℂ) +
      ∑ k : Fin s, ((k.val + 2 : ℕ) : ℂ) * (Complex.normSq (v k.succ) : ℂ) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, Nat.cast_one, one_mul, Fin.val_succ]
  have hsum2x : ∑ i : Fin (s + 1), 2 * ((i.val + 1 : ℕ) : ℂ) * (Complex.normSq (v i) : ℂ) =
      ((∑ k : Fin s, ((k.val + 1 : ℕ) : ℂ) * (Complex.normSq (v k.castSucc) : ℂ)) +
        ((s + 1 : ℕ) : ℂ) * (Complex.normSq (v (Fin.last s)) : ℂ)) +
      ((Complex.normSq (v 0) : ℂ) +
        ∑ k : Fin s, ((k.val + 2 : ℕ) : ℂ) * (Complex.normSq (v k.succ) : ℂ)) := by
    rw [← hsum1, ← hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum2x]
  ring

private lemma qA_real_pos (s : ℕ) {v : Fin (s + 1) → ℂ} (hv : v ≠ 0) :
    0 < qA_real (s + 1) v := by
  have hnonneg : 0 ≤ qA_real (s + 1) v := by
    unfold qA_real
    refine add_nonneg (add_nonneg (Complex.normSq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))) ?_
    exact Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hzero' := hzero.symm
  unfold qA_real at hzero'
  have h1 : Complex.normSq (v 0) + ((s + 1 : ℕ) : ℝ) * Complex.normSq (v (Fin.last s)) = 0 := by
    have ha : 0 ≤ Complex.normSq (v 0) + ((s + 1 : ℕ) : ℝ) * Complex.normSq (v (Fin.last s)) :=
      add_nonneg (Complex.normSq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))
    have hb : 0 ≤ ∑ k : Fin s, Complex.normSq
        ((Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) * v k.castSucc +
          (Real.sqrt ((k.val + 2 : ℕ) : ℝ) : ℂ) * v k.succ) :=
      Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    linarith
  have hsum0 : ∑ k : Fin s, Complex.normSq
      ((Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) * v k.castSucc +
        (Real.sqrt ((k.val + 2 : ℕ) : ℝ) : ℂ) * v k.succ) = 0 := by linarith
  have hv0 : v 0 = 0 := by
    have hns0 : Complex.normSq (v 0) = 0 := by
      have ha := Complex.normSq_nonneg (v 0)
      have hb := mul_nonneg (Nat.cast_nonneg (α := ℝ) (s + 1)) (Complex.normSq_nonneg (v (Fin.last s)))
      linarith
    exact Complex.normSq_eq_zero.mp hns0
  have hstep : ∀ k : Fin s,
      (Real.sqrt ((k.val + 1 : ℕ) : ℝ) : ℂ) * v k.castSucc +
        (Real.sqrt ((k.val + 2 : ℕ) : ℝ) : ℂ) * v k.succ = 0 := by
    intro k
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg _)).mp hsum0
      k (Finset.mem_univ k)
    exact Complex.normSq_eq_zero.mp hk0
  have hall : ∀ j : ℕ, (hj : j < s + 1) → v ⟨j, hj⟩ = 0 := by
    intro j
    induction j with
    | zero => intro _; exact hv0
    | succ j ih =>
      intro hj
      have hk : j < s := by omega
      have hst := hstep ⟨j, hk⟩
      have hprev : v (⟨j, hk⟩ : Fin s).castSucc = 0 := ih (by omega)
      rw [hprev, mul_zero, zero_add] at hst
      have hsqrt_ne : (Real.sqrt ((j + 2 : ℕ) : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]
        exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      exact (mul_eq_zero.mp hst).resolve_left hsqrt_ne
  apply hv
  funext i
  exact hall i.val i.isLt

private lemma quad_evalT_im (s : ℕ) (ξ η : ℂ) (v : Fin (s + 1) → ℂ) :
    (dotProduct (star v) (evalT (s + 1) ξ η *ᵥ v)).im =
      2 * η.im * (∑ i : Fin (s + 1), Complex.normSq (v i)) + ξ.im * qA_real (s + 1) v := by
  rw [evalT_eq_decomp]
  have hlin : dotProduct (star v)
      (((2 * η) • (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) + ξ • A_mat (s + 1) +
        B_mat (s + 1)) *ᵥ v) =
      2 * η * ((∑ i : Fin (s + 1), Complex.normSq (v i) : ℝ) : ℂ) +
      ξ * (qA_real (s + 1) v : ℂ) +
      dotProduct (star v) (B_mat (s + 1) *ᵥ v) := by
    have hdot : dotProduct (star v) v = ((∑ i : Fin (s + 1), Complex.normSq (v i) : ℝ) : ℂ) := by
      rw [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, quad_A_eq_ofReal, hdot]
  rw [hlin, Complex.add_im, Complex.add_im, quad_B_im_zero, add_zero]
  simp [Complex.mul_im]

private lemma det_evalT_ne_zero_of_im_pos (s : ℕ) {ξ η : ℂ} (hξ : 0 < ξ.im) (hη : 0 ≤ η.im) :
    (evalT (s + 1) ξ η).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq0 : (dotProduct (star v) (evalT (s + 1) ξ η *ᵥ v)).im = 0 := by
    rw [hMv, dotProduct_zero, Complex.zero_im]
  rw [quad_evalT_im] at hq0
  have h1 : 0 ≤ 2 * η.im * (∑ i : Fin (s + 1), Complex.normSq (v i)) :=
    mul_nonneg (mul_nonneg (by norm_num) hη) (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
  have h2 : 0 < ξ.im * qA_real (s + 1) v := mul_pos hξ (qA_real_pos s hv)
  linarith

private lemma det_evalT_ne_zero_of_im_neg (s : ℕ) {ξ η : ℂ} (hξ : ξ.im < 0) (hη : η.im ≤ 0) :
    (evalT (s + 1) ξ η).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq0 : (dotProduct (star v) (evalT (s + 1) ξ η *ᵥ v)).im = 0 := by
    rw [hMv, dotProduct_zero, Complex.zero_im]
  rw [quad_evalT_im] at hq0
  have h1 : 2 * η.im * (∑ i : Fin (s + 1), Complex.normSq (v i)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hη)
      (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
  have h2 : ξ.im * qA_real (s + 1) v < 0 := mul_neg_of_neg_of_pos hξ (qA_real_pos s hv)
  linarith

/-! ### Section 5: Half-plane Gauss–Lucas lemma and main theorem -/

private lemma log_deriv_prod_linear (c : ℂ) (s : Multiset ℂ) (β : ℂ)
    (heval : (Polynomial.C c * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod).eval β ≠ 0) :
    (Polynomial.derivative (Polynomial.C c * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod)).eval β /
      (Polynomial.C c * (s.map (fun α => Polynomial.X - Polynomial.C α)).prod).eval β =
      (s.map (fun α => (β - α)⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp
  | cons a t ih =>
    set q := Polynomial.C c * (t.map (fun α => Polynomial.X - Polynomial.C α)).prod
    have hprod : Polynomial.C c * ((a ::ₘ t).map (fun α => Polynomial.X - Polynomial.C α)).prod =
        (Polynomial.X - Polynomial.C a) * q := by
      simp only [q, Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [hprod] at heval ⊢
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
    have hba : β - a ≠ 0 := left_ne_zero_of_mul heval
    have hq : q.eval β ≠ 0 := right_ne_zero_of_mul heval
    have hderiv : Polynomial.derivative ((Polynomial.X - Polynomial.C a) * q) =
        q + (Polynomial.X - Polynomial.C a) * Polynomial.derivative q := by
      simp [Polynomial.derivative_mul]
    rw [hderiv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Multiset.map_cons, Multiset.sum_cons, ← ih hq]
    field_simp [hba, hq]

private lemma multiset_sum_im (s : Multiset ℂ) :
    s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma multiset_sum_neg_of_all_neg {s : Multiset ℝ} (hne : s ≠ 0)
    (hneg : ∀ x ∈ s, x < 0) : s.sum < 0 := by
  induction s using Multiset.induction_on with
  | empty => exact (hne rfl).elim
  | cons a t ih =>
    rw [Multiset.sum_cons]
    have ha : a < 0 := hneg a (Multiset.mem_cons_self a t)
    by_cases ht : t = 0
    · simpa [ht] using ha
    · have htneg : t.sum < 0 := ih ht (fun x hx => hneg x (Multiset.mem_cons_of_mem hx))
      linarith

private lemma roots_derivative_im_lt_zero {p : Polynomial ℂ} (hp : p ≠ 0)
    (hroots : ∀ α ∈ p.roots, α.im < 0) :
    ∀ β ∈ (Polynomial.derivative p).roots, β.im < 0 := by
  intro β hβ
  have hdp_ne : Polynomial.derivative p ≠ 0 := Polynomial.ne_zero_of_mem_roots hβ
  have hdp_eval : (Polynomial.derivative p).eval β = 0 :=
    Polynomial.isRoot_of_mem_roots hβ
  by_contra hge
  push Not at hge
  have hp_eval : p.eval β ≠ 0 := by
    intro h0
    have hmem : β ∈ p.roots := (Polynomial.mem_roots hp).mpr h0
    linarith [hroots β hmem]
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hfac : p = Polynomial.C p.leadingCoeff * (p.roots.map (fun α => Polynomial.X - Polynomial.C α)).prod :=
    hsplit.eq_prod_roots
  have hroots_ne : p.roots ≠ 0 := by
    intro h0
    rw [h0] at hfac
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at hfac
    have : Polynomial.derivative p = 0 := by rw [hfac, Polynomial.derivative_C]
    exact hdp_ne this
  have hlog : (p.roots.map (fun α => (β - α)⁻¹)).sum = 0 := by
    have h := log_deriv_prod_linear p.leadingCoeff p.roots β (by rwa [← hfac])
    rw [← hfac, hdp_eval, zero_div] at h
    exact h.symm
  have him0 : (p.roots.map (fun α => ((β - α)⁻¹).im)).sum = 0 := by
    have := congrArg Complex.im hlog
    rw [multiset_sum_im, Multiset.map_map, Complex.zero_im] at this
    exact this
  have him_neg : (p.roots.map (fun α => ((β - α)⁻¹).im)).sum < 0 := by
    refine multiset_sum_neg_of_all_neg (by simpa using hroots_ne) ?_
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨α, hα, rfl⟩
    have hα_im : α.im < 0 := hroots α hα
    have hne : β - α ≠ 0 := by
      intro h0
      have : β.im = α.im := congrArg Complex.im (sub_eq_zero.mp h0)
      linarith
    rw [Complex.inv_im, Complex.sub_im]
    exact div_neg_of_neg_of_pos (by linarith) (Complex.normSq_pos.mpr hne)
  linarith

private lemma coeff_ne_zero_of_roots_im_lt_zero {p : Polynomial ℂ} (hp : p ≠ 0)
    (hroots : ∀ α ∈ p.roots, α.im < 0) {k : ℕ} (hk : k ≤ p.natDegree) :
    p.coeff k ≠ 0 := by
  have hiter : ∀ j : ℕ, j ≤ p.natDegree →
      Polynomial.derivative^[j] p ≠ 0 ∧
      (Polynomial.derivative^[j] p).natDegree = p.natDegree - j ∧
      (∀ α ∈ (Polynomial.derivative^[j] p).roots, α.im < 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨hp, by simp, hroots⟩
    | succ j ih =>
      intro hj
      obtain ⟨hjne, hjdeg, hjroots⟩ := ih (by omega)
      have hdeg_pos : 1 ≤ (Polynomial.derivative^[j] p).natDegree := by omega
      have hsucc_ne : Polynomial.derivative (Polynomial.derivative^[j] p) ≠ 0 := by
        intro h0
        have hlc : (Polynomial.derivative (Polynomial.derivative^[j] p)).coeff
            ((Polynomial.derivative^[j] p).natDegree - 1) = 0 := by simp [h0]
        rw [Polynomial.coeff_derivative] at hlc
        have hexp : (Polynomial.derivative^[j] p).natDegree - 1 + 1 =
            (Polynomial.derivative^[j] p).natDegree := by omega
        have hexp_cast : (((Polynomial.derivative^[j] p).natDegree - 1 : ℕ) : ℂ) + 1 =
            ((Polynomial.derivative^[j] p).natDegree : ℂ) := by
          exact_mod_cast hexp
        rw [hexp, hexp_cast] at hlc
        have hdeg_ne : ((Polynomial.derivative^[j] p).natDegree : ℂ) ≠ 0 := by
          exact_mod_cast (show (Polynomial.derivative^[j] p).natDegree ≠ 0 by omega)
        have hcoeff_ne : (Polynomial.derivative^[j] p).coeff
            (Polynomial.derivative^[j] p).natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr hjne
        exact mul_ne_zero hcoeff_ne hdeg_ne hlc
      rw [Function.iterate_succ_apply']
      refine ⟨hsucc_ne, ?_, roots_derivative_im_lt_zero hjne hjroots⟩
      rw [Polynomial.natDegree_derivative, hjdeg]
      omega
  obtain ⟨hkne, _, hkroots⟩ := hiter k hk
  intro hck
  have h0 : (Polynomial.derivative^[k] p).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add, hck,
      smul_zero]
  have hmem : (0 : ℂ) ∈ (Polynomial.derivative^[k] p).roots := (Polynomial.mem_roots hkne).mpr h0
  have := hkroots 0 hmem
  simp at this

end OMA.P_mo_449688

open Polynomial Matrix Complex OMA.S_mo_449688 OMA.P_mo_449688 in
theorem OMA.solution : type_of% @OMA.S_mo_449688.main := by
  intro n m z hz
  have hP_ne : P n m ≠ 0 := Polynomial.ne_zero_of_mem_roots hz
  have hP_eval : (P n m).eval z = 0 := Polynomial.isRoot_of_mem_roots hz
  -- Rule out degenerate (n, m)
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm : m = 0 := by omega
    subst hm
    cases n with
    | zero =>
      rw [P_self] at hz
      simp at hz
    | succ n' =>
      exact hP_ne (P_zero_left (n' + 1) (by omega))
  have hm_lt_n : m < n := by
    by_contra hge
    rcases lt_or_eq_of_le (not_lt.mp hge) with hlt | heq
    · exact hP_ne (P_of_lt hlt)
    · subst heq
      rw [P_self] at hz
      simp at hz
  -- Handle z = 1 trivially
  by_cases hz1 : z = 1
  · simp [hz1]
  -- Cayley transform ξ = I * (z + 1) / (z - 1)
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  set ξ : ℂ := Complex.I * (z + 1) / (z - 1)
  have hξ_sub : ξ - Complex.I = 2 * Complex.I / (z - 1) := by
    simp only [ξ]; field_simp [hz1']; ring
  have hξ_ne : ξ - Complex.I ≠ 0 := by
    rw [hξ_sub]
    exact div_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hz1'
  have hξ_div : (ξ + Complex.I) / (ξ - Complex.I) = z := by
    have hξ_add : ξ + Complex.I = 2 * Complex.I * z / (z - 1) := by
      simp only [ξ]; field_simp [hz1']; ring
    rw [hξ_add, hξ_sub]
    field_simp [hz1', Complex.I_ne_zero]
  -- Write n = s + 2 so n - 1 = s + 1
  obtain ⟨s, rfl⟩ : ∃ s, n = s + 2 := ⟨n - 2, by omega⟩
  set p : Polynomial ℂ := (T_mat (s + 1) ξ).det
  have hp_eq : p = R_poly (s + 2) ξ := (R_poly_eq_det_T_mat (s + 1) hξ_ne).symm
  have hp_deg : p.natDegree = s + 1 := by
    rw [hp_eq]
    refine le_antisymm ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [R_poly_coeff, if_neg (by omega)]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [R_poly_coeff, if_pos (by omega)]
      simp [P_self]
  have hp_ne : p ≠ 0 := by
    intro h0
    have hlc : p.coeff (s + 1) = 0 := by simp [h0]
    rw [hp_eq, R_poly_coeff, if_pos (by omega)] at hlc
    simp [P_self] at hlc
  have hp_coeff_zero : p.coeff (m - 1) = 0 := by
    rw [hp_eq, R_poly_coeff, if_pos (by omega), hξ_div]
    have hm1 : m - 1 + 1 = m := by omega
    rw [hm1, hP_eval, mul_zero]
  have hp_eval_eq : ∀ η : ℂ, p.eval η = (evalT (s + 1) ξ η).det := by
    intro η
    change (Polynomial.evalRingHom η) (T_mat (s + 1) ξ).det =
      ((T_mat (s + 1) ξ).map (Polynomial.evalRingHom η)).det
    exact (RingHom.map_det (Polynomial.evalRingHom η) (T_mat (s + 1) ξ))
  -- Prove ξ.im = 0 by contradiction using det_evalT_ne_zero and coeff_ne_zero_of_roots_im_lt_zero
  have hξ_im : ξ.im = 0 := by
    rcases lt_trichotomy ξ.im 0 with hneg | hzero | hpos
    · -- Case ξ.im < 0: consider q(η) = p(-η)
      set q : Polynomial ℂ := p.comp (-Polynomial.X)
      have hq_ne : q ≠ 0 := by
        intro h0
        have : q.eval 0 = 0 := by simp [h0]
        have hcomp : q.comp (-Polynomial.X) = p := by
          simp [q, Polynomial.comp_assoc]
        rw [h0, Polynomial.zero_comp] at hcomp
        exact hp_ne hcomp.symm
      have hq_deg : q.natDegree = s + 1 := by
        simp [q, Polynomial.natDegree_comp, hp_deg]
      have hq_roots : ∀ α ∈ q.roots, α.im < 0 := by
        intro α hα
        have hα0 : p.eval (-α) = 0 := by
          have := Polynomial.isRoot_of_mem_roots hα
          simpa [q, Polynomial.eval_comp] using this
        by_contra hge
        push Not at hge
        have hneg_im : (-α).im ≤ 0 := by simp; linarith
        exact det_evalT_ne_zero_of_im_neg s hneg hneg_im (by rw [← hp_eval_eq, hα0])
      have hq_coeff_ne : q.coeff (m - 1) ≠ 0 :=
        coeff_ne_zero_of_roots_im_lt_zero hq_ne hq_roots (by omega)
      have hq_coeff_eq : q.coeff (m - 1) = (-1 : ℂ) ^ (m - 1) * p.coeff (m - 1) := by
        rw [show q = p.sum (fun i a => Polynomial.C a * (-Polynomial.X) ^ i) from
          Polynomial.comp_eq_sum_left]
        rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
        have hterm : ∀ i : ℕ, (Polynomial.C (p.coeff i) * (-Polynomial.X) ^ i).coeff (m - 1) =
            if m - 1 = i then (-1 : ℂ) ^ (m - 1) * p.coeff (m - 1) else 0 := by
          intro i
          rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow,
            ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
          split_ifs with h
          · subst h; ring
          · rfl
        simp_rw [hterm]
        rw [Finset.sum_ite_eq p.support (m - 1)]
        split_ifs with hmem
        · rfl
        · have hp0 : p.coeff (m - 1) = 0 := Polynomial.notMem_support_iff.mp hmem
          rw [hp0, mul_zero]
      rw [hq_coeff_eq, hp_coeff_zero, mul_zero] at hq_coeff_ne
      exact (hq_coeff_ne rfl).elim
    · exact hzero
    · -- Case 0 < ξ.im: directly apply coeff_ne_zero_of_roots_im_lt_zero to p
      have hp_roots : ∀ α ∈ p.roots, α.im < 0 := by
        intro α hα
        have hα0 : p.eval α = 0 := Polynomial.isRoot_of_mem_roots hα
        by_contra hge
        push Not at hge
        exact det_evalT_ne_zero_of_im_pos s hpos hge (by rw [← hp_eval_eq, hα0])
      exact (coeff_ne_zero_of_roots_im_lt_zero hp_ne hp_roots (by omega) hp_coeff_zero).elim
  -- Since ξ.im = 0 and z = (ξ + I) / (ξ - I), ‖z‖ = 1!
  rw [← hξ_div, norm_div]
  have hnorm_eq : ‖ξ + Complex.I‖ = ‖ξ - Complex.I‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    simp [Complex.normSq_apply, hξ_im]
  rw [hnorm_eq, div_self (norm_ne_zero_iff.mpr hξ_ne)]
