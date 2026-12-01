import OMAStatements.S_mo_361349

open OMA.S_mo_361349

section Helpers

private abbrev T := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

private def tmul (x y : T) : T :=
  (x.1 * y.1 + x.2.1 * y.2.2.1,
   x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1,
   x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private def isSL (x : T) : Bool :=
  decide (x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = 1)

private def cls (x : T) : Fin 7 :=
  if x = (2, 0, 0, 2) then 0
  else if x = (1, 0, 0, 1) then 1
  else if x ∈ [(0, 1, 2, 2), (1, 0, 2, 1), (1, 1, 0, 1), (2, 1, 2, 0)] then 2
  else if x ∈ [(0, 2, 1, 1), (1, 2, 1, 0), (2, 0, 1, 2), (2, 2, 0, 2)] then 3
  else if x ∈ [(0, 1, 2, 1), (1, 1, 2, 0), (2, 0, 2, 2), (2, 1, 0, 2)] then 4
  else if x ∈ [(0, 2, 1, 2), (1, 0, 1, 1), (1, 2, 0, 1), (2, 2, 1, 0)] then 5
  else 6

private def rep : Fin 7 → T
  | 0 => (2, 0, 0, 2)
  | 1 => (1, 0, 0, 1)
  | 2 => (0, 1, 2, 2)
  | 3 => (0, 2, 1, 1)
  | 4 => (0, 1, 2, 1)
  | 5 => (0, 2, 1, 2)
  | 6 => (0, 1, 2, 0)

private def allSL : List T :=
  [(2, 0, 0, 2),
   (1, 0, 0, 1),
   (0, 1, 2, 2), (1, 0, 2, 1), (1, 1, 0, 1), (2, 1, 2, 0),
   (0, 2, 1, 1), (1, 2, 1, 0), (2, 0, 1, 2), (2, 2, 0, 2),
   (0, 1, 2, 1), (1, 1, 2, 0), (2, 0, 2, 2), (2, 1, 0, 2),
   (0, 2, 1, 2), (1, 0, 1, 1), (1, 2, 0, 1), (2, 2, 1, 0),
   (0, 1, 2, 0), (0, 2, 1, 0), (1, 1, 1, 2), (1, 2, 2, 2), (2, 1, 1, 1), (2, 2, 2, 1)]

private lemma allSL_nodup : allSL.Nodup := by decide

private lemma mem_allSL_iff : ∀ x : T, x ∈ allSL ↔ isSL x = true := by decide

private lemma rep_mem (i : Fin 7) : rep i ∈ allSL := by
  fin_cases i <;> decide

private lemma conj_rep_exists :
    ∀ x ∈ allSL, ∃ u ∈ allSL, tmul u (rep (cls x)) = tmul x u := by
  decide

private def countProd (k i j : Fin 7) : ℕ :=
  (allSL.filter (fun x => cls x == i)).foldl
    (fun acc x => acc +
      (allSL.filter (fun y => cls y == j && tmul x y == rep k)).length) 0

private def expectedPairs : Fin 7 → List (Fin 7 × Fin 7)
  | 0 => [(0, 1), (1, 0)]
  | 1 => [(0, 0), (1, 1)]
  | 2 => [(0, 3), (1, 2), (2, 1), (2, 6), (3, 0), (3, 6), (4, 4), (4, 5), (5, 4), (5, 5), (6, 2), (6, 3)]
  | 3 => [(0, 2), (1, 3), (2, 0), (2, 6), (3, 1), (3, 6), (4, 4), (4, 5), (5, 4), (5, 5), (6, 2), (6, 3)]
  | 4 => [(0, 5), (1, 4), (2, 2), (2, 3), (3, 2), (3, 3), (4, 1), (4, 6), (5, 0), (5, 6), (6, 4), (6, 5)]
  | 5 => [(0, 4), (1, 5), (2, 2), (2, 3), (3, 2), (3, 3), (4, 0), (4, 6), (5, 1), (5, 6), (6, 4), (6, 5)]
  | 6 => [(0, 6), (1, 6), (6, 0), (6, 1)]

private lemma expectedPairs_nodup : ∀ k : Fin 7, (expectedPairs k).Nodup := by decide

private lemma countProd_mod_two :
    ∀ k i j : Fin 7, countProd k i j % 2 = if (i, j) ∈ expectedPairs k then 1 else 0 := by
  decide

private def ofG (g : G) : T := (g.1 0 0, g.1 0 1, g.1 1 0, g.1 1 1)

private lemma ofG_inj : Function.Injective ofG := by
  intro g₁ g₂ h
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrArg (fun t => t.1) h
  · exact congrArg (fun t => t.2.1) h
  · exact congrArg (fun t => t.2.2.1) h
  · exact congrArg (fun t => t.2.2.2) h

private lemma ofG_mul (g h : G) : ofG (g * h) = tmul (ofG g) (ofG h) := by
  ext <;> simp [ofG, tmul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ofG_one : ofG 1 = (1, 0, 0, 1) := by
  simp [ofG]

private lemma ofG_mem (g : G) : ofG g ∈ allSL := by
  rw [mem_allSL_iff]
  have hdet : g.1.det = 1 := g.2
  rw [Matrix.det_fin_two] at hdet
  simp [isSL, ofG, hdet]

private def toG (x : T) (hx : x ∈ allSL) : G :=
  ⟨!![x.1, x.2.1; x.2.2.1, x.2.2.2], by
    have hsl : isSL x = true := (mem_allSL_iff x).mp hx
    simp only [isSL, decide_eq_true_eq] at hsl
    rw [Matrix.det_fin_two]
    exact hsl⟩

private lemma ofG_toG (x : T) (hx : x ∈ allSL) : ofG (toG x hx) = x := by
  rcases x with ⟨a, b, c, d⟩
  rfl

private def toGEmb : {x : T // x ∈ allSL} ↪ G :=
  ⟨fun x => toG x.1 x.2, by
    intro x y h
    apply Subtype.ext
    have := congrArg ofG h
    simpa [ofG_toG] using this⟩

private noncomputable def allGFinset : Finset G :=
  allSL.attach.toFinset.map toGEmb

private lemma mem_allGFinset (g : G) : g ∈ allGFinset := by
  simp only [allGFinset, Finset.mem_map, List.mem_toFinset, List.mem_attach, true_and,
    Subtype.exists]
  refine ⟨ofG g, ofG_mem g, ofG_inj ?_⟩
  exact ofG_toG (ofG g) (ofG_mem g)

private lemma sum_allGFinset {M : Type*} [AddCommMonoid M] (f : G → M) :
    ∑ g ∈ allGFinset, f g = (allSL.attach.map fun x => f (toG x.1 x.2)).sum := by
  rw [allGFinset, Finset.sum_map]
  have hnd : allSL.attach.Nodup := List.nodup_attach.mpr allSL_nodup
  rw [List.sum_toFinset _ hnd]
  rfl

private lemma coeff_sum_single {K : Type*} [Field K] (e : Algebra2 K) :
    e = ∑ g ∈ allGFinset, MonoidAlgebra.single g (e.coeff g) := by
  apply MonoidAlgebra.coeff_injective
  have hsub : e.coeff.support ⊆ allGFinset := fun g _ => mem_allGFinset g
  have hs := Finsupp.sum_of_support_subset e.coeff hsub
    (fun g v => Finsupp.single g v) (fun _ _ => Finsupp.single_zero _)
  calc e.coeff = e.coeff.sum (fun g v => Finsupp.single g v) := (Finsupp.sum_single e.coeff).symm
    _ = ∑ g ∈ allGFinset, Finsupp.single g (e.coeff g) := hs
    _ = ∑ g ∈ allGFinset, (MonoidAlgebra.single g (e.coeff g)).coeff := rfl
    _ = (∑ g ∈ allGFinset, MonoidAlgebra.single g (e.coeff g)).coeff := by
      simp [MonoidAlgebra.coeff_sum]

private lemma central_conj_eq {K : Type*} [Field K] (e : Algebra2 K) (he : Central e)
    (u y z : G) (h : u * y = z * u) : e.coeff y = e.coeff z := by
  have he_sum := coeff_sum_single e
  have h1 := congrArg (fun a : Algebra2 K => a.coeff (u * y)) (he u)
  have hlhs : (MonoidAlgebra.single u (1 : K) * e).coeff (u * y) = e.coeff y := by
    conv_lhs => rw [he_sum, Finset.mul_sum]
    simp only [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    have hmul : ∀ g : G, (u * g = u * y ↔ g = y) := fun g => mul_left_cancel_iff
    simp only [hmul, Finset.sum_ite_eq', mem_allGFinset, ↓reduceIte]
  have hrhs : (e * MonoidAlgebra.single u (1 : K)).coeff (u * y) = e.coeff z := by
    conv_lhs => rw [he_sum, Finset.sum_mul]
    simp only [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, h]
    have hmul : ∀ g : G, (g * u = z * u ↔ g = z) := fun g => mul_right_cancel_iff
    simp only [hmul, Finset.sum_ite_eq', mem_allGFinset, ↓reduceIte]
  rw [hlhs, hrhs] at h1
  exact h1

private lemma two_eq_zero {K : Type*} [Field K] [CharP K 2] : (2 : K) = 0 :=
  CharP.cast_eq_zero K 2

private lemma nat_cast_mod_two {K : Type*} [Field K] [CharP K 2] (n : ℕ) :
    (n : K) = ((n % 2 : ℕ) : K) := by
  conv_lhs => rw [← Nat.div_add_mod n 2]
  push_cast
  rw [two_eq_zero, zero_mul, zero_add]

private lemma sum_expected_eq {K : Type*} [Field K] (k : Fin 7) (a : Fin 7 → K) :
    ∑ i : Fin 7, ∑ j : Fin 7, ((if (i, j) ∈ expectedPairs k then (1 : ℕ) else 0 : ℕ) : K) * (a i * a j) =
      ((expectedPairs k).map fun p => a p.1 * a p.2).sum := by
  have hrew :
      (∑ i : Fin 7, ∑ j : Fin 7,
        ((if (i, j) ∈ expectedPairs k then (1 : ℕ) else 0 : ℕ) : K) * (a i * a j)) =
      ∑ p ∈ (Finset.univ : Finset (Fin 7 × Fin 7)),
        if p ∈ expectedPairs k then a p.1 * a p.2 else 0 := by
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [hrew, ← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun p => p ∈ expectedPairs k) =
      (expectedPairs k).toFinset := by
    ext p; simp
  rw [hfilt, List.sum_toFinset _ (expectedPairs_nodup k)]

private lemma list_attach_sum {α β : Type*} [AddCommMonoid β] (L : List α) (f : α → β) :
    (L.attach.map fun x => f x.1).sum = (L.map f).sum := by
  rw [List.map_attach_eq_pmap]
  induction L with
  | nil => simp
  | cons x xs _ => simp

private lemma list_comm_sum {α M : Type*} [AddCommMonoid M] (L : List α)
    (f : α → Fin 7 → Fin 7 → M) :
    (L.map fun x => ∑ i : Fin 7, ∑ j : Fin 7, f x i j).sum =
      ∑ i : Fin 7, ∑ j : Fin 7, (L.map fun x => f x i j).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private lemma list_scale_row {α K : Type*} [Semiring K] (L₂ : List α)
    (q : α → Prop) [DecidablePred q] (c : K) :
    (L₂.map fun y => if q y then c else 0).sum =
      ((L₂.map fun y => if q y then (1 : ℕ) else 0).sum : K) * c := by
  induction L₂ with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul, ih]
    split_ifs <;> simp

private lemma list_scale_sum {α K : Type*} [Semiring K] (L₁ L₂ : List α)
    (p : α → α → Prop) [DecidableRel p] (c : K) :
    (L₁.map fun x => (L₂.map fun y => if p x y then c else 0).sum).sum =
      ((L₁.map fun x => (L₂.map fun y => if p x y then (1 : ℕ) else 0).sum).sum : K) * c := by
  induction L₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    rw [list_scale_row, ih]

private lemma list_inner_count (L₂ : List T) (k i j : Fin 7) (x : T) :
    (if cls x = i then
      (L₂.filter (fun y => cls y == j && tmul x y == rep k)).length else 0) =
    (L₂.map fun y =>
      if cls x = i ∧ cls y = j ∧ tmul x y = rep k then 1 else 0).sum := by
  by_cases hxi : cls x = i
  · rw [if_pos hxi]
    induction L₂ with
    | nil => simp
    | cons y ys ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons, Bool.and_eq_true, beq_iff_eq]
      by_cases hy : cls y = j ∧ tmul x y = rep k
      · rw [if_pos hy, List.length_cons, ih, if_pos ⟨hxi, hy⟩]; ring
      · rw [if_neg hy, ih, if_neg (fun h => hy ⟨h.2.1, h.2.2⟩)]; ring
  · rw [if_neg hxi]
    induction L₂ with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [if_neg (fun h => hxi h.1), ← ih]

private lemma list_count_eq (L₁ L₂ : List T) (k i j : Fin 7) :
    (L₁.map fun x =>
      (L₂.map fun y =>
        if cls x = i ∧ cls y = j ∧ tmul x y = rep k then (1 : ℕ) else 0).sum).sum =
      (L₁.filter (fun x => cls x == i)).foldl
        (fun acc x => acc + (L₂.filter (fun y => cls y == j && tmul x y == rep k)).length) 0 := by
  have hfold : ∀ (L : List T) (acc : ℕ),
      L.foldl (fun acc x => acc +
        (L₂.filter (fun y => cls y == j && tmul x y == rep k)).length) acc =
      acc + (L.map fun x =>
        (L₂.filter (fun y => cls y == j && tmul x y == rep k)).length).sum := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      ring
  rw [hfold, zero_add]
  have hfilter_sum : ∀ L : List T,
      ((L.filter (fun x => cls x == i)).map fun x =>
        (L₂.filter (fun y => cls y == j && tmul x y == rep k)).length).sum =
      (L.map fun x =>
        if cls x = i then
          (L₂.filter (fun y => cls y == j && tmul x y == rep k)).length else 0).sum := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons, beq_iff_eq]
      by_cases hxi : cls x = i <;> simp [hxi, ih]
  rw [hfilter_sum]
  congr 1
  exact List.map_congr_left fun x _ => (list_inner_count L₂ k i j x).symm

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_361349.main := by
  intro K _ _ e he hidem
  let repG : Fin 7 → G := fun i => toG (rep i) (rep_mem i)
  let a : Fin 7 → K := fun i => e.coeff (repG i)
  have he_cls : ∀ g : G, e.coeff g = a (cls (ofG g)) := by
    intro g
    obtain ⟨u, hu, hconj⟩ := conj_rep_exists (ofG g) (ofG_mem g)
    refine (central_conj_eq e he (toG u hu) (repG (cls (ofG g))) g ?_).symm
    apply ofG_inj
    rw [ofG_mul, ofG_mul, ofG_toG, ofG_toG]
    exact hconj
  have he_sum := coeff_sum_single e
  have hsq_eval : ∀ k : Fin 7,
      a k = ∑ i : Fin 7, ∑ j : Fin 7,
        ((countProd k i j : ℕ) : K) * (a i * a j) := by
    intro k
    have hcoeff : e.coeff (repG k) = (e * e).coeff (repG k) := by rw [hidem]
    change a k = (e * e).coeff (repG k) at hcoeff
    rw [hcoeff]
    conv_lhs => rw [he_sum]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sum,
      Finsupp.coe_finsetSum, Finset.sum_apply, MonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    simp_rw [he_cls]
    have hrewrite : ∀ x ∈ allGFinset,
        ∑ y ∈ allGFinset,
          (if x * y = repG k then a (cls (ofG x)) * a (cls (ofG y)) else 0) =
        (allSL.map fun y =>
          if tmul (ofG x) y = rep k then a (cls (ofG x)) * a (cls y) else 0).sum := by
      intro x _
      rw [sum_allGFinset]
      have hmap :
          (allSL.attach.map fun y =>
            if x * toG y.1 y.2 = repG k then
              a (cls (ofG x)) * a (cls (ofG (toG y.1 y.2))) else 0).sum =
          (allSL.attach.map fun y =>
            if tmul (ofG x) y.1 = rep k then a (cls (ofG x)) * a (cls y.1) else 0).sum := by
        congr 1
        refine List.map_congr_left fun ⟨y, hy⟩ _ => ?_
        have h_eq : x * toG y hy = repG k ↔ tmul (ofG x) y = rep k := by
          constructor
          · intro hxy
            have := congrArg ofG hxy
            rwa [ofG_mul, ofG_toG, ofG_toG] at this
          · intro hxy
            apply ofG_inj
            rwa [ofG_mul, ofG_toG, ofG_toG]
        simp only [h_eq, ofG_toG]
      rw [hmap]
      exact list_attach_sum allSL (fun y =>
        if tmul (ofG x) y = rep k then a (cls (ofG x)) * a (cls y) else 0)
    rw [Finset.sum_congr rfl hrewrite, sum_allGFinset]
    have hattach :
        (allSL.attach.map fun x =>
          (allSL.map fun y =>
            if tmul (ofG (toG x.1 x.2)) y = rep k then
              a (cls (ofG (toG x.1 x.2))) * a (cls y) else 0).sum).sum =
        (allSL.map fun x =>
          (allSL.map fun y =>
            if tmul x y = rep k then a (cls x) * a (cls y) else 0).sum).sum := by
      have hcongr :
          (allSL.attach.map fun x =>
            (allSL.map fun y =>
              if tmul (ofG (toG x.1 x.2)) y = rep k then
                a (cls (ofG (toG x.1 x.2))) * a (cls y) else 0).sum) =
          (allSL.attach.map fun x =>
            (allSL.map fun y =>
              if tmul x.1 y = rep k then a (cls x.1) * a (cls y) else 0).sum) := by
        refine List.map_congr_left fun ⟨x, hx⟩ _ => ?_
        simp only [ofG_toG]
      rw [hcongr]
      exact list_attach_sum allSL (fun x =>
        (allSL.map fun y =>
          if tmul x y = rep k then a (cls x) * a (cls y) else 0).sum)
    rw [hattach]
    calc (allSL.map fun x =>
          (allSL.map fun y =>
            if tmul x y = rep k then a (cls x) * a (cls y) else 0).sum).sum
        = (allSL.map fun x =>
            (allSL.map fun y =>
              ∑ i : Fin 7, ∑ j : Fin 7,
                if cls x = i ∧ cls y = j ∧ tmul x y = rep k then a i * a j else 0).sum).sum := by
          congr 1
          refine List.map_congr_left fun x _ => ?_
          congr 1
          refine List.map_congr_left fun y _ => ?_
          by_cases hxy : tmul x y = rep k
          · simp only [hxy, ↓reduceIte, and_true]
            have h1 : ∀ i : Fin 7,
                (∑ j : Fin 7, if cls x = i ∧ cls y = j then a i * a j else 0) =
                if i = cls x then a i * a (cls y) else 0 := fun i => by
              by_cases hxi : i = cls x
              · subst hxi; simp
              · simp [hxi, Ne.symm hxi]
            rw [Finset.sum_congr rfl fun i _ => h1 i]
            simp
          · simp [hxy]
      _ = (allSL.map fun x =>
            ∑ i : Fin 7, ∑ j : Fin 7,
              (allSL.map fun y =>
                if cls x = i ∧ cls y = j ∧ tmul x y = rep k then a i * a j else 0).sum).sum := by
          congr 1
          refine List.map_congr_left fun x _ => ?_
          exact list_comm_sum allSL (fun y i j =>
            if cls x = i ∧ cls y = j ∧ tmul x y = rep k then a i * a j else 0)
      _ = ∑ i : Fin 7, ∑ j : Fin 7,
            (allSL.map fun x =>
              (allSL.map fun y =>
                if cls x = i ∧ cls y = j ∧ tmul x y = rep k then a i * a j else 0).sum).sum :=
          list_comm_sum allSL (fun x i j =>
            (allSL.map fun y =>
              if cls x = i ∧ cls y = j ∧ tmul x y = rep k then a i * a j else 0).sum)
      _ = ∑ i : Fin 7, ∑ j : Fin 7,
            ((allSL.map fun x =>
              (allSL.map fun y =>
                if cls x = i ∧ cls y = j ∧ tmul x y = rep k then (1 : ℕ) else 0).sum).sum : K) *
            (a i * a j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          exact list_scale_sum allSL allSL (fun x y => cls x = i ∧ cls y = j ∧ tmul x y = rep k)
            (a i * a j)
      _ = ∑ i : Fin 7, ∑ j : Fin 7, ((countProd k i j : ℕ) : K) * (a i * a j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [list_count_eq allSL allSL k i j]
          rfl
  have hpar : ∀ k : Fin 7,
      a k = ((expectedPairs k).map fun p => a p.1 * a p.2).sum := by
    intro k
    rw [hsq_eval k, ← sum_expected_eq k a]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [nat_cast_mod_two (countProd k i j), countProd_mod_two k i j]
  have h2z : ∀ x : K, x + x = 0 := fun x => by
    have := two_eq_zero (K := K)
    linear_combination x * this
  have eq0 : a 0 = 0 := by
    have h := hpar 0
    simp only [expectedPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have hcomm : a 0 * a 1 + a 1 * a 0 = 0 := by
      rw [mul_comm (a 1) (a 0)]; exact h2z _
    rw [hcomm] at h
    exact h
  have eq6 : a 6 = 0 := by
    have h := hpar 6
    simp only [expectedPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have hc1 : a 0 * a 6 + a 6 * a 0 = 0 := by rw [mul_comm (a 6) (a 0)]; exact h2z _
    have hc2 : a 1 * a 6 + a 6 * a 1 = 0 := by rw [mul_comm (a 6) (a 1)]; exact h2z _
    linear_combination h + hc1 + hc2
  have eq2 : a 2 = a 4 * a 4 + a 5 * a 5 := by
    have h := hpar 2
    simp only [expectedPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have h03 : a 0 * a 3 + a 3 * a 0 = 0 := by rw [mul_comm (a 3) (a 0)]; exact h2z _
    have h12 : a 1 * a 2 + a 2 * a 1 = 0 := by rw [mul_comm (a 2) (a 1)]; exact h2z _
    have h26 : a 2 * a 6 + a 6 * a 2 = 0 := by rw [mul_comm (a 6) (a 2)]; exact h2z _
    have h36 : a 3 * a 6 + a 6 * a 3 = 0 := by rw [mul_comm (a 6) (a 3)]; exact h2z _
    have h45 : a 4 * a 5 + a 5 * a 4 = 0 := by rw [mul_comm (a 5) (a 4)]; exact h2z _
    linear_combination h + h03 + h12 + h26 + h36 + h45
  have eq3 : a 3 = a 4 * a 4 + a 5 * a 5 := by
    have h := hpar 3
    simp only [expectedPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have h02 : a 0 * a 2 + a 2 * a 0 = 0 := by rw [mul_comm (a 2) (a 0)]; exact h2z _
    have h13 : a 1 * a 3 + a 3 * a 1 = 0 := by rw [mul_comm (a 3) (a 1)]; exact h2z _
    have h26 : a 2 * a 6 + a 6 * a 2 = 0 := by rw [mul_comm (a 6) (a 2)]; exact h2z _
    have h36 : a 3 * a 6 + a 6 * a 3 = 0 := by rw [mul_comm (a 6) (a 3)]; exact h2z _
    have h45 : a 4 * a 5 + a 5 * a 4 = 0 := by rw [mul_comm (a 5) (a 4)]; exact h2z _
    linear_combination h + h02 + h13 + h26 + h36 + h45
  have eq4 : a 4 = a 2 * a 2 + a 3 * a 3 := by
    have h := hpar 4
    simp only [expectedPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have h05 : a 0 * a 5 + a 5 * a 0 = 0 := by rw [mul_comm (a 5) (a 0)]; exact h2z _
    have h14 : a 1 * a 4 + a 4 * a 1 = 0 := by rw [mul_comm (a 4) (a 1)]; exact h2z _
    have h23 : a 2 * a 3 + a 3 * a 2 = 0 := by rw [mul_comm (a 3) (a 2)]; exact h2z _
    have h46 : a 4 * a 6 + a 6 * a 4 = 0 := by rw [mul_comm (a 6) (a 4)]; exact h2z _
    have h56 : a 5 * a 6 + a 6 * a 5 = 0 := by rw [mul_comm (a 6) (a 5)]; exact h2z _
    linear_combination h + h05 + h14 + h23 + h46 + h56
  have eq5 : a 5 = a 2 * a 2 + a 3 * a 3 := by
    have h := hpar 5
    simp only [expectedPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    have h04 : a 0 * a 4 + a 4 * a 0 = 0 := by rw [mul_comm (a 4) (a 0)]; exact h2z _
    have h15 : a 1 * a 5 + a 5 * a 1 = 0 := by rw [mul_comm (a 5) (a 1)]; exact h2z _
    have h23 : a 2 * a 3 + a 3 * a 2 = 0 := by rw [mul_comm (a 3) (a 2)]; exact h2z _
    have h46 : a 4 * a 6 + a 6 * a 4 = 0 := by rw [mul_comm (a 6) (a 4)]; exact h2z _
    have h56 : a 5 * a 6 + a 6 * a 5 = 0 := by rw [mul_comm (a 6) (a 5)]; exact h2z _
    linear_combination h + h04 + h15 + h23 + h46 + h56
  have ha23 : a 2 = a 3 := eq2.trans eq3.symm
  have eq4' : a 4 = 0 := by
    rw [eq4, ha23]
    exact h2z (a 3 * a 3)
  have eq5' : a 5 = 0 := by
    rw [eq5, ha23]
    exact h2z (a 3 * a 3)
  have eq2' : a 2 = 0 := by simp [eq2, eq4', eq5']
  have eq3' : a 3 = 0 := by simp [eq3, eq4', eq5']
  have eq1 : a 1 = a 1 * a 1 := by
    have h := hpar 1
    simp only [expectedPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
    rw [eq0, zero_mul, zero_add] at h
    exact h
  have ha1_cases : a 1 = 0 ∨ a 1 = 1 := by
    have hfac : a 1 * (a 1 - 1) = 0 := by linear_combination -eq1
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have ha_zero_other : ∀ g : G, g ≠ 1 → e.coeff g = 0 := fun g hg => by
    rw [he_cls g]
    have hne : cls (ofG g) ≠ 1 := by
      intro hc
      apply hg
      apply ofG_inj
      rw [ofG_one]
      have hmem := ofG_mem g
      clear he_cls he_sum hsq_eval hpar eq0 eq6 eq2 eq3 eq4 eq5 ha23 eq4' eq5' eq2' eq3' eq1 ha1_cases
      revert hmem hc
      decide +revert
    generalize hidx : cls (ofG g) = i at hne
    fin_cases i
    · exact eq0
    · exact absurd rfl hne
    · exact eq2'
    · exact eq3'
    · exact eq4'
    · exact eq5'
    · exact eq6
  rcases ha1_cases with h0 | h1
  · left
    apply MonoidAlgebra.coeff_injective
    ext g
    by_cases hg : g = 1
    · subst hg
      have hrep1 : repG 1 = 1 := by
        apply ofG_inj; rw [ofG_toG, ofG_one]; rfl
      rw [← hrep1]
      exact h0
    · exact ha_zero_other g hg
  · right
    apply MonoidAlgebra.coeff_injective
    ext g
    by_cases hg : g = 1
    · subst hg
      have hrep1 : repG 1 = 1 := by
        apply ofG_inj; rw [ofG_toG, ofG_one]; rfl
      rw [← hrep1]
      simpa [a, hrep1] using h1
    · rw [ha_zero_other g hg]
      change 0 = (MonoidAlgebra.single (1 : G) (1 : K)).coeff g
      simp [MonoidAlgebra.coeff_single, Ne.symm hg]
