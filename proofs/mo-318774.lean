import OMAStatements.S_mo_318774

open OMA.S_mo_318774

noncomputable section

namespace PlackettLuceProof

def plWeight {α : Type*} (w : α → ℝ) : List α → ℝ
  | [] => 1
  | x :: xs => (w x / (w x + (xs.map w).sum)) * plWeight w xs

lemma plWeight_map {α β : Type*} (w : β → ℝ) (f : α → β) :
    ∀ (p : List α), plWeight w (p.map f) = plWeight (w ∘ f) p
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, plWeight, List.map_map, Function.comp_apply, plWeight_map w f xs]

lemma mem_permutations'Aux_map_sum {α : Type*} (w : α → ℝ) (x : α) :
    ∀ (l l' : List α), l' ∈ List.permutations'Aux x l → (l'.map w).sum = w x + (l.map w).sum
  | [], l', hl' => by
    simp only [List.permutations'Aux, List.mem_singleton] at hl'; subst hl'; simp
  | y :: ys, l', hl' => by
    simp only [List.permutations'Aux, List.mem_cons, List.mem_map] at hl'
    rcases hl' with rfl | ⟨l'', hl'', rfl⟩
    · simp
    · simp [mem_permutations'Aux_map_sum w x ys l'' hl'', add_left_comm]

lemma list_map_sum_nonneg {α : Type*} (w : α → ℝ) :
    ∀ (l : List α), (∀ y ∈ l, 0 < w y) → 0 ≤ (l.map w).sum
  | [], _ => le_refl 0
  | y :: ys, h => add_nonneg (le_of_lt (h y (by simp)))
      (list_map_sum_nonneg w ys (fun z hz => h z (by simp [hz])))

lemma sum_map_plWeight_permutations'Aux {α : Type*} (w : α → ℝ) (x : α) (hx : 0 < w x) :
    ∀ (l : List α), (∀ y ∈ l, 0 < w y) →
      ((List.permutations'Aux x l).map (plWeight w)).sum = plWeight w l
  | [], _ => by
    simp only [List.permutations'Aux, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, plWeight, mul_one]
    exact div_self (ne_of_gt hx)
  | y :: ys, hl => by
    have hy : 0 < w y := hl y (by simp)
    have hys : ∀ z ∈ ys, 0 < w z := fun z hz => hl z (by simp [hz])
    have hys_nn : 0 ≤ (ys.map w).sum := list_map_sum_nonneg w ys hys
    have ih' := sum_map_plWeight_permutations'Aux w x hx ys hys
    simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons]
    have hmap : ((List.permutations'Aux x ys).map (plWeight w ∘ List.cons y)).sum =
        (w y / (w y + (w x + (ys.map w).sum))) *
          ((List.permutations'Aux x ys).map (plWeight w)).sum := by
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum <| List.map_congr_left fun l'' hl'' => by
        simp only [Function.comp_apply, plWeight, mem_permutations'Aux_map_sum w x ys l'' hl'']
    rw [hmap, ih']
    simp only [plWeight, List.map_cons, List.sum_cons]
    field_simp
    ring

lemma filter_mem_permutations'Aux {α : Type*} (P : α → Bool) (x : α) (hx : P x = false) :
    ∀ (l l' : List α), l' ∈ List.permutations'Aux x l → l'.filter P = l.filter P
  | [], l', hl' => by
    simp only [List.permutations'Aux, List.mem_singleton] at hl'; subst hl'; simp [hx]
  | y :: ys, l', hl' => by
    simp only [List.permutations'Aux, List.mem_cons, List.mem_map] at hl'
    rcases hl' with rfl | ⟨l'', hl'', rfl⟩
    · simp [hx]
    · simp [List.filter_cons, filter_mem_permutations'Aux P x hx ys l'' hl'']

lemma sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map (fun x => ((f x).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

lemma sum_permutations'_append_filter {α : Type*} (w : α → ℝ) (P : α → Bool) (g : List α → ℝ) :
    ∀ (bs as : List α), (∀ b ∈ bs, P b = false) → (∀ b ∈ bs, 0 < w b) → (∀ a ∈ as, 0 < w a) →
      ((bs ++ as).permutations'.map (fun l => plWeight w l * g (l.filter P))).sum =
        (as.permutations'.map (fun l => plWeight w l * g (l.filter P))).sum
  | [], _, _, _, _ => rfl
  | b :: bs, as, hP, hbs, has => by
    have hbP : P b = false := hP b (by simp)
    have hb : 0 < w b := hbs b (by simp)
    have hbs' : ∀ b' ∈ bs, 0 < w b' := fun b' hb' => hbs b' (by simp [hb'])
    have hP' : ∀ b' ∈ bs, P b' = false := fun b' hb' => hP b' (by simp [hb'])
    rw [List.cons_append, List.permutations', sum_map_flatMap]
    have hcongr : ((bs ++ as).permutations'.map (fun l =>
        ((List.permutations'Aux b l).map (fun l' => plWeight w l' * g (l'.filter P))).sum)).sum =
        ((bs ++ as).permutations'.map (fun l => plWeight w l * g (l.filter P))).sum := by
      congr 1; refine List.map_congr_left fun l hl => ?_
      have hl_pos : ∀ y ∈ l, 0 < w y := fun y hy =>
        (List.mem_append.mp ((List.mem_permutations'.mp hl).mem_iff.mp hy)).elim (hbs' y) (has y)
      have hconst : ((List.permutations'Aux b l).map
          (fun l' => plWeight w l' * g (l'.filter P))).sum =
          ((List.permutations'Aux b l).map (plWeight w)).sum * g (l.filter P) := by
        rw [← List.sum_map_mul_right]
        exact congrArg List.sum <| List.map_congr_left fun l' hl' => by
          rw [filter_mem_permutations'Aux P b hbP l l' hl']
      rw [hconst, sum_map_plWeight_permutations'Aux w b hb l hl_pos]
    rw [hcongr]
    exact sum_permutations'_append_filter w P g bs as hP' hbs' has

lemma marginalize_subset {n : ℕ} (π : Fin n → ℝ) (hπ_pos : ∀ k, 0 < π k)
    (A : Finset (Fin n)) (as : List (Fin n))
    (has_nodup : as.Nodup) (has_mem : ∀ x, x ∈ as ↔ x ∈ A) (g : List (Fin n) → ℝ) :
    ((List.finRange n).permutations'.map (fun l => plWeight π l * g (l.filter (· ∈ A)))).sum =
      (as.permutations'.map (fun l => plWeight π l * g l)).sum := by
  let B : Finset (Fin n) := Finset.univ \ A
  let bs : List (Fin n) := B.toList
  have hperm : List.Perm (List.finRange n) (bs ++ as) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_finRange n) ?_).mpr ?_
    · refine List.nodup_append.mpr ⟨Finset.nodup_toList B, has_nodup, ?_⟩
      rintro x hx1 y hy2 rfl
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx1)).2 ((has_mem x).mp hy2)
    · intro x
      simp [bs, B, has_mem]
      exact (Classical.em (x ∈ A)).symm
  have hperm_list := (List.Perm.permutations' hperm).map (fun l => plWeight π l * g (l.filter (· ∈ A)))
  rw [hperm_list.sum_eq]
  rw [sum_permutations'_append_filter π (fun x => decide (x ∈ A)) g bs as
    (fun b hb => by simp [(Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2])
    (fun b _ => hπ_pos b) (fun a _ => hπ_pos a)]
  congr 1; refine List.map_congr_left fun l hl => ?_
  have hfilt : l.filter (fun x => decide (x ∈ A)) = l := by
    rw [List.filter_eq_self]
    exact fun a ha => decide_eq_true ((has_mem a).mp ((List.mem_permutations'.mp hl).subset ha))
  rw [hfilt]

lemma plWeight_ofFn {α : Type*} (w : α → ℝ) :
    ∀ {m : ℕ} (f : Fin m → α),
      plWeight w (List.ofFn f) = ∏ r : Fin m, w (f r) / ∑ s ∈ Finset.Ici r, w (f s)
  | 0, f => by simp [plWeight]
  | m + 1, f => by
    rw [List.ofFn_succ, plWeight, plWeight_ofFn w _, Fin.prod_univ_succ]
    congr 1
    · congr 1
      have hIci0 : Finset.Ici (0 : Fin (m + 1)) = Finset.univ := by ext s; simp
      rw [hIci0, Fin.sum_univ_succ, List.map_ofFn, List.sum_ofFn]; rfl
    · refine Finset.prod_congr rfl fun r _ => ?_; congr 1
      have hIci : Finset.Ici r.succ = (Finset.Ici r).image Fin.succ := by
        ext s; simp only [Finset.mem_Ici, Finset.mem_image]; constructor
        · intro hs
          have hpos : s ≠ 0 := fun h0 => by subst h0; exact absurd hs (not_le_of_gt (Fin.succ_pos r))
          obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.mpr hpos
          exact ⟨t, Fin.succ_le_succ_iff.mp hs, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact Fin.succ_le_succ_iff.mpr ht
      rw [hIci, Finset.sum_image (fun a _ b _ h => Fin.succ_injective _ h)]

lemma sum_perm_eq_sum_permutations' {n : ℕ} (π : Fin n → ℝ) (F : List (Fin n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), plProb π σ * F (List.ofFn (σ : Fin n → Fin n)) =
      ((List.finRange n).permutations'.map (fun l => plWeight π l * F l)).sum := by
  have hnodup : (List.finRange n).permutations'.Nodup := by
    rw [← (List.permutations_perm_permutations' (List.finRange n)).nodup_iff]
    exact List.nodup_permutations _ (List.nodup_finRange n)
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_bij (fun σ _ => List.ofFn (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_
  · intro σ _
    rw [List.mem_toFinset, List.mem_permutations']
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr σ.injective) (List.nodup_finRange n)).mpr ?_
    intro x; simp only [List.mem_ofFn, List.mem_finRange, iff_true]; exact ⟨σ.symm x, by simp⟩
  · intro σ₁ _ σ₂ _ h; exact DFunLike.coe_injective (List.ofFn_inj.mp h)
  · intro l hl
    rw [List.mem_toFinset, List.mem_permutations'] at hl
    have hlen : l.length = n := by simpa using hl.length_eq
    have hl_nd : l.Nodup := hl.nodup_iff.mpr (List.nodup_finRange n)
    let f : Fin n → Fin n := fun r => l[r.1]'(by omega)
    have hf_inj : Function.Injective f := fun a b hab =>
      Fin.ext ((List.Nodup.getElem_inj_iff hl_nd).mp hab)
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [hlen]); intro i _ _; simp [f]
  · intro σ _; rw [plProb, plWeight_ofFn]

lemma idxOf_filter_lt_iff {α : Type*} [DecidableEq α] (P : α → Bool) {k i : α}
    (hki : k ≠ i) (hkP : P k = true) (hiP : P i = true) :
    ∀ (l : List α), k ∈ l → i ∈ l →
      ((l.filter P).idxOf k < (l.filter P).idxOf i ↔ l.idxOf k < l.idxOf i)
  | [], hk, _ => by simp at hk
  | y :: ys, hk, hi => by
    by_cases hyk : y = k
    · subst hyk
      rw [List.filter_cons_of_pos hkP, List.idxOf_cons_self, List.idxOf_cons_self,
        List.idxOf_cons_ne _ hki, List.idxOf_cons_ne _ hki]
      simp
    · have hky : k ≠ y := fun h => hyk h.symm
      have hk_ys : k ∈ ys := (List.mem_cons.mp hk).resolve_left hky
      by_cases hyi : y = i
      · subst hyi
        rw [List.filter_cons_of_pos hiP, List.idxOf_cons_self, List.idxOf_cons_self,
          List.idxOf_cons_ne _ hyk, List.idxOf_cons_ne _ hyk]
        simp
      · have hiy : i ≠ y := fun h => hyi h.symm
        have hi_ys : i ∈ ys := (List.mem_cons.mp hi).resolve_left hiy
        rw [List.idxOf_cons_ne _ hyk, List.idxOf_cons_ne _ hyi]
        by_cases hyP : P y = true
        · rw [List.filter_cons_of_pos hyP, List.idxOf_cons_ne _ hyk, List.idxOf_cons_ne _ hyi]
          simp only [Nat.succ_lt_succ_iff]
          exact idxOf_filter_lt_iff P hki hkP hiP ys hk_ys hi_ys
        · rw [List.filter_cons_of_neg hyP]
          simp only [Nat.succ_lt_succ_iff]
          exact idxOf_filter_lt_iff P hki hkP hiP ys hk_ys hi_ys

lemma idxOf_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (a : α) :
    ∀ (l : List α), (l.map f).idxOf (f a) = l.idxOf a
  | [] => by simp
  | x :: xs => by
    by_cases hx : x = a
    · subst hx; simp
    · simp [List.idxOf_cons_ne _ hx, List.idxOf_cons_ne _ (fun h => hx (hf h)),
        idxOf_map_of_injective hf a xs]

lemma idxOf_ofFn_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (List.ofFn (σ : Fin n → Fin n)).idxOf x = (σ.symm x : ℕ) := by
  have hnd : (List.ofFn (σ : Fin n → Fin n)).Nodup := List.nodup_ofFn.mpr σ.injective
  have hget : (List.ofFn (σ : Fin n → Fin n))[(σ.symm x : ℕ)]'(by simp) = x := by simp
  calc (List.ofFn (σ : Fin n → Fin n)).idxOf x
      = (List.ofFn (σ : Fin n → Fin n)).idxOf
          ((List.ofFn (σ : Fin n → Fin n))[(σ.symm x : ℕ)]'(by simp)) := by rw [hget]
    _ = (σ.symm x : ℕ) := List.Nodup.idxOf_getElem hnd _ (by simp)

def indBefore {α : Type*} [DecidableEq α] (k i : α) (l : List α) : ℝ :=
  if l.idxOf k < l.idxOf i then 1 else 0

lemma rank_eq_one_add_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ((σ.symm i : ℕ) : ℝ) + 1 =
      1 + ∑ k ∈ Finset.univ.erase i, indBefore k i (List.ofFn (σ : Fin n → Fin n)) := by
  rw [add_comm (1 : ℝ)]; congr 1
  have hcard : (σ.symm i : ℕ) =
      ((Finset.univ.erase i).filter (fun k => σ.symm k < σ.symm i)).card := by
    rw [show (σ.symm i : ℕ) = (Finset.Iio (σ.symm i)).card by simp]
    refine Finset.card_bij (fun r _ => σ r) ?_ (fun a _ b _ h => σ.injective h) ?_
    · intro r hr; simp only [Finset.mem_Iio] at hr
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Equiv.symm_apply_apply]
      refine ⟨fun h => ?_, hr⟩
      have : r = σ.symm i := σ.injective (by simpa using h)
      subst this; exact lt_irrefl _ hr
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hk
      exact ⟨σ.symm k, Finset.mem_Iio.mpr hk.2, by simp⟩
  rw [hcard, Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [indBefore, idxOf_ofFn_perm, Fin.val_fin_lt]

lemma marginalize_inj {n m : ℕ} (π : Fin n → ℝ) (hπ_pos : ∀ k, 0 < π k)
    (f : Fin m → Fin n) (hf : Function.Injective f) (G : List (Fin n) → ℝ)
    (hG : ∀ l, (∀ x, x ∈ l) → G l = G (l.filter (· ∈ Finset.univ.image f))) :
    ∑ σ : Equiv.Perm (Fin n), plProb π σ * G (List.ofFn (σ : Fin n → Fin n)) =
      ((List.finRange m).permutations'.map
        (fun p => plWeight (π ∘ f) p * G (p.map f))).sum := by
  let A : Finset (Fin n) := Finset.univ.image f
  let as : List (Fin n) := (List.finRange m).map f
  have heq : ∑ σ : Equiv.Perm (Fin n), plProb π σ * G (List.ofFn (σ : Fin n → Fin n)) =
      ((List.finRange n).permutations'.map (fun l => plWeight π l * G (l.filter (· ∈ A)))).sum := by
    rw [sum_perm_eq_sum_permutations']; congr 1
    exact List.map_congr_left fun l hl => by
      rw [hG l (fun x => (List.mem_permutations'.mp hl).mem_iff.mpr (by simp))]
  rw [heq, marginalize_subset π hπ_pos A as ((List.nodup_finRange m).map hf) (by simp [as, A]) G]
  dsimp [as]; rw [← List.map_permutations', List.map_map]; congr 1
  exact List.map_congr_left fun p _ => by simp only [Function.comp_apply, plWeight_map]

lemma indBefore_filter_congr {n : ℕ} (A : Finset (Fin n)) {k i : Fin n}
    (hki : k ≠ i) (hkA : k ∈ A) (hiA : i ∈ A) (l : List (Fin n)) (hl : ∀ x, x ∈ l) :
    indBefore k i l = indBefore k i (l.filter (· ∈ A)) := by
  simp only [indBefore, idxOf_filter_lt_iff (fun x => decide (x ∈ A)) hki
    (by simp [hkA]) (by simp [hiA]) l (hl k) (hl i)]

lemma sum_map_mul_indBefore_two {m : ℕ} (L : List (List (Fin m))) (F : List (Fin m) → ℝ)
    (a b c d : Fin m) :
    (L.map (fun p => F p * (indBefore a b p * indBefore c d p))).sum =
      ((L.filter (fun p => decide (p.idxOf a < p.idxOf b) && decide (p.idxOf c < p.idxOf d))).map F).sum := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    have hp : F p * (indBefore a b p * indBefore c d p) =
        if decide (p.idxOf a < p.idxOf b) && decide (p.idxOf c < p.idxOf d) then F p else 0 := by
      simp only [indBefore]; by_cases h1 : p.idxOf a < p.idxOf b <;> by_cases h2 : p.idxOf c < p.idxOf d <;>
        simp [h1, h2]
    rw [List.map_cons, hp, List.sum_cons, List.filter_cons, ih]
    cases decide (p.idxOf a < p.idxOf b) && decide (p.idxOf c < p.idxOf d) <;> simp

lemma sum_plProb_eq_one {n : ℕ} (π : Fin n → ℝ) (hπ_pos : ∀ k, 0 < π k) :
    ∑ σ : Equiv.Perm (Fin n), plProb π σ = 1 := by
  simpa [plWeight] using marginalize_inj π hπ_pos (Fin.elim0 : Fin 0 → Fin n)
    (fun a => Fin.elim0 a) (fun _ => 1) (fun _ _ => rfl)

lemma sum_indBefore_two {n : ℕ} (π : Fin n → ℝ) (hπ_pos : ∀ k, 0 < π k)
    {i k : Fin n} (hki : k ≠ i) :
    ∑ σ : Equiv.Perm (Fin n), plProb π σ * indBefore k i (List.ofFn (σ : Fin n → Fin n)) =
      π k / (π i + π k) := by
  let f : Fin 2 → Fin n := ![i, k]
  have hf : Function.Injective f := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp [f, hki, hki.symm] at hab ⊢
  rw [marginalize_inj π hπ_pos f hf (indBefore k i) fun l hl =>
    indBefore_filter_congr _ hki (Finset.mem_image_of_mem f (Finset.mem_univ 1))
      (Finset.mem_image_of_mem f (Finset.mem_univ 0)) l hl]
  have hind : ∀ p : List (Fin 2), indBefore k i (p.map f) = indBefore 1 0 p * indBefore 1 0 p := fun p => by
    simp only [indBefore]
    change (if (p.map f).idxOf (f 1) < (p.map f).idxOf (f 0) then (1 : ℝ) else 0) = _
    rw [idxOf_map_of_injective hf 1 p, idxOf_map_of_injective hf 0 p]
    split_ifs <;> norm_num
  simp_rw [hind, sum_map_mul_indBefore_two]
  have hfilt : (List.finRange 2).permutations'.filter
      (fun p => decide (p.idxOf 1 < p.idxOf 0) && decide (p.idxOf 1 < p.idxOf 0)) = [[1, 0]] := by decide
  rw [hfilt]
  have hi := hπ_pos i; have hk := hπ_pos k
  simp [plWeight, f]; field_simp; ring

lemma sum_indBefore_three_same {n : ℕ} (π : Fin n → ℝ) (hπ_pos : ∀ k, 0 < π k)
    {i k l : Fin n} (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) :
    ∑ σ : Equiv.Perm (Fin n), plProb π σ *
        (indBefore k i (List.ofFn (σ : Fin n → Fin n)) *
         indBefore l i (List.ofFn (σ : Fin n → Fin n))) =
      π k * π l / ((π i + π k) * (π i + π l)) +
        π i * π k * π l / ((π i + π k) * (π i + π l) * (π i + π k + π l)) := by
  let f : Fin 3 → Fin n := ![i, k, l]
  have hf : Function.Injective f := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp [f, hik, hik.symm, hil, hil.symm, hkl, hkl.symm] at hab ⊢
  rw [marginalize_inj π hπ_pos f hf (fun s => indBefore k i s * indBefore l i s) fun s hs => by
    rw [indBefore_filter_congr _ hik.symm (Finset.mem_image_of_mem f (Finset.mem_univ 1))
          (Finset.mem_image_of_mem f (Finset.mem_univ 0)) s hs,
        indBefore_filter_congr _ hil.symm (Finset.mem_image_of_mem f (Finset.mem_univ 2))
          (Finset.mem_image_of_mem f (Finset.mem_univ 0)) s hs]]
  have hind : ∀ p : List (Fin 3),
      indBefore k i (p.map f) * indBefore l i (p.map f) = indBefore 1 0 p * indBefore 2 0 p := fun p => by
    simp only [indBefore]
    change (if (p.map f).idxOf (f 1) < (p.map f).idxOf (f 0) then (1 : ℝ) else 0) *
        (if (p.map f).idxOf (f 2) < (p.map f).idxOf (f 0) then (1 : ℝ) else 0) = _
    rw [idxOf_map_of_injective hf 1 p, idxOf_map_of_injective hf 0 p, idxOf_map_of_injective hf 2 p]
  simp_rw [hind, sum_map_mul_indBefore_two]
  have hfilt : (List.finRange 3).permutations'.filter
      (fun p => decide (p.idxOf 1 < p.idxOf 0) && decide (p.idxOf 2 < p.idxOf 0)) = [[1, 2, 0], [2, 1, 0]] := by decide
  rw [hfilt]
  have hi := hπ_pos i; have hk := hπ_pos k; have hl := hπ_pos l
  simp [plWeight, f]; field_simp; ring

lemma sum_indBefore_three_first {n : ℕ} (π : Fin n → ℝ) (hπ_pos : ∀ k, 0 < π k)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ σ : Equiv.Perm (Fin n), plProb π σ *
        (indBefore k i (List.ofFn (σ : Fin n → Fin n)) *
         indBefore k j (List.ofFn (σ : Fin n → Fin n))) =
      π k / (π i + π j + π k) := by
  let f : Fin 3 → Fin n := ![i, j, k]
  have hf : Function.Injective f := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp [f, hij, hij.symm, hik, hik.symm, hjk, hjk.symm] at hab ⊢
  rw [marginalize_inj π hπ_pos f hf (fun s => indBefore k i s * indBefore k j s) fun s hs => by
    rw [indBefore_filter_congr _ hik.symm (Finset.mem_image_of_mem f (Finset.mem_univ 2))
          (Finset.mem_image_of_mem f (Finset.mem_univ 0)) s hs,
        indBefore_filter_congr _ hjk.symm (Finset.mem_image_of_mem f (Finset.mem_univ 2))
          (Finset.mem_image_of_mem f (Finset.mem_univ 1)) s hs]]
  have hind : ∀ p : List (Fin 3),
      indBefore k i (p.map f) * indBefore k j (p.map f) = indBefore 2 0 p * indBefore 2 1 p := fun p => by
    simp only [indBefore]
    change (if (p.map f).idxOf (f 2) < (p.map f).idxOf (f 0) then (1 : ℝ) else 0) *
        (if (p.map f).idxOf (f 2) < (p.map f).idxOf (f 1) then (1 : ℝ) else 0) = _
    rw [idxOf_map_of_injective hf 2 p, idxOf_map_of_injective hf 0 p, idxOf_map_of_injective hf 1 p]
  simp_rw [hind, sum_map_mul_indBefore_two]
  have hfilt : (List.finRange 3).permutations'.filter
      (fun p => decide (p.idxOf 2 < p.idxOf 0) && decide (p.idxOf 2 < p.idxOf 1)) = [[2, 0, 1], [2, 1, 0]] := by decide
  rw [hfilt]
  have hi := hπ_pos i; have hj := hπ_pos j; have hk := hπ_pos k
  simp [plWeight, f]; field_simp; ring

lemma sum_indBefore_three_chain {n : ℕ} (π : Fin n → ℝ) (hπ_pos : ∀ k, 0 < π k)
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ σ : Equiv.Perm (Fin n), plProb π σ *
        (indBefore a b (List.ofFn (σ : Fin n → Fin n)) *
         indBefore b c (List.ofFn (σ : Fin n → Fin n))) =
      π a * π b / ((π a + π b + π c) * (π b + π c)) := by
  let f : Fin 3 → Fin n := ![a, b, c]
  have hf : Function.Injective f := fun x y hxy => by
    fin_cases x <;> fin_cases y <;> simp [f, hab, hab.symm, hac, hac.symm, hbc, hbc.symm] at hxy ⊢
  rw [marginalize_inj π hπ_pos f hf (fun s => indBefore a b s * indBefore b c s) fun s hs => by
    rw [indBefore_filter_congr _ hab (Finset.mem_image_of_mem f (Finset.mem_univ 0))
          (Finset.mem_image_of_mem f (Finset.mem_univ 1)) s hs,
        indBefore_filter_congr _ hbc (Finset.mem_image_of_mem f (Finset.mem_univ 1))
          (Finset.mem_image_of_mem f (Finset.mem_univ 2)) s hs]]
  have hind : ∀ p : List (Fin 3),
      indBefore a b (p.map f) * indBefore b c (p.map f) = indBefore 0 1 p * indBefore 1 2 p := fun p => by
    simp only [indBefore]
    change (if (p.map f).idxOf (f 0) < (p.map f).idxOf (f 1) then (1 : ℝ) else 0) *
        (if (p.map f).idxOf (f 1) < (p.map f).idxOf (f 2) then (1 : ℝ) else 0) = _
    rw [idxOf_map_of_injective hf 0 p, idxOf_map_of_injective hf 1 p, idxOf_map_of_injective hf 2 p]
  simp_rw [hind, sum_map_mul_indBefore_two]
  have hfilt : (List.finRange 3).permutations'.filter
      (fun p => decide (p.idxOf 0 < p.idxOf 1) && decide (p.idxOf 1 < p.idxOf 2)) = [[0, 1, 2]] := by decide
  rw [hfilt]
  have ha := hπ_pos a; have hb := hπ_pos b; have hc := hπ_pos c
  simp [plWeight, f]; field_simp; ring

lemma sum_indBefore_four {n : ℕ} (π : Fin n → ℝ) (hπ_pos : ∀ k, 0 < π k)
    {i j k l : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∑ σ : Equiv.Perm (Fin n), plProb π σ *
        (indBefore k i (List.ofFn (σ : Fin n → Fin n)) *
         indBefore l j (List.ofFn (σ : Fin n → Fin n))) =
      (π k / (π i + π k)) * (π l / (π j + π l)) := by
  let f : Fin 4 → Fin n := ![i, j, k, l]
  have hf : Function.Injective f := fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      simp [f, hij, hij.symm, hik, hik.symm, hil, hil.symm, hjk, hjk.symm, hjl, hjl.symm, hkl, hkl.symm] at hab ⊢
  rw [marginalize_inj π hπ_pos f hf (fun s => indBefore k i s * indBefore l j s) fun s hs => by
    rw [indBefore_filter_congr _ hik.symm (Finset.mem_image_of_mem f (Finset.mem_univ 2))
          (Finset.mem_image_of_mem f (Finset.mem_univ 0)) s hs,
        indBefore_filter_congr _ hjl.symm (Finset.mem_image_of_mem f (Finset.mem_univ 3))
          (Finset.mem_image_of_mem f (Finset.mem_univ 1)) s hs]]
  have hind : ∀ p : List (Fin 4),
      indBefore k i (p.map f) * indBefore l j (p.map f) = indBefore 2 0 p * indBefore 3 1 p := fun p => by
    simp only [indBefore]
    change (if (p.map f).idxOf (f 2) < (p.map f).idxOf (f 0) then (1 : ℝ) else 0) *
        (if (p.map f).idxOf (f 3) < (p.map f).idxOf (f 1) then (1 : ℝ) else 0) = _
    rw [idxOf_map_of_injective hf 2 p, idxOf_map_of_injective hf 0 p,
        idxOf_map_of_injective hf 3 p, idxOf_map_of_injective hf 1 p]
  simp_rw [hind, sum_map_mul_indBefore_two]
  have hfilt : (List.finRange 4).permutations'.filter
      (fun p => decide (p.idxOf 2 < p.idxOf 0) && decide (p.idxOf 3 < p.idxOf 1)) =
      [[2, 0, 3, 1], [2, 3, 0, 1], [2, 3, 1, 0], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]] := by decide
  rw [hfilt]
  have hi := hπ_pos i; have hj := hπ_pos j; have hk := hπ_pos k; have hl := hπ_pos l
  simp [plWeight, f]; field_simp; ring

lemma indBefore_sq {α : Type*} [DecidableEq α] (k i : α) (l : List α) :
    indBefore k i l * indBefore k i l = indBefore k i l := by simp [indBefore]

lemma indBefore_anti {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    indBefore j i (List.ofFn (σ : Fin n → Fin n)) *
      indBefore i j (List.ofFn (σ : Fin n → Fin n)) = 0 := by
  simp only [indBefore, idxOf_ofFn_perm, Fin.val_fin_lt]
  split_ifs with h1 h2
  · exact absurd (lt_trans h1 h2) (lt_irrefl _)
  · ring
  · ring
  · ring

lemma main_proof : ∀ (n : ℕ) (π : Fin n → ℝ), (∀ k, 0 < π k) → (∑ k, π k = 1) →
    ∀ (i j : Fin n),
    ∑ σ : Equiv.Perm (Fin n),
      plProb π σ * (((σ.symm i : ℕ) : ℝ) + 1) * (((σ.symm j : ℕ) : ℝ) + 1) =
    expectedRank π i * expectedRank π j +
      if i = j then
        (∑ k ∈ Finset.univ.erase i, π i * π k / (π i + π k) ^ 2) +
        ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
          π i * π k * π l / ((π i + π k) * (π i + π l) * (π i + π k + π l))
      else
        -(π i * π j / (π i + π j) ^ 2) -
        2 * ∑ k ∈ (Finset.univ.erase i).erase j,
          π i * π j * π k ^ 2 /
            ((π i + π j) * (π i + π k) * (π j + π k) * (π i + π j + π k)) := by
  intro n π hπ_pos _ i j
  let R : Fin n → Equiv.Perm (Fin n) → ℝ :=
    fun a σ => ∑ k ∈ Finset.univ.erase a, indBefore k a (List.ofFn (σ : Fin n → Fin n))
  have hL : ∑ σ : Equiv.Perm (Fin n),
      plProb π σ * (((σ.symm i : ℕ) : ℝ) + 1) * (((σ.symm j : ℕ) : ℝ) + 1) =
      1 + (∑ k ∈ Finset.univ.erase i, π k / (π i + π k)) +
        (∑ l ∈ Finset.univ.erase j, π l / (π j + π l)) +
        ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase j,
          ∑ σ : Equiv.Perm (Fin n), plProb π σ *
            (indBefore k i (List.ofFn (σ : Fin n → Fin n)) *
             indBefore l j (List.ofFn (σ : Fin n → Fin n))) := by
    have hexp : ∀ σ : Equiv.Perm (Fin n),
        plProb π σ * (((σ.symm i : ℕ) : ℝ) + 1) * (((σ.symm j : ℕ) : ℝ) + 1) =
        plProb π σ + plProb π σ * R i σ + plProb π σ * R j σ +
          plProb π σ * (R i σ * R j σ) := by
      intro σ; rw [rank_eq_one_add_sum σ i, rank_eq_one_add_sum σ j]
      change plProb π σ * (1 + R i σ) * (1 + R j σ) = _; ring
    simp_rw [hexp, Finset.sum_add_distrib]; congr 1
    · congr 1
      · congr 1
        · exact sum_plProb_eq_one π hπ_pos
        · simp_rw [R, Finset.mul_sum, Finset.sum_comm (s := Finset.univ)]
          exact Finset.sum_congr rfl fun k hk => sum_indBefore_two π hπ_pos (Finset.ne_of_mem_erase hk)
      · simp_rw [R, Finset.mul_sum, Finset.sum_comm (s := Finset.univ)]
        exact Finset.sum_congr rfl fun l hl => sum_indBefore_two π hπ_pos (Finset.ne_of_mem_erase hl)
    · simp_rw [R, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hL]
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]
    have hsplit : ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase i,
        ∑ σ : Equiv.Perm (Fin n), plProb π σ *
          (indBefore k i (List.ofFn (σ : Fin n → Fin n)) *
           indBefore l i (List.ofFn (σ : Fin n → Fin n))) =
        (∑ k ∈ Finset.univ.erase i, π k / (π i + π k)) +
        ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
          (π k * π l / ((π i + π k) * (π i + π l)) +
           π i * π k * π l / ((π i + π k) * (π i + π l) * (π i + π k + π l))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      rw [← Finset.add_sum_erase _ _ hk]; congr 1
      · simp_rw [indBefore_sq]; exact sum_indBefore_two π hπ_pos hki
      · refine Finset.sum_congr rfl fun l hl => sum_indBefore_three_same π hπ_pos hki.symm
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)).symm (Finset.ne_of_mem_erase hl).symm
    have hER : expectedRank π i * expectedRank π i =
        1 + (∑ k ∈ Finset.univ.erase i, π k / (π i + π k)) +
          (∑ k ∈ Finset.univ.erase i, π k / (π i + π k)) +
          ((∑ k ∈ Finset.univ.erase i, π k / (π i + π k)) *
           (∑ l ∈ Finset.univ.erase i, π l / (π i + π l))) := by simp only [expectedRank]; ring
    have hER_sq : (∑ k ∈ Finset.univ.erase i, π k / (π i + π k)) *
        (∑ l ∈ Finset.univ.erase i, π l / (π i + π l)) =
        (∑ k ∈ Finset.univ.erase i, (π k / (π i + π k)) ^ 2) +
        ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
          π k * π l / ((π i + π k) * (π i + π l)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hk]; congr 1
      · ring
      · exact Finset.sum_congr rfl fun l _ => by rw [div_mul_div_comm]
    have hsum_add : ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
        (π k * π l / ((π i + π k) * (π i + π l)) +
         π i * π k * π l / ((π i + π k) * (π i + π l) * (π i + π k + π l))) =
        (∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
          π k * π l / ((π i + π k) * (π i + π l))) +
        ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
          π i * π k * π l / ((π i + π k) * (π i + π l) * (π i + π k + π l)) := by
      simp_rw [Finset.sum_add_distrib]
    have hdiag : ∑ k ∈ Finset.univ.erase i, π k / (π i + π k) =
        (∑ k ∈ Finset.univ.erase i, (π k / (π i + π k)) ^ 2) +
        ∑ k ∈ Finset.univ.erase i, π i * π k / (π i + π k) ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      have hi := hπ_pos i; have hk := hπ_pos k
      field_simp; ring
    rw [hsplit, hER, hER_sq, hsum_add, hdiag]; ring
  · rw [if_neg hij]
    let S := (Finset.univ.erase i).erase j
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hS_eq : S = (Finset.univ.erase j).erase i := by ext x; simp [S, and_comm]
    have hcross : ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase j,
        ∑ σ : Equiv.Perm (Fin n), plProb π σ *
          (indBefore k i (List.ofFn (σ : Fin n → Fin n)) *
           indBefore l j (List.ofFn (σ : Fin n → Fin n))) =
        (∑ k ∈ S, ∑ l ∈ S.erase k, (π k / (π i + π k)) * (π l / (π j + π l))) +
        (∑ k ∈ S, π k / (π i + π j + π k)) +
        (∑ k ∈ S, π k * π j / ((π k + π j + π i) * (π j + π i))) +
        (∑ k ∈ S, π k * π i / ((π k + π i + π j) * (π i + π j))) := by
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hterm_j : ∑ l ∈ Finset.univ.erase j, ∑ σ : Equiv.Perm (Fin n), plProb π σ *
          (indBefore j i (List.ofFn (σ : Fin n → Fin n)) *
           indBefore l j (List.ofFn (σ : Fin n → Fin n))) =
          ∑ k ∈ S, π k * π j / ((π k + π j + π i) * (π j + π i)) := by
        rw [← Finset.add_sum_erase _ _ hi_mem, ← hS_eq]
        have hzero : ∑ σ : Equiv.Perm (Fin n), plProb π σ *
            (indBefore j i (List.ofFn (σ : Fin n → Fin n)) *
             indBefore i j (List.ofFn (σ : Fin n → Fin n))) = 0 := by
          simp_rw [indBefore_anti, mul_zero, Finset.sum_const_zero]
        rw [hzero, zero_add]; refine Finset.sum_congr rfl fun l hl => ?_
        have hlj : l ≠ j := Finset.ne_of_mem_erase hl
        have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
        simpa only [mul_comm (indBefore l j _)] using sum_indBefore_three_chain π hπ_pos hlj hli (Ne.symm hij)
      have hrest : ∑ k ∈ S, ∑ l ∈ Finset.univ.erase j, ∑ σ : Equiv.Perm (Fin n), plProb π σ *
          (indBefore k i (List.ofFn (σ : Fin n → Fin n)) *
           indBefore l j (List.ofFn (σ : Fin n → Fin n))) =
          (∑ k ∈ S, ∑ l ∈ S.erase k, (π k / (π i + π k)) * (π l / (π j + π l))) +
          (∑ k ∈ S, π k / (π i + π j + π k)) +
          (∑ k ∈ S, π k * π i / ((π k + π i + π j) * (π i + π j))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        rw [← Finset.add_sum_erase _ _ hi_mem, ← hS_eq, ← Finset.add_sum_erase _ _ hk]
        rw [sum_indBefore_three_chain π hπ_pos hki hkj hij,
            sum_indBefore_three_first π hπ_pos hij hki.symm hkj.symm]
        have h_kl : ∑ l ∈ S.erase k, ∑ σ : Equiv.Perm (Fin n), plProb π σ *
            (indBefore k i (List.ofFn (σ : Fin n → Fin n)) *
             indBefore l j (List.ofFn (σ : Fin n → Fin n))) =
            ∑ l ∈ S.erase k, (π k / (π i + π k)) * (π l / (π j + π l)) :=
          Finset.sum_congr rfl fun l hl => sum_indBefore_four π hπ_pos hij hki.symm
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))).symm
            hkj.symm (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)).symm
            (Finset.ne_of_mem_erase hl).symm
        rw [h_kl]; ring
      change _ + ∑ k ∈ S, _ = _; rw [hterm_j, hrest]; ring
    have hER : expectedRank π i * expectedRank π j =
        1 + (∑ k ∈ Finset.univ.erase i, π k / (π i + π k)) +
          (∑ l ∈ Finset.univ.erase j, π l / (π j + π l)) +
          ((∑ k ∈ Finset.univ.erase i, π k / (π i + π k)) *
           (∑ l ∈ Finset.univ.erase j, π l / (π j + π l))) := by simp only [expectedRank]; ring
    have hER_prod : (∑ k ∈ Finset.univ.erase i, π k / (π i + π k)) *
        (∑ l ∈ Finset.univ.erase j, π l / (π j + π l)) =
        π i * π j / (π i + π j) ^ 2 +
        (∑ k ∈ S, ∑ l ∈ S.erase k, (π k / (π i + π k)) * (π l / (π j + π l))) +
        (∑ k ∈ S, ((π j / (π i + π j)) * (π k / (π j + π k)) +
          (π k / (π i + π k)) * (π i / (π j + π i)) +
          (π k / (π i + π k)) * (π k / (π j + π k)))) := by
      rw [← Finset.add_sum_erase _ _ hj_mem, add_mul]
      have h1 : (π j / (π i + π j)) * ∑ l ∈ Finset.univ.erase j, π l / (π j + π l) =
          π i * π j / (π i + π j) ^ 2 +
          ∑ k ∈ S, (π j / (π i + π j)) * (π k / (π j + π k)) := by
        rw [← Finset.add_sum_erase _ _ hi_mem, ← hS_eq, mul_add, Finset.mul_sum]; congr 1
        have hi := hπ_pos i; have hj := hπ_pos j
        field_simp; ring
      have h2 : (∑ k ∈ S, π k / (π i + π k)) * ∑ l ∈ Finset.univ.erase j, π l / (π j + π l) =
          (∑ k ∈ S, ∑ l ∈ S.erase k, (π k / (π i + π k)) * (π l / (π j + π l))) +
          (∑ k ∈ S, ((π k / (π i + π k)) * (π i / (π j + π i)) +
            (π k / (π i + π k)) * (π k / (π j + π k)))) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk => ?_
        rw [← Finset.add_sum_erase _ _ hi_mem, ← hS_eq, ← Finset.add_sum_erase _ _ hk,
          mul_add, mul_add, Finset.mul_sum]; ring
      change _ + _ = _; rw [h1, h2]; simp only [Finset.sum_add_distrib]; ring
    have hS_match :
        (∑ k ∈ S, π k / (π i + π j + π k)) +
        (∑ k ∈ S, π k * π j / ((π k + π j + π i) * (π j + π i))) +
        (∑ k ∈ S, π k * π i / ((π k + π i + π j) * (π i + π j))) =
        (∑ k ∈ S, ((π j / (π i + π j)) * (π k / (π j + π k)) +
          (π k / (π i + π k)) * (π i / (π j + π i)) +
          (π k / (π i + π k)) * (π k / (π j + π k)))) -
        2 * ∑ k ∈ S, π i * π j * π k ^ 2 /
          ((π i + π j) * (π i + π k) * (π j + π k) * (π i + π j + π k)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hi := hπ_pos i; have hj := hπ_pos j; have hk := hπ_pos k
      field_simp; ring
    rw [hcross, hER, hER_prod]
    linarith [hS_match]

end PlackettLuceProof

end

theorem OMA.solution : type_of% @OMA.S_mo_318774.main := by
  exact PlackettLuceProof.main_proof
