import OMAStatements.S_oeis_a309514

open OMA.S_oeis_a309514

private def adj (r1 c1 r2 c2 : ℕ) : Bool :=
  (r1 == r2 && (c1 + 1 == c2 || c2 + 1 == c1)) ||
  (c1 == c2 && (r1 + 1 == r2 || r2 + 1 == r1))

private lemma adj_symm {r1 c1 r2 c2 : ℕ} : adj r1 c1 r2 c2 = adj r2 c2 r1 c1 := by
  simp only [adj]
  have b1 : (r1 == r2) = (r2 == r1) := Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
  have b2 : (c1 == c2) = (c2 == c1) := Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact eq_comm)
  have b3 : (c1 + 1 == c2 || c2 + 1 == c1) = (c2 + 1 == c1 || c1 + 1 == c2) := Bool.or_comm _ _
  have b4 : (r1 + 1 == r2 || r2 + 1 == r1) = (r2 + 1 == r1 || r1 + 1 == r2) := Bool.or_comm _ _
  rw [b1, b2, b3, b4, Bool.or_comm]

private lemma adj_iff_adjacent {u v : Cell 7} :
    adj u.1.val u.2.val v.1.val v.2.val = true ↔ adjacent u v := by
  simp only [adj, adjacent, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Fin.ext_iff]

private def hasChord (r c : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | _ :: rest => rest.any (fun p => adj r c p.1 p.2)

private def dfs7 (fuel : ℕ) (r c : ℕ) (saw0 saw6 : Bool) (path : List (ℕ × ℕ)) : ℕ :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
    if path.contains (r, c) then 0
    else if hasChord r c path then 0
    else
      let saw0' := saw0 || (c == 0)
      let saw6' := saw6 || (c == 6)
      if saw0' && saw6' then 0
      else if r == 6 then 1
      else if !path.isEmpty && r == 0 then 0
      else
        let path' := (r, c) :: path
        (if r > 0 then dfs7 fuel (r - 1) c saw0' saw6' path' else 0) +
        (if r < 6 then dfs7 fuel (r + 1) c saw0' saw6' path' else 0) +
        (if c > 0 then dfs7 fuel r (c - 1) saw0' saw6' path' else 0) +
        (if c < 6 then dfs7 fuel r (c + 1) saw0' saw6' path' else 0)

private def dfsList (fuel : ℕ) (r c : ℕ) (saw0 saw6 : Bool) (path : List (ℕ × ℕ)) :
    List (List (ℕ × ℕ)) :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    if path.contains (r, c) then []
    else if hasChord r c path then []
    else
      let saw0' := saw0 || (c == 0)
      let saw6' := saw6 || (c == 6)
      if saw0' && saw6' then []
      else if r == 6 then [(r, c) :: path]
      else if !path.isEmpty && r == 0 then []
      else
        let path' := (r, c) :: path
        (if r > 0 then dfsList fuel (r - 1) c saw0' saw6' path' else []) ++
        (if r < 6 then dfsList fuel (r + 1) c saw0' saw6' path' else []) ++
        (if c > 0 then dfsList fuel r (c - 1) saw0' saw6' path' else []) ++
        (if c < 6 then dfsList fuel r (c + 1) saw0' saw6' path' else [])

private lemma dfsList_length (fuel r c : ℕ) (saw0 saw6 : Bool) (path : List (ℕ × ℕ)) :
    (dfsList fuel r c saw0 saw6 path).length = dfs7 fuel r c saw0 saw6 path := by
  induction fuel generalizing r c saw0 saw6 path with
  | zero => rfl
  | succ fuel ih =>
    simp only [dfsList, dfs7]
    split_ifs <;> simp [ih, Nat.add_assoc]

private lemma t0 : dfs7 49 0 0 false false [] = 1436 := by rfl
private lemma t1_d_d : dfs7 46 3 1 false false [(2, 1), (1, 1), (0, 1)] = 367 := by rfl
private lemma t1_d_l : dfs7 46 2 0 false false [(2, 1), (1, 1), (0, 1)] = 72 := by rfl
private lemma t1_d_r : dfs7 46 2 2 false false [(2, 1), (1, 1), (0, 1)] = 418 := by rfl
private lemma t1_l : dfs7 47 1 0 false false [(1, 1), (0, 1)] = 244 := by rfl
private lemma t1_r_d : dfs7 46 2 2 false false [(1, 2), (1, 1), (0, 1)] = 309 := by rfl
private lemma t1_r_r : dfs7 46 1 3 false false [(1, 2), (1, 1), (0, 1)] = 620 := by rfl
private lemma t2_d : dfs7 47 2 2 false false [(1, 2), (0, 2)] = 428 := by rfl
private lemma t2_l : dfs7 47 1 1 false false [(1, 2), (0, 2)] = 452 := by rfl
private lemma t2_r : dfs7 47 1 3 false false [(1, 2), (0, 2)] = 620 := by rfl
private lemma t3_d : dfs7 47 2 3 false false [(1, 3), (0, 3)] = 303 := by rfl
private lemma t3_l : dfs7 47 1 2 false false [(1, 3), (0, 3)] = 492 := by rfl
private lemma t3_r : dfs7 47 1 4 false false [(1, 3), (0, 3)] = 492 := by rfl

private lemma t1 : dfs7 49 0 1 false false [] = 2030 := by
  have h1 : dfs7 49 0 1 false false [] = dfs7 48 1 1 false false [(0, 1)] := by
    have hz1 : dfs7 48 0 0 false false [(0, 1)] = 0 := rfl
    have hz2 : dfs7 48 0 2 false false [(0, 1)] = 0 := rfl
    rw [dfs7]; simp [hasChord, hz1, hz2]
  have h2 : dfs7 48 1 1 false false [(0, 1)] =
      dfs7 47 2 1 false false [(1, 1), (0, 1)] +
      dfs7 47 1 0 false false [(1, 1), (0, 1)] +
      dfs7 47 1 2 false false [(1, 1), (0, 1)] := by
    rw [dfs7]; simp [hasChord, adj]
    have hz : dfs7 47 0 1 false false [(1, 1), (0, 1)] = 0 := by rw [dfs7]; simp
    omega
  have h3 : dfs7 47 2 1 false false [(1, 1), (0, 1)] = 857 := by
    rw [dfs7]; simp [hasChord, adj]
    have hz : dfs7 46 1 1 false false [(2, 1), (1, 1), (0, 1)] = 0 := by rw [dfs7]; simp
    rw [hz, t1_d_d, t1_d_l, t1_d_r]
  have h4 : dfs7 47 1 2 false false [(1, 1), (0, 1)] = 929 := by
    rw [dfs7]; simp [hasChord, adj]
    have hz1 : dfs7 46 0 2 false false [(1, 2), (1, 1), (0, 1)] = 0 := by
      rw [dfs7]; simp [hasChord, adj]
    have hz2 : dfs7 46 1 1 false false [(1, 2), (1, 1), (0, 1)] = 0 := by rw [dfs7]; simp
    rw [hz1, hz2, t1_r_d, t1_r_r]
  rw [h1, h2, h3, h4, t1_l]

private lemma t2 : dfs7 49 0 2 false false [] = 1500 := by
  have h1 : dfs7 49 0 2 false false [] = dfs7 48 1 2 false false [(0, 2)] := by
    have hz1 : dfs7 48 0 1 false false [(0, 2)] = 0 := rfl
    have hz2 : dfs7 48 0 3 false false [(0, 2)] = 0 := rfl
    rw [dfs7]; simp [hasChord, hz1, hz2]
  have h2 : dfs7 48 1 2 false false [(0, 2)] =
      dfs7 47 2 2 false false [(1, 2), (0, 2)] +
      dfs7 47 1 1 false false [(1, 2), (0, 2)] +
      dfs7 47 1 3 false false [(1, 2), (0, 2)] := by
    rw [dfs7]; simp [hasChord, adj]
    have hz : dfs7 47 0 2 false false [(1, 2), (0, 2)] = 0 := by rw [dfs7]; simp
    omega
  rw [h1, h2, t2_d, t2_l, t2_r]

private lemma t3 : dfs7 49 0 3 false false [] = 1287 := by
  have h1 : dfs7 49 0 3 false false [] = dfs7 48 1 3 false false [(0, 3)] := by
    have hz1 : dfs7 48 0 2 false false [(0, 3)] = 0 := rfl
    have hz2 : dfs7 48 0 4 false false [(0, 3)] = 0 := rfl
    rw [dfs7]; simp [hasChord, hz1, hz2]
  have h2 : dfs7 48 1 3 false false [(0, 3)] =
      dfs7 47 2 3 false false [(1, 3), (0, 3)] +
      dfs7 47 1 2 false false [(1, 3), (0, 3)] +
      dfs7 47 1 4 false false [(1, 3), (0, 3)] := by
    rw [dfs7]; simp [hasChord, adj]
    have hz : dfs7 47 0 3 false false [(1, 3), (0, 3)] = 0 := by rw [dfs7]; simp
    omega
  rw [h1, h2, t3_d, t3_l, t3_r]

private lemma isChain_map {α β : Type*} {R : β → β → Prop} {f : α → β} {l : List α}
    (h : l.IsChain (fun a b => R (f a) (f b))) : (l.map f).IsChain R := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
      rw [List.isChain_cons_cons] at h
      exact ⟨h.1, ih h.2⟩

private lemma isChain_reverse {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ a b, R a b → R b a) {l : List α} (h : l.IsChain R) :
    l.reverse.IsChain R := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  rw [List.length_reverse] at hi
  have hi1 : l.length - 1 - (i + 1) + 1 < l.length := by omega
  have hget := h (l.length - 1 - (i + 1)) hi1
  simp only [List.getElem_reverse]
  have hget' : R l[l.length - 1 - (i + 1)] l[l.length - 1 - i] := by
    simpa [show l.length - 1 - (i + 1) + 1 = l.length - 1 - i by omega] using hget
  exact hsymm _ _ hget'

private lemma adjacent_symm {n : ℕ} {u v : Cell n} (h : adjacent u v) : adjacent v u := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private lemma crossing_map_equiv (f : Cell 7 → Cell 7) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, adjacent u v → adjacent (f u) (f v))
    (hf_spans : ∀ u v, spans u v → spans (f u) (f v))
    {p : List (Cell 7)} (hp : crossing p) : crossing (p.map f) := by
  rcases hp with ⟨hnodup, hchain, u, v, hu, hv, huv⟩
  refine ⟨hnodup.map hf_inj, isChain_map ?_, f u, f v, ?_, ?_, hf_spans u v huv⟩
  · refine hchain.imp ?_
    intro a b hab
    exact hf_adj a b hab
  · simp [List.head?_map, hu]
  · simp [List.getLast?_map, hv]

private lemma winning_map_equiv (f : Cell 7 ≃ Cell 7)
    (hf_adj : ∀ u v, adjacent u v ↔ adjacent (f u) (f v))
    (hf_spans : ∀ u v, spans u v ↔ spans (f u) (f v))
    {p : List (Cell 7)} (hp : winning p) : winning (p.map f) := by
  refine ⟨crossing_map_equiv f f.injective (fun u v => (hf_adj u v).mp)
    (fun u v => (hf_spans u v).mp) hp.1, ?_⟩
  rintro ⟨q, hq_cross, hq_len, hq_sub⟩
  apply hp.2
  refine ⟨q.map f.symm, crossing_map_equiv f.symm f.symm.injective ?_ ?_ hq_cross, ?_, ?_⟩
  · intro u v huv
    rw [hf_adj, f.apply_symm_apply, f.apply_symm_apply]
    exact huv
  · intro u v huv
    rw [hf_spans, f.apply_symm_apply, f.apply_symm_apply]
    exact huv
  · simpa using hq_len
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨z, hz, hyz⟩ := List.mem_map.mp (hq_sub y hy)
    simpa [← hyz] using hz

private def trEquiv : Cell 7 ≃ Cell 7 where
  toFun x := (x.2, x.1)
  invFun x := (x.2, x.1)
  left_inv x := rfl
  right_inv x := rfl

private def reflEquiv : Cell 7 ≃ Cell 7 where
  toFun x := (x.1, Fin.rev x.2)
  invFun x := (x.1, Fin.rev x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp

private def rowWin (p : List (Cell 7)) : Prop :=
  winning p ∧ ∃ c1 c2 : Fin 7, p.head? = some (0, c1) ∧ p.getLast? = some (6, c2)

private def colWin (p : List (Cell 7)) : Prop :=
  winning p ∧ ∃ r1 r2 : Fin 7, p.head? = some (r1, 0) ∧ p.getLast? = some (r2, 6)

private lemma winning_iff_row_or_col {p : List (Cell 7)} :
    winning p → rowWin p ∨ colWin p := by
  intro hp
  obtain ⟨u, v, hu, hv, huv⟩ := hp.1.2.2
  rcases huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
  · refine Or.inl ⟨hp, u.2, v.2, ?_, ?_⟩
    · rw [hu]; congr 1; ext <;> simp [Fin.ext_iff, hu1]
    · rw [hv]; congr 1; ext <;> simp [Fin.ext_iff, hv1]; omega
  · refine Or.inr ⟨hp, u.1, v.1, ?_, ?_⟩
    · rw [hu]; congr 1; ext <;> simp [Fin.ext_iff, hu2]
    · rw [hv]; congr 1; ext <;> simp [Fin.ext_iff, hv2]; omega

private lemma trEquiv_adj (u v : Cell 7) : adjacent u v ↔ adjacent (trEquiv u) (trEquiv v) := by
  simp only [trEquiv, Equiv.coe_fn_mk, adjacent]
  tauto

private lemma trEquiv_spans (u v : Cell 7) : spans u v ↔ spans (trEquiv u) (trEquiv v) := by
  simp only [trEquiv, Equiv.coe_fn_mk, spans]
  tauto

private lemma reflEquiv_adj (u v : Cell 7) :
    adjacent u v ↔ adjacent (reflEquiv u) (reflEquiv v) := by
  simp only [reflEquiv, Equiv.coe_fn_mk, adjacent, Fin.ext_iff, Fin.val_rev]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · refine Or.inl ⟨h1, Or.inr ?_⟩; omega
    · refine Or.inl ⟨h1, Or.inl ?_⟩; omega
    · refine Or.inr ⟨by omega, Or.inl h2⟩
    · refine Or.inr ⟨by omega, Or.inr h2⟩
  · rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · refine Or.inl ⟨h1, Or.inr ?_⟩; omega
    · refine Or.inl ⟨h1, Or.inl ?_⟩; omega
    · refine Or.inr ⟨by omega, Or.inl h2⟩
    · refine Or.inr ⟨by omega, Or.inr h2⟩

private lemma crossing_refl_or_rev {q : List (Cell 7)} (hq : crossing q) :
    ∃ q' : List (Cell 7), crossing q' ∧ q'.length = q.length ∧ ∀ x ∈ q', x ∈ q.map reflEquiv := by
  obtain ⟨hnd, hch, u, v, hu, hv, huv⟩ := hq
  have hnd' : (q.map reflEquiv).Nodup := hnd.map reflEquiv.injective
  have hch' : (q.map reflEquiv).IsChain adjacent :=
    isChain_map (hch.imp fun a b hab => (reflEquiv_adj a b).mp hab)
  rcases huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
  · refine ⟨q.map reflEquiv, ⟨hnd', hch', reflEquiv u, reflEquiv v, ?_, ?_, Or.inl ⟨hu1, hv1⟩⟩,
      by simp, fun _ hx => hx⟩
    · simp [List.head?_map, hu]
    · simp [List.getLast?_map, hv]
  · refine ⟨(q.map reflEquiv).reverse, ⟨List.nodup_reverse.mpr hnd',
      isChain_reverse (fun _ _ => adjacent_symm) hch', reflEquiv v, reflEquiv u, ?_, ?_,
      Or.inr ⟨?_, ?_⟩⟩, by simp, fun x hx => List.mem_reverse.mp hx⟩
    · simp [List.head?_reverse, List.getLast?_map, hv]
    · simp [List.getLast?_reverse, List.head?_map, hu]
    · simp [reflEquiv, Fin.val_rev]; omega
    · simp [reflEquiv, Fin.val_rev]; have := u.2.isLt; omega

private lemma winning_reflEquiv_of_row {p : List (Cell 7)} {c1 c2 : Fin 7}
    (hp : winning p) (hh : p.head? = some (0, c1)) (hl : p.getLast? = some (6, c2)) :
    winning (p.map reflEquiv) := by
  refine ⟨⟨hp.1.1.map reflEquiv.injective,
    isChain_map (hp.1.2.1.imp fun a b hab => (reflEquiv_adj a b).mp hab),
    reflEquiv (0, c1), reflEquiv (6, c2),
    by simp [List.head?_map, hh], by simp [List.getLast?_map, hl], Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨q, hq_cross, hq_len, hq_sub⟩
  obtain ⟨q', hq'_cross, hq'_len, hq'_sub⟩ := crossing_refl_or_rev hq_cross
  apply hp.2
  refine ⟨q', hq'_cross, by simpa [hq'_len] using hq_len, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hq'_sub x hx)
  obtain ⟨z, hz, hyz⟩ := List.mem_map.mp (hq_sub y hy)
  have hrefl_inv : ∀ c : Cell 7, reflEquiv (reflEquiv c) = c := by
    intro c; ext <;> simp [reflEquiv]
  simpa [← hyz, hrefl_inv] using hz

private lemma ncard_colWin_eq_rowWin :
    Set.ncard {p : List (Cell 7) | colWin p} = Set.ncard {p : List (Cell 7) | rowWin p} := by
  let f : List (Cell 7) → List (Cell 7) := List.map trEquiv
  have hf_inj : Function.Injective f := List.map_injective_iff.mpr trEquiv.injective
  have himg : f '' {p : List (Cell 7) | rowWin p} = {p : List (Cell 7) | colWin p} := by
    ext q
    simp only [Set.mem_image, Set.mem_setOf_eq, f]
    constructor
    · rintro ⟨p, ⟨hpw, c1, c2, hh, hl⟩, rfl⟩
      refine ⟨winning_map_equiv trEquiv trEquiv_adj trEquiv_spans hpw, c1, c2, ?_, ?_⟩
      · simp [List.head?_map, hh, trEquiv]
      · simp [List.getLast?_map, hl, trEquiv]
    · rintro ⟨hqw, r1, r2, hh, hl⟩
      refine ⟨q.map trEquiv, ⟨winning_map_equiv trEquiv trEquiv_adj trEquiv_spans hqw, r1, r2, ?_, ?_⟩, ?_⟩
      · simp [List.head?_map, hh, trEquiv]
      · simp [List.getLast?_map, hl, trEquiv]
      · rw [List.map_map]
        have : (⇑trEquiv ∘ ⇑trEquiv) = id := by ext x <;> rfl
        rw [this, List.map_id]
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]

private lemma rowWin_no_chord {p : List (Cell 7)} (hp : winning p) :
    ∀ i j, i + 1 < j → (hi : i < p.length) → (hj : j < p.length) →
      ¬ adjacent p[i] p[j] := by
  intro i j hij hi hj hadj
  apply hp.2
  let q := p.take (i + 1) ++ p.drop j
  have hsub : ∀ x ∈ q, x ∈ p := by
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact List.mem_of_mem_take hx1
    · exact List.mem_of_mem_drop hx2
  have hnodup : q.Nodup := by
    have hsublist : q.Sublist p := by
      have hp_eq : p = p.take (i + 1) ++ (p.drop (i + 1)).take (j - (i + 1)) ++ p.drop j := by
        calc
          p = p.take (i + 1) ++ p.drop (i + 1) := (List.take_append_drop (i + 1) p).symm
          _ = p.take (i + 1) ++ ((p.drop (i + 1)).take (j - (i + 1)) ++
                (p.drop (i + 1)).drop (j - (i + 1))) := by
              congr 1; exact (List.take_append_drop (j - (i + 1)) (p.drop (i + 1))).symm
          _ = p.take (i + 1) ++ (p.drop (i + 1)).take (j - (i + 1)) ++ p.drop j := by
              rw [← List.append_assoc, List.drop_drop, show i + 1 + (j - (i + 1)) = j by omega]
      have h1 : (p.take (i + 1) ++ [] ++ p.drop j).Sublist
          (p.take (i + 1) ++ (p.drop (i + 1)).take (j - (i + 1)) ++ p.drop j) :=
        ((List.nil_sublist _).append_left _).append_right _
      simpa [q, ← hp_eq] using h1
    exact hp.1.1.sublist hsublist
  have hchain : q.IsChain adjacent := by
    refine List.IsChain.append (hp.1.2.1.take (i + 1)) (hp.1.2.1.drop j) ?_
    intro x hx y hy
    rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel, List.getElem?_eq_getElem hi,
      Option.some_or, Option.mem_some_iff] at hx
    rw [List.head?_drop, List.getElem?_eq_getElem hj, Option.mem_some_iff] at hy
    subst hx hy
    exact hadj
  have hhead : q.head? = p.head? := by
    simp only [q, List.head?_append, List.head?_take, show i + 1 ≠ 0 by omega, ↓reduceIte]
    cases p <;> simp at hi ⊢
  have hlast : q.getLast? = p.getLast? := by
    simp only [q, List.getLast?_append, List.getLast?_drop, show ¬ p.length ≤ j by omega, ↓reduceIte]
    cases hgl : p.getLast? with
    | none => simp [List.getLast?_eq_none_iff] at hgl; subst hgl; simp at hj
    | some x => simp
  obtain ⟨u, v, hu, hv, huv⟩ := hp.1.2.2
  refine ⟨q, ⟨hnodup, hchain, u, v, hhead ▸ hu, hlast ▸ hv, huv⟩, ?_, hsub⟩
  simp [q, Nat.min_eq_left (by omega : i + 1 ≤ p.length)]
  omega

private lemma rowWin_no_r0 {p : List (Cell 7)} (hp : rowWin p) :
    ∀ i, 0 < i → (hi : i < p.length) → p[i].1.val ≠ 0 := by
  intro i hi0 hi hr0
  apply hp.1.2
  let q := p.drop i
  obtain ⟨c1, c2, hhead, hlast⟩ := hp.2
  have hchain : q.IsChain adjacent := hp.1.1.2.1.drop i
  have hnodup : q.Nodup := hp.1.1.1.sublist (List.drop_sublist i p)
  have hq_head : q.head? = some p[i] := by simp [q, List.head?_drop, List.getElem?_eq_getElem hi]
  have hq_last : q.getLast? = some (6, c2) := by
    simp [q, List.getLast?_drop, hlast, show p.length > i by omega]
  have hspans : spans p[i] (6, c2) := Or.inl ⟨hr0, rfl⟩
  refine ⟨q, ⟨hnodup, hchain, p[i], (6, c2), hq_head, hq_last, hspans⟩, ?_,
    fun x hx => List.mem_of_mem_drop hx⟩
  simp [q]; omega

private lemma rowWin_no_r6 {p : List (Cell 7)} (hp : rowWin p) :
    ∀ i, (hi : i + 1 < p.length) → (p[i]'(by omega)).1.val ≠ 6 := by
  intro i hi hr6
  have hi_lt : i < p.length := by omega
  apply hp.1.2
  let q := p.take (i + 1)
  obtain ⟨c1, c2, hhead, hlast⟩ := hp.2
  have hchain : q.IsChain adjacent := hp.1.1.2.1.take (i + 1)
  have hnodup : q.Nodup := hp.1.1.1.sublist (List.take_sublist (i + 1) p)
  have hq_head : q.head? = some (0, c1) := by
    simp [q, List.head?_take, hhead]
  have hq_last : q.getLast? = some p[i] := by
    rw [List.getLast?_take, if_neg (by omega), Nat.add_sub_cancel,
      List.getElem?_eq_getElem hi_lt, Option.some_or]
  have hspans : spans (0, c1) p[i] := Or.inl ⟨rfl, by omega⟩
  refine ⟨q, ⟨hnodup, hchain, (0, c1), p[i], hq_head, hq_last, hspans⟩, ?_,
    fun x hx => List.mem_of_mem_take hx⟩
  simp [q]; omega

private lemma rowWin_no_c0_and_c6 {p : List (Cell 7)} (hp : rowWin p) :
    ¬ ((∃ x ∈ p, x.2.val = 0) ∧ (∃ x ∈ p, x.2.val = 6)) := by
  rintro ⟨⟨x0, hx0, h0⟩, ⟨x6, hx6, h6⟩⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx0
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx6
  have hne : i ≠ j := by rintro rfl; omega
  obtain ⟨c1, c2, hhead, hlast⟩ := hp.2
  have hlen2 : 2 ≤ p.length := by
    rcases p with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hhead
    · simp at hhead hlast; rw [hhead] at hlast; cases hlast
    · simp
  -- Check if p[i] and p[j] are not the exact endpoints (0, len - 1) or (len - 1, 0):
  by_cases hfull : (i = 0 ∧ j + 1 = p.length) ∨ (j = 0 ∧ i + 1 = p.length)
  · -- Penultimate cell gives a shorter crossing!
    apply hp.1.2
    have hpen_lt : p.length - 2 < p.length := by omega
    have hlast_idx : p[p.length - 1] = (6, c2) := by
      have := @List.getLast?_eq_getElem? _ p
      rw [hlast, List.getElem?_eq_getElem (by omega : p.length - 1 < p.length)] at this
      exact (Option.some.inj this).symm
    have hadj_pen : adjacent p[p.length - 2] (6, c2) := by
      have := (List.isChain_iff_getElem.mp hp.1.1.2.1) (p.length - 2) (by omega)
      simpa [show p.length - 2 + 1 = p.length - 1 by omega, hlast_idx] using this
    have hhead_idx : p[0] = (0, c1) := by
      have := @List.head?_eq_getElem? _ p
      rw [hhead, List.getElem?_eq_getElem (by omega : 0 < p.length)] at this
      exact (Option.some.inj this).symm
    let q := p.take (p.length - 1)
    have hq_nodup : q.Nodup := hp.1.1.1.sublist (List.take_sublist _ p)
    have hq_chain : q.IsChain adjacent := hp.1.1.2.1.take _
    have hq_head : q.head? = some (0, c1) := by
      simp [q, List.head?_take, show p.length - 1 ≠ 0 by omega, hhead]
    have hq_last : q.getLast? = some p[p.length - 2] := by
      rw [List.getLast?_take, if_neg (by omega),
          show p.length - 1 - 1 = p.length - 2 by omega,
          List.getElem?_eq_getElem hpen_lt, Option.some_or]
    have hq_sub : ∀ x ∈ q, x ∈ p := fun x hx => List.mem_of_mem_take hx
    rcases hfull with ⟨rfl, hjlen⟩ | ⟨rfl, hilen⟩
    · have hj_eq : j = p.length - 1 := by omega
      subst hj_eq
      rw [hlast_idx] at h6; dsimp at h6
      rw [hhead_idx] at h0; dsimp at h0
      rcases hadj_pen with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
      · refine ⟨q, ⟨hq_nodup, hq_chain, (0, c1), p[p.length - 2], hq_head, hq_last,
          Or.inl ⟨rfl, by simp [hr]⟩⟩, by simp [q]; omega, hq_sub⟩
      · refine ⟨q, ⟨hq_nodup, hq_chain, (0, c1), p[p.length - 2], hq_head, hq_last,
          Or.inl ⟨rfl, by simp [hr]⟩⟩, by simp [q]; omega, hq_sub⟩
      · refine ⟨q, ⟨hq_nodup, hq_chain, (0, c1), p[p.length - 2], hq_head, hq_last,
          Or.inr ⟨h0, by simpa [hc] using h6⟩⟩, by simp [q]; omega, hq_sub⟩
      · refine ⟨q, ⟨hq_nodup, hq_chain, (0, c1), p[p.length - 2], hq_head, hq_last,
          Or.inr ⟨h0, by simpa [hc] using h6⟩⟩, by simp [q]; omega, hq_sub⟩
    · have hi_eq : i = p.length - 1 := by omega
      subst hi_eq
      rw [hlast_idx] at h0; dsimp at h0
      rw [hhead_idx] at h6; dsimp at h6
      rcases hadj_pen with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
      · refine ⟨q, ⟨hq_nodup, hq_chain, (0, c1), p[p.length - 2], hq_head, hq_last,
          Or.inl ⟨rfl, by simp [hr]⟩⟩, by simp [q]; omega, hq_sub⟩
      · refine ⟨q, ⟨hq_nodup, hq_chain, (0, c1), p[p.length - 2], hq_head, hq_last,
          Or.inl ⟨rfl, by simp [hr]⟩⟩, by simp [q]; omega, hq_sub⟩
      · -- q reversed goes from p[p.length - 2] (c = 0) to (0, c1) (c = 6)!
        refine ⟨q.reverse, ⟨List.nodup_reverse.mpr hq_nodup,
          isChain_reverse (fun _ _ => adjacent_symm) hq_chain,
          p[p.length - 2], (0, c1), ?_, ?_, Or.inr ⟨by simpa [hc] using h0, by dsimp; omega⟩⟩,
          by simp [q]; omega, fun x hx => hq_sub x (List.mem_reverse.mp hx)⟩
        · simpa [List.head?_reverse] using hq_last
        · simpa [List.getLast?_reverse] using hq_head
      · refine ⟨q.reverse, ⟨List.nodup_reverse.mpr hq_nodup,
          isChain_reverse (fun _ _ => adjacent_symm) hq_chain,
          p[p.length - 2], (0, c1), ?_, ?_, Or.inr ⟨by simpa [hc] using h0, by dsimp; omega⟩⟩,
          by simp [q]; omega, fun x hx => hq_sub x (List.mem_reverse.mp hx)⟩
        · simpa [List.head?_reverse] using hq_last
        · simpa [List.getLast?_reverse] using hq_head
  · -- Strict subinterval between i and j has length < p.length!
    apply hp.1.2
    rcases Nat.lt_or_gt_of_ne hne with hij | hji
    · let q := (p.take (j + 1)).drop i
      have hsub : ∀ x ∈ q, x ∈ p := fun x hx => List.mem_of_mem_take (List.mem_of_mem_drop hx)
      have hnodup : q.Nodup := (hp.1.1.1.sublist (List.take_sublist _ p)).sublist (List.drop_sublist _ _)
      have hchain : q.IsChain adjacent := (hp.1.1.2.1.take _).drop _
      have hqh : q.head? = some p[i] := by
        rw [List.head?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hi]
      have hql : q.getLast? = some p[j] := by
        rw [List.getLast?_drop, if_neg (by simp; omega), List.getLast?_take,
            if_neg (by omega), Nat.add_sub_cancel, List.getElem?_eq_getElem hj, Option.some_or]
      refine ⟨q, ⟨hnodup, hchain, p[i], p[j], hqh, hql, Or.inr ⟨h0, by omega⟩⟩, ?_, hsub⟩
      simp [q, Nat.min_eq_left (by omega : j + 1 ≤ p.length)]; omega
    · let q := ((p.take (i + 1)).drop j).reverse
      have hsub : ∀ x ∈ q, x ∈ p := fun x hx =>
        List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_reverse.mp hx))
      have hnodup : q.Nodup := List.nodup_reverse.mpr
        ((hp.1.1.1.sublist (List.take_sublist _ p)).sublist (List.drop_sublist _ _))
      have hchain : q.IsChain adjacent :=
        isChain_reverse (fun _ _ => adjacent_symm) ((hp.1.1.2.1.take _).drop _)
      have hqh0 : ((p.take (i + 1)).drop j).head? = some p[j] := by
        rw [List.head?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hj]
      have hql0 : ((p.take (i + 1)).drop j).getLast? = some p[i] := by
        rw [List.getLast?_drop, if_neg (by simp; omega), List.getLast?_take,
            if_neg (by omega), Nat.add_sub_cancel, List.getElem?_eq_getElem hi, Option.some_or]
      refine ⟨q, ⟨hnodup, hchain, p[i], p[j], ?_, ?_, Or.inr ⟨h0, by omega⟩⟩, ?_, hsub⟩
      · simpa [q, List.head?_reverse] using hql0
      · simpa [q, List.getLast?_reverse] using hqh0
      · simp [q, Nat.min_eq_left (by omega : i + 1 ≤ p.length)]; omega

private lemma mem_dfsList_of_rowWin_aux
    (P : List (ℕ × ℕ))
    (hbound : ∀ x ∈ P, x.1 < 7 ∧ x.2 < 7)
    (hnodup : P.Nodup)
    (hchain : P.IsChain (fun a b => adj a.1 a.2 b.1 b.2 = true))
    (hnochord : ∀ i j, i + 1 < j → (hi : i < P.length) → (hj : j < P.length) →
      adj P[i].1 P[i].2 P[j].1 P[j].2 = false)
    (hsaw : ¬ ((∃ x ∈ P, x.2 = 0) ∧ (∃ x ∈ P, x.2 = 6)))
    (hr0 : ∀ i, 0 < i → (hi : i < P.length) → P[i].1 ≠ 0)
    (hr6 : ∀ i, (hi : i + 1 < P.length) → P[i].1 ≠ 6)
    (hlast : ∃ x, P.getLast? = some x ∧ x.1 = 6) :
    ∀ (rest : List (ℕ × ℕ)) (fuel r c : ℕ) (saw0 saw6 : Bool) (path : List (ℕ × ℕ)),
      P = path.reverse ++ (r, c) :: rest →
      saw0 = path.any (fun x => x.2 == 0) →
      saw6 = path.any (fun x => x.2 == 6) →
      rest.length + 1 ≤ fuel →
      P.reverse ∈ dfsList fuel r c saw0 saw6 path := by
  intro rest
  induction rest with
  | nil =>
    intro fuel r c saw0 saw6 path hP hs0 hs6 hfuel
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hnot_mem : (r, c) ∉ path := by
      intro hm
      have hnd := hP ▸ hnodup
      rw [List.nodup_append] at hnd
      exact hnd.2.2 (r, c) (List.mem_reverse.mpr hm) (r, c) (by simp) rfl
    have hcontains : path.contains (r, c) = false := by
      simpa [List.contains_iff_mem] using hnot_mem
    have hchord : hasChord r c path = false := by
      cases path with
      | nil => rfl
      | cons hd tl =>
        simp only [hasChord, List.any_eq_false]
        intro y hy
        have hy_rev : y ∈ tl.reverse := List.mem_reverse.mpr hy
        obtain ⟨i, hi, hyi⟩ := List.mem_iff_getElem.mp hy_rev
        have hiP : i < P.length := by rw [hP]; simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil] at *; simp only [List.length_reverse] at hi; omega
        have hjP : tl.length + 1 < P.length := by rw [hP]; simp
        have hget_i : P[i]'hiP = y := by
          have h1 : ∀ (l : List (ℕ × ℕ)) (hl : l = (hd :: tl).reverse ++ [(r, c)]) (h : i < l.length),
              l[i]'h = tl.reverse[i]'hi := by
            rintro l rfl h
            rw [List.getElem_append_left (by simp only [List.length_reverse, List.length_cons] at hi ⊢; omega)]
            simp only [List.reverse_cons]
            rw [List.getElem_append_left hi]
          exact (h1 P hP hiP).trans hyi
        have hget_j : P[tl.length + 1]'hjP = (r, c) := by
          have h1 : ∀ (l : List (ℕ × ℕ)) (hl : l = (hd :: tl).reverse ++ [(r, c)]) (h : tl.length + 1 < l.length),
              l[tl.length + 1]'h = (r, c) := by
            rintro l rfl h
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_reverse, List.length_cons, Nat.sub_self, List.getElem_cons_zero]
          exact h1 P hP hjP
        have hnc := hnochord i (tl.length + 1) (by simp only [List.length_reverse] at hi; omega) hiP hjP
        rw [hget_i, hget_j, adj_symm] at hnc
        exact Bool.eq_false_iff.mp hnc
    have hsaw_bool : ((saw0 || (c == 0)) && (saw6 || (c == 6))) = false := by
      rw [Bool.eq_false_iff]
      intro hboth
      rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, hs0, hs6] at hboth
      apply hsaw
      rcases hboth with ⟨h0 | h0, h6 | h6⟩
      · obtain ⟨y0, hy0m, hy0v⟩ := List.any_eq_true.mp h0
        obtain ⟨y6, hy6m, hy6v⟩ := List.any_eq_true.mp h6
        exact ⟨⟨y0, hP ▸ List.mem_append_left _ (List.mem_reverse.mpr hy0m), beq_iff_eq.mp hy0v⟩,
               ⟨y6, hP ▸ List.mem_append_left _ (List.mem_reverse.mpr hy6m), beq_iff_eq.mp hy6v⟩⟩
      · obtain ⟨y0, hy0m, hy0v⟩ := List.any_eq_true.mp h0
        exact ⟨⟨y0, hP ▸ List.mem_append_left _ (List.mem_reverse.mpr hy0m), beq_iff_eq.mp hy0v⟩,
               ⟨(r, c), hP ▸ List.mem_append_right _ (by simp), beq_iff_eq.mp h6⟩⟩
      · obtain ⟨y6, hy6m, hy6v⟩ := List.any_eq_true.mp h6
        exact ⟨⟨(r, c), hP ▸ List.mem_append_right _ (by simp), beq_iff_eq.mp h0⟩,
               ⟨y6, hP ▸ List.mem_append_left _ (List.mem_reverse.mpr hy6m), beq_iff_eq.mp hy6v⟩⟩
      · exact ⟨⟨(r, c), hP ▸ List.mem_append_right _ (by simp), beq_iff_eq.mp h0⟩,
               ⟨(r, c), hP ▸ List.mem_append_right _ (by simp), beq_iff_eq.mp h6⟩⟩
    have hr_eq : r = 6 := by
      obtain ⟨x, hx, hx6⟩ := hlast
      have hgl : P.getLast? = some (r, c) := by rw [hP]; simp
      rw [hgl, Option.some.injEq] at hx
      rw [← hx] at hx6
      exact hx6
    subst hr_eq
    simp only [dfsList, hcontains, Bool.false_eq_true, ↓reduceIte, hchord, hsaw_bool,
      beq_self_eq_true, List.mem_singleton]
    rw [hP]
    simp
  | @cons hd tl ih =>
    intro fuel r c saw0 saw6 path hP hs0 hs6 hfuel
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have hnot_mem : (r, c) ∉ path := by
      intro hm
      have hnd := hP ▸ hnodup
      rw [List.nodup_append] at hnd
      exact hnd.2.2 (r, c) (List.mem_reverse.mpr hm) (r, c) (by simp) rfl
    have hcontains : path.contains (r, c) = false := by
      simpa [List.contains_iff_mem] using hnot_mem
    have hchord : hasChord r c path = false := by
      cases path with
      | nil => rfl
      | cons hd0 tl0 =>
        simp only [hasChord, List.any_eq_false]
        intro y hy
        have hy_rev : y ∈ tl0.reverse := List.mem_reverse.mpr hy
        obtain ⟨i, hi, hyi⟩ := List.mem_iff_getElem.mp hy_rev
        have hiP : i < P.length := by rw [hP]; simp only [List.length_append, List.length_reverse, List.length_cons] at *; simp only [List.length_reverse] at hi; omega
        have hjP : tl0.length + 1 < P.length := by rw [hP]; simp
        have hget_i : P[i]'hiP = y := by
          have h1 : ∀ (l : List (ℕ × ℕ)) (hl : l = (hd0 :: tl0).reverse ++ (r, c) :: hd :: tl) (h : i < l.length),
              l[i]'h = tl0.reverse[i]'hi := by
            rintro l rfl h
            rw [List.getElem_append_left (by simp only [List.length_reverse, List.length_cons] at hi ⊢; omega)]
            simp only [List.reverse_cons]
            rw [List.getElem_append_left hi]
          exact (h1 P hP hiP).trans hyi
        have hget_j : P[tl0.length + 1]'hjP = (r, c) := by
          have h1 : ∀ (l : List (ℕ × ℕ)) (hl : l = (hd0 :: tl0).reverse ++ (r, c) :: hd :: tl) (h : tl0.length + 1 < l.length),
              l[tl0.length + 1]'h = (r, c) := by
            rintro l rfl h
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_reverse, List.length_cons, Nat.sub_self, List.getElem_cons_zero]
          exact h1 P hP hjP
        have hnc := hnochord i (tl0.length + 1) (by simp only [List.length_reverse] at hi; omega) hiP hjP
        rw [hget_i, hget_j, adj_symm] at hnc
        exact Bool.eq_false_iff.mp hnc
    have hsaw_bool : ((saw0 || (c == 0)) && (saw6 || (c == 6))) = false := by
      rw [Bool.eq_false_iff]
      intro hboth
      rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, hs0, hs6] at hboth
      apply hsaw
      rcases hboth with ⟨h0 | h0, h6 | h6⟩
      · obtain ⟨y0, hy0m, hy0v⟩ := List.any_eq_true.mp h0
        obtain ⟨y6, hy6m, hy6v⟩ := List.any_eq_true.mp h6
        exact ⟨⟨y0, hP ▸ List.mem_append_left _ (List.mem_reverse.mpr hy0m), beq_iff_eq.mp hy0v⟩,
               ⟨y6, hP ▸ List.mem_append_left _ (List.mem_reverse.mpr hy6m), beq_iff_eq.mp hy6v⟩⟩
      · obtain ⟨y0, hy0m, hy0v⟩ := List.any_eq_true.mp h0
        exact ⟨⟨y0, hP ▸ List.mem_append_left _ (List.mem_reverse.mpr hy0m), beq_iff_eq.mp hy0v⟩,
               ⟨(r, c), hP ▸ List.mem_append_right _ (by simp), beq_iff_eq.mp h6⟩⟩
      · obtain ⟨y6, hy6m, hy6v⟩ := List.any_eq_true.mp h6
        exact ⟨⟨(r, c), hP ▸ List.mem_append_right _ (by simp), beq_iff_eq.mp h0⟩,
               ⟨y6, hP ▸ List.mem_append_left _ (List.mem_reverse.mpr hy6m), beq_iff_eq.mp hy6v⟩⟩
      · exact ⟨⟨(r, c), hP ▸ List.mem_append_right _ (by simp), beq_iff_eq.mp h0⟩,
               ⟨(r, c), hP ▸ List.mem_append_right _ (by simp), beq_iff_eq.mp h6⟩⟩
    have hr_ne6 : (r == 6) = false := by
      rw [beq_eq_false_iff_ne]
      have hidx : path.length + 1 < P.length := by rw [hP]; simp
      have hne6 := hr6 path.length hidx
      have hget : P[path.length]'(by omega) = (r, c) := by
        have h1 : ∀ (l : List (ℕ × ℕ)) (hl : l = path.reverse ++ (r, c) :: hd :: tl) (h : path.length < l.length),
            l[path.length]'h = (r, c) := by
          rintro l rfl h
          rw [List.getElem_append_right (by simp)]; simp
        exact h1 P hP (by omega)
      simpa [hget] using hne6
    have hr0_bool : (!path.isEmpty && (r == 0)) = false := by
      cases path with
      | nil => simp
      | cons a l =>
        simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, beq_eq_false_iff_ne]
        have hidx : l.length + 1 < P.length := by rw [hP]; simp
        have hne0 := hr0 (l.length + 1) (by omega) hidx
        have hget : P[l.length + 1]'hidx = (r, c) := by
          have h1 : ∀ (l' : List (ℕ × ℕ)) (hl : l' = (a :: l).reverse ++ (r, c) :: hd :: tl) (h : l.length + 1 < l'.length),
              l'[l.length + 1]'h = (r, c) := by
            rintro l' rfl h
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_reverse, List.length_cons, Nat.sub_self, List.getElem_cons_zero]
          exact h1 P hP hidx
        simpa [hget] using hne0
    simp only [dfsList, hcontains, Bool.false_eq_true, ↓reduceIte, hchord, hsaw_bool,
      hr_ne6, hr0_bool]
    have hadj_hd : adj r c hd.1 hd.2 = true := by
      have hlen1 : path.length < P.length := by rw [hP]; simp
      have hlen2 : path.length + 1 < P.length := by rw [hP]; simp
      have hc := (List.isChain_iff_getElem.mp hchain) path.length hlen2
      have hget : ∀ (l : List (ℕ × ℕ)) (hl : l = path.reverse ++ (r, c) :: hd :: tl)
          (h1 : path.length < l.length) (h2 : path.length + 1 < l.length),
          l[path.length]'h1 = (r, c) ∧ l[path.length + 1]'h2 = hd := by
        rintro l rfl h1 h2
        constructor
        · rw [List.getElem_append_right (by simp)]; simp
        · rw [List.getElem_append_right (by simp)]; simp
      obtain ⟨h1, h2⟩ := hget P hP hlen1 hlen2
      rwa [h1, h2] at hc
    have hb_rc : r < 7 ∧ c < 7 := hbound (r, c) (hP ▸ List.mem_append_right _ (by simp))
    have hb_hd : hd.1 < 7 ∧ hd.2 < 7 := hbound hd (hP ▸ List.mem_append_right _ (by simp))
    have hP' : P = ((r, c) :: path).reverse ++ (hd.1, hd.2) :: tl := by
      rw [hP, List.reverse_cons, List.append_assoc]
      congr 1
    have hs0' : (saw0 || (c == 0)) = ((r, c) :: path).any (fun x => x.2 == 0) := by
      simp [hs0, Bool.or_comm]
    have hs6' : (saw6 || (c == 6)) = ((r, c) :: path).any (fun x => x.2 == 6) := by
      simp [hs6, Bool.or_comm]
    have hstep := ih fuel' hd.1 hd.2 (saw0 || (c == 0)) (saw6 || (c == 6)) ((r, c) :: path)
      hP' hs0' hs6' (by simp at hfuel; omega)
    simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj_hd
    rcases hadj_hd with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
    · have h1 : hd.1 = r := by omega
      have h2 : hd.2 = c + 1 := by omega
      rw [h1, h2] at hstep
      simp only [show c < 6 by omega, ↓reduceIte, List.mem_append]
      exact Or.inr hstep
    · have h1 : hd.1 = r := by omega
      have h2 : hd.2 = c - 1 := by omega
      rw [h1, h2] at hstep
      simp only [show c > 0 by omega, ↓reduceIte, List.mem_append]
      exact Or.inl (Or.inr hstep)
    · have h1 : hd.1 = r + 1 := by omega
      have h2 : hd.2 = c := by omega
      rw [h1, h2] at hstep
      simp only [show r < 6 by omega, ↓reduceIte, List.mem_append]
      exact Or.inl (Or.inl (Or.inr hstep))
    · have h1 : hd.1 = r - 1 := by omega
      have h2 : hd.2 = c := by omega
      rw [h1, h2] at hstep
      simp only [show r > 0 by omega, ↓reduceIte, List.mem_append]
      exact Or.inl (Or.inl (Or.inl hstep))

private lemma rowWin_col_bound (k : ℕ) (hk : k < 7) :
    let S : Set (List (Cell 7)) := {p | rowWin p ∧ ∃ c2, p.head? = some (0, ⟨k, hk⟩) ∧ p.getLast? = some (6, c2)}
    S.Finite ∧ S.ncard ≤ dfs7 49 0 k false false [] := by
  intro S
  let f : List (Cell 7) → List (ℕ × ℕ) := fun p => (p.map (fun x => (x.1.val, x.2.val))).reverse
  have hf_inj : Function.Injective f := by
    intro p q hpq
    have hmap := List.reverse_injective hpq
    exact (List.map_injective_iff.mpr fun a b hab => by
      ext <;> simp only [Prod.mk.injEq, Fin.ext_iff] at hab ⊢ <;> tauto) hmap
  have hsub : f '' S ⊆ {q | q ∈ dfsList 49 0 k false false []} := by
    rintro _ ⟨p, ⟨hp, c2, hhead, hlast⟩, rfl⟩
    let P := p.map (fun x : Cell 7 => (x.1.val, x.2.val))
    have hlen : P.length ≤ 49 := by
      have hnd : p.Nodup := hp.1.1.1
      have hcard := hnd.length_le_card
      simpa [P, Fintype.card_prod, Fintype.card_fin] using hcard
    rcases p with _ | ⟨x0, tl⟩
    · simp at hhead
    · have hx0 : x0 = (0, ⟨k, hk⟩) := by simpa using hhead
      subst hx0
      have hmem := mem_dfsList_of_rowWin_aux P
        (fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact ⟨y.1.isLt, y.2.isLt⟩)
        (hp.1.1.1.map fun a b hab => by ext <;> simp_all [Fin.ext_iff])
        (isChain_map (hp.1.1.2.1.imp fun a b hab => adj_iff_adjacent.mpr hab))
        (fun i j hij hi hj => by
          simp only [P, List.length_map] at hi hj
          rw [List.getElem_map, List.getElem_map, Bool.eq_false_iff]
          intro hadj
          exact rowWin_no_chord hp.1 i j hij hi hj (adj_iff_adjacent.mp hadj))
        (fun ⟨⟨x, hx, hx0⟩, ⟨y, hy, hy6⟩⟩ => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
          exact rowWin_no_c0_and_c6 hp ⟨⟨a, ha, hx0⟩, ⟨b, hb, hy6⟩⟩)
        (fun i hi0 hi => by
          simp only [P, List.length_map] at hi
          rw [List.getElem_map]
          exact rowWin_no_r0 hp i hi0 hi)
        (fun i hi => by
          simp only [P, List.length_map] at hi
          rw [List.getElem_map]
          exact rowWin_no_r6 hp i hi)
        ⟨(6, c2.val), by
          change P.getLast? = some (6, c2.val)
          rw [show P = ((0, ⟨k, hk⟩) :: tl).map (fun x : Cell 7 => (x.1.val, x.2.val)) from rfl,
              List.getLast?_map, hlast]
          rfl, rfl⟩
        (tl.map (fun x : Cell 7 => (x.1.val, x.2.val))) 49 0 k false false []
        (by simp [P]) rfl rfl (by simp only [P, List.length_cons, List.length_map] at hlen ⊢; omega)
      exact hmem
  have hfin_img : (f '' S).Finite := (List.finite_toSet _).subset hsub
  refine ⟨hfin_img.of_finite_image hf_inj.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective S hf_inj]
  calc
    (f '' S).ncard ≤ ({q | q ∈ dfsList 49 0 k false false []} : Set _).ncard :=
      Set.ncard_le_ncard hsub (List.finite_toSet _)
    _ = ((dfsList 49 0 k false false []).toFinset : Set (List (ℕ × ℕ))).ncard := by
      rw [show ({q | q ∈ dfsList 49 0 k false false []} : Set (List (ℕ × ℕ))) =
        ((dfsList 49 0 k false false []).toFinset : Set (List (ℕ × ℕ))) by ext q; simp]
    _ = (dfsList 49 0 k false false []).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (dfsList 49 0 k false false []).length := List.toFinset_card_le _
    _ = dfs7 49 0 k false false [] := dfsList_length 49 0 k false false []

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a309514.main) := by
  intro hmain
  have ha7 : a 7 = 22574 := hmain.2.1
  let S_k : Fin 7 → Set (List (Cell 7)) := fun k =>
    {p | rowWin p ∧ ∃ c2, p.head? = some (0, k) ∧ p.getLast? = some (6, c2)}
  have hfin_k : ∀ k : Fin 7, (S_k k).Finite := fun k => (rowWin_col_bound k.val k.isLt).1
  have hle_k : ∀ k : Fin 7, (S_k k).ncard ≤ dfs7 49 0 k.val false false [] :=
    fun k => (rowWin_col_bound k.val k.isLt).2
  have hrefl : ∀ k : Fin 7, (S_k (Fin.rev k)).ncard = (S_k k).ncard := by
    intro k
    let f : List (Cell 7) → List (Cell 7) := List.map reflEquiv
    have hf_inj : Function.Injective f := List.map_injective_iff.mpr reflEquiv.injective
    have himg : f '' S_k k = S_k (Fin.rev k) := by
      ext q
      simp only [Set.mem_image, Set.mem_setOf_eq, S_k, f]
      constructor
      · rintro ⟨p, ⟨⟨hpw, c1, c2, hh, hl⟩, c2', hh', hl'⟩, rfl⟩
        rw [hh] at hh'
        have hc1 : c1 = k := by simpa using hh'
        subst c1
        refine ⟨⟨winning_reflEquiv_of_row hpw hh hl',
          Fin.rev k, Fin.rev c2', ?_, ?_⟩, Fin.rev c2', ?_, ?_⟩
        · simp [List.head?_map, hh, reflEquiv]
        · simp [List.getLast?_map, hl', reflEquiv]
        · simp [List.head?_map, hh, reflEquiv]
        · simp [List.getLast?_map, hl', reflEquiv]
      · rintro ⟨⟨hqw, c1, c2, hh, hl⟩, c2', hh', hl'⟩
        rw [hh] at hh'
        have hc1 : c1 = Fin.rev k := by simpa using hh'
        subst hc1
        refine ⟨q.map reflEquiv, ⟨⟨winning_reflEquiv_of_row hqw hh hl',
          k, Fin.rev c2', ?_, ?_⟩, Fin.rev c2', ?_, ?_⟩, ?_⟩
        · simp [List.head?_map, hh, reflEquiv]
        · simp [List.getLast?_map, hl', reflEquiv]
        · simp [List.head?_map, hh, reflEquiv]
        · simp [List.getLast?_map, hl', reflEquiv]
        · rw [List.map_map]
          have : (⇑reflEquiv ∘ ⇑reflEquiv) = id := by ext x <;> simp [reflEquiv]
          rw [this, List.map_id]
    rw [← himg, Set.ncard_image_of_injective _ hf_inj]
  have hrow_sub : {p : List (Cell 7) | rowWin p} ⊆ ⋃ k : Fin 7, S_k k := by
    intro p hp
    obtain ⟨hpw, c1, c2, hh, hl⟩ := hp
    exact Set.mem_iUnion.mpr ⟨c1, ⟨hpw, c1, c2, hh, hl⟩, c2, hh, hl⟩
  have hrow_card : Set.ncard {p : List (Cell 7) | rowWin p} ≤
      ∑ k : Fin 7, (S_k k).ncard := by
    calc
      Set.ncard {p : List (Cell 7) | rowWin p}
          ≤ Set.ncard (⋃ k : Fin 7, S_k k) :=
            Set.ncard_le_ncard hrow_sub (Set.finite_iUnion hfin_k)
      _ ≤ ∑ k : Fin 7, (S_k k).ncard := by
            have hbi : ∀ s : Finset (Fin 7),
                (⋃ k ∈ s, S_k k).ncard ≤ ∑ k ∈ s, (S_k k).ncard := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a s has ih =>
                rw [Finset.set_biUnion_insert, Finset.sum_insert has]
                have := Set.ncard_union_le (S_k a) (⋃ k ∈ s, S_k k)
                omega
            simpa [Set.biUnion_univ] using hbi Finset.univ
  have hrow_bound : Set.ncard {p : List (Cell 7) | rowWin p} ≤ 11219 := by
    have h4 : (S_k 4).ncard = (S_k 2).ncard := by simpa using hrefl 2
    have h5 : (S_k 5).ncard = (S_k 1).ncard := by simpa using hrefl 1
    have h6 : (S_k 6).ncard = (S_k 0).ncard := by simpa using hrefl 0
    have h0 := (hle_k 0).trans_eq t0
    have h1 := (hle_k 1).trans_eq t1
    have h2 := (hle_k 2).trans_eq t2
    have h3 := (hle_k 3).trans_eq t3
    have hsum : ∑ k : Fin 7, (S_k k).ncard =
        (S_k 0).ncard + (S_k 1).ncard + (S_k 2).ncard + (S_k 3).ncard +
        (S_k 4).ncard + (S_k 5).ncard + (S_k 6).ncard := by
      have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
      change ∑ k ∈ (Finset.univ : Finset (Fin 7)), (S_k k).ncard = _
      rw [huniv]
      simp [add_assoc]
    omega
  have ha7_le : a 7 ≤ 2 * Set.ncard {p : List (Cell 7) | rowWin p} := by
    have hsub : {p : List (Cell 7) | winning p} ⊆
        {p : List (Cell 7) | rowWin p} ∪ {p : List (Cell 7) | colWin p} :=
      fun _ hp => winning_iff_row_or_col hp
    have hfin_row : {p : List (Cell 7) | rowWin p}.Finite :=
      (Set.finite_iUnion hfin_k).subset hrow_sub
    have hfin_col : {p : List (Cell 7) | colWin p}.Finite := by
      let f : List (Cell 7) → List (Cell 7) := List.map trEquiv
      have : {p : List (Cell 7) | colWin p} = f '' {p : List (Cell 7) | rowWin p} := by
        ext q
        simp only [Set.mem_image, Set.mem_setOf_eq, f]
        constructor
        · rintro ⟨hqw, r1, r2, hh, hl⟩
          refine ⟨q.map trEquiv, ⟨winning_map_equiv trEquiv trEquiv_adj trEquiv_spans hqw, r1, r2, ?_, ?_⟩, ?_⟩
          · simp [List.head?_map, hh, trEquiv]
          · simp [List.getLast?_map, hl, trEquiv]
          · rw [List.map_map]
            have : (⇑trEquiv ∘ ⇑trEquiv) = id := by ext x <;> rfl
            rw [this, List.map_id]
        · rintro ⟨p, ⟨hpw, c1, c2, hh, hl⟩, rfl⟩
          refine ⟨winning_map_equiv trEquiv trEquiv_adj trEquiv_spans hpw, c1, c2, ?_, ?_⟩
          · simp [List.head?_map, hh, trEquiv]
          · simp [List.getLast?_map, hl, trEquiv]
      rw [this]
      exact hfin_row.image f
    calc
      a 7 = Set.ncard {p : List (Cell 7) | winning p} := rfl
      _ ≤ Set.ncard ({p : List (Cell 7) | rowWin p} ∪ {p : List (Cell 7) | colWin p}) :=
          Set.ncard_le_ncard hsub (hfin_row.union hfin_col)
      _ ≤ Set.ncard {p : List (Cell 7) | rowWin p} + Set.ncard {p : List (Cell 7) | colWin p} :=
          Set.ncard_union_le _ _
      _ = 2 * Set.ncard {p : List (Cell 7) | rowWin p} := by
          rw [ncard_colWin_eq_rowWin]; ring
  omega
