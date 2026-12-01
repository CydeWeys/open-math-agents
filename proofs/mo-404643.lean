import OMAStatements.S_mo_404643

namespace OMA.P_mo_404643

open SimpleGraph Finset

section Orientation

private def walkDarts {V : Type*} {G : SimpleGraph V} [DecidableEq V] :
    ∀ {a b : V}, G.Walk a b → Finset (V × V)
  | _, _, .nil => ∅
  | a, _, .cons (v := c) _ q => insert (a, c) (walkDarts q)

private lemma mem_walkDarts_edges {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {a b : V} (q : G.Walk a b) {x y : V} (h : (x, y) ∈ walkDarts q) :
    G.Adj x y ∧ s(x, y) ∈ q.edges := by
  induction q with
  | nil => simp [walkDarts] at h
  | @cons a c b hadj q ih =>
    simp only [walkDarts, mem_insert, Prod.mk.injEq, Walk.edges_cons, List.mem_cons] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨hadj, Or.inl rfl⟩
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨h1, Or.inr h2⟩

private lemma walkDarts_notMem_symm {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {a b : V} {q : G.Walk a b} (hq : q.IsTrail) {x y : V} (h : (x, y) ∈ walkDarts q) :
    (y, x) ∉ walkDarts q := by
  induction q with
  | nil => simp [walkDarts] at h
  | @cons a c b hadj q ih =>
    rw [Walk.isTrail_cons] at hq
    simp only [walkDarts, mem_insert, Prod.mk.injEq] at h ⊢
    rintro (⟨rfl, rfl⟩ | hyx)
    · rcases h with ⟨h1, _⟩ | h
      · exact G.loopless.irrefl _ (h1 ▸ hadj)
      · have he := (mem_walkDarts_edges q h).2
        rw [Sym2.eq_swap] at he
        exact hq.2 he
    · rcases h with ⟨rfl, rfl⟩ | h
      · have he := (mem_walkDarts_edges q hyx).2
        rw [Sym2.eq_swap] at he
        exact hq.2 he
      · exact ih hq.1 h hyx

private lemma walkDarts_edges_iff {V : Type*} {G : SimpleGraph V} [DecidableEq V]
    {a b : V} (q : G.Walk a b) {x y : V} :
    s(x, y) ∈ q.edges ↔ (x, y) ∈ walkDarts q ∨ (y, x) ∈ walkDarts q := by
  induction q with
  | nil => simp [walkDarts]
  | @cons a c b hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons, walkDarts, mem_insert, Prod.mk.injEq, Sym2.eq_iff]
    rw [ih]
    tauto

private lemma walkDarts_balance {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {q : G.Walk a b} (hq : q.IsTrail) (w : V) :
    #(univ.filter fun y => (w, y) ∈ walkDarts q) + (if w = b then 1 else 0) =
      #(univ.filter fun x => (x, w) ∈ walkDarts q) + (if w = a then 1 else 0) := by
  induction q with
  | nil => simp [walkDarts]
  | @cons a c b hadj q ih =>
    rw [Walk.isTrail_cons] at hq
    have hnot : (a, c) ∉ walkDarts q := fun h => hq.2 (mem_walkDarts_edges q h).2
    have ihw := ih hq.1
    have hout : (univ.filter fun y => (w, y) ∈ walkDarts (.cons hadj q)) =
        if w = a then insert c (univ.filter fun y => (w, y) ∈ walkDarts q)
        else univ.filter fun y => (w, y) ∈ walkDarts q := by
      ext y
      split_ifs with hwa
      · subst hwa; simp [walkDarts]
      · simp [walkDarts, hwa]
    have hin : (univ.filter fun x => (x, w) ∈ walkDarts (.cons hadj q)) =
        if w = c then insert a (univ.filter fun x => (x, w) ∈ walkDarts q)
        else univ.filter fun x => (x, w) ∈ walkDarts q := by
      ext x
      split_ifs with hwc
      · subst hwc; simp [walkDarts]
      · simp [walkDarts, hwc]
    have hc_not_out : w = a → c ∉ univ.filter (fun y => (w, y) ∈ walkDarts q) := by
      rintro rfl h; simp at h; exact hnot h
    have ha_not_in : w = c → a ∉ univ.filter (fun x => (x, w) ∈ walkDarts q) := by
      rintro rfl h; simp at h; exact hnot h
    have hout_card : #(univ.filter fun y => (w, y) ∈ walkDarts (.cons hadj q)) =
        #(univ.filter fun y => (w, y) ∈ walkDarts q) + (if w = a then 1 else 0) := by
      rw [hout]
      split_ifs with hwa
      · rw [card_insert_of_notMem (hc_not_out hwa)]
      · simp
    have hin_card : #(univ.filter fun x => (x, w) ∈ walkDarts (.cons hadj q)) =
        #(univ.filter fun x => (x, w) ∈ walkDarts q) + (if w = c then 1 else 0) := by
      rw [hin]
      split_ifs with hwc
      · rw [card_insert_of_notMem (ha_not_in hwc)]
      · simp
    rw [hout_card, hin_card]
    omega

private lemma exists_cycle_of_even_degrees {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (heven : ∀ v, Even (G.degree v))
    {u v : V} (huv : G.Adj u v) : ∃ C : G.Walk v v, C.IsCycle := by
  classical
  let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
  have hreach : G'.Reachable u v := by
    by_contra hnr
    let K : Set V := {x | G'.Reachable u x}
    let H : SimpleGraph K := G'.induce K
    have hdeg_eq : ∀ x : K, H.degree x = G'.degree x.val := by
      intro x
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
      · intro y hy
        simp only [mem_neighborFinset, H, comap_adj, Function.Embedding.coe_subtype] at hy ⊢
        exact hy
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro y hy
        simp only [mem_neighborFinset] at hy
        have hyK : y ∈ K := x.property.trans hy.reachable
        exact ⟨⟨y, hyK⟩, by simpa [H] using hy, rfl⟩
    have hdeg_u : G'.degree u = G.degree u - 1 := by
      have hsub : G'.neighborFinset u = (G.neighborFinset u).erase v := by
        ext w
        simp only [mem_neighborFinset, G', deleteEdges_adj, Set.mem_singleton_iff,
          mem_erase, Sym2.eq_iff]
        constructor
        · rintro ⟨hw, hne⟩
          refine ⟨?_, hw⟩
          rintro rfl
          exact hne (Or.inl ⟨trivial, rfl⟩)
        · rintro ⟨hne, hw⟩
          refine ⟨hw, ?_⟩
          rintro (⟨_, rfl⟩ | ⟨hvu, _⟩)
          · exact hne rfl
          · exact G.loopless.irrefl _ (hvu ▸ huv)
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      rw [hsub, card_erase_of_mem (by simp [huv])]
    have hodd_u : Odd (H.degree ⟨u, Reachable.refl u⟩) := by
      rw [hdeg_eq ⟨u, Reachable.refl u⟩, hdeg_u]
      have hpos : 0 < G.degree u := by
        rw [← card_neighborSet_eq_degree]
        exact Fintype.card_pos_iff.mpr ⟨⟨v, huv⟩⟩
      obtain ⟨m, hm⟩ := heven u
      have : G.degree u - 1 = 2 * (m - 1) + 1 := by omega
      exact ⟨m - 1, this⟩
    obtain ⟨w, hw_ne, hodd_w⟩ :=
      H.exists_ne_odd_degree_of_exists_odd_degree ⟨u, Reachable.refl u⟩ hodd_u
    have hwu : w.val ≠ u := fun h => hw_ne (Subtype.ext h)
    have hwv : w.val ≠ v := fun h => hnr (h ▸ w.property)
    have hdeg_w : G'.degree w.val = G.degree w.val := by
      have hsub : G'.neighborFinset w.val = G.neighborFinset w.val := by
        ext y
        simp only [mem_neighborFinset, G', deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · exact fun h => h.1
        · intro hy
          refine ⟨hy, ?_⟩
          rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact hwu h1
          · exact hwv h2
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hsub]
    rw [hdeg_eq w, hdeg_w] at hodd_w
    exact Nat.not_even_iff_odd.mpr hodd_w (heven w.val)
  obtain ⟨q⟩ := hreach
  let p := q.toPath
  have hle : G' ≤ G := deleteEdges_le _
  let pG : G.Walk u v := p.val.mapLe hle
  have hpG : pG.IsPath := p.isPath.mapLe hle
  have hnot : s(v, u) ∉ pG.edges := by
    intro hmem
    have hmem' : s(v, u) ∈ p.val.edges := by simpa [pG] using hmem
    have hadj := p.val.edges_subset_edgeSet hmem'
    simp [G', Sym2.eq_swap] at hadj
  exact ⟨Walk.cons huv.symm pG, (Walk.cons_isCycle_iff pG huv.symm).mpr ⟨hpG, hnot⟩⟩

open Classical in
private lemma degree_deleteEdges_trail {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} {C : G.Walk a a} (hC : C.IsTrail)
    (w : V) :
    Even ((G.deleteEdges C.edgeSet).degree w) ↔ Even (G.degree w) := by
  let G₂ := G.deleteEdges C.edgeSet
  have hpart : G₂.neighborFinset w = (G.neighborFinset w).filter (fun y => s(w, y) ∉ C.edges) := by
    ext y
    simp only [mem_filter, mem_neighborFinset, G₂, deleteEdges_adj, Walk.mem_edgeSet]
  have hinc : #{y ∈ G.neighborFinset w | s(w, y) ∈ C.edges} =
      C.edges.countP (fun e => decide (w ∈ e)) := by
    have hfilt1 : #{y ∈ G.neighborFinset w | s(w, y) ∈ C.edges} =
        (C.edges.toFinset.filter (fun e => w ∈ e)).card := by
      refine Finset.card_bij (fun y _ => s(w, y)) ?_ ?_ ?_
      · intro y hy
        simp only [mem_filter, List.mem_toFinset, mem_neighborFinset] at hy ⊢
        exact ⟨hy.2, Sym2.mem_mk_left w y⟩
      · intro y₁ _ y₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨rfl, rfl⟩ <;> simp_all
      · intro e he
        simp only [mem_filter, List.mem_toFinset] at he
        rcases he with ⟨heC, hwe⟩
        have heG : e ∈ G.edgeSet := C.edges_subset_edgeSet heC
        rcases e with ⟨x, y⟩
        rw [mem_edgeSet] at heG
        rw [Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact ⟨y, mem_filter.mpr ⟨by simp [heG], heC⟩, rfl⟩
        · change s(x, w) ∈ C.edges at heC
          rw [Sym2.eq_swap] at heC
          exact ⟨x, mem_filter.mpr ⟨by simp [heG.symm], heC⟩, Sym2.eq_swap⟩
    rw [hfilt1]
    have hnodup : (C.edges.filter (fun e => decide (w ∈ e))).Nodup := hC.edges_nodup.filter _
    have htofin : C.edges.toFinset.filter (fun e => w ∈ e) =
        (C.edges.filter (fun e => decide (w ∈ e))).toFinset := by
      ext e
      simp
    rw [htofin, List.toFinset_card_of_nodup hnodup, List.countP_eq_length_filter]
  have hsum : G₂.degree w + C.edges.countP (fun e => decide (w ∈ e)) = G.degree w := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hpart, ← hinc, add_comm]
    exact Finset.card_filter_add_card_filter_not (fun y => s(w, y) ∈ C.edges)
  have hev : Even (C.edges.countP (fun e => decide (w ∈ e))) := by
    convert (hC.even_countP_edges_iff w).mpr (fun h => absurd rfl h)
  have hdeg_eq : (G.deleteEdges C.edgeSet).degree w = G₂.degree w := by
    convert rfl
  rw [hdeg_eq, ← hsum, Nat.even_add]
  simp [hev]

open Classical in
private lemma exists_balanced_orientation {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      #G.edgeFinset ≤ m → (∀ v, Even (G.degree v)) →
      ∃ D : V → V → Prop,
        (∀ x y, D x y → G.Adj x y) ∧
        (∀ x y, G.Adj x y → (D x y ↔ ¬ D y x)) ∧
        (∀ v, #{y ∈ univ | D v y} = #{x ∈ univ | D x v}) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm heven
    by_cases hempty : G.edgeFinset = ∅
    · refine ⟨fun _ _ => False, ?_, ?_, ?_⟩
      · intro _ _ h; exact False.elim h
      · intro x y hxy
        exfalso
        have : s(x, y) ∈ G.edgeFinset := by simpa [mem_edgeFinset] using hxy
        rw [hempty] at this
        simp at this
      · intro v; simp
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      rcases e with ⟨u, v⟩
      have huv : G.Adj u v := by simpa [mem_edgeFinset] using he
      obtain ⟨C, hC⟩ := exists_cycle_of_even_degrees G heven huv
      let G₂ := G.deleteEdges C.edgeSet
      have hcard_lt : #G₂.edgeFinset < #G.edgeFinset := by
        refine Finset.card_lt_card ⟨?_, ?_⟩
        · intro x hx
          simp only [mem_edgeFinset] at hx ⊢
          rcases x with ⟨a, b⟩
          exact deleteEdges_le _ hx
        · intro hsub
          have hC_ne : C.edges ≠ [] := by simp [hC.not_nil]
          obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil C.edges hC_ne
          have he₀G : e₀ ∈ G.edgeFinset := mem_edgeFinset.mpr (C.edges_subset_edgeSet he₀)
          have he₀G₂ := hsub he₀G
          rw [mem_edgeFinset] at he₀G₂
          rcases e₀ with ⟨x, y⟩
          simp only [G₂, mem_edgeSet, deleteEdges_adj, Walk.mem_edgeSet] at he₀G₂
          exact he₀G₂.2 he₀
      have heven₂ : ∀ w, Even (G₂.degree w) := fun w =>
        (degree_deleteEdges_trail G hC.isTrail w).mpr (heven w)
      obtain ⟨D₂, hD₂_adj, hD₂_ori, hD₂_bal⟩ :=
        ih #G₂.edgeFinset (lt_of_lt_of_le hcard_lt hm) G₂ le_rfl heven₂
      let D : V → V → Prop := fun x y => D₂ x y ∨ (x, y) ∈ walkDarts C
      refine ⟨D, ?_, ?_, ?_⟩
      · rintro x y (h | h)
        · exact (deleteEdges_le _) (hD₂_adj x y h)
        · exact (mem_walkDarts_edges C h).1
      · intro x y hxy
        by_cases hc : s(x, y) ∈ C.edges
        · have hnot1 : ¬ D₂ x y := fun h => by
            have := hD₂_adj x y h
            simp [G₂, deleteEdges_adj] at this
            exact this.2 hc
          have hnot2 : ¬ D₂ y x := fun h => by
            have := hD₂_adj y x h
            simp [G₂, deleteEdges_adj, Sym2.eq_swap] at this
            exact this.2 hc
          simp only [D, hnot1, hnot2, false_or]
          have hor := (walkDarts_edges_iff C).mp hc
          constructor
          · intro hx hy
            exact walkDarts_notMem_symm hC.isTrail hx hy
          · intro hny
            rcases hor with h | h
            · exact h
            · exact absurd h hny
        · have hnot1 : (x, y) ∉ walkDarts C := fun h => hc (mem_walkDarts_edges C h).2
          have hnot2 : (y, x) ∉ walkDarts C := fun h => by
            have := (mem_walkDarts_edges C h).2
            rw [Sym2.eq_swap] at this
            exact hc this
          have hxy₂ : G₂.Adj x y := ⟨hxy, fun h => hc h.1⟩
          simp only [D, hnot1, hnot2, or_false]
          exact hD₂_ori x y hxy₂
      · intro w
        have hdisj_out : Disjoint (univ.filter fun y => D₂ w y)
            (univ.filter fun y => (w, y) ∈ walkDarts C) := by
          rw [Finset.disjoint_filter]
          intro y _ h1 h2
          have := hD₂_adj w y h1
          simp only [G₂, deleteEdges_adj, Walk.mem_edgeSet] at this
          exact this.2 (mem_walkDarts_edges C h2).2
        have hdisj_in : Disjoint (univ.filter fun x => D₂ x w)
            (univ.filter fun x => (x, w) ∈ walkDarts C) := by
          rw [Finset.disjoint_filter]
          intro x _ h1 h2
          have := hD₂_adj x w h1
          simp only [G₂, deleteEdges_adj, Walk.mem_edgeSet] at this
          exact this.2 (mem_walkDarts_edges C h2).2
        have hcard_out : #(univ.filter fun y => D w y) =
            #(univ.filter fun y => D₂ w y) + #(univ.filter fun y => (w, y) ∈ walkDarts C) := by
          rw [← card_union_of_disjoint hdisj_out]
          congr 1
          ext y
          simp [D]
        have hcard_in : #(univ.filter fun x => D x w) =
            #(univ.filter fun x => D₂ x w) + #(univ.filter fun x => (x, w) ∈ walkDarts C) := by
          rw [← card_union_of_disjoint hdisj_in]
          congr 1
          ext x
          simp [D]
        have hC_bal := walkDarts_balance hC.isTrail w
        have hC_bal' : #(univ.filter fun y => (w, y) ∈ walkDarts C) =
            #(univ.filter fun x => (x, w) ∈ walkDarts C) := by omega
        have h2_bal : #(univ.filter fun y => D₂ w y) = #(univ.filter fun x => D₂ x w) := by
          convert hD₂_bal w
        have hstep1 : #(univ.filter fun y => D w y) =
            #(univ.filter fun y => D₂ w y) + #(univ.filter fun y => (w, y) ∈ walkDarts C) := by
          convert hcard_out
        have hstep2 : #(univ.filter fun x => D₂ x w) + #(univ.filter fun x => (x, w) ∈ walkDarts C) =
            #(univ.filter fun x => D x w) := by
          convert hcard_in.symm
        convert hstep1.trans ((congrArg₂ (· + ·) h2_bal hC_bal').trans hstep2)

end Orientation

section Matching

private lemma exists_k_matchings {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (D : V → V → Prop) [DecidableRel D],
      (∀ v, #{y ∈ univ | D v y} = m) →
      (∀ u, #{x ∈ univ | D x u} = m) →
      ∃ σ : Fin m → (V ≃ V),
        (∀ c v, D v (σ c v)) ∧ (∀ c₁ c₂ v, c₁ ≠ c₂ → σ c₁ v ≠ σ c₂ v) := by
  classical
  intro m
  induction m with
  | zero =>
    intro D _ _ _
    exact ⟨Fin.elim0, fun c => Fin.elim0 c, fun c => Fin.elim0 c⟩
  | succ m ih =>
    intro D _ hout hin
    let t : V → Finset V := fun v => univ.filter (fun u => D v u)
    have hhall : ∀ S : Finset V, #S ≤ #(S.biUnion t) := by
      intro S
      let E : Finset (Σ _ : V, V) := S.sigma t
      have hE_lhs : #E = #S * (m + 1) := by
        rw [card_sigma]
        calc ∑ v ∈ S, #(t v) = ∑ _v ∈ S, (m + 1) := sum_congr rfl fun v _ => hout v
          _ = #S * (m + 1) := sum_const_nat fun _ _ => rfl
      have hcard_le : #E ≤ #(S.biUnion t) * (m + 1) := by
        have h1 : #E ≤ #((S.biUnion t).sigma fun u => univ.filter (fun v => D v u)) := by
          refine card_le_card_of_injOn (fun p => ⟨p.2, p.1⟩) ?_ ?_
          · rintro ⟨v, u⟩ hvu
            rw [mem_coe] at hvu ⊢
            rw [mem_sigma] at hvu ⊢
            have hdu : D v u := (mem_filter.mp hvu.2).2
            exact ⟨mem_biUnion.mpr ⟨v, hvu.1, hvu.2⟩, mem_filter.mpr ⟨mem_univ _, hdu⟩⟩
          · rintro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ heq
            simp only [Sigma.mk.inj_iff, heq_iff_eq] at heq
            rcases heq with ⟨rfl, h⟩
            cases h
            rfl
        have h2 : #((S.biUnion t).sigma fun u => univ.filter (fun v => D v u)) =
            #(S.biUnion t) * (m + 1) := by
          rw [card_sigma]
          calc ∑ u ∈ S.biUnion t, #(univ.filter fun v => D v u)
              = ∑ _u ∈ S.biUnion t, (m + 1) := sum_congr rfl fun u _ => hin u
            _ = #(S.biUnion t) * (m + 1) := sum_const_nat fun _ _ => rfl
        linarith
      rw [hE_lhs] at hcard_le
      exact Nat.le_of_mul_le_mul_right hcard_le (Nat.succ_pos m)
    obtain ⟨g, hg_inj, hg_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
    let σ₀ : V ≃ V := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
    have hσ₀ : ∀ v, D v (σ₀ v) := fun v => by simpa [t, σ₀] using hg_mem v
    let D' : V → V → Prop := fun v u => D v u ∧ u ≠ σ₀ v
    have hout' : ∀ v, #{u ∈ univ | D' v u} = m := by
      intro v
      have heq : (univ.filter fun u => D' v u) = (univ.filter fun u => D v u).erase (σ₀ v) := by
        ext u; simp only [D', mem_filter, mem_univ, true_and, mem_erase]; tauto
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hσ₀ v⟩), hout v]
      simp
    have hin' : ∀ u, #{v ∈ univ | D' v u} = m := by
      intro u
      have heq : (univ.filter fun v => D' v u) =
          (univ.filter fun v => D v u).erase (σ₀.symm u) := by
        ext v
        simp only [D', mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun h => h2 (by rw [h, Equiv.apply_symm_apply]), h1⟩
        · rintro ⟨h1, h2⟩
          exact ⟨h2, fun h => h1 (by rw [h, Equiv.symm_apply_apply])⟩
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by simpa using hσ₀ (σ₀.symm u)⟩),
        hin u]
      simp
    obtain ⟨σ', hσ'_mem, hσ'_disj⟩ := ih D' hout' hin'
    refine ⟨Fin.cases σ₀ σ', ?_, ?_⟩
    · intro c v
      refine Fin.cases ?_ ?_ c
      · exact hσ₀ v
      · intro c'; exact (hσ'_mem c' v).1
    · intro c₁ c₂ v hne
      induction c₁ using Fin.cases with
      | zero =>
        induction c₂ using Fin.cases with
        | zero => exact absurd rfl hne
        | succ c₂' => exact (hσ'_mem c₂' v).2.symm
      | succ c₁' =>
        induction c₂ using Fin.cases with
        | zero => exact (hσ'_mem c₁' v).2
        | succ c₂' => exact hσ'_disj c₁' c₂' v (fun h => hne (congrArg Fin.succ h))

end Matching

section Decomposition

private lemma tree_dist_eq_path_length {W : Type*} [DecidableEq W] {T : SimpleGraph W}
    (hT : T.IsTree) {u v : W} (p : T.Path u v) : T.dist u v = p.val.length := by
  refine le_antisymm (dist_le p.val) ?_
  obtain ⟨q, hq⟩ := (hT.connected u v).exists_walk_length_eq_dist
  let q' := q.toPath
  have hpq : p.val.length = q'.val.length := congrArg (fun x => x.val.length)
    (hT.isAcyclic.subsingleton_path u v |>.elim p q')
  have hq'len : q'.val.length = q.bypass.length := rfl
  have hsub := q.support_bypass_sublist_support.length_le
  simp only [Walk.length_support] at hsub
  omega

private def evalWalk {V W : Type*} {T : SimpleGraph W}
    (step : ∀ (u v : W), T.Adj u v → (V ≃ V)) : ∀ {u v : W}, T.Walk u v → (V ≃ V)
  | _, _, .nil => Equiv.refl V
  | u, _, .cons (v := v) h q => (step u v h).trans (evalWalk step q)

private lemma evalWalk_append {V W : Type*} {T : SimpleGraph W}
    (step : ∀ (u v : W), T.Adj u v → (V ≃ V))
    {u v w : W} (p : T.Walk u v) (q : T.Walk v w) :
    evalWalk step (p.append q) = (evalWalk step p).trans (evalWalk step q) := by
  induction p with
  | nil => simp [evalWalk]
  | cons h p' ih => simp only [Walk.cons_append, evalWalk, ih, Equiv.trans_assoc]

private lemma evalWalk_concat {V W : Type*} {T : SimpleGraph W}
    (step : ∀ (u v : W), T.Adj u v → (V ≃ V))
    {u v w : W} (p : T.Walk u v) (h : T.Adj v w) :
    evalWalk step (p.concat h) = (evalWalk step p).trans (step v w h) := by
  rw [Walk.concat_eq_append, evalWalk_append]
  simp [evalWalk]

theorem solution : ∀ (V W : Type) [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : SimpleGraph W) (k : ℕ),
    T.IsTree → T.edgeSet.ncard = k → (∀ v, G.degree v = 2*k) →
    (∀ u w : W, (T.dist u w : ℕ∞) < G.egirth) →
    ∃ f : V → W → V,
      (∀ a, Function.Injective (f a) ∧ ∀ u w, T.Adj u w → G.Adj (f a u) (f a w)) ∧
      ∀ e ∈ G.edgeSet, ∃! p : V × T.edgeSet, (p.2.val.map (f p.1)) = e := by
  classical
  intro V W _ _ G _ T k hT hcard hdeg hgirth
  by_cases hk0 : k = 0
  · subst hk0
    have hT_empty : T.edgeSet = ∅ := by
      have : Fintype.card T.edgeSet = 0 := by
        simpa [Set.ncard_eq_toFinset_card'] using hcard
      exact Set.isEmpty_coe_sort.mp (Fintype.card_eq_zero_iff.mp this)
    have hT_adj_false : ∀ u w : W, ¬ T.Adj u w := by
      intro u w hadj
      have : s(u, w) ∈ T.edgeSet := hadj
      rw [hT_empty] at this
      simp at this
    have hW_sub : Subsingleton W := by
      refine ⟨fun u v => ?_⟩
      obtain ⟨p⟩ := hT.connected u v
      cases p with
      | nil => rfl
      | cons h _ => exact absurd h (hT_adj_false _ _)
    have hG_empty : G.edgeSet = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      rcases e with ⟨u, v⟩
      rw [mem_edgeSet] at he
      have hpos : 0 < G.degree u := by
        rw [← card_neighborSet_eq_degree]
        exact Fintype.card_pos_iff.mpr ⟨⟨v, he⟩⟩
      have := hdeg u
      omega
    refine ⟨fun a _ => a, ?_, ?_⟩
    · intro a
      refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun u w h => absurd h (hT_adj_false u w)⟩
    · intro e he
      rw [hG_empty] at he
      simp at he
  · have heven : ∀ v, Even (G.degree v) := fun v => ⟨k, by rw [hdeg v, two_mul]⟩
    obtain ⟨D, hD_adj, hD_ori, hD_bal⟩ :=
      exists_balanced_orientation #G.edgeFinset G le_rfl heven
    have hD_deg : ∀ v, #{y ∈ univ | D v y} = k := by
      intro v
      have hpart : G.neighborFinset v =
          (univ.filter fun y => D v y) ∪ (univ.filter fun y => D y v) := by
        ext y
        simp only [mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · intro h; exact by_cases Or.inl fun hn => Or.inr ((hD_ori v y h).not_left.mp hn)
        · rintro (h | h)
          · exact hD_adj v y h
          · exact (hD_adj y v h).symm
      have hdisj : Disjoint (univ.filter fun y => D v y) (univ.filter fun y => D y v) := by
        rw [Finset.disjoint_filter]
        intro y _ h1 h2
        exact (hD_ori v y (hD_adj v y h1)).mp h1 h2
      have hsum : #{y ∈ univ | D v y} + #{y ∈ univ | D y v} = G.degree v := by
        rw [← card_neighborFinset_eq_degree]
        rw [hpart, card_union_of_disjoint hdisj]
      have hbal_v : #{y ∈ univ | D v y} = #{x ∈ univ | D x v} := by convert hD_bal v
      rw [hbal_v, hdeg v] at hsum
      omega
    have hD_in : ∀ u, #{x ∈ univ | D x u} = k := fun u => by
      have hbal_u : #{y ∈ univ | D u y} = #{x ∈ univ | D x u} := by convert hD_bal u
      rw [← hbal_u, hD_deg u]
    obtain ⟨σ, hσ_mem, hσ_disj⟩ := exists_k_matchings k D hD_deg hD_in
    let edgeMap : Fin k × V → G.edgeSet :=
      fun ⟨c, v⟩ => ⟨s(v, σ c v), hD_adj v (σ c v) (hσ_mem c v)⟩
    have hedgeMap_inj : Function.Injective edgeMap := by
      rintro ⟨c₁, v₁⟩ ⟨c₂, v₂⟩ heq
      have hsym : s(v₁, σ c₁ v₁) = s(v₂, σ c₂ v₂) := congrArg Subtype.val heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · have hc : c₁ = c₂ := by
          by_contra hne
          exact hσ_disj c₁ c₂ v₁ hne h2
        subst hc; rfl
      · exfalso
        have h12 : D (σ c₂ v₂) (σ c₁ (σ c₂ v₂)) := hσ_mem c₁ (σ c₂ v₂)
        rw [h2] at h12
        have h21 : D v₂ (σ c₂ v₂) := hσ_mem c₂ v₂
        exact (hD_ori _ _ (hD_adj _ _ h21)).mp h21 h12
    have hcard_prod_eq : Fintype.card (Fin k × V) = Fintype.card G.edgeSet := by
      rw [Fintype.card_prod, Fintype.card_fin]
      have hds := G.sum_degrees_eq_twice_card_edges
      have hsum : ∑ _v : V, G.degree _v = 2 * k * Fintype.card V := by
        calc ∑ v : V, G.degree v = ∑ _v : V, 2 * k := sum_congr rfl fun v _ => hdeg v
          _ = Fintype.card V * (2 * k) := sum_const_nat fun _ _ => rfl
          _ = 2 * k * Fintype.card V := by ring
      have hedge_card : #G.edgeFinset = Fintype.card G.edgeSet := by
        exact Set.toFinset_card G.edgeSet
      linarith
    let edgeEquiv : Fin k × V ≃ G.edgeSet :=
      Equiv.ofBijective edgeMap ((Fintype.bijective_iff_injective_and_card edgeMap).mpr
        ⟨hedgeMap_inj, hcard_prod_eq⟩)
    have hTcard : Fintype.card T.edgeSet = k := by
      simpa [Set.ncard_eq_toFinset_card'] using hcard
    let col : T.edgeSet ≃ Fin k := Fintype.equivFinOfCardEq hTcard
    let r : W := hT.connected.nonempty.some
    let step : ∀ (u v : W), T.Adj u v → (V ≃ V) := fun u v h =>
      let c := col ⟨s(u, v), h⟩
      if T.dist r u < T.dist r v then σ c else (σ c).symm
    have hstep_symm : ∀ (u v : W) (h : T.Adj u v), step v u h.symm = (step u v h).symm := by
      intro u v h
      have hne : T.dist r u ≠ T.dist r v := hT.dist_ne_of_adj r h
      have he_eq : (⟨s(v, u), h.symm⟩ : T.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
      dsimp [step]
      rw [he_eq]
      split_ifs with h1 h2
      · omega
      · rfl
      · rfl
      · omega
    let pathFromRoot : ∀ w : W, T.Path r w := fun w => (hT.connected r w).some.toPath
    let rootPerm : W → (V ≃ V) := fun w => evalWalk step (pathFromRoot w).val
    have hroot_step : ∀ {u v : W} (h : T.Adj u v),
        rootPerm v = (rootPerm u).trans (step u v h) := by
      intro u v h
      rcases hT.dist_eq_dist_add_one_of_adj r h with huv | hvu
      · have hnot : u ∉ (pathFromRoot v).val.support := by
          intro hu
          let p₀ := (pathFromRoot v).val.takeUntil u hu
          have hp₀_len : p₀.length ≤ (pathFromRoot v).val.length := Walk.length_takeUntil_le_length _ _
          have hdu : T.dist r u ≤ p₀.length := dist_le p₀
          have hdv : T.dist r v = (pathFromRoot v).val.length :=
            tree_dist_eq_path_length hT (pathFromRoot v)
          omega
        have hpu : pathFromRoot u = ⟨(pathFromRoot v).val.concat h.symm,
            (pathFromRoot v).isPath.concat hnot h.symm⟩ :=
          hT.isAcyclic.subsingleton_path r u |>.elim _ _
        have hstep_eq : rootPerm u = (rootPerm v).trans (step v u h.symm) := by
          dsimp [rootPerm]
          rw [congrArg Subtype.val hpu, evalWalk_concat]
        rw [hstep_eq, hstep_symm u v h, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]
      · have hnot : v ∉ (pathFromRoot u).val.support := by
          intro hv
          let p₀ := (pathFromRoot u).val.takeUntil v hv
          have hp₀_len : p₀.length ≤ (pathFromRoot u).val.length := Walk.length_takeUntil_le_length _ _
          have hdv : T.dist r v ≤ p₀.length := dist_le p₀
          have hdu : T.dist r u = (pathFromRoot u).val.length :=
            tree_dist_eq_path_length hT (pathFromRoot u)
          omega
        have hpv : pathFromRoot v = ⟨(pathFromRoot u).val.concat h,
            (pathFromRoot u).isPath.concat hnot h⟩ :=
          hT.isAcyclic.subsingleton_path r v |>.elim _ _
        dsimp [rootPerm]
        rw [congrArg Subtype.val hpv, evalWalk_concat]
    let f : V → W → V := fun a w => rootPerm w a
    have hf_edge : ∀ (a : V) {u v : W} (h : T.Adj u v),
        s(f a u, f a v) = edgeMap (col ⟨s(u, v), h⟩,
          if T.dist r u < T.dist r v then f a u else f a v) := by
      intro a u v h
      have hfv : f a v = step u v h (f a u) := by
        change rootPerm v a = step u v h (rootPerm u a)
        rw [hroot_step h, Equiv.trans_apply]
      dsimp [step] at hfv
      split_ifs at hfv ⊢ with hlt
      · rw [hfv]
      · have hfu : f a u = σ (col ⟨s(u, v), h⟩) (f a v) := by
          rw [hfv, Equiv.apply_symm_apply]
        rw [hfu, Sym2.eq_swap]
    have hf_adj : ∀ (a : V) {u v : W}, T.Adj u v → G.Adj (f a u) (f a v) := by
      intro a u v h
      have heq := hf_edge a h
      have hmem : (edgeMap (col ⟨s(u, v), h⟩,
          if T.dist r u < T.dist r v then f a u else f a v)).val ∈ G.edgeSet :=
        (edgeMap (col ⟨s(u, v), h⟩,
          if T.dist r u < T.dist r v then f a u else f a v)).property
      rw [← heq] at hmem
      exact hmem
    refine ⟨f, ?_, ?_⟩
    · intro a
      refine ⟨?_, fun u w h => hf_adj a h⟩
      intro u v huv_eq
      by_contra hne
      let p : T.Path u v := (hT.connected u v).some.toPath
      let f_hom : T →g G := ⟨f a, fun h => hf_adj a h⟩
      let q : G.Walk (f a u) (f a v) := p.val.map f_hom
      let q' : G.Walk (f a u) (f a u) := q.copy rfl huv_eq.symm
      have hq'_edges : q'.edges = p.val.edges.map (Sym2.map (f a)) := by
        dsimp [q', q]
        rw [Walk.edges_copy, Walk.edges_map]
        rfl
      have hnodup : q'.edges.Nodup := by
        rw [hq'_edges, List.nodup_map_iff_inj_on p.isPath.isTrail.edges_nodup]
        intro e₁ he₁ e₂ he₂ hemap
        have he₁T : e₁ ∈ T.edgeSet := p.val.edges_subset_edgeSet he₁
        have he₂T : e₂ ∈ T.edgeSet := p.val.edges_subset_edgeSet he₂
        rcases e₁ with ⟨u₁, v₁⟩
        rcases e₂ with ⟨u₂, v₂⟩
        have hadj₁ : T.Adj u₁ v₁ := he₁T
        have hadj₂ : T.Adj u₂ v₂ := he₂T
        have hm₁ := hf_edge a hadj₁
        have hm₂ := hf_edge a hadj₂
        have hemap' : (edgeMap (col ⟨s(u₁, v₁), hadj₁⟩,
            if T.dist r u₁ < T.dist r v₁ then f a u₁ else f a v₁)).val =
            (edgeMap (col ⟨s(u₂, v₂), hadj₂⟩,
            if T.dist r u₂ < T.dist r v₂ then f a u₂ else f a v₂)).val := by
          rw [Sym2.map_mk, Sym2.map_mk, hm₁, hm₂] at hemap
          exact hemap
        have hinj : (col ⟨s(u₁, v₁), hadj₁⟩,
            if T.dist r u₁ < T.dist r v₁ then f a u₁ else f a v₁) =
            (col ⟨s(u₂, v₂), hadj₂⟩,
            if T.dist r u₂ < T.dist r v₂ then f a u₂ else f a v₂) :=
          hedgeMap_inj (Subtype.ext hemap')
        have hcol : col ⟨s(u₁, v₁), hadj₁⟩ = col ⟨s(u₂, v₂), hadj₂⟩ := (Prod.ext_iff.mp hinj).1
        exact congrArg Subtype.val (col.injective hcol)
      have hqlen : q'.length = p.val.length := by
        dsimp [q', q]
        rw [Walk.length_copy, Walk.length_map]
      have hnil : q' ≠ Walk.nil := by
        intro hqnil
        have hplen : 0 < p.val.length := by
          by_contra hp0
          have hpz : p.val.length = 0 := by omega
          exact hne (Walk.eq_of_length_eq_zero hpz)
        rw [hqnil, Walk.length_nil] at hqlen
        omega
      have hcirc : q'.IsCircuit := ⟨⟨hnodup⟩, hnil⟩
      have hle : G.egirth ≤ q'.length := hcirc.egirth_le_length
      have hdist_eq : T.dist u v = p.val.length := tree_dist_eq_path_length hT p
      rw [hqlen, ← hdist_eq] at hle
      exact not_lt_of_ge hle (hgirth u v)
    · intro e he
      obtain ⟨⟨c, x⟩, hcx⟩ := edgeEquiv.surjective ⟨e, he⟩
      obtain ⟨u, v, huv, heT_col⟩ : ∃ (u v : W) (huv : T.Adj u v), col ⟨s(u, v), huv⟩ = c := by
        have hc := col.apply_symm_apply c
        rcases h : col.symm c with ⟨e0, he0⟩
        rcases e0 with ⟨u, v⟩
        exact ⟨u, v, he0, by simpa [h] using hc⟩
      have hne : T.dist r u ≠ T.dist r v := hT.dist_ne_of_adj r huv
      have hcx_val : (edgeMap (c, x)).val = e := congrArg Subtype.val hcx
      by_cases hlt : T.dist r u < T.dist r v
      · let a := (rootPerm u).symm x
        refine ⟨(a, ⟨s(u, v), huv⟩), ?_, ?_⟩
        · have hfau : f a u = x := (rootPerm u).apply_symm_apply x
          have hmap := hf_edge a huv
          rw [if_pos hlt, heT_col] at hmap
          have hgoal : (edgeMap (c, f a u)).val = e := by rw [hfau]; exact hcx_val
          exact hmap.trans hgoal
        · rintro ⟨a', ⟨e', he'⟩⟩ ha'
          change Sym2.map (f a') e' = e at ha'
          rcases e' with ⟨u', v'⟩
          have hadj' : T.Adj u' v' := he'
          have hmap' := hf_edge a' hadj'
          have ha'_eq : (edgeMap (col ⟨s(u', v'), hadj'⟩,
              if T.dist r u' < T.dist r v' then f a' u' else f a' v')).val =
              (edgeMap (c, x)).val := by
            have h1 := hcx_val
            rw [← ha', Sym2.map_mk] at h1
            exact hmap'.symm.trans h1.symm
          have hpair : (col ⟨s(u', v'), hadj'⟩,
              if T.dist r u' < T.dist r v' then f a' u' else f a' v') = (c, x) :=
            hedgeMap_inj (Subtype.ext ha'_eq)
          have hcol' : col ⟨s(u', v'), hadj'⟩ = c := (Prod.ext_iff.mp hpair).1
          have he'_eq : (⟨s(u', v'), hadj'⟩ : T.edgeSet) = ⟨s(u, v), huv⟩ := by
            apply col.injective
            rw [hcol', heT_col]
          have hsym' : s(u', v') = s(u, v) := congrArg Subtype.val he'_eq
          rw [Sym2.eq_iff] at hsym'
          have hx' : (if T.dist r u' < T.dist r v' then f a' u' else f a' v') = x :=
            (Prod.ext_iff.mp hpair).2
          have hfa'u : f a' u = x := by
            rcases hsym' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
            · rw [hu', hv'] at hx'
              simpa [hlt] using hx'
            · rw [hu', hv'] at hx'
              have hgt : ¬ T.dist r v < T.dist r u := by omega
              simpa [hgt] using hx'
          have ha'_val : a' = a := (rootPerm u).injective (by
            dsimp [f] at hfa'u
            rw [hfa'u]
            exact ((rootPerm u).apply_symm_apply x).symm)
          exact Prod.ext ha'_val he'_eq
      · have hgt : T.dist r v < T.dist r u := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
        let a := (rootPerm v).symm x
        refine ⟨(a, ⟨s(u, v), huv⟩), ?_, ?_⟩
        · have hfav : f a v = x := (rootPerm v).apply_symm_apply x
          have hmap := hf_edge a huv
          rw [if_neg hlt, heT_col] at hmap
          have hgoal : (edgeMap (c, f a v)).val = e := by rw [hfav]; exact hcx_val
          exact hmap.trans hgoal
        · rintro ⟨a', ⟨e', he'⟩⟩ ha'
          change Sym2.map (f a') e' = e at ha'
          rcases e' with ⟨u', v'⟩
          have hadj' : T.Adj u' v' := he'
          have hmap' := hf_edge a' hadj'
          have ha'_eq : (edgeMap (col ⟨s(u', v'), hadj'⟩,
              if T.dist r u' < T.dist r v' then f a' u' else f a' v')).val =
              (edgeMap (c, x)).val := by
            have h1 := hcx_val
            rw [← ha', Sym2.map_mk] at h1
            exact hmap'.symm.trans h1.symm
          have hpair : (col ⟨s(u', v'), hadj'⟩,
              if T.dist r u' < T.dist r v' then f a' u' else f a' v') = (c, x) :=
            hedgeMap_inj (Subtype.ext ha'_eq)
          have hcol' : col ⟨s(u', v'), hadj'⟩ = c := (Prod.ext_iff.mp hpair).1
          have he'_eq : (⟨s(u', v'), hadj'⟩ : T.edgeSet) = ⟨s(u, v), huv⟩ := by
            apply col.injective
            rw [hcol', heT_col]
          have hsym' : s(u', v') = s(u, v) := congrArg Subtype.val he'_eq
          rw [Sym2.eq_iff] at hsym'
          have hx' : (if T.dist r u' < T.dist r v' then f a' u' else f a' v') = x :=
            (Prod.ext_iff.mp hpair).2
          have hfa'v : f a' v = x := by
            rcases hsym' with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
            · rw [hu', hv'] at hx'
              simpa [hlt] using hx'
            · rw [hu', hv'] at hx'
              simpa [hgt] using hx'
          have ha'_val : a' = a := (rootPerm v).injective (by
            dsimp [f] at hfa'v
            rw [hfa'v]
            exact ((rootPerm v).apply_symm_apply x).symm)
          exact Prod.ext ha'_val he'_eq

end Decomposition

end OMA.P_mo_404643

theorem OMA.solution : type_of% @OMA.S_mo_404643.main := OMA.P_mo_404643.solution
