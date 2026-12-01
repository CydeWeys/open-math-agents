import OMAStatements.S_mo_459413
import Mathlib

open OMA.S_mo_459413

private lemma compl_isIndepSet_iff {V : Type*} (G : SimpleGraph V) (s : Set V) :
    Gᶜ.IsIndepSet s ↔ G.IsClique s := by
  simp only [SimpleGraph.IsIndepSet, SimpleGraph.IsClique, Set.Pairwise, SimpleGraph.compl_adj,
    not_and, not_not]
  constructor
  · intro h x hx y hy hne
    exact h hx hy hne hne
  · intro h x hx y hy hne _
    exact h hx hy hne

private lemma exists_maximal_clique_superset {V : Type*} (G : SimpleGraph V) {t : Set V}
    (ht : G.IsClique t) : ∃ u : Set V, t ⊆ u ∧ Maximal G.IsClique u := by
  refine zorn_subset_nonempty {s : Set V | G.IsClique s} ?_ t ht
  intro c hcS hc_chain _
  refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
  intro x hx y hy hne
  rcases Set.mem_sUnion.1 hx with ⟨s₁, hs₁, hxs₁⟩
  rcases Set.mem_sUnion.1 hy with ⟨s₂, hs₂, hys₂⟩
  rcases hc_chain.total hs₁ hs₂ with hsub | hsub
  · exact hcS hs₂ (hsub hxs₁) hys₂ hne
  · exact hcS hs₁ hxs₁ (hsub hys₂) hne

private lemma maximal_pair_of_cliqueFree_three {V : Type*} (G : SimpleGraph V)
    (hcf : G.CliqueFree 3) {a b : V} (hab : G.Adj a b) :
    Maximal G.IsClique ({a, b} : Set V) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact hab
    · exact hab.symm
    · exact (hne rfl).elim
  · intro u hu hsub x hx
    by_contra hxn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxn
    have hne_ab : a ≠ b := G.ne_of_adj hab
    let t : Finset V := {a, b, x}
    have ht_card : t.card = 3 := by
      simp [t, hne_ab, Ne.symm hxn.1, Ne.symm hxn.2]
    have ha : a ∈ u := hsub (Set.mem_insert a _)
    have hb : b ∈ u := hsub (by simp)
    have ht_clique : G.IsClique (t : Set V) := by
      intro p hp q hq hpq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, t] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact hab
      · exact hu ha hx (Ne.symm hxn.1)
      · exact hab.symm
      · exact (hpq rfl).elim
      · exact hu hb hx (Ne.symm hxn.2)
      · exact hu hx ha hxn.1
      · exact hu hx hb hxn.2
      · exact (hpq rfl).elim
    exact hcf t ⟨ht_clique, ht_card⟩

private lemma maximal_singleton_of_isIsolated {V : Type*} (G : SimpleGraph V)
    {v : V} (hv : G.IsIsolated v) : Maximal G.IsClique ({v} : Set V) := by
  refine ⟨Set.pairwise_singleton _ _, ?_⟩
  intro u hu hsub w hw
  by_contra hwv
  exact hv w (hu (hsub rfl) hw (Ne.symm hwv))

private lemma card_maximal_of_cliqueFree_three {V : Type*} (G : SimpleGraph V)
    (hcf : G.CliqueFree 3) (hiso : ∀ v : V, ¬ G.IsIsolated v)
    {s : Set V} (hs : Maximal G.IsClique s) (hv0 : Nonempty V) :
    Cardinal.mk s = 2 := by
  classical
  have hs_ne : s.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    subst h_empty
    obtain ⟨v⟩ := hv0
    have hsub := hs.le_of_ge (Set.pairwise_singleton v G.Adj) (Set.empty_subset _)
    exact absurd (hsub (Set.mem_singleton v)) (Set.notMem_empty v)
  obtain ⟨x, hx⟩ := hs_ne
  obtain ⟨y, hxy⟩ : ∃ y, G.Adj x y := by
    by_contra h_all
    push Not at h_all
    exact hiso x h_all
  have hyx : y ≠ x := (G.ne_of_adj hxy).symm
  have hs_nontriv : ∃ z ∈ s, z ≠ x := by
    by_contra h_only
    push Not at h_only
    have hs_eq : s = {x} := Set.Subset.antisymm (fun z hz => h_only z hz) (Set.singleton_subset_iff.2 hx)
    have hpair : G.IsClique ({x, y} : Set V) := by
      intro p hp q hq hpq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact (hpq rfl).elim
      · exact hxy
      · exact hxy.symm
      · exact (hpq rfl).elim
    have hsub : {x, y} ⊆ s := hs.le_of_ge hpair (by
      rw [hs_eq]
      exact Set.singleton_subset_iff.2 (Set.mem_insert x _))
    exact hyx (h_only y (hsub (by simp)))
  obtain ⟨z, hz, hzx⟩ := hs_nontriv
  have hs_eq : s = {x, z} := by
    apply Set.Subset.antisymm
    · intro w hw
      by_contra hwxz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwxz
      let t : Finset V := {x, z, w}
      have ht_card : t.card = 3 := by
        simp [t, hzx.symm, Ne.symm hwxz.1, Ne.symm hwxz.2]
      have ht_clique : G.IsClique (t : Set V) := by
        refine Set.Pairwise.mono ?_ hs.prop
        intro q hq
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, t] at hq
        rcases hq with rfl | rfl | rfl <;> assumption
      exact hcf t ⟨ht_clique, ht_card⟩
    · simp [Set.insert_subset_iff, hx, hz]
  rw [hs_eq, Cardinal.mk_insert (by simp [hzx.symm]), Cardinal.mk_singleton]
  norm_num

private def prismGraph : SimpleGraph (Fin 3 × Fin 2) where
  Adj u v := (u.2 = v.2 ∧ u.1 ≠ v.1) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h rfl⟩

private instance : DecidableRel prismGraph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.2 = v.2 ∧ u.1 ≠ v.1) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2)))

theorem OMA.solution : type_of% @OMA.S_mo_459413.main := by
  constructor
  · intro V G
    constructor
    · constructor
      · intro hU s hs t ht
        have hs' : Maximal G.IsClique s :=
          ⟨(compl_isIndepSet_iff G s).1 hs.prop,
           fun u hu hsub => hs.le_of_ge ((compl_isIndepSet_iff G u).2 hu) hsub⟩
        have ht' : G.IsClique t := (compl_isIndepSet_iff G t).1 ht
        obtain ⟨u, htu, hu⟩ := exists_maximal_clique_superset G ht'
        exact (Cardinal.mk_le_mk_of_subset htu).trans_eq (hU u s hu hs')
      · intro hW s t hs ht
        have hs' : Maximal Gᶜ.IsIndepSet s :=
          ⟨(compl_isIndepSet_iff G s).2 hs.prop,
           fun u hu hsub => hs.le_of_ge ((compl_isIndepSet_iff G u).1 hu) hsub⟩
        have ht' : Maximal Gᶜ.IsIndepSet t :=
          ⟨(compl_isIndepSet_iff G t).2 ht.prop,
           fun u hu hsub => ht.le_of_ge ((compl_isIndepSet_iff G u).1 hu) hsub⟩
        exact le_antisymm (hW t ht' s hs'.prop) (hW s hs' t ht'.prop)
    · intro hcf
      constructor
      · intro hU
        by_contra h_neg
        push Not at h_neg
        rcases h_neg with ⟨hne, v, hv⟩
        have hadj : ∃ a b : V, G.Adj a b := by
          by_contra hno
          push Not at hno
          apply hne
          ext a b
          simp [hno a b]
        obtain ⟨a, b, hab⟩ := hadj
        have hm2 := maximal_pair_of_cliqueFree_three G hcf hab
        have hm1 := maximal_singleton_of_isIsolated G hv
        have heq := hU {a, b} {v} hm2 hm1
        rw [Cardinal.mk_insert (by simp [G.ne_of_adj hab]), Cardinal.mk_singleton,
          Cardinal.mk_singleton] at heq
        norm_num at heq
      · rintro (rfl | hiso) s t hs ht
        · have hs_sub : s.Subsingleton := by
            intro x hx y hy
            by_contra hne
            exact hs.prop hx hy hne
          have ht_sub : t.Subsingleton := by
            intro x hx y hy
            by_contra hne
            exact ht.prop hx hy hne
          rcases hs_sub.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
          · rcases ht_sub.eq_empty_or_singleton with rfl | ⟨y, rfl⟩
            · rfl
            · have hsub := hs.le_of_ge (Set.pairwise_singleton y (⊥ : SimpleGraph V).Adj) (Set.empty_subset _)
              exact absurd (hsub (Set.mem_singleton y)) (Set.notMem_empty y)
          · rcases ht_sub.eq_empty_or_singleton with rfl | ⟨y, rfl⟩
            · have hsub := ht.le_of_ge (Set.pairwise_singleton x (⊥ : SimpleGraph V).Adj) (Set.empty_subset _)
              exact absurd (hsub (Set.mem_singleton x)) (Set.notMem_empty x)
            · simp
        · by_cases hne : Nonempty V
          · rw [card_maximal_of_cliqueFree_three G hcf hiso hs hne,
              card_maximal_of_cliqueFree_three G hcf hiso ht hne]
          · have : IsEmpty V := not_nonempty_iff.mp hne
            rw [Set.eq_empty_of_isEmpty s, Set.eq_empty_of_isEmpty t]
  · refine ⟨prismGraph, ?_, ?_, ?_⟩
    · intro v
      rw [Nat.card_eq_fintype_card]
      revert v
      decide
    · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      refine ⟨{
        toFun := fun p => (p.1 + (i₂ - i₁), p.2 + (j₂ - j₁))
        invFun := fun p => (p.1 - (i₂ - i₁), p.2 - (j₂ - j₁))
        left_inv := fun ⟨a, b⟩ => by ext <;> simp
        right_inv := fun ⟨a, b⟩ => by ext <;> simp
        map_rel_iff' := by
          intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
          simp [prismGraph]
      }, ?_⟩
      ext <;> simp
    · intro hU
      let s₁ : Set (Fin 3 × Fin 2) := {(0, 0), (1, 0), (2, 0)}
      let s₂ : Set (Fin 3 × Fin 2) := {(0, 0), (0, 1)}
      have hc₁ : prismGraph.IsClique s₁ := by
        intro x hx y hy hne
        simp only [s₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact (hne rfl).elim | exact by decide
      have hm₁ : Maximal prismGraph.IsClique s₁ := by
        refine ⟨hc₁, fun u hu hsub ⟨i, j⟩ hij => ?_⟩
        fin_cases j
        · fin_cases i <;> simp [s₁]
        · fin_cases i
          · have h0 := hu (hsub (show (0, 0) ∈ s₁ by simp [s₁])) hij (by decide)
            have h1 := hu (hsub (show (1, 0) ∈ s₁ by simp [s₁])) hij (by decide)
            revert h0 h1; decide
          · have h0 := hu (hsub (show (0, 0) ∈ s₁ by simp [s₁])) hij (by decide)
            have h1 := hu (hsub (show (1, 0) ∈ s₁ by simp [s₁])) hij (by decide)
            revert h0 h1; decide
          · have h0 := hu (hsub (show (0, 0) ∈ s₁ by simp [s₁])) hij (by decide)
            have h1 := hu (hsub (show (1, 0) ∈ s₁ by simp [s₁])) hij (by decide)
            revert h0 h1; decide
      have hc₂ : prismGraph.IsClique s₂ := by
        intro x hx y hy hne
        simp only [s₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact (hne rfl).elim | exact by decide
      have hm₂ : Maximal prismGraph.IsClique s₂ := by
        refine ⟨hc₂, fun u hu hsub ⟨i, j⟩ hij => ?_⟩
        by_contra hmem
        fin_cases i <;> fin_cases j <;> simp [s₂] at hmem
        · have h0 := hu (hsub (show (0, 0) ∈ s₂ by simp [s₂])) hij (by decide)
          have h1 := hu (hsub (show (0, 1) ∈ s₂ by simp [s₂])) hij (by decide)
          revert h0 h1; decide
        · have h0 := hu (hsub (show (0, 0) ∈ s₂ by simp [s₂])) hij (by decide)
          have h1 := hu (hsub (show (0, 1) ∈ s₂ by simp [s₂])) hij (by decide)
          revert h0 h1; decide
        · have h0 := hu (hsub (show (0, 0) ∈ s₂ by simp [s₂])) hij (by decide)
          have h1 := hu (hsub (show (0, 1) ∈ s₂ by simp [s₂])) hij (by decide)
          revert h0 h1; decide
        · have h0 := hu (hsub (show (0, 0) ∈ s₂ by simp [s₂])) hij (by decide)
          have h1 := hu (hsub (show (0, 1) ∈ s₂ by simp [s₂])) hij (by decide)
          revert h0 h1; decide
      have heq := hU s₁ s₂ hm₁ hm₂
      have hs1_card : Cardinal.mk s₁ = 3 := by
        simp only [s₁]
        rw [Cardinal.mk_insert (by decide), Cardinal.mk_insert (by decide), Cardinal.mk_singleton]
        norm_num
      have hs2_card : Cardinal.mk s₂ = 2 := by
        simp only [s₂]
        rw [Cardinal.mk_insert (by decide), Cardinal.mk_singleton]
        norm_num
      rw [hs1_card, hs2_card] at heq
      norm_num at heq
