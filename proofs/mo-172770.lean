import OMAStatements.S_mo_172770

open OMA.S_mo_172770

private lemma walk_isPath_eq_nil {V : Type*} {G : SimpleGraph V} {t : V}
    (w : G.Walk t t) (hw : w.IsPath) : w = .nil := by
  cases w with
  | nil => rfl
  | @cons _ v _ h w' =>
    exfalso
    have hnodup := hw.support_nodup
    simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    exact hnodup.1 w'.end_mem_support

private lemma walk_internal_adj_or_two {V : Type*} {G : SimpleGraph V} {u t : V}
    (w : G.Walk u t) (hw : w.IsPath) (a : V) (ha : a ∈ w.support) (hau : a ≠ u) (hat : a ≠ t) :
    (∃ b ∈ w.support, b ≠ u ∧ b ≠ t ∧ G.Adj a b) ∨
      ∃ (h1 : G.Adj u a) (h2 : G.Adj a t), w = .cons h1 (.cons h2 .nil) := by
  induction w with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha
    exact absurd ha hau
  | @cons u v t h1 w' ih =>
    have hw' : w'.IsPath := hw.of_cons
    have hu_not : u ∉ w'.support := by
      have hnd := hw.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    by_cases hva : v = a
    · subst hva
      cases w' with
      | nil =>
        exact absurd rfl hat
      | @cons _ z _ h2 w'' =>
        by_cases hzt : z = t
        · subst hzt
          have hnil := walk_isPath_eq_nil w'' hw'.of_cons
          subst hnil
          exact Or.inr ⟨h1, h2, rfl⟩
        · refine Or.inl ⟨z, ?_, ?_, hzt, h2⟩
          · exact List.mem_cons_of_mem u (List.mem_cons_of_mem v w''.start_mem_support)
          · intro hzu
            apply hu_not
            rw [← hzu]
            exact List.mem_cons_of_mem v w''.start_mem_support
    · have ha' : a ∈ w'.support := by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
        exact ha.resolve_left hau
      have hvt : v ≠ t := by
        intro hvt
        subst hvt
        have hnil := walk_isPath_eq_nil w' hw'
        subst hnil
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha'
        exact hat ha'
      rcases ih hw' ha' (Ne.symm hva) hat with ⟨b, hb, -, hbt, hab⟩ | ⟨h2, h3, hw'eq⟩
      · refine Or.inl ⟨b, List.mem_cons_of_mem u hb, ?_, hbt, hab⟩
        intro hbu
        apply hu_not
        rwa [← hbu]
      · refine Or.inl ⟨v, List.mem_cons_of_mem u w'.start_mem_support, h1.ne.symm, hvt, ?_⟩
        exact h2.symm

private lemma nonAdjacent_internal_disjoint {V : Type*} {G : SimpleGraph V} {s t : V}
    (p q : G.Path s t) (hpq : p ≠ q) (hnadj : NonAdjacent internalVertices p q) :
    Disjoint (internalVertices p) (internalVertices q) := by
  rw [Set.disjoint_left]
  intro a hap haq
  rcases hap with ⟨hap_sup, has, hat⟩
  rcases haq with ⟨haq_sup, _, _⟩
  rcases walk_internal_adj_or_two p.val p.property a hap_sup has hat with
    ⟨b, hb, hbs, hbt, hab⟩ | ⟨hp1, hp2, hp_eq⟩
  · exact hnadj ⟨hb, hbs, hbt⟩ ⟨haq_sup, has, hat⟩ hab.symm
  · rcases walk_internal_adj_or_two q.val q.property a haq_sup has hat with
      ⟨b, hb, hbs, hbt, hab⟩ | ⟨hq1, hq2, hq_eq⟩
    · exact hnadj ⟨hap_sup, has, hat⟩ ⟨hb, hbs, hbt⟩ hab
    · apply hpq
      ext1
      rw [hp_eq, hq_eq]

private lemma terminal_adj_inl {V : Type*} {G : SimpleGraph V} {b : Bool} {v : V ⊕ Bool}
    (h : (terminalExtension G).Adj (.inr b) v) : ∃ x : V, v = .inl x := by
  rw [terminalExtension, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, h | h⟩
  · cases v with
    | inl x => exact ⟨x, rfl⟩
    | inr _ => simp at h
  · cases v with
    | inl x => exact ⟨x, rfl⟩
    | inr _ => simp at h

private lemma terminal_adj_inl_iff {V : Type*} {G : SimpleGraph V} (x y : V) :
    (terminalExtension G).Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  rw [terminalExtension, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨by simp [h.ne], Or.inl h⟩

private lemma terminal_adj_inr_inl {V : Type*} {G : SimpleGraph V} (b : Bool) (x : V) :
    (terminalExtension G).Adj (.inr b) (.inl x) := by
  rw [terminalExtension, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl trivial⟩

private noncomputable def firstInternal {V : Type*} {G : SimpleGraph V}
    (p : (terminalExtension G).Path (.inr false) (.inr true)) : V :=
  match p.val with
  | .cons h _ => (terminal_adj_inl h).choose

private lemma firstInternal_mem {V : Type*} {G : SimpleGraph V}
    (p : (terminalExtension G).Path (.inr false) (.inr true)) :
    Sum.inl (firstInternal p) ∈ internalVertices p := by
  rcases p with ⟨pw, hp⟩
  cases pw with
  | @cons _ v _ h w =>
    have hv := (terminal_adj_inl h).choose_spec
    refine ⟨?_, by simp, by simp⟩
    change Sum.inl (firstInternal ⟨.cons h w, hp⟩) ∈ (SimpleGraph.Walk.cons h w).support
    rw [SimpleGraph.Walk.support_cons]
    refine List.mem_cons_of_mem _ ?_
    change Sum.inl ((terminal_adj_inl h).choose) ∈ w.support
    rw [← hv]
    exact w.start_mem_support

theorem OMA.solution : type_of% @OMA.S_mo_172770.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V G s t ι
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨⟨fun i j => ?_⟩, fun ⟨i⟩ => ⟨(f i).val⟩⟩
      by_contra hij
      have hnad := hf hij
      by_cases hst : s = t
      · subst hst
        have hp := walk_isPath_eq_nil (f i).val (f i).property
        have hq := walk_isPath_eq_nil (f j).val (f j).property
        apply hij
        apply f.injective
        ext1
        rw [hp, hq]
      · cases hp : (f i).val with
        | nil => exact hst rfl
        | @cons _ u _ h w =>
          have hu : u ∈ pathVertices (f i) := by
            dsimp [pathVertices]
            rw [hp, SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem s w.start_mem_support
          have hs : s ∈ pathVertices (f j) := (f j).val.start_mem_support
          exact hnad hu hs h.symm
    · rintro ⟨hsub, hreach⟩
      by_cases hne : Nonempty ι
      · classical
        obtain ⟨w⟩ := hreach hne
        let p₀ : G.Path s t := w.toPath
        refine ⟨⟨fun _ => p₀, fun i j _ => Subsingleton.elim i j⟩,
          fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
      · refine ⟨⟨fun i => False.elim (hne ⟨i⟩), fun i => False.elim (hne ⟨i⟩)⟩,
          fun i => False.elim (hne ⟨i⟩)⟩
  · intro V G s t
    refine ⟨nonAdjacent_internal_disjoint, fun ι => ?_⟩
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      rw [SimpleGraph.isIndepSet_iff]
      rintro p ⟨i, rfl⟩ q ⟨j, rfl⟩ hpq hadj
      have hij : i ≠ j := fun h => hpq (congrArg f h)
      rw [conflictGraph, SimpleGraph.fromRel_adj] at hadj
      rcases hadj with ⟨_, h | h⟩
      · exact h (hf hij)
      · exact h (fun a b ha hb hadj => hf hij.symm ha hb hadj)
    · rintro ⟨f, hf⟩
      rw [SimpleGraph.isIndepSet_iff] at hf
      refine ⟨f, fun i j hij a b ha hb hadj => ?_⟩
      apply hf ⟨i, rfl⟩ ⟨j, rfl⟩ (fun h => hij (f.injective h))
      rw [conflictGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun h => hij (f.injective h), Or.inl fun hnad => hnad ha hb hadj⟩
  · intro V G ι
    constructor
    · rintro ⟨f, hf⟩
      rw [SimpleGraph.isIndepSet_iff] at hf
      let makePath : V → (terminalExtension G).Path (.inr false) (.inr true) := fun x =>
        ⟨.cons (terminal_adj_inr_inl false x) (.cons (terminal_adj_inr_inl true x).symm .nil), by
          simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil]
          simp⟩
      have hmake_inj : Function.Injective makePath := by
        intro x y hxy
        have hs := congrArg (fun p => p.val.support) hxy
        simp only [makePath, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.cons.injEq, Sum.inl.injEq, and_true, true_and] at hs
        exact hs
      refine ⟨⟨fun i => makePath (f i), hmake_inj.comp f.injective⟩, fun i j hij a b ha hb hadj => ?_⟩
      have ha_eq : a = .inl (f i) := by
        rcases ha with ⟨ha_sup, has, hat⟩
        change a ∈ [Sum.inr false, Sum.inl (f i), Sum.inr true] at ha_sup
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_sup
        rcases ha_sup with rfl | rfl | rfl
        · exact absurd rfl has
        · rfl
        · exact absurd rfl hat
      have hb_eq : b = .inl (f j) := by
        rcases hb with ⟨hb_sup, hbs, hbt⟩
        change b ∈ [Sum.inr false, Sum.inl (f j), Sum.inr true] at hb_sup
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb_sup
        rcases hb_sup with rfl | rfl | rfl
        · exact absurd rfl hbs
        · rfl
        · exact absurd rfl hbt
      subst ha_eq hb_eq
      rw [terminal_adj_inl_iff] at hadj
      exact hf ⟨i, rfl⟩ ⟨j, rfl⟩ (fun h => hij (f.injective h)) hadj
    · rintro ⟨g, hg⟩
      have hinj : Function.Injective (fun i => firstInternal (g i)) := by
        intro i j hij
        dsimp only at hij
        by_contra hne
        have hdisj := nonAdjacent_internal_disjoint (g i) (g j)
          (fun h => hne (g.injective h)) (hg hne)
        have hm1 := firstInternal_mem (g i)
        have hm2 := firstInternal_mem (g j)
        rw [hij] at hm1
        exact Set.disjoint_left.mp hdisj hm1 hm2
      refine ⟨⟨fun i => firstInternal (g i), hinj⟩, ?_⟩
      rw [SimpleGraph.isIndepSet_iff]
      rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ hxy hadj
      have hij : i ≠ j := fun h => hxy (congrArg (fun k => firstInternal (g k)) h)
      have hnad := hg hij
      apply hnad (firstInternal_mem (g i)) (firstInternal_mem (g j))
      rwa [terminal_adj_inl_iff]
