import OMAStatements.S_mo_333080

namespace OMA.S_mo_333080_Proof

open OMA.S_mo_333080

section GDeltaAndPSpace

/-- A wrapper carrying the G_δ-modification topology of a topological space. -/
structure GDelta (α : Type*) where
  val : α

instance instTopologicalSpaceGDelta (α : Type*) [TopologicalSpace α] :
    TopologicalSpace (GDelta α) where
  IsOpen s := ∀ x ∈ s, ∃ V : ℕ → Set α,
    (∀ n, IsOpen (V n)) ∧ (∀ n, x.val ∈ V n) ∧ (∀ y : GDelta α, (∀ n, y.val ∈ V n) → y ∈ s)
  isOpen_univ x _ :=
    ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun _ => Set.mem_univ _, fun _ _ => Set.mem_univ _⟩
  isOpen_inter s₁ s₂ hs₁ hs₂ x hx := by
    obtain ⟨V₁, hV₁, hx₁, hsub₁⟩ := hs₁ x hx.1
    obtain ⟨V₂, hV₂, hx₂, hsub₂⟩ := hs₂ x hx.2
    exact ⟨fun n => V₁ n ∩ V₂ n, fun n => (hV₁ n).inter (hV₂ n),
      fun n => ⟨hx₁ n, hx₂ n⟩,
      fun y hy => ⟨hsub₁ y fun n => (hy n).1, hsub₂ y fun n => (hy n).2⟩⟩
  isOpen_sUnion 𝒮 h𝒮 x hx := by
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨V, hV, hxV, hsub⟩ := h𝒮 s hs x hxs
    exact ⟨V, hV, hxV, fun y hy => Set.mem_sUnion.mpr ⟨s, hs, hsub y hy⟩⟩

lemma continuous_gDelta_val (α : Type*) [TopologicalSpace α] :
    Continuous (GDelta.val : GDelta α → α) := by
  rw [continuous_def]
  intro U hU x hx
  exact ⟨fun _ => U, fun _ => hU, fun _ => hx, fun _ hy => hy 0⟩

lemma isOpen_gDelta_iInter {α : Type*} [TopologicalSpace α]
    (U : ℕ → Set (GDelta α)) (hU : ∀ k, IsOpen (U k)) :
    IsOpen (⋂ k, U k) := by
  intro x hx
  choose V hV hxV hsub using fun k => hU k x (Set.mem_iInter.mp hx k)
  refine ⟨fun n => V (Nat.unpair n).1 (Nat.unpair n).2,
    fun n => hV _ _, fun n => hxV _ _, ?_⟩
  intro y hy
  refine Set.mem_iInter.mpr fun k => hsub k y fun m => ?_
  simpa [Nat.unpair_pair] using hy (Nat.pair k m)

end GDeltaAndPSpace

section ProductOfLindelofPSpaces

structure BasicBox (Y : ℕ → Type*) [∀ n, TopologicalSpace (Y n)] where
  support : Finset ℕ
  sets : (n : ℕ) → Set (Y n)
  isOpen_sets : ∀ n, IsOpen (sets n)
  eq_univ_of_not_mem : ∀ n ∉ support, sets n = Set.univ

def BasicBox.toSet {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    (B : BasicBox Y) : Set (∀ n, Y n) :=
  {z | ∀ n, z n ∈ B.sets n}

lemma BasicBox.toSet_eq_pi {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    (B : BasicBox Y) :
    B.toSet = Set.pi (B.support : Set ℕ) (fun n => B.sets n) := by
  ext z
  simp only [BasicBox.toSet, Set.mem_pi, Finset.mem_coe]
  change (∀ n, z n ∈ B.sets n) ↔ ∀ n ∈ B.support, z n ∈ B.sets n
  constructor
  · intro h n _; exact h n
  · intro h n
    by_cases hn : n ∈ B.support
    · exact h n hn
    · rw [B.eq_univ_of_not_mem n hn]; trivial

lemma BasicBox.isOpen_toSet {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    (B : BasicBox Y) : IsOpen B.toSet := by
  rw [B.toSet_eq_pi]
  exact isOpen_set_pi B.support.finite_toSet (fun n _ => B.isOpen_sets n)

lemma exists_basicBox_subset_open {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    {U : Set (∀ n, Y n)} (hU : IsOpen U) {y : ∀ n, Y n} (hy : y ∈ U) :
    ∃ B : BasicBox Y, y ∈ B.toSet ∧ B.toSet ⊆ U := by
  rw [isOpen_pi_iff] at hU
  obtain ⟨s, t, ht, hsub⟩ := hU y hy
  classical
  refine ⟨⟨s, fun n => if n ∈ s then t n else Set.univ,
    fun n => by split_ifs with h; exact (ht n h).1; exact isOpen_univ,
    fun n hn => if_neg hn⟩, ?_, ?_⟩
  · intro n
    by_cases hn : n ∈ s
    · simpa [hn] using (ht n hn).2
    · simp [hn]
  · intro z hz
    apply hsub
    intro n hn
    have hzn : z n ∈ if n ∈ s then t n else Set.univ := hz n
    rw [if_pos (Finset.mem_coe.mp hn)] at hzn
    exact hzn

/-- A countable product of `GDelta` spaces that are individually Lindelöf is Lindelöf. -/
lemma isLindelof_univ_pi_gDelta
    (Y : ℕ → Type*) [∀ n, TopologicalSpace (Y n)]
    (hLin : ∀ n, IsLindelof (Set.univ : Set (GDelta (Y n)))) :
    IsLindelof (Set.univ : Set (∀ n, GDelta (Y n))) := by
  by_cases hne : Nonempty (∀ n, GDelta (Y n))
  swap
  · rw [not_nonempty_iff] at hne
    have h_empty : (Set.univ : Set (∀ n, GDelta (Y n))) = ∅ := Set.univ_eq_empty_iff.mpr hne
    rw [h_empty]
    exact isLindelof_empty
  rw [isLindelof_iff_countable_subcover]
  intro ι U hU_open hU_cov
  by_contra h_no_cov
  let Boxes := {B : BasicBox (fun n => GDelta (Y n)) // ∃ i : ι, B.toSet ⊆ U i}
  let Cyl (n : ℕ) (y : ∀ k, GDelta (Y k)) : Set (∀ k, GDelta (Y k)) :=
    {z | ∀ k < n, z k = y k}
  let CountablyCovered (S : Set (∀ k, GDelta (Y k))) : Prop :=
    ∃ J : Set Boxes, J.Countable ∧ S ⊆ ⋃ B ∈ J, B.1.toSet
  have h0 : ∀ y : ∀ k, GDelta (Y k), ¬ CountablyCovered (Cyl 0 y) := by
    intro y ⟨J, hJ_cnt, hJ_cov⟩
    apply h_no_cov
    have h_univ_sub : Set.univ ⊆ ⋃ B ∈ J, B.1.toSet := by
      intro z _; exact hJ_cov (by intro k hk; omega)
    choose idx hidx using fun B : Boxes => B.2
    refine ⟨(idx '' J), hJ_cnt.image idx, ?_⟩
    intro z hz
    obtain ⟨B, hBJ, hzB⟩ := Set.mem_iUnion₂.mp (h_univ_sub hz)
    exact Set.mem_iUnion₂.mpr ⟨idx B, Set.mem_image_of_mem idx hBJ, hidx B hzB⟩
  have h_step : ∀ (n : ℕ) (y : ∀ k, GDelta (Y k)),
      ¬ CountablyCovered (Cyl n y) →
      ∃ a : GDelta (Y n), ¬ CountablyCovered (Cyl (n + 1) (Function.update y n a)) := by
    intro n y h_not
    by_contra h_all
    push Not at h_all
    choose J hJ_cnt hJ_cov using h_all
    let J' (a : GDelta (Y n)) : Set Boxes := {B ∈ J a | a ∈ B.1.sets n}
    have hJ'_cnt : ∀ a, (J' a).Countable := fun a => (hJ_cnt a).mono (fun _ h => h.1)
    have hJ'_cov : ∀ a, Cyl (n + 1) (Function.update y n a) ⊆ ⋃ B ∈ J' a, B.1.toSet := by
      intro a z hz
      obtain ⟨B, hBJ, hzB⟩ := Set.mem_iUnion₂.mp (hJ_cov a hz)
      refine Set.mem_iUnion₂.mpr ⟨B, ⟨hBJ, ?_⟩, hzB⟩
      have hzn : z n = a := by simpa [Function.update_self] using hz n (Nat.lt_succ_self n)
      rw [← hzn]
      exact hzB n
    let W (a : GDelta (Y n)) : Set (GDelta (Y n)) := ⋂ B ∈ J' a, B.1.sets n
    have hW_open : ∀ a, IsOpen (W a) := by
      intro a
      rcases Set.eq_empty_or_nonempty (J' a) with h_emp | h_ne
      · simp [W, h_emp, isOpen_univ]
      · obtain ⟨e, he_surj⟩ := (hJ'_cnt a).exists_surjective h_ne
        have hW_eq : W a = ⋂ m : ℕ, (e m).1.1.sets n := by
          ext x
          simp only [W, Set.mem_iInter]
          constructor
          · intro hx m; exact hx (e m).1 (e m).2
          · intro hx B hB
            obtain ⟨m, hm⟩ := he_surj ⟨B, hB⟩
            simpa [hm] using hx m
        rw [hW_eq]
        exact isOpen_gDelta_iInter _ (fun m => (e m).1.1.isOpen_sets n)
    have ha_mem_W : ∀ a, a ∈ W a := fun a => Set.mem_iInter₂.mpr fun B hB => hB.2
    have hW_cov : (Set.univ : Set (GDelta (Y n))) ⊆ ⋃ a, W a :=
      fun a _ => Set.mem_iUnion.mpr ⟨a, ha_mem_W a⟩
    obtain ⟨A, hA_cnt, hA_cov⟩ :=
      (isLindelof_iff_countable_subcover).mp (hLin n) W hW_open hW_cov
    apply h_not
    refine ⟨⋃ a ∈ A, J' a, hA_cnt.biUnion (fun a _ => hJ'_cnt a), ?_⟩
    intro z hz
    obtain ⟨a, haA, hza⟩ := Set.mem_iUnion₂.mp (hA_cov (Set.mem_univ (z n)))
    let z' := Function.update z n a
    have hz'_mem : z' ∈ Cyl (n + 1) (Function.update y n a) := by
      intro k hk
      by_cases hkn : k = n
      · subst hkn; simp [z']
      · have hkn_lt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkn
        simp [z', Function.update_of_ne hkn, hz k hkn_lt]
    obtain ⟨B, hBJ', hz'B⟩ := Set.mem_iUnion₂.mp (hJ'_cov a hz'_mem)
    refine Set.mem_iUnion₂.mpr ⟨B, Set.mem_iUnion₂.mpr ⟨a, haA, hBJ'⟩, ?_⟩
    intro k
    by_cases hkn : k = n
    · subst hkn
      exact Set.mem_iInter₂.mp hza B hBJ'
    · simpa [z', Function.update_of_ne hkn] using hz'B k
  obtain ⟨y₀⟩ := hne
  let y_seq : (n : ℕ) → {y : ∀ k, GDelta (Y k) // ¬ CountablyCovered (Cyl n y)} :=
    Nat.rec ⟨y₀, h0 y₀⟩ fun n prev =>
      ⟨Function.update prev.1 n (Classical.choose (h_step n prev.1 prev.2)),
       Classical.choose_spec (h_step n prev.1 prev.2)⟩
  have h_agree_add : ∀ n d k, k < n → (y_seq (n + d)).1 k = (y_seq n).1 k := by
    intro n d
    induction d with
    | zero => intro k _; rfl
    | succ d ih =>
      intro k hk
      have hkn : k ≠ n + d := by omega
      have hupd : (y_seq (n + d + 1)).1 k =
          Function.update (y_seq (n + d)).1 (n + d)
            (Classical.choose (h_step (n + d) (y_seq (n + d)).1 (y_seq (n + d)).2)) k := rfl
      rw [← Nat.add_assoc, hupd, Function.update_of_ne hkn]
      exact ih k hk
  have h_agree_le : ∀ {n m} k, k < n → n ≤ m → (y_seq m).1 k = (y_seq n).1 k := by
    intro n m k hk hnm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact h_agree_add n d k hk
  let y_lim : ∀ k, GDelta (Y k) := fun k => (y_seq (k + 1)).1 k
  have hy_lim_eq : ∀ n k, k < n → (y_seq n).1 k = y_lim k := by
    intro n k hk
    exact h_agree_le (n := k + 1) (m := n) k (Nat.lt_succ_self k) hk
  have hy_lim_mem : y_lim ∈ ⋃ i, U i := hU_cov (Set.mem_univ y_lim)
  obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hy_lim_mem
  obtain ⟨B, hyB, hBsub⟩ := exists_basicBox_subset_open (hU_open i) hyi
  let N : ℕ := B.support.sup id + 1
  have hN_gt : ∀ k ∈ B.support, k < N := by
    intro k hk
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  have hCyl_sub : Cyl N (y_seq N).1 ⊆ B.toSet := by
    intro z hz k
    by_cases hk : k ∈ B.support
    · have hkN : k < N := hN_gt k hk
      have hzk : z k = y_lim k := by rw [hz k hkN, hy_lim_eq N k hkN]
      rw [hzk]
      exact hyB k
    · rw [B.eq_univ_of_not_mem k hk]
      trivial
  exact (y_seq N).2 ⟨{⟨B, ⟨i, hBsub⟩⟩}, Set.countable_singleton _, by
    intro z hz
    exact Set.mem_iUnion₂.mpr ⟨⟨B, ⟨i, hBsub⟩⟩, rfl, hCyl_sub hz⟩⟩

end ProductOfLindelofPSpaces

section OrdinalGDeltaLindelof

lemma isLindelof_gDelta_of_isLindelof_ordinal
    (S : Set Ordinal.{0}) (θ : Ordinal.{0})
    (hS_bound : S ⊆ Set.Iio θ) (hS_lin : IsLindelof S) :
    IsLindelof (Set.univ : Set (GDelta ↥S)) := by
  rw [isLindelof_iff_countable_subcover]
  intro ι U hU_open hU_cov
  let P (β : Ordinal.{0}) : Prop :=
    ∃ I : Set ι, I.Countable ∧ ∀ x : GDelta ↥S, x.val.1 ≤ β → ∃ i ∈ I, x ∈ U i
  have hP_all : ∀ β : Ordinal.{0}, P β := by
    intro β
    induction β using Ordinal.lt_wf.induction with
    | h β hβ_min =>
    by_cases hβ0 : β = 0
    · by_cases h0S : (0 : Ordinal.{0}) ∈ S
      · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hU_cov (Set.mem_univ ⟨⟨0, h0S⟩⟩))
        refine ⟨{i₀}, Set.countable_singleton _, ?_⟩
        intro x hx
        have hx0 : x = ⟨⟨0, h0S⟩⟩ := congrArg GDelta.mk (Subtype.ext (by
          have : x.val.1 ≤ 0 := hβ0 ▸ hx
          exact nonpos_iff_eq_zero.mp this))
        exact ⟨i₀, rfl, hx0 ▸ hi₀⟩
      · refine ⟨∅, Set.countable_empty, ?_⟩
        intro x hx
        have hx0 : x.val.1 = 0 := nonpos_iff_eq_zero.mp (hβ0 ▸ hx)
        exact False.elim (h0S (hx0 ▸ x.val.2))
    · by_cases h_succ : ∃ γ : Ordinal.{0}, β = Order.succ γ
      · obtain ⟨γ, rfl⟩ := h_succ
        have hγ_lt : γ < Order.succ γ := Order.lt_succ γ
        obtain ⟨I, hI_cnt, hI_cov⟩ := hβ_min γ hγ_lt
        by_cases hβS : Order.succ γ ∈ S
        · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hU_cov (Set.mem_univ ⟨⟨Order.succ γ, hβS⟩⟩))
          refine ⟨insert i₀ I, hI_cnt.insert i₀, ?_⟩
          intro x hx
          rcases Order.le_succ_iff_eq_or_le.mp hx with hx_eq | hx_le
          · have hx_sub : x = ⟨⟨Order.succ γ, hβS⟩⟩ := congrArg GDelta.mk (Subtype.ext hx_eq)
            exact ⟨i₀, Set.mem_insert _ _, hx_sub ▸ hi₀⟩
          · obtain ⟨i, hiI, hxi⟩ := hI_cov x hx_le
            exact ⟨i, Set.mem_insert_of_mem _ hiI, hxi⟩
        · refine ⟨I, hI_cnt, ?_⟩
          intro x hx
          rcases Order.le_succ_iff_eq_or_le.mp hx with hx_eq | hx_le
          · exact False.elim (hβS (hx_eq ▸ x.val.2))
          · exact hI_cov x hx_le
      · -- β is a limit ordinal
        have h_succ_lt : ∀ α < β, Order.succ α < β := by
          intro α hα
          have h_le : Order.succ α ≤ β := Order.succ_le_of_lt hα
          rcases h_le.lt_or_eq with hlt | heq
          · exact hlt
          · exact False.elim (h_succ ⟨α, heq.symm⟩)
        by_cases h_cof : ∃ f : ℕ → Ordinal.{0}, (∀ k, f k < β) ∧ (∀ α < β, ∃ k, α ≤ f k)
        · obtain ⟨f, hf_lt, hf_cof⟩ := h_cof
          choose I_seq hI_cnt hI_cov using fun k => hβ_min (f k) (hf_lt k)
          by_cases hβS : β ∈ S
          · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hU_cov (Set.mem_univ ⟨⟨β, hβS⟩⟩))
            refine ⟨insert i₀ (⋃ k, I_seq k), (Set.countable_iUnion hI_cnt).insert i₀, ?_⟩
            intro x hx
            rcases hx.lt_or_eq with hx_lt | hx_eq
            · obtain ⟨k, hk⟩ := hf_cof x.val.1 hx_lt
              obtain ⟨i, hi, hxi⟩ := hI_cov k x hk
              exact ⟨i, Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, hi⟩), hxi⟩
            · have hx_sub : x = ⟨⟨β, hβS⟩⟩ := congrArg GDelta.mk (Subtype.ext hx_eq)
              exact ⟨i₀, Set.mem_insert _ _, hx_sub ▸ hi₀⟩
          · refine ⟨⋃ k, I_seq k, Set.countable_iUnion hI_cnt, ?_⟩
            intro x hx
            rcases hx.lt_or_eq with hx_lt | hx_eq
            · obtain ⟨k, hk⟩ := hf_cof x.val.1 hx_lt
              obtain ⟨i, hi, hxi⟩ := hI_cov k x hk
              exact ⟨i, Set.mem_iUnion.mpr ⟨k, hi⟩, hxi⟩
            · exact False.elim (hβS (hx_eq ▸ x.val.2))
        · have h_ub : ∀ f : ℕ → Ordinal.{0}, (∀ k, f k < β) → ∃ γ < β, ∀ k, f k < γ := by
            intro f hf
            have hnot : ¬ (∀ α < β, ∃ k, α ≤ f k) := fun hc => h_cof ⟨f, hf, hc⟩
            push Not at hnot
            exact hnot
          by_cases h_bdd : ∃ γ < β, ∀ x ∈ S, x < β → x ≤ γ
          · obtain ⟨γ, hγ_lt, hγ_bdd⟩ := h_bdd
            obtain ⟨I, hI_cnt, hI_cov⟩ := hβ_min γ hγ_lt
            by_cases hβS : β ∈ S
            · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hU_cov (Set.mem_univ ⟨⟨β, hβS⟩⟩))
              refine ⟨insert i₀ I, hI_cnt.insert i₀, ?_⟩
              intro x hx
              rcases hx.lt_or_eq with hx_lt | hx_eq
              · obtain ⟨i, hi, hxi⟩ := hI_cov x (hγ_bdd x.val.1 x.val.2 hx_lt)
                exact ⟨i, Set.mem_insert_of_mem _ hi, hxi⟩
              · have hx_sub : x = ⟨⟨β, hβS⟩⟩ := congrArg GDelta.mk (Subtype.ext hx_eq)
                exact ⟨i₀, Set.mem_insert _ _, hx_sub ▸ hi₀⟩
            · refine ⟨I, hI_cnt, ?_⟩
              intro x hx
              rcases hx.lt_or_eq with hx_lt | hx_eq
              · exact hI_cov x (hγ_bdd x.val.1 x.val.2 hx_lt)
              · exact False.elim (hβS (hx_eq ▸ x.val.2))
          · have h_unbdd : ∀ γ < β, ∃ x ∈ S, γ < x ∧ x < β := by
              intro γ hγ
              have hnot : ¬ (∀ x ∈ S, x < β → x ≤ γ) := fun hb => h_bdd ⟨γ, hγ, hb⟩
              push Not at hnot
              obtain ⟨x, hxS, hxβ, hγx⟩ := hnot
              exact ⟨x, hxS, hγx, hxβ⟩
            have hβS : β ∈ S := by
              by_contra hβ_not
              let O : Option (Set.Iio β) → Set Ordinal.{0}
                | none => Set.Ioi β
                | some α => Set.Iio α.1
              have hO_open : ∀ j, IsOpen (O j) := by
                intro j
                cases j with
                | none => exact isOpen_Ioi
                | some α => exact isOpen_Iio
              have hO_cov : S ⊆ ⋃ j, O j := by
                intro x hxS
                have hx_ne : x ≠ β := fun h => hβ_not (h ▸ hxS)
                rcases lt_or_gt_of_ne hx_ne with hx_lt | hx_gt
                · refine Set.mem_iUnion.mpr ⟨some ⟨Order.succ x, h_succ_lt x hx_lt⟩, ?_⟩
                  exact Order.lt_succ x
                · exact Set.mem_iUnion.mpr ⟨none, hx_gt⟩
              obtain ⟨J, hJ_cnt, hJ_cov⟩ :=
                (isLindelof_iff_countable_subcover).mp hS_lin O hO_open hO_cov
              let J_some : Set (Set.Iio β) := {α | some α ∈ J}
              have hJ_some_cnt : J_some.Countable := by
                have h_inj : Function.Injective (some : Set.Iio β → Option (Set.Iio β)) :=
                  Option.some_injective _
                exact hJ_cnt.preimage h_inj
              rcases Set.eq_empty_or_nonempty J_some with h_emp | h_ne
              · obtain ⟨x, hxS, _, hx_lt⟩ := h_unbdd 0 (pos_iff_ne_zero.mpr hβ0)
                obtain ⟨j, hjJ, hxj⟩ := Set.mem_iUnion₂.mp (hJ_cov hxS)
                cases j with
                | none => exact absurd hxj (not_lt.mpr hx_lt.le)
                | some α =>
                  have : α ∈ J_some := hjJ
                  rw [h_emp] at this
                  exact this
              · obtain ⟨e, he_surj⟩ := hJ_some_cnt.exists_surjective h_ne
                obtain ⟨γ, hγ_lt, hγ_gt⟩ :=
                  h_ub (fun k => (e k).1.1) (fun k => (e k).1.2)
                obtain ⟨x, hxS, hγx, hxβ⟩ := h_unbdd γ hγ_lt
                obtain ⟨j, hjJ, hxj⟩ := Set.mem_iUnion₂.mp (hJ_cov hxS)
                cases j with
                | none => exact absurd hxj (not_lt.mpr hxβ.le)
                | some α =>
                  obtain ⟨k, hk⟩ := he_surj ⟨α, hjJ⟩
                  have hα_lt_γ : α.1 < γ := by
                    have := hγ_gt k
                    simpa [hk] using this
                  exact absurd (hα_lt_γ.trans hγx) (not_lt.mpr (le_of_lt hxj))
            -- Now β ∈ S!
            obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hU_cov (Set.mem_univ ⟨⟨β, hβS⟩⟩))
            obtain ⟨V, hV_open, hβV, hVsub⟩ := hU_open i₀ ⟨⟨β, hβS⟩⟩ hi₀
            have h_loc : ∀ k : ℕ, ∃ γ_k < β, ∀ x : ↥S, γ_k < x.1 → x.1 ≤ β → x ∈ V k := by
              intro k
              have hk_open := hV_open k
              rw [isOpen_induced_iff] at hk_open
              obtain ⟨W, hW_open, hW_eq⟩ := hk_open
              have hβW : β ∈ W := by
                have hmem : (⟨β, hβS⟩ : ↥S) ∈ V k := hβV k
                rw [← hW_eq] at hmem
                exact hmem
              have hW_nhds : W ∈ nhds β := hW_open.mem_nhds hβW
              have hl : ∃ l, l < β := ⟨0, pos_iff_ne_zero.mpr hβ0⟩
              have hu : ∃ u, β < u := exists_gt β
              obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ :=
                (mem_nhds_iff_exists_Ioo_subset' hl hu).mp hW_nhds
              refine ⟨a, ha, ?_⟩
              intro x hax hxβ
              rw [← hW_eq]
              exact hab ⟨hax, lt_of_le_of_lt hxβ hb⟩
            choose γ_seq hγ_lt hγ_cov using h_loc
            obtain ⟨γ, hγ_lt_β, hγ_gt⟩ := h_ub γ_seq hγ_lt
            obtain ⟨I, hI_cnt, hI_cov⟩ := hβ_min γ hγ_lt_β
            refine ⟨insert i₀ I, hI_cnt.insert i₀, ?_⟩
            intro x hx
            by_cases hx_le : x.val.1 ≤ γ
            · obtain ⟨i, hiI, hxi⟩ := hI_cov x hx_le
              exact ⟨i, Set.mem_insert_of_mem _ hiI, hxi⟩
            · have hγx : γ < x.val.1 := lt_of_not_ge hx_le
              refine ⟨i₀, Set.mem_insert _ _, hVsub x fun k => ?_⟩
              exact hγ_cov k x.val ((hγ_gt k).trans hγx) hx
  obtain ⟨I, hI_cnt, hI_cov⟩ := hP_all θ
  refine ⟨I, hI_cnt, ?_⟩
  intro x _
  obtain ⟨i, hi, hxi⟩ := hI_cov x (le_of_lt (hS_bound x.val.2))
  exact Set.mem_iUnion₂.mpr ⟨i, hi, hxi⟩

end OrdinalGDeltaLindelof

theorem main_proof :
    ∀ X : ℕ → Set Ordinal.{0},
      (∀ n : ℕ, X n ⊆ Set.Iio (Ordinal.omega (n : Ordinal.{0}))) →
      (∀ n : ℕ, IsLindelof (X n)) →
      IsLindelof (Set.pi Set.univ X) := by
  intro X hX_bound hX_lin
  have hLin_gDelta : ∀ n : ℕ, IsLindelof (Set.univ : Set (GDelta ↥(X n))) := fun n =>
    isLindelof_gDelta_of_isLindelof_ordinal (X n) (Ordinal.omega (n : Ordinal.{0}))
      (hX_bound n) (hX_lin n)
  have hProd_gDelta : IsLindelof (Set.univ : Set (∀ n, GDelta ↥(X n))) :=
    isLindelof_univ_pi_gDelta (fun n => ↥(X n)) hLin_gDelta
  let f : (∀ n, GDelta ↥(X n)) → (∀ n, Ordinal.{0}) := fun g n => (g n).val.1
  have hf_cont : Continuous f := by
    refine continuous_pi fun n => continuous_subtype_val.comp ?_
    exact (continuous_gDelta_val ↥(X n)).comp (continuous_apply (A := fun n => GDelta ↥(X n)) n)
  have hf_img : f '' Set.univ = Set.pi Set.univ X := by
    ext z
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_pi]
    constructor
    · rintro ⟨g, rfl⟩ n _; exact (g n).val.2
    · intro hz
      exact ⟨fun n => ⟨⟨z n, hz n trivial⟩⟩, rfl⟩
  rw [← hf_img]
  exact hProd_gDelta.image hf_cont

end OMA.S_mo_333080_Proof

theorem OMA.solution : type_of% @OMA.S_mo_333080.main :=
  OMA.S_mo_333080_Proof.main_proof
