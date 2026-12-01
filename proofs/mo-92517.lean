import OMAStatements.S_mo_92517

namespace OMA.Mo92517

section Construction

variable {V : Type} (H : SimpleGraph V)

private abbrev Edge (H : SimpleGraph V) := {p : V × V // H.Adj p.1 p.2}

private abbrev Space (H : SimpleGraph V) : Type := V ⊕ (Edge H × ℕ)

private def isOpenPred (S : Set (Space H)) : Prop :=
  ∀ v : V, Sum.inl v ∈ S →
    ∃ N : ℕ, ∀ (e : Edge H) (n : ℕ), N ≤ n → (e.1.1 = v ∨ e.1.2 = v) → Sum.inr (e, n) ∈ S

private def starSet (u : V) : Set (Space H) :=
  {x | x = Sum.inl u ∨ ∃ e n, x = Sum.inr (e, n) ∧ (e.1.1 = u ∨ e.1.2 = u)}

private lemma isOpen_starSet (u : V) : isOpenPred H (starSet H u) := by
  intro v hv
  rcases hv with hvu | ⟨e, n, hne, _⟩
  · cases hvu
    exact ⟨0, fun e n _ he => Or.inr ⟨e, n, rfl, he⟩⟩
  · cases hne

private lemma disjoint_starSet {u v : V} (hne : u ≠ v) (hnadj : ¬ H.Adj u v) :
    Disjoint (starSet H u) (starSet H v) := by
  rw [Set.disjoint_left]
  intro x hxu hxv
  rcases hxu with rfl | ⟨e, n, rfl, heu⟩
  · rcases hxv with huv | ⟨_, _, hcon, _⟩
    · exact hne (Sum.inl.inj huv)
    · cases hcon
  · rcases hxv with hcon | ⟨e', n', hEq, hev⟩
    · cases hcon
    · obtain ⟨rfl, rfl⟩ : e = e' ∧ n = n' := by
        simpa using Prod.ext_iff.mp (Sum.inr.inj hEq)
      rcases heu with h1 | h1 <;> rcases hev with h2 | h2
      · exact hne (h1.symm.trans h2)
      · exact hnadj (h1 ▸ h2 ▸ e.2)
      · exact hnadj ((H.adj_comm _ _).mp (h1 ▸ h2 ▸ e.2))
      · exact hne (h1.symm.trans h2)

end Construction

end OMA.Mo92517

theorem OMA.solution : type_of% @OMA.S_mo_92517.main := by
  intro V H
  let instT : TopologicalSpace (OMA.Mo92517.Space H) :=
    { IsOpen := OMA.Mo92517.isOpenPred H
      isOpen_univ := fun _ _ => ⟨0, fun _ _ _ _ => trivial⟩
      isOpen_inter := fun s t hs ht v hst => by
        rcases hs v hst.1 with ⟨Ns, hNs⟩
        rcases ht v hst.2 with ⟨Nt, hNt⟩
        exact ⟨max Ns Nt, fun e n hn he =>
          ⟨hNs e n (le_of_max_le_left hn) he, hNt e n (le_of_max_le_right hn) he⟩⟩
      isOpen_sUnion := fun ℱ hℱ v hv => by
        rcases hv with ⟨t, htℱ, hvt⟩
        rcases hℱ t htℱ v hvt with ⟨N, hN⟩
        exact ⟨N, fun e n hn he => Set.mem_sUnion_of_mem (hN e n hn he) htℱ⟩ }
  refine ⟨OMA.Mo92517.Space H, instT, Sum.inl, Sum.inl_injective, ?_, ?_⟩
  · intro u v
    constructor
    · rintro ⟨hne, hnsep⟩
      by_contra hnadj
      apply hnsep
      exact ⟨OMA.Mo92517.starSet H u, OMA.Mo92517.starSet H v,
        OMA.Mo92517.isOpen_starSet H u, OMA.Mo92517.isOpen_starSet H v,
        Set.singleton_subset_iff.mpr (Or.inl rfl),
        Set.singleton_subset_iff.mpr (Or.inl rfl),
        OMA.Mo92517.disjoint_starSet H (fun h => hne (congrArg Sum.inl h)) hnadj⟩
    · intro huv
      refine ⟨fun h => H.ne_of_adj huv (Sum.inl.inj h), ?_⟩
      rintro ⟨U, V', hU, hV, hu, hv, hdisj⟩
      rcases hU u (hu rfl) with ⟨N₁, hN₁⟩
      rcases hV v (hv rfl) with ⟨N₂, hN₂⟩
      let e : OMA.Mo92517.Edge H := ⟨(u, v), huv⟩
      have h1 : Sum.inr (e, max N₁ N₂) ∈ U :=
        hN₁ e (max N₁ N₂) (le_max_left _ _) (Or.inl rfl)
      have h2 : Sum.inr (e, max N₁ N₂) ∈ V' :=
        hN₂ e (max N₁ N₂) (le_max_right _ _) (Or.inr rfl)
      exact Set.disjoint_left.mp hdisj h1 h2
  · intro x hx y hadj
    cases x with
    | inl v => exact hx ⟨v, rfl⟩
    | inr p =>
      rcases p with ⟨e, n⟩
      apply hadj.2
      refine ⟨{Sum.inr (e, n)}, ({Sum.inr (e, n)} : Set (OMA.Mo92517.Space H))ᶜ, ?_, ?_,
        Set.Subset.rfl, Set.singleton_subset_iff.mpr (fun h => hadj.1 h.symm),
        disjoint_compl_right⟩
      · intro v hv
        cases hv
      · intro v _
        refine ⟨n + 1, fun e' m hm _ hmem => ?_⟩
        have hmn : m = n := by
          simpa using (Prod.ext_iff.mp (Sum.inr.inj hmem)).2
        omega
