import OMAStatements.S_mo_194345

namespace OMA.P_mo_194345

open Finset

private lemma clique2_compl_iff {n : ℕ} (G : SimpleGraph (Fin n)) {e : Finset (Fin n)} (he : e.card = 2) :
    (∀ a ∈ e, ∀ b ∈ e, a ≠ b → (Gᶜ).Adj a b) ↔ ¬ (∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b) := by
  rcases Finset.card_eq_two.mp he with ⟨x, y, hxy, rfl⟩
  have h1 : (∀ a ∈ ({x, y} : Finset (Fin n)), ∀ b ∈ ({x, y} : Finset (Fin n)), a ≠ b → G.Adj a b) ↔ G.Adj x y := by
    constructor
    · intro h
      exact h x (by simp) y (by simp) hxy
    · intro h a ha b hb hab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact h
      · exact G.adj_symm h
      · exact absurd rfl hab
  have h2 : (∀ a ∈ ({x, y} : Finset (Fin n)), ∀ b ∈ ({x, y} : Finset (Fin n)), a ≠ b → (Gᶜ).Adj a b) ↔ ¬ G.Adj x y := by
    constructor
    · intro h
      have h' := h x (by simp) y (by simp) hxy
      rw [SimpleGraph.compl_adj] at h'
      exact h'.2
    · intro h a ha b hb hab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact (SimpleGraph.compl_adj _ _ _).mpr ⟨hab, h⟩
      · exact (SimpleGraph.compl_adj _ _ _).mpr ⟨hab, fun hyx => h (G.adj_symm hyx)⟩
      · exact absurd rfl hab
  rw [h1, h2]

private lemma inner_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    OMA.S_mo_194345.inner G s + OMA.S_mo_194345.inner (Gᶜ) s = s.card.choose 2 := by
  classical
  simp only [OMA.S_mo_194345.inner]
  have hsum := Finset.card_filter_add_card_filter_not (s := s.powersetCard 2)
    (p := fun e => ∀ a ∈ e, ∀ b ∈ e, a ≠ b → G.Adj a b)
  rw [card_powersetCard] at hsum
  rw [← hsum]
  congr 1
  refine Finset.card_bij (fun e _ => e) ?_ (fun _ _ _ _ h => h) ?_
  · intro e he
    simp only [mem_filter, mem_powersetCard] at he ⊢
    exact ⟨he.1, (clique2_compl_iff G he.1.2).mp he.2⟩
  · intro e he
    simp only [mem_filter, mem_powersetCard] at he ⊢
    exact ⟨e, ⟨he.1, (clique2_compl_iff G he.1.2).mpr he.2⟩, rfl⟩

private lemma numEdges_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_mo_194345.numEdges G + OMA.S_mo_194345.numEdges (Gᶜ) = n.choose 2 := by
  simp only [OMA.S_mo_194345.numEdges]
  have h := inner_add_compl G (Finset.univ : Finset (Fin n))
  simpa using h

private lemma oddTriples_add_compl {n : ℕ} (G : SimpleGraph (Fin n)) :
    OMA.S_mo_194345.oddTriples G + OMA.S_mo_194345.oddTriples (Gᶜ) = n.choose 3 := by
  classical
  simp only [OMA.S_mo_194345.oddTriples]
  have hcard : (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun s => Odd (OMA.S_mo_194345.inner (Gᶜ) s))).card =
      (((Finset.univ : Finset (Fin n)).powersetCard 3).filter (fun s => ¬ Odd (OMA.S_mo_194345.inner G s))).card := by
    congr 1
    ext s
    simp only [mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hsu, hsc⟩, ho⟩
      refine ⟨⟨hsu, hsc⟩, ?_⟩
      have hadd := inner_add_compl G s
      rw [hsc] at hadd
      have h3 : Nat.choose 3 2 = 3 := by decide
      rw [h3] at hadd
      intro ho'
      rcases ho with ⟨a, ha⟩
      rcases ho' with ⟨b, hb⟩
      omega
    · rintro ⟨⟨hsu, hsc⟩, hno⟩
      refine ⟨⟨hsu, hsc⟩, ?_⟩
      have hadd := inner_add_compl G s
      rw [hsc] at hadd
      have h3 : Nat.choose 3 2 = 3 := by decide
      rw [h3] at hadd
      rw [Nat.not_odd_iff_even] at hno
      rcases hno with ⟨a, ha⟩
      refine ⟨1 - a, ?_⟩
      omega
  rw [hcard]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n)).powersetCard 3)
    (p := fun s => Odd (OMA.S_mo_194345.inner G s))
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hsum
  convert hsum using 2

end OMA.P_mo_194345

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_194345.main := by
  classical
  intro n e t he ht
  simp only [OMA.S_mo_194345.count]
  refine Finset.card_bij (fun G _ => Gᶜ) ?_ ?_ ?_
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG ⊢
    have hE := OMA.P_mo_194345.numEdges_add_compl G
    have hT := OMA.P_mo_194345.oddTriples_add_compl G
    omega
  · intro G₁ _ G₂ _ h
    have h' := congrArg Compl.compl h
    simpa [compl_compl] using h'
  · intro G' hG'
    refine ⟨G'ᶜ, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hG' ⊢
    have hE := OMA.P_mo_194345.numEdges_add_compl (G'ᶜ)
    have hT := OMA.P_mo_194345.oddTriples_add_compl (G'ᶜ)
    simp only [compl_compl] at hE hT
    omega
