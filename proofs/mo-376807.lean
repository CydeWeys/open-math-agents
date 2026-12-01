import OMAStatements.S_mo_376807

namespace OMA.S_mo_376807.Proof

open OMA.S_mo_376807 FirstOrder Language

universe u v

private def cardEq (m : ℕ) : groupLanguage.Sentence :=
  Sentence.cardGe groupLanguage m ⊓ ∼(Sentence.cardGe groupLanguage (m + 1))

private lemma realize_cardEq {G : Type*} [Group G] [Finite G] (m : ℕ) :
    Sentence.Realize (M := G) (cardEq m) ↔ Nat.card G = m := by
  simp only [cardEq, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_not]
  change (Sentence.Realize (M := G) (Sentence.cardGe groupLanguage m) ∧
      ¬ Sentence.Realize (M := G) (Sentence.cardGe groupLanguage (m + 1))) ↔ Nat.card G = m
  rw [Sentence.realize_cardGe, Sentence.realize_cardGe]
  have hmk : Cardinal.mk G = (Nat.card G : Cardinal) := by
    cases nonempty_fintype G
    simp [Nat.card_eq_fintype_card]
  rw [hmk, Nat.cast_le, Nat.cast_le]
  omega

private lemma surj_iff_quotient {G A : Type*} [Group G] [Group A] :
    (∃ π : G →* A, Function.Surjective π) ↔
      ∃ (K : Subgroup G) (hK : K.Normal),
        letI : K.Normal := hK
        Nonempty ((G ⧸ K) ≃* A) := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨π.ker, inferInstance, ⟨QuotientGroup.quotientKerEquivOfSurjective π hπ⟩⟩
  · rintro ⟨K, hK, ⟨e⟩⟩
    let _ : K.Normal := hK
    refine ⟨e.toMonoidHom.comp (QuotientGroup.mk' K), ?_⟩
    exact e.surjective.comp (QuotientGroup.mk'_surjective K)

private lemma card_dvd_of_quotient {G A : Type*} [Group G] [Group A] [Finite G]
    (K : Subgroup G) [K.Normal] (e : (G ⧸ K) ≃* A) :
    Nat.card A ∣ Nat.card G := by
  have h1 : Nat.card (G ⧸ K) = Nat.card A := Nat.card_congr e.toEquiv
  have h2 : Nat.card K * K.index = Nat.card G := Subgroup.card_mul_index K
  have h3 : K.index = Nat.card (G ⧸ K) := rfl
  rw [h1] at h3
  rw [← h3, ← h2]
  exact dvd_mul_left K.index (Nat.card K)

private noncomputable def buildSentence
    (H : ∀ (n : ℕ), 0 < n →
      ∀ (A : Type u) [Group A] [Finite A], Nat.card A ∣ n →
        ∃ θ : groupLanguage.Sentence,
          ∀ (G : Type v) [Group G] [Finite G], Nat.card G = n →
            (Sentence.Realize (M := G) θ ↔
              ∃ (K : Subgroup G) (hK : K.Normal),
                letI : K.Normal := hK
                Nonempty ((G ⧸ K) ≃* A)))
    (A : Type u) [Group A] [Finite A] : ℕ → groupLanguage.Sentence
  | 0 => ⊥
  | m + 1 =>
    let rest := buildSentence H A m
    if h : Nat.card A ∣ m + 1 then
      (cardEq (m + 1) ⊓ Classical.choose (H (m + 1) (Nat.succ_pos m) A h)) ⊔ rest
    else
      rest

private lemma realize_buildSentence
    (H : ∀ (n : ℕ), 0 < n →
      ∀ (A : Type u) [Group A] [Finite A], Nat.card A ∣ n →
        ∃ θ : groupLanguage.Sentence,
          ∀ (G : Type v) [Group G] [Finite G], Nat.card G = n →
            (Sentence.Realize (M := G) θ ↔
              ∃ (K : Subgroup G) (hK : K.Normal),
                letI : K.Normal := hK
                Nonempty ((G ⧸ K) ≃* A)))
    (A : Type u) [Group A] [Finite A] (k : ℕ)
    (G : Type v) [Group G] [Finite G] :
    Sentence.Realize (M := G) (buildSentence H A k) ↔
      0 < Nat.card G ∧ Nat.card G ≤ k ∧
        ∃ (K : Subgroup G) (hK : K.Normal),
          letI : K.Normal := hK
          Nonempty ((G ⧸ K) ≃* A) := by
  induction k with
  | zero =>
    simp only [buildSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_bot]
    constructor
    · intro hf; exact False.elim hf
    · rintro ⟨hpos, hle, _⟩; omega
  | succ m ih =>
    unfold buildSentence
    split_ifs with hdvd
    · have hspec := Classical.choose_spec (H (m + 1) (Nat.succ_pos m) A hdvd)
      simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_sup,
        BoundedFormula.realize_inf]
      change (Sentence.Realize (M := G) (cardEq (m + 1)) ∧
          Sentence.Realize (M := G) (Classical.choose (H (m + 1) (Nat.succ_pos m) A hdvd))) ∨
          Sentence.Realize (M := G) (buildSentence H A m) ↔ _
      rw [realize_cardEq, ih]
      constructor
      · rintro (⟨hcard, hθ⟩ | ⟨hpos, hle, hq⟩)
        · rw [hspec G hcard] at hθ
          exact ⟨by omega, by omega, hθ⟩
        · exact ⟨hpos, by omega, hq⟩
      · rintro ⟨hpos, hle, hq⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · right; exact ⟨hpos, Nat.lt_succ_iff.mp hlt, hq⟩
        · left
          refine ⟨heq, ?_⟩
          rw [hspec G heq]
          exact hq
    · rw [ih]
      constructor
      · rintro ⟨hpos, hle, hq⟩
        exact ⟨hpos, by omega, hq⟩
      · rintro ⟨hpos, hle, hq⟩
        rcases Nat.lt_or_eq_of_le hle with hlt | heq
        · exact ⟨hpos, Nat.lt_succ_iff.mp hlt, hq⟩
        · exfalso
          rcases hq with ⟨K, hK, ⟨e⟩⟩
          have hA_dvd : Nat.card A ∣ Nat.card G :=
            @card_dvd_of_quotient _ _ _ _ _ K hK e
          rw [heq] at hA_dvd
          exact hdvd hA_dvd

end OMA.S_mo_376807.Proof

theorem OMA.solution : type_of% @OMA.S_mo_376807.main := by
  intro H n _ A _ _ _
  refine ⟨OMA.S_mo_376807.Proof.buildSentence H A n, ?_⟩
  intro G _ _ hGn
  rw [OMA.S_mo_376807.Proof.realize_buildSentence H A n G,
    OMA.S_mo_376807.Proof.surj_iff_quotient]
  have hGpos : 0 < Nat.card G := Nat.card_pos
  exact ⟨fun ⟨_, _, hq⟩ => hq, fun hq => ⟨hGpos, hGn, hq⟩⟩
