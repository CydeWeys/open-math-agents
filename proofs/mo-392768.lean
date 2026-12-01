import OMAStatements.S_mo_392768

namespace OMA.S_mo_392768.Sol

open OMA.S_mo_392768

section Helpers

open Classical

/-- Graph of a permutation `σ : Equiv.Perm (Fin n)` as a finset of `Fin n × Fin n`. -/
def permGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i => (i, σ i))

lemma card_permGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) : (permGraph σ).card = n := by
  rw [permGraph, Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1), Finset.card_fin]

/-- Permanent of a subset `S ⊆ Fin n × Fin n`. -/
def permSet {n : ℕ} (S : Finset (Fin n × Fin n)) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permGraph σ ⊆ S)).card

/-- Equivalence between `Bool`-valued matrices and subsets of `Fin n × Fin n`. -/
def matToSet {n : ℕ} (M : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e => M e.1 e.2 = true)

def setToMat {n : ℕ} (S : Finset (Fin n × Fin n)) : Fin n → Fin n → Bool :=
  fun i j => decide ((i, j) ∈ S)

lemma matToSet_equiv {n : ℕ} : Function.Bijective (@matToSet n) := by
  refine ⟨fun M₁ M₂ h => ?_, fun S => ⟨setToMat S, ?_⟩⟩
  · ext i j
    have : (i, j) ∈ matToSet M₁ ↔ (i, j) ∈ matToSet M₂ := by rw [h]
    simpa [matToSet] using this
  · ext ⟨i, j⟩
    simp [matToSet, setToMat]

lemma perm_eq_permSet {n : ℕ} (M : Fin n → Fin n → Bool) :
    perm n M = permSet (matToSet M) := by
  unfold perm permSet
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod : (∏ i, if M i (σ i) = true then 1 else 0) =
      if ∀ i, M i (σ i) = true then 1 else 0 := by
    by_cases h : ∀ i, M i (σ i) = true
    · simp [h]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [hprod]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso; apply h₂; intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    simpa [matToSet] using h₁ i
  · exfalso; apply h₁; intro i
    have : (i, σ i) ∈ matToSet M := h₂ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simpa [matToSet] using this
  · rfl

lemma card_powersetCard_superset {α : Type*} [DecidableEq α] [Fintype α]
    {A : Finset α} {k : ℕ} (hAk : A.card ≤ k) :
    ((Finset.powersetCard k (Finset.univ : Finset α)).filter (fun S => A ⊆ S)).card =
      (Fintype.card α - A.card).choose (k - A.card) := by
  have hcard : (Finset.univ \ A : Finset α).card = Fintype.card α - A.card := by
    rw [Finset.card_sdiff]
    simp [Finset.inter_univ]
  rw [← hcard, ← Finset.card_powersetCard (k - A.card) (Finset.univ \ A)]
  refine Finset.card_bij (fun S _ => S \ A) (fun S hS => ?_) (fun S₁ h₁ S₂ h₂ h => ?_) (fun T hT => ?_)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    simp only [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S) le_rfl, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.2, hS.1]
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at h₁ h₂
    rw [← Finset.sdiff_union_of_subset h₁.2, ← Finset.sdiff_union_of_subset h₂.2, h]
  · simp only [Finset.mem_powersetCard, Finset.subset_sdiff] at hT
    refine ⟨T ∪ A, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hT.1.2, hT.2, Nat.sub_add_cancel hAk]
    · exact Finset.union_sdiff_cancel_right hT.1.2

lemma sum_powersetCard_permSet {n k : ℕ} (hnk : n ≤ k) :
    ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)), permSet S =
      n.factorial * (n * n - n).choose (k - n) := by
  simp only [permSet, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hcard : ∀ σ : Equiv.Perm (Fin n),
      (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
        if permGraph σ ⊆ S then 1 else 0) = (n * n - n).choose (k - n) := by
    intro σ
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    have h := card_powersetCard_superset (α := Fin n × Fin n) (A := permGraph σ) (k := k)
      (by rw [card_permGraph]; exact hnk)
    rw [Fintype.card_prod, Fintype.card_fin, card_permGraph] at h
    exact h
  simp_rw [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    smul_eq_mul]

lemma card_perm_agree_eq {n r : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
      (permGraph σ ∩ permGraph τ).card = r)).card ≤
      n.choose r * (n - r).factorial := by
  let S := Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
    (permGraph σ ∩ permGraph τ).card = r)
  let T := Finset.powersetCard r (Finset.univ : Finset (Fin n))
  have hmap : ∀ τ ∈ S, (Finset.univ.filter (fun i : Fin n => τ i = σ i)) ∈ T := by
    intro τ hτ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    simp only [T, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    rw [← hτ]
    refine Finset.card_bij (fun i _ => (i, σ i)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_inter, permGraph, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨i, rfl⟩, ⟨i, by rw [hi]⟩⟩
    · intro i _ j _ hij
      exact (Prod.mk.inj hij).1
    · intro e he
      simp only [Finset.mem_inter, permGraph, Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := he
      have hij : (i, σ i) = (j, τ j) := hi.trans hj.symm
      have h1 : i = j := (Prod.mk.inj hij).1
      have h2 : σ i = τ j := (Prod.mk.inj hij).2
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
      have h2' : σ i = τ i := by rw [← h1] at h2; exact h2
      exact h2'.symm
  have hfiber : ∀ I ∈ T, (S.filter (fun τ => Finset.univ.filter (fun i => τ i = σ i) = I)).card ≤
      (n - r).factorial := by
    intro I hI
    simp only [T, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hI
    have hcardIc : Fintype.card {i : Fin n // i ∉ I} = n - r := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hI]
    rw [← hcardIc, ← Fintype.card_perm, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun τ : ↥(S.filter (fun τ => Finset.univ.filter (fun i => τ i = σ i) = I)) =>
        Equiv.Perm.subtypePerm (σ⁻¹ * τ.1) (fun x => by
          have hτ := (Finset.mem_filter.mp τ.2).2
          have hfix : ∀ j ∈ I, (σ⁻¹ * τ.1) j = j := by
            intro j hj
            have hjeq : τ.1 j = σ j := by
              have : j ∈ Finset.univ.filter (fun i => τ.1 i = σ i) := hτ.symm ▸ hj
              exact (Finset.mem_filter.mp this).2
            simp [Equiv.Perm.mul_apply, hjeq]
          constructor
          · intro hmem hx
            have h1 := hfix x hx
            rw [h1] at hmem
            exact hmem hx
          · intro hx hmem
            have h1 := hfix ((σ⁻¹ * τ.1) x) hmem
            exact hx ((σ⁻¹ * τ.1).injective h1 ▸ hmem))) ?_
    · intro τ₁ τ₂ h
      ext i
      by_cases hi : i ∈ I
      · have h1 := (Finset.mem_filter.mp τ₁.2).2
        have h2 := (Finset.mem_filter.mp τ₂.2).2
        have e1 : τ₁.1 i = σ i := by
          have : i ∈ Finset.univ.filter (fun j => τ₁.1 j = σ j) := h1.symm ▸ hi
          exact (Finset.mem_filter.mp this).2
        have e2 : τ₂.1 i = σ i := by
          have : i ∈ Finset.univ.filter (fun j => τ₂.1 j = σ j) := h2.symm ▸ hi
          exact (Finset.mem_filter.mp this).2
        exact congrArg Fin.val (e1.trans e2.symm)
      · have := congrArg (fun f => (f ⟨i, hi⟩).1) h
        simp only [Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply] at this
        have h' : σ⁻¹ (τ₁.1 i) = σ⁻¹ (τ₂.1 i) := this
        exact congrArg Fin.val (σ⁻¹.injective h')
  calc S.card
      = ∑ I ∈ T, (S.filter (fun τ => Finset.univ.filter (fun i => τ i = σ i) = I)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext τ; simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun h => ⟨_, hmap τ h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
          · intro I₁ _ I₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro τ h1 h2
            simp only [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
    _ ≤ ∑ _I ∈ T, (n - r).factorial := Finset.sum_le_sum hfiber
    _ = n.choose r * (n - r).factorial := by
          simp [T, Finset.card_powersetCard, Fintype.card_fin]

lemma card_permGraph_union {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (permGraph σ ∪ permGraph τ).card = 2 * n - (permGraph σ ∩ permGraph τ).card := by
  have h := Finset.card_union_add_card_inter (permGraph σ) (permGraph τ)
  rw [card_permGraph, card_permGraph] at h
  omega

lemma sum_powersetCard_permSet_sq {n k : ℕ} (h2nk : 2 * n ≤ k) :
    ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)), (permSet S) ^ 2 ≤
      n.factorial * ∑ r ∈ Finset.range (n + 1),
        (n.choose r * (n - r).factorial) * (n * n - (2 * n - r)).choose (k - (2 * n - r)) := by
  have hsq : ∀ S : Finset (Fin n × Fin n),
      (permSet S) ^ 2 = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        if permGraph σ ∪ permGraph τ ⊆ S then 1 else 0 := by
    intro S
    rw [sq, permSet, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Finset.union_subset_iff]
    split_ifs <;> simp_all
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hswap : ∀ σ : Equiv.Perm (Fin n),
      (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
        ∑ τ : Equiv.Perm (Fin n), if permGraph σ ∪ permGraph τ ⊆ S then 1 else 0) =
      ∑ τ : Equiv.Perm (Fin n), (n * n - (2 * n - (permGraph σ ∩ permGraph τ).card)).choose
        (k - (2 * n - (permGraph σ ∩ permGraph τ).card)) := by
    intro σ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have h := card_powersetCard_superset (α := Fin n × Fin n) (A := permGraph σ ∪ permGraph τ)
      (k := k) (by rw [card_permGraph_union]; omega)
    rw [Fintype.card_prod, Fintype.card_fin, card_permGraph_union] at h
    exact h
  simp_rw [hswap]
  have hgroup : ∀ σ : Equiv.Perm (Fin n),
      (∑ τ : Equiv.Perm (Fin n), (n * n - (2 * n - (permGraph σ ∩ permGraph τ).card)).choose
        (k - (2 * n - (permGraph σ ∩ permGraph τ).card))) ≤
      ∑ r ∈ Finset.range (n + 1), (n.choose r * (n - r).factorial) *
        (n * n - (2 * n - r)).choose (k - (2 * n - r)) := by
    intro σ
    have hr_le : ∀ τ : Equiv.Perm (Fin n), (permGraph σ ∩ permGraph τ).card ∈ Finset.range (n + 1) := by
      intro τ
      rw [Finset.mem_range, Nat.lt_succ_iff]
      calc (permGraph σ ∩ permGraph τ).card ≤ (permGraph σ).card := Finset.card_le_card Finset.inter_subset_left
        _ = n := card_permGraph σ
    rw [← Finset.sum_fiberwise_of_maps_to (fun τ _ => hr_le τ)]
    refine Finset.sum_le_sum fun r _ => ?_
    calc ∑ τ ∈ Finset.univ.filter (fun τ => (permGraph σ ∩ permGraph τ).card = r),
            (n * n - (2 * n - (permGraph σ ∩ permGraph τ).card)).choose
              (k - (2 * n - (permGraph σ ∩ permGraph τ).card))
        = ∑ _τ ∈ Finset.univ.filter (fun τ => (permGraph σ ∩ permGraph τ).card = r),
            (n * n - (2 * n - r)).choose (k - (2 * n - r)) := by
              refine Finset.sum_congr rfl fun τ hτ => ?_
              rw [(Finset.mem_filter.mp hτ).2]
      _ = (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
              (permGraph σ ∩ permGraph τ).card = r)).card *
            (n * n - (2 * n - r)).choose (k - (2 * n - r)) := by
              rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n.choose r * (n - r).factorial) *
            (n * n - (2 * n - r)).choose (k - (2 * n - r)) :=
              Nat.mul_le_mul_right _ (card_perm_agree_eq σ)
  calc ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          (n * n - (2 * n - (permGraph σ ∩ permGraph τ).card)).choose
            (k - (2 * n - (permGraph σ ∩ permGraph τ).card))
      ≤ ∑ _σ : Equiv.Perm (Fin n), ∑ r ∈ Finset.range (n + 1),
          (n.choose r * (n - r).factorial) * (n * n - (2 * n - r)).choose (k - (2 * n - r)) :=
          Finset.sum_le_sum fun σ _ => hgroup σ
    _ = n.factorial * ∑ r ∈ Finset.range (n + 1),
          (n.choose r * (n - r).factorial) * (n * n - (2 * n - r)).choose (k - (2 * n - r)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

lemma permSet_insert_sub {n : ℕ} {S : Finset (Fin n × Fin n)} {e : Fin n × Fin n} (he : e ∉ S) :
    permSet (insert e S) - permSet S =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => e ∈ permGraph σ ∧ permGraph σ \ {e} ⊆ S)).card := by
  unfold permSet
  have hsub : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permGraph σ ⊆ S) ⊆
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permGraph σ ⊆ insert e S) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hσ.trans (Finset.subset_insert _ _)
  have hinter : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permGraph σ ⊆ S) ∩
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permGraph σ ⊆ insert e S) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => permGraph σ ⊆ S) :=
    Finset.inter_eq_left.mpr hsub
  conv_lhs => rhs; rw [← hinter]
  rw [← Finset.card_sdiff]
  congr 1
  ext σ
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    have heσ : e ∈ permGraph σ := by
      by_contra hne
      apply h2
      intro x hx
      rcases Finset.mem_insert.mp (h1 hx) with rfl | hxS
      · exact (hne hx).elim
      · exact hxS
    refine ⟨heσ, fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_insert.mp (h1 hx1) with rfl | hxS
    · exact (hx2 (Finset.mem_singleton_self _)).elim
    · exact hxS
  · rintro ⟨heσ, hsub'⟩
    refine ⟨fun x hx => ?_, fun hS => he (hS heσ)⟩
    by_cases hxe : x = e
    · subst hxe; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hsub' (Finset.mem_sdiff.mpr ⟨hx, by simpa⟩))

lemma card_powersetCard_superset_avoid {α : Type*} [DecidableEq α] [Fintype α]
    {U : Finset α} {e : α} {k : ℕ} (heU : e ∉ U) (hUk : U.card ≤ k) :
    ((Finset.powersetCard k (Finset.univ : Finset α)).filter (fun S => e ∉ S ∧ U ⊆ S)).card =
      (Fintype.card α - U.card - 1).choose (k - U.card) := by
  have hcard : (Finset.univ \ insert e U : Finset α).card = Fintype.card α - U.card - 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_insert_of_notMem heU, Finset.card_univ]
    omega
  rw [← hcard, ← Finset.card_powersetCard (k - U.card) (Finset.univ \ insert e U)]
  refine Finset.card_bij (fun S _ => S \ U) (fun S hS => ?_) (fun S₁ h₁ S₂ h₂ h => ?_) (fun T hT => ?_)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
    simp only [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hxS, hxU⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hxeU
      rcases Finset.mem_insert.mp hxeU with rfl | hxu
      · exact hS.2.1 hxS
      · exact hxU hxu
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.2.2, hS.1]
  · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at h₁ h₂
    rw [← Finset.sdiff_union_of_subset h₁.2.2, ← Finset.sdiff_union_of_subset h₂.2.2, h]
  · simp only [Finset.mem_powersetCard, Finset.subset_sdiff] at hT
    refine ⟨T ∪ U, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hdisj : Disjoint T U := Finset.disjoint_of_subset_right (Finset.subset_insert e U) hT.1.2
      refine ⟨?_, ?_, Finset.subset_union_right⟩
      · rw [Finset.card_union_of_disjoint hdisj, hT.2, Nat.sub_add_cancel hUk]
      · intro heTU
        rcases Finset.mem_union.mp heTU with heT | heU'
        · exact Finset.disjoint_left.mp hT.1.2 heT (Finset.mem_insert_self _ _)
        · exact heU heU'
    · have hdisj : Disjoint T U := Finset.disjoint_of_subset_right (Finset.subset_insert e U) hT.1.2
      exact Finset.union_sdiff_cancel_right hdisj

lemma sum_minor_sq_le {n k : ℕ} (h2nk : 2 * n ≤ k) :
    ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
      ∑ e ∈ Finset.univ \ S, (permSet (insert e S) - permSet S) ^ 2 ≤
      n.factorial * ∑ r ∈ Finset.Icc 1 n,
        r * (n.choose r * (n - r).factorial) * (n * n - (2 * n - r)).choose (k - (2 * n - r - 1)) := by
  have hterm : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
      ∑ e ∈ Finset.univ \ S, (permSet (insert e S) - permSet S) ^ 2 =
      ∑ e ∈ Finset.univ \ S, ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        if e ∈ permGraph σ ∩ permGraph τ ∧ (permGraph σ ∪ permGraph τ) \ {e} ⊆ S then 1 else 0 := by
    intro S _
    refine Finset.sum_congr rfl fun e he => ?_
    rw [permSet_insert_sub (Finset.mem_sdiff.mp he).2, sq, Finset.card_eq_sum_ones,
      Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have heq : (e ∈ permGraph σ ∩ permGraph τ ∧ (permGraph σ ∪ permGraph τ) \ {e} ⊆ S) ↔
        ((e ∈ permGraph σ ∧ permGraph σ \ {e} ⊆ S) ∧ (e ∈ permGraph τ ∧ permGraph τ \ {e} ⊆ S)) := by
      rw [Finset.mem_inter, Finset.union_sdiff_distrib, Finset.union_subset_iff]
      tauto
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl hterm]
  have hrewrite : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
      (∑ e ∈ Finset.univ \ S, ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        if e ∈ permGraph σ ∩ permGraph τ ∧ (permGraph σ ∪ permGraph τ) \ {e} ⊆ S then 1 else 0) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ∑ e ∈ permGraph σ ∩ permGraph τ,
        if e ∉ S ∧ (permGraph σ ∪ permGraph τ) \ {e} ⊆ S then 1 else 0 := by
    intro S _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [← Finset.sum_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter]
    tauto
  rw [Finset.sum_congr rfl hrewrite, Finset.sum_comm]
  have hswap : ∀ σ : Equiv.Perm (Fin n),
      (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
        ∑ τ : Equiv.Perm (Fin n), ∑ e ∈ permGraph σ ∩ permGraph τ,
          if e ∉ S ∧ (permGraph σ ∪ permGraph τ) \ {e} ⊆ S then 1 else 0) =
      ∑ τ : Equiv.Perm (Fin n),
        (permGraph σ ∩ permGraph τ).card *
          (n * n - (2 * n - (permGraph σ ∩ permGraph τ).card)).choose
            (k - (2 * n - (permGraph σ ∩ permGraph τ).card - 1)) := by
    intro σ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    have he_card : ∀ e ∈ permGraph σ ∩ permGraph τ,
        (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
          if e ∉ S ∧ (permGraph σ ∪ permGraph τ) \ {e} ⊆ S then 1 else 0) =
        (n * n - (2 * n - (permGraph σ ∩ permGraph τ).card)).choose
          (k - (2 * n - (permGraph σ ∩ permGraph τ).card - 1)) := by
      intro e he
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hUcard : ((permGraph σ ∪ permGraph τ) \ {e}).card =
          2 * n - (permGraph σ ∩ permGraph τ).card - 1 := by
        have heU' : e ∈ permGraph σ ∪ permGraph τ :=
          Finset.mem_union_left _ (Finset.mem_inter.mp he).1
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr heU'),
          Finset.card_singleton, card_permGraph_union]
      have heU : e ∉ (permGraph σ ∪ permGraph τ) \ {e} := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_singleton_self _)
      have h := card_powersetCard_superset_avoid (α := Fin n × Fin n)
        (U := (permGraph σ ∪ permGraph τ) \ {e}) (e := e) (k := k) heU (by omega)
      rw [Fintype.card_prod, Fintype.card_fin, hUcard] at h
      have hsub : n * n - (2 * n - (permGraph σ ∩ permGraph τ).card - 1) - 1 =
          n * n - (2 * n - (permGraph σ ∩ permGraph τ).card) := by
        have hpos : 1 ≤ (permGraph σ ∩ permGraph τ).card := Finset.card_pos.mpr ⟨e, he⟩
        have hle : (permGraph σ ∩ permGraph τ).card ≤ n := by
          calc (permGraph σ ∩ permGraph τ).card ≤ (permGraph σ).card := Finset.card_le_card Finset.inter_subset_left
            _ = n := card_permGraph σ
        omega
      rwa [hsub] at h
    rw [Finset.sum_congr rfl he_card, Finset.sum_const, smul_eq_mul]
  simp_rw [hswap]
  have hgroup : ∀ σ : Equiv.Perm (Fin n),
      (∑ τ : Equiv.Perm (Fin n), (permGraph σ ∩ permGraph τ).card *
        (n * n - (2 * n - (permGraph σ ∩ permGraph τ).card)).choose
          (k - (2 * n - (permGraph σ ∩ permGraph τ).card - 1))) ≤
      ∑ r ∈ Finset.Icc 1 n, r * (n.choose r * (n - r).factorial) *
        (n * n - (2 * n - r)).choose (k - (2 * n - r - 1)) := by
    intro σ
    rw [← Finset.sum_filter_ne_zero]
    have hr_mem : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun τ => (permGraph σ ∩ permGraph τ).card *
          (n * n - (2 * n - (permGraph σ ∩ permGraph τ).card)).choose
            (k - (2 * n - (permGraph σ ∩ permGraph τ).card - 1)) ≠ 0),
        (permGraph σ ∩ permGraph τ).card ∈ Finset.Icc 1 n := by
      intro τ hτ
      have hne : (permGraph σ ∩ permGraph τ).card ≠ 0 := by
        intro h0
        have := (Finset.mem_filter.mp hτ).2
        simp [h0] at this
      rw [Finset.mem_Icc]
      refine ⟨Nat.pos_of_ne_zero hne, ?_⟩
      calc (permGraph σ ∩ permGraph τ).card ≤ (permGraph σ).card := Finset.card_le_card Finset.inter_subset_left
        _ = n := card_permGraph σ
    rw [← Finset.sum_fiberwise_of_maps_to hr_mem]
    refine Finset.sum_le_sum fun r _ => ?_
    calc ∑ τ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter _).filter
            (fun τ => (permGraph σ ∩ permGraph τ).card = r),
            (permGraph σ ∩ permGraph τ).card *
              (n * n - (2 * n - (permGraph σ ∩ permGraph τ).card)).choose
                (k - (2 * n - (permGraph σ ∩ permGraph τ).card - 1))
        = ∑ _τ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter _).filter
            (fun τ => (permGraph σ ∩ permGraph τ).card = r),
            r * (n * n - (2 * n - r)).choose (k - (2 * n - r - 1)) := by
              refine Finset.sum_congr rfl fun τ hτ => ?_
              rw [(Finset.mem_filter.mp hτ).2]
      _ = (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter _).filter
            (fun τ => (permGraph σ ∩ permGraph τ).card = r)).card *
            (r * (n * n - (2 * n - r)).choose (k - (2 * n - r - 1))) := by
              rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (n.choose r * (n - r).factorial) *
            (r * (n * n - (2 * n - r)).choose (k - (2 * n - r - 1))) := by
              refine Nat.mul_le_mul_right _ ?_
              calc (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter _).filter
                      (fun τ => (permGraph σ ∩ permGraph τ).card = r)).card
                  ≤ (Finset.univ.filter (fun τ : Equiv.Perm (Fin n) =>
                      (permGraph σ ∩ permGraph τ).card = r)).card := by
                        refine Finset.card_le_card fun τ hτ => ?_
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
                        exact hτ.2
                _ ≤ n.choose r * (n - r).factorial := card_perm_agree_eq σ
      _ = r * (n.choose r * (n - r).factorial) *
            (n * n - (2 * n - r)).choose (k - (2 * n - r - 1)) := by ring
  calc ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          (permGraph σ ∩ permGraph τ).card *
            (n * n - (2 * n - (permGraph σ ∩ permGraph τ).card)).choose
              (k - (2 * n - (permGraph σ ∩ permGraph τ).card - 1))
      ≤ ∑ _σ : Equiv.Perm (Fin n), ∑ r ∈ Finset.Icc 1 n,
          r * (n.choose r * (n - r).factorial) *
            (n * n - (2 * n - r)).choose (k - (2 * n - r - 1)) :=
          Finset.sum_le_sum fun σ _ => hgroup σ
    _ = n.factorial * ∑ r ∈ Finset.Icc 1 n,
          r * (n.choose r * (n - r).factorial) *
            (n * n - (2 * n - r)).choose (k - (2 * n - r - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

lemma exists_perm_image_eq {α : Type*} [DecidableEq α] [Fintype α]
    (S₁ S₂ : Finset α) (h : S₁.card = S₂.card) :
    ∃ ψ : Equiv.Perm α, S₁.image ψ = S₂ := by
  have h1 : Fintype.card ↥(S₁ : Set α) = Fintype.card ↥(S₂ : Set α) := by
    simpa [Fintype.card_coe] using h
  have h2 : Fintype.card ↥((S₁ : Set α)ᶜ) = Fintype.card ↥((S₂ : Set α)ᶜ) := by
    change Fintype.card {x : α // x ∉ S₁} = Fintype.card {x : α // x ∉ S₂}
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, h]
  let e1 := Fintype.equivOfCardEq h1
  let e2 := Fintype.equivOfCardEq h2
  let ψ : Equiv.Perm α :=
    (Equiv.Set.sumCompl (S₁ : Set α)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl (S₂ : Set α)))
  refine ⟨ψ, ?_⟩
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ (S₁ : Set α) := hy
    have hψ : ψ y = (e1 ⟨y, hy'⟩).1 := by
      simp [ψ, Equiv.Set.sumCompl_symm_apply_of_mem hy']
      rfl
    rw [hψ]
    exact (e1 ⟨y, hy'⟩).2
  · intro hx
    have hx' : x ∈ (S₂ : Set α) := hx
    let y : α := (e1.symm ⟨x, hx'⟩).1
    refine ⟨y, (e1.symm ⟨x, hx'⟩).2, ?_⟩
    have hy' : y ∈ (S₁ : Set α) := (e1.symm ⟨x, hx'⟩).2
    have hψ : ψ y = (e1 ⟨y, hy'⟩).1 := by
      simp [ψ, Equiv.Set.sumCompl_symm_apply_of_mem hy']
      rfl
    rw [hψ]
    simp [y]

lemma exists_perm_pair_eq {α : Type*} [DecidableEq α] [Fintype α]
    (S₁ S₂ : Finset α) (e₁ e₂ : α) (h : S₁.card = S₂.card) (he₁ : e₁ ∉ S₁) (he₂ : e₂ ∉ S₂) :
    ∃ ψ : Equiv.Perm α, S₁.image ψ = S₂ ∧ ψ e₁ = e₂ := by
  obtain ⟨ψ₁, hψ₁⟩ := exists_perm_image_eq S₁ S₂ h
  have hmem : ψ₁ e₁ ∉ S₂ := by
    intro hmem
    rw [← hψ₁, Finset.mem_image] at hmem
    obtain ⟨y, hy, hy_eq⟩ := hmem
    exact he₁ (ψ₁.injective hy_eq ▸ hy)
  let ψ := Equiv.swap (ψ₁ e₁) e₂ * ψ₁
  refine ⟨ψ, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_image, Equiv.Perm.mul_apply, ψ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy2 : ψ₁ y ∈ S₂ := hψ₁ ▸ Finset.mem_image_of_mem _ hy
      have hne1 : ψ₁ y ≠ ψ₁ e₁ := fun h => he₁ (ψ₁.injective h ▸ hy)
      have hne2 : ψ₁ y ≠ e₂ := fun h => he₂ (h ▸ hy2)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact hy2
    · intro hx
      have hx' := hx
      rw [← hψ₁, Finset.mem_image] at hx'
      obtain ⟨y, hy, hy_eq⟩ := hx'
      refine ⟨y, hy, ?_⟩
      have hne1 : ψ₁ y ≠ ψ₁ e₁ := fun h => he₁ (ψ₁.injective h ▸ hy)
      have hne2 : ψ₁ y ≠ e₂ := fun h => he₂ (h ▸ hy_eq ▸ hx)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hy_eq]
  · simp [ψ, Equiv.swap_apply_left]

def setOfPerm {n : ℕ} (k : ℕ) (hk : k ≤ n * n) (π : Fin (n * n) ≃ Fin n × Fin n) :
    Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i : Fin k => π (Fin.castLE hk i))

lemma card_setOfPerm {n k : ℕ} (hk : k ≤ n * n) (π : Fin (n * n) ≃ Fin n × Fin n) :
    (setOfPerm k hk π).card = k := by
  rw [setOfPerm, Finset.card_image_of_injective, Finset.card_fin]
  intro i j h
  exact Fin.ext (Fin.val_eq_of_eq (Fin.castLE_injective hk (π.injective h)))

lemma notMem_setOfPerm {n k : ℕ} (hk1 : k + 1 ≤ n * n) (π : Fin (n * n) ≃ Fin n × Fin n) :
    π ⟨k, hk1⟩ ∉ setOfPerm k (Nat.le_of_lt hk1) π := by
  simp only [setOfPerm, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro i hi
  have := Fin.val_eq_of_eq (π.injective hi)
  simp only [Fin.val_castLE] at this
  omega

lemma setOfPerm_succ {n k : ℕ} (hk1 : k + 1 ≤ n * n) (π : Fin (n * n) ≃ Fin n × Fin n) :
    setOfPerm (k + 1) hk1 π = insert (π ⟨k, hk1⟩) (setOfPerm k (Nat.le_of_lt hk1) π) := by
  ext x
  simp only [setOfPerm, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 < k
    · right; refine ⟨⟨i.1, hi⟩, rfl⟩
    · left; congr 1; apply Fin.ext; simp; omega
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
    · exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, rfl⟩

lemma setOfPerm_trans {n k : ℕ} (hk : k ≤ n * n) (π : Fin (n * n) ≃ Fin n × Fin n)
    (ψ : Equiv.Perm (Fin n × Fin n)) :
    setOfPerm k hk (π.trans ψ) = (setOfPerm k hk π).image ψ := by
  ext x
  simp [setOfPerm, Equiv.trans_apply]

lemma sum_perm_setOfPerm {n k : ℕ} (hk : k ≤ n * n) (f : Finset (Fin n × Fin n) → ℕ) :
    (∑ π : Fin (n * n) ≃ Fin n × Fin n, f (setOfPerm k hk π)) * (n * n).choose k =
      (n * n).factorial * ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)), f S := by
  have hmaps : ∀ π : Fin (n * n) ≃ Fin n × Fin n,
      setOfPerm k hk π ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)) := by
    intro π
    simp [Finset.mem_powersetCard, card_setOfPerm]
  have hfiber_eq : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
      ∀ S' ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
      (Finset.univ.filter (fun π : Fin (n * n) ≃ Fin n × Fin n => setOfPerm k hk π = S)).card =
      (Finset.univ.filter (fun π : Fin (n * n) ≃ Fin n × Fin n => setOfPerm k hk π = S')).card := by
    intro S hS S' hS'
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS hS'
    obtain ⟨ψ, hψ⟩ := exists_perm_image_eq S S' (hS.trans hS'.symm)
    refine Finset.card_bij (fun π _ => π.trans ψ) (fun π hπ => ?_) (fun π₁ _ π₂ _ h => ?_) (fun π' hπ' => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      rw [setOfPerm_trans, hπ, hψ]
    · exact Equiv.ext fun i => ψ.injective (Equiv.ext_iff.mp h i)
    · refine ⟨π'.trans ψ.symm, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ' ⊢
        rw [setOfPerm_trans, hπ', ← hψ, Finset.image_image]
        simp
      · exact Equiv.ext fun i => by simp
  have hcard_univ : Fintype.card (Fin (n * n) ≃ Fin n × Fin n) = (n * n).factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) finProdFinEquiv),
      Fintype.card_perm, Fintype.card_fin]
  have hne : (Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simp [hk]
  obtain ⟨S₀, hS₀⟩ := hne
  let C := (Finset.univ.filter (fun π : Fin (n * n) ≃ Fin n × Fin n => setOfPerm k hk π = S₀)).card
  have hC_sum : ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
      (Finset.univ.filter (fun π : Fin (n * n) ≃ Fin n × Fin n => setOfPerm k hk π = S)).card =
      (n * n).factorial := by
    rw [← hcard_univ, ← Finset.card_univ]
    symm
    refine Finset.card_eq_sum_card_fiberwise (fun π _ => hmaps π)
  have hC_mul : (n * n).choose k * C = (n * n).factorial := by
    calc (n * n).choose k * C
        = ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)), C := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
              Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      _ = ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
            (Finset.univ.filter (fun π : Fin (n * n) ≃ Fin n × Fin n => setOfPerm k hk π = S)).card :=
            Finset.sum_congr rfl fun S hS => hfiber_eq S₀ hS₀ S hS
      _ = (n * n).factorial := hC_sum
  have hsum_eq : ∑ π : Fin (n * n) ≃ Fin n × Fin n, f (setOfPerm k hk π) =
      C * ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)), f S := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun π _ => hmaps π)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcon : ∑ π ∈ Finset.univ.filter (fun π => setOfPerm k hk π = S), f (setOfPerm k hk π) =
        ∑ _π ∈ Finset.univ.filter (fun π => setOfPerm k hk π = S), f S := by
      refine Finset.sum_congr rfl fun π hπ => ?_
      rw [(Finset.mem_filter.mp hπ).2]
    rw [hcon, Finset.sum_const, smul_eq_mul]
    dsimp only [C]
    rw [hfiber_eq S hS S₀ hS₀]
  rw [hsum_eq]
  calc C * (∑ S ∈ Finset.powersetCard k Finset.univ, f S) * (n * n).choose k
      = ((n * n).choose k * C) * ∑ S ∈ Finset.powersetCard k Finset.univ, f S := by ring
    _ = (n * n).factorial * ∑ S ∈ Finset.powersetCard k Finset.univ, f S := by rw [hC_mul]

lemma sum_perm_setOfPerm_pair {n k : ℕ} (hk1 : k + 1 ≤ n * n)
    (g : Finset (Fin n × Fin n) → Fin n × Fin n → ℕ) :
    (∑ π : Fin (n * n) ≃ Fin n × Fin n,
        g (setOfPerm k (Nat.le_of_lt hk1) π) (π ⟨k, hk1⟩)) *
      ((n * n).choose k * (n * n - k)) =
      (n * n).factorial *
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
          ∑ e ∈ Finset.univ \ S, g S e := by
  let P := (Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).sigma
    (fun S => Finset.univ \ S)
  have hmaps : ∀ π : Fin (n * n) ≃ Fin n × Fin n,
      (⟨setOfPerm k (Nat.le_of_lt hk1) π, π ⟨k, hk1⟩⟩ : Σ _S, Fin n × Fin n) ∈ P := by
    intro π
    simp only [P, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ]
    exact ⟨card_setOfPerm _ _, notMem_setOfPerm hk1 π⟩
  have hfiber_eq : ∀ p ∈ P, ∀ p' ∈ P,
      (Finset.univ.filter (fun π : Fin (n * n) ≃ Fin n × Fin n =>
        (⟨setOfPerm k (Nat.le_of_lt hk1) π, π ⟨k, hk1⟩⟩ : Σ _S, Fin n × Fin n) = p)).card =
      (Finset.univ.filter (fun π : Fin (n * n) ≃ Fin n × Fin n =>
        (⟨setOfPerm k (Nat.le_of_lt hk1) π, π ⟨k, hk1⟩⟩ : Σ _S, Fin n × Fin n) = p')).card := by
    rintro ⟨S, e⟩ hp ⟨S', e'⟩ hp'
    simp only [P, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ] at hp hp'
    obtain ⟨ψ, hψS, hψe⟩ := exists_perm_pair_eq S S' e e' (hp.1.trans hp'.1.symm) hp.2 hp'.2
    refine Finset.card_bij (fun π _ => π.trans ψ) (fun π hπ => ?_) (fun π₁ _ π₂ _ h => ?_) (fun π' hπ' => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sigma.mk.inj_iff] at hπ ⊢
      obtain ⟨h1, h2⟩ := hπ
      have h2' : π ⟨k, hk1⟩ = e := by simpa using h2
      refine ⟨?_, ?_⟩
      · rw [setOfPerm_trans, h1, hψS]
      · simp [Equiv.trans_apply, h2', hψe]
    · exact Equiv.ext fun i => ψ.injective (Equiv.ext_iff.mp h i)
    · refine ⟨π'.trans ψ.symm, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sigma.mk.inj_iff] at hπ' ⊢
        obtain ⟨h1, h2⟩ := hπ'
        have h2' : π' ⟨k, hk1⟩ = e' := by simpa using h2
        refine ⟨?_, ?_⟩
        · rw [setOfPerm_trans, h1, ← hψS, Finset.image_image]
          simp
        · simp [Equiv.trans_apply, h2', ← hψe]
      · exact Equiv.ext fun i => by simp
  have hcard_univ : Fintype.card (Fin (n * n) ≃ Fin n × Fin n) = (n * n).factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) finProdFinEquiv),
      Fintype.card_perm, Fintype.card_fin]
  have hcard_P : P.card = (n * n).choose k * (n * n - k) := by
    rw [Finset.card_sigma]
    have hterm : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
        (Finset.univ \ S).card = n * n - k := by
      intro S hS
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, hS]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  have hne : P.Nonempty := by
    rw [← Finset.card_pos, hcard_P]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) (by omega)
  obtain ⟨p₀, hp₀⟩ := hne
  let D := (Finset.univ.filter (fun π : Fin (n * n) ≃ Fin n × Fin n =>
    (⟨setOfPerm k (Nat.le_of_lt hk1) π, π ⟨k, hk1⟩⟩ : Σ _S, Fin n × Fin n) = p₀)).card
  have hD_sum : ∑ p ∈ P, (Finset.univ.filter (fun π : Fin (n * n) ≃ Fin n × Fin n =>
      (⟨setOfPerm k (Nat.le_of_lt hk1) π, π ⟨k, hk1⟩⟩ : Σ _S, Fin n × Fin n) = p)).card =
      (n * n).factorial := by
    rw [← hcard_univ, ← Finset.card_univ]
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun π _ => hmaps π)
  have hD_mul : (n * n).choose k * (n * n - k) * D = (n * n).factorial := by
    calc (n * n).choose k * (n * n - k) * D
        = ∑ _p ∈ P, D := by rw [Finset.sum_const, hcard_P, smul_eq_mul]
      _ = ∑ p ∈ P, (Finset.univ.filter (fun π : Fin (n * n) ≃ Fin n × Fin n =>
            (⟨setOfPerm k (Nat.le_of_lt hk1) π, π ⟨k, hk1⟩⟩ : Σ _S, Fin n × Fin n) = p)).card :=
            Finset.sum_congr rfl fun p hp => hfiber_eq p₀ hp₀ p hp
      _ = (n * n).factorial := hD_sum
  have hsum_eq : ∑ π : Fin (n * n) ≃ Fin n × Fin n,
        g (setOfPerm k (Nat.le_of_lt hk1) π) (π ⟨k, hk1⟩) =
      D * ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
        ∑ e ∈ Finset.univ \ S, g S e := by
    have hsig : ∑ p ∈ P, g p.1 p.2 =
        ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
          ∑ e ∈ Finset.univ \ S, g S e := by
      dsimp only [P]
      exact (Finset.sum_sigma' (Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)))
        (fun S => Finset.univ \ S) (fun S e => g S e)).symm
    rw [← hsig]
    rw [← Finset.sum_fiberwise_of_maps_to (fun π _ => hmaps π)
      (f := fun π => g (setOfPerm k (Nat.le_of_lt hk1) π) (π ⟨k, hk1⟩))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hcon : ∑ π ∈ Finset.univ.filter (fun π =>
          (⟨setOfPerm k (Nat.le_of_lt hk1) π, π ⟨k, hk1⟩⟩ : Σ _S, Fin n × Fin n) = p),
          g (setOfPerm k (Nat.le_of_lt hk1) π) (π ⟨k, hk1⟩) =
        ∑ _π ∈ Finset.univ.filter (fun π =>
          (⟨setOfPerm k (Nat.le_of_lt hk1) π, π ⟨k, hk1⟩⟩ : Σ _S, Fin n × Fin n) = p),
          g p.1 p.2 := by
      refine Finset.sum_congr rfl fun π hπ => ?_
      rcases p with ⟨S, e⟩
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp (Finset.mem_filter.mp hπ).2
      have h2' : π ⟨k, hk1⟩ = e := by simpa using h2
      rw [h1, h2']
    rw [hcon, Finset.sum_const, smul_eq_mul]
    dsimp only [D]
    rw [hfiber_eq p hp p₀ hp₀]
  rw [hsum_eq]
  calc D * (∑ S ∈ Finset.powersetCard k Finset.univ, ∑ e ∈ Finset.univ \ S, g S e) *
        ((n * n).choose k * (n * n - k))
      = ((n * n).choose k * (n * n - k) * D) *
        ∑ S ∈ Finset.powersetCard k Finset.univ, ∑ e ∈ Finset.univ \ S, g S e := by ring
    _ = (n * n).factorial *
        ∑ S ∈ Finset.powersetCard k Finset.univ, ∑ e ∈ Finset.univ \ S, g S e := by rw [hD_mul]

lemma choose_descFactorial {N k m : ℕ} (_hkN : k ≤ N) (hmk : m ≤ k) :
    (N - m).choose (k - m) * N.descFactorial m = N.choose k * k.descFactorial m := by
  have h1 := Nat.choose_mul (n := N) hmk
  calc (N - m).choose (k - m) * N.descFactorial m
      = (N - m).choose (k - m) * (N.choose m * m.factorial) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm m.factorial]
    _ = (N.choose m * (N - m).choose (k - m)) * m.factorial := by ring
    _ = (N.choose k * k.choose m) * m.factorial := by rw [← h1]
    _ = N.choose k * (k.choose m * m.factorial) := by ring
    _ = N.choose k * k.descFactorial m := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm m.factorial]

lemma descFactorial_cast_eq_prod {x m : ℕ} (hmx : m ≤ x) :
    (x.descFactorial m : ℝ) = ∏ j ∈ Finset.range m, ((x : ℝ) - (j : ℝ)) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjx : j ≤ x := le_trans (le_of_lt (Finset.mem_range.mp hj)) hmx
  rw [Nat.cast_sub hjx]

lemma descFactorial_ratio_le {N k m : ℕ} (hkN : k ≤ N) (hmk : m ≤ k) (hmN : m < N) :
    (k.descFactorial m : ℝ) / (N.descFactorial m : ℝ) ≤ ((k : ℝ) / (N : ℝ)) ^ m := by
  have hmN' : m ≤ N := le_of_lt hmN
  rw [descFactorial_cast_eq_prod hmk, descFactorial_cast_eq_prod hmN', ← Finset.prod_div_distrib]
  conv_rhs => rw [← Finset.card_range m, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
  · have hjk : j ≤ k := le_trans (le_of_lt (Finset.mem_range.mp hj)) hmk
    have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hmN'
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hjk)) (sub_nonneg.mpr (Nat.cast_le.mpr hjN.le))
  · have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hmN'
    have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j) hjN)
    have hNj : (0 : ℝ) < (N : ℝ) - j := sub_pos.mpr (Nat.cast_lt.mpr hjN)
    rw [div_le_div_iff₀ hNj hN0]
    have hkN' : (k : ℝ) ≤ N := Nat.cast_le.mpr hkN
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith

lemma descFactorial_ratio_ge {N k m : ℕ} (hkN : k ≤ N) (hmk : m ≤ k) :
    (((k - m : ℕ) : ℝ) / (N : ℝ)) ^ m ≤ (k.descFactorial m : ℝ) / (N.descFactorial m : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hk0 : k = 0 := Nat.le_zero.mp hkN
    have hm0 : m = 0 := Nat.le_zero.mp (hk0 ▸ hmk)
    simp [hk0, hm0]
  have hmN : m ≤ N := hmk.trans hkN
  rw [descFactorial_cast_eq_prod hmk, descFactorial_cast_eq_prod hmN, ← Finset.prod_div_distrib]
  conv_lhs => rhs; rw [← Finset.card_range m]
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod (fun j _ => ?_) (fun j hj => ?_)
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hmN
    have hNj : (0 : ℝ) < (N : ℝ) - j := sub_pos.mpr (Nat.cast_lt.mpr hjN)
    have hN0 : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
    rw [div_le_div_iff₀ hN0 hNj]
    have hkm : ((k - m : ℕ) : ℝ) ≤ (k : ℝ) - j := by
      rw [Nat.cast_sub hmk]
      have : (j : ℝ) ≤ m := Nat.cast_le.mpr (le_of_lt (Finset.mem_range.mp hj))
      linarith
    have hle : (N : ℝ) - j ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) j]
    exact mul_le_mul hkm hle (sub_nonneg.mpr (Nat.cast_le.mpr hjN.le))
      (sub_nonneg.mpr (Nat.cast_le.mpr (le_trans (le_of_lt (Finset.mem_range.mp hj)) hmk)))

lemma descFactorial_add_eq {x a b : ℕ} :
    x.descFactorial (a + b) = x.descFactorial a * (x - a).descFactorial b := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_prod_range, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  omega

lemma descFactorial_second_moment_ratio {n k m : ℕ} (hn : 50 ≤ n) (hkN : k ≤ n * n)
    (hk_half : n * n / 2 - 7 * n ≤ k) (hmn1 : n - 1 ≤ m) (hm2n : m ≤ 2 * n) :
    (k.descFactorial m : ℝ) / ((n * n).descFactorial m : ℝ) ≤
      ((k.descFactorial n : ℝ) / ((n * n).descFactorial n : ℝ)) ^ 2 * (3 : ℝ) ^ (2 * n - m) := by
  set N := n * n
  have hN_def : N = n * n := rfl
  have h2n_lt : 2 * n < N := by nlinarith [hN_def]
  have hmN : m < N := lt_of_le_of_lt hm2n h2n_lt
  have hnk : n ≤ k := by
    have : 8 * n ≤ n * n / 2 := by nlinarith [Nat.div_add_mod (n * n) 2, Nat.mod_lt (n * n) (by decide : 0 < 2)]
    omega
  have hmk : m ≤ k := hm2n.trans (by
    have : 9 * n ≤ n * n / 2 := by nlinarith [Nat.div_add_mod (n * n) 2, Nat.mod_lt (n * n) (by decide : 0 < 2)]
    omega)
  have hfactor : ∀ j < n, (N : ℝ) - j ≤ 3 * ((k : ℝ) - j) := by
    intro j hj
    have hk_ge : (N : ℝ) / 2 - 7 * n - 1 ≤ k := by
      have : n * n ≤ 2 * (k + 7 * n) + 1 := by omega
      have : (N : ℝ) ≤ 2 * ((k : ℝ) + 7 * n) + 1 := by exact_mod_cast this
      linarith
    have hN_ge : (50 : ℝ) * n ≤ N := by
      have : 50 * n ≤ n * n := by nlinarith
      exact_mod_cast this
    have hj' : (j : ℝ) ≤ n := Nat.cast_le.mpr hj.le
    have hn50 : (50 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hprod_pos : 0 < ((N.descFactorial n : ℝ)) := by
    rw [Nat.cast_pos]
    exact Nat.descFactorial_pos.mpr (by nlinarith [hN_def])
  have hk_prod_pos : 0 < ((k.descFactorial n : ℝ)) := by
    rw [Nat.cast_pos]
    exact Nat.descFactorial_pos.mpr hnk
  have hinv_le : 1 ≤ ((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) * (3 : ℝ) ^ n := by
    rw [descFactorial_cast_eq_prod hnk, descFactorial_cast_eq_prod (by nlinarith [hN_def]),
      ← Finset.prod_div_distrib]
    conv_rhs => rhs; rw [← Finset.card_range n, ← Finset.prod_const]
    rw [← Finset.prod_mul_distrib]
    refine Finset.one_le_prod fun j hj => ?_
    have hj' : j < n := Finset.mem_range.mp hj
    have hNj : (0 : ℝ) < (N : ℝ) - j := sub_pos.mpr (Nat.cast_lt.mpr (by nlinarith [hN_def]))
    rw [div_mul_eq_mul_div, one_le_div hNj]
    linarith [hfactor j hj']
  have hnN : n ≤ N := by nlinarith [hN_def]
  by_cases hnm : n ≤ m
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have htn : t ≤ n := by omega
    have h2n_sub : 2 * n - (n + t) = n - t := by omega
    rw [h2n_sub, descFactorial_add_eq, descFactorial_add_eq, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hNt : t ≤ N - n := by omega
    have hkt : t ≤ k - n := by omega
    rw [descFactorial_cast_eq_prod hkt, descFactorial_cast_eq_prod hNt,
      descFactorial_cast_eq_prod hnk, descFactorial_cast_eq_prod hnN,
      ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    have hsplit : Finset.range n = Finset.range t ∪ Finset.Ico t n := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range t) (Finset.Ico t n) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    rw [hsplit, Finset.prod_union hdisj, mul_assoc]
    conv_lhs => rw [← mul_one (∏ j ∈ Finset.range t, (((k - n : ℕ) : ℝ) - j) / (((N - n : ℕ) : ℝ) - j))]
    refine mul_le_mul ?_ ?_ (by positivity) (Finset.prod_nonneg fun j hj => ?_)
    · refine Finset.prod_le_prod (fun j hj => ?_) (fun j hj => ?_)
      · have hjt : j < t := Finset.mem_range.mp hj
        exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))
          (sub_nonneg.mpr (Nat.cast_le.mpr (by omega)))
      · have hjt : j < t := Finset.mem_range.mp hj
        have hNj1 : (0 : ℝ) < (N : ℝ) - n - j := by
          have : (0 : ℝ) < ((N - n : ℕ) : ℝ) - j := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
          rwa [Nat.cast_sub hnN] at this
        have hNj2 : (0 : ℝ) < (N : ℝ) - j := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
        rw [Nat.cast_sub hnk, Nat.cast_sub hnN, div_le_div_iff₀ hNj1 hNj2]
        have hkN' : (k : ℝ) ≤ N := Nat.cast_le.mpr hkN
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
    · have hcard : (Finset.Ico t n).card = n - t := by rw [Nat.card_Ico]
      rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.one_le_prod fun j hj => ?_
      have hj' : j < n := (Finset.mem_Ico.mp hj).2
      have hNj : (0 : ℝ) < (N : ℝ) - j := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
      rw [div_mul_eq_mul_div, one_le_div hNj]
      linarith [hfactor j hj']
    · have hj' : j < n := (Finset.mem_range.mp hj).trans_le htn
      exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hj'.le.trans hnk)))
        (sub_nonneg.mpr (Nat.cast_le.mpr (hj'.le.trans hnN)))
  · have hm_eq : m = n - 1 := by omega
    rw [hm_eq]
    have h2n_sub : 2 * n - (n - 1) = n + 1 := by omega
    rw [h2n_sub, pow_succ (3 : ℝ) n, sq, mul_assoc]
    have hkn1 : n = (n - 1) + 1 := by omega
    have hdk : k.descFactorial n = k.descFactorial (n - 1) * (k - (n - 1)) := by
      conv_lhs => rw [hkn1]
      rw [Nat.descFactorial_succ, mul_comm]
    have hdN : N.descFactorial n = N.descFactorial (n - 1) * (N - (n - 1)) := by
      conv_lhs => rw [hkn1]
      rw [Nat.descFactorial_succ, mul_comm]
    have hN_sub : (0 : ℝ) < (N - (n - 1) : ℕ) := Nat.cast_pos.mpr (by omega)
    have hstep : ((N - (n - 1) : ℕ) : ℝ) ≤ (3 : ℝ) * ((k - (n - 1) : ℕ) : ℝ) := by
      have h1' : n - 1 ≤ N := by omega
      have h2' : n - 1 ≤ k := by omega
      rw [Nat.cast_sub h1', Nat.cast_sub h2']
      exact hfactor (n - 1) (by omega)
    have h1 : (k.descFactorial (n - 1) : ℝ) / (N.descFactorial (n - 1) : ℝ) ≤
        ((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) * 3 := by
      rw [hdk, hdN, Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
      calc (k.descFactorial (n - 1) : ℝ) / (N.descFactorial (n - 1) : ℝ)
          = ((k.descFactorial (n - 1) : ℝ) / (N.descFactorial (n - 1) : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((k.descFactorial (n - 1) : ℝ) / (N.descFactorial (n - 1) : ℝ)) *
              (((k - (n - 1) : ℕ) : ℝ) / ((N - (n - 1) : ℕ) : ℝ) * 3) := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            rw [div_mul_eq_mul_div, one_le_div hN_sub]
            linarith [hstep]
        _ = ((k.descFactorial (n - 1) : ℝ) / (N.descFactorial (n - 1) : ℝ) *
              (((k - (n - 1) : ℕ) : ℝ) / ((N - (n - 1) : ℕ) : ℝ))) * 3 := by ring
    calc (k.descFactorial (n - 1) : ℝ) / (N.descFactorial (n - 1) : ℝ)
        ≤ ((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) * 3 := h1
      _ = ((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) * (1 * 3) := by ring
      _ ≤ ((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) *
            ((((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) * (3 : ℝ) ^ n) * 3) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_le (by norm_num))
            (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (k.descFactorial n : ℝ) / (N.descFactorial n : ℝ) *
            ((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ) * ((3 : ℝ) ^ n * 3)) := by ring

lemma sum_three_pow_div_factorial_le (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (3 : ℝ) ^ r / (r.factorial : ℝ) ≤ 21 := by
  have h1 : ∑ r ∈ Finset.range (n + 1), (3 : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp 3 :=
    Real.sum_le_exp_of_nonneg (by norm_num) _
  have h2 : Real.exp 3 ≤ 21 := by
    have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    calc (Real.exp 1) ^ 3 ≤ (2.72 : ℝ) ^ 3 := by
          exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) (le_of_lt hexp1) 3
      _ ≤ 21 := by norm_num
  exact h1.trans h2

lemma one_sub_ge_exp_neg_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have h2 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h3 : (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ :=
    inv_anti₀ (by linarith) h2
  have h4 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

lemma choose_central_lower {n k : ℕ} (hn : 100 ≤ n) (hk1 : n * n / 2 - 7 * n ≤ k)
    (hk2 : k ≤ n * n / 2 + 7 * n) :
    Real.exp (-480) / ((n * n : ℝ) + 1) ≤ ((n * n).choose k : ℝ) / (2 : ℝ) ^ (n * n) := by
  set N := n * n
  have hN_def : N = n * n := rfl
  have hN_pos : 0 < N := by nlinarith
  have hN_lb100 : 100 * n ≤ N := by nlinarith
  have hkN : k ≤ N := by omega
  have hmid_le : (2 : ℝ) ^ N ≤ ((N : ℝ) + 1) * (N.choose (N / 2) : ℝ) := by
    have hsum : ∑ j ∈ Finset.range (N + 1), N.choose j = 2 ^ N := Nat.sum_range_choose N
    have hle : ∑ j ∈ Finset.range (N + 1), N.choose j ≤
        ∑ _j ∈ Finset.range (N + 1), N.choose (N / 2) :=
      Finset.sum_le_sum fun j _ => Nat.choose_le_middle j N
    rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact_mod_cast hle
  have hhalf_le : ∀ a : ℕ, a ≤ N / 2 → N / 2 - 7 * n - 1 ≤ a →
      Real.exp (-480) * (N.choose (N / 2) : ℝ) ≤ (N.choose a : ℝ) := by
    intro a ha1 ha2
    set b := N / 2
    set d := b - a
    have had : a + d = b := Nat.add_sub_cancel' ha1
    have hd_le : d ≤ 7 * n + 1 := by omega
    have haN : a ≤ N := ha1.trans (Nat.div_le_self _ _)
    have hbN : b ≤ N := Nat.div_le_self _ _
    have hmul_a := Nat.choose_mul_factorial_mul_factorial haN
    have hmul_b := Nat.choose_mul_factorial_mul_factorial hbN
    have hfac1 : b.factorial = a.factorial * (∏ j ∈ Finset.range d, (a + 1 + j)) := by
      have : ∀ t, (a + t).factorial = a.factorial * ∏ j ∈ Finset.range t, (a + 1 + j) := by
        intro t; induction t with
        | zero => simp
        | succ t ih =>
          rw [← add_assoc, Nat.factorial_succ, ih, Finset.prod_range_succ]
          ring
      simpa [had] using this d
    have hfac2 : (N - a).factorial = (N - b).factorial * ∏ j ∈ Finset.range d, (N - b + 1 + j) := by
      have hNb : N - a = (N - b) + d := by omega
      have : ∀ t, ((N - b) + t).factorial =
          (N - b).factorial * ∏ j ∈ Finset.range t, ((N - b) + 1 + j) := by
        intro t; induction t with
        | zero => simp
        | succ t ih =>
          rw [← add_assoc, Nat.factorial_succ, ih, Finset.prod_range_succ]
          ring
      simpa [hNb] using this d
    have hprod_eq : (N.choose a : ℝ) * ∏ j ∈ Finset.range d, ((N - b + 1 + j : ℕ) : ℝ) =
        (N.choose b : ℝ) * ∏ j ∈ Finset.range d, ((a + 1 + j : ℕ) : ℝ) := by
      have hnat : N.choose a * (∏ j ∈ Finset.range d, (N - b + 1 + j)) *
          (a.factorial * (N - b).factorial) =
          N.choose b * (∏ j ∈ Finset.range d, (a + 1 + j)) *
          (a.factorial * (N - b).factorial) := by
        calc N.choose a * (∏ j ∈ Finset.range d, (N - b + 1 + j)) * (a.factorial * (N - b).factorial)
            = N.choose a * a.factorial * ((N - b).factorial * ∏ j ∈ Finset.range d, (N - b + 1 + j)) := by ring
          _ = N.choose a * a.factorial * (N - a).factorial := by rw [← hfac2]
          _ = N.factorial := hmul_a
          _ = N.choose b * b.factorial * (N - b).factorial := hmul_b.symm
          _ = N.choose b * (a.factorial * ∏ j ∈ Finset.range d, (a + 1 + j)) * (N - b).factorial := by rw [hfac1]
          _ = N.choose b * (∏ j ∈ Finset.range d, (a + 1 + j)) * (a.factorial * (N - b).factorial) := by ring
      have hfac_pos : 0 < a.factorial * (N - b).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      exact_mod_cast Nat.eq_of_mul_eq_mul_right hfac_pos hnat
    have hterm_ge : ∀ j < d,
        Real.exp (-60 / (n : ℝ)) * ((N - b + 1 + j : ℕ) : ℝ) ≤ ((a + 1 + j : ℕ) : ℝ) := by
      intro j hj
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hx0 : 0 ≤ (30 : ℝ) / n := by positivity
      have hx1 : (30 : ℝ) / n ≤ 1 / 2 := by
        rw [div_le_iff₀ hn0]
        linarith [show (60 : ℝ) ≤ n from by exact_mod_cast (by omega : 60 ≤ n)]
      have hexp := one_sub_ge_exp_neg_two hx0 hx1
      have hneg : -2 * ((30 : ℝ) / n) = -60 / n := by ring
      rw [hneg] at hexp
      have hden_pos : (0 : ℝ) < ((N - b + 1 + j : ℕ) : ℝ) := by positivity
      have hrat : 1 - (30 : ℝ) / n ≤ ((a + 1 + j : ℕ) : ℝ) / ((N - b + 1 + j : ℕ) : ℝ) := by
        rw [le_div_iff₀ hden_pos]
        have hn_real : (100 : ℝ) ≤ n := by exact_mod_cast hn
        have ha_lb : (N : ℝ) / 2 - 7 * n - 2 ≤ a := by
          have : N ≤ 2 * b + 1 := by omega
          have : (N : ℝ) ≤ 2 * b + 1 := by exact_mod_cast this
          have hba_le : b ≤ a + 7 * n + 1 := by omega
          have hba_real : (b : ℝ) ≤ a + 7 * n + 1 := by exact_mod_cast hba_le
          linarith
        have hNb_ub : ((N - b + 1 + j : ℕ) : ℝ) ≤ (N : ℝ) / 2 + 7 * n + 3 := by
          have : N - b ≤ b + 1 := by omega
          have hle1 : N - b + 1 + j ≤ b + 7 * n + 3 := by omega
          have hle2 : ((N - b + 1 + j : ℕ) : ℝ) ≤ b + 7 * n + 3 := by exact_mod_cast hle1
          have : 2 * b ≤ N := Nat.mul_div_le N 2
          have : (b : ℝ) ≤ (N : ℝ) / 2 := by
            have : (2 : ℝ) * b ≤ N := by exact_mod_cast this
            linarith
          linarith
        have hden_lb : (N : ℝ) / 2 ≤ ((N - b + 1 + j : ℕ) : ℝ) := by
          have : N ≤ 2 * (N - b + 1 + j) := by omega
          have : (N : ℝ) ≤ 2 * ((N - b + 1 + j : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hN_lb : (100 : ℝ) * n ≤ N := by exact_mod_cast hN_lb100
        have ha_ge : ((a + 1 + j : ℕ) : ℝ) ≥ ((N - b + 1 + j : ℕ) : ℝ) - (14 * n + 4) := by
          have : N - b ≤ b + 1 := by omega
          have hle1 : (N - b + 1 + j : ℕ) ≤ (a + 1 + j) + (14 * n + 4) := by omega
          have hle2 : ((N - b + 1 + j : ℕ) : ℝ) ≤ ((a + 1 + j : ℕ) : ℝ) + (14 * n + 4) := by
            exact_mod_cast hle1
          linarith
        have hstep1 : (1 - (30 : ℝ) / n) * ((N - b + 1 + j : ℕ) : ℝ) =
            ((N - b + 1 + j : ℕ) : ℝ) - (30 : ℝ) / n * ((N - b + 1 + j : ℕ) : ℝ) := by ring
        have hstep2 : (14 : ℝ) * n + 4 ≤ (30 : ℝ) / n * ((N - b + 1 + j : ℕ) : ℝ) := by
          have hN_ge : (N : ℝ) / 2 = (n : ℝ) * n / 2 := by rw [hN_def]; push_cast; ring
          have h15 : (30 : ℝ) / n * (N / 2) = 15 * n := by
            rw [hN_ge]; field_simp; ring
          have hmono := mul_le_mul_of_nonneg_left hden_lb (by positivity : 0 ≤ (30 : ℝ) / n)
          linarith
        linarith
      calc Real.exp (-60 / (n : ℝ)) * ((N - b + 1 + j : ℕ) : ℝ)
          ≤ (1 - (30 : ℝ) / n) * ((N - b + 1 + j : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hexp hden_pos.le
        _ ≤ ((a + 1 + j : ℕ) : ℝ) := (le_div_iff₀ hden_pos).mp hrat
    have hprod_le : Real.exp (-60 / (n : ℝ)) ^ d * ∏ j ∈ Finset.range d, ((N - b + 1 + j : ℕ) : ℝ) ≤
        ∏ j ∈ Finset.range d, ((a + 1 + j : ℕ) : ℝ) := by
      conv_lhs => lhs; rw [← Finset.card_range d]
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun j _ => by positivity) (fun j hj => hterm_ge j (Finset.mem_range.mp hj))
    have hexp_ge : Real.exp (-480) ≤ Real.exp (-60 / (n : ℝ)) ^ d := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hd' : (d : ℝ) ≤ 7 * n + 1 := by exact_mod_cast hd_le
      have hmul : (d : ℝ) * 60 ≤ 480 * (n : ℝ) := by
        have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith
      rw [show (d : ℝ) * (-60 / n) = -((d : ℝ) * 60 / n) by ring, neg_le_neg_iff, div_le_iff₀ hn0]
      exact hmul
    have hden_pos : 0 < ∏ j ∈ Finset.range d, ((N - b + 1 + j : ℕ) : ℝ) :=
      Finset.prod_pos fun j _ => by positivity
    have hfin : (N.choose b : ℝ) * Real.exp (-480) *
        ∏ j ∈ Finset.range d, ((N - b + 1 + j : ℕ) : ℝ) ≤
        (N.choose a : ℝ) * ∏ j ∈ Finset.range d, ((N - b + 1 + j : ℕ) : ℝ) := by
      calc (N.choose b : ℝ) * Real.exp (-480) *
            ∏ j ∈ Finset.range d, ((N - b + 1 + j : ℕ) : ℝ)
          ≤ (N.choose b : ℝ) * (Real.exp (-60 / (n : ℝ)) ^ d *
              ∏ j ∈ Finset.range d, ((N - b + 1 + j : ℕ) : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_right hexp_ge hden_pos.le
            have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (N.choose b))
            linarith
        _ ≤ (N.choose b : ℝ) * ∏ j ∈ Finset.range d, ((a + 1 + j : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
        _ = (N.choose a : ℝ) * ∏ j ∈ Finset.range d, ((N - b + 1 + j : ℕ) : ℝ) := hprod_eq.symm
    have hcancel := le_of_mul_le_mul_right hfin hden_pos
    linarith
  have hk_mid : Real.exp (-480) * (N.choose (N / 2) : ℝ) ≤ (N.choose k : ℝ) := by
    by_cases hle : k ≤ N / 2
    · exact hhalf_le k hle (by omega)
    · rw [← Nat.choose_symm hkN]
      exact hhalf_le (N - k) (by omega) (by omega)
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hN_cast : (n : ℝ) * n = (N : ℝ) := by rw [hN_def, Nat.cast_mul]
  rw [hN_cast, div_le_div_iff₀ hN1_pos h2N_pos]
  calc Real.exp (-480) * (2 : ℝ) ^ N
      ≤ Real.exp (-480) * (((N : ℝ) + 1) * (N.choose (N / 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left hmid_le (Real.exp_pos _).le
    _ = (Real.exp (-480) * (N.choose (N / 2) : ℝ)) * ((N : ℝ) + 1) := by ring
    _ ≤ (N.choose k : ℝ) * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_right hk_mid hN1_pos.le

lemma discrete_ivt (f : ℕ → ℝ) (k₁ k₂ : ℕ) (L U : ℝ)
    (hk : k₁ ≤ k₂) (hf1 : f k₁ ≤ L) (hf2 : U ≤ f k₂) (hLU : L ≤ U)
    (hstep : ∀ k ∈ Finset.Ico k₁ k₂, f (k + 1) - f k < U - L) :
    ∃ k ∈ Finset.Icc k₁ k₂, L ≤ f k ∧ f k ≤ U := by
  by_cases h1 : L ≤ f k₁
  · exact ⟨k₁, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩, h1, hf1.trans hLU⟩
  · push_neg at h1
    let S := (Finset.Icc k₁ k₂).filter (fun k => L ≤ f k)
    have hS : S.Nonempty := ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, le_rfl⟩, hLU.trans hf2⟩⟩
    let k := S.min' hS
    have hkS : k ∈ S := Finset.min'_mem S hS
    have hk_icc : k ∈ Finset.Icc k₁ k₂ := (Finset.mem_filter.mp hkS).1
    have hLk : L ≤ f k := (Finset.mem_filter.mp hkS).2
    have hk_gt : k₁ < k := by
      by_cases hkk₁ : k = k₁
      · exact absurd (hkk₁ ▸ hLk) (not_le_of_gt h1)
      · exact lt_of_le_of_ne (Finset.mem_Icc.mp hk_icc).1 (Ne.symm hkk₁)
    have hk1_lt : k - 1 < k := Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hk_gt) Nat.one_pos
    have hk1_icc : k - 1 ∈ Finset.Icc k₁ k₂ :=
      Finset.mem_Icc.mpr ⟨Nat.le_sub_of_add_le hk_gt, (Nat.sub_le k 1).trans (Finset.mem_Icc.mp hk_icc).2⟩
    have hk1_notS : k - 1 ∉ S := fun h => absurd (Finset.min'_le S _ h) (not_le_of_gt hk1_lt)
    have hfk1 : f (k - 1) < L := by
      by_contra hge
      push Not at hge
      exact hk1_notS (Finset.mem_filter.mpr ⟨hk1_icc, hge⟩)
    have hico : k - 1 ∈ Finset.Ico k₁ k₂ :=
      Finset.mem_Ico.mpr ⟨Nat.le_sub_of_add_le hk_gt,
        lt_of_lt_of_le hk1_lt (Finset.mem_Icc.mp hk_icc).2⟩
    have hs := hstep (k - 1) hico
    have hkeq : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
    rw [hkeq] at hs
    exact ⟨k, hk_icc, hLk, by linarith⟩

lemma finset_paley_zygmund {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (T c : ℝ) (hT0 : 0 ≤ T) (hc : 0 ≤ c)
    (hT : (s.card : ℝ) * T ≤ (1 - c) * ∑ x ∈ s, f x) :
    c ^ 2 * (∑ x ∈ s, f x) ^ 2 ≤
      ((s.filter (fun x => T ≤ f x)).card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  let A := s.filter (fun x => T ≤ f x)
  let B := s.filter (fun x => ¬ T ≤ f x)
  have hsplit : ∑ x ∈ s, f x = ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
    simpa [A, B] using (Finset.sum_filter_add_sum_filter_not s (fun x => T ≤ f x) f).symm
  have hB : ∑ x ∈ B, f x ≤ (s.card : ℝ) * T := by
    calc ∑ x ∈ B, f x
        ≤ ∑ _x ∈ B, T := Finset.sum_le_sum fun x hx => le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2)
      _ = (B.card : ℝ) * T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s.card : ℝ) * T := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _)) hT0
  have hA : c * ∑ x ∈ s, f x ≤ ∑ x ∈ A, f x := by linarith
  have hcs : (∑ x ∈ A, (1 : ℝ) * f x) ^ 2 ≤
      (∑ _x ∈ A, (1 : ℝ) ^ 2) * (∑ x ∈ A, (f x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hA_sub : ∑ x ∈ A, (f x) ^ 2 ≤ ∑ x ∈ s, (f x) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => sq_nonneg _
  have hA_sq : (c * ∑ x ∈ s, f x) ^ 2 ≤ (∑ x ∈ A, f x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc (Finset.sum_nonneg hf)) hA 2
  calc c ^ 2 * (∑ x ∈ s, f x) ^ 2
      = (c * ∑ x ∈ s, f x) ^ 2 := by ring
    _ ≤ (∑ x ∈ A, f x) ^ 2 := hA_sq
    _ ≤ (A.card : ℝ) * ∑ x ∈ A, (f x) ^ 2 := hcs
    _ ≤ (A.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 :=
        mul_le_mul_of_nonneg_left hA_sub (Nat.cast_nonneg _)

abbrev PermMat (n : ℕ) : Type := Fin (n * n) ≃ Fin n × Fin n

lemma badLow_card_le (n : ℕ) (hn100 : 100 ≤ n) :
    (((Finset.univ : Finset (PermMat n)).filter (fun π =>
      ((n.factorial : ℝ) / (2 : ℝ) ^ n) / 2 ≤
        (permSet (setOfPerm (n * n / 2 - 7 * n)
          ((Nat.sub_le _ _).trans (Nat.div_le_self _ _)) π) : ℝ))).card : ℝ) ≤
      (1 / 1000 : ℝ) * ((n * n).factorial : ℝ) := by
  set N := n * n
  have hN_def : N = n * n := rfl
  have hN_lb100 : 100 * n ≤ N := by nlinarith
  have hhalf_ge : 40 * n ≤ N / 2 := by omega
  set k₁ := N / 2 - 7 * n
  have hk1N : k₁ ≤ N := by omega
  have hnk1 : n ≤ k₁ := by omega
  set μ₀ : ℝ := (n.factorial : ℝ) / (2 : ℝ) ^ n
  have hμ₀_pos : 0 < μ₀ := by positivity
  let BadLow := (Finset.univ : Finset (PermMat n)).filter
    (fun π => μ₀ / 2 ≤ (permSet (setOfPerm k₁ hk1N π) : ℝ))
  change (BadLow.card : ℝ) ≤ (1 / 1000 : ℝ) * (N.factorial : ℝ)
  have hsum_nat := sum_perm_setOfPerm (n := n) (k := k₁) hk1N permSet
  rw [sum_powersetCard_permSet hnk1] at hsum_nat
  have hchoose_pos : (0 : ℝ) < (N.choose k₁ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk1N)
  have hNd_pos : (0 : ℝ) < (N.descFactorial n : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by nlinarith))
  have hsum_real : ∑ π : PermMat n, (permSet (setOfPerm k₁ hk1N π) : ℝ) =
      (N.factorial : ℝ) * (n.factorial : ℝ) *
        ((k₁.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) := by
    have h1 : (∑ π : PermMat n, (permSet (setOfPerm k₁ hk1N π) : ℝ)) * (N.choose k₁ : ℝ) =
        (N.factorial : ℝ) * ((n.factorial : ℝ) * ((N - n).choose (k₁ - n) : ℝ)) := by
      exact_mod_cast hsum_nat
    have hcd : ((N - n).choose (k₁ - n) : ℝ) * (N.descFactorial n : ℝ) =
        (N.choose k₁ : ℝ) * (k₁.descFactorial n : ℝ) := by
      exact_mod_cast choose_descFactorial hk1N hnk1
    have hmul : (∑ π : PermMat n, (permSet (setOfPerm k₁ hk1N π) : ℝ)) *
        (N.descFactorial n : ℝ) * (N.choose k₁ : ℝ) =
        ((N.factorial : ℝ) * (n.factorial : ℝ) * (k₁.descFactorial n : ℝ)) * (N.choose k₁ : ℝ) := by
      calc (∑ π : PermMat n, (permSet (setOfPerm k₁ hk1N π) : ℝ)) *
            (N.descFactorial n : ℝ) * (N.choose k₁ : ℝ)
          = ((∑ π : PermMat n, (permSet (setOfPerm k₁ hk1N π) : ℝ)) * (N.choose k₁ : ℝ)) *
              (N.descFactorial n : ℝ) := by ring
        _ = (N.factorial : ℝ) * (n.factorial : ℝ) *
              (((N - n).choose (k₁ - n) : ℝ) * (N.descFactorial n : ℝ)) := by rw [h1]; ring
        _ = ((N.factorial : ℝ) * (n.factorial : ℝ) * (k₁.descFactorial n : ℝ)) *
              (N.choose k₁ : ℝ) := by rw [hcd]; ring
    have hcancel := mul_right_cancel₀ hchoose_pos.ne' hmul
    rw [mul_div_assoc', eq_div_iff hNd_pos.ne']
    exact hcancel
  have hratio1 : (k₁.descFactorial n : ℝ) / (N.descFactorial n : ℝ) ≤ ((k₁ : ℝ) / (N : ℝ)) ^ n :=
    descFactorial_ratio_le hk1N hnk1 (by nlinarith)
  have hk1_rat : (k₁ : ℝ) / (N : ℝ) ≤ (1 / 2 : ℝ) * (1 - 14 / (n : ℝ)) := by
    have hN_pos' : (0 : ℝ) < N := Nat.cast_pos.mpr (by nlinarith)
    have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hN_pos']
    have hk1_le : (k₁ : ℝ) ≤ (N : ℝ) / 2 - 7 * n := by
      have h1 : k₁ + 7 * n ≤ N / 2 := by omega
      have h2 : 2 * (k₁ + 7 * n) ≤ N := by omega
      have h3 : (2 : ℝ) * ((k₁ : ℝ) + 7 * n) ≤ N := by exact_mod_cast h2
      linarith
    have hN_eq : (N : ℝ) = (n : ℝ) * n := by rw [hN_def]; push_cast; ring
    calc (k₁ : ℝ) ≤ (N : ℝ) / 2 - 7 * n := hk1_le
      _ = (1 / 2 : ℝ) * (1 - 14 / (n : ℝ)) * N := by
          rw [hN_eq]; field_simp; ring
  have hexp_bound : ((1 - 14 / (n : ℝ)) : ℝ) ^ n ≤ Real.exp (-14) := by
    have h1 : 1 - 14 / (n : ℝ) ≤ Real.exp (-14 / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (-14 / (n : ℝ)),
        show (1 : ℝ) - 14 / (n : ℝ) = -14 / (n : ℝ) + 1 by ring]
    have hnonneg : 0 ≤ 1 - 14 / (n : ℝ) := by
      have hn_pos' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rw [sub_nonneg, div_le_one hn_pos']
      exact_mod_cast (by omega : 14 ≤ n)
    calc (1 - 14 / (n : ℝ)) ^ n ≤ (Real.exp (-14 / (n : ℝ))) ^ n := pow_le_pow_left₀ hnonneg h1 n
      _ = Real.exp (-14) := by
          rw [← Real.exp_nat_mul]
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          congr 1; field_simp
  have hexp14_ub : Real.exp (-14) ≤ (1 / 2000 : ℝ) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos 14) (by norm_num)]
    have hsum_exp : ∑ r ∈ Finset.range 5, (14 : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp 14 :=
      Real.sum_le_exp_of_nonneg (by norm_num) _
    have hnum : (2000 : ℝ) ≤ ∑ r ∈ Finset.range 5, (14 : ℝ) ^ r / (r.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hpow_ub : ((k₁ : ℝ) / (N : ℝ)) ^ n ≤ (1 / 2 : ℝ) ^ n * (1 / 2000 : ℝ) := by
    calc ((k₁ : ℝ) / (N : ℝ)) ^ n
        ≤ ((1 / 2 : ℝ) * (1 - 14 / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) hk1_rat n
      _ = (1 / 2 : ℝ) ^ n * (1 - 14 / (n : ℝ)) ^ n := mul_pow _ _ _
      _ ≤ (1 / 2 : ℝ) ^ n * Real.exp (-14) := mul_le_mul_of_nonneg_left hexp_bound (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ n * (1 / 2000 : ℝ) := mul_le_mul_of_nonneg_left hexp14_ub (by positivity)
  have hE1_ub : ∑ π : PermMat n, (permSet (setOfPerm k₁ hk1N π) : ℝ) ≤
      (N.factorial : ℝ) * μ₀ / 2000 := by
    rw [hsum_real]
    calc (N.factorial : ℝ) * (n.factorial : ℝ) * ((k₁.descFactorial n : ℝ) / (N.descFactorial n : ℝ))
        ≤ (N.factorial : ℝ) * (n.factorial : ℝ) * ((1 / 2 : ℝ) ^ n * (1 / 2000 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hratio1.trans hpow_ub) (by positivity)
      _ = (N.factorial : ℝ) * μ₀ / 2000 := by
          simp only [μ₀, one_div, inv_pow]; ring
  have hmarkov : (BadLow.card : ℝ) * (μ₀ / 2) ≤
      ∑ π : PermMat n, (permSet (setOfPerm k₁ hk1N π) : ℝ) := by
    calc (BadLow.card : ℝ) * (μ₀ / 2)
        = ∑ _π ∈ BadLow, (μ₀ / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ π ∈ BadLow, (permSet (setOfPerm k₁ hk1N π) : ℝ) :=
          Finset.sum_le_sum fun π hπ => (Finset.mem_filter.mp hπ).2
      _ ≤ ∑ π : PermMat n, (permSet (setOfPerm k₁ hk1N π) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  nlinarith

lemma goodHigh_card_ge (n : ℕ) (hn100 : 100 ≤ n) :
    (0.045 : ℝ) * ((n * n).factorial : ℝ) ≤
      (((Finset.univ : Finset (PermMat n)).filter (fun π =>
        2 * ((n.factorial : ℝ) / (2 : ℝ) ^ n) ≤
          (permSet (setOfPerm (n * n / 2 + 7 * n)
            (by have : 14 * n ≤ n * n := by nlinarith
                omega) π) : ℝ))).card : ℝ) := by
  set N := n * n
  have hN_def : N = n * n := rfl
  have hN_lb100 : 100 * n ≤ N := by nlinarith
  have hhalf_ge : 40 * n ≤ N / 2 := by omega
  set k₂ := N / 2 + 7 * n
  have hk2_le_N : k₂ ≤ N := by omega
  have hnk2 : n ≤ k₂ := by omega
  have h2nk2 : 2 * n ≤ k₂ := by omega
  have hk2_half : N / 2 ≤ k₂ := Nat.le_add_right _ _
  set μ₀ : ℝ := (n.factorial : ℝ) / (2 : ℝ) ^ n
  have hμ₀_pos : 0 < μ₀ := by positivity
  have hNfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hchoose_pos : (0 : ℝ) < (N.choose k₂ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk2_le_N)
  have hNd_pos : (0 : ℝ) < (N.descFactorial n : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by nlinarith))
  have hPermMat_card : Fintype.card (PermMat n) = N.factorial := by
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) finProdFinEquiv),
      Fintype.card_perm, Fintype.card_fin]
  let E₂ := ∑ π : PermMat n, (permSet (setOfPerm k₂ hk2_le_N π) : ℝ)
  let S₂ := ∑ π : PermMat n, (permSet (setOfPerm k₂ hk2_le_N π) : ℝ) ^ 2
  have hE2_eq : E₂ = (N.factorial : ℝ) * (n.factorial : ℝ) *
      ((k₂.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) := by
    have h1 : E₂ * (N.choose k₂ : ℝ) =
        (N.factorial : ℝ) * ((n.factorial : ℝ) * ((N - n).choose (k₂ - n) : ℝ)) := by
      have hnat := sum_perm_setOfPerm (n := n) (k := k₂) hk2_le_N permSet
      rw [sum_powersetCard_permSet hnk2] at hnat
      dsimp only [E₂]
      exact_mod_cast hnat
    have hcd : ((N - n).choose (k₂ - n) : ℝ) * (N.descFactorial n : ℝ) =
        (N.choose k₂ : ℝ) * (k₂.descFactorial n : ℝ) := by
      exact_mod_cast choose_descFactorial hk2_le_N hnk2
    have hmul : E₂ * (N.descFactorial n : ℝ) * (N.choose k₂ : ℝ) =
        ((N.factorial : ℝ) * (n.factorial : ℝ) * (k₂.descFactorial n : ℝ)) * (N.choose k₂ : ℝ) := by
      calc E₂ * (N.descFactorial n : ℝ) * (N.choose k₂ : ℝ)
          = (E₂ * (N.choose k₂ : ℝ)) * (N.descFactorial n : ℝ) := by ring
        _ = (N.factorial : ℝ) * (n.factorial : ℝ) *
              (((N - n).choose (k₂ - n) : ℝ) * (N.descFactorial n : ℝ)) := by rw [h1]; ring
        _ = ((N.factorial : ℝ) * (n.factorial : ℝ) * (k₂.descFactorial n : ℝ)) *
              (N.choose k₂ : ℝ) := by rw [hcd]; ring
    have hcancel := mul_right_cancel₀ hchoose_pos.ne' hmul
    rw [mul_div_assoc', eq_div_iff hNd_pos.ne']
    exact hcancel
  have hratio2_lb : (1 / 2 : ℝ) ^ n * (240 : ℝ) ≤
      (k₂.descFactorial n : ℝ) / (N.descFactorial n : ℝ) := by
    have hg := descFactorial_ratio_ge hk2_le_N hnk2
    have hk2_sub : (1 / 2 : ℝ) * (1 + 11 / (n : ℝ)) ≤ ((k₂ - n : ℕ) : ℝ) / (N : ℝ) := by
      have hN_pos' : (0 : ℝ) < N := Nat.cast_pos.mpr (by nlinarith)
      rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hN_pos']
      have hN_eq : (N : ℝ) = (n : ℝ) * n := by rw [hN_def]; push_cast; ring
      have hk2_ge : (N : ℝ) / 2 - 1 + 6 * n ≤ ((k₂ - n : ℕ) : ℝ) := by
        have hsub : k₂ - n = N / 2 + 6 * n := by omega
        rw [hsub]
        have : N ≤ 2 * (N / 2) + 1 := by omega
        have : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
        push_cast; linarith
      have hn100' : (100 : ℝ) ≤ n := by exact_mod_cast hn100
      calc (1 + 11 / (n : ℝ)) * N
          = (n : ℝ) * n + 11 * n := by rw [hN_eq]; field_simp
        _ ≤ 2 * ((N / 2 - 1 + 6 * n) : ℝ) := by rw [hN_eq]; nlinarith
        _ ≤ ((k₂ - n : ℕ) : ℝ) * 2 := by linarith
    have hpow_ge : (240 : ℝ) ≤ (1 + 11 / (n : ℝ)) ^ n := by
      rw [add_comm (1 : ℝ) (11 / (n : ℝ)), add_pow]
      have hsub : Finset.range 4 ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
      have hsum_le : ∑ m ∈ Finset.range 4, (11 / (n : ℝ)) ^ m * (1 : ℝ) ^ (n - m) * (n.choose m : ℝ) ≤
          ∑ m ∈ Finset.range (n + 1), (11 / (n : ℝ)) ^ m * (1 : ℝ) ^ (n - m) * (n.choose m : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      have hc2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have h1 : 2 * n.choose 2 = n * (n - 1) := by
          have hdf := Nat.descFactorial_eq_factorial_mul_choose n 2
          rw [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_succ,
            Finset.prod_range_zero, Nat.sub_zero, one_mul] at hdf
          have hf2 : Nat.factorial 2 = 2 := by decide
          rw [hf2] at hdf
          exact hdf.symm
        have h2 : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          have := congrArg (Nat.cast (R := ℝ)) h1
          push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
          exact this
        linarith
      have hc3 : (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
        have h1 : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
          have hdf := Nat.descFactorial_eq_factorial_mul_choose n 3
          rw [Nat.descFactorial_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_succ,
            Finset.prod_range_succ, Finset.prod_range_zero, Nat.sub_zero, one_mul] at hdf
          have hf3 : Nat.factorial 3 = 6 := by decide
          rw [hf3] at hdf
          exact hdf.symm
        have h2 : (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
          have := congrArg (Nat.cast (R := ℝ)) h1
          push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at this
          exact this
        linarith
      have h4 : ∑ m ∈ Finset.range 4, (11 / (n : ℝ)) ^ m * (1 : ℝ) ^ (n - m) * (n.choose m : ℝ) =
          1 + 11 + 121 * ((n : ℝ) - 1) / (2 * (n : ℝ)) +
            1331 * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (6 * (n : ℝ) ^ 2) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          one_pow, mul_one, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
          Nat.cast_one, hc2, hc3]
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        field_simp; ring
      have hn100' : (100 : ℝ) ≤ n := by exact_mod_cast hn100
      have hterm2 : (59 : ℝ) ≤ 121 * ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hterm3 : (210 : ℝ) ≤ 1331 * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (6 * (n : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    calc (1 / 2 : ℝ) ^ n * 240
        ≤ (1 / 2 : ℝ) ^ n * (1 + 11 / (n : ℝ)) ^ n :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = ((1 / 2 : ℝ) * (1 + 11 / (n : ℝ))) ^ n := (mul_pow _ _ _).symm
      _ ≤ (((k₂ - n : ℕ) : ℝ) / (N : ℝ)) ^ n :=
          pow_le_pow_left₀ (by positivity) hk2_sub n
      _ ≤ (k₂.descFactorial n : ℝ) / (N.descFactorial n : ℝ) := hg
  have hE2_lb : 240 * ((N.factorial : ℝ) * μ₀) ≤ E₂ := by
    rw [hE2_eq]
    calc 240 * ((N.factorial : ℝ) * μ₀)
        = (N.factorial : ℝ) * (n.factorial : ℝ) * ((1 / 2 : ℝ) ^ n * 240) := by
          simp only [μ₀, one_div, inv_pow]; ring
      _ ≤ (N.factorial : ℝ) * (n.factorial : ℝ) * ((k₂.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio2_lb (by positivity)
  have hS2_ub : S₂ ≤ 21 * E₂ ^ 2 / (N.factorial : ℝ) := by
    have hsum_nat := sum_perm_setOfPerm (n := n) (k := k₂) hk2_le_N (fun S => (permSet S) ^ 2)
    have hsq_nat := sum_powersetCard_permSet_sq h2nk2
    have hS2_le1 : S₂ * (N.choose k₂ : ℝ) ≤
        (N.factorial : ℝ) * (n.factorial : ℝ) * ∑ r ∈ Finset.range (n + 1),
          ((n.choose r * (n - r).factorial : ℕ) : ℝ) *
            ((N - (2 * n - r)).choose (k₂ - (2 * n - r)) : ℝ) := by
      have h1 : S₂ * (N.choose k₂ : ℝ) =
          (N.factorial : ℝ) * ∑ S ∈ Finset.powersetCard k₂ (Finset.univ : Finset (Fin n × Fin n)),
            (permSet S : ℝ) ^ 2 := by
        dsimp only [S₂]
        exact_mod_cast hsum_nat
      have h2 : (∑ S ∈ Finset.powersetCard k₂ (Finset.univ : Finset (Fin n × Fin n)),
            (permSet S : ℝ) ^ 2) ≤
          (n.factorial : ℝ) * ∑ r ∈ Finset.range (n + 1),
            ((n.choose r * (n - r).factorial : ℕ) : ℝ) *
              ((N - (2 * n - r)).choose (k₂ - (2 * n - r)) : ℝ) := by
        exact_mod_cast hsq_nat
      exact (h1.le.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N.factorial))).trans_eq
        (mul_assoc _ _ _).symm
    have hterm_le : ∀ r ∈ Finset.range (n + 1),
        ((n.choose r * (n - r).factorial : ℕ) : ℝ) *
          (((N - (2 * n - r)).choose (k₂ - (2 * n - r)) : ℝ) / (N.choose k₂ : ℝ)) ≤
        (n.factorial : ℝ) * ((k₂.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 *
          ((3 : ℝ) ^ r / (r.factorial : ℝ)) := by
      intro r hr
      have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hfac_eq : ((n.choose r * (n - r).factorial : ℕ) : ℝ) * (r.factorial : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast (by
          calc n.choose r * (n - r).factorial * r.factorial
              = n.choose r * r.factorial * (n - r).factorial := by ring
            _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hrn)
      have hcd := choose_descFactorial hk2_le_N (by omega : 2 * n - r ≤ k₂)
      have hcd_r : ((N - (2 * n - r)).choose (k₂ - (2 * n - r)) : ℝ) / (N.choose k₂ : ℝ) =
          (k₂.descFactorial (2 * n - r) : ℝ) / (N.descFactorial (2 * n - r) : ℝ) := by
        have hNd2 : (0 : ℝ) < (N.descFactorial (2 * n - r) : ℝ) :=
          Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
        have hcd' : ((N - (2 * n - r)).choose (k₂ - (2 * n - r)) : ℝ) * (N.descFactorial (2 * n - r) : ℝ) =
            (N.choose k₂ : ℝ) * (k₂.descFactorial (2 * n - r) : ℝ) := by exact_mod_cast hcd
        rw [div_eq_div_iff hchoose_pos.ne' hNd2.ne', mul_comm (k₂.descFactorial (2 * n - r) : ℝ) _]
        exact hcd'
      have hsm := descFactorial_second_moment_ratio (n := n) (k := k₂) (m := 2 * n - r)
        (by omega) hk2_le_N (by omega) (by omega) (by omega)
      have hsub_r : 2 * n - (2 * n - r) = r := by omega
      rw [hsub_r] at hsm
      have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hfac_div : ((n.choose r * (n - r).factorial : ℕ) : ℝ) = (n.factorial : ℝ) / (r.factorial : ℝ) :=
        eq_div_of_mul_eq hrf_pos.ne' hfac_eq
      rw [hcd_r, hfac_div]
      calc ((n.factorial : ℝ) / (r.factorial : ℝ)) *
            ((k₂.descFactorial (2 * n - r) : ℝ) / (N.descFactorial (2 * n - r) : ℝ))
          ≤ ((n.factorial : ℝ) / (r.factorial : ℝ)) *
              (((k₂.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 * (3 : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hsm (by positivity)
        _ = (n.factorial : ℝ) * ((k₂.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 *
              ((3 : ℝ) ^ r / (r.factorial : ℝ)) := by ring
    have hS2_div : S₂ ≤ (N.factorial : ℝ) * (n.factorial : ℝ) ^ 2 *
        ((k₂.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 *
        ∑ r ∈ Finset.range (n + 1), (3 : ℝ) ^ r / (r.factorial : ℝ) := by
      rw [← le_div_iff₀ hchoose_pos] at hS2_le1
      calc S₂ ≤ (N.factorial : ℝ) * (n.factorial : ℝ) *
            ∑ r ∈ Finset.range (n + 1), ((n.choose r * (n - r).factorial : ℕ) : ℝ) *
              (((N - (2 * n - r)).choose (k₂ - (2 * n - r)) : ℝ) / (N.choose k₂ : ℝ)) := by
            have heq : (N.factorial : ℝ) * (n.factorial : ℝ) *
                (∑ r ∈ Finset.range (n + 1), ((n.choose r * (n - r).factorial : ℕ) : ℝ) *
                  ((N - (2 * n - r)).choose (k₂ - (2 * n - r)) : ℝ)) / (N.choose k₂ : ℝ) =
                (N.factorial : ℝ) * (n.factorial : ℝ) *
                  ∑ r ∈ Finset.range (n + 1), ((n.choose r * (n - r).factorial : ℕ) : ℝ) *
                    (((N - (2 * n - r)).choose (k₂ - (2 * n - r)) : ℝ) / (N.choose k₂ : ℝ)) := by
              rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
            exact hS2_le1.trans_eq heq
        _ ≤ (N.factorial : ℝ) * (n.factorial : ℝ) *
            ∑ r ∈ Finset.range (n + 1), (n.factorial : ℝ) *
              ((k₂.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 *
              ((3 : ℝ) ^ r / (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
        _ = (N.factorial : ℝ) * (n.factorial : ℝ) ^ 2 *
            ((k₂.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 *
            ∑ r ∈ Finset.range (n + 1), (3 : ℝ) ^ r / (r.factorial : ℝ) := by
            rw [← Finset.mul_sum]; ring
    calc S₂ ≤ (N.factorial : ℝ) * (n.factorial : ℝ) ^ 2 *
            ((k₂.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 * 21 :=
          hS2_div.trans (mul_le_mul_of_nonneg_left (sum_three_pow_div_factorial_le n) (by positivity))
      _ = 21 * E₂ ^ 2 / (N.factorial : ℝ) := by
          rw [hE2_eq]; field_simp [hNfac_pos.ne']
  have hpz := finset_paley_zygmund (Finset.univ : Finset (PermMat n))
    (fun π => (permSet (setOfPerm k₂ hk2_le_N π) : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (2 * μ₀) (119 / 120 : ℝ) (by positivity) (by norm_num) (by
      rw [Finset.card_univ, hPermMat_card]
      have : (1 - (119 / 120 : ℝ)) = 1 / 120 := by norm_num
      rw [this]
      linarith)
  have hE2_pos : 0 < E₂ := by
    have : 0 < (N.factorial : ℝ) * μ₀ := mul_pos hNfac_pos hμ₀_pos
    linarith
  let GoodHigh := (Finset.univ : Finset (PermMat n)).filter
    (fun π => 2 * μ₀ ≤ (permSet (setOfPerm k₂ hk2_le_N π) : ℝ))
  change (0.045 : ℝ) * (N.factorial : ℝ) ≤ (GoodHigh.card : ℝ)
  have hcard_pz : (119 / 120 : ℝ) ^ 2 * E₂ ^ 2 ≤ (GoodHigh.card : ℝ) * (21 * E₂ ^ 2 / (N.factorial : ℝ)) :=
    hpz.trans (mul_le_mul_of_nonneg_left hS2_ub (Nat.cast_nonneg _))
  exact le_of_mul_le_mul_right (by
    calc (0.045 : ℝ) * (N.factorial : ℝ) * E₂ ^ 2
        ≤ ((119 / 120 : ℝ) ^ 2 / 21) * (N.factorial : ℝ) * E₂ ^ 2 := by
          nlinarith [sq_nonneg E₂, hNfac_pos]
      _ ≤ (GoodHigh.card : ℝ) * E₂ ^ 2 := by
          have h1 : (119 / 120 : ℝ) ^ 2 * E₂ ^ 2 ≤
              (GoodHigh.card : ℝ) * (21 * E₂ ^ 2) / (N.factorial : ℝ) := by
            simpa only [mul_div_assoc] using hcard_pz
          rw [le_div_iff₀ hNfac_pos] at h1
          linarith) (sq_pos_of_pos hE2_pos)

lemma badJump_step_le (n k : ℕ) (hn100 : 100 ≤ n) (hk1 : n * n / 2 - 7 * n ≤ k)
    (hk2 : k < n * n / 2 + 7 * n) :
    ∑ π : PermMat n,
        ((permSet (setOfPerm (k + 1)
          (by have : 14 * n ≤ n * n := by nlinarith
              omega) π) : ℝ) -
          (permSet (setOfPerm k
          (by have : 14 * n ≤ n * n := by nlinarith
              omega) π) : ℝ)) ^ 2 ≤
      ((n * n).factorial : ℝ) * (378 * Real.exp 28 / (n : ℝ) ^ 2) *
        ((n.factorial : ℝ) / (2 : ℝ) ^ (n * 1)) ^ 2 := by
  set N := n * n
  have hN_def : N = n * n := rfl
  have hN_lb100 : 100 * n ≤ N := by nlinarith
  have hhalf_ge : 40 * n ≤ N / 2 := by omega
  have hk1' : k + 1 ≤ N := by omega
  have hkN : k ≤ N := by omega
  have h2nk : 2 * n ≤ k := by omega
  set μ₀ : ℝ := (n.factorial : ℝ) / (2 : ℝ) ^ n
  have hμ₀_pos : 0 < μ₀ := by positivity
  have hN_sub_pos : (0 : ℝ) < (N - k : ℕ) := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : (0 : ℝ) < (N.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
  have hsum_nat := sum_perm_setOfPerm_pair hk1' (fun S e => (permSet (insert e S) - permSet S) ^ 2)
  have hmin_nat := sum_minor_sq_le h2nk
  have hstep_eq : ∀ π : PermMat n,
      ((permSet (setOfPerm (k + 1) hk1' π) : ℝ) - (permSet (setOfPerm k hkN π) : ℝ)) ^ 2 =
      (((permSet (insert (π ⟨k, hk1'⟩) (setOfPerm k hkN π)) -
        permSet (setOfPerm k hkN π)) ^ 2 : ℕ) : ℝ) := by
    intro π
    rw [setOfPerm_succ hk1']
    have hle : permSet (setOfPerm k hkN π) ≤
        permSet (insert (π ⟨k, hk1'⟩) (setOfPerm k hkN π)) := by
      unfold permSet
      exact Finset.card_le_card fun σ hσ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        exact hσ.trans (Finset.subset_insert _ _)
    rw [Nat.cast_pow, Nat.cast_sub hle]
  simp_rw [hstep_eq]
  have h1 : (∑ π : PermMat n, (((permSet (insert (π ⟨k, hk1'⟩) (setOfPerm k hkN π)) -
        permSet (setOfPerm k hkN π)) ^ 2 : ℕ) : ℝ)) * ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ)) =
      (N.factorial : ℝ) * ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
        ∑ e ∈ Finset.univ \ S, ((permSet (insert e S) - permSet S : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hsum_nat
  have h2 : (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
        ∑ e ∈ Finset.univ \ S, ((permSet (insert e S) - permSet S : ℕ) : ℝ) ^ 2) ≤
      (n.factorial : ℝ) * ∑ r ∈ Finset.Icc 1 n,
        (r : ℝ) * ((n.choose r * (n - r).factorial : ℕ) : ℝ) *
          ((N - (2 * n - r)).choose (k - (2 * n - r - 1)) : ℝ) := by
    exact_mod_cast hmin_nat
  have hterm_r : ∀ r ∈ Finset.Icc 1 n,
      (r : ℝ) * ((n.choose r * (n - r).factorial : ℕ) : ℝ) *
        (((N - (2 * n - r)).choose (k - (2 * n - r - 1)) : ℝ) /
          ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ))) ≤
      (n.factorial : ℝ) * (2 / (n : ℝ) ^ 2) *
        ((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 *
        (9 * (3 : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) := by
    intro r hr
    obtain ⟨hr1, hrn⟩ := Finset.mem_Icc.mp hr
    set m' := 2 * n - r - 1
    have hm'_le : m' ≤ 2 * n := by omega
    have hm'_ge : n - 1 ≤ m' := by omega
    have hN_m'_pos : (0 : ℝ) < ((N - m' : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbin_cancel : ((N - m' : ℕ) : ℝ) * ((N - (2 * n - r)).choose (k - m') : ℝ) =
        ((N - k : ℕ) : ℝ) * ((N - m').choose (k - m') : ℝ) := by
      have hsub1 : N - (2 * n - r) = (N - m') - 1 := by omega
      have hnat : (N - m') * ((N - m') - 1).choose (k - m') =
          ((N - m') - (k - m')) * (N - m').choose (k - m') := by
        have ha1 : k - m' ≤ N - m' := by omega
        have ha2 : k - m' ≤ (N - m') - 1 := by omega
        have hch1 := Nat.choose_mul_factorial_mul_factorial ha1
        have hch2 := Nat.choose_mul_factorial_mul_factorial ha2
        have hfac_a : (N - m').factorial = (N - m') * ((N - m') - 1).factorial := by
          rw [← Nat.mul_factorial_pred (by omega : N - m' ≠ 0)]
        have hfac_b : ((N - m') - (k - m')).factorial =
            ((N - m') - (k - m')) * (((N - m') - 1) - (k - m')).factorial := by
          have hpos' : (N - m') - (k - m') ≠ 0 := by omega
          have heq' : ((N - m') - (k - m')) - 1 = ((N - m') - 1) - (k - m') := by omega
          rw [← heq', ← Nat.mul_factorial_pred hpos']
        have hfpos : 0 < (k - m').factorial * (((N - m') - 1) - (k - m')).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_right hfpos
        calc (N - m') * ((N - m') - 1).choose (k - m') *
              ((k - m').factorial * (((N - m') - 1) - (k - m')).factorial)
            = (N - m') * (((N - m') - 1).choose (k - m') * (k - m').factorial *
                (((N - m') - 1) - (k - m')).factorial) := by ring
          _ = (N - m') * ((N - m') - 1).factorial := by rw [hch2]
          _ = (N - m').factorial := hfac_a.symm
          _ = (N - m').choose (k - m') * (k - m').factorial * ((N - m') - (k - m')).factorial := hch1.symm
          _ = ((N - m') - (k - m')) * (N - m').choose (k - m') *
              ((k - m').factorial * (((N - m') - 1) - (k - m')).factorial) := by
                rw [hfac_b]; ring
      have heq_sub : (N - m') - (k - m') = N - k := by omega
      rw [hsub1]
      exact_mod_cast (heq_sub ▸ hnat)
    have hcd := choose_descFactorial hkN (by omega : m' ≤ k)
    have hNd2 : (0 : ℝ) < (N.descFactorial m' : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    have hcd_r : ((N - (2 * n - r)).choose (k - m') : ℝ) /
          ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ)) =
        ((k.descFactorial m' : ℝ) / (N.descFactorial m' : ℝ)) / ((N - m' : ℕ) : ℝ) := by
      have hcd' : ((N - m').choose (k - m') : ℝ) * (N.descFactorial m' : ℝ) =
          (N.choose k : ℝ) * (k.descFactorial m' : ℝ) := by exact_mod_cast hcd
      have hlhs : ((N - (2 * n - r)).choose (k - m') : ℝ) * ((N - m' : ℕ) : ℝ) * (N.descFactorial m' : ℝ) =
          (k.descFactorial m' : ℝ) * ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ)) := by
        calc ((N - (2 * n - r)).choose (k - m') : ℝ) * ((N - m' : ℕ) : ℝ) * (N.descFactorial m' : ℝ)
            = (((N - m' : ℕ) : ℝ) * ((N - (2 * n - r)).choose (k - m') : ℝ)) * (N.descFactorial m' : ℝ) := by ring
          _ = ((N - k : ℕ) : ℝ) * (((N - m').choose (k - m') : ℝ) * (N.descFactorial m' : ℝ)) := by
              rw [hbin_cancel]; ring
          _ = (k.descFactorial m' : ℝ) * ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ)) := by
              rw [hcd']; ring
      rw [div_div, div_eq_div_iff (by positivity) (by positivity), mul_comm (N.descFactorial m' : ℝ) _,
        ← mul_assoc]
      exact hlhs
    have hN_m'_lb : (N : ℝ) / 2 ≤ ((N - m' : ℕ) : ℝ) := by
      have : N ≤ 2 * (N - m') := by omega
      have : (N : ℝ) ≤ 2 * ((N - m' : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hinv_Nm : (1 : ℝ) / ((N - m' : ℕ) : ℝ) ≤ 2 / (n : ℝ) ^ 2 := by
      have hN_eq : (N : ℝ) = (n : ℝ) ^ 2 := by rw [hN_def]; push_cast; ring
      rw [div_le_div_iff₀ hN_m'_pos (by positivity)]
      calc (1 : ℝ) * (n : ℝ) ^ 2 = (N : ℝ) := by rw [hN_eq]; ring
        _ ≤ 2 * ((N - m' : ℕ) : ℝ) := by linarith
    have hsm := descFactorial_second_moment_ratio (n := n) (k := k) (m := m')
      (by omega) hkN hk1 hm'_ge hm'_le
    have hsub_m' : 2 * n - m' = r + 1 := by omega
    rw [hsub_m'] at hsm
    have hfac_eq : ((n.choose r * (n - r).factorial : ℕ) : ℝ) * (r.factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast (by
        calc n.choose r * (n - r).factorial * r.factorial
            = n.choose r * r.factorial * (n - r).factorial := by ring
          _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hrn)
    have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_div : ((n.choose r * (n - r).factorial : ℕ) : ℝ) = (n.factorial : ℝ) / (r.factorial : ℝ) :=
      eq_div_of_mul_eq hrf_pos.ne' hfac_eq
    have hrf_eq : (r : ℝ) / (r.factorial : ℝ) = 1 / ((r - 1).factorial : ℝ) := by
      have hrf1 : r.factorial = r * (r - 1).factorial := by
        rw [← Nat.mul_factorial_pred (by omega : r ≠ 0)]
      rw [hrf1, Nat.cast_mul]
      have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hrm1 : ((r - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have h3pow : (3 : ℝ) ^ (r + 1) = 9 * (3 : ℝ) ^ (r - 1) := by
      have hreq : r + 1 = 2 + (r - 1) := by omega
      rw [hreq, pow_add]; norm_num
    rw [h3pow] at hsm
    change ((k.descFactorial m' : ℝ) / (N.descFactorial m' : ℝ)) ≤
      ((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 * (9 * (3 : ℝ) ^ (r - 1)) at hsm
    rw [hcd_r, hfac_div]
    calc (r : ℝ) * ((n.factorial : ℝ) / (r.factorial : ℝ)) *
          (((k.descFactorial m' : ℝ) / (N.descFactorial m' : ℝ)) / ((N - m' : ℕ) : ℝ))
        = (n.factorial : ℝ) * ((r : ℝ) / (r.factorial : ℝ)) *
            ((k.descFactorial m' : ℝ) / (N.descFactorial m' : ℝ)) * (1 / ((N - m' : ℕ) : ℝ)) := by ring
      _ ≤ (n.factorial : ℝ) * (1 / ((r - 1).factorial : ℝ)) *
            (((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 * (9 * (3 : ℝ) ^ (r - 1))) *
            (2 / (n : ℝ) ^ 2) := by
          rw [hrf_eq]
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsm (by positivity)) hinv_Nm
            (by positivity) (by positivity)
      _ = (n.factorial : ℝ) * (2 / (n : ℝ) ^ 2) *
            ((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 *
            (9 * (3 : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) := by ring
  have hsum_r_le : ∑ r ∈ Finset.Icc 1 n, (9 * (3 : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) ≤ 189 := by
    have hbij : ∑ r ∈ Finset.Icc 1 n, (9 * (3 : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) =
        9 * ∑ s ∈ Finset.range n, (3 : ℝ) ^ s / (s.factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun r _ => r - 1) (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ h => ?_)
        (fun s hs => ⟨s + 1, ?_, by simp⟩) (fun r _ => by ring)
      · simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
      · simp only [Finset.mem_Icc] at hr₁ hr₂; omega
      · simp only [Finset.mem_range, Finset.mem_Icc] at hs ⊢; omega
    rw [hbij]
    have hle21 := (sum_three_pow_div_factorial_le (n - 1)).trans' (by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : n ≤ n - 1 + 1)) ?_
      intro _ _ _; positivity)
    linarith
  have hkn_le_k2 : (k.descFactorial n : ℝ) / (N.descFactorial n : ℝ) ≤ (1 / 2 : ℝ) ^ n * Real.exp 14 := by
    have hrat_le := descFactorial_ratio_le hkN (by omega : n ≤ k) (by omega)
    have hk_ub : (k : ℝ) / (N : ℝ) ≤ (1 / 2 : ℝ) * (1 + 14 / (n : ℝ)) := by
      have hN_pos' : (0 : ℝ) < N := Nat.cast_pos.mpr (by nlinarith)
      rw [div_le_iff₀ hN_pos']
      have hN_eq : (N : ℝ) = (n : ℝ) * n := by rw [hN_def]; push_cast; ring
      have hk_le' : (k : ℝ) ≤ (N : ℝ) / 2 + 7 * n := by
        have : k ≤ N / 2 + 7 * n := hk2.le
        have : (k : ℝ) ≤ ((N / 2 : ℕ) : ℝ) + 7 * n := by exact_mod_cast this
        have : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
          have : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
          have : (2 : ℝ) * (N / 2 : ℕ) ≤ N := by exact_mod_cast this
          linarith
        linarith
      calc (k : ℝ) ≤ (N : ℝ) / 2 + 7 * n := hk_le'
        _ = (1 / 2 : ℝ) * (1 + 14 / (n : ℝ)) * N := by rw [hN_eq]; field_simp; ring
    have hexp14 : (1 + 14 / (n : ℝ)) ^ n ≤ Real.exp 14 := by
      have h1 : 1 + 14 / (n : ℝ) ≤ Real.exp (14 / (n : ℝ)) := by
        linarith [Real.add_one_le_exp (14 / (n : ℝ))]
      calc (1 + 14 / (n : ℝ)) ^ n ≤ (Real.exp (14 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) h1 n
        _ = Real.exp 14 := by
            rw [← Real.exp_nat_mul]
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
            congr 1; field_simp
    calc (k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)
        ≤ ((k : ℝ) / (N : ℝ)) ^ n := hrat_le
      _ ≤ ((1 / 2 : ℝ) * (1 + 14 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hk_ub n
      _ = (1 / 2 : ℝ) ^ n * (1 + 14 / (n : ℝ)) ^ n := mul_pow _ _ _
      _ ≤ (1 / 2 : ℝ) ^ n * Real.exp 14 := mul_le_mul_of_nonneg_left hexp14 (by positivity)
  have hden_pos' : (0 : ℝ) < (N.choose k : ℝ) * ((N - k : ℕ) : ℝ) := mul_pos hchoose_pos hN_sub_pos
  rw [← eq_div_iff hden_pos'.ne'] at h1
  have hdiv_step : ∑ π : PermMat n, (((permSet (insert (π ⟨k, hk1'⟩) (setOfPerm k hkN π)) -
        permSet (setOfPerm k hkN π)) ^ 2 : ℕ) : ℝ) ≤
      (N.factorial : ℝ) * (n.factorial : ℝ) *
        ∑ r ∈ Finset.Icc 1 n, (r : ℝ) * ((n.choose r * (n - r).factorial : ℕ) : ℝ) *
          (((N - (2 * n - r)).choose (k - (2 * n - r - 1)) : ℝ) /
            ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ))) := by
    have h2' := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N.factorial)
    have h12 := h1.le.trans (div_le_div_of_nonneg_right h2' hden_pos'.le)
    have heq : (N.factorial : ℝ) * ((n.factorial : ℝ) * ∑ r ∈ Finset.Icc 1 n,
          (r : ℝ) * ((n.choose r * (n - r).factorial : ℕ) : ℝ) *
            ((N - (2 * n - r)).choose (k - (2 * n - r - 1)) : ℝ)) /
          ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ)) =
        (N.factorial : ℝ) * (n.factorial : ℝ) *
          ∑ r ∈ Finset.Icc 1 n, (r : ℝ) * ((n.choose r * (n - r).factorial : ℕ) : ℝ) *
            (((N - (2 * n - r)).choose (k - (2 * n - r - 1)) : ℝ) /
              ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ))) := by
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    exact h12.trans_eq heq
  calc ∑ π : PermMat n, (((permSet (insert (π ⟨k, hk1'⟩) (setOfPerm k hkN π)) -
          permSet (setOfPerm k hkN π)) ^ 2 : ℕ) : ℝ)
      ≤ (N.factorial : ℝ) * (n.factorial : ℝ) *
          ∑ r ∈ Finset.Icc 1 n, (n.factorial : ℝ) * (2 / (n : ℝ) ^ 2) *
            ((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 *
            (9 * (3 : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ)) :=
        hdiv_step.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_r) (by positivity))
    _ = (N.factorial : ℝ) * (n.factorial : ℝ) ^ 2 * (2 / (n : ℝ) ^ 2) *
          ((k.descFactorial n : ℝ) / (N.descFactorial n : ℝ)) ^ 2 *
          ∑ r ∈ Finset.Icc 1 n, 9 * (3 : ℝ) ^ (r - 1) / ((r - 1).factorial : ℝ) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (N.factorial : ℝ) * (n.factorial : ℝ) ^ 2 * (2 / (n : ℝ) ^ 2) *
          ((1 / 2 : ℝ) ^ n * Real.exp 14) ^ 2 * 189 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hkn_le_k2 2) (by positivity))
          hsum_r_le (by positivity) (by positivity)
    _ = (N.factorial : ℝ) * (378 * Real.exp 28 / (n : ℝ) ^ 2) *
          ((n.factorial : ℝ) / (2 : ℝ) ^ (n * 1)) ^ 2 := by
        have hexp28 : Real.exp 14 ^ 2 = Real.exp 28 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [mul_one, mul_pow, hexp28]
        simp only [one_div, inv_pow]
        ring

lemma poly_ineq_helper (n : ℕ) :
    1 / ((1000 * Real.exp 480) * ((n : ℝ) + 1) ^ 3) ≤
      (0.03 : ℝ) * (Real.exp (-480) / (((n * n : ℕ) : ℝ) + 1)) / (14 * (n : ℝ) + 1) := by
  have hden1 : ((n * n : ℕ) : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hden2 : 14 * (n : ℝ) + 1 ≤ 15 * ((n : ℝ) + 1) := by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hprod_den : (14 * (n : ℝ) + 1) * (((n * n : ℕ) : ℝ) + 1) ≤ 15 * ((n : ℝ) + 1) ^ 3 := by
    calc (14 * (n : ℝ) + 1) * (((n * n : ℕ) : ℝ) + 1)
        ≤ (15 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ 2 :=
          mul_le_mul hden2 hden1 (by positivity) (by positivity)
      _ = 15 * ((n : ℝ) + 1) ^ 3 := by ring
  have hexp_neg : Real.exp (-480) = (Real.exp 480)⁻¹ := Real.exp_neg 480
  have hrewrite : (0.03 : ℝ) * ((Real.exp 480)⁻¹ / (((n * n : ℕ) : ℝ) + 1)) / (14 * (n : ℝ) + 1) =
      0.03 / (Real.exp 480 * ((14 * (n : ℝ) + 1) * (((n * n : ℕ) : ℝ) + 1))) := by
    field_simp
  rw [hexp_neg, hrewrite, div_le_div_iff₀ (by positivity) (by positivity)]
  have h03 : (15 : ℝ) ≤ 0.03 * 1000 := by norm_num
  have he480 : (0 : ℝ) ≤ Real.exp 480 := (Real.exp_pos 480).le
  calc (1 : ℝ) * (Real.exp 480 * ((14 * (n : ℝ) + 1) * (((n * n : ℕ) : ℝ) + 1)))
      ≤ Real.exp 480 * (15 * ((n : ℝ) + 1) ^ 3) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hprod_den he480
    _ ≤ Real.exp 480 * ((0.03 * 1000) * ((n : ℝ) + 1) ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h03 (by positivity)) he480
    _ = 0.03 * (1000 * Real.exp 480 * ((n : ℝ) + 1) ^ 3) := by ring

end Helpers

end OMA.S_mo_392768.Sol

open OMA.S_mo_392768 in
open OMA.S_mo_392768.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_392768.main := by
  intro a b hb hba haab hab2
  have ha2 : a < 2 := by nlinarith
  let K : ℝ := 1000 * Real.exp 480
  refine ⟨Polynomial.C K * (Polynomial.X + 1) ^ 3, ?_⟩
  have hK_pos : 0 < K := by positivity
  -- Constant for jump bound
  let Cjump : ℝ := 14 * 378 * Real.exp 28 / ((a - b) / 2) ^ 2
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 100 (100 * Cjump))
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  have hn100 : 100 ≤ n := by
    have : (100 : ℝ) < N₀ := lt_of_le_of_lt (le_max_left _ _) hN₀
    have : (100 : ℝ) < n := lt_of_lt_of_le this (Nat.cast_le.mpr hn)
    exact Nat.le_of_lt (by exact_mod_cast this)
  have hCjump_n : 100 * Cjump ≤ (n : ℝ) := by
    have : 100 * Cjump < N₀ := lt_of_le_of_lt (le_max_right _ _) hN₀
    exact le_trans this.le (Nat.cast_le.mpr hn)
  have hp_eval : (Polynomial.C K * (Polynomial.X + 1) ^ 3).eval (n : ℝ) =
      K * ((n : ℝ) + 1) ^ 3 := by simp
  rw [hp_eval]
  refine ⟨by positivity, ?_⟩
  -- Define N, k1, k2, m, mu0
  set N := n * n
  have hN_def : N = n * n := rfl
  have hN_lb100 : 100 * n ≤ N := by nlinarith
  have hhalf_ge : 40 * n ≤ N / 2 := by omega
  set k₁ := N / 2 - 7 * n
  set k₂ := N / 2 + 7 * n
  have hk1_lt_k2 : k₁ ≤ k₂ := by omega
  have hk2_le_N : k₂ ≤ N := by omega
  have hnk1 : n ≤ k₁ := by omega
  have h2nk1 : 2 * n ≤ k₁ := by omega
  have hk1_half_sub : k₁ ≤ N / 2 := Nat.sub_le _ _
  have h2n_fact : 2 ^ n * 3 ≤ n.factorial := by
    have h5 : 2 ^ 5 * 3 ≤ Nat.factorial 5 := by decide
    have hstep : ∀ t, 5 ≤ t → 2 ^ t * 3 ≤ Nat.factorial t := by
      intro t ht; induction t, ht using Nat.le_induction with
      | base => exact h5
      | succ t ht ih =>
        rw [pow_succ', Nat.factorial_succ]
        nlinarith
    exact hstep n (by omega)
  have hm_pos_arg : 3 ≤ n.factorial / 2 ^ n :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith [mul_comm (2 ^ n) 3])
  set m := Nat.log 2 (n.factorial / 2 ^ n)
  have hm_mem : m ∈ Finset.range (Nat.log 2 n.factorial + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right (Nat.div_le_self _ _)
  have hm_lb_nat : 2 ^ m ≤ n.factorial / 2 ^ n :=
    Nat.pow_log_le_self 2 (by omega)
  have hm_ub_nat : n.factorial / 2 ^ n < 2 ^ (m + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  set μ₀ : ℝ := (n.factorial : ℝ) / (2 : ℝ) ^ n
  have hμ₀_pos : 0 < μ₀ := by positivity
  have h2m_ub : (2 : ℝ) ^ m ≤ μ₀ := by
    have h1 : ((2 ^ m : ℕ) : ℝ) ≤ ((n.factorial / 2 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hm_lb_nat
    have h2 : ((n.factorial / 2 ^ n : ℕ) : ℝ) ≤ μ₀ := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self n.factorial (2 ^ n)
    simpa using h1.trans h2
  have h2m_lb : μ₀ / 2 < (2 : ℝ) ^ m := by
    have h1 : n.factorial < 2 ^ n * 2 ^ (m + 1) := by
      have hdiv : n.factorial < 2 ^ n * (n.factorial / 2 ^ n + 1) :=
        Nat.lt_mul_div_succ n.factorial (pow_pos (by decide : 0 < 2) n)
      have hle : n.factorial / 2 ^ n + 1 ≤ 2 ^ (m + 1) := hm_ub_nat
      nlinarith
    have h2 : (n.factorial : ℝ) < (2 : ℝ) ^ n * (2 * (2 : ℝ) ^ m) := by
      have h1' : ((n.factorial : ℝ)) < ((2 ^ n * 2 ^ (m + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr h1
      push_cast at h1'
      rw [pow_succ'] at h1'
      exact h1'
    dsimp only [μ₀]
    rw [div_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n * 2)]
    linarith
  have hL_gt : μ₀ / 2 < b * (2 : ℝ) ^ m := by nlinarith
  have hU_lt : a * (2 : ℝ) ^ m < 2 * μ₀ := by nlinarith
  have hstep_gt : ((a - b) / 2) * μ₀ < (a - b) * (2 : ℝ) ^ m := by
    have : 0 < a - b := sub_pos.mpr hba
    nlinarith
  -- Space of permutations
  let PermMat := PermMat n
  have hNfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  -- 1. BadLow
  let BadLow := (Finset.univ : Finset PermMat).filter
    (fun π => μ₀ / 2 ≤ (permSet (setOfPerm k₁ (hk1_lt_k2.trans hk2_le_N) π) : ℝ))
  have hBadLow_card : (BadLow.card : ℝ) ≤ (1 / 1000 : ℝ) * (N.factorial : ℝ) := by
    simpa [BadLow, μ₀, k₁, N, PermMat] using badLow_card_le n hn100
  -- 2. GoodHigh
  let GoodHigh := (Finset.univ : Finset PermMat).filter
    (fun π => 2 * μ₀ ≤ (permSet (setOfPerm k₂ hk2_le_N π) : ℝ))
  have hGoodHigh_card : (0.045 : ℝ) * (N.factorial : ℝ) ≤ (GoodHigh.card : ℝ) := by
    simpa [GoodHigh, μ₀, k₂, N, PermMat] using goodHigh_card_ge n hn100
  -- 3. BadJump
  let Δ : ℝ := ((a - b) / 2) * μ₀
  have hΔ_pos : 0 < Δ := mul_pos (by linarith) hμ₀_pos
  let BadJumpAt (k : ℕ) : Finset PermMat :=
    if hk : k < k₂ then
      (Finset.univ : Finset PermMat).filter (fun π =>
        Δ ≤ (permSet (setOfPerm (k + 1) (by omega) π) : ℝ) -
            (permSet (setOfPerm k (by omega) π) : ℝ))
    else ∅
  let BadJump := (Finset.Ico k₁ k₂).biUnion BadJumpAt
  have hBadJump_card : (BadJump.card : ℝ) ≤ (1 / 100 : ℝ) * (N.factorial : ℝ) := by
    have hstep_card : ∀ k ∈ Finset.Ico k₁ k₂,
        ((BadJumpAt k).card : ℝ) ≤ (Cjump / (14 * (n : ℝ) ^ 2)) * (N.factorial : ℝ) := by
      intro k hk
      have hk_ico := Finset.mem_Ico.mp hk
      have hk_lt : k < k₂ := hk_ico.2
      have hk1 : k + 1 ≤ N := by omega
      have hkN : k ≤ N := by omega
      have hsum_step := badJump_step_le n k hn100 hk_ico.1 hk_ico.2
      have hsum_step' : ∑ π : PermMat,
          ((permSet (setOfPerm (k + 1) hk1 π) : ℝ) -
            (permSet (setOfPerm k hkN π) : ℝ)) ^ 2 ≤
          (N.factorial : ℝ) * (378 * Real.exp 28 / (n : ℝ) ^ 2) * μ₀ ^ 2 := by
        simpa [N, μ₀, PermMat] using hsum_step
      have hmarkov : ((BadJumpAt k).card : ℝ) * Δ ^ 2 ≤
          ∑ π : PermMat, ((permSet (setOfPerm (k + 1) hk1 π) : ℝ) -
            (permSet (setOfPerm k hkN π) : ℝ)) ^ 2 := by
        have hfilt : BadJumpAt k = (Finset.univ : Finset PermMat).filter (fun π =>
            Δ ≤ (permSet (setOfPerm (k + 1) hk1 π) : ℝ) - (permSet (setOfPerm k hkN π) : ℝ)) := by
          dsimp only [BadJumpAt]
          rw [dif_pos hk_lt]
        rw [hfilt]
        calc (((Finset.univ : Finset PermMat).filter _).card : ℝ) * Δ ^ 2
            = ∑ _π ∈ (Finset.univ : Finset PermMat).filter _, Δ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ π ∈ (Finset.univ : Finset PermMat).filter _,
                ((permSet (setOfPerm (k + 1) hk1 π) : ℝ) - (permSet (setOfPerm k hkN π) : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun π hπ => pow_le_pow_left₀ hΔ_pos.le (Finset.mem_filter.mp hπ).2 2
          _ ≤ ∑ π : PermMat, ((permSet (setOfPerm (k + 1) hk1 π) : ℝ) -
                (permSet (setOfPerm k hkN π) : ℝ)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      have hdiv_Δ : ((BadJumpAt k).card : ℝ) ≤
          (N.factorial : ℝ) * (378 * Real.exp 28 / (n : ℝ) ^ 2) * μ₀ ^ 2 / Δ ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hΔ_pos)]
        exact hmarkov.trans hsum_step'
      calc ((BadJumpAt k).card : ℝ)
          ≤ (N.factorial : ℝ) * (378 * Real.exp 28 / (n : ℝ) ^ 2) * μ₀ ^ 2 / Δ ^ 2 := hdiv_Δ
        _ = (Cjump / (14 * (n : ℝ) ^ 2)) * (N.factorial : ℝ) := by
            dsimp only [Cjump, Δ]
            field_simp [hμ₀_pos.ne', (sub_pos.mpr hba).ne']
    have hcard_bi : (BadJump.card : ℝ) ≤ ∑ k ∈ Finset.Ico k₁ k₂, ((BadJumpAt k).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hk_diff : ((Finset.Ico k₁ k₂).card : ℝ) ≤ 14 * (n : ℝ) := by
      rw [Nat.card_Ico]
      have : k₂ - k₁ ≤ 14 * n := by omega
      exact_mod_cast this
    calc (BadJump.card : ℝ)
        ≤ ∑ k ∈ Finset.Ico k₁ k₂, ((BadJumpAt k).card : ℝ) := hcard_bi
      _ ≤ ∑ _k ∈ Finset.Ico k₁ k₂, (Cjump / (14 * (n : ℝ) ^ 2)) * (N.factorial : ℝ) :=
          Finset.sum_le_sum hstep_card
      _ = ((Finset.Ico k₁ k₂).card : ℝ) * ((Cjump / (14 * (n : ℝ) ^ 2)) * (N.factorial : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (14 * (n : ℝ)) * ((Cjump / (14 * (n : ℝ) ^ 2)) * (N.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hk_diff (by positivity)
      _ = (Cjump / (n : ℝ)) * (N.factorial : ℝ) := by
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp
      _ ≤ (1 / 100 : ℝ) * (N.factorial : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hn_pos' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          rw [div_le_iff₀ hn_pos']
          linarith
  -- Combine all 3 events
  let Good := GoodHigh \ (BadLow ∪ BadJump)
  have hGood_card : (0.03 : ℝ) * (N.factorial : ℝ) ≤ (Good.card : ℝ) := by
    have hsub_le : (GoodHigh.card : ℝ) ≤ (Good.card : ℝ) + (BadLow.card : ℝ) + (BadJump.card : ℝ) := by
      have h1 : GoodHigh ⊆ Good ∪ (BadLow ∪ BadJump) := fun x hx => by
        by_cases hx' : x ∈ BadLow ∪ BadJump
        · exact Finset.mem_union_right _ hx'
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx'⟩)
      have h2 := Finset.card_le_card h1
      have h3 := (Finset.card_union_le Good (BadLow ∪ BadJump)).trans
        (Nat.add_le_add_left (Finset.card_union_le BadLow BadJump) _)
      have h4 : GoodHigh.card ≤ Good.card + BadLow.card + BadJump.card := by omega
      exact_mod_cast h4
    linarith
  -- Every pi in Good hits [b*2^m, a*2^m] at some k in [k1, k2]
  have hGood_hits : ∀ π ∈ Good, ∃ k, ∃ hk : k ∈ Finset.Icc k₁ k₂,
      b * (2 : ℝ) ^ m ≤ (permSet (setOfPerm k ((Finset.mem_Icc.mp hk).2.trans hk2_le_N) π) : ℝ) ∧
        (permSet (setOfPerm k ((Finset.mem_Icc.mp hk).2.trans hk2_le_N) π) : ℝ) ≤ a * (2 : ℝ) ^ m := by
    intro π hπ
    obtain ⟨hGH, hnot⟩ := Finset.mem_sdiff.mp hπ
    have hnotLow : π ∉ BadLow := fun h => hnot (Finset.mem_union_left _ h)
    have hnotJump : π ∉ BadJump := fun h => hnot (Finset.mem_union_right _ h)
    have hlow : (permSet (setOfPerm k₁ (hk1_lt_k2.trans hk2_le_N) π) : ℝ) ≤ b * (2 : ℝ) ^ m := by
      simp only [BadLow, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotLow
      linarith
    have hhigh : a * (2 : ℝ) ^ m ≤ (permSet (setOfPerm k₂ hk2_le_N π) : ℝ) := by
      simp only [GoodHigh, Finset.mem_filter, Finset.mem_univ, true_and] at hGH
      linarith
    let f : ℕ → ℝ := fun k =>
      if hk : k ≤ N then (permSet (setOfPerm k hk π) : ℝ) else 0
    have hf1 : f k₁ ≤ b * (2 : ℝ) ^ m := by
      dsimp only [f]; rw [dif_pos (hk1_lt_k2.trans hk2_le_N)]; exact hlow
    have hf2 : a * (2 : ℝ) ^ m ≤ f k₂ := by
      dsimp only [f]; rw [dif_pos hk2_le_N]; exact hhigh
    have hstep : ∀ k ∈ Finset.Ico k₁ k₂, f (k + 1) - f k < a * (2 : ℝ) ^ m - b * (2 : ℝ) ^ m := by
      intro k hk
      have hk_ico := Finset.mem_Ico.mp hk
      have hk1 : k + 1 ≤ N := by omega
      have hkN : k ≤ N := by omega
      dsimp only [f]
      rw [dif_pos hk1, dif_pos hkN]
      have hnotk : π ∉ BadJumpAt k := fun h =>
        hnotJump (Finset.mem_biUnion.mpr ⟨k, hk, h⟩)
      simp only [BadJumpAt, dif_pos hk_ico.2, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] at hnotk
      dsimp only [Δ] at hnotk
      have hdiff : (a - b) * (2 : ℝ) ^ m = a * (2 : ℝ) ^ m - b * (2 : ℝ) ^ m := by ring
      linarith [hstep_gt]
    obtain ⟨k, hk_icc, hk_L, hk_U⟩ := discrete_ivt f k₁ k₂ (b * (2 : ℝ) ^ m) (a * (2 : ℝ) ^ m)
      hk1_lt_k2 hf1 hf2 (by nlinarith [hba, pow_pos (by norm_num : (0 : ℝ) < 2) m]) hstep
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk_icc).2.trans hk2_le_N
    dsimp only [f] at hk_L hk_U
    rw [dif_pos hkN] at hk_L hk_U
    exact ⟨k, hk_icc, hk_L, hk_U⟩
  -- Pigeonhole over k in Icc k1 k2
  let GoodAt (k : ℕ) : Finset PermMat :=
    if hk : k ≤ N then
      Good.filter (fun π => b * (2 : ℝ) ^ m ≤ (permSet (setOfPerm k hk π) : ℝ) ∧
        (permSet (setOfPerm k hk π) : ℝ) ≤ a * (2 : ℝ) ^ m)
    else ∅
  have hGood_cover : Good ⊆ (Finset.Icc k₁ k₂).biUnion GoodAt := by
    intro π hπ
    obtain ⟨k, hk_icc, hL, hU⟩ := hGood_hits π hπ
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk_icc).2.trans hk2_le_N
    refine Finset.mem_biUnion.mpr ⟨k, hk_icc, ?_⟩
    simp only [GoodAt, dif_pos hkN, Finset.mem_filter]
    exact ⟨hπ, hL, hU⟩
  have hsum_Good : (0.03 : ℝ) * (N.factorial : ℝ) ≤ ∑ k ∈ Finset.Icc k₁ k₂, ((GoodAt k).card : ℝ) := by
    have h1 : Good.card ≤ ∑ k ∈ Finset.Icc k₁ k₂, (GoodAt k).card :=
      (Finset.card_le_card hGood_cover).trans Finset.card_biUnion_le
    have h2 : (Good.card : ℝ) ≤ ∑ k ∈ Finset.Icc k₁ k₂, ((GoodAt k).card : ℝ) := by exact_mod_cast h1
    exact hGood_card.trans h2
  have hIcc_ne : (Finset.Icc k₁ k₂).Nonempty := ⟨k₁, Finset.mem_Icc.mpr ⟨le_rfl, hk1_lt_k2⟩⟩
  obtain ⟨k, hk_icc, hk_max⟩ := Finset.exists_max_image (Finset.Icc k₁ k₂) (fun k => ((GoodAt k).card : ℝ)) hIcc_ne
  have hk_card_lb : (0.03 : ℝ) * (N.factorial : ℝ) ≤
      ((Finset.Icc k₁ k₂).card : ℝ) * ((GoodAt k).card : ℝ) := by
    calc (0.03 : ℝ) * (N.factorial : ℝ)
        ≤ ∑ j ∈ Finset.Icc k₁ k₂, ((GoodAt j).card : ℝ) := hsum_Good
      _ ≤ ∑ _j ∈ Finset.Icc k₁ k₂, ((GoodAt k).card : ℝ) := Finset.sum_le_sum fun j hj => hk_max j hj
      _ = ((Finset.Icc k₁ k₂).card : ℝ) * ((GoodAt k).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hkN : k ≤ N := (Finset.mem_Icc.mp hk_icc).2.trans hk2_le_N
  have hIcc_card : ((Finset.Icc k₁ k₂).card : ℝ) ≤ 14 * (n : ℝ) + 1 := by
    rw [Nat.card_Icc]
    have : k₂ + 1 - k₁ ≤ 14 * n + 1 := by omega
    exact_mod_cast this
  -- Relate (GoodAt k).card to powersetCard k filter
  let Fset := (Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n))).filter
    (fun S => b * (2 : ℝ) ^ m ≤ (permSet S : ℝ) ∧ (permSet S : ℝ) ≤ a * (2 : ℝ) ^ m)
  have hFset_eq : (GoodAt k).card ≤
      (Finset.univ.filter (fun π : PermMat => setOfPerm k hkN π ∈ Fset)).card := by
    refine Finset.card_le_card fun π hπ => ?_
    simp only [GoodAt, dif_pos hkN, Finset.mem_filter] at hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fset, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨card_setOfPerm hkN π, hπ.2⟩
  have hsum_ind : ∑ π : PermMat, (if setOfPerm k hkN π ∈ Fset then 1 else 0 : ℕ) =
      (Finset.univ.filter (fun π : PermMat => setOfPerm k hkN π ∈ Fset)).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_Fset := sum_perm_setOfPerm (n := n) (k := k) hkN (fun S => if S ∈ Fset then 1 else 0)
  rw [hsum_ind] at hsum_Fset
  have hsum_Fset_rhs : ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n × Fin n)),
      (if S ∈ Fset then 1 else 0 : ℕ) = Fset.card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext S; simp [Fset]
  rw [hsum_Fset_rhs] at hsum_Fset
  have hFset_real : ((GoodAt k).card : ℝ) * (N.choose k : ℝ) ≤ (N.factorial : ℝ) * (Fset.card : ℝ) := by
    have h1 : ((GoodAt k).card : ℝ) * (N.choose k : ℝ) ≤
        ((Finset.univ.filter (fun π : PermMat => setOfPerm k hkN π ∈ Fset)).card : ℝ) * (N.choose k : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hFset_eq) (Nat.cast_nonneg _)
    have h2 : ((Finset.univ.filter (fun π : PermMat => setOfPerm k hkN π ∈ Fset)).card : ℝ) * (N.choose k : ℝ) =
        (N.factorial : ℝ) * (Fset.card : ℝ) := by exact_mod_cast hsum_Fset
    linarith
  -- Relate Fset.card to frac a b n
  have hfrac_ge : (Fset.card : ℝ) / (2 : ℝ) ^ N ≤ frac a b n := by
    unfold frac
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.mpr ?_
    refine Finset.card_le_card_of_injOn setToMat (fun S hS => ?_) (fun S₁ _ S₂ _ h => ?_)
    · simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Fset] at hS
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      refine ⟨m, hm_mem, ?_⟩
      rw [perm_eq_permSet]
      have hmt : matToSet (setToMat S) = S := by ext ⟨i, j⟩; simp [matToSet, setToMat]
      rw [hmt]
      exact hS.2
    · have := congrArg matToSet h
      have hmt1 : matToSet (setToMat S₁) = S₁ := by ext ⟨i, j⟩; simp [matToSet, setToMat]
      have hmt2 : matToSet (setToMat S₂) = S₂ := by ext ⟨i, j⟩; simp [matToSet, setToMat]
      rwa [hmt1, hmt2] at this
  have hchoose_lb := choose_central_lower hn100 (Finset.mem_Icc.mp hk_icc).1 (Finset.mem_Icc.mp hk_icc).2
  have hN_cast : (n : ℝ) * n = N := by rw [hN_def, Nat.cast_mul]
  rw [hN_cast] at hchoose_lb
  have hFset_lb : (0.03 : ℝ) * (Real.exp (-480) / ((N : ℝ) + 1)) ≤
      (14 * (n : ℝ) + 1) * ((Fset.card : ℝ) / (2 : ℝ) ^ N) := by
    have hpos1 : 0 < (14 * (n : ℝ) + 1) := by positivity
    have hpos2 : 0 < (N.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
    have h1 : (0.03 : ℝ) * (N.factorial : ℝ) ≤ (14 * (n : ℝ) + 1) * ((GoodAt k).card : ℝ) :=
      hk_card_lb.trans (mul_le_mul_of_nonneg_right hIcc_card (Nat.cast_nonneg _))
    have h2 : (0.03 : ℝ) * (N.factorial : ℝ) * (N.choose k : ℝ) ≤
        (14 * (n : ℝ) + 1) * ((N.factorial : ℝ) * (Fset.card : ℝ)) := by
      calc (0.03 : ℝ) * (N.factorial : ℝ) * (N.choose k : ℝ)
          ≤ (14 * (n : ℝ) + 1) * ((GoodAt k).card : ℝ) * (N.choose k : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ = (14 * (n : ℝ) + 1) * (((GoodAt k).card : ℝ) * (N.choose k : ℝ)) := by ring
        _ ≤ (14 * (n : ℝ) + 1) * ((N.factorial : ℝ) * (Fset.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hFset_real hpos1.le
    have h3 : (0.03 : ℝ) * (N.choose k : ℝ) ≤ (14 * (n : ℝ) + 1) * (Fset.card : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hNfac_pos
    have h4 : (0.03 : ℝ) * ((N.choose k : ℝ) / (2 : ℝ) ^ N) ≤
        (14 * (n : ℝ) + 1) * ((Fset.card : ℝ) / (2 : ℝ) ^ N) := by
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right h3 (by positivity)
    exact (mul_le_mul_of_nonneg_left hchoose_lb (by norm_num)).trans h4
  have hpoly_ineq : 1 / (K * ((n : ℝ) + 1) ^ 3) ≤
      (0.03 : ℝ) * (Real.exp (-480) / ((N : ℝ) + 1)) / (14 * (n : ℝ) + 1) := by
    have h := poly_ineq_helper n
    simpa [K, hN_def] using h
  have hFset_div : (0.03 : ℝ) * (Real.exp (-480) / ((N : ℝ) + 1)) / (14 * (n : ℝ) + 1) ≤
      (Fset.card : ℝ) / (2 : ℝ) ^ N := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact hpoly_ineq.trans (hFset_div.trans hfrac_ge)
