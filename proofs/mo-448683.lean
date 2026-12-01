import OMAStatements.S_mo_448683

open OMA.S_mo_448683 Finset

namespace OMA.P_mo_448683

private def xs (m k : ℕ) : Finset ℕ :=
  (range (2 * m)).filter (fun x => x < k - x ∧ k - x < 2 * m)

private lemma xs_disjoint {m k : ℕ} :
    Disjoint (xs m k) ((xs m k).image (fun x => k - x)) := by
  rw [Finset.disjoint_left]
  intro a ha1 ha2
  rw [Finset.mem_image] at ha2
  obtain ⟨b, hb1, rfl⟩ := ha2
  simp only [xs, Finset.mem_filter] at ha1 hb1
  omega

private lemma xs_injOn {m k : ℕ} : Set.InjOn (fun x => k - x) (xs m k) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, xs, Finset.mem_filter] at ha hb
  dsimp only at hab
  omega

private lemma xs_union_subset {m k : ℕ} :
    xs m k ∪ (xs m k).image (fun x => k - x) ⊆ range (2 * m) := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha1 | ha2
  · exact (Finset.mem_filter.mp ha1).1
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha2
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2.2

private lemma xs_card_le {m k : ℕ} : (xs m k).card ≤ m := by
  have h1 : (xs m k ∪ (xs m k).image (fun x => k - x)).card ≤ (range (2 * m)).card :=
    Finset.card_le_card xs_union_subset
  rw [Finset.card_union_of_disjoint xs_disjoint,
    Finset.card_image_of_injOn xs_injOn, Finset.card_range] at h1
  omega

private lemma centralBinom_ge_two_mul_three_pow {p : ℕ} (hp : 1 ≤ p) :
    2 * 3 ^ (p - 1) ≤ (2 * p).choose p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    have hcb := Nat.succ_mul_centralBinom_succ p
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at hcb
    have h1 : 3 * (p + 1) * (2 * p).choose p ≤ 2 * (2 * p + 1) * (2 * p).choose p := by
      apply Nat.mul_le_mul_right
      omega
    have h2 : (p + 1) * (3 * (2 * p).choose p) ≤ (p + 1) * (2 * (p + 1)).choose (p + 1) := by
      linarith
    have h3 : 3 * (2 * p).choose p ≤ (2 * (p + 1)).choose (p + 1) :=
      Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos p)
    have hpow : 3 ^ p = 3 * 3 ^ (p - 1) := by
      cases p with
      | zero => omega
      | succ k => simp [pow_succ']
    calc 2 * 3 ^ (p + 1 - 1) = 3 * (2 * 3 ^ (p - 1)) := by rw [Nat.add_sub_cancel, hpow]; ring
      _ ≤ 3 * (2 * p).choose p := Nat.mul_le_mul_left 3 ih
      _ ≤ (2 * (p + 1)).choose (p + 1) := h3

private lemma card_F_ge (m p : ℕ) (hp : p ≤ m) :
    (2 * p).choose p * (2 * m - 2 * p).choose (m - p) ≤ ((range (2 * m)).powersetCard m).card := by
  let U := range (2 * m)
  rw [Finset.card_powersetCard, Finset.card_range]
  obtain ⟨P, hPU, hPcard⟩ : ∃ P ⊆ U, P.card = 2 * p :=
    ⟨range (2 * p), Finset.range_mono (by omega), Finset.card_range _⟩
  let R := U \ P
  have hRcard : R.card = 2 * m - 2 * p := by
    rw [Finset.card_sdiff_of_subset hPU, Finset.card_range, hPcard]
  have hdisj : Disjoint P R := disjoint_sdiff_self_right
  have hinj : (P.powersetCard p ×ˢ R.powersetCard (m - p)).card ≤
      (U.powersetCard m).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1 ∪ x.2) ?_ ?_
    · rintro ⟨C, D⟩ hCD
      dsimp only
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_powersetCard] at hCD
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      have hdisjCD : Disjoint C D := hdisj.mono hCD.1.1 hCD.2.1
      refine ⟨Finset.union_subset (hCD.1.1.trans hPU) (hCD.2.1.trans Finset.sdiff_subset), ?_⟩
      rw [Finset.card_union_of_disjoint hdisjCD, hCD.1.2, hCD.2.2]
      omega
    · rintro ⟨C₁, D₁⟩ h1 ⟨C₂, D₂⟩ h2 hEq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_powersetCard] at h1 h2
      dsimp only at h1 h2 hEq
      have hC1 : (C₁ ∪ D₁) ∩ P = C₁ := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1.1.1,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left h1.2.1), Finset.union_empty]
      have hC2 : (C₂ ∪ D₂) ∩ P = C₂ := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h2.1.1,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left h2.2.1), Finset.union_empty]
      have hD1 : (C₁ ∪ D₁) ∩ R = D₁ := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h1.1.1),
          Finset.inter_eq_left.mpr h1.2.1, Finset.empty_union]
      have hD2 : (C₂ ∪ D₂) ∩ R = D₂ := by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left h2.1.1),
          Finset.inter_eq_left.mpr h2.2.1, Finset.empty_union]
      ext1 <;> [exact hC1 ▸ hC2 ▸ congr_arg (· ∩ P) hEq; exact hD1 ▸ hD2 ▸ congr_arg (· ∩ R) hEq]
  rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    hPcard, hRcard] at hinj
  simpa [U, Finset.card_powersetCard, Finset.card_range] using hinj

private lemma count_same_not_mixed_le (m k : ℕ) :
    ((range (2 * m)).powersetCard m |>.filter (fun A =>
      k ∈ exceptional A (range (2 * m) \ A) ∧
      k ∉ image₂ Nat.add A (range (2 * m) \ A))).card ≤
      2 ^ (xs m k).card * (2 * m - 2 * (xs m k).card).choose (m - (xs m k).card) := by
  set U := range (2 * m)
  set S₁ := xs m k
  let S₂ := S₁.image (fun x => k - x)
  let P := S₁ ∪ S₂
  let R := U \ P
  have hPU : P ⊆ U := xs_union_subset
  have hdisjPR : Disjoint P R := disjoint_sdiff_self_right
  have hRcard : R.card = 2 * m - 2 * S₁.card := by
    rw [Finset.card_sdiff_of_subset hPU, Finset.card_range,
      Finset.card_union_of_disjoint xs_disjoint, Finset.card_image_of_injOn xs_injOn]
    dsimp only [S₁]
    omega
  have hsub : (U.powersetCard m).filter (fun A =>
      k ∈ exceptional A (U \ A) ∧ k ∉ image₂ Nat.add A (U \ A)) ⊆
      (U.powersetCard m).filter (fun A => ∀ x ∈ S₁, x ∈ A ↔ k - x ∈ A) := by
    intro A hA
    rw [Finset.mem_filter] at hA ⊢
    refine ⟨hA.1, fun x hx => ?_⟩
    have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
    have hkxU : k - x ∈ U := Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.2
    have hlt : x < k - x := (Finset.mem_filter.mp hx).2.1
    have hadd : x + (k - x) = k := by omega
    have hadd' : (k - x) + x = k := by omega
    constructor
    · intro hxA
      by_contra hkxA
      apply hA.2.2
      exact Finset.mem_image₂.mpr ⟨x, hxA, k - x, Finset.mem_sdiff.mpr ⟨hkxU, hkxA⟩, hadd⟩
    · intro hkxA
      by_contra hxA
      apply hA.2.2
      exact Finset.mem_image₂.mpr ⟨k - x, hkxA, x, Finset.mem_sdiff.mpr ⟨hxU, hxA⟩, hadd'⟩
  refine (Finset.card_le_card hsub).trans ?_
  have hinj : ((U.powersetCard m).filter (fun A => ∀ x ∈ S₁, x ∈ A ↔ k - x ∈ A)).card ≤
      (S₁.powerset.sigma (fun T => R.powersetCard (m - 2 * T.card))).card := by
    refine Finset.card_le_card_of_injOn (fun A => ⟨A ∩ S₁, A ∩ R⟩) ?_ ?_
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powersetCard]
      refine ⟨Finset.inter_subset_right, Finset.inter_subset_right, ?_⟩
      have hS2 : A ∩ S₂ = (A ∩ S₁).image (fun x => k - x) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_image, S₂]
        constructor
        · rintro ⟨hyA, x, hxS₁, rfl⟩
          exact ⟨x, ⟨(hA.2 x hxS₁).mpr hyA, hxS₁⟩, rfl⟩
        · rintro ⟨x, ⟨hxA, hxS₁⟩, rfl⟩
          exact ⟨(hA.2 x hxS₁).mp hxA, x, hxS₁, rfl⟩
      have hAP : (A ∩ P).card = 2 * (A ∩ S₁).card := by
        have hdisjA : Disjoint (A ∩ S₁) (A ∩ S₂) :=
          xs_disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [show A ∩ P = (A ∩ S₁) ∪ (A ∩ S₂) by rw [Finset.inter_union_distrib_left],
          Finset.card_union_of_disjoint hdisjA, hS2,
          Finset.card_image_of_injOn (xs_injOn.mono Finset.inter_subset_right)]
        ring
      have hUpart : A = (A ∩ P) ∪ (A ∩ R) := by
        rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hPU,
          Finset.inter_eq_left.mpr hA.1.1]
      have hdisjPR' : Disjoint (A ∩ P) (A ∩ R) :=
        hdisjPR.mono Finset.inter_subset_right Finset.inter_subset_right
      have hcard := congr_arg Finset.card hUpart
      rw [Finset.card_union_of_disjoint hdisjPR', hAP, hA.1.2] at hcard
      dsimp only
      omega
    · intro A₁ hA₁ A₂ hA₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA₁ hA₂
      have h1 : A₁ ∩ S₁ = A₂ ∩ S₁ := congr_arg Sigma.fst hEq
      have h2 : A₁ ∩ R = A₂ ∩ R := by
        have hEq2 := congr_arg Sigma.snd hEq
        dsimp only at hEq2
        exact hEq2
      have hS2_1 : A₁ ∩ S₂ = (A₁ ∩ S₁).image (fun x => k - x) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_image, S₂]
        constructor
        · rintro ⟨hyA, x, hxS₁, rfl⟩
          exact ⟨x, ⟨(hA₁.2 x hxS₁).mpr hyA, hxS₁⟩, rfl⟩
        · rintro ⟨x, ⟨hxA, hxS₁⟩, rfl⟩
          exact ⟨(hA₁.2 x hxS₁).mp hxA, x, hxS₁, rfl⟩
      have hS2_2 : A₂ ∩ S₂ = (A₂ ∩ S₁).image (fun x => k - x) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_image, S₂]
        constructor
        · rintro ⟨hyA, x, hxS₁, rfl⟩
          exact ⟨x, ⟨(hA₂.2 x hxS₁).mpr hyA, hxS₁⟩, rfl⟩
        · rintro ⟨x, ⟨hxA, hxS₁⟩, rfl⟩
          exact ⟨(hA₂.2 x hxS₁).mp hxA, x, hxS₁, rfl⟩
      have hP_eq : A₁ ∩ P = A₂ ∩ P := by
        rw [show A₁ ∩ P = (A₁ ∩ S₁) ∪ (A₁ ∩ S₂) by rw [Finset.inter_union_distrib_left],
          show A₂ ∩ P = (A₂ ∩ S₁) ∪ (A₂ ∩ S₂) by rw [Finset.inter_union_distrib_left],
          hS2_1, hS2_2, h1]
      have hU1 : A₁ = (A₁ ∩ P) ∪ (A₁ ∩ R) := by
        rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hPU,
          Finset.inter_eq_left.mpr hA₁.1.1]
      have hU2 : A₂ = (A₂ ∩ P) ∪ (A₂ ∩ R) := by
        rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hPU,
          Finset.inter_eq_left.mpr hA₂.1.1]
      rw [hU1, hU2, hP_eq, h2]
  refine hinj.trans ?_
  rw [Finset.card_sigma]
  calc ∑ T ∈ S₁.powerset, (R.powersetCard (m - 2 * T.card)).card
      = ∑ T ∈ S₁.powerset, R.card.choose (m - 2 * T.card) := by
        refine Finset.sum_congr rfl fun T _ => Finset.card_powersetCard _ _
    _ ≤ ∑ _T ∈ S₁.powerset, (2 * m - 2 * S₁.card).choose (m - S₁.card) := by
        refine Finset.sum_le_sum fun T _ => ?_
        rw [hRcard]
        have hmid := Nat.choose_le_middle (m - 2 * T.card) (2 * m - 2 * S₁.card)
        have hdiv : (2 * m - 2 * S₁.card) / 2 = m - S₁.card := by omega
        rwa [hdiv] at hmid
    _ = 2 ^ S₁.card * (2 * m - 2 * S₁.card).choose (m - S₁.card) := by
        rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]

private lemma count_mixed_not_same_le (m k : ℕ) :
    ((range (2 * m)).powersetCard m |>.filter (fun A =>
      k ∈ exceptional A (range (2 * m) \ A) ∧
      k ∉ image₂ Nat.add A A ∪ image₂ Nat.add (range (2 * m) \ A) (range (2 * m) \ A))).card ≤
      2 ^ (xs m k).card * (2 * m - 2 * (xs m k).card).choose (m - (xs m k).card) := by
  set U := range (2 * m)
  set S₁ := xs m k
  let S₂ := S₁.image (fun x => k - x)
  let P := S₁ ∪ S₂
  let R := U \ P
  have hPU : P ⊆ U := xs_union_subset
  have hdisjPR : Disjoint P R := disjoint_sdiff_self_right
  have hRcard : R.card = 2 * m - 2 * S₁.card := by
    rw [Finset.card_sdiff_of_subset hPU, Finset.card_range,
      Finset.card_union_of_disjoint xs_disjoint, Finset.card_image_of_injOn xs_injOn]
    dsimp only [S₁]
    omega
  have hsub : (U.powersetCard m).filter (fun A =>
      k ∈ exceptional A (U \ A) ∧ k ∉ image₂ Nat.add A A ∪ image₂ Nat.add (U \ A) (U \ A)) ⊆
      (U.powersetCard m).filter (fun A => ∀ x ∈ S₁, x ∈ A ↔ k - x ∉ A) := by
    intro A hA
    rw [Finset.mem_filter] at hA ⊢
    refine ⟨hA.1, fun x hx => ?_⟩
    have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
    have hkxU : k - x ∈ U := Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.2
    have hlt : x < k - x := (Finset.mem_filter.mp hx).2.1
    have hadd : x + (k - x) = k := by omega
    constructor
    · intro hxA hkxA
      apply hA.2.2
      exact Finset.mem_union_left _ (Finset.mem_image₂.mpr ⟨x, hxA, k - x, hkxA, hadd⟩)
    · intro hkxA
      by_contra hxA
      apply hA.2.2
      exact Finset.mem_union_right _
        (Finset.mem_image₂.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxU, hxA⟩,
          k - x, Finset.mem_sdiff.mpr ⟨hkxU, hkxA⟩, hadd⟩)
  refine (Finset.card_le_card hsub).trans ?_
  have hinj : ((U.powersetCard m).filter (fun A => ∀ x ∈ S₁, x ∈ A ↔ k - x ∉ A)).card ≤
      (S₁.powerset ×ˢ R.powersetCard (m - S₁.card)).card := by
    refine Finset.card_le_card_of_injOn (fun A => (A ∩ S₁, A ∩ R)) ?_ ?_
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powersetCard]
      refine ⟨Finset.inter_subset_right, Finset.inter_subset_right, ?_⟩
      have hS2 : A ∩ S₂ = (S₁ \ (A ∩ S₁)).image (fun x => k - x) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_sdiff, S₂]
        constructor
        · rintro ⟨hyA, x, hxS₁, rfl⟩
          exact ⟨x, ⟨hxS₁, fun ⟨hxA, _⟩ => (hA.2 x hxS₁).mp hxA hyA⟩, rfl⟩
        · rintro ⟨x, ⟨hxS₁, hnxA⟩, rfl⟩
          have hxA : x ∉ A := fun hx => hnxA ⟨hx, hxS₁⟩
          exact ⟨not_not.mp fun hnkx => hxA ((hA.2 x hxS₁).mpr hnkx), x, hxS₁, rfl⟩
      have hAP : (A ∩ P).card = S₁.card := by
        have hdisjA : Disjoint (A ∩ S₁) (A ∩ S₂) :=
          xs_disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [show A ∩ P = (A ∩ S₁) ∪ (A ∩ S₂) by rw [Finset.inter_union_distrib_left],
          Finset.card_union_of_disjoint hdisjA, hS2,
          Finset.card_image_of_injOn (xs_injOn.mono Finset.sdiff_subset),
          Finset.card_sdiff_of_subset Finset.inter_subset_right]
        have := Finset.card_le_card (Finset.inter_subset_right : A ∩ S₁ ⊆ S₁)
        dsimp only [S₁] at this ⊢
        omega
      have hUpart : A = (A ∩ P) ∪ (A ∩ R) := by
        rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hPU,
          Finset.inter_eq_left.mpr hA.1.1]
      have hdisjPR' : Disjoint (A ∩ P) (A ∩ R) :=
        hdisjPR.mono Finset.inter_subset_right Finset.inter_subset_right
      have hcard := congr_arg Finset.card hUpart
      rw [Finset.card_union_of_disjoint hdisjPR', hAP, hA.1.2] at hcard
      dsimp only
      omega
    · intro A₁ hA₁ A₂ hA₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA₁ hA₂
      have h1 : A₁ ∩ S₁ = A₂ ∩ S₁ := congr_arg Prod.fst hEq
      have h2 : A₁ ∩ R = A₂ ∩ R := congr_arg Prod.snd hEq
      have hS2_1 : A₁ ∩ S₂ = (S₁ \ (A₁ ∩ S₁)).image (fun x => k - x) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_sdiff, S₂]
        constructor
        · rintro ⟨hyA, x, hxS₁, rfl⟩
          exact ⟨x, ⟨hxS₁, fun ⟨hxA, _⟩ => (hA₁.2 x hxS₁).mp hxA hyA⟩, rfl⟩
        · rintro ⟨x, ⟨hxS₁, hnxA⟩, rfl⟩
          have hxA : x ∉ A₁ := fun hx => hnxA ⟨hx, hxS₁⟩
          exact ⟨not_not.mp fun hnkx => hxA ((hA₁.2 x hxS₁).mpr hnkx), x, hxS₁, rfl⟩
      have hS2_2 : A₂ ∩ S₂ = (S₁ \ (A₂ ∩ S₁)).image (fun x => k - x) := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_sdiff, S₂]
        constructor
        · rintro ⟨hyA, x, hxS₁, rfl⟩
          exact ⟨x, ⟨hxS₁, fun ⟨hxA, _⟩ => (hA₂.2 x hxS₁).mp hxA hyA⟩, rfl⟩
        · rintro ⟨x, ⟨hxS₁, hnxA⟩, rfl⟩
          have hxA : x ∉ A₂ := fun hx => hnxA ⟨hx, hxS₁⟩
          exact ⟨not_not.mp fun hnkx => hxA ((hA₂.2 x hxS₁).mpr hnkx), x, hxS₁, rfl⟩
      have hP_eq : A₁ ∩ P = A₂ ∩ P := by
        rw [show A₁ ∩ P = (A₁ ∩ S₁) ∪ (A₁ ∩ S₂) by rw [Finset.inter_union_distrib_left],
          show A₂ ∩ P = (A₂ ∩ S₁) ∪ (A₂ ∩ S₂) by rw [Finset.inter_union_distrib_left],
          hS2_1, hS2_2, h1]
      have hU1 : A₁ = (A₁ ∩ P) ∪ (A₁ ∩ R) := by
        rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hPU,
          Finset.inter_eq_left.mpr hA₁.1.1]
      have hU2 : A₂ = (A₂ ∩ P) ∪ (A₂ ∩ R) := by
        rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hPU,
          Finset.inter_eq_left.mpr hA₂.1.1]
      rw [hU1, hU2, hP_eq, h2]
  refine hinj.trans ?_
  rw [Finset.card_product, Finset.card_powerset, Finset.card_powersetCard, hRcard]

private lemma xs_card_eq_lt {m k : ℕ} (hk : k < 2 * m) : (xs m k).card = (k + 1) / 2 := by
  have heq : xs m k = range ((k + 1) / 2) := by
    ext x
    simp only [xs, Finset.mem_filter, Finset.mem_range]
    omega
  rw [heq, Finset.card_range]

private lemma xs_card_eq_ge {m k : ℕ} (_hm : 1 ≤ m) (hk1 : 2 * m ≤ k) (hk2 : k < 4 * m - 1) :
    (xs m k).card = (4 * m - 1 - k) / 2 := by
  have hbij : (xs m k).card = (xs m (4 * m - 2 - k)).card := by
    refine Finset.card_bij (fun x _ => 2 * m - 1 - (k - x)) ?_ ?_ ?_
    · intro x hx
      simp only [xs, Finset.mem_filter, Finset.mem_range] at hx ⊢
      omega
    · intro a ha b hb hab
      simp only [xs, Finset.mem_filter, Finset.mem_range] at ha hb
      omega
    · intro u hu
      simp only [xs, Finset.mem_filter, Finset.mem_range] at hu
      refine ⟨k - (2 * m - 1 - u), ?_, ?_⟩
      · simp only [xs, Finset.mem_filter, Finset.mem_range]
        omega
      · omega
  rw [hbij, xs_card_eq_lt (by omega)]
  congr 1
  omega

private lemma filter_xs_card_le (m p : ℕ) (hm : 1 ≤ m) :
    ((range (4 * m - 1)).filter (fun k => (xs m k).card = p)).card ≤ 4 := by
  classical
  have hsub : (range (4 * m - 1)).filter (fun k => (xs m k).card = p) ⊆
      ({2 * p - 1, 2 * p, 4 * m - 1 - 2 * p, 4 * m - 2 - 2 * p} : Finset ℕ) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hlt : k < 2 * m
    · rw [xs_card_eq_lt hlt] at hk
      omega
    · rw [xs_card_eq_ge hm (not_lt.mp hlt) hk.1] at hk
      omega
  refine (Finset.card_le_card hsub).trans ?_
  linarith [Finset.card_insert_le (2 * p - 1) {2 * p, 4 * m - 1 - 2 * p, 4 * m - 2 - 2 * p},
    Finset.card_insert_le (2 * p) {4 * m - 1 - 2 * p, 4 * m - 2 - 2 * p},
    Finset.card_insert_le (4 * m - 1 - 2 * p) {4 * m - 2 - 2 * p},
    Finset.card_singleton (4 * m - 2 - 2 * p)]

private lemma expected_le_32 (m : ℕ) (hm : 1 ≤ m) : expected m ≤ 32 := by
  classical
  let U := range (2 * m)
  let F := U.powersetCard m
  have hF_pos : (0 : ℝ) < F.card := by
    rw [Nat.cast_pos, Finset.card_powersetCard, Finset.card_range]
    exact Nat.choose_pos (by omega)
  have hexp_sub : ∀ A ∈ F, exceptional A (U \ A) ⊆ range (4 * m - 1) := by
    intro A hA k hk
    rw [Finset.mem_powersetCard] at hA
    rw [Finset.mem_range]
    simp only [exceptional, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image₂] at hk
    rcases hk with ⟨⟨x, hx, y, hy, hxy⟩ | ⟨x, hx, y, hy, hxy⟩, _⟩ | ⟨⟨x, hx, y, hy, hxy⟩, _⟩
    · change x + y = k at hxy
      have := Finset.mem_range.mp (hA.1 hx)
      have := Finset.mem_range.mp (hA.1 hy)
      omega
    · change x + y = k at hxy
      have := Finset.mem_range.mp hx.1
      have := Finset.mem_range.mp hy.1
      omega
    · change x + y = k at hxy
      have := Finset.mem_range.mp (hA.1 hx)
      have := Finset.mem_range.mp hy.1
      omega
  have hsum_swap : (∑ A ∈ F, ((exceptional A (U \ A)).card : ℝ)) =
      ∑ k ∈ range (4 * m - 1), ((F.filter (fun A => k ∈ exceptional A (U \ A))).card : ℝ) := by
    have h1 : ∀ A ∈ F, ((exceptional A (U \ A)).card : ℝ) =
        ∑ k ∈ range (4 * m - 1), if k ∈ exceptional A (U \ A) then (1 : ℝ) else 0 := by
      intro A hA
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hexp_sub A hA)]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hk_bound : ∀ k ∈ range (4 * m - 1),
      ((F.filter (fun A => k ∈ exceptional A (U \ A))).card : ℝ) / F.card ≤
        2 * (2 / 3 : ℝ) ^ ((xs m k).card - 1) := by
    intro k _
    have hp_le : (xs m k).card ≤ m := xs_card_le
    rcases Nat.eq_zero_or_pos (xs m k).card with hp0 | hp1
    · rw [hp0, Nat.zero_sub, pow_zero, mul_one]
      have hle : (F.filter (fun A => k ∈ exceptional A (U \ A))).card ≤ F.card :=
        Finset.card_filter_le _ _
      have : ((F.filter (fun A => k ∈ exceptional A (U \ A))).card : ℝ) / F.card ≤ 1 :=
        (div_le_one hF_pos).mpr (Nat.cast_le.mpr hle)
      linarith
    · have hpart : F.filter (fun A => k ∈ exceptional A (U \ A)) ⊆
          F.filter (fun A => k ∈ exceptional A (U \ A) ∧ k ∉ image₂ Nat.add A (U \ A)) ∪
          F.filter (fun A => k ∈ exceptional A (U \ A) ∧
            k ∉ image₂ Nat.add A A ∪ image₂ Nat.add (U \ A) (U \ A)) := by
        intro A hA
        rw [Finset.mem_filter] at hA
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        have hkex := hA.2
        simp only [exceptional, Finset.mem_union, Finset.mem_sdiff] at hkex
        rcases hkex with ⟨_, hnm⟩ | ⟨_, hns⟩
        · exact Or.inl ⟨hA.1, hA.2, hnm⟩
        · exact Or.inr ⟨hA.1, hA.2, by simpa [Finset.mem_union] using hns⟩
      have hcard_le : (F.filter (fun A => k ∈ exceptional A (U \ A))).card ≤
          2 * (2 ^ (xs m k).card * (2 * m - 2 * (xs m k).card).choose (m - (xs m k).card)) := by
        refine (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans ?_)
        have h1 : (F.filter (fun A => k ∈ exceptional A (U \ A) ∧ k ∉ image₂ Nat.add A (U \ A))).card ≤
            2 ^ (xs m k).card * (2 * m - 2 * (xs m k).card).choose (m - (xs m k).card) :=
          count_same_not_mixed_le m k
        have h2 : (F.filter (fun A => k ∈ exceptional A (U \ A) ∧
            k ∉ image₂ Nat.add A A ∪ image₂ Nat.add (U \ A) (U \ A))).card ≤
            2 ^ (xs m k).card * (2 * m - 2 * (xs m k).card).choose (m - (xs m k).card) :=
          count_mixed_not_same_le m k
        linarith
      have hF_lb : (2 * (xs m k).card).choose (xs m k).card *
          (2 * m - 2 * (xs m k).card).choose (m - (xs m k).card) ≤ F.card :=
        card_F_ge m (xs m k).card hp_le
      have hchoose_pos : (0 : ℝ) < ((2 * m - 2 * (xs m k).card).choose (m - (xs m k).card) : ℝ) := by
        rw [Nat.cast_pos]
        exact Nat.choose_pos (by omega)
      have hcb : (2 : ℝ) * 3 ^ ((xs m k).card - 1) ≤ ((2 * (xs m k).card).choose (xs m k).card : ℝ) := by
        exact_mod_cast centralBinom_ge_two_mul_three_pow hp1
      have hcb_pos : (0 : ℝ) < ((2 * (xs m k).card).choose (xs m k).card : ℝ) := by
        have : (0 : ℝ) < 2 * 3 ^ ((xs m k).card - 1) := by positivity
        linarith
      have hcast_le : ((F.filter (fun A => k ∈ exceptional A (U \ A))).card : ℝ) ≤
          2 * ((2 : ℝ) ^ (xs m k).card * ((2 * m - 2 * (xs m k).card).choose (m - (xs m k).card) : ℝ)) := by
        exact_mod_cast hcard_le
      have hcast_F : ((2 * (xs m k).card).choose (xs m k).card : ℝ) *
          ((2 * m - 2 * (xs m k).card).choose (m - (xs m k).card) : ℝ) ≤ F.card := by
        exact_mod_cast hF_lb
      rw [div_le_iff₀ hF_pos]
      calc ((F.filter (fun A => k ∈ exceptional A (U \ A))).card : ℝ)
          ≤ 2 * ((2 : ℝ) ^ (xs m k).card * ((2 * m - 2 * (xs m k).card).choose (m - (xs m k).card) : ℝ)) := hcast_le
        _ = 2 * ((2 : ℝ) ^ (xs m k).card / ((2 * (xs m k).card).choose (xs m k).card : ℝ)) *
              (((2 * (xs m k).card).choose (xs m k).card : ℝ) *
                ((2 * m - 2 * (xs m k).card).choose (m - (xs m k).card) : ℝ)) := by
            field_simp
        _ ≤ 2 * ((2 : ℝ) ^ (xs m k).card / (2 * 3 ^ ((xs m k).card - 1))) * F.card := by
            gcongr
        _ = 2 * (2 / 3 : ℝ) ^ ((xs m k).card - 1) * F.card := by
            have hp_eq : (2 : ℝ) ^ (xs m k).card = 2 * 2 ^ ((xs m k).card - 1) := by
              cases hcard : (xs m k).card with
              | zero => omega
              | succ q => simp [pow_succ']
            rw [hp_eq, div_pow]
            ring
  have hbound_sum : expected m ≤
      ∑ k ∈ range (4 * m - 1), 2 * (2 / 3 : ℝ) ^ ((xs m k).card - 1) := by
    rw [expected, hsum_swap, Finset.sum_div]
    exact Finset.sum_le_sum hk_bound
  have hgroup : ∑ k ∈ range (4 * m - 1), 2 * (2 / 3 : ℝ) ^ ((xs m k).card - 1) =
      ∑ p ∈ range (m + 1),
        (((range (4 * m - 1)).filter (fun k => (xs m k).card = p)).card : ℝ) *
          (2 * (2 / 3 : ℝ) ^ (p - 1)) := by
    have hmaps : ∀ k ∈ range (4 * m - 1), (xs m k).card ∈ range (m + 1) := by
      intro k _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le xs_card_le)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (f := fun k => 2 * (2 / 3 : ℝ) ^ ((xs m k).card - 1))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hsum_p : ∑ p ∈ range (m + 1), (4 : ℝ) * (2 * (2 / 3 : ℝ) ^ (p - 1)) ≤ 32 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_sub, pow_zero, mul_one, Nat.add_sub_cancel]
    have hgeom : ∑ x ∈ range m, (2 / 3 : ℝ) ^ x ≤ 3 := by
      rw [geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1)]
      have hpos : 0 ≤ (2 / 3 : ℝ) ^ m := by positivity
      have heq : ((2 / 3 : ℝ) ^ m - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℝ) ^ m) := by ring
      rw [heq]
      linarith
    have hrew : ∑ x ∈ range m, (4 : ℝ) * (2 * (2 / 3 : ℝ) ^ x) =
        8 * ∑ x ∈ range m, (2 / 3 : ℝ) ^ x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hrew]
    linarith
  refine hbound_sum.trans (hgroup.symm ▸ ?_)
  refine (Finset.sum_le_sum fun p _ => ?_).trans hsum_p
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast filter_xs_card_le m p hm

end OMA.P_mo_448683

theorem OMA.solution : type_of% @OMA.S_mo_448683.main := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨32, Filter.Eventually.of_forall fun n => ?_⟩
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  have hnn : 0 ≤ expected (n + 1) := by
    rw [expected]
    positivity
  rw [abs_of_nonneg hnn]
  exact OMA.P_mo_448683.expected_le_32 (n + 1) (Nat.succ_pos n)
