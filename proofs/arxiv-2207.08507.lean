import OMAStatements.S_arxiv_2207_08507

namespace OMA.Arxiv220708507

private lemma three_eq_zero_of_card_27 {F : Type} [Field F] [Fintype F]
    (hcard : Fintype.card F = 27) : (3 : F) = 0 := by
  have h27 : (Multiplicative.ofAdd (1 : F)) ^ Fintype.card (Multiplicative F) = 1 :=
    pow_card_eq_one
  rw [Fintype.card_multiplicative, hcard, ← ofAdd_nsmul] at h27
  have h27' : (27 : ℕ) • (1 : F) = 0 := Multiplicative.ofAdd.injective h27
  have hpow : (3 : F) ^ 3 = 0 := by
    rw [nsmul_eq_mul, mul_one] at h27'
    calc (3 : F) ^ 3 = (27 : ℕ) := by norm_num
      _ = 0 := h27'
  by_contra h3
  exact pow_ne_zero 3 h3 hpow

private lemma case_a_eq_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = 27) {b : F} (hb : b ≠ 0)
    {S : Finset F} (hS_card : S.card = 17) (hS_img : S.image (fun x => 1 * x + b) = S) :
    False := by
  have h3 : (3 : F) = 0 := three_eq_zero_of_card_27 hcard
  have hinj : Function.Injective (fun x : F => 1 * x + b) := fun x y hxy => by
    simp only [one_mul] at hxy
    exact add_right_cancel hxy
  have hsum : ∑ x ∈ S, (1 * x + b) = ∑ x ∈ S, x := by
    calc ∑ x ∈ S, (1 * x + b) = ∑ y ∈ S.image (fun x => 1 * x + b), y :=
          (Finset.sum_image (f := fun x : F => x) (fun x _ y _ h => hinj h)).symm
      _ = ∑ y ∈ S, y := by rw [hS_img]
  have hsum2 : ∑ x ∈ S, (1 * x + b) = (∑ x ∈ S, x) + (17 : F) * b := by
    simp [Finset.sum_add_distrib, Finset.sum_const, hS_card, nsmul_eq_mul]
  rw [hsum2] at hsum
  have h17 : (17 : F) * b = 0 :=
    add_left_cancel (a := ∑ x ∈ S, x) (hsum.trans (add_zero (∑ x ∈ S, x)).symm)
  have h17_eq : (17 : F) = 2 := by
    calc (17 : F) = 3 * 5 + 2 := by norm_num
      _ = 0 * 5 + 2 := by rw [h3]
      _ = 2 := by ring
  have h2 : (2 : F) ≠ 0 := by
    intro h2z
    have h1 : (1 : F) = 0 := by
      calc (1 : F) = 3 - 2 := by norm_num
        _ = 0 - 0 := by rw [h3, h2z]
        _ = 0 := sub_zero 0
    exact one_ne_zero h1
  rw [h17_eq] at h17
  exact hb ((mul_eq_zero.mp h17).resolve_left h2)

private lemma case_a_ne_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = 27) {a b : F} (ha : a ≠ 0) (ha1 : a ≠ 1) (hsq : IsSquare a)
    {S : Finset F} (hS_card : S.card = 17) (hS_img : S.image (fun x => a * x + b) = S) :
    False := by
  obtain ⟨c, rfl⟩ := hsq
  have hc : c ≠ 0 := fun hc0 => ha (by simp [hc0])
  have hu26 : (Units.mk0 c hc) ^ 26 = 1 := by
    have hcu : Fintype.card Fˣ = 26 := by
      rw [Fintype.card_units, hcard]
    simpa [hcu] using (pow_card_eq_one (x := Units.mk0 c hc))
  have hc26 : c ^ 26 = 1 := congrArg Units.val hu26
  have ha13 : (c * c) ^ 13 = 1 := by
    calc (c * c) ^ 13 = (c ^ 2) ^ 13 := by ring
      _ = c ^ (2 * 13) := by rw [← pow_mul]
      _ = c ^ 26 := by norm_num
      _ = 1 := hc26
  have hpow_ne : ∀ k : ℕ, 0 < k → k < 13 → (c * c) ^ k ≠ 1 := by
    intro k hk0 hk13 hpow
    let u := Units.mk0 (c * c) ha
    have hu_pow : u ^ k = 1 := Units.ext hpow
    have hu_13 : u ^ 13 = 1 := Units.ext ha13
    have hdvd : orderOf u ∣ 13 := orderOf_dvd_of_pow_eq_one hu_13
    have hprime : Nat.Prime 13 := by decide
    rcases hprime.eq_one_or_self_of_dvd _ hdvd with hord1 | hord13
    · have hu1 : u = 1 := orderOf_eq_one_iff.mp hord1
      exact ha1 (congrArg Units.val hu1)
    · have h13_dvd : 13 ∣ k := by
        rw [← hord13]
        exact orderOf_dvd_of_pow_eq_one hu_pow
      exact absurd (Nat.le_of_dvd hk0 h13_dvd) (by omega)
  let x0 : F := b * (1 - c * c)⁻¹
  have hx0_fix : c * c * x0 + b = x0 := by
    have h1a : 1 - c * c ≠ 0 := sub_ne_zero.mpr ha1.symm
    dsimp [x0]
    calc c * c * (b * (1 - c * c)⁻¹) + b
        = b * (c * c * (1 - c * c)⁻¹ + (1 - c * c) * (1 - c * c)⁻¹) := by
            rw [mul_inv_cancel₀ h1a]; ring
      _ = b * ((c * c + (1 - c * c)) * (1 - c * c)⁻¹) := by ring
      _ = b * (1 - c * c)⁻¹ := by
            have hsum1 : c * c + (1 - c * c) = 1 := by ring
            rw [hsum1, one_mul]
  let S' : Finset F := (S.erase x0).image (fun x => x - x0)
  have h0_nmem : (0 : F) ∉ S' := by
    simp only [S', Finset.mem_image, Finset.mem_erase, ne_eq, not_exists, not_and]
    intro x hne hsub
    exact hne.1 (sub_eq_zero.mp hsub)
  have hS'_card : S'.card = 16 ∨ S'.card = 17 := by
    have hinj_sub : Function.Injective (fun x : F => x - x0) := sub_left_injective
    rw [Finset.card_image_of_injective _ hinj_sub]
    by_cases hx0 : x0 ∈ S
    · left; rw [Finset.card_erase_of_mem hx0, hS_card]
    · right; rw [Finset.erase_eq_self.mpr hx0, hS_card]
  have hS'_img : S'.image (fun y => c * c * y) = S' := by
    have h_erase_img : (S.erase x0).image (fun x => c * c * x + b) = S.erase x0 := by
      ext z
      simp only [Finset.mem_image, Finset.mem_erase, ne_eq]
      constructor
      · rintro ⟨x, ⟨hx_ne, hxS⟩, rfl⟩
        refine ⟨fun h => hx_ne ?_, ?_⟩
        · exact mul_left_cancel₀ ha (add_right_cancel (h.trans hx0_fix.symm))
        · rw [← hS_img]
          exact Finset.mem_image_of_mem _ hxS
      · rintro ⟨hz_ne, hzS⟩
        have hz_img : z ∈ S.image (fun x => c * c * x + b) := hS_img.symm ▸ hzS
        rcases Finset.mem_image.mp hz_img with ⟨x, hxS, rfl⟩
        refine ⟨x, ⟨fun h => hz_ne ?_, hxS⟩, rfl⟩
        rw [h, hx0_fix]
    ext w
    simp only [S', Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      have hx' : c * c * x + b ∈ S.erase x0 := by
        rw [← h_erase_img]
        exact Finset.mem_image_of_mem _ hx
      refine ⟨c * c * x + b, hx', ?_⟩
      calc c * c * x + b - x0 = c * c * x + b - (c * c * x0 + b) := by rw [hx0_fix]
        _ = c * c * (x - x0) := by ring
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ (S.erase x0).image (fun x => c * c * x + b) := h_erase_img.symm ▸ hz
      rcases Finset.mem_image.mp hz' with ⟨x, hx, rfl⟩
      refine ⟨x - x0, ⟨x, hx, rfl⟩, ?_⟩
      calc c * c * (x - x0) = c * c * x + b - (c * c * x0 + b) := by ring
        _ = c * c * x + b - x0 := by rw [hx0_fix]
  let orb : F → Finset F := fun y => (Finset.range 13).image (fun k => (c * c) ^ k * y)
  have horb_card : ∀ y : F, y ≠ 0 → (orb y).card = 13 := by
    intro y hy
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
    · exact (this hk₂ hk₁ heq.symm (le_of_not_ge hle)).symm
    have hpow_eq : (c * c) ^ k₁ = (c * c) ^ k₂ := mul_right_cancel₀ hy heq
    have hdiff : (c * c) ^ (k₂ - k₁) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero k₁ ha)
      rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hpow_eq]
    by_contra hne
    exact hpow_ne (k₂ - k₁) (by omega) (by omega) hdiff
  have horb_sub : ∀ y ∈ S', orb y ⊆ S' := by
    intro y hy
    have hpow_mem : ∀ k : ℕ, (c * c) ^ k * y ∈ S' := by
      intro k
      induction k with
      | zero => simpa using hy
      | succ k ih =>
        rw [pow_succ', mul_assoc, ← hS'_img]
        exact Finset.mem_image_of_mem _ ih
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    exact hpow_mem k
  have horb_mem_self : ∀ y : F, y ∈ orb y := fun y =>
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by decide), by simp⟩
  have horb_eq_or_disjoint : ∀ y₁ y₂ : F, orb y₁ = orb y₂ ∨ Disjoint (orb y₁) (orb y₂) := by
    intro y₁ y₂
    by_cases hdisj : Disjoint (orb y₁) (orb y₂)
    · exact Or.inr hdisj
    · left
      rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨z, hz₁, hz₂⟩
      rcases Finset.mem_image.mp hz₁ with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨k₂, hk₂, hz_eq⟩
      rw [Finset.mem_range] at hk₁ hk₂
      have hpow_shift : ∀ y : F, ∀ k : ℕ, (c * c) ^ k * y ∈ orb y := by
        intro y k
        refine Finset.mem_image.mpr ⟨k % 13, Finset.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
        have hdiv : k = 13 * (k / 13) + k % 13 := (Nat.div_add_mod k 13).symm
        have hpow_k : (c * c) ^ k = (c * c) ^ (k % 13) := by
          conv_lhs => rw [hdiv, pow_add, pow_mul, ha13, one_pow, one_mul]
        rw [hpow_k]
      have hy₁_in : y₁ ∈ orb y₂ := by
        have hy₁_eq : y₁ = (c * c) ^ (13 - k₁ + k₂) * y₂ := by
          calc y₁ = (c * c) ^ 13 * y₁ := by rw [ha13, one_mul]
            _ = (c * c) ^ (13 - k₁) * ((c * c) ^ k₁ * y₁) := by
                rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
            _ = (c * c) ^ (13 - k₁) * ((c * c) ^ k₂ * y₂) := by rw [hz_eq]
            _ = (c * c) ^ (13 - k₁ + k₂) * y₂ := by rw [← mul_assoc, ← pow_add]
        rw [hy₁_eq]
        exact hpow_shift y₂ _
      have hy₂_in : y₂ ∈ orb y₁ := by
        have hy₂_eq : y₂ = (c * c) ^ (13 - k₂ + k₁) * y₁ := by
          calc y₂ = (c * c) ^ 13 * y₂ := by rw [ha13, one_mul]
            _ = (c * c) ^ (13 - k₂) * ((c * c) ^ k₂ * y₂) := by
                rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
            _ = (c * c) ^ (13 - k₂) * ((c * c) ^ k₁ * y₁) := by rw [← hz_eq]
            _ = (c * c) ^ (13 - k₂ + k₁) * y₁ := by rw [← mul_assoc, ← pow_add]
        rw [hy₂_eq]
        exact hpow_shift y₁ _
      have hsub : ∀ u v : F, u ∈ orb v → orb u ⊆ orb v := by
        intro u v huv w hw
        rcases Finset.mem_image.mp huv with ⟨j, _, rfl⟩
        rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
        rw [← mul_assoc, ← pow_add]
        exact hpow_shift v (i + j)
      exact Finset.Subset.antisymm (hsub y₁ y₂ hy₁_in) (hsub y₂ y₁ hy₂_in)
  have hS'_eq : S' = (S'.image orb).biUnion id := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hy
      exact ⟨orb y, ⟨y, hy, rfl⟩, horb_mem_self y⟩
    · rintro ⟨O, ⟨z, hz, rfl⟩, hyO⟩
      exact horb_sub z hz hyO
  have hcard_biUnion : S'.card = ∑ O ∈ S'.image orb, O.card := by
    conv_lhs => rw [hS'_eq]
    refine Finset.card_biUnion ?_
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨y₂, _, rfl⟩
    exact (horb_eq_or_disjoint y₁ y₂).resolve_left hne
  have hcard_each : ∀ O ∈ S'.image orb, O.card = 13 := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨y, hy, rfl⟩
    exact horb_card y (fun hy0 => h0_nmem (hy0 ▸ hy))
  have hcard_mul : S'.card = (S'.image orb).card * 13 := by
    rw [hcard_biUnion, Finset.sum_congr rfl hcard_each, Finset.sum_const, smul_eq_mul]
  rcases hS'_card with h16 | h17 <;> omega

end OMA.Arxiv220708507

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08507.main := by
  intro F _ _ _ hcard a b ha hsq hne S hScard hSimg
  by_cases ha1 : a = 1
  · subst ha1
    have hb : b ≠ 0 := hne.resolve_left (not_not_intro rfl)
    exact OMA.Arxiv220708507.case_a_eq_one hcard hb hScard hSimg
  · exact OMA.Arxiv220708507.case_a_ne_one hcard ha ha1 hsq hScard hSimg
