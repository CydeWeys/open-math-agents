import OMAStatements.S_mo_342987

open OMA.S_mo_342987

theorem OMA.solution : type_of% @OMA.S_mo_342987.main := by
  intro ι V D _ _ _ _ _ _ _ P _ _ _ p h hp hh W A B
  let WA : Subgroup (V ≃ₗ[ℝ] V) := Subgroup.closure (P.reflection '' A)
  let WB : Subgroup (V ≃ₗ[ℝ] V) := Subgroup.closure (P.reflection '' B)
  by_contra h_neither
  rw [not_or] at h_neither
  rcases h_neither with ⟨hWA_ne, hWB_ne⟩
  have hWA_le : WA ≤ W := Subgroup.closure_mono (Set.image_subset_range _ _)
  have hWB_le : WB ≤ W := Subgroup.closure_mono (Set.image_subset_range _ _)
  have h_exists_not_mem :
      ∀ (S : Subgroup (V ≃ₗ[ℝ] V)), S ≤ W → S ≠ W → ∃ i : ι, P.reflection i ∉ S := by
    intro S hle hne
    by_contra h_all
    push Not at h_all
    apply hne
    refine le_antisymm hle ?_
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h_all i
  have h_neg_refl : ∀ i : ι, P.reflection (P.reflectionPerm i i) = P.reflection i := by
    intro i
    rw [P.reflection_reflectionPerm]
    have hsq : P.reflection i * P.reflection i = 1 := by
      rw [← sq, P.reflection_sq]
    rw [hsq, one_mul]
  have h_neg_root : ∀ i : ι, P.root (P.reflectionPerm i i) = -P.root i := by
    intro i
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have h_pairing_neg_left : ∀ i j : ι, P.pairing (P.reflectionPerm i i) j = -P.pairing i j := by
    intro i j
    rw [← P.root_coroot'_eq_pairing, h_neg_root, map_neg, P.root_coroot'_eq_pairing]
  have h_pairing_neg_right : ∀ i j : ι, P.pairing i (P.reflectionPerm j j) = -P.pairing i j := by
    intro i j
    have hcor : P.coroot (P.reflectionPerm j j) = -P.coroot j := by
      have h1 := P.reflectionPerm_coroot j j
      rw [P.root_coroot_two j, two_smul] at h1
      rw [← h1]
      abel
    change (P.toLinearMap (P.root i)) (P.coroot (P.reflectionPerm j j)) =
      -(P.toLinearMap (P.root i)) (P.coroot j)
    rw [hcor, map_neg]
  let flipPos : ι → ι := fun i => if 0 < p (P.root i) then i else P.reflectionPerm i i
  have h_flip_refl : ∀ i : ι, P.reflection (flipPos i) = P.reflection i := by
    intro i
    dsimp only [flipPos]
    split_ifs
    · rfl
    · exact h_neg_refl i
  have h_flip_p : ∀ i : ι, 0 < p (P.root (flipPos i)) := by
    intro i
    dsimp only [flipPos]
    split_ifs with hpos
    · exact hpos
    · rw [h_neg_root, map_neg, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt hpos) (hp i)
  have h_flip_pair_zero : ∀ i j : ι, P.pairing (flipPos i) (flipPos j) = 0 ↔ P.pairing i j = 0 := by
    intro i j
    dsimp only [flipPos]
    split_ifs <;> simp [h_pairing_neg_left, h_pairing_neg_right]
  let X : Set ι := {i | P.reflection i ∉ WB}
  let Y : Set ι := {j | P.reflection j ∉ WA}
  have hX_ne : X.Nonempty := h_exists_not_mem WB hWB_le hWB_ne
  have hY_ne : Y.Nonempty := h_exists_not_mem WA hWA_le hWA_ne
  have h_orth : ∀ i ∈ X, ∀ j ∈ Y, P.pairing i j = 0 := by
    intro i0 hi0 j0 hj0
    rw [← h_flip_pair_zero i0 j0]
    let i := flipPos i0
    let j := flipPos j0
    have hi_not_B : P.reflection i ∉ WB := by rwa [h_flip_refl]
    have hj_not_A : P.reflection j ∉ WA := by rwa [h_flip_refl]
    have hi_p : 0 < p (P.root i) := h_flip_p i0
    have hj_p : 0 < p (P.root j) := h_flip_p j0
    have hi_A : i ∈ A := by
      by_contra hi_not_A
      have hi_B : i ∈ B :=
        ⟨hi_p, lt_of_le_of_ne (le_of_not_gt fun hpos => hi_not_A ⟨hi_p, hpos⟩) (hh i)⟩
      exact hi_not_B (Subgroup.subset_closure ⟨i, hi_B, rfl⟩)
    have hj_B : j ∈ B := by
      by_contra hj_not_B
      have hj_A : j ∈ A :=
        ⟨hj_p, lt_of_le_of_ne (le_of_not_gt fun hneg => hj_not_B ⟨hj_p, hneg⟩) (hh j).symm⟩
      exact hj_not_A (Subgroup.subset_closure ⟨j, hj_A, rfl⟩)
    have hi_h : 0 < h (P.root i) := hi_A.2
    have hj_h : h (P.root j) < 0 := hj_B.2
    have hi_WA : P.reflection i ∈ WA := Subgroup.subset_closure ⟨i, hi_A, rfl⟩
    have hj_WB : P.reflection j ∈ WB := Subgroup.subset_closure ⟨j, hj_B, rfl⟩
    have h_conj_A : ∀ m : ι, P.reflection m ∈ WA → P.reflection (P.reflectionPerm i m) ∈ WA := by
      intro m hm
      rw [P.reflection_reflectionPerm]
      exact WA.mul_mem (WA.mul_mem hi_WA hm) hi_WA
    have h_conj_B : ∀ m : ι, P.reflection m ∈ WB → P.reflection (P.reflectionPerm j m) ∈ WB := by
      intro m hm
      rw [P.reflection_reflectionPerm]
      exact WB.mul_mem (WB.mul_mem hj_WB hm) hj_WB
    have h_mem_set := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i j
    set l : ℤ := P.pairingIn ℤ i j
    set k : ℤ := P.pairingIn ℤ j i
    have hl_eq : (l : ℝ) = P.pairing i j := by
      simpa using P.algebraMap_pairingIn ℤ i j
    have hk_eq : (k : ℝ) = P.pairing j i := by
      simpa using P.algebraMap_pairingIn ℤ j i
    rw [← hl_eq]
    by_contra hl0
    have hl0' : l ≠ 0 := fun h0 => hl0 (by simp [h0])
    have h_signs : (0 < k ∧ 0 < l) ∨ (k < 0 ∧ l < 0) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h_mem_set
      rcases h_mem_set with ⟨hl1, hk1⟩ | ⟨hl1, hk1⟩ | ⟨hl1, hk1⟩ | ⟨hl1, hk1⟩ | ⟨hl1, hk1⟩ |
        ⟨hl1, hk1⟩ | ⟨hl1, hk1⟩ | ⟨hl1, hk1⟩ | ⟨hl1, hk1⟩ | ⟨hl1, hk1⟩ | ⟨hl1, hk1⟩ |
        ⟨hl1, hk1⟩ | ⟨hl1, hk1⟩ <;> omega
    have h_unconj : ∀ (S : Subgroup (V ≃ₗ[ℝ] V)) (a b : ι),
        P.reflection a ∈ S → P.reflection a * P.reflection b * P.reflection a ∈ S →
        P.reflection b ∈ S := by
      intro S a b ha hab
      have h1 := S.mul_mem (S.mul_mem ha hab) ha
      have hsq : P.reflection a * P.reflection a = 1 := by rw [← sq, P.reflection_sq]
      have h_eq :
          P.reflection a * (P.reflection a * P.reflection b * P.reflection a) * P.reflection a =
            P.reflection b := by
        calc P.reflection a * (P.reflection a * P.reflection b * P.reflection a) * P.reflection a
            = (P.reflection a * P.reflection a) * P.reflection b * (P.reflection a * P.reflection a) := by
              simp only [mul_assoc]
          _ = P.reflection b := by rw [hsq, one_mul, mul_one]
      rwa [h_eq] at h1
    rcases h_signs with ⟨hk_pos, hl_pos⟩ | ⟨hk_neg, hl_neg⟩
    · have hij_ne : i ≠ j := fun heq => by
        have h1 : h (P.root i) = h (P.root j) := by rw [heq]
        linarith
      obtain ⟨m, hm⟩ := P.root_sub_root_mem_of_pairingIn_pos hl_pos hij_ne
      have hp_ne : p (P.root i) - p (P.root j) ≠ 0 := by
        rw [← map_sub, ← hm]
        exact hp m
      rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
      · let r := P.reflectionPerm (P.reflectionPerm j i) (P.reflectionPerm j i)
        have hr_refl : P.reflection r = P.reflection (P.reflectionPerm j i) := h_neg_refl _
        have hr_root : P.root r = -P.root (P.reflectionPerm j i) := h_neg_root _
        have hr_expr : P.root r = (l : ℝ) • P.root j - P.root i := by
          rw [hr_root, P.root_reflectionPerm, P.reflection_apply_root, ← hl_eq]
          module
        have hr_p : 0 < p (P.root r) := by
          rw [hr_expr, map_sub, map_smul, smul_eq_mul]
          have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_pos
          nlinarith
        have hr_h : h (P.root r) < 0 := by
          rw [hr_expr, map_sub, map_smul, smul_eq_mul]
          have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_pos
          nlinarith
        have hr_B : r ∈ B := ⟨hr_p, hr_h⟩
        have hr_WB : P.reflection r ∈ WB := Subgroup.subset_closure ⟨r, hr_B, rfl⟩
        rw [hr_refl, P.reflection_reflectionPerm] at hr_WB
        exact hi_not_B (h_unconj WB j i hj_WB hr_WB)
      · let r := P.reflectionPerm (P.reflectionPerm i j) (P.reflectionPerm i j)
        have hr_refl : P.reflection r = P.reflection (P.reflectionPerm i j) := h_neg_refl _
        have hr_root : P.root r = -P.root (P.reflectionPerm i j) := h_neg_root _
        have hr_expr : P.root r = (k : ℝ) • P.root i - P.root j := by
          rw [hr_root, P.root_reflectionPerm, P.reflection_apply_root, ← hk_eq]
          module
        have hr_p : 0 < p (P.root r) := by
          rw [hr_expr, map_sub, map_smul, smul_eq_mul]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          nlinarith
        have hr_h : 0 < h (P.root r) := by
          rw [hr_expr, map_sub, map_smul, smul_eq_mul]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          nlinarith
        have hr_A : r ∈ A := ⟨hr_p, hr_h⟩
        have hr_WA : P.reflection r ∈ WA := Subgroup.subset_closure ⟨r, hr_A, rfl⟩
        rw [hr_refl, P.reflection_reflectionPerm] at hr_WA
        exact hj_not_A (h_unconj WA i j hi_WA hr_WA)
    · have hij_neg : P.root i ≠ -P.root j := fun heq => by
        have hpeq := congrArg p heq
        rw [map_neg] at hpeq
        linarith
      obtain ⟨m, hm⟩ := P.root_add_root_mem_of_pairingIn_neg hl_neg hij_neg
      have hh_ne : h (P.root i) + h (P.root j) ≠ 0 := by
        rw [← map_add, ← hm]
        exact hh m
      rcases lt_or_gt_of_ne hh_ne with hh_lt | hh_gt
      · let r := P.reflectionPerm j i
        have hr_expr : P.root r = P.root i + (-l : ℝ) • P.root j := by
          rw [P.root_reflectionPerm, P.reflection_apply_root, ← hl_eq]
          module
        have hr_p : 0 < p (P.root r) := by
          rw [hr_expr, map_add, map_smul, smul_eq_mul]
          have hl1 : (1 : ℝ) ≤ (-l : ℝ) := by
            have : 1 ≤ -l := by omega
            exact_mod_cast this
          nlinarith
        have hr_h : h (P.root r) < 0 := by
          rw [hr_expr, map_add, map_smul, smul_eq_mul]
          have hl1 : (1 : ℝ) ≤ (-l : ℝ) := by
            have : 1 ≤ -l := by omega
            exact_mod_cast this
          nlinarith
        have hr_WB : P.reflection r ∈ WB := Subgroup.subset_closure ⟨r, ⟨hr_p, hr_h⟩, rfl⟩
        dsimp [r] at hr_WB
        rw [P.reflection_reflectionPerm] at hr_WB
        exact hi_not_B (h_unconj WB j i hj_WB hr_WB)
      · let r := P.reflectionPerm i j
        have hr_expr : P.root r = P.root j + (-k : ℝ) • P.root i := by
          rw [P.root_reflectionPerm, P.reflection_apply_root, ← hk_eq]
          module
        have hr_p : 0 < p (P.root r) := by
          rw [hr_expr, map_add, map_smul, smul_eq_mul]
          have hk1 : (1 : ℝ) ≤ (-k : ℝ) := by
            have : 1 ≤ -k := by omega
            exact_mod_cast this
          nlinarith
        have hr_h : 0 < h (P.root r) := by
          rw [hr_expr, map_add, map_smul, smul_eq_mul]
          have hk1 : (1 : ℝ) ≤ (-k : ℝ) := by
            have : 1 ≤ -k := by omega
            exact_mod_cast this
          nlinarith
        have hr_WA : P.reflection r ∈ WA := Subgroup.subset_closure ⟨r, ⟨hr_p, hr_h⟩, rfl⟩
        dsimp [r] at hr_WA
        rw [P.reflection_reflectionPerm] at hr_WA
        exact hj_not_A (h_unconj WA i j hi_WA hr_WA)
  let q : Submodule ℝ V := Submodule.span ℝ (P.root '' X)
  have hq_invt : ∀ k : ι, q ∈ Module.End.invtSubmodule (P.reflection k : V →ₗ[ℝ] V) := by
    intro k
    rw [Module.End.mem_invtSubmodule, Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    change (P.reflection k) (P.root i) ∈ q
    by_cases hkB : P.reflection k ∈ WB
    · have hik : P.reflectionPerm k i ∈ X := by
        intro hmem
        rw [P.reflection_reflectionPerm] at hmem
        have hi_WB : P.reflection i ∈ WB := by
          have h1 := WB.mul_mem (WB.mul_mem hkB hmem) hkB
          have hsq : P.reflection k * P.reflection k = 1 := by rw [← sq, P.reflection_sq]
          have h_eq :
              P.reflection k * (P.reflection k * P.reflection i * P.reflection k) * P.reflection k =
                P.reflection i := by
            calc P.reflection k * (P.reflection k * P.reflection i * P.reflection k) * P.reflection k
                = (P.reflection k * P.reflection k) * P.reflection i *
                    (P.reflection k * P.reflection k) := by simp only [mul_assoc]
              _ = P.reflection i := by rw [hsq, one_mul, mul_one]
          rwa [h_eq] at h1
        exact hi hi_WB
      rw [← P.root_reflectionPerm]
      exact Submodule.subset_span ⟨P.reflectionPerm k i, hik, rfl⟩
    · have hkX : k ∈ X := hkB
      rw [P.reflection_apply_root]
      exact Submodule.sub_mem q (Submodule.subset_span ⟨i, hi, rfl⟩)
        (Submodule.smul_mem q _ (Submodule.subset_span ⟨k, hkX, rfl⟩))
  have hq_ne : q ≠ ⊥ := by
    rcases hX_ne with ⟨i₀, hi₀⟩
    intro hbot
    have hmem : P.root i₀ ∈ q := Submodule.subset_span ⟨i₀, hi₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact P.ne_zero i₀ hmem
  have hq_top : q = ⊤ := RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection q hq_invt hq_ne
  rcases hY_ne with ⟨j₀, hj₀⟩
  have hj₀_mem : P.root j₀ ∈ q := by rw [hq_top]; exact Submodule.mem_top
  have h_zero_all : ∀ x ∈ q, (P.coroot' j₀) x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hx' =>
      rcases hx' with ⟨i, hi, rfl⟩
      rw [P.root_coroot'_eq_pairing]
      exact h_orth i hi j₀ hj₀
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c _ _ ha => rw [map_smul, ha, smul_zero]
  have h_zero : (P.coroot' j₀) (P.root j₀) = 0 := h_zero_all (P.root j₀) hj₀_mem
  have h_two : (P.coroot' j₀) (P.root j₀) = 2 := by
    change (P.toLinearMap (P.root j₀)) (P.coroot j₀) = 2
    exact P.root_coroot_two j₀
  linarith
