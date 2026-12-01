import OMAStatements.S_mo_254269

namespace OMA.P_mo_254269

open RootPairing

section Helpers

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

private noncomputable def s (i : ι) : P.weylGroup :=
  RootPairing.weylGroup.ofIdx P i

private lemma s_sq (i : ι) : s P i * s P i = 1 := by
  rw [mul_eq_one_iff_inv_eq]
  exact Subtype.ext (Equiv.reflection_inv P i)

private lemma s_inv (i : ι) : (s P i)⁻¹ = s P i :=
  Subtype.ext (Equiv.reflection_inv P i)

private lemma s_conj (j i : ι) : s P j * s P i * s P j = s P (P.reflectionPerm j i) := by
  apply Subtype.ext
  apply Equiv.weightHom_injective P
  ext x
  simp only [Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply]
  change Equiv.reflection P j • (Equiv.reflection P i • (Equiv.reflection P j • x)) =
    Equiv.reflection P (P.reflectionPerm j i) • x
  simp only [Equiv.reflection_smul]
  have h := LinearEquiv.congr_fun (P.reflection_reflectionPerm (i := i) (j := j)) x
  simpa [LinearEquiv.mul_apply] using h.symm

private noncomputable def prodRev (L : List ι) : P.weylGroup :=
  (L.reverse.map (s P)).prod

@[simp]
private lemma prodRev_nil : prodRev P [] = 1 := by
  simp [prodRev]

private lemma prodRev_cons (j : ι) (L : List ι) :
    prodRev P (j :: L) = prodRev P L * s P j := by
  simp [prodRev, List.reverse_cons]

private lemma prodRev_append (L₁ L₂ : List ι) :
    prodRev P (L₁ ++ L₂) = prodRev P L₂ * prodRev P L₁ := by
  simp [prodRev, List.reverse_append]

private lemma prodRev_inv (L : List ι) : (prodRev P L)⁻¹ = prodRev P L.reverse := by
  induction L with
  | nil => simp [prodRev]
  | cons j L' ih =>
    rw [prodRev_cons, mul_inv_rev, s_inv, ih, List.reverse_cons]
    calc s P j * prodRev P L'.reverse
        = prodRev P [j] * prodRev P L'.reverse := by simp [prodRev]
      _ = prodRev P (L'.reverse ++ [j]) := (prodRev_append P L'.reverse [j]).symm

private lemma prodRev_conj (L : List ι) :
    ∀ j : ι, prodRev P L * s P j * (prodRev P L)⁻¹ = s P (P.weylGroupToPerm (prodRev P L) j) := by
  induction L with
  | nil => intro j; simp [prodRev]
  | cons a L ih =>
    intro j
    rw [prodRev_cons, mul_inv_rev, s_inv]
    calc (prodRev P L * s P a) * s P j * (s P a * (prodRev P L)⁻¹)
        = prodRev P L * (s P a * s P j * s P a) * (prodRev P L)⁻¹ := by group
      _ = prodRev P L * s P (P.reflectionPerm a j) * (prodRev P L)⁻¹ := by rw [s_conj]
      _ = s P (P.weylGroupToPerm (prodRev P L) (P.reflectionPerm a j)) := ih (P.reflectionPerm a j)
      _ = s P (P.weylGroupToPerm (prodRev P L * s P a) j) := by
          rw [map_mul, Equiv.Perm.mul_apply]
          congr 2

section WithBase

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

private lemma exists_prodRev (w : P.weylGroup) :
    ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧ w = prodRev P L := by
  let S : Subgroup P.weylGroup := Subgroup.closure { s P j | j ∈ b.support }
  have hs_mem : ∀ i : ι, s P i ∈ S := by
    intro i
    refine b.induction_reflect i (p := fun k => s P k ∈ S) ?_ ?_ ?_
    · intro k hk
      have heq : s P (P.reflectionPerm k k) = s P k := by
        rw [← s_conj, s_sq, one_mul]
      rwa [heq]
    · intro k hk
      exact Subgroup.subset_closure ⟨k, hk, rfl⟩
    · intro k l hk hl
      rw [← s_conj]
      exact S.mul_mem (S.mul_mem (Subgroup.subset_closure ⟨l, hl, rfl⟩) hk)
        (Subgroup.subset_closure ⟨l, hl, rfl⟩)
  have hw_mem : w ∈ S := by
    obtain ⟨w', hw'⟩ := w
    induction hw' using weylGroup.induction with
    | mem i => exact hs_mem i
    | one => exact S.one_mem
    | mul x y hx hy ihx ihy =>
      change (⟨x, hx⟩ : P.weylGroup) * ⟨y, hy⟩ ∈ S
      exact S.mul_mem ihx ihy
  refine Subgroup.closure_induction
    (p := fun g _ => ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧ g = prodRev P L)
    ?_ ?_ ?_ ?_ hw_mem
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨[j], by simpa, by simp [prodRev]⟩
  · exact ⟨[], by simp, by simp [prodRev]⟩
  · rintro x y _ _ ⟨L₁, hL₁, rfl⟩ ⟨L₂, hL₂, rfl⟩
    refine ⟨L₂ ++ L₁, fun j hj => ?_, (prodRev_append P L₂ L₁).symm⟩
    rcases List.mem_append.mp hj with h | h
    · exact hL₂ j h
    · exact hL₁ j h
  · rintro x _ ⟨L, hL, rfl⟩
    refine ⟨L.reverse, fun j hj => hL j (List.mem_reverse.mp hj), prodRev_inv P L⟩

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private lemma pos_eq_nonneg_sum {r : ι} (hr : b.IsPos r) :
    ∃ c : ι → ℝ, (∀ k, 0 ≤ c k) ∧ P.root r = ∑ k ∈ b.support, c k • P.root k := by
  classical
  obtain ⟨f, hf₀, hf₁, hf₂⟩ := b.exists_root_eq_sum_int r
  have hf_pos : 0 < f := by
    refine hf₁.resolve_right ?_
    rw [Base.isPos_iff, b.height_eq_sum hf₂] at hr
    contrapose! hr
    exact Finset.sum_nonpos fun i _ => hr.le i
  refine ⟨fun k => if k ∈ b.support then ((f k : ℤ) : ℝ) else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact_mod_cast hf_pos.le k
    · exact le_rfl
  · rw [hf₂]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [hk, ↓reduceIte]
    exact (Int.cast_smul_eq_zsmul ℝ (f k) (P.root k)).symm

private lemma dominant_lemma (lam : M)
    (hdom : ∀ j ∈ b.support, 0 ≤ P.toLinearMap lam (P.coroot j)) :
    ∀ (n : ℕ) (w : P.weylGroup),
      (∃ L : List ι, L.length ≤ n ∧ (∀ j ∈ L, j ∈ b.support) ∧ w = prodRev P L) →
      ∃ c : ι → ℝ, (∀ k, 0 ≤ c k) ∧ lam - w • lam = ∑ k ∈ b.support, c k • P.root k := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w ⟨L, hlen, hL, hw⟩
    cases L with
    | nil =>
      rw [hw, prodRev_nil, one_smul, sub_self]
      exact ⟨fun _ => 0, fun _ => le_rfl, by simp⟩
    | cons j L' =>
      have hj : j ∈ b.support := hL j (List.mem_cons_self ..)
      have hL' : ∀ k ∈ L', k ∈ b.support := fun k hk => hL k (List.mem_cons_of_mem j hk)
      let u := prodRev P L'
      have hwu : w = u * s P j := by rw [hw, prodRev_cons]
      by_cases hpos : b.IsPos (P.weylGroupToPerm u j)
      · have hL'_len : L'.length < n := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨c₁, hc₁_nn, hc₁_eq⟩ := ih L'.length hL'_len u ⟨L', le_rfl, hL', rfl⟩
        obtain ⟨c₂, hc₂_nn, hc₂_eq⟩ := pos_eq_nonneg_sum P b hpos
        let alpha := P.toLinearMap lam (P.coroot j)
        have halpha : 0 ≤ alpha := hdom j hj
        refine ⟨fun k => c₁ k + alpha * c₂ k, fun k => ?_, ?_⟩
        · exact add_nonneg (hc₁_nn k) (mul_nonneg halpha (hc₂_nn k))
        · have hsj : s P j • lam = lam - alpha • P.root j := by
            change Equiv.reflection P j • lam = lam - alpha • P.root j
            rw [Equiv.reflection_smul, P.reflection_apply]
            rfl
          have hsub : lam - w • lam = (lam - u • lam) + alpha • (u • P.root j) := by
            rw [hwu, mul_smul, hsj, smul_sub, smul_comm]
            abel
          rw [hsub, P.weylGroup_apply_root u j, hc₁_eq, hc₂_eq, Finset.smul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [add_smul, ← smul_assoc]
          rfl
      · let p : ℕ → Prop := fun t => b.IsPos (P.weylGroupToPerm (prodRev P (L'.take t)) j)
        have hp0 : p 0 := by
          change b.IsPos (P.weylGroupToPerm (prodRev P []) j)
          rw [prodRev_nil, map_one, Equiv.Perm.one_apply]
          exact Base.isPos_of_mem_support hj
        have hpend : ¬ p L'.length := by
          change ¬ b.IsPos (P.weylGroupToPerm (prodRev P (L'.take L'.length)) j)
          rwa [List.take_length]
        let t₀ := Nat.find (⟨L'.length, hpend⟩ : ∃ m, ¬ p m)
        have ht₀_not : ¬ p t₀ := Nat.find_spec (⟨L'.length, hpend⟩ : ∃ m, ¬ p m)
        have ht₀_le : t₀ ≤ L'.length := Nat.find_min' _ hpend
        have ht₀_ne : t₀ ≠ 0 := by
          intro h0
          rw [h0] at ht₀_not
          exact ht₀_not hp0
        obtain ⟨t, ht_eq⟩ := Nat.exists_eq_succ_of_ne_zero ht₀_ne
        have ht_lt : t < L'.length := by omega
        have hpt : p t := by
          by_contra hcon
          have : t₀ ≤ t := Nat.find_min' _ hcon
          omega
        have hpt1 : ¬ p (t + 1) := by
          change ¬ p t.succ
          rw [← ht_eq]
          exact ht₀_not
        let a := L'[t]
        have ha : a ∈ b.support := hL' a (List.getElem_mem ht_lt)
        let M_mid := prodRev P (L'.take t)
        have hsplit : L' = L'.take t ++ a :: L'.drop (t + 1) := by
          have h1 := List.take_append_drop t L'
          have h2 : L'.drop t = a :: L'.drop (t + 1) := List.drop_eq_getElem_cons ht_lt
          rw [← h2]
          exact h1.symm
        have htake_succ : L'.take (t + 1) = L'.take t ++ [a] := by
          refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
          · simp [ht_lt.le, Nat.succ_le_of_lt ht_lt]
          · have hlen1 : (L'.take t).length = t := List.length_take_of_le ht_lt.le
            have hkt : k < t + 1 := by simpa [Nat.succ_le_of_lt ht_lt] using hk1
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkt) with hk | rfl
            · rw [List.getElem_take, List.getElem_append_left (by omega), List.getElem_take]
            · rw [List.getElem_take, List.getElem_append_right (by omega)]
              simp [hlen1, a]
        have hperm_succ : P.weylGroupToPerm (prodRev P (L'.take (t + 1))) j =
            P.reflectionPerm a (P.weylGroupToPerm M_mid j) := by
          rw [htake_succ, prodRev_append, map_mul, Equiv.Perm.mul_apply]
          congr 1
        have heq_a : P.weylGroupToPerm M_mid j = a := by
          by_contra hne
          have h1 := hpt.reflectionPerm ha hne
          change b.IsPos (P.reflectionPerm a (P.weylGroupToPerm M_mid j)) at h1
          rw [← hperm_succ] at h1
          exact hpt1 h1
        have hconj_eq : s P a * M_mid * s P j = M_mid := by
          have h1 := prodRev_conj P (L'.take t) j
          change M_mid * s P j * M_mid⁻¹ = s P (P.weylGroupToPerm M_mid j) at h1
          rw [heq_a] at h1
          calc s P a * M_mid * s P j
              = (M_mid * s P j * M_mid⁻¹) * M_mid * s P j := by rw [← h1]
            _ = M_mid * (s P j * (M_mid⁻¹ * M_mid) * s P j) := by group
            _ = M_mid := by rw [inv_mul_cancel, mul_one, s_sq, mul_one]
        let L_short := L'.take t ++ L'.drop (t + 1)
        have hw_short : w = prodRev P L_short := by
          calc w = prodRev P L' * s P j := hwu
            _ = prodRev P (L'.take t ++ a :: L'.drop (t + 1)) * s P j := by rw [← hsplit]
            _ = prodRev P (a :: L'.drop (t + 1)) * M_mid * s P j := by rw [prodRev_append]
            _ = prodRev P (L'.drop (t + 1)) * s P a * M_mid * s P j := by
                rw [prodRev_cons, mul_assoc]
            _ = prodRev P (L'.drop (t + 1)) * (s P a * M_mid * s P j) := by group
            _ = prodRev P (L'.drop (t + 1)) * M_mid := by rw [hconj_eq]
            _ = prodRev P L_short := (prodRev_append P (L'.take t) (L'.drop (t + 1))).symm
        have hL_short : ∀ k ∈ L_short, k ∈ b.support := by
          intro k hk
          rcases List.mem_append.mp hk with hk1 | hk2
          · exact hL' k (List.mem_of_mem_take hk1)
          · exact hL' k (List.mem_of_mem_drop hk2)
        have hlen_short : L_short.length < n := by
          have h1 : L_short.length = (L'.take t).length + (L'.drop (t + 1)).length :=
            List.length_append
          have h2 : (L'.take t).length = t := List.length_take_of_le (le_of_lt ht_lt)
          have h3 : (L'.drop (t + 1)).length = L'.length - (t + 1) := List.length_drop
          simp only [List.length_cons] at hlen
          omega
        exact ih L_short.length hlen_short w ⟨L_short, le_rfl, hL_short, hw_short⟩

end WithBase

end Helpers

theorem main_proof :
    ∀ {ι M N : Type*} [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
      (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
      (b : P.Base) (i : ι) (ϖ : M),
      i ∈ b.support →
      P.toLinearMap ϖ (P.coroot i) = 1 →
      (∀ j ∈ b.support, j ≠ i → P.toLinearMap ϖ (P.coroot j) = 0) →
      ∀ w : P.weylGroup,
        ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ ϖ - w • ϖ = ∑ j ∈ b.support, c j • P.root j := by
  intro ι M N _ _ _ _ _ P _ _ _ b i ϖ _ h1 h0 w
  have hdom : ∀ j ∈ b.support, 0 ≤ P.toLinearMap ϖ (P.coroot j) := by
    intro j hj
    by_cases hij : j = i
    · rw [hij, h1]
      exact zero_le_one
    · rw [h0 j hj hij]
  obtain ⟨L, hL, hw⟩ := exists_prodRev P b w
  exact dominant_lemma P b ϖ hdom L.length w ⟨L, le_rfl, hL, hw⟩

end OMA.P_mo_254269

theorem OMA.solution : type_of% @OMA.S_mo_254269.main :=
  OMA.P_mo_254269.main_proof
