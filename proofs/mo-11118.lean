import OMAStatements.S_mo_11118
import Mathlib

namespace OMA.Mo11118

open Finset

private lemma sum_pow_powerset {α : Type*} [DecidableEq α] (S : Finset α) (t : ℝ) :
    ∑ E ∈ S.powerset, t ^ E.card = (1 + t) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint S.powerset (S.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro E hE₁ hE₂
      rcases Finset.mem_image.mp hE₂ with ⟨E', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hE₁ (Finset.mem_insert_self a E'))
    have hinj : ∀ E₁ ∈ S.powerset, ∀ E₂ ∈ S.powerset, insert a E₁ = insert a E₂ → E₁ = E₂ := by
      intro E₁ hE₁ E₂ hE₂ heq
      have h1 : a ∉ E₁ := fun h => ha (Finset.mem_powerset.mp hE₁ h)
      have h2 : a ∉ E₂ := fun h => ha (Finset.mem_powerset.mp hE₂ h)
      exact (Finset.erase_insert h1).symm.trans (by rw [heq, Finset.erase_insert h2])
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, ih]
    have hsum_ins : ∑ E ∈ S.powerset, t ^ (insert a E).card = t * ∑ E ∈ S.powerset, t ^ E.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun E hE => ?_
      have h1 : a ∉ E := fun h => ha (Finset.mem_powerset.mp hE h)
      rw [Finset.card_insert_of_notMem h1, pow_succ']
    rw [hsum_ins, ih, Finset.card_insert_of_notMem ha]
    ring

private def goodSubsets {α : Type*} [DecidableEq α] (A : Finset α) (L : List (Finset α)) :
    Finset (Finset α) :=
  A.powerset.filter (fun E => ∀ T ∈ L, ¬ T ⊆ E)

private lemma mem_goodSubsets {α : Type*} [DecidableEq α] {A : Finset α}
    {L : List (Finset α)} {E : Finset α} :
    E ∈ goodSubsets A L ↔ E ⊆ A ∧ ∀ T ∈ L, ¬ T ⊆ E := by
  rw [goodSubsets, Finset.mem_filter, Finset.mem_powerset]

private lemma sum_goodSubsets {α : Type*} [DecidableEq α] (t : ℝ) :
    ∀ (L : List (Finset α)) (A : Finset α),
      (∀ T ∈ L, T ⊆ A ∧ T.card = 3) → L.Pairwise Disjoint →
      ∑ E ∈ goodSubsets A L, t ^ E.card =
        (1 + t) ^ (A.card - 3 * L.length) * ((1 + t) ^ 3 - t ^ 3) ^ L.length
  | [], A, _, _ => by
    simp [goodSubsets, sum_pow_powerset]
  | T :: L, A, hsub, hdisj => by
    have hT_sub : T ⊆ A := (hsub T (List.mem_cons_self)).1
    have hT_card : T.card = 3 := (hsub T (List.mem_cons_self)).2
    have hT_disj : ∀ T' ∈ L, Disjoint T T' := (List.pairwise_cons.mp hdisj).1
    have hL_disj : L.Pairwise Disjoint := (List.pairwise_cons.mp hdisj).2
    let A' := A \ T
    have hL_sub' : ∀ T' ∈ L, T' ⊆ A' ∧ T'.card = 3 := by
      intro T' hT'
      have h1 := hsub T' (List.mem_cons_of_mem T hT')
      refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨h1.1 hx, ?_⟩, h1.2⟩
      exact Finset.disjoint_right.mp (hT_disj T' hT') hx
    have ih := sum_goodSubsets t L A' hL_sub' hL_disj
    have hA'_card : A'.card = A.card - 3 := by
      rw [Finset.card_sdiff_of_subset hT_sub, hT_card]
    have hdisj_AT : Disjoint A' T := Finset.sdiff_disjoint
    have h_eq : ∑ E ∈ goodSubsets A (T :: L), t ^ E.card =
        ∑ p ∈ (goodSubsets A' L) ×ˢ (T.powerset.erase T), t ^ (p.1 ∪ p.2).card := by
      refine (Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_).symm
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [goodSubsets, Finset.mem_filter, Finset.mem_powerset] at hp1 ⊢
        rcases Finset.mem_erase.mp hp2 with ⟨hp2_ne, hp2_mem⟩
        have hp2_sub : p.2 ⊆ T := Finset.mem_powerset.mp hp2_mem
        refine ⟨Finset.union_subset (hp1.1.trans Finset.sdiff_subset) (hp2_sub.trans hT_sub), ?_⟩
        intro T' hT'
        rcases List.mem_cons.mp hT' with rfl | hT'L
        · intro hT_in
          apply hp2_ne
          refine Finset.Subset.antisymm hp2_sub fun x hx => ?_
          rcases Finset.mem_union.mp (hT_in hx) with hx1 | hx2
          · exact absurd hx (Finset.mem_sdiff.mp (hp1.1 hx1)).2
          · exact hx2
        · intro hT'_in
          apply hp1.2 T' hT'L
          intro x hx
          rcases Finset.mem_union.mp (hT'_in hx) with hx1 | hx2
          · exact hx1
          · exact absurd (hp2_sub hx2) (Finset.disjoint_right.mp (hT_disj T' hT'L) hx)
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨hp11, hp12⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hp21, hp22⟩
        have h11 : p₁.1 ⊆ A' := Finset.mem_powerset.mp (Finset.mem_filter.mp hp11).1
        have h12 : p₁.2 ⊆ T := Finset.mem_powerset.mp (Finset.mem_erase.mp hp12).2
        have h21 : p₂.1 ⊆ A' := Finset.mem_powerset.mp (Finset.mem_filter.mp hp21).1
        have h22 : p₂.2 ⊆ T := Finset.mem_powerset.mp (Finset.mem_erase.mp hp22).2
        ext1
        · ext x
          have hx := Finset.ext_iff.mp heq x
          simp only [Finset.mem_union] at hx
          constructor <;> intro h
          · rcases hx.mp (Or.inl h) with h' | h'
            · exact h'
            · exact absurd (h22 h') (Finset.disjoint_left.mp hdisj_AT (h11 h))
          · rcases hx.mpr (Or.inl h) with h' | h'
            · exact h'
            · exact absurd (h12 h') (Finset.disjoint_left.mp hdisj_AT (h21 h))
        · ext x
          have hx := Finset.ext_iff.mp heq x
          simp only [Finset.mem_union] at hx
          constructor <;> intro h
          · rcases hx.mp (Or.inr h) with h' | h'
            · exact absurd (h12 h) (Finset.disjoint_left.mp hdisj_AT (h21 h'))
            · exact h'
          · rcases hx.mpr (Or.inr h) with h' | h'
            · exact absurd (h22 h) (Finset.disjoint_left.mp hdisj_AT (h11 h'))
            · exact h'
      · intro E hE
        rw [goodSubsets, Finset.mem_filter, Finset.mem_powerset] at hE
        refine ⟨(E ∩ A', E ∩ T), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [goodSubsets, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.inter_subset_right, fun T' hT'L hsub' =>
            hE.2 T' (List.mem_cons_of_mem T hT'L) (hsub'.trans Finset.inter_subset_left)⟩
        · rw [Finset.mem_erase, Finset.mem_powerset]
          refine ⟨fun hEq => hE.2 T (List.mem_cons_self) ?_, Finset.inter_subset_right⟩
          rw [← hEq]
          exact Finset.inter_subset_left
        · ext x
          simp only [Finset.mem_union, Finset.mem_inter, A', Finset.mem_sdiff]
          constructor
          · rintro (⟨hxE, _⟩ | ⟨hxE, _⟩) <;> exact hxE
          · intro hxE
            by_cases hxT : x ∈ T
            · exact Or.inr ⟨hxE, hxT⟩
            · exact Or.inl ⟨hxE, hE.1 hxE, hxT⟩
      · intro p _
        rfl
    rw [h_eq]
    have hprod : ∑ p ∈ (goodSubsets A' L) ×ˢ (T.powerset.erase T), t ^ (p.1 ∪ p.2).card =
        (∑ E₁ ∈ goodSubsets A' L, t ^ E₁.card) * ∑ E₂ ∈ T.powerset.erase T, t ^ E₂.card := by
      have hcard : ∀ p ∈ (goodSubsets A' L) ×ˢ (T.powerset.erase T),
          t ^ (p.1 ∪ p.2).card = t ^ p.1.card * t ^ p.2.card := by
        intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have h1 : p.1 ⊆ A' := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1).1
        have h2 : p.2 ⊆ T := Finset.mem_powerset.mp (Finset.mem_erase.mp hp2).2
        have hdisj_p : Disjoint p.1 p.2 :=
          Finset.disjoint_of_subset_left h1 (Finset.disjoint_of_subset_right h2 hdisj_AT)
        rw [Finset.card_union_of_disjoint hdisj_p, pow_add]
      rw [Finset.sum_congr rfl hcard, Finset.sum_product]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    have hT_sum : ∑ E₂ ∈ T.powerset.erase T, t ^ E₂.card = (1 + t) ^ 3 - t ^ 3 := by
      have hmem : T ∈ T.powerset := Finset.mem_powerset.mpr Subset.rfl
      have hadd := Finset.add_sum_erase T.powerset (fun E₂ => t ^ E₂.card) hmem
      rw [sum_pow_powerset, hT_card] at hadd
      linarith
    rw [hprod, ih, hT_sum, hA'_card, Nat.sub_sub, List.length_cons]
    have h3L : 3 + 3 * L.length = 3 * (L.length + 1) := by ring
    rw [h3L]
    ring

private lemma binom_lower_bound (N M : ℕ) (hM0 : 0 < M) (hMN : M < N) :
    1 ≤ ((N : ℝ) + 1) * (N.choose M : ℝ) * ((M : ℝ) / N) ^ M * (1 - (M : ℝ) / N) ^ (N - M) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (hM0.trans hMN)
  let p : ℝ := (M : ℝ) / N
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have h1mp_eq : 1 - p = ((N - M : ℕ) : ℝ) / N := by
    dsimp [p]
    rw [Nat.cast_sub hMN.le]
    field_simp
  have h1mp_pos : 0 < 1 - p := by
    rw [h1mp_eq]
    have : 0 < N - M := by omega
    positivity
  let a : ℕ → ℝ := fun k => (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
  have hstep : ∀ k : ℕ, k < N →
      ((k + 1 : ℝ) * ((N - M : ℕ) : ℝ)) * a (k + 1) = ((N - k : ℕ) : ℝ) * (M : ℝ) * a k := by
    intro k hk
    have hch : (N.choose (k + 1) : ℝ) * (k + 1 : ℝ) = (N.choose k : ℝ) * ((N - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N k
    have hN_sub : N - k = (N - (k + 1)) + 1 := by omega
    have hMp : ((N - M : ℕ) : ℝ) * p = (M : ℝ) * (1 - p) := by
      rw [h1mp_eq]
      dsimp [p]
      ring
    dsimp [a]
    calc ((k + 1 : ℝ) * ((N - M : ℕ) : ℝ)) *
          ((N.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (N - (k + 1)))
        = ((N.choose (k + 1) : ℝ) * (k + 1 : ℝ)) * (((N - M : ℕ) : ℝ) * p) * p ^ k *
            (1 - p) ^ (N - (k + 1)) := by rw [pow_succ]; ring
      _ = ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ)) * ((M : ℝ) * (1 - p)) * p ^ k *
            (1 - p) ^ (N - (k + 1)) := by rw [hch, hMp]
      _ = ((N - k : ℕ) : ℝ) * (M : ℝ) *
            ((N.choose k : ℝ) * p ^ k * ((1 - p) ^ (N - (k + 1)) * (1 - p))) := by ring
      _ = ((N - k : ℕ) : ℝ) * (M : ℝ) *
            ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) := by
            rw [← pow_succ, ← hN_sub]
  have hle_left : ∀ k : ℕ, k ≤ M → a k ≤ a M := by
    intro k hk
    have hinc : ∀ j : ℕ, j < M → a j ≤ a (j + 1) := by
      intro j hj
      have hjN : j < N := hj.trans hMN
      have hden : 0 < (j + 1 : ℝ) * ((N - M : ℕ) : ℝ) := by
        have : 0 < N - M := by omega
        positivity
      have hineq : (j + 1) * (N - M) ≤ (N - j) * M := by
        have h1 : j + 1 ≤ M := hj
        have h2 : N - M ≤ N - j := by omega
        nlinarith
      have hineqR : ((j + 1 : ℝ) * ((N - M : ℕ) : ℝ)) ≤ ((N - j : ℕ) : ℝ) * (M : ℝ) := by
        exact_mod_cast hineq
      have ha_nn : 0 ≤ a j := by dsimp [a]; positivity
      have hmul : ((j + 1 : ℝ) * ((N - M : ℕ) : ℝ)) * a j ≤
          ((j + 1 : ℝ) * ((N - M : ℕ) : ℝ)) * a (j + 1) := by
        rw [hstep j hjN]
        exact mul_le_mul_of_nonneg_right hineqR ha_nn
      exact le_of_mul_le_mul_left hmul hden
    have hle_diff : ∀ d : ℕ, k + d ≤ M → a k ≤ a (k + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (hinc (k + d) (by omega))
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
    simpa [← ht] using hle_diff t (by omega)
  have hle_right : ∀ k : ℕ, M ≤ k → k ≤ N → a k ≤ a M := by
    intro k hk1 hk2
    have hdec : ∀ j : ℕ, M ≤ j → j < N → a (j + 1) ≤ a j := by
      intro j hj1 hj2
      have hden : 0 < (j + 1 : ℝ) * ((N - M : ℕ) : ℝ) := by
        have : 0 < N - M := by omega
        positivity
      have hineq : (N - j) * M ≤ (j + 1) * (N - M) := by
        have h1 : M ≤ j + 1 := by omega
        have h2 : N - j ≤ N - M := by omega
        nlinarith
      have hineqR : ((N - j : ℕ) : ℝ) * (M : ℝ) ≤ ((j + 1 : ℝ) * ((N - M : ℕ) : ℝ)) := by
        exact_mod_cast hineq
      have ha_nn : 0 ≤ a j := by dsimp [a]; positivity
      have hmul : ((j + 1 : ℝ) * ((N - M : ℕ) : ℝ)) * a (j + 1) ≤
          ((j + 1 : ℝ) * ((N - M : ℕ) : ℝ)) * a j := by
        rw [hstep j hj2]
        exact mul_le_mul_of_nonneg_right hineqR ha_nn
      exact le_of_mul_le_mul_left hmul hden
    have hge_diff : ∀ d : ℕ, M + d ≤ N → a (M + d) ≤ a M := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact (hdec (M + d) (by omega) (by omega)).trans (ih (by omega))
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk1
    simpa [← ht] using hge_diff t (by omega)
  have hmax : ∀ k ∈ Finset.range (N + 1), a k ≤ a M := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hkm : k ≤ M
    · exact hle_left k hkm
    · exact hle_right k (le_of_not_ge hkm) (by omega)
  have hsum : (1 : ℝ) = ∑ k ∈ Finset.range (N + 1), a k := by
    have hp1 : (p + (1 - p)) ^ N = 1 := by simp
    rw [← hp1, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [a]; ring
  calc (1 : ℝ) = ∑ k ∈ Finset.range (N + 1), a k := hsum
    _ ≤ ∑ _ ∈ Finset.range (N + 1), a M := Finset.sum_le_sum hmax
    _ = ((N : ℝ) + 1) * (N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [a]; push_cast; ring

private lemma choose_lower_bound (m : ℕ) :
    ∀ r : ℕ, 2 * r ≤ m → m ^ r ≤ 2 ^ r * r.factorial * m.choose r
  | 0, _ => by simp
  | r + 1, hm => by
    have ih := choose_lower_bound m r (by omega)
    have hmr : m ≤ 2 * (m - r) := by omega
    have hdesc : r.factorial * m.choose r * (m - r) = (r + 1).factorial * m.choose (r + 1) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose, mul_comm _ (m - r), ← Nat.descFactorial_succ,
        Nat.descFactorial_eq_factorial_mul_choose]
    calc m ^ (r + 1) = m ^ r * m := pow_succ m r
      _ ≤ (2 ^ r * r.factorial * m.choose r) * (2 * (m - r)) := Nat.mul_le_mul ih hmr
      _ = 2 ^ (r + 1) * (r.factorial * m.choose r * (m - r)) := by rw [pow_succ]; ring
      _ = 2 ^ (r + 1) * (r + 1).factorial * m.choose (r + 1) := by rw [hdesc]; ring

private def triangle (n i : ℕ) (hi : 3 * i + 2 < n) : Finset (Sym2 (Fin n)) :=
  { s(⟨3 * i, by omega⟩, ⟨3 * i + 1, by omega⟩),
    s(⟨3 * i + 1, by omega⟩, ⟨3 * i + 2, by omega⟩),
    s(⟨3 * i, by omega⟩, ⟨3 * i + 2, by omega⟩) }

private lemma triangle_props (n i : ℕ) (hi : 3 * i + 2 < n) :
    triangle n i hi ⊆ (Finset.univ : Finset (Sym2 (Fin n))).filter (fun e => ¬ e.IsDiag) ∧
      (triangle n i hi).card = 3 := by
  have h12 : s((⟨3 * i, by omega⟩ : Fin n), ⟨3 * i + 1, by omega⟩) ≠
      s(⟨3 * i + 1, by omega⟩, ⟨3 * i + 2, by omega⟩) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Fin.ext_iff] at h1 h2 <;> omega
  have h13 : s((⟨3 * i, by omega⟩ : Fin n), ⟨3 * i + 1, by omega⟩) ≠
      s(⟨3 * i, by omega⟩, ⟨3 * i + 2, by omega⟩) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Fin.ext_iff] at h1 h2 <;> omega
  have h23 : s((⟨3 * i + 1, by omega⟩ : Fin n), ⟨3 * i + 2, by omega⟩) ≠
      s(⟨3 * i, by omega⟩, ⟨3 * i + 2, by omega⟩) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Fin.ext_iff] at h1 h2 <;> omega
  constructor
  · intro e he
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
      simp only [Sym2.mk_isDiag_iff, Fin.ext_iff] <;> omega
  · simp only [triangle, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
      Finset.mem_singleton, h12, h13, h23, or_self, not_false_eq_true]

private lemma triangle_disjoint (n i j : ℕ) (hi : 3 * i + 2 < n) (hj : 3 * j + 2 < n)
    (hne : i ≠ j) : Disjoint (triangle n i hi) (triangle n j hj) := by
  rw [Finset.disjoint_left]
  intro e hei hej
  simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at hei hej
  rcases hei with rfl | rfl | rfl <;> rcases hej with h | h | h <;>
    rw [Sym2.eq_iff] at h <;>
    (rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Fin.ext_iff] at h1 h2 <;> omega)

private lemma hasClique_of_triangle_sub {n : ℕ} {E : Finset (Sym2 (Fin n))} {i : ℕ}
    {hi : 3 * i + 2 < n} (hsub : triangle n i hi ⊆ E) :
    OMA.S_mo_11118.HasClique 3 E := by
  let a : Fin n := ⟨3 * i, by omega⟩
  let b : Fin n := ⟨3 * i + 1, by omega⟩
  let c : Fin n := ⟨3 * i + 2, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  refine ⟨{a, b, c}, ?_, ?_⟩
  · simp [Finset.card_insert_of_notMem, hab, hac, hbc]
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact hsub (by simp [triangle, a, b])
    · exact hsub (by simp [triangle, a, c])
    · rw [Sym2.eq_swap]; exact hsub (by simp [triangle, a, b])
    · exact absurd rfl huv
    · exact hsub (by simp [triangle, b, c])
    · rw [Sym2.eq_swap]; exact hsub (by simp [triangle, a, c])
    · rw [Sym2.eq_swap]; exact hsub (by simp [triangle, b, c])
    · exact absurd rfl huv

end OMA.Mo11118

private lemma cliqueProb_tail_upper (s : ℕ) (hs10 : 10 ≤ s) :
    1 - OMA.S_mo_11118.cliqueProb (s ^ 8) 3 (s ^ 15) ≤
      ((((s ^ 8).choose 2 : ℕ) : ℝ) + 1) *
        (1 - (((s ^ 15 : ℕ) : ℝ) / (((s ^ 8).choose 2 : ℕ) : ℝ)) ^ 3) ^ (s ^ 8 / 3) := by
  classical
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n = s ^ 8 := ⟨_, rfl⟩
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = s ^ 15 := ⟨_, rfl⟩
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = n.choose 2 := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = n / 3 := ⟨_, rfl⟩
  rw [← hn_eq, ← hM_eq, ← hN_def, ← hm_def]
  let E_all : Finset (Sym2 (Fin n)) :=
    (Finset.univ : Finset (Sym2 (Fin n))).filter (fun e => ¬ e.IsDiag)
  have hE_all_card : E_all.card = N := by
    rw [hN_def, ← Fintype.card_of_subtype E_all (p := fun e : Sym2 (Fin n) => ¬ e.IsDiag)
      (fun _ => by simp [E_all])]
    simpa [Fintype.card_fin] using Sym2.card_subtype_not_diag (α := Fin n)
  have hN_eq : N = n * (n - 1) / 2 := hN_def ▸ Nat.choose_two_right n
  have hn_ge100 : 100 ≤ n := by
    have h1 : 10 ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hs10 2
    have h2 : s ^ 2 ≤ s ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hn2_eq : s ^ 16 = n * n := by rw [hn_eq]; ring
  have hs16_eq : s ^ 16 = s * M := by rw [hM_eq]; ring
  have hN_le : N ≤ s ^ 16 / 2 := by
    rw [hN_eq]
    have hn2 : n * (n - 1) ≤ s ^ 16 := by
      rw [hn2_eq]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    exact Nat.div_le_div_right hn2
  have hN_ge : s ^ 16 / 4 ≤ N := by
    rw [hN_eq]
    have h1 : s ^ 16 ≤ 2 * (n * (n - 1)) := by
      rw [hn2_eq]
      have hsub : n ≤ 2 * (n - 1) := by omega
      calc n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n hsub
        _ = 2 * (n * (n - 1)) := by ring
    omega
  have hM_lt_N : 2 * M ≤ N := by
    have hM16 : 2 * M ≤ s ^ 16 / 4 := by
      rw [hs16_eq]
      have h2 : 8 * M ≤ s * M := Nat.mul_le_mul_right M (by omega : 8 ≤ s)
      omega
    omega
  have hM0 : 0 < M := by rw [hM_eq]; positivity
  have hMN : M < N := by omega
  have hN0_pos : 0 < N := by omega
  have hU_M_card : (OMA.S_mo_11118.graphsWithEdges n M).card = N.choose M := by
    rw [OMA.S_mo_11118.graphsWithEdges, Finset.card_powersetCard, hE_all_card]
  let bad : Finset (Finset (Sym2 (Fin n))) :=
    (OMA.S_mo_11118.graphsWithEdges n M).filter (fun E => ¬ OMA.S_mo_11118.HasClique 3 E)
  have h1m_eq : 1 - OMA.S_mo_11118.cliqueProb n 3 M = (bad.card : ℝ) / (N.choose M : ℝ) := by
    rw [OMA.S_mo_11118.cliqueProb, hU_M_card]
    have hch : (0 : ℝ) < N.choose M := by exact_mod_cast Nat.choose_pos hMN.le
    rw [one_sub_div hch.ne']
    have hsplit := Finset.card_filter_add_card_filter_not (OMA.S_mo_11118.HasClique 3)
      (s := OMA.S_mo_11118.graphsWithEdges n M)
    rw [hU_M_card] at hsplit
    have hcast : (bad.card : ℝ) +
        ((OMA.S_mo_11118.graphsWithEdges n M).filter (OMA.S_mo_11118.HasClique 3)).card =
        N.choose M := by
      exact_mod_cast (Nat.add_comm _ _ ▸ hsplit)
    rw [show (N.choose M : ℝ) -
        ((OMA.S_mo_11118.graphsWithEdges n M).filter (OMA.S_mo_11118.HasClique 3)).card =
        bad.card by linarith]
  have hm_le : 3 * m ≤ n := by rw [hm_def]; exact Nat.mul_div_le n 3
  let L : List (Finset (Sym2 (Fin n))) :=
    (List.finRange m).map (fun i => OMA.Mo11118.triangle n i.1 (by have := i.isLt; omega))
  have hL_len : L.length = m := by simp [L]
  have hL_sub : ∀ T ∈ L, T ⊆ E_all ∧ T.card = 3 := by
    intro T hT
    rcases List.mem_map.mp hT with ⟨i, _, rfl⟩
    exact OMA.Mo11118.triangle_props n i.1 (by have := i.isLt; omega)
  have hL_disj : L.Pairwise Disjoint := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange m).imp ?_
    intro a b hne
    have ha : 3 * a.1 + 2 < n := by have h := a.isLt; omega
    have hb : 3 * b.1 + 2 < n := by have h := b.isLt; omega
    exact OMA.Mo11118.triangle_disjoint n a.1 b.1 ha hb (Fin.val_ne_of_ne hne)
  have hbad_sub : bad ⊆ OMA.Mo11118.goodSubsets E_all L := by
    intro E hE
    rw [OMA.Mo11118.mem_goodSubsets]
    have hE' := Finset.mem_filter.mp hE
    have hE1 := hE'.1
    rw [OMA.S_mo_11118.graphsWithEdges, Finset.mem_powersetCard] at hE1
    have hE_sub : E ⊆ E_all := by
      intro e he
      have := hE1.1 he
      rw [Finset.mem_filter] at this ⊢
      exact this
    refine ⟨hE_sub, fun T hT hTE => ?_⟩
    rcases List.mem_map.mp hT with ⟨i, _, rfl⟩
    exact hE'.2 (OMA.Mo11118.hasClique_of_triangle_sub hTE)
  let t : ℝ := (M : ℝ) / ((N - M : ℕ) : ℝ)
  have ht_pos : 0 < t := by
    have : 0 < N - M := by omega
    positivity
  have hsum_bad : (bad.card : ℝ) * t ^ M ≤
      (1 + t) ^ (N - 3 * m) * ((1 + t) ^ 3 - t ^ 3) ^ m := by
    calc (bad.card : ℝ) * t ^ M
        = ∑ _ ∈ bad, t ^ M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ E ∈ bad, t ^ E.card := by
          refine Finset.sum_congr rfl fun E hE => ?_
          have hcardE : E.card = M := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).2
          rw [hcardE]
      _ ≤ ∑ E ∈ OMA.Mo11118.goodSubsets E_all L, t ^ E.card := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun _ _ _ => by positivity)
      _ = (1 + t) ^ (E_all.card - 3 * L.length) * ((1 + t) ^ 3 - t ^ 3) ^ L.length :=
          OMA.Mo11118.sum_goodSubsets t L E_all hL_sub hL_disj
      _ = (1 + t) ^ (N - 3 * m) * ((1 + t) ^ 3 - t ^ 3) ^ m := by rw [hE_all_card, hL_len]
  let p : ℝ := (M : ℝ) / (N : ℝ)
  have hp_pos : 0 < p := by positivity
  have hp_le1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (by positivity)]
    exact_mod_cast hMN.le
  have h1pt_eq : 1 + t = (N : ℝ) / ((N - M : ℕ) : ℝ) := by
    have hNM : ((N - M : ℕ) : ℝ) ≠ 0 := by
      have : 0 < N - M := by omega
      positivity
    dsimp [t]
    conv_lhs => lhs; rw [← div_self hNM]
    rw [← add_div, ← Nat.cast_add, Nat.sub_add_cancel hMN.le]
  have hfac_eq : (1 + t) ^ 3 - t ^ 3 = (1 + t) ^ 3 * (1 - p ^ 3) := by
    have hNM : ((N - M : ℕ) : ℝ) ≠ 0 := by
      have : 0 < N - M := by omega
      positivity
    have hN0 : (N : ℝ) ≠ 0 := by
      have : 0 < N := by omega
      positivity
    have htp : t / (1 + t) = p := by
      rw [h1pt_eq]
      dsimp [t, p]
      field_simp
    rw [← htp]
    have h1pt0 : 1 + t ≠ 0 := by positivity
    field_simp
  have hprod_eq : (1 + t) ^ (N - 3 * m) * ((1 + t) ^ 3 - t ^ 3) ^ m =
      (1 + t) ^ N * (1 - p ^ 3) ^ m := by
    rw [hfac_eq, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
    have h3mN : 3 * m ≤ N := by
      have h1 : n ≤ N := by
        rw [hN_eq]
        have h2n : 2 * n ≤ n * (n - 1) := by
          calc 2 * n = n * 2 := mul_comm _ _
            _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
        omega
      omega
    rw [Nat.sub_add_cancel h3mN]
  have hbin := OMA.Mo11118.binom_lower_bound N M hM0 hMN
  have hinv_eq : (1 + t) ^ N * t ^ (-(M : ℤ)) =
      (((M : ℝ) / N) ^ M * (1 - (M : ℝ) / N) ^ (N - M))⁻¹ := by
    have hNM : ((N - M : ℕ) : ℝ) ≠ 0 := by
      have : 0 < N - M := by omega
      positivity
    have hN0 : (N : ℝ) ≠ 0 := by
      have : 0 < N := by omega
      positivity
    have hM0R : (M : ℝ) ≠ 0 := by positivity
    have h1mp : 1 - (M : ℝ) / N = ((N - M : ℕ) : ℝ) / N := by
      rw [Nat.cast_sub hMN.le]; field_simp
    rw [h1pt_eq, h1mp, zpow_neg, zpow_natCast]
    have hN_split : N = M + (N - M) := (Nat.add_sub_cancel' hMN.le).symm
    have hdiv : ((N : ℝ) / ((N - M : ℕ) : ℝ)) ^ N =
        ((N : ℝ) / ((N - M : ℕ) : ℝ)) ^ M * ((N : ℝ) / ((N - M : ℕ) : ℝ)) ^ (N - M) := by
      rw [← pow_add, ← hN_split]
    rw [hdiv]
    dsimp [t]
    simp only [div_pow]
    field_simp
  have hbad_div : (bad.card : ℝ) / (N.choose M : ℝ) ≤ ((N : ℝ) + 1) * (1 - p ^ 3) ^ m := by
    have ht_pow : 0 < t ^ M := pow_pos ht_pos M
    have h1 : (bad.card : ℝ) ≤ (1 + t) ^ N * t ^ (-(M : ℤ)) * (1 - p ^ 3) ^ m := by
      rw [zpow_neg, zpow_natCast, mul_assoc, mul_comm (t ^ M)⁻¹, ← mul_assoc]
      calc (bad.card : ℝ) = ((bad.card : ℝ) * t ^ M) / t ^ M := by
              rw [mul_div_cancel_right₀ _ ht_pow.ne']
        _ ≤ ((1 + t) ^ (N - 3 * m) * ((1 + t) ^ 3 - t ^ 3) ^ m) / t ^ M :=
              div_le_div_of_nonneg_right hsum_bad ht_pow.le
        _ = ((1 + t) ^ N * (1 - p ^ 3) ^ m) / t ^ M := by rw [hprod_eq]
        _ = (1 + t) ^ N * (1 - p ^ 3) ^ m * (t ^ M)⁻¹ := div_eq_mul_inv _ _
    have h2 : (1 + t) ^ N * t ^ (-(M : ℤ)) ≤ ((N : ℝ) + 1) * (N.choose M : ℝ) := by
      have hpos_rhs : (0 : ℝ) < ((M : ℝ) / N) ^ M * (1 - (M : ℝ) / N) ^ (N - M) := by
        have h1mp_pos : 0 < 1 - (M : ℝ) / N := by
          rw [sub_pos, div_lt_one (by exact_mod_cast (by omega : 0 < N))]
          exact_mod_cast hMN
        have hN0_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        positivity
      rw [hinv_eq, ← one_div, div_le_iff₀ hpos_rhs]
      simpa only [mul_assoc] using hbin
    have h1mp3 : 0 ≤ (1 - p ^ 3) ^ m := by
      have : p ^ 3 ≤ 1 := pow_le_one₀ hp_pos.le hp_le1
      exact pow_nonneg (sub_nonneg.mpr this) m
    have h3 : (bad.card : ℝ) ≤ ((N : ℝ) + 1) * (N.choose M : ℝ) * (1 - p ^ 3) ^ m :=
      h1.trans (mul_le_mul_of_nonneg_right h2 h1mp3)
    have hch : (0 : ℝ) < N.choose M := by exact_mod_cast Nat.choose_pos hMN.le
    rw [div_le_iff₀ hch]
    linarith [h3]
  rw [h1m_eq]
  exact hbad_div

private lemma tail_lt_inv_pow (d s : ℕ) (hs10 : 10 ≤ s) (hs8r : 8 * (2 * d + 5) ≤ s)
    (hsK : 8 ^ (2 * d + 5) * (2 * d + 5).factorial + 10 ≤ s) :
    ((((s ^ 8).choose 2 : ℕ) : ℝ) + 1) *
      (1 - (((s ^ 15 : ℕ) : ℝ) / (((s ^ 8).choose 2 : ℕ) : ℝ)) ^ 3) ^ (s ^ 8 / 3) <
      1 / ((s ^ 8 : ℝ) ^ d) := by
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = 2 * d + 5 := ⟨_, rfl⟩
  obtain ⟨Kconst, hK_def⟩ : ∃ Kconst : ℕ, Kconst = 8 ^ r * r.factorial := ⟨_, rfl⟩
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, n = s ^ 8 := ⟨_, rfl⟩
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = s ^ 15 := ⟨_, rfl⟩
  obtain ⟨N, hN_def⟩ : ∃ N : ℕ, N = n.choose 2 := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = n / 3 := ⟨_, rfl⟩
  rw [← hr_def] at hs8r hsK
  rw [← hK_def] at hsK
  rw [← hn_eq, ← hM_eq, ← hN_def, ← hm_def]
  have hn_ge_s : s ≤ n := by rw [hn_eq]; exact Nat.le_self_pow (by decide) s
  have hn_ge100 : 100 ≤ n := by
    have h1 : 10 ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hs10 2
    have h2 : s ^ 2 ≤ s ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hN_eq : N = n * (n - 1) / 2 := hN_def ▸ Nat.choose_two_right n
  have hn2_eq : s ^ 16 = n * n := by rw [hn_eq]; ring
  have hs16_eq : s ^ 16 = s * M := by rw [hM_eq]; ring
  have hN_le : N ≤ s ^ 16 / 2 := by
    rw [hN_eq]
    have hn2 : n * (n - 1) ≤ s ^ 16 := by
      rw [hn2_eq]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    exact Nat.div_le_div_right hn2
  have hN_ge : s ^ 16 / 4 ≤ N := by
    rw [hN_eq]
    have h1 : s ^ 16 ≤ 2 * (n * (n - 1)) := by
      rw [hn2_eq]
      have hsub : n ≤ 2 * (n - 1) := by omega
      calc n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n hsub
        _ = 2 * (n * (n - 1)) := by ring
    omega
  have hM_lt_N : 2 * M ≤ N := by
    have hM16 : 2 * M ≤ s ^ 16 / 4 := by
      rw [hs16_eq]
      have h2 : 8 * M ≤ s * M := Nat.mul_le_mul_right M (by omega : 8 ≤ s)
      omega
    omega
  have hM0 : 0 < M := by rw [hM_eq]; positivity
  have hMN : M < N := by omega
  have hN0 : 0 < N := by omega
  have hK0 : 0 < Kconst := by rw [hK_def]; positivity
  let p : ℝ := (M : ℝ) / (N : ℝ)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (by positivity)]
    exact_mod_cast hMN.le
  have h1m_rpow : 1 - p ^ 3 ≤ (1 + p ^ 3)⁻¹ := by
    have hp6 : 0 ≤ p ^ 6 := by positivity
    rw [← one_div, le_div_iff₀ (by positivity)]
    calc (1 - p ^ 3) * (1 + p ^ 3) = 1 - p ^ 6 := by ring
      _ ≤ 1 := sub_le_self 1 hp6
  have h1m_pow : (1 - p ^ 3) ^ m ≤ ((1 + p ^ 3) ^ m)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ hp_pos.le hp_le1)) h1m_rpow m
  have hm_ge : n / 4 ≤ m := by
    rw [hm_def]
    exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
  have hr_2m : 2 * r ≤ m := by
    have h1 : 2 * r ≤ n / 4 := by omega
    exact h1.trans hm_ge
  have hchoose_r := OMA.Mo11118.choose_lower_bound m r hr_2m
  have hbinom_term : (m.choose r : ℝ) * (p ^ 3) ^ r ≤ (1 + p ^ 3) ^ m := by
    have hrm : r ≤ m := by omega
    rw [add_comm 1 (p ^ 3), add_pow]
    have hmem : r ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k => (p ^ 3) ^ k * 1 ^ (m - k) * (m.choose k : ℝ))
      (fun k _ => by positivity) hmem
    simpa [mul_comm, mul_assoc] using hle
  have hp_ge_s : (1 : ℝ) / s ≤ p := by
    dsimp [p]
    have hs_pos : (0 : ℝ) < s := by positivity
    rw [div_le_div_iff₀ hs_pos (by positivity)]
    have hN_le' : (N : ℝ) ≤ (s : ℝ) ^ 16 := by
      have : N ≤ s ^ 16 := hN_le.trans (Nat.div_le_self _ _)
      exact_mod_cast this
    have hs16R : (s : ℝ) ^ 16 = (M : ℝ) * (s : ℝ) := by
      exact_mod_cast (by rw [hs16_eq, mul_comm] : s ^ 16 = M * s)
    calc 1 * (N : ℝ) = (N : ℝ) := one_mul _
      _ ≤ (s : ℝ) ^ 16 := hN_le'
      _ = (M : ℝ) * (s : ℝ) := hs16R
  have hm_ge_R : (s : ℝ) ^ 8 / 4 ≤ m := by
    have hn4 : n ≤ 4 * m := by rw [hm_def]; omega
    have hn4R : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hn4
    rw [hn_eq] at hn4R
    push_cast at hn4R
    linarith
  have hbig : ((Kconst : ℝ) * 4 ^ r) * (1 + p ^ 3) ^ m ≥ (s : ℝ) ^ (5 * r) := by
    have h1 : (Kconst : ℝ) * (m.choose r : ℝ) ≥ (m : ℝ) ^ r := by
      have hnat : m ^ r ≤ Kconst * m.choose r := by
        rw [hK_def]
        calc m ^ r ≤ 2 ^ r * r.factorial * m.choose r := hchoose_r
          _ ≤ 8 ^ r * r.factorial * m.choose r := by
              refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
              exact Nat.pow_le_pow_left (by decide) r
      exact_mod_cast hnat
    have h2 : (4 ^ r : ℝ) * ((m : ℝ) ^ r * (p ^ 3) ^ r) ≥ (s : ℝ) ^ (5 * r) := by
      have hmp : (s : ℝ) ^ 5 / 4 ≤ (m : ℝ) * p ^ 3 := by
        have hp3 : ((1 : ℝ) / s) ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ (by positivity) hp_ge_s 3
        calc (s : ℝ) ^ 5 / 4 = ((s : ℝ) ^ 8 / 4) * ((1 : ℝ) / s) ^ 3 := by
                have hs0 : (s : ℝ) ≠ 0 := by positivity
                field_simp; try ring
          _ ≤ (m : ℝ) * p ^ 3 := mul_le_mul hm_ge_R hp3 (by positivity) (by positivity)
      calc (4 ^ r : ℝ) * ((m : ℝ) ^ r * (p ^ 3) ^ r)
          = (4 * ((m : ℝ) * p ^ 3)) ^ r := by rw [← mul_pow, ← mul_pow]
        _ ≥ (4 * ((s : ℝ) ^ 5 / 4)) ^ r := by
            refine pow_le_pow_left₀ (by positivity) ?_ r
            exact mul_le_mul_of_nonneg_left hmp (by norm_num)
        _ = (s : ℝ) ^ (5 * r) := by
            rw [mul_div_cancel₀ _ (by norm_num), ← pow_mul]
    calc ((Kconst : ℝ) * 4 ^ r) * (1 + p ^ 3) ^ m
        ≥ ((Kconst : ℝ) * 4 ^ r) * ((m.choose r : ℝ) * (p ^ 3) ^ r) :=
          mul_le_mul_of_nonneg_left hbinom_term (by positivity)
      _ = (4 ^ r : ℝ) * (((Kconst : ℝ) * (m.choose r : ℝ)) * (p ^ 3) ^ r) := by ring
      _ ≥ (4 ^ r : ℝ) * ((m : ℝ) ^ r * (p ^ 3) ^ r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      _ ≥ (s : ℝ) ^ (5 * r) := h2
  have hN1_nd : ((N : ℝ) + 1) * (n : ℝ) ^ d ≤ (s : ℝ) ^ (8 * d + 16) := by
    have hN1 : N + 1 ≤ s ^ 16 := by
      have : s ^ 16 / 2 + 1 ≤ s ^ 16 := by
        have h16 : 2 ≤ s ^ 16 := by
          have : 10 ≤ s ^ 16 := hs10.trans (Nat.le_self_pow (by decide) s)
          omega
        omega
      exact (Nat.add_le_add_right hN_le 1).trans this
    have hN1R : (N : ℝ) + 1 ≤ (s : ℝ) ^ 16 := by exact_mod_cast hN1
    have hn_R : (n : ℝ) = (s : ℝ) ^ 8 := by rw [hn_eq]; push_cast; rfl
    calc ((N : ℝ) + 1) * (n : ℝ) ^ d
        ≤ (s : ℝ) ^ 16 * ((s : ℝ) ^ 8) ^ d := by
          rw [hn_R]
          exact mul_le_mul hN1R le_rfl (by positivity) (by positivity)
      _ = (s : ℝ) ^ (8 * d + 16) := by rw [← pow_mul, ← pow_add, add_comm 16]
  have hK4_lt_s : (Kconst : ℝ) * 4 ^ r < (s : ℝ) ^ (2 * d + 9) := by
    have h4_le : 4 ^ r ≤ 8 ^ r := Nat.pow_le_pow_left (by decide) r
    have hK4 : (Kconst : ℝ) * 4 ^ r ≤ (s : ℝ) ^ 2 := by
      have h1 : Kconst * 4 ^ r ≤ Kconst * Kconst := by
        refine Nat.mul_le_mul_left _ ?_
        rw [hK_def]
        calc 4 ^ r ≤ 8 ^ r := h4_le
          _ = 8 ^ r * 1 := (mul_one _).symm
          _ ≤ 8 ^ r * r.factorial := Nat.mul_le_mul_left _ r.factorial_pos
      have h2 : Kconst ≤ s := by omega
      have h3 : Kconst * Kconst ≤ s * s := Nat.mul_le_mul h2 h2
      have h4 : Kconst * 4 ^ r ≤ s ^ 2 := (h1.trans h3).trans (sq s).symm.le
      exact_mod_cast h4
    have hs2_lt : (s : ℝ) ^ 2 < (s : ℝ) ^ (2 * d + 9) := by
      have hs1 : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
      exact pow_lt_pow_right₀ hs1 (by omega)
    exact hK4.trans_lt hs2_lt
  have hmul_lt : ((N : ℝ) + 1) * (n : ℝ) ^ d < (1 + p ^ 3) ^ m := by
    have hK4_pos : 0 < (Kconst : ℝ) * 4 ^ r := by positivity
    have hA : ((N : ℝ) + 1) * (n : ℝ) ^ d * ((Kconst : ℝ) * 4 ^ r) <
        (s : ℝ) ^ (8 * d + 16) * (s : ℝ) ^ (2 * d + 9) := by
      have h1 : ((N : ℝ) + 1) * (n : ℝ) ^ d * ((Kconst : ℝ) * 4 ^ r) ≤
          (s : ℝ) ^ (8 * d + 16) * ((Kconst : ℝ) * 4 ^ r) :=
        mul_le_mul_of_nonneg_right hN1_nd (by positivity)
      have hs16_pos : (0 : ℝ) < (s : ℝ) ^ (8 * d + 16) := by positivity
      have h2 : (s : ℝ) ^ (8 * d + 16) * ((Kconst : ℝ) * 4 ^ r) <
          (s : ℝ) ^ (8 * d + 16) * (s : ℝ) ^ (2 * d + 9) :=
        mul_lt_mul_of_pos_left hK4_lt_s hs16_pos
      exact h1.trans_lt h2
    have hB : (s : ℝ) ^ (8 * d + 16) * (s : ℝ) ^ (2 * d + 9) = (s : ℝ) ^ (5 * r) := by
      rw [← pow_add, hr_def]
      congr 1
      omega
    rw [hB] at hA
    have hC := hA.trans_le hbig
    rw [mul_comm ((Kconst : ℝ) * 4 ^ r) ((1 + p ^ 3) ^ m)] at hC
    exact lt_of_mul_lt_mul_right hC hK4_pos.le
  have h1p_pos : 0 < (1 + p ^ 3) ^ m := by positivity
  have hnd_pos : 0 < (n : ℝ) ^ d := by positivity
  calc ((N : ℝ) + 1) * (1 - p ^ 3) ^ m
      ≤ ((N : ℝ) + 1) * ((1 + p ^ 3) ^ m)⁻¹ :=
        mul_le_mul_of_nonneg_left h1m_pow (by positivity)
    _ = ((N : ℝ) + 1) / (1 + p ^ 3) ^ m := div_eq_mul_inv _ _
    _ < 1 / (n : ℝ) ^ d := by
        rw [div_lt_div_iff₀ h1p_pos hnd_pos, one_mul]
        exact hmul_lt
    _ = 1 / ((s : ℝ) ^ 8) ^ d := by
        congr 2; rw [hn_eq]; push_cast; rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_11118.main) := by
  classical
  intro hmain
  obtain ⟨d, n₀, hbound⟩ := hmain 3 (by decide) (15 / 8 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = 2 * d + 5 := ⟨_, rfl⟩
  obtain ⟨Kconst, hK_def⟩ : ∃ Kconst : ℕ, Kconst = 8 ^ r * r.factorial := ⟨_, rfl⟩
  obtain ⟨s, hs_def⟩ : ∃ s : ℕ, s = max (n₀ + 10) (max (8 * r) (Kconst + 10)) := ⟨_, rfl⟩
  have hs10 : 10 ≤ s := by
    rw [hs_def]
    exact le_trans (Nat.le_add_left 10 n₀) (le_max_left _ _)
  have hs8r : 8 * (2 * d + 5) ≤ s := by
    rw [hs_def, ← hr_def]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hsK : 8 ^ (2 * d + 5) * (2 * d + 5).factorial + 10 ≤ s := by
    rw [hs_def, ← hr_def, ← hK_def]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hn_ge_s : s ≤ s ^ 8 := Nat.le_self_pow (by decide) s
  have hn_ge_n0 : n₀ ≤ s ^ 8 := by
    have hn0_s : n₀ ≤ s := by
      rw [hs_def]
      exact le_trans (Nat.le_add_right _ _) (le_max_left _ _)
    exact hn0_s.trans hn_ge_s
  have hM_ge6 : 3 * (3 + 1) / 2 ≤ s ^ 15 := by
    have : 10 ≤ s ^ 15 := hs10.trans (Nat.le_self_pow (by decide) s)
    omega
  have hMc : ((s ^ 15 : ℕ) : ℝ) ≤ ((s ^ 8 : ℕ) : ℝ) ^ (15 / 8 : ℝ) := by
    have hs_pos : (0 : ℝ) ≤ s := by positivity
    push_cast
    rw [← Real.rpow_natCast (s : ℝ) 8, ← Real.rpow_mul hs_pos]
    norm_num
  have hgap := hbound (s ^ 8) (s ^ 15) hn_ge_n0 hM_ge6 hMc
  have hprob_le1 : OMA.S_mo_11118.cliqueProb (s ^ 8) 3 (s ^ 15 + 1) ≤ 1 := by
    rw [OMA.S_mo_11118.cliqueProb]
    have hle : ((OMA.S_mo_11118.graphsWithEdges (s ^ 8) (s ^ 15 + 1)).filter
        (OMA.S_mo_11118.HasClique 3)).card ≤
        (OMA.S_mo_11118.graphsWithEdges (s ^ 8) (s ^ 15 + 1)).card := Finset.card_filter_le _ _
    by_cases hz : (OMA.S_mo_11118.graphsWithEdges (s ^ 8) (s ^ 15 + 1)).card = 0
    · rw [hz, Nat.cast_zero, div_zero]
      norm_num
    · exact (div_le_one (by positivity)).mpr (by exact_mod_cast hle)
  have h1m : 1 / ((s : ℝ) ^ 8) ^ d ≤ 1 - OMA.S_mo_11118.cliqueProb (s ^ 8) 3 (s ^ 15) := by
    have hcast : ((s ^ 8 : ℕ) : ℝ) ^ d = ((s : ℝ) ^ 8) ^ d := by push_cast; rfl
    rw [hcast] at hgap
    linarith
  have hup := cliqueProb_tail_upper s hs10
  have hlt := tail_lt_inv_pow d s hs10 hs8r hsK
  linarith
