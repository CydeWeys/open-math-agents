import OMAStatements.S_mo_513991
import Mathlib

namespace OMA.D_mo_513991

open OMA.S_mo_513991

lemma card_W2 (k : ℕ) : (W 2 k).card = 2 ^ k := by
  have htarget : (Fintype.piFinset fun _ : Fin k => Finset.range 2).card = 2 ^ k := by
    rw [Fintype.card_piFinset]
    simp
  rw [← htarget]
  refine Finset.card_bij (fun a _ i => a i.succ) ?_ ?_ ?_
  · intro a ha
    simp only [W, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at ha ⊢
    intro i
    exact ha.1 i.succ
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [W, Finset.mem_filter] at ha₁ ha₂
    ext i
    refine Fin.cases ?_ ?_ i
    · rw [ha₁.2.1, ha₂.2.1]
    · intro j
      exact congr_fun heq j
  · intro b hb
    simp only [Fintype.mem_piFinset, Finset.mem_range] at hb
    refine ⟨Fin.cons (α := fun _ => ℕ) 0 b, ?_, ?_⟩
    · simp only [W, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      have hlt : ∀ i : Fin (k + 1), Fin.cons (α := fun _ => ℕ) 0 b i < 2 := by
        intro i
        induction i using Fin.cases with
        | zero => simp
        | succ j => simpa using hb j
      exact ⟨hlt, rfl, fun i _ => by have := hlt i; omega⟩
    · ext j
      simp

lemma zero_mem_W3 (k : ℕ) : (fun _ : Fin (k + 1) => (0 : ℕ)) ∈ W 3 k := by
  simp only [W, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun _ => by omega, by simp, fun _ _ => by omega⟩

lemma prefixMax_snoc_castSucc {k : ℕ} (a : Fin (k + 1) → ℕ) (x : ℕ) (i : Fin (k + 1)) :
    prefixMax (Fin.snoc a x) i.castSucc = prefixMax a i := by
  simp only [prefixMax]
  apply le_antisymm
  · refine Finset.sup_le fun l hl => ?_
    rw [Finset.mem_filter] at hl
    have hl_lt : l.val < k + 1 := lt_trans hl.2 i.isLt
    let l' : Fin (k + 1) := ⟨l.val, hl_lt⟩
    have hl_eq : l = l'.castSucc := Fin.ext rfl
    rw [hl_eq, Fin.snoc_castSucc]
    refine Finset.le_sup (f := a) ?_
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hl.2⟩
  · refine Finset.sup_le fun l hl => ?_
    rw [Finset.mem_filter] at hl
    have h := Finset.le_sup (s := Finset.univ.filter fun m : Fin (k + 2) => m < i.castSucc)
      (f := Fin.snoc a x) (b := l.castSucc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl.2⟩)
    simpa [Fin.snoc_castSucc] using h

lemma prefixMax_snoc_last {k : ℕ} (a : Fin (k + 1) → ℕ) (x : ℕ) :
    prefixMax (Fin.snoc a x) (Fin.last (k + 1)) = Finset.univ.sup a := by
  simp only [prefixMax]
  apply le_antisymm
  · refine Finset.sup_le fun l hl => ?_
    rw [Finset.mem_filter] at hl
    have hl_lt : l.val < k + 1 := hl.2
    let l' : Fin (k + 1) := ⟨l.val, hl_lt⟩
    have hl_eq : l = l'.castSucc := Fin.ext rfl
    rw [hl_eq, Fin.snoc_castSucc]
    exact Finset.le_sup (Finset.mem_univ _)
  · refine Finset.sup_le fun l _ => ?_
    have h := Finset.le_sup (s := Finset.univ.filter fun m : Fin (k + 2) => m < Fin.last (k + 1))
      (f := Fin.snoc a x) (b := l.castSucc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
    simpa [Fin.snoc_castSucc] using h

lemma card_W3_succ (k : ℕ) : (W 3 (k + 1)).card = 3 * (W 3 k).card - 1 := by
  let S := ((W 3 k) ×ˢ Finset.range 3).erase ((fun _ : Fin (k + 1) => (0 : ℕ)), 2)
  have hmem : ((fun _ : Fin (k + 1) => (0 : ℕ)), 2) ∈ (W 3 k) ×ˢ Finset.range 3 := by
    rw [Finset.mem_product]
    exact ⟨zero_mem_W3 k, by simp⟩
  have hcardS : S.card = 3 * (W 3 k).card - 1 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem hmem, Finset.card_product, Finset.card_range, mul_comm]
  rw [← hcardS]
  symm
  refine Finset.card_bij (fun p _ => Fin.snoc p.1 p.2) ?_ ?_ ?_
  · rintro ⟨a, x⟩ hp
    simp only [S, Finset.mem_erase, Finset.mem_product, Prod.mk.injEq, ne_eq] at hp
    rcases hp with ⟨hne, ha, hx⟩
    rw [Finset.mem_range] at hx
    simp only [W, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at ha ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using hx
      · intro j
        simpa [Fin.snoc_castSucc] using ha.1 j
    · have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
      exact ha.2.1
    · intro i hi
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, prefixMax_snoc_last]
        by_cases ha0 : a = fun _ => 0
        · subst ha0
          have hx2 : x ≠ 2 := fun h => hne ⟨rfl, h⟩
          omega
        · have hex : ∃ j : Fin (k + 1), a j ≠ 0 := by
            by_contra h
            push Not at h
            exact ha0 (funext h)
          rcases hex with ⟨j, hj⟩
          have h1 : 1 ≤ Finset.univ.sup a := by
            have := Finset.le_sup (f := a) (Finset.mem_univ j)
            omega
          omega
      | cast j =>
        rw [Fin.snoc_castSucc, prefixMax_snoc_castSucc]
        exact ha.2.2 j hi
  · rintro ⟨a₁, x₁⟩ _ ⟨a₂, x₂⟩ _ heq
    ext i
    · have := congr_fun heq i.castSucc
      simpa [Fin.snoc_castSucc] using this
    · have := congr_fun heq (Fin.last (k + 1))
      simpa [Fin.snoc_last] using this
  · intro b hb
    simp only [W, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hb
    let a : Fin (k + 1) → ℕ := fun i => b i.castSucc
    let x : ℕ := b (Fin.last (k + 1))
    refine ⟨(a, x), ?_, ?_⟩
    · simp only [S, Finset.mem_erase, Finset.mem_product, Prod.mk.injEq, ne_eq]
      have haW : a ∈ W 3 k := by
        simp only [W, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        refine ⟨fun i => hb.1 i.castSucc, ?_, fun i hi => ?_⟩
        · exact hb.2.1
        · have h := hb.2.2 i.castSucc hi
          have hsnoc : Fin.snoc a x = b := by
            ext j
            refine Fin.lastCases ?_ ?_ j <;> simp [a, x]
          rwa [← hsnoc, Fin.snoc_castSucc, prefixMax_snoc_castSucc] at h
      have hx3 : x ∈ Finset.range 3 := Finset.mem_range.mpr (hb.1 (Fin.last (k + 1)))
      refine ⟨?_, haW, hx3⟩
      intro h02
      rcases h02 with ⟨ha0, hx2⟩
      have hsnoc : Fin.snoc a x = b := by
        ext j
        refine Fin.lastCases ?_ ?_ j <;> simp [a, x]
      have hlast := hb.2.2 (Fin.last (k + 1)) (by simp)
      rw [← hsnoc, Fin.snoc_last, prefixMax_snoc_last, ha0] at hlast
      have hsup : (Finset.univ.sup fun _ : Fin (k + 1) => (0 : ℕ)) = 0 := by simp
      rw [hsup, hx2] at hlast
      omega
    · ext j
      refine Fin.lastCases ?_ ?_ j <;> simp [a, x]

lemma card_W3 (k : ℕ) : 2 * (W 3 k).card = 3 ^ k + 1 := by
  induction k with
  | zero =>
    have hcard : (W 3 0).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun _ => 0, ?_⟩
      ext a
      simp only [W, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.mem_singleton]
      constructor
      · intro ha
        ext i
        rw [Fin.eq_zero i]
        exact ha.2.1
      · rintro rfl
        exact ⟨fun _ => by simp, by simp, fun i hi => by simp [Fin.eq_zero i] at hi⟩
    rw [hcard]
    norm_num
  | succ k ih =>
    have hge : 1 ≤ (W 3 k).card := Finset.card_pos.mpr ⟨_, zero_mem_W3 k⟩
    rw [card_W3_succ]
    have : 2 * (3 * (W 3 k).card - 1) = 3 * (2 * (W 3 k).card) - 2 := by omega
    rw [this, ih, pow_succ']
    omega

end OMA.D_mo_513991

theorem OMA.solution : type_of% @OMA.S_mo_513991.main := by
  intro k _ _
  exact ⟨OMA.D_mo_513991.card_W2 k, OMA.D_mo_513991.card_W3 k⟩
