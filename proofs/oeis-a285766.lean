import OMAStatements.S_oeis_a285766

open OMA.S_oeis_a285766
open Finset PowerSeries
open scoped Pointwise

private noncomputable def W0 (n : ℕ) : Finset Cell :=
  Icc 1 ((n : ℤ) - 1) ×ˢ {1} ∪ {1} ×ˢ Icc 1 ((n : ℤ) - 1)

private def flipX (n : ℕ) (p : Cell) : Cell := ((n : ℤ) - p.1, p.2)
private def flipY (n : ℕ) (p : Cell) : Cell := (p.1, (n : ℤ) - p.2)

private lemma flipX_invol (n : ℕ) (p : Cell) : flipX n (flipX n p) = p := by
  ext <;> simp [flipX]

private lemma flipY_invol (n : ℕ) (p : Cell) : flipY n (flipY n p) = p := by
  ext <;> simp [flipY]

private lemma flipX_inj (n : ℕ) : Function.Injective (flipX n) :=
  fun _ _ h => by have := congrArg (flipX n) h; simpa [flipX_invol] using this

private lemma flipY_inj (n : ℕ) : Function.Injective (flipY n) :=
  fun _ _ h => by have := congrArg (flipY n) h; simpa [flipY_invol] using this

private lemma rook_flipX (n : ℕ) {p q : Cell} : Rook (flipX n p) (flipX n q) ↔ Rook p q := by
  simp only [Rook, flipX]
  omega

private lemma rook_flipY (n : ℕ) {p q : Cell} : Rook (flipY n p) (flipY n q) ↔ Rook p q := by
  simp only [Rook, flipY]
  omega

private lemma mem_board_iff {n : ℕ} {p : Cell} :
    p ∈ board n ↔ 0 ≤ p.1 ∧ p.1 ≤ n ∧ 0 ≤ p.2 ∧ p.2 ≤ n := by
  simp [board, square, mem_product, mem_Icc]
  tauto

private lemma board_flipX {n : ℕ} {p : Cell} : flipX n p ∈ board n ↔ p ∈ board n := by
  simp only [mem_board_iff, flipX]
  omega

private lemma board_flipY {n : ℕ} {p : Cell} : flipY n p ∈ board n ↔ p ∈ board n := by
  simp only [mem_board_iff, flipY]
  omega

private lemma banks_image_flipX (n : ℕ) (W : Finset Cell) :
    (banks n W).image (flipX n) = banks n (W.image (flipX n)) := by
  ext p
  simp only [mem_image, banks, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨q, ⟨⟨hqb, hqW⟩, w, hwW, hRwq⟩, rfl⟩
    refine ⟨⟨board_flipX.2 hqb, ?_⟩, flipX n w, ⟨w, hwW, rfl⟩, rook_flipX n |>.2 hRwq⟩
    rintro ⟨u, huW, huq⟩
    exact hqW (flipX_inj n huq ▸ huW)
  · rintro ⟨⟨hpb, hpW⟩, w, ⟨u, huW, rfl⟩, hRwp⟩
    refine ⟨flipX n p, ⟨⟨board_flipX.2 hpb, ?_⟩, u, huW, ?_⟩, flipX_invol n p⟩
    · intro hmem
      exact hpW ⟨flipX n p, hmem, flipX_invol n p⟩
    · rw [← rook_flipX n, flipX_invol]
      exact hRwp

private lemma banks_image_flipY (n : ℕ) (W : Finset Cell) :
    (banks n W).image (flipY n) = banks n (W.image (flipY n)) := by
  ext p
  simp only [mem_image, banks, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨q, ⟨⟨hqb, hqW⟩, w, hwW, hRwq⟩, rfl⟩
    refine ⟨⟨board_flipY.2 hqb, ?_⟩, flipY n w, ⟨w, hwW, rfl⟩, rook_flipY n |>.2 hRwq⟩
    rintro ⟨u, huW, huq⟩
    exact hqW (flipY_inj n huq ▸ huW)
  · rintro ⟨⟨hpb, hpW⟩, w, ⟨u, huW, rfl⟩, hRwp⟩
    refine ⟨flipY n p, ⟨⟨board_flipY.2 hpb, ?_⟩, u, huW, ?_⟩, flipY_invol n p⟩
    · intro hmem
      exact hpW ⟨flipY n p, hmem, flipY_invol n p⟩
    · rw [← rook_flipY n, flipY_invol]
      exact hRwp

private lemma image_Icc_flip (n : ℕ) :
    (Icc (1 : ℤ) ((n : ℤ) - 1)).image (fun z => (n : ℤ) - z) = Icc 1 ((n : ℤ) - 1) := by
  ext z
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro hz; exact ⟨(n : ℤ) - z, by omega, by omega⟩

private lemma oneBend_eq_corner {n : ℕ} {W : Finset Cell} (hW : OneBend n W) :
    W = W0 n ∨ W = (W0 n).image (flipX n) ∨ W = (W0 n).image (flipY n) ∨
      W = ((W0 n).image (flipX n)).image (flipY n) := by
  obtain ⟨x, x', y, y', hx1, hx2, hy1, hy2, rfl⟩ := hW
  have hxs : x = 1 ∨ x = (n : ℤ) - 1 := by omega
  have hys : y = 1 ∨ y = (n : ℤ) - 1 := by omega
  have heq : (Icc (min x x') (max x x') ×ˢ {y} ∪ {x} ×ˢ Icc (min y y') (max y y')) =
      (Icc 1 ((n : ℤ) - 1) ×ˢ {y} ∪ {x} ×ˢ Icc 1 ((n : ℤ) - 1)) := by
    rw [hx1, hx2, hy1, hy2]
  rw [heq]
  rcases hxs with rfl | rfl <;> rcases hys with rfl | rfl
  · left; rfl
  · right; right; left
    ext ⟨a, b⟩
    simp only [W0, mem_image, mem_union, mem_product, mem_Icc, mem_singleton, flipY]
    constructor
    · rintro (⟨⟨ha1, ha2⟩, rfl⟩ | ⟨rfl, ⟨hb1, hb2⟩⟩)
      · exact ⟨(a, 1), Or.inl ⟨⟨ha1, ha2⟩, rfl⟩, by simp⟩
      · exact ⟨(1, (n : ℤ) - b), Or.inr ⟨rfl, by omega⟩, by ext <;> simp⟩
    · rintro ⟨⟨u, v⟩, (⟨⟨hu1, hu2⟩, rfl⟩ | ⟨rfl, ⟨hv1, hv2⟩⟩), hEq⟩
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact Or.inl ⟨⟨hu1, hu2⟩, rfl⟩
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact Or.inr ⟨rfl, by omega⟩
  · right; left
    ext ⟨a, b⟩
    simp only [W0, mem_image, mem_union, mem_product, mem_Icc, mem_singleton, flipX]
    constructor
    · rintro (⟨⟨ha1, ha2⟩, rfl⟩ | ⟨rfl, ⟨hb1, hb2⟩⟩)
      · exact ⟨((n : ℤ) - a, 1), Or.inl ⟨by omega, rfl⟩, by ext <;> simp⟩
      · exact ⟨(1, b), Or.inr ⟨rfl, ⟨hb1, hb2⟩⟩, by simp⟩
    · rintro ⟨⟨u, v⟩, (⟨⟨hu1, hu2⟩, rfl⟩ | ⟨rfl, ⟨hv1, hv2⟩⟩), hEq⟩
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact Or.inl ⟨by omega, rfl⟩
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact Or.inr ⟨rfl, ⟨hv1, hv2⟩⟩
  · right; right; right
    ext ⟨a, b⟩
    simp only [W0, mem_image, mem_union, mem_product, mem_Icc, mem_singleton, flipX, flipY]
    constructor
    · rintro (⟨⟨ha1, ha2⟩, rfl⟩ | ⟨rfl, ⟨hb1, hb2⟩⟩)
      · refine ⟨(a, 1), ⟨((n : ℤ) - a, 1), Or.inl ⟨by omega, rfl⟩, by ext <;> simp⟩,
          by ext <;> simp⟩
      · refine ⟨((n : ℤ) - 1, (n : ℤ) - b), ⟨(1, (n : ℤ) - b), Or.inr ⟨rfl, by omega⟩,
          by ext <;> simp⟩, by ext <;> simp⟩
    · rintro ⟨⟨u, v⟩, ⟨⟨r, s⟩, (⟨⟨hr1, hr2⟩, rfl⟩ | ⟨rfl, ⟨hs1, hs2⟩⟩), h1⟩, h2⟩
      · simp only [Prod.mk.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2
        exact Or.inl ⟨by omega, by simp⟩
      · simp only [Prod.mk.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2
        exact Or.inr ⟨by simp, by omega⟩

private lemma banks_card_oneBend {n : ℕ} {W : Finset Cell} (hW : OneBend n W) :
    (banks n W).card = (banks n (W0 n)).card := by
  rcases oneBend_eq_corner hW with rfl | rfl | rfl | rfl
  · rfl
  · rw [← banks_image_flipX, card_image_of_injective _ (flipX_inj n)]
  · rw [← banks_image_flipY, card_image_of_injective _ (flipY_inj n)]
  · rw [← banks_image_flipY, card_image_of_injective _ (flipY_inj n),
      ← banks_image_flipX, card_image_of_injective _ (flipX_inj n)]

private lemma mem_W0_iff {n : ℕ} {p : Cell} :
    p ∈ W0 n ↔ (1 ≤ p.1 ∧ p.1 ≤ (n : ℤ) - 1 ∧ p.2 = 1) ∨
      (p.1 = 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ (n : ℤ) - 1) := by
  simp only [W0, mem_union, mem_product, mem_Icc, mem_singleton]
  tauto

private lemma banks_W0_2 : banks 2 (W0 2) = {(0, 1), (2, 1), (1, 0), (1, 2)} := by
  classical
  ext ⟨a, b⟩
  change (a, b) ∈ ((board 2) \ W0 2).filter (fun p => ∃ w ∈ W0 2, Rook w p) ↔
    (a, b) ∈ ({(0, 1), (2, 1), (1, 0), (1, 2)} : Finset Cell)
  simp only [mem_filter, mem_sdiff, mem_board_iff, mem_W0_iff,
    mem_insert, mem_singleton, Prod.mk.injEq, Rook]
  constructor
  · rintro ⟨⟨⟨ha0, ha2, hb0, hb2⟩, hnotW⟩, w, hw, hRw⟩
    omega
  · intro h
    refine ⟨⟨by omega, by omega⟩, (1, 1), Or.inl ⟨by omega, by omega, rfl⟩, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma banks_W0_ge3 {n : ℕ} (hn : 3 ≤ n) :
    banks n (W0 n) =
      (Icc 1 ((n : ℤ) - 1) ×ˢ {0}) ∪
      ({0} ×ˢ Icc 2 ((n : ℤ) - 1)) ∪
      (Icc 2 ((n : ℤ) - 1) ×ˢ {2}) ∪
      ({2} ×ˢ Icc 3 ((n : ℤ) - 1)) ∪
      ({(0, 1), ((n : ℤ), 1), (1, (n : ℤ))} : Finset Cell) := by
  ext ⟨a, b⟩
  simp only [banks, mem_filter, mem_sdiff, mem_board_iff, mem_W0_iff,
    mem_union, mem_product, mem_Icc, mem_singleton, mem_insert, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨ha0, han, hb0, hbn⟩, hnotW⟩, w, hw, hRw⟩
    simp only [Rook] at hRw
    omega
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases h with (((⟨⟨ha1, ha2⟩, rfl⟩ | ⟨rfl, ⟨hb1, hb2⟩⟩) | ⟨⟨ha1, ha2⟩, rfl⟩) |
        ⟨rfl, ⟨hb1, hb2⟩⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    · rcases h with (((⟨⟨ha1, ha2⟩, rfl⟩ | ⟨rfl, ⟨hb1, hb2⟩⟩) | ⟨⟨ha1, ha2⟩, rfl⟩) |
        ⟨rfl, ⟨hb1, hb2⟩⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
    · rcases h with (((⟨⟨ha1, ha2⟩, rfl⟩ | ⟨rfl, ⟨hb1, hb2⟩⟩) | ⟨⟨ha1, ha2⟩, rfl⟩) |
        ⟨rfl, ⟨hb1, hb2⟩⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨(a, 1), Or.inl ⟨ha1, ha2, rfl⟩, by simp [Rook]⟩
      · exact ⟨(1, b), Or.inr ⟨rfl, by omega, hb2⟩, by simp [Rook]⟩
      · exact ⟨(a, 1), Or.inl ⟨by omega, ha2, rfl⟩, by simp [Rook]⟩
      · exact ⟨(1, b), Or.inr ⟨rfl, by omega, hb2⟩, by simp [Rook]⟩
      · exact ⟨(1, 1), Or.inl ⟨by omega, by omega, rfl⟩, by simp [Rook]⟩
      · exact ⟨((n : ℤ) - 1, 1), Or.inl ⟨by omega, by omega, rfl⟩, by simp [Rook]⟩
      · exact ⟨(1, (n : ℤ) - 1), Or.inr ⟨rfl, by omega, by omega⟩, by simp [Rook]⟩

private lemma banks_W0_card_ge3 {n : ℕ} (hn : 3 ≤ n) :
    (banks n (W0 n)).card = 4 * n - 5 := by
  rw [banks_W0_ge3 hn]
  have h1 : Disjoint (Icc 1 ((n : ℤ) - 1) ×ˢ ({0} : Finset ℤ)) ({0} ×ˢ Icc 2 ((n : ℤ) - 1)) := by
    rw [disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_Icc, mem_singleton] at h1 h2; omega
  have h2 : Disjoint (Icc 1 ((n : ℤ) - 1) ×ˢ {0} ∪ {0} ×ˢ Icc 2 ((n : ℤ) - 1))
      (Icc 2 ((n : ℤ) - 1) ×ˢ {2}) := by
    rw [disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [mem_union, mem_product, mem_Icc, mem_singleton] at h1 h2; omega
  have h3 : Disjoint (Icc 1 ((n : ℤ) - 1) ×ˢ {0} ∪ {0} ×ˢ Icc 2 ((n : ℤ) - 1) ∪
      Icc 2 ((n : ℤ) - 1) ×ˢ {2}) ({2} ×ˢ Icc 3 ((n : ℤ) - 1)) := by
    rw [disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [mem_union, mem_product, mem_Icc, mem_singleton] at h1 h2; omega
  have h4 : Disjoint (Icc 1 ((n : ℤ) - 1) ×ˢ {0} ∪ {0} ×ˢ Icc 2 ((n : ℤ) - 1) ∪
      Icc 2 ((n : ℤ) - 1) ×ˢ {2} ∪ {2} ×ˢ Icc 3 ((n : ℤ) - 1))
      ({(0, 1), ((n : ℤ), 1), (1, (n : ℤ))} : Finset Cell) := by
    rw [disjoint_left]; intro ⟨a, b⟩ h1 h2
    simp only [mem_union, mem_product, mem_Icc, mem_singleton, mem_insert, Prod.mk.injEq] at h1 h2
    omega
  rw [card_union_of_disjoint h4, card_union_of_disjoint h3,
    card_union_of_disjoint h2, card_union_of_disjoint h1]
  simp only [card_product, card_singleton, Int.card_Icc, mul_one, one_mul]
  have h5 : ({(0, 1), ((n : ℤ), 1), (1, (n : ℤ))} : Finset Cell).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp; omega
    · simp; omega
  rw [h5]
  have hz1 : (((n : ℤ) - 1) + 1 - 1).toNat = n - 1 := by omega
  have hz2 : (((n : ℤ) - 1) + 1 - 2).toNat = n - 2 := by omega
  have hz3 : (((n : ℤ) - 1) + 1 - 3).toNat = n - 3 := by omega
  rw [hz1, hz2, hz3]
  omega

private lemma banks_W0_card_2 : (banks 2 (W0 2)).card = 4 := by
  rw [banks_W0_2]
  decide

private lemma board_card (n : ℕ) : (board n).card = (n + 1) ^ 2 := by
  simp only [board, square, card_product, Int.card_Icc]
  have h : ((n : ℤ) + 1 - 0).toNat = n + 1 := by omega
  rw [h, sq]

private lemma linked_W0 (n : ℕ) : Linked Rook (W0 n) := by
  intro f hf p hp q hq
  have h11 : (1, 1) ∈ W0 n → ∀ r ∈ W0 n, f r = f (1, 1) := by
    intro h1 r hr
    rw [mem_W0_iff] at hr
    rcases hr with ⟨hx1, hx2, hy⟩ | ⟨hx, hy1, hy2⟩
    · have hrow : ∀ k : ℕ, (1 + (k : ℤ), 1) ∈ W0 n → f (1 + (k : ℤ), 1) = f (1, 1) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hk0 : (1 + (k : ℤ), 1) ∈ W0 n := mem_W0_iff.2 (Or.inl ⟨by omega, by
            rw [mem_W0_iff] at hk; omega, rfl⟩)
          have hR : Rook (1 + (k : ℤ), 1) (1 + ((k + 1 : ℕ) : ℤ), 1) := by
            simp [Rook]; omega
          rw [← hf _ hk0 _ hk hR, ih hk0]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = r.1 - 1 := ⟨(r.1 - 1).toNat, by omega⟩
      have hr' : r = (1 + (k : ℤ), 1) := by ext <;> omega
      rw [hr']
      exact hrow k (hr' ▸ mem_W0_iff.2 (Or.inl ⟨hx1, hx2, hy⟩))
    · have hcol : ∀ k : ℕ, (1, 1 + (k : ℤ)) ∈ W0 n → f (1, 1 + (k : ℤ)) = f (1, 1) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hk0 : (1, 1 + (k : ℤ)) ∈ W0 n := mem_W0_iff.2 (Or.inr ⟨rfl, by omega, by
            rw [mem_W0_iff] at hk; omega⟩)
          have hR : Rook (1, 1 + (k : ℤ)) (1, 1 + ((k + 1 : ℕ) : ℤ)) := by
            simp [Rook]; omega
          rw [← hf _ hk0 _ hk hR, ih hk0]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = r.2 - 1 := ⟨(r.2 - 1).toNat, by omega⟩
      have hr' : r = (1, 1 + (k : ℤ)) := by ext <;> omega
      rw [hr']
      exact hcol k (hr' ▸ mem_W0_iff.2 (Or.inr ⟨hx, hy1, hy2⟩))
  have h1 : (1, 1) ∈ W0 n := by
    rw [mem_W0_iff] at hp
    exact mem_W0_iff.2 (Or.inl ⟨by omega, by omega, rfl⟩)
  rw [h11 h1 p hp, h11 h1 q hq]

private lemma spill_upper {n B : ℕ}
    (hB : ∀ W, OneBend n W → (banks n W).card = B ∧ (banks n W).Nonempty)
    {v : ℕ} (hv : v ∈ spillLevels n) :
    v ≤ (n + 1) ^ 2 + 1 - B := by
  classical
  rcases hv with rfl | ⟨h, W, hT, hW, hL⟩
  · omega
  · obtain ⟨hcard, _⟩ := hB W hW
    obtain ⟨_, _, _, _, hge, s, hs, _⟩ := hL
    have hs_le : v ≤ (n + 1) ^ 2 :=
      (hge s hs).trans (hT.range s (mem_sdiff.1 (mem_filter.1 hs).1).1).2
    have himg : (banks n W).image h ⊆ Icc v ((n + 1) ^ 2) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      exact mem_Icc.2 ⟨hge p hp, (hT.range p (mem_sdiff.1 (mem_filter.1 hp).1).1).2⟩
    have hsub : (banks n W : Set Cell) ⊆ (board n : Set Cell) :=
      fun p hp => (mem_sdiff.1 (mem_filter.1 hp).1).1
    have hc := card_le_card himg
    rw [card_image_of_injOn (hT.inj.mono hsub), hcard, Nat.card_Icc] at hc
    omega

private lemma spill_lower {n : ℕ} (hn : 2 ≤ n) :
    (n + 1) ^ 2 + 1 - (banks n (W0 n)).card ∈ spillLevels n := by
  classical
  let B := banks n (W0 n)
  let R := board n \ B
  let s : Cell := (0, 1)
  have hs_mem : s ∈ B := by
    simp only [B, banks, mem_filter, mem_sdiff, mem_board_iff, mem_W0_iff, s]
    refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩, (1, 1),
      Or.inl ⟨le_rfl, by omega, rfl⟩, by simp [Rook]⟩
  let B' := B.erase s
  have hB_sub : B ⊆ board n := fun p hp => (mem_sdiff.1 (mem_filter.1 hp).1).1
  have hs_not_R : s ∉ R := fun h => (mem_sdiff.1 h).2 hs_mem
  have hR_disj_B' : Disjoint R B' := by
    rw [disjoint_left]; intro p hp1 hp2
    exact (mem_sdiff.1 hp1).2 (mem_of_mem_erase hp2)
  have hR_card : R.card + B.card = (n + 1) ^ 2 := by
    rw [card_sdiff_of_subset hB_sub, board_card]
    have := card_le_card hB_sub
    rw [board_card] at this
    omega
  have hB'_card : B'.card + 1 = B.card := card_erase_add_one hs_mem
  let eR : ↥R ≃ Fin R.card := Fintype.equivFinOfCardEq (Fintype.card_coe R)
  let eB : ↥B' ≃ Fin B'.card := Fintype.equivFinOfCardEq (Fintype.card_coe B')
  let H : ℕ := R.card + 1
  have hH_eq : H = (n + 1) ^ 2 + 1 - B.card := by omega
  let h : Cell → ℕ := fun p =>
    if hpR : p ∈ R then (eR ⟨p, hpR⟩).val + 1
    else if p = s then H
    else if hpB : p ∈ B' then H + 1 + (eB ⟨p, hpB⟩).val
    else 0
  have hT : Terrain n h := by
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
    · by_cases hpR : p ∈ R
      · simp only [h, dif_pos hpR]
        have := (eR ⟨p, hpR⟩).isLt
        omega
      · have hpB : p ∈ B := by
          by_contra hnot
          exact hpR (mem_sdiff.2 ⟨hp, hnot⟩)
        by_cases hps : p = s
        · subst hps
          simp only [h, dif_neg hpR, ite_true]
          dsimp only [H]
          omega
        · have hpB' : p ∈ B' := mem_erase.2 ⟨hps, hpB⟩
          simp only [h, dif_neg hpR, if_neg hps, dif_pos hpB']
          have := (eB ⟨p, hpB'⟩).isLt
          dsimp only [H]
          omega
    · have hp_cases : p ∈ R ∨ p = s ∨ p ∈ B' := by
        by_cases h1 : p ∈ R
        · exact Or.inl h1
        · by_cases h2 : p = s
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (mem_erase.2 ⟨h2, by_contra fun hnB => h1 (mem_sdiff.2 ⟨hp, hnB⟩)⟩))
      have hq_cases : q ∈ R ∨ q = s ∨ q ∈ B' := by
        by_cases h1 : q ∈ R
        · exact Or.inl h1
        · by_cases h2 : q = s
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (mem_erase.2 ⟨h2, by_contra fun hnB => h1 (mem_sdiff.2 ⟨hq, hnB⟩)⟩))
      rcases hp_cases with hpR | rfl | hpB' <;> rcases hq_cases with hqR | hqs | hqB'
      · simp only [h, dif_pos hpR, dif_pos hqR] at hpq
        have heq : eR ⟨p, hpR⟩ = eR ⟨q, hqR⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (eR.injective heq)
      · subst hqs
        have hsR : s ∉ R := hs_not_R
        simp only [h, dif_pos hpR, dif_neg hsR, ite_true] at hpq
        have := (eR ⟨p, hpR⟩).isLt
        dsimp only [H] at hpq
        omega
      · have hqR : q ∉ R := fun h => (disjoint_left.1 hR_disj_B' h) hqB'
        have hqs' : q ≠ s := ne_of_mem_erase hqB'
        simp only [h, dif_pos hpR, dif_neg hqR, if_neg hqs', dif_pos hqB'] at hpq
        have := (eR ⟨p, hpR⟩).isLt
        dsimp only [H] at hpq
        omega
      · have hpR : s ∉ R := hs_not_R
        simp only [h, dif_neg hpR, ite_true, dif_pos hqR] at hpq
        have := (eR ⟨q, hqR⟩).isLt
        dsimp only [H] at hpq
        omega
      · exact hqs.symm
      · have hpR : s ∉ R := hs_not_R
        have hqR : q ∉ R := fun h => (disjoint_left.1 hR_disj_B' h) hqB'
        have hqs' : q ≠ s := ne_of_mem_erase hqB'
        simp only [h, dif_neg hpR, ite_true, dif_neg hqR, if_neg hqs', dif_pos hqB'] at hpq
        omega
      · have hpR : p ∉ R := fun h => (disjoint_left.1 hR_disj_B' h) hpB'
        have hps' : p ≠ s := ne_of_mem_erase hpB'
        simp only [h, dif_neg hpR, if_neg hps', dif_pos hpB', dif_pos hqR] at hpq
        have := (eR ⟨q, hqR⟩).isLt
        dsimp only [H] at hpq
        omega
      · subst hqs
        have hpR : p ∉ R := fun h => (disjoint_left.1 hR_disj_B' h) hpB'
        have hps' : p ≠ s := ne_of_mem_erase hpB'
        have hqR : s ∉ R := hs_not_R
        simp only [h, dif_neg hpR, if_neg hps', dif_pos hpB', dif_neg hqR, ite_true] at hpq
        omega
      · have hpR : p ∉ R := fun h => (disjoint_left.1 hR_disj_B' h) hpB'
        have hps' : p ≠ s := ne_of_mem_erase hpB'
        have hqR : q ∉ R := fun h => (disjoint_left.1 hR_disj_B' h) hqB'
        have hqs' : q ≠ s := ne_of_mem_erase hqB'
        simp only [h, dif_neg hpR, if_neg hps', dif_pos hpB', dif_neg hqR, if_neg hqs', dif_pos hqB'] at hpq
        have heq : eB ⟨p, hpB'⟩ = eB ⟨q, hqB'⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (eB.injective heq)
  have hW_sub_in : W0 n ⊆ inside n := by
    intro p hp
    rw [mem_W0_iff] at hp
    simp only [inside, square, mem_product, mem_Icc]
    omega
  have hW_sub_R : W0 n ⊆ R := by
    intro p hp
    refine mem_sdiff.2 ⟨?_, fun hpB => (mem_sdiff.1 (mem_filter.1 hpB).1).2 hp⟩
    have := hW_sub_in hp
    simp only [inside, square, mem_product, mem_Icc] at this
    exact mem_board_iff.2 (by omega)
  have hW_ne : (W0 n).Nonempty :=
    ⟨(1, 1), mem_W0_iff.2 (Or.inl ⟨by omega, by omega, rfl⟩)⟩
  have hOne : OneBend n (W0 n) :=
    ⟨1, (n : ℤ) - 1, 1, (n : ℤ) - 1, by omega, by omega, by omega, by omega, by
      simp [W0, min_eq_left (by omega : (1 : ℤ) ≤ (n : ℤ) - 1),
        max_eq_right (by omega : (1 : ℤ) ≤ (n : ℤ) - 1)]⟩
  have hLake : LakeAt n H h (W0 n) := by
    refine ⟨hW_ne, hW_sub_in, linked_W0 n, ?_, ?_, s, hs_mem, ?_, s, ?_, Relation.ReflTransGen.refl⟩
    · intro w hw
      have hwR := hW_sub_R hw
      simp only [h, dif_pos hwR]
      have := (eR ⟨w, hwR⟩).isLt
      omega
    · intro p hp
      have hpR : p ∉ R := fun h => (mem_sdiff.1 h).2 hp
      by_cases hps : p = s
      · subst hps; simp [h, dif_neg hpR]
      · have hpB' : p ∈ B' := mem_erase.2 ⟨hps, hp⟩
        simp [h, dif_neg hpR, hps, hpB']
        omega
    · simp [h, dif_neg hs_not_R]
    · simp only [mem_sdiff, inside, square, mem_product, mem_Icc, s]
      omega
  rw [← hH_eq]
  exact Or.inr ⟨h, W0 n, hT, hOne, hLake⟩

private lemma highestSpill_ge3 {n : ℕ} (hn : 3 ≤ n) :
    (highestSpill n : ℤ) = (n : ℤ) ^ 2 - 2 * n + 7 := by
  have hB : ∀ W, OneBend n W → (banks n W).card = 4 * n - 5 ∧ (banks n W).Nonempty := by
    intro W hW
    have hc : (banks n W).card = 4 * n - 5 := (banks_card_oneBend hW).trans (banks_W0_card_ge3 hn)
    exact ⟨hc, card_pos.1 (by omega)⟩
  have hup : ∀ v ∈ spillLevels n, v ≤ (n + 1) ^ 2 + 1 - (4 * n - 5) :=
    fun v hv => spill_upper hB hv
  have hmem : (n + 1) ^ 2 + 1 - (banks n (W0 n)).card ∈ spillLevels n := spill_lower (by omega)
  rw [banks_W0_card_ge3 hn] at hmem
  have hsup : highestSpill n = (n + 1) ^ 2 + 1 - (4 * n - 5) := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, Or.inl rfl⟩ hup
    · refine le_csSup ⟨(n + 1) ^ 2 + 1 - (4 * n - 5), hup⟩ hmem
  rw [hsup]
  have hle : 4 * n - 5 ≤ (n + 1) ^ 2 + 1 := by
    have : 4 * n ≤ (n + 1) ^ 2 + 6 := by nlinarith
    omega
  zify [hle, show 5 ≤ 4 * n by omega]
  ring

private lemma highestSpill_2 : highestSpill 2 = 6 := by
  have hB : ∀ W, OneBend 2 W → (banks 2 W).card = 4 ∧ (banks 2 W).Nonempty := by
    intro W hW
    have hc : (banks 2 W).card = 4 := (banks_card_oneBend hW).trans banks_W0_card_2
    exact ⟨hc, card_pos.1 (by omega)⟩
  have hup : ∀ v ∈ spillLevels 2, v ≤ 6 := fun v hv => by
    simpa using spill_upper hB hv
  have hmem : 6 ∈ spillLevels 2 := by
    have := spill_lower (n := 2) (by omega)
    rw [banks_W0_card_2] at this
    simpa using this
  exact le_antisymm (csSup_le ⟨0, Or.inl rfl⟩ hup) (le_csSup ⟨6, hup⟩ hmem)

private lemma highestSpill_lt2 {n : ℕ} (hn : n ≤ 1) : highestSpill n = 0 := by
  have hsub : spillLevels n = {0} := by
    ext v
    simp only [spillLevels, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨h, W, _, ⟨x, x', y, y', hx1, hx2, hy1, hy2, rfl⟩, ⟨hne, _⟩⟩)
      · rfl
      · exfalso
        have hemp : Icc (min x x') (max x x') = ∅ := by
          rw [hx1, hx2]; exact Icc_eq_empty (by omega)
        have hemp2 : Icc (min y y') (max y y') = ∅ := by
          rw [hy1, hy2]; exact Icc_eq_empty (by omega)
        simp [hemp, hemp2] at hne
    · intro hv; exact Or.inl hv
  simp [highestSpill, hsub]

theorem OMA.solution : type_of% @OMA.S_oeis_a285766.main := by
  have h1 : ∀ n : ℕ, 2 < n → (highestSpill n : ℤ) = (n : ℤ) ^ 2 - 2 * n + 7 :=
    fun n hn => highestSpill_ge3 hn
  have h2 : ∀ n : ℕ, 5 < n → (highestSpill n : ℤ) =
      3 * (highestSpill (n - 1) : ℤ) - 3 * (highestSpill (n - 2) : ℤ) + highestSpill (n - 3) := by
    intro n hn
    rw [h1 n (by omega), h1 (n - 1) (by omega), h1 (n - 2) (by omega), h1 (n - 3) (by omega)]
    push_cast [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
    ring
  refine ⟨h1, h2, ?_⟩
  ext k
  have h0 : highestSpill 0 = 0 := highestSpill_lt2 (by omega)
  have h1' : highestSpill 1 = 0 := highestSpill_lt2 (by omega)
  have h2' : highestSpill 2 = 6 := highestSpill_2
  have h3' : (highestSpill 3 : ℤ) = 10 := by simpa using h1 3 (by omega)
  have h4' : (highestSpill 4 : ℤ) = 15 := by simpa using h1 4 (by omega)
  have h5' : (highestSpill 5 : ℤ) = 22 := by simpa using h1 5 (by omega)
  have hexp : (1 - X : Series) ^ 3 = 1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3 := by
    simp only [map_ofNat, pow_one]
    ring
  have hrhs : X ^ 2 * (6 - 8 * X + 3 * X ^ 2 + X ^ 3 : Series) =
      C 6 * X ^ 2 - C 8 * X ^ 3 + C 3 * X ^ 4 + X ^ 5 := by
    simp only [map_ofNat]
    ring
  rw [hexp, hrhs]
  have hc : ∀ m : ℕ,
      (series highestSpill * (1 - C 3 * X ^ 1 + C 3 * X ^ 2 - X ^ 3)).coeff m =
        (highestSpill m : ℤ) - (if 1 ≤ m then 3 * (highestSpill (m - 1) : ℤ) else 0) +
          (if 2 ≤ m then 3 * (highestSpill (m - 2) : ℤ) else 0) -
          (if 3 ≤ m then (highestSpill (m - 3) : ℤ) else 0) := by
    intro m
    have hmul_pow : ∀ d : ℕ,
        (series highestSpill * X ^ d).coeff m =
          if d ≤ m then (highestSpill (m - d) : ℤ) else 0 := by
      intro d
      rw [PowerSeries.coeff_mul]
      by_cases hdm : d ≤ m
      · rw [if_pos hdm, Finset.sum_eq_single (m - d, d)]
        · simp [series]
        · rintro ⟨a, b⟩ hab hne
          have hab' : a + b = m := by simpa using hab
          have hbd : b ≠ d := fun h => hne (by ext <;> omega)
          simp [PowerSeries.coeff_X_pow, hbd]
        · intro hmem
          exfalso
          apply hmem
          simpa using (show m - d + d = m by omega)
      · rw [if_neg hdm, Finset.sum_eq_zero]
        rintro ⟨a, b⟩ hab
        have hab' : a + b = m := by simpa using hab
        have hbd : b ≠ d := fun h => hdm (by omega)
        simp [PowerSeries.coeff_X_pow, hbd]
    have hmul_c_pow : ∀ (a : ℤ) (d : ℕ),
        (series highestSpill * (C a * X ^ d)).coeff m =
          if d ≤ m then a * (highestSpill (m - d) : ℤ) else 0 := by
      intro a d
      rw [← mul_assoc, mul_comm (series highestSpill) (C a), mul_assoc,
        PowerSeries.coeff_C_mul, hmul_pow d]
      split_ifs <;> simp
    simp only [mul_sub, mul_add, mul_one, map_sub, map_add, hmul_c_pow, hmul_pow]
    simp [series]
  have hrhs_coeff :
      (C 6 * X ^ 2 - C 8 * X ^ 3 + C 3 * X ^ 4 + X ^ 5 : Series).coeff k =
        (if k = 2 then (6 : ℤ) else 0) - (if k = 3 then 8 else 0) +
          (if k = 4 then 3 else 0) + (if k = 5 then 1 else 0) := by
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow]
  rw [hc k, hrhs_coeff]
  rcases k with _ | _ | _ | _ | _ | _ | k'
  · simp [h0]
  · simp [h0, h1']
  · simp [h0, h1', h2']
  · simp [h0, h1', h2', h3']
  · simp [h1', h2', h3', h4']
  · simp [h2', h3', h4', h5']
  · have hrec := h2 (k' + 6) (by omega)
    have h1m : 1 ≤ k' + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    have h2m : 2 ≤ k' + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    have h3m : 3 ≤ k' + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    have hn2 : k' + 1 + 1 + 1 + 1 + 1 + 1 ≠ 2 := by omega
    have hn3 : k' + 1 + 1 + 1 + 1 + 1 + 1 ≠ 3 := by omega
    have hn4 : k' + 1 + 1 + 1 + 1 + 1 + 1 ≠ 4 := by omega
    have hn5 : k' + 1 + 1 + 1 + 1 + 1 + 1 ≠ 5 := by omega
    simp only [h1m, h2m, h3m, ite_true, hn2, hn3, hn4, hn5, ite_false]
    have heq : k' + 1 + 1 + 1 + 1 + 1 + 1 = k' + 6 := by omega
    rw [heq]
    omega
