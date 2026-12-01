import OMAStatements.S_mo_229246

open OMA.S_mo_229246

private inductive Apeiro : Type
  | bot : Apeiro
  | vert : ℤ → Apeiro
  | edge : ℤ → Apeiro
  | top : Apeiro
  deriving DecidableEq

private def apeiroRk : Apeiro → ℤ
  | .bot => -1
  | .vert _ => 0
  | .edge _ => 1
  | .top => 2

private def apeiroLe : Apeiro → Apeiro → Prop
  | .bot, _ => True
  | _, .top => True
  | .vert k, .vert m => k = m
  | .edge j, .edge l => j = l
  | .vert k, .edge j => k = j ∨ k = j + 1
  | _, _ => False

private instance : PartialOrder Apeiro where
  le := apeiroLe
  le_refl a := by cases a <;> simp [apeiroLe]
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp [apeiroLe] at hab hbc ⊢ <;>
      first | exact hab.trans hbc | (rw [hab]; exact hbc) | (rw [← hbc]; exact hab)
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp [apeiroLe] at hab hba ⊢ <;> simp [hab]

private lemma apeiro_lt_iff {a b : Apeiro} :
    a < b ↔ (a = .bot ∧ b ≠ .bot) ∨ (a ≠ .top ∧ b = .top) ∨
      (∃ k j : ℤ, a = .vert k ∧ b = .edge j ∧ (k = j ∨ k = j + 1)) := by
  constructor
  · rintro ⟨hab, hba⟩
    cases a <;> cases b <;> simp [apeiroLe] at hab hba
    · exact Or.inl ⟨rfl, by intro h; cases h⟩
    · exact Or.inl ⟨rfl, by intro h; cases h⟩
    · exact Or.inl ⟨rfl, by intro h; cases h⟩
    · exact absurd hab.symm hba
    · exact Or.inr (Or.inr ⟨_, _, rfl, rfl, hab⟩)
    · exact Or.inr (Or.inl ⟨(by intro h; cases h), rfl⟩)
    · exact absurd hab.symm hba
    · exact Or.inr (Or.inl ⟨(by intro h; cases h), rfl⟩)
  · rintro (⟨rfl, hb⟩ | ⟨ha, rfl⟩ | ⟨k, j, rfl, rfl, hkj⟩)
    · cases b <;> simp [LT.lt, apeiroLe] at hb ⊢
    · cases a <;> simp [LT.lt, apeiroLe] at ha ⊢
    · simp [LT.lt, apeiroLe, hkj]

private lemma apeiro_polytope : IsAbstractPolytope 2 apeiroRk where
  strictMono F G hFG := by
    rcases apeiro_lt_iff.1 hFG with ⟨rfl, hG⟩ | ⟨hF, rfl⟩ | ⟨k, j, rfl, rfl, _⟩
    · cases G <;> simp [apeiroRk] at hG ⊢
    · cases F <;> simp [apeiroRk] at hF ⊢
    · simp [apeiroRk]
  exists_least := ⟨.bot, rfl, fun x => by cases x <;> simp [LE.le, apeiroLe]⟩
  exists_greatest := ⟨.top, rfl, fun x => by cases x <;> simp [LE.le, apeiroLe]⟩
  no_gap F G hFG hgap := by
    rcases apeiro_lt_iff.1 hFG with ⟨rfl, hG⟩ | ⟨hF, rfl⟩ | ⟨k, j, rfl, rfl, _⟩
    · cases G with
      | bot => exact absurd rfl hG
      | vert k => simp [apeiroRk] at hgap
      | edge j =>
        refine ⟨.vert j, ?_, ?_⟩ <;> simp [apeiro_lt_iff]
      | top =>
        refine ⟨.vert 0, ?_, ?_⟩ <;> simp [apeiro_lt_iff]
    · cases F with
      | bot =>
        refine ⟨.vert 0, ?_, ?_⟩ <;> simp [apeiro_lt_iff]
      | vert k =>
        refine ⟨.edge k, ?_, ?_⟩ <;> simp [apeiro_lt_iff]
      | edge j => simp [apeiroRk] at hgap
      | top => exact absurd rfl hF
    · simp [apeiroRk] at hgap
  diamond F G hFG hdiam := by
    rcases apeiro_lt_iff.1 hFG with ⟨rfl, hG⟩ | ⟨hF, rfl⟩ | ⟨k, j, rfl, rfl, _⟩
    · cases G with
      | bot => exact absurd rfl hG
      | vert k => simp [apeiroRk] at hdiam
      | edge j =>
        refine ⟨.vert j, .vert (j + 1), by intro h; have := Apeiro.vert.inj h; omega, fun H => ?_⟩
        simp only [apeiro_lt_iff]
        constructor
        · rintro ⟨h1, h2⟩
          cases H with
          | bot | edge _ | top => simp at h1 h2
          | vert k =>
            simp at h2
            rcases h2 with rfl | rfl <;> simp
        · rintro (rfl | rfl) <;> simp
      | top => simp [apeiroRk] at hdiam
    · cases F with
      | bot => simp [apeiroRk] at hdiam
      | vert k =>
        refine ⟨.edge (k - 1), .edge k, by intro h; have := Apeiro.edge.inj h; omega, fun H => ?_⟩
        simp only [apeiro_lt_iff]
        constructor
        · rintro ⟨h1, h2⟩
          cases H with
          | bot | vert _ | top => simp at h1 h2
          | edge j =>
            simp at h1
            rcases h1 with rfl | rfl
            · right; rfl
            · left; ring_nf
        · rintro (rfl | rfl)
          · refine ⟨Or.inr (Or.inr ⟨k, k - 1, rfl, rfl, Or.inr (by omega)⟩), by simp⟩
          · refine ⟨Or.inr (Or.inr ⟨k, k, rfl, rfl, Or.inl rfl⟩), by simp⟩
      | edge j => simp [apeiroRk] at hdiam
      | top => exact absurd rfl hF
    · simp [apeiroRk] at hdiam
  strongly_connected F G hFG h3 A B hFA hAG hFB hBG := by
    have hFbot : F = .bot := by
      cases F <;> cases G <;> simp [apeiroRk] at h3 ⊢
    have hGtop : G = .top := by
      subst hFbot
      cases G <;> simp [apeiroRk] at h3 ⊢
    subst hFbot hGtop
    let step : Apeiro → Apeiro → Prop :=
      fun X Y => Apeiro.bot < Y ∧ Y < Apeiro.top ∧ (X ≤ Y ∨ Y ≤ X)
    let stepSym : Apeiro → Apeiro → Prop :=
      fun X Y => Apeiro.bot < X ∧ X < Apeiro.top ∧ step X Y
    have hto_step : ∀ {X Y}, Relation.ReflTransGen stepSym X Y → Relation.ReflTransGen step X Y := by
      intro X Y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih => exact ih.tail hbc.2.2
    have hrev : ∀ {X Y}, Relation.ReflTransGen stepSym X Y → Relation.ReflTransGen stepSym Y X := by
      intro X Y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact Relation.ReflTransGen.head ⟨hbc.2.2.1, hbc.2.2.2.1, hbc.1, hbc.2.1, hbc.2.2.2.2.symm⟩ ih
    have hvert_pos : ∀ k : ℕ, Relation.ReflTransGen stepSym (.vert 0) (.vert k) := by
      intro k
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        have h1 : stepSym (.vert k) (.edge k) :=
          ⟨by simp [apeiro_lt_iff], by simp [apeiro_lt_iff],
            by simp [apeiro_lt_iff], by simp [apeiro_lt_iff],
            Or.inl (by simp [LE.le, apeiroLe])⟩
        have h2 : stepSym (.edge k) (.vert ((k + 1 : ℕ) : ℤ)) :=
          ⟨by simp [apeiro_lt_iff], by simp [apeiro_lt_iff],
            by simp [apeiro_lt_iff], by simp [apeiro_lt_iff],
            Or.inr (by simp [LE.le, apeiroLe])⟩
        exact (ih.tail h1).tail h2
    have hvert_neg : ∀ k : ℕ, Relation.ReflTransGen stepSym (.vert 0) (.vert (-k)) := by
      intro k
      induction k with
      | zero => simpa using Relation.ReflTransGen.refl
      | succ k ih =>
        have h1 : stepSym (.vert (-k)) (.edge (-(k : ℤ) - 1)) :=
          ⟨by simp [apeiro_lt_iff], by simp [apeiro_lt_iff],
            by simp [apeiro_lt_iff], by simp [apeiro_lt_iff],
            Or.inl (by simp [LE.le, apeiroLe])⟩
        have h2 : stepSym (.edge (-(k : ℤ) - 1)) (.vert (-((k + 1 : ℕ) : ℤ))) :=
          ⟨by simp [apeiro_lt_iff], by simp [apeiro_lt_iff],
            by simp [apeiro_lt_iff], by simp [apeiro_lt_iff],
            Or.inr (by simp [LE.le, apeiroLe]; omega)⟩
        exact (ih.tail h1).tail h2
    have hvert : ∀ k : ℤ, Relation.ReflTransGen stepSym (.vert 0) (.vert k) := by
      intro k
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · exact hvert_pos n
      · exact hvert_neg n
    have hfrom0 : ∀ X : Apeiro, .bot < X → X < .top → Relation.ReflTransGen stepSym (.vert 0) X := by
      intro X h1 h2
      cases X with
      | bot => exact absurd h1 (lt_irrefl _)
      | top => exact absurd h2 (lt_irrefl _)
      | vert k => exact hvert k
      | edge j =>
        exact (hvert j).tail ⟨by simp [apeiro_lt_iff], by simp [apeiro_lt_iff],
          h1, h2, Or.inl (by simp [LE.le, apeiroLe])⟩
    exact hto_step ((hrev (hfrom0 A hFA hAG)).trans (hfrom0 B hFB hBG))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229246.main) := by
  intro hmain
  obtain ⟨r, s, hs0, hsr, hstep, heven, hodd⟩ :=
    hmain Apeiro 2 apeiroRk apeiro_polytope (le_refl 2) 0 (le_refl 0) (by decide)
      (.vert (-1)) (.vert 1) (.vert 0) rfl rfl rfl
      (by intro h; cases h) (by intro h; cases h)
  have hneg : ∀ j : ℕ, 2 * j ≤ r → ∃ k : ℤ, k < 0 ∧ s (2 * j) = .vert k := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨-1, by decide, hs0⟩
    | succ j ih =>
      intro hj
      obtain ⟨k, hk0, hkj⟩ := ih (by omega)
      have hodd1 := hodd (2 * j + 1) (by omega) ⟨j, by omega⟩
      have hev2 := heven (2 * (j + 1)) hj ⟨j + 1, by omega⟩
      have hcmp1 := hstep (2 * j) (by omega)
      have hcmp2 := hstep (2 * j + 1) (by omega)
      have hedge : ∃ e : ℤ, s (2 * j + 1) = .edge e := by
        cases h1 : s (2 * j + 1) with
        | bot => simp [h1, apeiroRk] at hodd1
        | vert _ => simp [h1, apeiroRk] at hodd1
        | edge e => exact ⟨e, rfl⟩
        | top => simp [h1, apeiroRk] at hodd1
      have hvert2 : ∃ b : ℤ, s (2 * (j + 1)) = .vert b := by
        cases h2 : s (2 * (j + 1)) with
        | bot => simp [h2, apeiroRk] at hev2
        | vert b => exact ⟨b, rfl⟩
        | edge _ => simp [h2, apeiroRk] at hev2
        | top => simp [h2, apeiroRk] at hev2
      obtain ⟨e, he⟩ := hedge
      obtain ⟨b, hb⟩ := hvert2
      have hno0 : ¬ (Apeiro.vert 0 ≤ .edge e) := by
        rw [← he]
        exact hodd1.2
      have he0 : 0 ≠ e ∧ 0 ≠ e + 1 := by
        constructor <;> intro h <;> apply hno0 <;> dsimp [LE.le, apeiroLe] <;> omega
      have hke : k = e ∨ k = e + 1 := by
        rw [hkj, he] at hcmp1
        rcases hcmp1 with h | h
        · simpa [LE.le, apeiroLe] using h
        · simp [LE.le, apeiroLe] at h
      have he_le : e ≤ -2 := by omega
      have hbe : b = e ∨ b = e + 1 := by
        have h2j2 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
        rw [he, h2j2, hb] at hcmp2
        rcases hcmp2 with h | h
        · simp [LE.le, apeiroLe] at h
        · simpa [LE.le, apeiroLe] using h
      refine ⟨b, by omega, hb⟩
  rcases Nat.even_or_odd r with ⟨j, rfl⟩ | hrodd
  · have h2j : 2 * j ≤ j + j := by omega
    obtain ⟨k, hk0, hkj⟩ := hneg j h2j
    have h2j' : j + j = 2 * j := by omega
    rw [h2j', hkj] at hsr
    cases hsr
    omega
  · have hrk := (hodd r (le_refl r) hrodd).1
    rw [hsr] at hrk
    simp [apeiroRk] at hrk
