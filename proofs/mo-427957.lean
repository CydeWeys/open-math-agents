import OMAStatements.S_mo_427957

namespace OMA.S_mo_427957.Proof

abbrev F3 := Fin 3
abbrev K := F3 × F3

def allK : List K :=
  (List.finRange 3).flatMap fun a =>
    (List.finRange 3).map fun b => (a, b)

def inv3 (x : F3) : F3 := if x = 1 then 1 else 2

def hallMul (x y : K) : K :=
  if y.2 = 0 then (x.1 * y.1, x.2 * y.1)
  else (x.1 * y.1 - x.2 * (y.1 * y.1 + 1) * inv3 y.2, x.1 * y.2 - x.2 * y.1)

def hallDiv (b a : K) : K :=
  (allK.find? fun m => decide (hallMul a m = b)).getD (0, 0)

def hallSolveX (m₁ m₂ d : K) : K :=
  (allK.find? fun x => decide (hallMul x m₁ - hallMul x m₂ = d)).getD (0, 0)

lemma hallMul_zero_left (m : K) : hallMul (0 : K) m = 0 := by
  revert m
  decide

lemma hallMul_right_distrib (x y z : K) :
    hallMul (x + y) z = hallMul x z + hallMul y z := by
  revert x y z
  decide

lemma hallMul_hallDiv (a b : K) (ha : a ≠ 0) :
    hallMul a (hallDiv b a) = b := by
  revert a b
  decide

lemma hallMul_left_inj (a m₁ m₂ : K) (ha : a ≠ 0) :
    hallMul a m₁ = hallMul a m₂ → m₁ = m₂ := by
  revert a m₁ m₂
  decide

lemma hallMul_solveX (m₁ m₂ d : K) (hm : m₁ ≠ m₂) :
    hallMul (hallSolveX m₁ m₂ d) m₁ - hallMul (hallSolveX m₁ m₂ d) m₂ = d := by
  revert m₁ m₂ d
  decide

lemma hallMul_sub_left (x₁ x₂ m : K) :
    hallMul x₁ m - hallMul x₂ m = hallMul (x₁ - x₂) m := by
  have hneg : hallMul (-x₂) m = -hallMul x₂ m := by
    have h0 : hallMul (-x₂ + x₂) m = hallMul (-x₂) m + hallMul x₂ m :=
      hallMul_right_distrib (-x₂) x₂ m
    rw [neg_add_cancel, hallMul_zero_left] at h0
    exact eq_neg_of_add_eq_zero_left h0.symm
  rw [sub_eq_add_neg, sub_eq_add_neg, hallMul_right_distrib, hneg]

lemma hallMul_sub_inj {x₁ x₂ m₁ m₂ : K} (hx : x₁ ≠ x₂)
    (heq : hallMul x₁ m₁ - hallMul x₂ m₁ = hallMul x₁ m₂ - hallMul x₂ m₂) : m₁ = m₂ := by
  rw [hallMul_sub_left, hallMul_sub_left] at heq
  exact hallMul_left_inj (x₁ - x₂) m₁ m₂ (sub_ne_zero.mpr hx) heq

inductive Pt : Type
  | aff (x y : K)
  | slope (m : K)
  | inf
  deriving DecidableEq, Fintype

inductive Ln : Type
  | nonvert (m b : K)
  | vert (c : K)
  | inf
  deriving DecidableEq, Fintype

def inc : Pt → Ln → Prop
  | Pt.aff x y, Ln.nonvert m b => y = hallMul x m + b
  | Pt.aff x _, Ln.vert c => x = c
  | Pt.slope m, Ln.nonvert m' _ => m = m'
  | Pt.slope _, Ln.inf => True
  | Pt.inf, Ln.vert _ => True
  | Pt.inf, Ln.inf => True
  | _, _ => False

instance : Membership Pt Ln := ⟨fun l p => inc p l⟩

lemma mem_iff (p : Pt) (l : Ln) : p ∈ l ↔ inc p l := Iff.rfl

instance (p : Pt) (l : Ln) : Decidable (p ∈ l) := by
  rw [mem_iff]
  cases p <;> cases l <;> simp [inc] <;> infer_instance

lemma mem_nonvert_iff (p : Pt) (m b : K) :
    p ∈ Ln.nonvert m b ↔ (∃ x y, p = Pt.aff x y ∧ y = hallMul x m + b) ∨ p = Pt.slope m := by
  rw [mem_iff]
  cases p <;> simp [inc]

lemma mem_vert_iff (p : Pt) (c : K) :
    p ∈ Ln.vert c ↔ (∃ y, p = Pt.aff c y) ∨ p = Pt.inf := by
  rw [mem_iff]
  cases p <;> simp [inc]

lemma mem_inf_iff (p : Pt) :
    p ∈ Ln.inf ↔ (∃ m, p = Pt.slope m) ∨ p = Pt.inf := by
  rw [mem_iff]
  cases p <;> simp [inc]

def mkPt {l₁ l₂ : Ln} (_ : l₁ ≠ l₂) : Pt :=
  match l₁, l₂ with
  | Ln.nonvert m₁ b₁, Ln.nonvert m₂ b₂ =>
    if m₁ = m₂ then Pt.slope m₁
    else
      let x := hallSolveX m₁ m₂ (b₂ - b₁)
      Pt.aff x (hallMul x m₁ + b₁)
  | Ln.nonvert m b, Ln.vert c => Pt.aff c (hallMul c m + b)
  | Ln.vert c, Ln.nonvert m b => Pt.aff c (hallMul c m + b)
  | Ln.nonvert m _, Ln.inf => Pt.slope m
  | Ln.inf, Ln.nonvert m _ => Pt.slope m
  | Ln.vert _, Ln.vert _ => Pt.inf
  | Ln.vert _, Ln.inf => Pt.inf
  | Ln.inf, Ln.vert _ => Pt.inf
  | Ln.inf, Ln.inf => Pt.inf

lemma mkPt_ax {l₁ l₂ : Ln} (h : l₁ ≠ l₂) : mkPt h ∈ l₁ ∧ mkPt h ∈ l₂ := by
  cases l₁ with
  | nonvert m₁ b₁ =>
    cases l₂ with
    | nonvert m₂ b₂ =>
      dsimp [mkPt]
      split_ifs with hm
      · subst hm
        simp [mem_iff, inc]
      · have hs := hallMul_solveX m₁ m₂ (b₂ - b₁) hm
        refine ⟨by simp [mem_iff, inc], ?_⟩
        rw [mem_iff, inc]
        set x := hallSolveX m₁ m₂ (b₂ - b₁)
        calc
          hallMul x m₁ + b₁ = hallMul x m₂ + (hallMul x m₁ - hallMul x m₂) + b₁ := by abel
          _ = hallMul x m₂ + (b₂ - b₁) + b₁ := by rw [hs]
          _ = hallMul x m₂ + b₂ := by abel
    | vert c => simp [mkPt, mem_iff, inc]
    | inf => simp [mkPt, mem_iff, inc]
  | vert c₁ =>
    cases l₂ with
    | nonvert m b => simp [mkPt, mem_iff, inc]
    | vert c₂ => simp [mkPt, mem_iff, inc]
    | inf => simp [mkPt, mem_iff, inc]
  | inf =>
    cases l₂ with
    | nonvert m b => simp [mkPt, mem_iff, inc]
    | vert c => simp [mkPt, mem_iff, inc]
    | inf => exact absurd rfl h

def mkLn {p₁ p₂ : Pt} (_ : p₁ ≠ p₂) : Ln :=
  match p₁, p₂ with
  | Pt.aff x₁ y₁, Pt.aff x₂ y₂ =>
    if x₁ = x₂ then Ln.vert x₁
    else
      let m := hallDiv (y₁ - y₂) (x₁ - x₂)
      Ln.nonvert m (y₁ - hallMul x₁ m)
  | Pt.aff x y, Pt.slope m => Ln.nonvert m (y - hallMul x m)
  | Pt.slope m, Pt.aff x y => Ln.nonvert m (y - hallMul x m)
  | Pt.aff x _, Pt.inf => Ln.vert x
  | Pt.inf, Pt.aff x _ => Ln.vert x
  | Pt.slope _, Pt.slope _ => Ln.inf
  | Pt.slope _, Pt.inf => Ln.inf
  | Pt.inf, Pt.slope _ => Ln.inf
  | Pt.inf, Pt.inf => Ln.inf

lemma mkLn_ax {p₁ p₂ : Pt} (h : p₁ ≠ p₂) : p₁ ∈ mkLn h ∧ p₂ ∈ mkLn h := by
  cases p₁ with
  | aff x₁ y₁ =>
    cases p₂ with
    | aff x₂ y₂ =>
      dsimp [mkLn]
      split_ifs with hx
      · subst hx
        simp [mem_iff, inc]
      · have hd := hallMul_hallDiv (x₁ - x₂) (y₁ - y₂) (sub_ne_zero.mpr hx)
        set m := hallDiv (y₁ - y₂) (x₁ - x₂)
        refine ⟨by simp [mem_iff, inc], ?_⟩
        rw [mem_iff, inc]
        rw [← hallMul_sub_left] at hd
        calc
          y₂ = y₁ - (y₁ - y₂) := by abel
          _ = y₁ - (hallMul x₁ m - hallMul x₂ m) := by rw [hd]
          _ = hallMul x₂ m + (y₁ - hallMul x₁ m) := by abel
    | slope m => simp [mkLn, mem_iff, inc]
    | inf => simp [mkLn, mem_iff, inc]
  | slope m₁ =>
    cases p₂ with
    | aff x y => simp [mkLn, mem_iff, inc]
    | slope m₂ => simp [mkLn, mem_iff, inc]
    | inf => simp [mkLn, mem_iff, inc]
  | inf =>
    cases p₂ with
    | aff x y => simp [mkLn, mem_iff, inc]
    | slope m => simp [mkLn, mem_iff, inc]
    | inf => exact absurd rfl h

lemma eq_or_eq_ax {p₁ p₂ : Pt} {l₁ l₂ : Ln}
    (h₁₁ : p₁ ∈ l₁) (h₂₁ : p₂ ∈ l₁) (h₁₂ : p₁ ∈ l₂) (h₂₂ : p₂ ∈ l₂) :
    p₁ = p₂ ∨ l₁ = l₂ := by
  by_cases hp : p₁ = p₂
  · exact Or.inl hp
  · right
    rw [mem_iff] at h₁₁ h₂₁ h₁₂ h₂₂
    cases l₁ with
    | nonvert m₁ b₁ =>
      cases l₂ with
      | nonvert m₂ b₂ =>
        cases p₁ with
        | aff x₁ y₁ =>
          cases p₂ with
          | aff x₂ y₂ =>
            simp only [inc] at h₁₁ h₂₁ h₁₂ h₂₂
            have hx : x₁ ≠ x₂ := by
              intro hxeq
              subst hxeq
              apply hp
              rw [h₁₁, h₂₁]
            have hm : m₁ = m₂ := by
              apply hallMul_sub_inj hx
              calc
                hallMul x₁ m₁ - hallMul x₂ m₁ = (y₁ - b₁) - (y₂ - b₁) := by rw [h₁₁, h₂₁]; abel
                _ = (y₁ - b₂) - (y₂ - b₂) := by abel
                _ = hallMul x₁ m₂ - hallMul x₂ m₂ := by rw [h₁₂, h₂₂]; abel
            subst hm
            have hb : b₁ = b₂ := add_left_cancel (h₁₁.symm.trans h₁₂)
            subst hb
            rfl
          | slope m =>
            simp only [inc] at h₁₁ h₂₁ h₁₂ h₂₂
            subst h₂₁ h₂₂
            have hb : b₁ = b₂ := add_left_cancel (h₁₁.symm.trans h₁₂)
            subst hb
            rfl
          | inf => simp [inc] at h₂₁
        | slope m =>
          cases p₂ with
          | aff x₂ y₂ =>
            simp only [inc] at h₁₁ h₂₁ h₁₂ h₂₂
            subst h₁₁ h₁₂
            have hb : b₁ = b₂ := add_left_cancel (h₂₁.symm.trans h₂₂)
            subst hb
            rfl
          | slope m' =>
            simp only [inc] at h₁₁ h₂₁
            exact absurd (congrArg Pt.slope (h₁₁.trans h₂₁.symm)) hp
          | inf => simp [inc] at h₂₁
        | inf => simp [inc] at h₁₁
      | vert c =>
        cases p₁ with
        | aff x₁ y₁ =>
          cases p₂ with
          | aff x₂ y₂ =>
            simp only [inc] at h₁₁ h₂₁ h₁₂ h₂₂
            have hx : x₁ = x₂ := h₁₂.trans h₂₂.symm
            subst hx
            exact absurd (congrArg (Pt.aff x₁) (h₁₁.trans h₂₁.symm)) hp
          | slope m => simp [inc] at h₂₂
          | inf => simp [inc] at h₂₁
        | slope m => simp [inc] at h₁₂
        | inf => simp [inc] at h₁₁
      | inf =>
        cases p₁ <;> cases p₂ <;> simp [inc] at h₁₁ h₂₁ h₁₂ h₂₂
        · exact absurd (congrArg Pt.slope (h₁₁.trans h₂₁.symm)) hp
    | vert c₁ =>
      cases l₂ with
      | nonvert m b =>
        cases p₁ with
        | aff x₁ y₁ =>
          cases p₂ with
          | aff x₂ y₂ =>
            simp only [inc] at h₁₁ h₂₁ h₁₂ h₂₂
            have hx : x₁ = x₂ := h₁₁.trans h₂₁.symm
            subst hx
            exact absurd (congrArg (Pt.aff x₁) (h₁₂.trans h₂₂.symm)) hp
          | slope m' => simp [inc] at h₂₁
          | inf => simp [inc] at h₂₂
        | slope m' => simp [inc] at h₁₁
        | inf => simp [inc] at h₁₂
      | vert c₂ =>
        cases p₁ with
        | aff x₁ y₁ =>
          simp only [inc] at h₁₁ h₁₂
          subst h₁₁ h₁₂; rfl
        | slope _ => simp [inc] at h₁₁
        | inf =>
          cases p₂ with
          | aff x₂ y₂ =>
            simp only [inc] at h₂₁ h₂₂
            subst h₂₁ h₂₂; rfl
          | slope _ => simp [inc] at h₂₁
          | inf => exact absurd rfl hp
      | inf =>
        cases p₁ <;> cases p₂ <;> simp [inc] at h₁₁ h₂₁ h₁₂ h₂₂
        · exact absurd rfl hp
    | inf =>
      cases l₂ with
      | nonvert m b =>
        cases p₁ <;> cases p₂ <;> simp [inc] at h₁₁ h₂₁ h₁₂ h₂₂
        · exact absurd (congrArg Pt.slope (h₁₂.trans h₂₂.symm)) hp
      | vert c =>
        cases p₁ <;> cases p₂ <;> simp [inc] at h₁₁ h₂₁ h₁₂ h₂₂
        · exact absurd rfl hp
      | inf => rfl

lemma exists_pt_ax (l : Ln) : ∃ p : Pt, p ∉ l := by
  cases l with
  | nonvert m b => exact ⟨Pt.inf, by simp [mem_iff, inc]⟩
  | vert c => exact ⟨Pt.slope 0, by simp [mem_iff, inc]⟩
  | inf => exact ⟨Pt.aff 0 0, by simp [mem_iff, inc]⟩

lemma exists_ln_ax (p : Pt) : ∃ l : Ln, p ∉ l := by
  cases p with
  | aff x y => exact ⟨Ln.inf, by simp [mem_iff, inc]⟩
  | slope m => exact ⟨Ln.vert 0, by simp [mem_iff, inc]⟩
  | inf => exact ⟨Ln.nonvert 0 0, by simp [mem_iff, inc]⟩

instance : Configuration.HasPoints Pt Ln where
  exists_point := exists_pt_ax
  exists_line := exists_ln_ax
  eq_or_eq := eq_or_eq_ax
  mkPoint := mkPt
  mkPoint_ax := mkPt_ax

instance : Configuration.ProjectivePlane Pt Ln where
  mkLine := mkLn
  mkLine_ax := mkLn_ax
  exists_config := by
    refine ⟨Pt.aff (0, 1) (1, 0), Pt.aff (1, 0) (0, 0), Pt.aff (1, 0) (1, 0),
      Ln.vert (0, 1), Ln.vert (1, 0), Ln.nonvert (0, 0) (0, 0), ?_⟩
    decide

lemma failsDesargues_hall : failsDesargues (fun (p : Pt) (l : Ln) => p ∈ l) := by
  refine ⟨⟨![Pt.aff (2, 1) (2, 2), Pt.aff (2, 1) (1, 1), Pt.aff (1, 1) (1, 1)], by decide⟩,
    ⟨![Pt.aff (1, 1) (2, 1), Pt.aff (1, 0) (0, 2), Pt.aff (1, 0) (1, 0)], by decide⟩,
    ⟨![Ln.nonvert (0, 0) (1, 1), Ln.nonvert (1, 1) (2, 1), Ln.vert (2, 1)], by decide⟩,
    ⟨![Ln.vert (1, 0), Ln.nonvert (2, 1) (2, 2), Ln.nonvert (1, 2) (2, 0)], by decide⟩,
    ⟨![Ln.nonvert (0, 1) (0, 0), Ln.nonvert (0, 2) (0, 0), Ln.nonvert (1, 0) (0, 0)], by decide⟩,
    Pt.aff (0, 0) (0, 0),
    ⟨![Pt.aff (1, 0) (1, 1), Pt.aff (0, 1) (0, 0), Pt.aff (2, 1) (0, 0)], by decide⟩,
    ?_⟩
  decide

lemma inf_desargues (a b : Fin 3 → Pt) (s t c : Fin 3 → Ln) (d : Fin 3 → Pt)
    (has : ∀ i j, a i ∈ s j ↔ i ≠ j)
    (hbt : ∀ i j, b i ∈ t j ↔ i ≠ j)
    (hinc : ∀ i, Pt.inf ≠ a i ∧ Pt.inf ≠ b i ∧ a i ≠ b i ∧ Pt.inf ∈ c i ∧
      a i ∈ c i ∧ b i ∈ c i ∧ s i ≠ t i ∧ d i ∈ s i ∧ d i ∈ t i)
    (hc_ne : c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2)
    (hc_ninf : ∀ i, c i ≠ Ln.inf)
    (hd1 : d 1 ∈ Ln.inf) (hd2 : d 2 ∈ Ln.inf) :
    d 0 ∈ Ln.inf := by
  have extract_vert : ∀ i, ∃ x y y', c i = Ln.vert x ∧ a i = Pt.aff x y ∧ b i = Pt.aff x y' := by
    intro i
    have hci_inf := (hinc i).2.2.2.1
    cases hci : c i with
    | nonvert m u => rw [hci, mem_iff] at hci_inf; simp [inc] at hci_inf
    | inf => exact absurd hci (hc_ninf i)
    | vert x =>
      have hai := (hinc i).2.2.2.2.1
      have hbi := (hinc i).2.2.2.2.2.1
      rw [hci] at hai hbi
      rcases (mem_vert_iff (a i) x).mp hai with ⟨y, hy⟩ | ha_inf
      · rcases (mem_vert_iff (b i) x).mp hbi with ⟨y', hy'⟩ | hb_inf
        · exact ⟨x, y, y', rfl, hy, hy'⟩
        · exact absurd hb_inf.symm (hinc i).2.1
      · exact absurd ha_inf.symm (hinc i).1
  obtain ⟨x0, y0, y0', hc0, ha0, hb0⟩ := extract_vert 0
  obtain ⟨x1, y1, y1', hc1, ha1, hb1⟩ := extract_vert 1
  obtain ⟨x2, y2, y2', hc2, ha2, hb2⟩ := extract_vert 2
  have hx01 : x0 ≠ x1 := fun h => hc_ne.1 (by rw [hc0, hc1, h])
  have hx12 : x1 ≠ x2 := fun h => hc_ne.2.1 (by rw [hc1, hc2, h])
  have hx02 : x0 ≠ x2 := fun h => hc_ne.2.2 (by rw [hc0, hc2, h])
  have line_aff : ∀ {xi xj yi yj : K} {l : Ln},
      xi ≠ xj → Pt.aff xi yi ∈ l → Pt.aff xj yj ∈ l →
      ∃ m u, l = Ln.nonvert m u ∧ yi = hallMul xi m + u ∧ yj = hallMul xj m + u := by
    intro xi xj yi yj l hne hi hj
    rw [mem_iff] at hi hj
    cases l with
    | nonvert m u =>
      simp only [inc] at hi hj
      exact ⟨m, u, rfl, hi, hj⟩
    | vert z =>
      simp only [inc] at hi hj
      exact absurd (hi.trans hj.symm) hne
    | inf => simp [inc] at hi
  have par_shift : ∀ {xi xj yi yj yi' yj' : K} {ls lt : Ln} {dp : Pt},
      xi ≠ xj → Pt.aff xi yi ∈ ls → Pt.aff xj yj ∈ ls →
      Pt.aff xi yi' ∈ lt → Pt.aff xj yj' ∈ lt →
      dp ∈ ls → dp ∈ lt → dp ∈ Ln.inf →
      yi' - yi = yj' - yj := by
    intro xi xj yi yj yi' yj' ls lt dp hne hsi hsj hti htj hds hdt hdinf
    obtain ⟨ms, us, hls, hyi, hyj⟩ := line_aff hne hsi hsj
    obtain ⟨mt, ut, hlt, hyi', hyj'⟩ := line_aff hne hti htj
    rw [hls, mem_iff] at hds
    rw [hlt, mem_iff] at hdt
    rcases (mem_inf_iff dp).mp hdinf with ⟨mp, hdp⟩ | hdp
    · subst hdp
      simp only [inc] at hds hdt
      subst hds hdt
      rw [hyi, hyj, hyi', hyj']
      abel
    · subst hdp
      simp [inc] at hds
  have h01 : y0' - y0 = y1' - y1 := by
    refine par_shift hx01 ?_ ?_ ?_ ?_ (hinc 2).2.2.2.2.2.2.2.1 (hinc 2).2.2.2.2.2.2.2.2 hd2
    · rw [← ha0]; exact (has 0 2).mpr (by decide)
    · rw [← ha1]; exact (has 1 2).mpr (by decide)
    · rw [← hb0]; exact (hbt 0 2).mpr (by decide)
    · rw [← hb1]; exact (hbt 1 2).mpr (by decide)
  have h02 : y0' - y0 = y2' - y2 := by
    refine par_shift hx02 ?_ ?_ ?_ ?_ (hinc 1).2.2.2.2.2.2.2.1 (hinc 1).2.2.2.2.2.2.2.2 hd1
    · rw [← ha0]; exact (has 0 1).mpr (by decide)
    · rw [← ha2]; exact (has 2 1).mpr (by decide)
    · rw [← hb0]; exact (hbt 0 1).mpr (by decide)
    · rw [← hb2]; exact (hbt 2 1).mpr (by decide)
  have h12 : y1' - y1 = y2' - y2 := h01.symm.trans h02
  obtain ⟨ms, us, hls, hy1, hy2⟩ := line_aff hx12
    (by rw [← ha1]; exact (has 1 0).mpr (by decide))
    (by rw [← ha2]; exact (has 2 0).mpr (by decide))
  obtain ⟨mt, ut, hlt, hy1', hy2'⟩ := line_aff hx12
    (by rw [← hb1]; exact (hbt 1 0).mpr (by decide))
    (by rw [← hb2]; exact (hbt 2 0).mpr (by decide))
  have hm_eq : ms = mt := by
    apply hallMul_sub_inj hx12
    calc
      hallMul x1 ms - hallMul x2 ms = (y1 - us) - (y2 - us) := by rw [hy1, hy2]; abel
      _ = y1 - y2 := by abel
      _ = (y1' - (y1' - y1)) - (y2' - (y2' - y2)) := by abel
      _ = y1' - y2' := by rw [h12]; abel
      _ = (y1' - ut) - (y2' - ut) := by abel
      _ = hallMul x1 mt - hallMul x2 mt := by rw [hy1', hy2']; abel
  subst hm_eq
  have hms : Pt.slope ms ∈ s 0 := by rw [hls, mem_iff]; simp [inc]
  have hmt : Pt.slope ms ∈ t 0 := by rw [hlt, mem_iff]; simp [inc]
  have hd_eq : d 0 = Pt.slope ms := by
    rcases eq_or_eq_ax (hinc 0).2.2.2.2.2.2.2.1 hms (hinc 0).2.2.2.2.2.2.2.2 hmt with h | h
    · exact h
    · exact absurd h (hinc 0).2.2.2.2.2.2.1
  rw [hd_eq, mem_iff]
  simp [inc]

def zeroWit (l : Ln) :
    (Pt × Pt × Pt × Pt × Pt × Pt × Ln × Ln × Ln × Ln × Ln × Ln × Ln × Ln × Ln × Pt × Pt × Pt) :=
  if l = Ln.nonvert (0, 0) (0, 0) then
    (Pt.aff (2, 1) (2, 2), Pt.aff (2, 1) (1, 1), Pt.aff (1, 1) (1, 1), Pt.aff (1, 1) (2, 1), Pt.aff (1, 0) (0, 2), Pt.aff (1, 0) (1, 0), Ln.nonvert (0, 0) (1, 1), Ln.nonvert (1, 1) (2, 1), Ln.vert (2, 1), Ln.vert (1, 0), Ln.nonvert (2, 1) (2, 2), Ln.nonvert (1, 2) (2, 0), Ln.nonvert (0, 1) (0, 0), Ln.nonvert (0, 2) (0, 0), Ln.nonvert (1, 0) (0, 0), Pt.aff (1, 0) (1, 1), Pt.aff (0, 1) (0, 0), Pt.aff (2, 1) (0, 0))
  else if l = Ln.nonvert (0, 1) (0, 0) then
    (Pt.aff (1, 1) (0, 0), Pt.aff (2, 1) (1, 1), Pt.aff (1, 1) (1, 1), Pt.aff (2, 2) (0, 0), Pt.aff (0, 2) (2, 0), Pt.aff (0, 2) (0, 2), Ln.nonvert (0, 0) (1, 1), Ln.vert (1, 1), Ln.nonvert (1, 1) (1, 0), Ln.vert (0, 2), Ln.nonvert (0, 2) (1, 2), Ln.nonvert (2, 0) (2, 2), Ln.nonvert (0, 0) (0, 0), Ln.nonvert (0, 2) (0, 0), Ln.nonvert (1, 0) (0, 0), Pt.aff (0, 2) (1, 1), Pt.aff (1, 1) (2, 1), Pt.aff (2, 0) (0, 2))
  else if l = Ln.nonvert (0, 2) (0, 0) then
    (Pt.aff (1, 1) (0, 0), Pt.aff (2, 1) (2, 2), Pt.aff (2, 1) (2, 1), Pt.aff (2, 2) (0, 0), Pt.aff (0, 2) (1, 0), Pt.aff (1, 1) (1, 1), Ln.vert (2, 1), Ln.nonvert (2, 1) (0, 1), Ln.nonvert (2, 2) (2, 0), Ln.nonvert (2, 2) (0, 1), Ln.nonvert (2, 0) (2, 2), Ln.nonvert (1, 0) (1, 1), Ln.nonvert (0, 0) (0, 0), Ln.nonvert (0, 1) (0, 0), Ln.nonvert (1, 0) (0, 0), Pt.aff (2, 1) (0, 0), Pt.aff (0, 2) (2, 0), Pt.aff (2, 0) (0, 1))
  else if l = Ln.nonvert (1, 0) (0, 0) then
    (Pt.aff (1, 1) (0, 0), Pt.aff (2, 1) (2, 2), Pt.aff (2, 1) (1, 1), Pt.aff (2, 2) (0, 0), Pt.aff (1, 1) (2, 1), Pt.aff (0, 1) (1, 0), Ln.vert (2, 1), Ln.nonvert (1, 1) (1, 0), Ln.nonvert (2, 2) (2, 0), Ln.nonvert (1, 1) (0, 1), Ln.nonvert (2, 1) (0, 2), Ln.nonvert (0, 2) (1, 2), Ln.nonvert (0, 0) (0, 0), Ln.nonvert (0, 1) (0, 0), Ln.nonvert (0, 2) (0, 0), Pt.aff (2, 1) (0, 2), Pt.aff (1, 2) (1, 2), Pt.aff (0, 2) (0, 2))
  else if l = Ln.nonvert (1, 1) (0, 0) then
    (Pt.aff (1, 1) (0, 0), Pt.aff (2, 1) (2, 2), Pt.aff (2, 1) (1, 1), Pt.aff (2, 2) (0, 0), Pt.aff (2, 2) (1, 2), Pt.aff (1, 2) (2, 2), Ln.vert (2, 1), Ln.nonvert (1, 1) (1, 0), Ln.nonvert (2, 2) (2, 0), Ln.nonvert (2, 0) (0, 1), Ln.nonvert (1, 1) (2, 0), Ln.vert (2, 2), Ln.nonvert (0, 0) (0, 0), Ln.nonvert (0, 1) (0, 0), Ln.nonvert (0, 2) (0, 0), Pt.aff (2, 1) (1, 0), Pt.slope (1, 1), Pt.aff (2, 2) (1, 0))
  else if l = Ln.nonvert (1, 2) (0, 0) then
    (Pt.aff (1, 1) (0, 0), Pt.aff (2, 1) (2, 2), Pt.aff (2, 1) (1, 1), Pt.aff (2, 2) (0, 0), Pt.aff (2, 0) (0, 2), Pt.slope (0, 2), Ln.vert (2, 1), Ln.nonvert (1, 1) (1, 0), Ln.nonvert (2, 2) (2, 0), Ln.nonvert (0, 2) (0, 1), Ln.nonvert (0, 2) (1, 2), Ln.nonvert (2, 0) (2, 2), Ln.nonvert (0, 0) (0, 0), Ln.nonvert (0, 1) (0, 0), Ln.nonvert (0, 2) (0, 0), Pt.aff (2, 1) (1, 2), Pt.aff (0, 1) (2, 2), Pt.aff (1, 0) (1, 2))
  else if l = Ln.nonvert (2, 0) (0, 0) then
    (Pt.aff (1, 1) (0, 0), Pt.aff (2, 1) (2, 2), Pt.aff (2, 1) (1, 1), Pt.aff (2, 2) (0, 0), Pt.aff (0, 1) (2, 0), Pt.aff (1, 1) (1, 2), Ln.vert (2, 1), Ln.nonvert (1, 1) (1, 0), Ln.nonvert (2, 2) (2, 0), Ln.nonvert (2, 2) (0, 2), Ln.nonvert (0, 1) (2, 1), Ln.nonvert (1, 2) (0, 1), Ln.nonvert (0, 0) (0, 0), Ln.nonvert (0, 1) (0, 0), Ln.nonvert (0, 2) (0, 0), Pt.aff (2, 1) (0, 1), Pt.aff (0, 2) (0, 1), Pt.aff (1, 2) (2, 1))
  else if l = Ln.nonvert (2, 1) (0, 0) then
    (Pt.aff (1, 1) (0, 0), Pt.aff (2, 1) (2, 2), Pt.aff (2, 1) (1, 1), Pt.aff (2, 2) (0, 0), Pt.slope (0, 1), Pt.aff (2, 0) (0, 1), Ln.vert (2, 1), Ln.nonvert (1, 1) (1, 0), Ln.nonvert (2, 2) (2, 0), Ln.nonvert (0, 1) (0, 2), Ln.nonvert (1, 0) (1, 1), Ln.nonvert (0, 1) (2, 1), Ln.nonvert (0, 0) (0, 0), Ln.nonvert (0, 1) (0, 0), Ln.nonvert (0, 2) (0, 0), Pt.aff (2, 1) (2, 1), Pt.aff (1, 0) (2, 1), Pt.aff (0, 1) (1, 1))
  else if l = Ln.nonvert (2, 2) (0, 0) then
    (Pt.aff (1, 1) (0, 0), Pt.aff (2, 1) (2, 2), Pt.aff (2, 1) (1, 1), Pt.aff (2, 2) (0, 0), Pt.aff (1, 2) (1, 1), Pt.aff (2, 2) (2, 1), Ln.vert (2, 1), Ln.nonvert (1, 1) (1, 0), Ln.nonvert (2, 2) (2, 0), Ln.nonvert (1, 0) (0, 2), Ln.vert (2, 2), Ln.nonvert (2, 2) (1, 0), Ln.nonvert (0, 0) (0, 0), Ln.nonvert (0, 1) (0, 0), Ln.nonvert (0, 2) (0, 0), Pt.aff (2, 1) (2, 0), Pt.aff (2, 2) (2, 0), Pt.slope (2, 2))
  else if l = Ln.vert (0, 0) then
    (Pt.aff (1, 1) (0, 0), Pt.aff (2, 1) (2, 2), Pt.aff (1, 1) (1, 2), Pt.aff (2, 2) (0, 0), Pt.aff (1, 0) (0, 1), Pt.aff (2, 2) (2, 1), Ln.nonvert (1, 0) (0, 1), Ln.vert (1, 1), Ln.nonvert (2, 2) (2, 0), Ln.nonvert (1, 2) (2, 2), Ln.vert (2, 2), Ln.nonvert (1, 1) (2, 0), Ln.nonvert (0, 0) (0, 0), Ln.nonvert (0, 1) (0, 0), Ln.nonvert (0, 2) (0, 0), Pt.aff (0, 2) (0, 0), Pt.inf, Pt.aff (0, 0) (2, 0))
  else
    (Pt.inf, Pt.inf, Pt.inf, Pt.inf, Pt.inf, Pt.inf, Ln.inf, Ln.inf, Ln.inf, Ln.inf, Ln.inf, Ln.inf, Ln.inf, Ln.inf, Ln.inf, Pt.inf, Pt.inf, Pt.inf)

lemma not_aut_inf_to_zero (e : Equiv.Perm Pt) (f : Equiv.Perm Ln)
    (hef : ∀ (p : Pt) (l : Ln), p ∈ l ↔ e p ∈ f l)
    (he0 : e Pt.inf = Pt.aff (0, 0) (0, 0)) : False := by
  let l₀ := f Ln.inf
  have hl₀ : Pt.aff (0, 0) (0, 0) ∈ l₀ := by
    rw [← he0]
    exact (hef Pt.inf Ln.inf).mp (by rw [mem_iff]; simp [inc])
  have hcheck : ∀ l : Ln, Pt.aff (0, 0) (0, 0) ∈ l →
      let w := zeroWit l
      let a := ![w.1, w.2.1, w.2.2.1]
      let b := ![w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1]
      let s := ![w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1]
      let t := ![w.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.1]
      let c := ![w.2.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      let d := ![w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      (∀ i j, a i ∈ s j ↔ i ≠ j) ∧
      (∀ i j, b i ∈ t j ↔ i ≠ j) ∧
      (∀ i, Pt.aff (0, 0) (0, 0) ≠ a i ∧ Pt.aff (0, 0) (0, 0) ≠ b i ∧ a i ≠ b i ∧
        Pt.aff (0, 0) (0, 0) ∈ c i ∧ a i ∈ c i ∧ b i ∈ c i ∧ s i ≠ t i ∧
        d i ∈ s i ∧ d i ∈ t i) ∧
      (c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 0 ≠ c 2) ∧
      (∀ i, c i ≠ l) ∧
      d 1 ∈ l ∧ d 2 ∈ l ∧ d 0 ∉ l := by
    decide
  rcases hcheck l₀ hl₀ with ⟨has, hbt, hinc, hcn, hcl, hd1, hd2, hd0⟩
  set w := zeroWit l₀
  have heff : ∀ (p : Pt) (l : Ln), e.symm p ∈ f.symm l ↔ p ∈ l := by
    intro p l
    have h := hef (e.symm p) (f.symm l)
    rwa [e.apply_symm_apply, f.apply_symm_apply] at h
  have hl₀_inf : f.symm l₀ = Ln.inf := f.symm_apply_apply Ln.inf
  have hd0_inf : e.symm w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ∈ Ln.inf := by
    refine inf_desargues
      (fun i => e.symm (![w.1, w.2.1, w.2.2.1] i))
      (fun i => e.symm (![w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1] i))
      (fun i => f.symm (![w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1] i))
      (fun i => f.symm (![w.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.1] i))
      (fun i => f.symm (![w.2.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] i))
      (fun i => e.symm (![w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] i))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j; rw [heff]; exact has i j
    · intro i j; rw [heff]; exact hbt i j
    · intro i
      have hi := hinc i
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; apply hi.1; rw [← he0, h, e.apply_symm_apply]
      · intro h; apply hi.2.1; rw [← he0, h, e.apply_symm_apply]
      · intro h; exact hi.2.2.1 (e.symm.injective h)
      · rw [← e.symm_apply_apply Pt.inf, he0, heff]; exact hi.2.2.2.1
      · rw [heff]; exact hi.2.2.2.2.1
      · rw [heff]; exact hi.2.2.2.2.2.1
      · intro h; exact hi.2.2.2.2.2.2.1 (f.symm.injective h)
      · rw [heff]; exact hi.2.2.2.2.2.2.2.1
      · rw [heff]; exact hi.2.2.2.2.2.2.2.2
    · refine ⟨fun h => hcn.1 (f.symm.injective h),
        fun h => hcn.2.1 (f.symm.injective h),
        fun h => hcn.2.2 (f.symm.injective h)⟩
    · intro i h
      apply hcl i
      have h' := congrArg f h
      simpa [l₀] using h'
    · rw [← hl₀_inf, heff]; exact hd1
    · rw [← hl₀_inf, heff]; exact hd2
  apply hd0
  rw [← hl₀_inf, heff] at hd0_inf
  exact hd0_inf

lemma solve (n : ℕ) (hn1 : 1 ≤ n) (hn3 : n ≤ 3) :
    ¬ (∀ (P L : Type) [Membership P L] [Finite P] [Finite L]
      [Configuration.ProjectivePlane P L],
      failsDesargues (fun (p : P) (l : L) => p ∈ l) →
      ∀ a b : Fin n ↪ P,
        noThreeCollinear (fun (p : P) (l : L) => p ∈ l) a →
        noThreeCollinear (fun (p : P) (l : L) => p ∈ l) b →
        ∃ (e : Equiv.Perm P) (f : Equiv.Perm L),
          (∀ (p : P) (l : L), p ∈ l ↔ e p ∈ f l) ∧ ∀ j, e (a j) = b j) := by
  intro hall
  have H := hall Pt Ln failsDesargues_hall
  let p0 : Pt := Pt.inf
  let p1 : Pt := Pt.aff (0, 0) (0, 0)
  let p2 : Pt := Pt.aff (1, 0) (0, 0)
  have h12 : ∀ (a b : Fin n ↪ Pt),
      noThreeCollinear (fun (p : Pt) (l : Ln) => p ∈ l) a →
      noThreeCollinear (fun (p : Pt) (l : Ln) => p ∈ l) b →
      a ⟨0, by omega⟩ = p0 → b ⟨0, by omega⟩ = p1 → False := by
    intro a b ha hb ha0 hb0
    obtain ⟨e, f, hef, heab⟩ := H a b ha hb
    apply not_aut_inf_to_zero e f hef
    change e p0 = p1
    rw [← ha0, ← hb0, heab ⟨0, by omega⟩]
  interval_cases n
  · refine h12 ⟨![p0], by decide⟩ ⟨![p1], by decide⟩
      (by unfold noThreeCollinear; decide) (by unfold noThreeCollinear; decide) rfl rfl
  · refine h12 ⟨![p0, p1], by decide⟩ ⟨![p1, p0], by decide⟩
      (by unfold noThreeCollinear; decide) (by unfold noThreeCollinear; decide) rfl rfl
  · refine h12 ⟨![p0, p1, p2], by decide⟩ ⟨![p1, p0, p2], by decide⟩
      (by unfold noThreeCollinear; decide) (by unfold noThreeCollinear; decide) rfl rfl

end OMA.S_mo_427957.Proof

theorem OMA.solution : type_of% @OMA.S_mo_427957.main := by
  intro n hn1 hn3
  exact OMA.S_mo_427957.Proof.solve n hn1 hn3
