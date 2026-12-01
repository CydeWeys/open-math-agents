import OMAStatements.S_mo_79355

namespace OMA.S_mo_79355

private def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := modPowAux fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private def allAux (f : ℕ → Bool) (fuel lo len : ℕ) : Bool :=
  match len with
  | 0 => true
  | 1 => f lo
  | _ =>
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      let half := len / 2
      allAux f fuel' lo half && allAux f fuel' (lo + half) (len - half)

private def countAux (f : ℕ → Bool) (fuel lo len : ℕ) : ℕ :=
  match len with
  | 0 => 0
  | 1 => if f lo then 1 else 0
  | _ =>
    match fuel with
    | 0 => 0
    | fuel' + 1 =>
      let half := len / 2
      countAux f fuel' lo half + countAux f fuel' (lo + half) (len - half)

private def hasSmallDiv (q : ℕ) : Bool :=
  !allAux (fun d => d < 2 || q ≤ d || q % d != 0) 5 0 23

private def okPrime (q : ℕ) : Bool :=
  let len := (q - 1) / 3
  let res := countAux (fun m => modPowAux 10 m (q / 2) q == 1) 8 1 len
  len < 2 * res

private theorem check_all_49 :
    allAux (fun k =>
      let q := 4 * k + 3
      k == 0 || hasSmallDiv q || okPrime q) 7 0 125 = true := by
  decide

private lemma modPowAux_spec (fuel a e m : ℕ) (he : e < 2 ^ fuel) (hm : 1 < m) :
    modPowAux fuel a e m = (a ^ e) % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simp at he; exact he
    subst he0
    simp [modPowAux, Nat.mod_eq_of_lt hm]
  | succ fuel' ih =>
    rw [modPowAux]
    by_cases he0 : e = 0
    · subst he0
      simp [Nat.mod_eq_of_lt hm]
    · simp only [he0, ↓reduceIte]
      have hhalf_lt : e / 2 < 2 ^ fuel' := by
        rw [pow_succ] at he
        omega
      have ih' := ih (e / 2) hhalf_lt
      set half := modPowAux fuel' a (e / 2) m
      have hsq : (half * half) % m = (a ^ (2 * (e / 2))) % m := by
        rw [ih', Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add, two_mul]
      by_cases he2 : e % 2 = 0
      · simp only [he2, ↓reduceIte, hsq]
        congr 2
        omega
      · simp only [he2, ↓reduceIte]
        rw [hsq, Nat.mod_mul_mod, ← pow_succ]
        congr 2
        omega

private lemma allAux_spec (fuel : ℕ) (f : ℕ → Bool) (lo len : ℕ) (hlen : len ≤ 2 ^ fuel)
    (hall : allAux f fuel lo len = true) :
    ∀ i, lo ≤ i → i < lo + len → f i = true := by
  induction fuel generalizing lo len with
  | zero =>
    have hle : len ≤ 1 := by simpa using hlen
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
    · intro i hlo hlt; omega
    · intro i hlo hlt
      have hi : i = lo := by omega
      subst hi
      simpa [allAux] using hall
  | succ fuel' ih =>
    rcases Nat.lt_trichotomy len 1 with h0 | rfl | hge2
    · have : len = 0 := by omega
      subst this
      intro i hlo hlt; omega
    · intro i hlo hlt
      have hi : i = lo := by omega
      subst hi
      simpa [allAux] using hall
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge2
      have h_unfold : allAux f (fuel' + 1) lo len =
          (allAux f fuel' lo (len / 2) && allAux f fuel' (lo + len / 2) (len - len / 2)) := by
        rw [hk]
        rfl
      rw [h_unfold, Bool.and_eq_true] at hall
      have h1_le : len / 2 ≤ 2 ^ fuel' := by
        rw [pow_succ] at hlen
        omega
      have h2_le : len - len / 2 ≤ 2 ^ fuel' := by
        rw [pow_succ] at hlen
        omega
      intro i hlo hlt
      by_cases hi : i < lo + len / 2
      · exact ih lo (len / 2) h1_le hall.1 i hlo hi
      · exact ih (lo + len / 2) (len - len / 2) h2_le hall.2 i (by omega) (by omega)

private lemma allAux_iff (fuel : ℕ) (f : ℕ → Bool) (lo len : ℕ) (hlen : len ≤ 2 ^ fuel) :
    allAux f fuel lo len = true ↔ ∀ i, lo ≤ i → i < lo + len → f i = true := by
  refine ⟨allAux_spec fuel f lo len hlen, ?_⟩
  induction fuel generalizing lo len with
  | zero =>
    intro h
    have hle : len ≤ 1 := by simpa using hlen
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
    · simp [allAux]
    · simpa [allAux] using h lo (le_refl _) (by omega)
  | succ fuel' ih =>
    intro h
    rcases Nat.lt_trichotomy len 1 with h0 | rfl | hge2
    · have : len = 0 := by omega
      subst this
      simp [allAux]
    · simpa [allAux] using h lo (le_refl _) (by omega)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge2
      have h_unfold : allAux f (fuel' + 1) lo len =
          (allAux f fuel' lo (len / 2) && allAux f fuel' (lo + len / 2) (len - len / 2)) := by
        rw [hk]
        rfl
      rw [h_unfold, Bool.and_eq_true]
      have h1_le : len / 2 ≤ 2 ^ fuel' := by rw [pow_succ] at hlen; omega
      have h2_le : len - len / 2 ≤ 2 ^ fuel' := by rw [pow_succ] at hlen; omega
      exact ⟨ih lo (len / 2) h1_le (fun i hi1 hi2 => h i hi1 (by omega)),
        ih (lo + len / 2) (len - len / 2) h2_le (fun i hi1 hi2 => h i (by omega) (by omega))⟩

private lemma countAux_spec (fuel : ℕ) (f : ℕ → Bool) (lo len : ℕ) (hlen : len ≤ 2 ^ fuel) :
    countAux f fuel lo len = ((Finset.Ico lo (lo + len)).filter (fun i => f i = true)).card := by
  have h1set : ∀ x, Finset.Ico x (x + 1) = {x} := fun x => by
    ext y; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  induction fuel generalizing lo len with
  | zero =>
    have hle : len ≤ 1 := by simpa using hlen
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
    · simp [countAux]
    · rw [countAux, h1set]
      by_cases hf : f lo = true <;> simp [Finset.filter_singleton, hf]
  | succ fuel' ih =>
    rcases Nat.lt_trichotomy len 1 with h0 | rfl | hge2
    · have : len = 0 := by omega
      subst this
      simp [countAux]
    · rw [countAux, h1set]
      by_cases hf : f lo = true <;> simp [Finset.filter_singleton, hf]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hge2
      have h_unfold : countAux f (fuel' + 1) lo len =
          countAux f fuel' lo (len / 2) + countAux f fuel' (lo + len / 2) (len - len / 2) := by
        rw [hk]
        rfl
      rw [h_unfold]
      have h1_le : len / 2 ≤ 2 ^ fuel' := by
        rw [pow_succ] at hlen
        omega
      have h2_le : len - len / 2 ≤ 2 ^ fuel' := by
        rw [pow_succ] at hlen
        omega
      rw [ih lo (len / 2) h1_le, ih (lo + len / 2) (len - len / 2) h2_le]
      have hsplit : Finset.Ico lo (lo + len) =
          Finset.Ico lo (lo + len / 2) ∪ Finset.Ico (lo + len / 2) (lo + len) :=
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
      have hdisj : Disjoint (Finset.Ico lo (lo + len / 2)) (Finset.Ico (lo + len / 2) (lo + len)) :=
        Finset.Ico_disjoint_Ico_consecutive lo (lo + len / 2) (lo + len)
      have hadd : lo + len / 2 + (len - len / 2) = lo + len := by omega
      rw [hadd, hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

end OMA.S_mo_79355

open OMA.S_mo_79355

theorem OMA.solution : type_of% @OMA.S_mo_79355.main := by
  intro q hq hmod hgt hlt
  have : Fact q.Prime := ⟨hq⟩
  set k := (q - 3) / 4
  have hqk : q = 4 * k + 3 := by omega
  have hk_lt : k < 125 := by omega
  have hk_ge : 1 ≤ k := by omega
  have hrow := allAux_spec 7 _ 0 125 (by norm_num) check_all_49 k (Nat.zero_le _) hk_lt
  rw [← hqk] at hrow
  have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
  have hndiv : hasSmallDiv q = false := by
    rw [hasSmallDiv, Bool.not_eq_false']
    rw [allAux_iff 5 _ 0 23 (by norm_num)]
    intro d _ _
    by_cases hd2 : d < 2
    · simp [hd2]
    · by_cases hdq : q ≤ d
      · simp [hdq]
      · simp only [hd2, hdq, decide_false, Bool.false_or, bne_iff_ne, ne_eq]
        intro hdvd
        have hdvd' : d ∣ q := Nat.dvd_of_mod_eq_zero hdvd
        rcases hq.eq_one_or_self_of_dvd d hdvd' with rfl | rfl <;> omega
  have hok : okPrime q = true := by
    simpa [hk0, hndiv] using hrow
  dsimp [okPrime] at hok
  set len := (q - 1) / 3
  have hlen_le : len ≤ 2 ^ 8 := by omega
  rw [countAux_spec 8 _ 1 len hlen_le] at hok
  classical
  have hm_iff : ∀ m, m < 1 + len ↔ 3 * m < q := fun m => by
    have : m < 1 + len ↔ m ≤ (q - 1) / 3 := by omega
    rw [this, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hres_set : (Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ IsSquare ((m : ℕ) : ZMod q)) =
      (Finset.Ico 1 (1 + len)).filter (fun m => IsSquare ((m : ℕ) : ZMod q)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hm1, _⟩, h3m, hsq⟩
      exact ⟨⟨hm1, (hm_iff m).mpr h3m⟩, hsq⟩
    · rintro ⟨⟨hm1, hmlt⟩, hsq⟩
      have h3m := (hm_iff m).mp hmlt
      exact ⟨⟨hm1, by omega⟩, h3m, hsq⟩
  have hnonres_set : (Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ ¬ IsSquare ((m : ℕ) : ZMod q)) =
      (Finset.Ico 1 (1 + len)).filter (fun m => ¬ IsSquare ((m : ℕ) : ZMod q)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hm1, _⟩, h3m, hsq⟩
      exact ⟨⟨hm1, (hm_iff m).mpr h3m⟩, hsq⟩
    · rintro ⟨⟨hm1, hmlt⟩, hsq⟩
      have h3m := (hm_iff m).mp hmlt
      exact ⟨⟨hm1, by omega⟩, h3m, hsq⟩
  have hres_eq : resCount q =
      ((Finset.Ico 1 (1 + len)).filter (fun m => (modPowAux 10 m (q / 2) q == 1) = true)).card := by
    rw [resCount]
    refine congrArg Finset.card ?_
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hm1, _⟩, h3m, hsq⟩
      have hm_lt : m < q := by omega
      have hm_ne : ((m : ℕ) : ZMod q) ≠ 0 := by
        intro hz
        rw [ZMod.natCast_eq_zero_iff] at hz
        exact absurd (Nat.le_of_dvd hm1 hz) (not_le_of_gt hm_lt)
      rw [ZMod.euler_criterion q hm_ne] at hsq
      have hcast : ((m : ℕ) : ZMod q) ^ (q / 2) = (((m ^ (q / 2) : ℕ) : ZMod q)) := by push_cast; rfl
      have h1cast : (1 : ZMod q) = ((1 : ℕ) : ZMod q) := by push_cast; rfl
      rw [hcast, h1cast, ZMod.natCast_eq_natCast_iff',
        ← modPowAux_spec 10 m (q / 2) q (by omega) (by omega),
        Nat.mod_eq_of_lt (by omega)] at hsq
      exact ⟨⟨hm1, (hm_iff m).mpr h3m⟩, beq_iff_eq.mpr hsq⟩
    · rintro ⟨⟨hm1, hmlt⟩, heq⟩
      have h3m := (hm_iff m).mp hmlt
      have hm_lt : m < q := by omega
      have hm_ne : ((m : ℕ) : ZMod q) ≠ 0 := by
        intro hz
        rw [ZMod.natCast_eq_zero_iff] at hz
        exact absurd (Nat.le_of_dvd hm1 hz) (not_le_of_gt hm_lt)
      have hsq : IsSquare ((m : ℕ) : ZMod q) := by
        rw [ZMod.euler_criterion q hm_ne]
        have hcast : ((m : ℕ) : ZMod q) ^ (q / 2) = (((m ^ (q / 2) : ℕ) : ZMod q)) := by push_cast; rfl
        have h1cast : (1 : ZMod q) = ((1 : ℕ) : ZMod q) := by push_cast; rfl
        rw [hcast, h1cast, ZMod.natCast_eq_natCast_iff',
          ← modPowAux_spec 10 m (q / 2) q (by omega) (by omega),
          Nat.mod_eq_of_lt (by omega)]
        exact beq_iff_eq.mp heq
      exact ⟨⟨hm1, hm_lt.le⟩, h3m, hsq⟩
  have hsum : resCount q + nonresCount q = len := by
    rw [resCount, nonresCount]
    have h1 : ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ IsSquare ((m : ℕ) : ZMod q))).card =
        ((Finset.Ico 1 (1 + len)).filter (fun m => IsSquare ((m : ℕ) : ZMod q))).card := by
      convert congrArg Finset.card hres_set
    have h2 : ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ ¬ IsSquare ((m : ℕ) : ZMod q))).card =
        ((Finset.Ico 1 (1 + len)).filter (fun m => ¬ IsSquare ((m : ℕ) : ZMod q))).card := by
      convert congrArg Finset.card hnonres_set
    have h12 := congrArg₂ (· + ·) h1 h2
    rw [Finset.card_filter_add_card_filter_not] at h12
    simp only [Nat.card_Ico] at h12
    convert h12
    omega
  rw [← hres_eq] at hok
  have hlt_res : len < 2 * resCount q := by simpa using hok
  omega
