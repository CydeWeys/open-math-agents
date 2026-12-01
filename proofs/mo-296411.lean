import OMAStatements.S_mo_296411

namespace OMA_mo_296411

open OMA.S_mo_296411

lemma mem_cube_iff (v : Fin 8 → ℤ) : v ∈ cube ↔ ∀ i, -2 ≤ v i ∧ v i ≤ 2 := by
  simp [cube, Fintype.mem_piFinset, Finset.mem_Icc]

noncomputable def rootsEven : Finset (Fin 8 → ℤ) :=
  roots.filter (fun v => ∀ i, Even (v i))

noncomputable def rootsOdd : Finset (Fin 8 → ℤ) :=
  roots.filter (fun v => ∀ i, Odd (v i))

lemma roots_eq_even_union_odd : roots = rootsEven ∪ rootsOdd := by
  ext v
  simp only [Finset.mem_union, rootsEven, rootsOdd, Finset.mem_filter, roots]
  tauto

lemma rootsEven_disjoint_odd : Disjoint rootsEven rootsOdd := by
  rw [Finset.disjoint_left]
  intro v he ho
  simp only [rootsEven, rootsOdd, Finset.mem_filter] at he ho
  exact Int.not_odd_iff_even.2 (he.2 0) (ho.2 0)

lemma mem_rootsOdd_iff (v : Fin 8 → ℤ) :
    v ∈ rootsOdd ↔ (∀ i, v i = 1 ∨ v i = -1) ∧ (∑ i, v i) % 4 = 0 := by
  simp only [rootsOdd, roots, Finset.mem_filter, mem_cube_iff]
  constructor
  · rintro ⟨⟨hc, _, hmod, _⟩, hodd⟩
    refine ⟨fun i => ?_, hmod⟩
    obtain ⟨hm2, hp2⟩ := hc i
    obtain ⟨k, hk⟩ := hodd i
    omega
  · rintro ⟨hpm, hmod⟩
    have hc : ∀ i, -2 ≤ v i ∧ v i ≤ 2 := fun i => by rcases hpm i with h | h <;> omega
    have hodd : ∀ i, Odd (v i) := fun i => by
      rcases hpm i with h | h
      · exact ⟨0, by omega⟩
      · exact ⟨-1, by omega⟩
    have hsq : ∑ i : Fin 8, v i ^ 2 = 8 := by
      have h1 : ∀ i : Fin 8, v i ^ 2 = 1 := fun i => by
        rcases hpm i with h | h <;> simp [h]
      simp [h1]
    exact ⟨⟨hc, Or.inr hodd, hmod, hsq⟩, hodd⟩

lemma fin_snoc_last7 (f : Fin 7 → ℤ) (a : ℤ) : (Fin.snoc f a : Fin 8 → ℤ) 7 = a :=
  Fin.snoc_last (α := fun _ => ℤ) a f

lemma fin_snoc_last6 (f : Fin 6 → ℤ) (a : ℤ) : (Fin.snoc f a : Fin 7 → ℤ) 6 = a :=
  Fin.snoc_last (α := fun _ => ℤ) a f

def toOdd (f : Fin 7 → Bool) : Fin 8 → ℤ :=
  Fin.snoc (fun j : Fin 7 => if f j then 1 else -1)
    (if (∑ j : Fin 7, (if f j then (1 : ℤ) else -1)) % 4 = 1 then -1 else 1)

lemma toOdd_mem (f : Fin 7 → Bool) : toOdd f ∈ rootsOdd := by
  rw [mem_rootsOdd_iff]
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [toOdd, Fin.snoc_last]
      split_ifs <;> simp
    · simp only [toOdd, Fin.snoc_castSucc]
      split_ifs <;> simp
  · have hsum : ∑ i : Fin 8, toOdd f i =
        (∑ j : Fin 7, (if f j then (1 : ℤ) else -1)) +
        (if (∑ j : Fin 7, (if f j then (1 : ℤ) else -1)) % 4 = 1 then -1 else 1) := by
      rw [Fin.sum_univ_castSucc]
      simp [toOdd, fin_snoc_last7]
    rw [hsum]
    set S : ℤ := ∑ j : Fin 7, (if f j then (1 : ℤ) else -1)
    have hmod2 : S % 2 = 1 := by
      have hterm : ∀ j : Fin 7, (if f j then (1 : ℤ) else -1) % 2 = 1 := fun j => by
        cases f j <;> norm_num
      have : S % 2 = (∑ j : Fin 7, (if f j then (1 : ℤ) else -1) % 2) % 2 := by
        rw [Finset.sum_int_mod]
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at this
      omega
    have h4 : S % 4 = 1 ∨ S % 4 = 3 := by omega
    rcases h4 with h4 | h4 <;> simp [h4] <;> omega

lemma toOdd_inj : Function.Injective toOdd := by
  intro f g hfg
  funext j
  have hj := congr_fun hfg j.castSucc
  simp only [toOdd, Fin.snoc_castSucc] at hj
  cases hf : f j <;> cases hg : g j <;> simp_all

lemma toOdd_surj {v : Fin 8 → ℤ} (hv : v ∈ rootsOdd) : ∃ f, toOdd f = v := by
  rw [mem_rootsOdd_iff] at hv
  refine ⟨fun j => decide (v j.castSucc = 1), ?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hsum : ∑ k : Fin 8, v k = (∑ j : Fin 7, v j.castSucc) + v 7 := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hpre : ∀ j : Fin 7, (if decide (v j.castSucc = 1) then (1 : ℤ) else -1) = v j.castSucc := by
      intro j
      rcases hv.1 j.castSucc with h | h <;> simp [h]
    simp only [toOdd, Fin.snoc_last, hpre]
    have hv7 := hv.1 7
    have hmod := hv.2
    rw [hsum] at hmod
    change (if (∑ j : Fin 7, v j.castSucc) % 4 = 1 then (-1 : ℤ) else 1) = v (Fin.last 7)
    change v (Fin.last 7) = 1 ∨ v (Fin.last 7) = -1 at hv7
    change ((∑ j : Fin 7, v j.castSucc) + v (Fin.last 7)) % 4 = 0 at hmod
    split_ifs <;> omega
  · simp only [toOdd, Fin.snoc_castSucc]
    rcases hv.1 j.castSucc with h | h <;> simp [h]

lemma rootsOdd_card : rootsOdd.card = 128 := by
  have hbij : rootsOdd.card = (Finset.univ : Finset (Fin 7 → Bool)).card := by
    symm
    refine Finset.card_bij (fun f _ => toOdd f) (fun f _ => toOdd_mem f)
      (fun f _ g _ h => toOdd_inj h) (fun v hv => ?_)
    obtain ⟨f, rfl⟩ := toOdd_surj hv
    exact ⟨f, Finset.mem_univ f, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_num

lemma lastNonzeroPos_of_odd {v : Fin 8 → ℤ} (hv : v ∈ rootsOdd) :
    lastNonzeroPos v ↔ v 7 = 1 := by
  rw [mem_rootsOdd_iff] at hv
  constructor
  · rintro ⟨i, hi_pos, hi_zero⟩
    by_cases hi7 : i = 7
    · subst hi7
      rcases hv.1 7 with h | h
      · exact h
      · omega
    · have hlt : i < 7 := lt_of_le_of_ne (Fin.le_last i) hi7
      have hz := hi_zero 7 hlt
      rcases hv.1 7 with h | h <;> omega
  · intro h7
    refine ⟨7, by omega, fun j hj => ?_⟩
    exact absurd hj (not_lt_of_ge (Fin.le_last j))

def toOddPos (f : Fin 6 → Bool) : Fin 8 → ℤ :=
  Fin.snoc
    (Fin.snoc (fun j : Fin 6 => if f j then 1 else -1)
      (if (∑ j : Fin 6, (if f j then (1 : ℤ) else -1)) % 4 = 0 then -1 else 1))
    1

lemma toOddPos_mem (f : Fin 6 → Bool) : toOddPos f ∈ rootsOdd.filter lastNonzeroPos := by
  rw [Finset.mem_filter]
  have hodd : toOddPos f ∈ rootsOdd := by
    rw [mem_rootsOdd_iff]
    constructor
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [toOddPos, fin_snoc_last7]
      · refine Fin.lastCases ?_ (fun j => ?_) i'
        · simp only [toOddPos, Fin.snoc_castSucc, Fin.snoc_last]
          split_ifs <;> simp
        · simp only [toOddPos, Fin.snoc_castSucc]
          split_ifs <;> simp
    · have hsum : ∑ i : Fin 8, toOddPos f i =
          (∑ j : Fin 6, (if f j then (1 : ℤ) else -1)) +
          (if (∑ j : Fin 6, (if f j then (1 : ℤ) else -1)) % 4 = 0 then -1 else 1) + 1 := by
        rw [Fin.sum_univ_castSucc]
        simp only [toOddPos, Fin.snoc_castSucc, Fin.snoc_last]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hsum]
      set S : ℤ := ∑ j : Fin 6, (if f j then (1 : ℤ) else -1)
      have hmod2 : S % 2 = 0 := by
        have hterm : ∀ j : Fin 6, (if f j then (1 : ℤ) else -1) % 2 = 1 := fun j => by
          cases f j <;> norm_num
        have : S % 2 = (∑ j : Fin 6, (if f j then (1 : ℤ) else -1) % 2) % 2 := by
          rw [Finset.sum_int_mod]
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] at this
        omega
      have h4 : S % 4 = 0 ∨ S % 4 = 2 := by omega
      rcases h4 with h4 | h4 <;> simp [h4] <;> omega
  refine ⟨hodd, (lastNonzeroPos_of_odd hodd).2 ?_⟩
  simp [toOddPos, fin_snoc_last7]

lemma toOddPos_inj : Function.Injective toOddPos := by
  intro f g hfg
  funext j
  have hj := congr_fun hfg j.castSucc.castSucc
  simp only [toOddPos, Fin.snoc_castSucc] at hj
  cases hf : f j <;> cases hg : g j <;> simp_all

lemma toOddPos_surj {v : Fin 8 → ℤ} (hv : v ∈ rootsOdd.filter lastNonzeroPos) :
    ∃ f, toOddPos f = v := by
  rw [Finset.mem_filter] at hv
  have hv7 : v 7 = 1 := (lastNonzeroPos_of_odd hv.1).1 hv.2
  rw [mem_rootsOdd_iff] at hv
  refine ⟨fun j => decide (v j.castSucc.castSucc = 1), ?_⟩
  ext i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · change toOddPos _ 7 = v 7
    rw [hv7]
    simp [toOddPos, fin_snoc_last7]
  · refine Fin.lastCases ?_ (fun j => ?_) i'
    · have hsum : ∑ k : Fin 8, v k = (∑ j : Fin 6, v j.castSucc.castSucc) + v 6 + v 7 := by
        rw [Fin.sum_univ_castSucc]
        have h7 : (Fin.last 7 : Fin 8) = 7 := rfl
        rw [h7, Fin.sum_univ_castSucc]
        rfl
      have hpre : ∀ j : Fin 6,
          (if decide (v j.castSucc.castSucc = 1) then (1 : ℤ) else -1) = v j.castSucc.castSucc :=
        fun j => by rcases hv.1.1 j.castSucc.castSucc with h | h <;> simp [h]
      simp only [toOddPos, Fin.snoc_castSucc, Fin.snoc_last, hpre]
      have hv6 := hv.1.1 6
      have hmod := hv.1.2
      rw [hsum, hv7] at hmod
      have h6_eq : (Fin.last 6 : Fin 7).castSucc = (6 : Fin 8) := rfl
      rw [h6_eq]
      split_ifs <;> omega
    · simp only [toOddPos, Fin.snoc_castSucc]
      rcases hv.1.1 j.castSucc.castSucc with h | h <;> simp [h]

lemma sum_toOddPos :
    ∑ v ∈ rootsOdd.filter lastNonzeroPos, v = fun k : Fin 8 => if k = 7 then (64 : ℤ) else 0 := by
  have hsum : ∑ v ∈ rootsOdd.filter lastNonzeroPos, v = ∑ f : Fin 6 → Bool, toOddPos f := by
    symm
    refine Finset.sum_bij (fun f _ => toOddPos f) (fun f _ => toOddPos_mem f)
      (fun f _ g _ h => toOddPos_inj h) (fun v hv => ?_) (fun _ _ => rfl)
    obtain ⟨f, rfl⟩ := toOddPos_surj hv
    exact ⟨f, Finset.mem_univ f, rfl⟩
  rw [hsum]
  ext k
  rw [Finset.sum_apply]
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · have h7_eq : (Fin.last 7 : Fin 8) = 7 := rfl
    have h7 : ∀ f : Fin 6 → Bool, toOddPos f 7 = 1 := fun f => by
      simp [toOddPos, fin_snoc_last7]
    simp only [h7, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, h7_eq, ↓reduceIte]
    norm_num
  · refine Fin.lastCases ?_ (fun j => ?_) k'
    · have hne : (Fin.last 6 : Fin 7).castSucc ≠ 7 := by decide
      rw [if_neg hne]
      refine Finset.sum_involution (fun f _ => Function.update f 0 (!f 0))
        (fun f _ => ?_) (fun f _ _ => ?_) (fun f _ => Finset.mem_univ _) (fun f _ => ?_)
      · have hflip : (∑ j : Fin 6, (if Function.update f 0 (!f 0) j then (1 : ℤ) else -1)) =
            (∑ j : Fin 6, (if f j then (1 : ℤ) else -1)) +
              (if f 0 then -2 else 2) := by
          rw [Fin.sum_univ_succ (f := fun j => if Function.update f 0 (!f 0) j then (1 : ℤ) else -1),
            Fin.sum_univ_succ (f := fun j => if f j then (1 : ℤ) else -1)]
          have hrest : ∑ j : Fin 5, (if Function.update f 0 (!f 0) j.succ then (1 : ℤ) else -1) =
              ∑ j : Fin 5, (if f j.succ then (1 : ℤ) else -1) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Function.update_of_ne (Fin.succ_ne_zero j)]
          rw [hrest, Function.update_self]
          cases f 0 <;> norm_num <;> ring
        simp only [toOddPos, Fin.snoc_castSucc, Fin.snoc_last, hflip]
        set S : ℤ := ∑ j : Fin 6, (if f j then (1 : ℤ) else -1)
        have hmod2 : S % 2 = 0 := by
          have hterm : ∀ j : Fin 6, (if f j then (1 : ℤ) else -1) % 2 = 1 := fun j => by
            cases f j <;> norm_num
          have : S % 2 = (∑ j : Fin 6, (if f j then (1 : ℤ) else -1) % 2) % 2 := by
            rw [Finset.sum_int_mod]
          simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at this
          norm_num at this
          exact Int.emod_eq_zero_of_dvd this
        have h4 : S % 4 = 0 ∨ S % 4 = 2 := by omega
        cases f 0 <;> rcases h4 with h4 | h4 <;> simp [h4] <;> omega
      · intro heq
        have h0 := congr_fun heq 0
        simp at h0
      · ext x
        by_cases hx : x = 0 <;> simp [hx]
    · have hne : j.castSucc.castSucc ≠ 7 := by
        intro heq
        have hval := congr_arg Fin.val heq
        simp only [Fin.val_castSucc] at hval
        have hj := j.isLt
        change j.1 = 7 at hval
        omega
      rw [if_neg hne]
      refine Finset.sum_involution (fun f _ => Function.update f j (!f j))
        (fun f _ => ?_) (fun f _ _ => ?_) (fun f _ => Finset.mem_univ _) (fun f _ => ?_)
      · simp only [toOddPos, Fin.snoc_castSucc, Function.update_self]
        cases f j <;> norm_num
      · intro heq
        have hj := congr_fun heq j
        simp at hj
      · ext x
        by_cases hx : x = j <;> simp [hx]

lemma mem_rootsEven_iff (v : Fin 8 → ℤ) :
    v ∈ rootsEven ↔ ∃ i j : Fin 8, i < j ∧ (v i = 2 ∨ v i = -2) ∧ (v j = 2 ∨ v j = -2) ∧
      ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  simp only [rootsEven, roots, Finset.mem_filter, mem_cube_iff]
  constructor
  · rintro ⟨⟨hc, _, _, hsq⟩, heven⟩
    have hvals : ∀ k : Fin 8, v k = 2 ∨ v k = -2 ∨ v k = 0 := fun k => by
      obtain ⟨hm2, hp2⟩ := hc k
      obtain ⟨m, hm⟩ := heven k
      omega
    have hsq_val : ∀ k : Fin 8, v k ^ 2 = if v k ≠ 0 then 4 else 0 := fun k => by
      rcases hvals k with h | h | h <;> simp [h]
    let S := Finset.univ.filter (fun k : Fin 8 => v k ≠ 0)
    have hcard : S.card = 2 := by
      have h8 : ∑ k : Fin 8, v k ^ 2 = 4 * (S.card : ℤ) := by
        simp only [hsq_val, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, S]
        simp [mul_comm]
      omega
    obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.1 hcard
    have hmem_a : a ∈ S := hS ▸ Finset.mem_insert_self a {b}
    have hmem_b : b ∈ S := hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have ha_nz : v a ≠ 0 := (Finset.mem_filter.1 hmem_a).2
    have hb_nz : v b ≠ 0 := (Finset.mem_filter.1 hmem_b).2
    have hzero : ∀ k, k ≠ a → k ≠ b → v k = 0 := fun k hka hkb => by
      by_contra hnz
      have hkS : k ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ k, hnz⟩
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at hkS
      tauto
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨a, b, hlt, ?_, ?_, hzero⟩
      · rcases hvals a with h | h | h <;> tauto
      · rcases hvals b with h | h | h <;> tauto
    · refine ⟨b, a, hgt, ?_, ?_, fun k hkb hka => hzero k hka hkb⟩
      · rcases hvals b with h | h | h <;> tauto
      · rcases hvals a with h | h | h <;> tauto
  · rintro ⟨i, j, hij, hi, hj, hzero⟩
    have hc : ∀ k, -2 ≤ v k ∧ v k ≤ 2 := fun k => by
      by_cases hki : k = i
      · subst hki; rcases hi with h | h <;> omega
      · by_cases hkj : k = j
        · subst hkj; rcases hj with h | h <;> omega
        · have := hzero k hki hkj; omega
    have heven : ∀ k, Even (v k) := fun k => by
      by_cases hki : k = i
      · subst hki; rcases hi with h | h <;> rw [h] <;> decide
      · by_cases hkj : k = j
        · subst hkj; rcases hj with h | h <;> rw [h] <;> decide
        · have := hzero k hki hkj; exact ⟨0, by omega⟩
    have hsum_eq : ∑ k : Fin 8, v k = v i + v j := by
      have hsub : ∀ k ∈ (Finset.univ : Finset (Fin 8)), k ∉ ({i, j} : Finset (Fin 8)) → v k = 0 :=
        fun k _ hk => hzero k (fun h => hk (Finset.mem_insert.2 (Or.inl h)))
          (fun h => hk (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h))))
      rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hsub,
        Finset.sum_pair hij.ne]
    have hmod : (∑ k : Fin 8, v k) % 4 = 0 := by
      rw [hsum_eq]
      rcases hi with h | h <;> rcases hj with h' | h' <;> omega
    have hsq_eq : ∑ k : Fin 8, v k ^ 2 = v i ^ 2 + v j ^ 2 := by
      have hsub : ∀ k ∈ (Finset.univ : Finset (Fin 8)),
          k ∉ ({i, j} : Finset (Fin 8)) → v k ^ 2 = 0 :=
        fun k _ hk => by
          have := hzero k (fun h => hk (Finset.mem_insert.2 (Or.inl h)))
            (fun h => hk (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h))))
          simp [this]
      rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hsub,
        Finset.sum_pair hij.ne]
    have hsq : ∑ k : Fin 8, v k ^ 2 = 8 := by
      rw [hsq_eq]
      rcases hi with h | h <;> rcases hj with h' | h' <;> simp [h, h']
    exact ⟨⟨hc, Or.inl heven, hmod, hsq⟩, heven⟩

def pairs : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter (fun p => p.1 < p.2)

lemma pairs_filter_snd (k : Fin 8) :
    (pairs.filter (fun p => p.2 = k)).card = k.1 := by
  have hbij : (pairs.filter (fun p => p.2 = k)).card = (Finset.Iio k).card := by
    symm
    refine Finset.card_bij (fun i _ => (i, k))
      (fun i hi => by
        simp only [Finset.mem_Iio] at hi
        simpa [pairs] using hi)
      (fun _ _ _ _ h => (Prod.mk.inj h).1)
      (fun p hp => by
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨p.1, Finset.mem_Iio.2 (hp.2 ▸ hp.1), Prod.ext rfl hp.2.symm⟩)
  rw [hbij, Fin.card_Iio]

lemma pairs_card : pairs.card = 28 := by
  have h : pairs = Finset.biUnion Finset.univ (fun k : Fin 8 => pairs.filter (fun p => p.2 = k)) := by
    ext p; simp
  rw [h, Finset.card_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_left.2 fun p h1 h2 => by
    simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2))]
  simp_rw [pairs_filter_snd]
  decide

def evenVec (i j : Fin 8) (a b : ℤ) : Fin 8 → ℤ :=
  fun k => if k = i then a else if k = j then b else 0

lemma evenVec_mem {p : Fin 8 × Fin 8} (hp : p ∈ pairs) {a b : ℤ}
    (ha : a ∈ ({-2, 2} : Finset ℤ)) (hb : b ∈ ({-2, 2} : Finset ℤ)) :
    evenVec p.1 p.2 a b ∈ rootsEven := by
  rw [mem_rootsEven_iff]
  simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  refine ⟨p.1, p.2, hp, ?_, ?_, ?_⟩
  · simp [evenVec]; tauto
  · simp [evenVec, hp.ne']; tauto
  · intro k h1 h2
    simp [evenVec, h1, h2]

lemma evenVec_inj :
    ∀ x ∈ pairs ×ˢ (({-2, 2} : Finset ℤ) ×ˢ ({-2, 2} : Finset ℤ)),
    ∀ y ∈ pairs ×ˢ (({-2, 2} : Finset ℤ) ×ˢ ({-2, 2} : Finset ℤ)),
      evenVec x.1.1 x.1.2 x.2.1 x.2.2 = evenVec y.1.1 y.1.2 y.2.1 y.2.2 → x = y := by
  rintro ⟨⟨i₁, j₁⟩, ⟨a₁, b₁⟩⟩ hx ⟨⟨i₂, j₂⟩, ⟨a₂, b₂⟩⟩ hy heq
  simp only [Finset.mem_product, pairs, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hi₁_nz : evenVec i₂ j₂ a₂ b₂ i₁ ≠ 0 := by
    rw [← heq]; simp only [evenVec, ↓reduceIte]; rcases hx.2.1 with h | h <;> omega
  have hj₁_nz : evenVec i₂ j₂ a₂ b₂ j₁ ≠ 0 := by
    rw [← heq]; simp only [evenVec, hx.1.ne', ↓reduceIte]; rcases hx.2.2 with h | h <;> omega
  have hi₂_nz : evenVec i₁ j₁ a₁ b₁ i₂ ≠ 0 := by
    rw [heq]; simp only [evenVec, ↓reduceIte]; rcases hy.2.1 with h | h <;> omega
  have hj₂_nz : evenVec i₁ j₁ a₁ b₁ j₂ ≠ 0 := by
    rw [heq]; simp only [evenVec, hy.1.ne', ↓reduceIte]; rcases hy.2.2 with h | h <;> omega
  have h1 : i₁ = i₂ ∨ i₁ = j₂ := by
    by_contra h; push Not at h; simp [evenVec, h.1, h.2] at hi₁_nz
  have h2 : j₁ = i₂ ∨ j₁ = j₂ := by
    by_contra h; push Not at h; simp [evenVec, h.1, h.2] at hj₁_nz
  have h3 : i₂ = i₁ ∨ i₂ = j₁ := by
    by_contra h; push Not at h; simp [evenVec, h.1, h.2] at hi₂_nz
  have h4 : j₂ = i₁ ∨ j₂ = j₁ := by
    by_contra h; push Not at h; simp [evenVec, h.1, h.2] at hj₂_nz
  have hij : i₁ = i₂ ∧ j₁ = j₂ := by omega
  rcases hij with ⟨rfl, rfl⟩
  have ha := congr_fun heq i₁
  have hb := congr_fun heq j₁
  simp only [evenVec, ↓reduceIte, hx.1.ne'] at ha hb
  simp [ha, hb]

lemma rootsEven_card : rootsEven.card = 112 := by
  have hbij : rootsEven.card =
      (pairs ×ˢ (({-2, 2} : Finset ℤ) ×ˢ ({-2, 2} : Finset ℤ))).card := by
    symm
    refine Finset.card_bij (fun x _ => evenVec x.1.1 x.1.2 x.2.1 x.2.2)
      (fun x hx => by
        simp only [Finset.mem_product] at hx
        exact evenVec_mem hx.1 hx.2.1 hx.2.2)
      evenVec_inj (fun v hv => ?_)
    rw [mem_rootsEven_iff] at hv
    obtain ⟨i, j, hij, hi, hj, hzero⟩ := hv
    refine ⟨((i, j), (v i, v j)), ?_, ?_⟩
    · simp only [Finset.mem_product, pairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hij, by tauto, by tauto⟩
    · ext k
      by_cases hki : k = i
      · subst hki; simp [evenVec]
      · by_cases hkj : k = j
        · subst hkj; simp [evenVec, hki]
        · simp [evenVec, hki, hkj, hzero k hki hkj]
  rw [hbij, Finset.card_product, Finset.card_product, pairs_card]
  decide

lemma lastNonzeroPos_evenVec {i j : Fin 8} (hij : i < j) {a b : ℤ}
    (_ha : a = 2 ∨ a = -2) (hb : b = 2 ∨ b = -2) :
    lastNonzeroPos (evenVec i j a b) ↔ b = 2 := by
  constructor
  · rintro ⟨m, hm_pos, hm_zero⟩
    have hm_ne_gt : ¬ j < m := by
      intro hjm
      have hmi : m ≠ i := (lt_trans hij hjm).ne'
      have hmj : m ≠ j := hjm.ne'
      simp [evenVec, hmi, hmj] at hm_pos
    have hm_ne_lt : ¬ m < j := by
      intro hmj
      have hz := hm_zero j hmj
      simp [evenVec, hij.ne'] at hz
      rcases hb with rfl | rfl <;> omega
    have hmj : m = j := le_antisymm (not_lt.1 hm_ne_gt) (not_lt.1 hm_ne_lt)
    subst hmj
    simp [evenVec, hij.ne'] at hm_pos
    rcases hb with rfl | rfl <;> omega
  · rintro rfl
    refine ⟨j, ?_, ?_⟩
    · simp [evenVec, hij.ne']
    · intro k hjk
      have hki : k ≠ i := (lt_trans hij hjk).ne'
      have hkj : k ≠ j := hjk.ne'
      simp [evenVec, hki, hkj]

lemma sum_evenPos :
    ∑ v ∈ rootsEven.filter lastNonzeroPos, v = fun k : Fin 8 => 4 * (k : ℤ) := by
  have hbij : ∑ v ∈ rootsEven.filter lastNonzeroPos, v =
      ∑ x ∈ pairs ×ˢ ({-2, 2} : Finset ℤ), evenVec x.1.1 x.1.2 x.2 2 := by
    symm
    refine Finset.sum_bij (fun x _ => evenVec x.1.1 x.1.2 x.2 2)
      (fun x hx => ?_)
      (fun x hx y hy heq => ?_)
      (fun v hv => ?_)
      (fun _ _ => rfl)
    · simp only [Finset.mem_product] at hx
      have hev := evenVec_mem hx.1 hx.2 (show (2 : ℤ) ∈ ({-2, 2} : Finset ℤ) by simp)
      refine Finset.mem_filter.2 ⟨hev, ?_⟩
      simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact (lastNonzeroPos_evenVec hx.1 hx.2.symm (Or.inl rfl)).2 rfl
    · simp only [Finset.mem_product] at hx hy
      have h2mem : (2 : ℤ) ∈ ({-2, 2} : Finset ℤ) := by simp
      have h := evenVec_inj (x.1, (x.2, 2)) (Finset.mk_mem_product hx.1 (Finset.mk_mem_product hx.2 h2mem))
        (y.1, (y.2, 2)) (Finset.mk_mem_product hy.1 (Finset.mk_mem_product hy.2 h2mem)) heq
      ext <;> simp_all
    · rw [Finset.mem_filter] at hv
      have hv_even := hv.1
      rw [mem_rootsEven_iff] at hv_even
      obtain ⟨i, j, hij, hi, hj, hzero⟩ := hv_even
      have hveq : v = evenVec i j (v i) (v j) := by
        ext k
        by_cases hki : k = i
        · subst hki; simp [evenVec]
        · by_cases hkj : k = j
          · subst hkj; simp [evenVec, hki]
          · simp [evenVec, hki, hkj, hzero k hki hkj]
      have hpos : lastNonzeroPos (evenVec i j (v i) (v j)) := hveq ▸ hv.2
      have hvj : v j = 2 := (lastNonzeroPos_evenVec hij hi hj).1 hpos
      refine ⟨((i, j), v i), ?_, ?_⟩
      · simp only [Finset.mem_product, pairs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hij, hi.symm⟩
      · rw [← hvj]; exact hveq.symm
  rw [hbij]
  ext k
  rw [Finset.sum_apply, Finset.sum_product]
  have hinner : ∀ p ∈ pairs,
      ∑ a ∈ ({-2, 2} : Finset ℤ), evenVec p.1 p.2 a 2 k = if k = p.2 then (4 : ℤ) else 0 := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : (-2 : ℤ) ≠ 2 := by norm_num
    rw [Finset.sum_pair hne]
    by_cases hk1 : k = p.1
    · subst hk1
      simp [evenVec, hp.ne]
    · by_cases hk2 : k = p.2
      · subst hk2
        simp [evenVec, hk1]
      · simp [evenVec, hk1, hk2]
  rw [Finset.sum_congr rfl hinner]
  have hfilter : ∑ p ∈ pairs, (if k = p.2 then (4 : ℤ) else 0) =
      ∑ _p ∈ pairs.filter (fun p => p.2 = k), (4 : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : k = p.2
    · simp [h]
    · simp [h, ne_comm]
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, pairs_filter_snd]
  ring

end OMA_mo_296411

theorem OMA.solution : type_of% @OMA.S_mo_296411.main := by
  constructor
  · rw [OMA_mo_296411.roots_eq_even_union_odd,
      Finset.card_union_of_disjoint OMA_mo_296411.rootsEven_disjoint_odd,
      OMA_mo_296411.rootsEven_card, OMA_mo_296411.rootsOdd_card]
  · rw [OMA_mo_296411.roots_eq_even_union_odd, Finset.filter_union,
      Finset.sum_union (OMA_mo_296411.rootsEven_disjoint_odd.mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      OMA_mo_296411.sum_evenPos, OMA_mo_296411.sum_toOddPos]
    ext k
    fin_cases k <;> simp
