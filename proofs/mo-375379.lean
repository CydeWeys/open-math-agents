import OMAStatements.S_mo_375379

open Finset Set MeasureTheory
open scoped BigOperators ENNReal
open OMA.S_mo_375379

private lemma sum_powerset_neg_one {α : Type*} [DecidableEq α] (v : Finset α) :
    ∑ d ∈ v.powerset, (-1 : ℝ) ^ d.card = if v = ∅ then 1 else 0 := by
  induction v using Finset.induction_on with
  | empty => simp
  | @insert a v ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hdisj : ∀ d ∈ v.powerset, a ∉ d := fun d hd hmem => ha (Finset.mem_powerset.1 hd hmem)
      rw [Finset.sum_image (fun d₁ hd₁ d₂ hd₂ heq => by
        have := congrArg (fun s => Finset.erase s a) heq
        simpa [Finset.erase_insert (hdisj d₁ hd₁), Finset.erase_insert (hdisj d₂ hd₂)] using this)]
      have h2 : ∑ x ∈ v.powerset, (-1 : ℝ) ^ (insert a x).card =
          - ∑ x ∈ v.powerset, (-1 : ℝ) ^ x.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.card_insert_of_notMem (hdisj x hx), pow_succ']
        ring
      rw [h2, add_neg_cancel, if_neg (Finset.insert_ne_empty a v)]
    · rw [Finset.disjoint_left]
      intro s hs hmem
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hmem
      exact ha (Finset.mem_powerset.1 hs (Finset.mem_insert_self a d))

private lemma sum_Icc_neg_one_sub {n : ℕ} {t u : Index n} (htu : t ≤ u) :
    ∑ s ∈ Finset.Icc t u, (-1 : ℝ) ^ (s.card - t.card) = if u = t then 1 else 0 := by
  have hbij : ∑ s ∈ Finset.Icc t u, (-1 : ℝ) ^ (s.card - t.card) =
      ∑ d ∈ (u \ t).powerset, (-1 : ℝ) ^ d.card := by
    refine Finset.sum_bij (fun s _ => s \ t) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hs.2 Finset.Subset.rfl
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_Icc] at hs₁ hs₂
      have h1 : (s₁ \ t) ∪ t = s₁ := Finset.sdiff_union_of_subset hs₁.1
      have h2 : (s₂ \ t) ∪ t = s₂ := Finset.sdiff_union_of_subset hs₂.1
      rw [← h1, ← h2, heq]
    · intro d hd
      rw [Finset.mem_powerset] at hd
      refine ⟨d ∪ t, Finset.mem_Icc.2 ⟨Finset.subset_union_right, Finset.union_subset (hd.trans Finset.sdiff_subset) htu⟩, ?_⟩
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hi | hi, hit⟩
        · exact hi
        · exact absurd hi hit
      · intro hi
        exact ⟨Or.inl hi, fun hit => (Finset.mem_sdiff.1 (hd hi)).2 hit⟩
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.card_sdiff_of_subset hs.1]
  rw [hbij, sum_powerset_neg_one]
  congr 1
  exact propext ⟨fun h => le_antisymm (Finset.sdiff_eq_empty_iff_subset.1 h) htu,
    fun h => by subst h; simp⟩

private lemma sum_Icc_neg_one_sub_top {n : ℕ} {t u : Index n} (htu : t ≤ u) :
    ∑ s ∈ Finset.Icc t u, (-1 : ℝ) ^ (u.card - s.card) = if u = t then 1 else 0 := by
  have hbij : ∑ s ∈ Finset.Icc t u, (-1 : ℝ) ^ (u.card - s.card) =
      ∑ d ∈ (u \ t).powerset, (-1 : ℝ) ^ d.card := by
    refine Finset.sum_bij (fun s _ => u \ s) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hs.1
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_Icc] at hs₁ hs₂
      have h1 : u \ (u \ s₁) = s₁ := Finset.sdiff_sdiff_eq_self hs₁.2
      have h2 : u \ (u \ s₂) = s₂ := Finset.sdiff_sdiff_eq_self hs₂.2
      rw [← h1, ← h2, heq]
    · intro d hd
      rw [Finset.mem_powerset] at hd
      refine ⟨u \ d, Finset.mem_Icc.2 ⟨?_, Finset.sdiff_subset⟩, ?_⟩
      · intro i hi
        exact Finset.mem_sdiff.2 ⟨htu hi, fun hid => (Finset.mem_sdiff.1 (hd hid)).2 hi⟩
      · exact Finset.sdiff_sdiff_eq_self (hd.trans Finset.sdiff_subset)
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.card_sdiff_of_subset hs.2]
  rw [hbij, sum_powerset_neg_one]
  congr 1
  exact propext ⟨fun h => le_antisymm (Finset.sdiff_eq_empty_iff_subset.1 h) htu,
    fun h => by subst h; simp⟩

private noncomputable def invM {n : ℕ} (m : Index n → ℝ) (t : Index n) : ℝ :=
  ∑ s ∈ Finset.Ici t, (-1 : ℝ) ^ (s.card - t.card) * m s

private lemma sum_Ici_Ici_swap {n : ℕ} (t : Index n) (f : Index n → Index n → ℝ) :
    (∑ s ∈ Finset.Ici t, ∑ u ∈ Finset.Ici s, f s u) =
      ∑ u ∈ Finset.Ici t, ∑ s ∈ Finset.Icc t u, f s u := by
  have hL : (∑ s ∈ Finset.Ici t, ∑ u ∈ Finset.Ici s, f s u) =
      ∑ s : Index n, ∑ u : Index n, if t ≤ s ∧ s ≤ u then f s u else 0 := by
    have h1 : Finset.Ici t = Finset.univ.filter (fun s => t ≤ s) := by ext s; simp [Finset.mem_Ici]
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : Finset.Ici s = Finset.univ.filter (fun u => s ≤ u) := by ext u; simp [Finset.mem_Ici]
    rw [h2, Finset.sum_filter]
    by_cases hts : t ≤ s
    · simp only [hts, true_and, if_pos]
    · simp [hts]
  have hR : (∑ u ∈ Finset.Ici t, ∑ s ∈ Finset.Icc t u, f s u) =
      ∑ u : Index n, ∑ s : Index n, if t ≤ s ∧ s ≤ u then f s u else 0 := by
    have h1 : Finset.Ici t = Finset.univ.filter (fun u => t ≤ u) := by ext u; simp [Finset.mem_Ici]
    rw [h1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h2 : Finset.Icc t u = Finset.univ.filter (fun s => t ≤ s ∧ s ≤ u) := by ext s; simp [Finset.mem_Icc]
    rw [h2, Finset.sum_filter]
    by_cases htu : t ≤ u
    · simp only [htu, if_pos]
    · rw [if_neg htu]
      symm
      exact Finset.sum_eq_zero fun s _ => if_neg fun h => htu (h.1.trans h.2)
  rw [hL, Finset.sum_comm, hR]

private lemma invM_moment {n : ℕ} (x : Index n → ℝ) (t : Index n) :
    invM (moment x) t = x t := by
  unfold invM moment
  simp_rw [Finset.mul_sum]
  rw [sum_Ici_Ici_swap]
  have hcol : ∀ u ∈ Finset.Ici t,
      (∑ s ∈ Finset.Icc t u, (-1 : ℝ) ^ (s.card - t.card) * x u) =
        if u = t then x t else 0 := by
    intro u hu
    rw [← Finset.sum_mul, sum_Icc_neg_one_sub (Finset.mem_Ici.1 hu)]
    split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl hcol]
  simp [Finset.mem_Ici]

private lemma moment_invM {n : ℕ} (m : Index n → ℝ) (t : Index n) :
    moment (invM m) t = m t := by
  unfold moment invM
  rw [sum_Ici_Ici_swap]
  have hcol : ∀ u ∈ Finset.Ici t,
      (∑ s ∈ Finset.Icc t u, (-1 : ℝ) ^ (u.card - s.card) * m u) =
        if u = t then m t else 0 := by
    intro u hu
    rw [← Finset.sum_mul, sum_Icc_neg_one_sub_top (Finset.mem_Ici.1 hu)]
    split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl hcol]
  simp [Finset.mem_Ici]

private lemma card_Ici_finset {n : ℕ} (s : Index n) :
    (Finset.Ici s).card = 2 ^ (n - s.card) := by
  have hbij : (Finset.Ici s).card = sᶜ.powerset.card := by
    refine Finset.card_bij (fun t _ => t \ s) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_powerset]
      intro i hi
      rw [Finset.mem_sdiff] at hi
      exact Finset.mem_compl.2 hi.2
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_Ici] at ht₁ ht₂
      rw [← Finset.sdiff_union_of_subset ht₁, ← Finset.sdiff_union_of_subset ht₂, heq]
    · intro d hd
      rw [Finset.mem_powerset] at hd
      refine ⟨d ∪ s, Finset.mem_Ici.2 Finset.subset_union_right, ?_⟩
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hi | hi, his⟩
        · exact hi
        · exact absurd hi his
      · intro hi
        exact ⟨Or.inl hi, fun his => (Finset.mem_compl.1 (hd hi)) his⟩
  rw [hbij, Finset.card_powerset, Finset.card_compl, Fintype.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_375379.main := by
  intro n k hk1 hkn
  let J : Type := { s : Index n // s.card = 1 ∨ k < s.card }
  have hcardJ : Fintype.card J =
      2 ^ n - ((∑ j ∈ Finset.range (k + 1), Nat.choose n j) - n) := by
    let Sle : Finset (Index n) := Finset.univ.filter (fun s => s.card ≤ k)
    let S1 : Finset (Index n) := Finset.univ.filter (fun s => s.card = 1)
    have hSle : Sle = (Finset.range (k + 1)).biUnion (fun j => Finset.univ.powersetCard j) := by
      ext s
      simp only [Sle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, Nat.lt_succ_iff]
      exact ⟨fun h => ⟨s.card, h, rfl⟩, fun ⟨j, hj, hcard⟩ => hcard ▸ hj⟩
    have hSle_card : Sle.card = ∑ j ∈ Finset.range (k + 1), Nat.choose n j := by
      rw [hSle, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro s hsi hsj
        rw [Finset.mem_powersetCard] at hsi hsj
        exact hij (hsi.2.symm.trans hsj.2)
    have hS1 : S1 = Finset.univ.powersetCard 1 := by
      ext s
      simp [S1, Finset.mem_powersetCard]
    have hS1_card : S1.card = n := by
      rw [hS1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right]
    have hsub : S1 ⊆ Sle := by
      intro s hs
      simp only [S1, Sle, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      omega
    have hJset : Fintype.card J = (Finset.univ \ (Sle \ S1)).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext s
      simp only [Sle, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      omega
    rw [hJset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset hsub,
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin, hSle_card, hS1_card]
  let mOf : (J → ℝ) → Index n → ℝ := fun y s =>
    if h : s.card = 1 ∨ k < s.card then y ⟨s, h⟩
    else ∏ i ∈ s, y ⟨{i}, Or.inl (Finset.card_singleton i)⟩
  let Ψ : (J → ℝ) → Index n → ℝ := fun y => invM (mOf y)
  let π : (Index n → ℝ) →L[ℝ] (J → ℝ) :=
    { toFun := fun x j => moment x j.1
      map_add' := fun x y => by ext j; simp [moment, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext j; simp [moment, Finset.mul_sum]
      cont := by
        refine continuous_pi fun j => ?_
        unfold moment
        exact continuous_finsetSum _ fun t _ => continuous_apply t }
  have hΨ_contDiff : ContDiff ℝ 1 Ψ := by
    have hmOf_contDiff : ∀ s : Index n, ContDiff ℝ 1 (fun y : J → ℝ => mOf y s) := by
      intro s
      dsimp only [mOf]
      split_ifs with h
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨s, h⟩).contDiff
      · exact contDiff_prod fun i _ =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ)
            ⟨{i}, Or.inl (Finset.card_singleton i)⟩).contDiff
    exact contDiff_pi.2 fun t =>
      ContDiff.sum fun s _ => (contDiff_const.mul (hmOf_contDiff s))
  have hπΨ : ∀ y : J → ℝ, π (Ψ y) = y := by
    intro y
    ext ⟨s, hs⟩
    change moment (invM (mOf y)) s = y ⟨s, hs⟩
    rw [moment_invM]
    simp [mOf, hs]
  have hΨπ : ∀ x : Index n → ℝ, valid (k := k) x → Ψ (π x) = x := by
    intro x hx
    ext t
    have hm : mOf (π x) = moment x := by
      ext s
      dsimp only [mOf]
      split_ifs with hs
      · rfl
      · have hsk : s.card ≤ k := by omega
        rw [hx.2 s hsk]
        rfl
    change invM (mOf (π x)) t = x t
    rw [hm, invM_moment]
  have hupper : dimH {x : Index n → ℝ | valid (k := k) x} ≤ (Fintype.card J : ℝ≥0∞) := by
    calc dimH {x : Index n → ℝ | valid (k := k) x}
        ≤ dimH (Set.range Ψ) := dimH_mono fun x hx => ⟨π x, hΨπ x hx⟩
      _ ≤ Module.finrank ℝ (J → ℝ) := hΨ_contDiff.dimH_range_le
      _ = Fintype.card J := by rw [Module.finrank_fintype_fun_eq_card]
  have hlower : (Fintype.card J : ℝ≥0∞) ≤ dimH {x : Index n → ℝ | valid (k := k) x} := by
    let U : Set (J → ℝ) := {y | ∀ s, 0 < Ψ y s}
    have hU_open : IsOpen U := by
      have : U = ⋂ s : Index n, {y : J → ℝ | 0 < Ψ y s} := by ext y; simp [U]
      rw [this]
      exact isOpen_iInter_of_finite fun s =>
        isOpen_lt continuous_const ((continuous_apply s).comp hΨ_contDiff.continuous)
    let x0 : Index n → ℝ := fun _ => (1 / 2 : ℝ) ^ n
    have hx0_valid : valid (k := k) x0 := by
      refine ⟨fun _ => by positivity, fun s _ => ?_⟩
      have hmom : ∀ u : Index n, moment x0 u = (1 / 2 : ℝ) ^ u.card := by
        intro u
        unfold moment x0
        rw [Finset.sum_const, card_Ici_finset, nsmul_eq_mul]
        have hu : u.card ≤ n := by
          simpa using Finset.card_le_univ u
        push_cast
        calc (2 : ℝ) ^ (n - u.card) * (1 / 2 : ℝ) ^ n
            = (2 : ℝ) ^ (n - u.card) * (1 / 2 : ℝ) ^ (u.card + (n - u.card)) := by
                rw [Nat.add_sub_of_le hu]
          _ = (1 / 2 : ℝ) ^ u.card * (2 * (1 / 2 : ℝ)) ^ (n - u.card) := by
                rw [pow_add, mul_left_comm, ← mul_pow]
          _ = (1 / 2 : ℝ) ^ u.card := by norm_num
      rw [hmom s]
      simp_rw [hmom, Finset.card_singleton, pow_one, Finset.prod_const]
    have hy0_mem : π x0 ∈ U := by
      intro s
      rw [hΨπ x0 hx0_valid]
      exact hx0_valid.1 s
    have hdimU : dimH U = Fintype.card J := by
      rw [Real.dimH_of_mem_nhds (hU_open.mem_nhds hy0_mem), Module.finrank_fintype_fun_eq_card]
    have hsub : Ψ '' U ⊆ {x : Index n → ℝ | valid (k := k) x} := by
      rintro x ⟨y, hyU, rfl⟩
      refine ⟨hyU, fun s hsk => ?_⟩
      have hmom : moment (Ψ y) = mOf y := by
        ext u
        exact moment_invM (mOf y) u
      rw [hmom]
      by_cases hs1 : s.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hs1
        simp
      · have hnot : ¬ (s.card = 1 ∨ k < s.card) := by omega
        simp only [mOf, dif_neg hnot]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [dif_pos (Or.inl (Finset.card_singleton i))]
    have hpi_img : π '' (Ψ '' U) = U := by
      ext y
      constructor
      · rintro ⟨x, ⟨y', hy', rfl⟩, rfl⟩
        rwa [hπΨ]
      · intro hy
        exact ⟨Ψ y, ⟨y, hy, rfl⟩, hπΨ y⟩
    calc (Fintype.card J : ℝ≥0∞)
        = dimH U := hdimU.symm
      _ = dimH (π '' (Ψ '' U)) := by rw [hpi_img]
      _ ≤ dimH (Ψ '' U) := π.lipschitz.dimH_image_le (Ψ '' U)
      _ ≤ dimH {x : Index n → ℝ | valid (k := k) x} := dimH_mono hsub
  rw [← hcardJ]
  exact le_antisymm hupper hlower
