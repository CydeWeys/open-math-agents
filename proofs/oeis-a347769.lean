import OMAStatements.S_oeis_a347769

namespace ProofA347769

open OMA.S_oeis_a347769

private lemma aliquot_zero : aliquot 0 = 0 := by
  simp [aliquot]

private lemma aliquot_one : aliquot 1 = 0 := by
  simp [aliquot]

private lemma aliquot_prime {p : ℕ} (hp : p.Prime) : aliquot p = 1 := by
  simp [aliquot, hp.properDivisors]

private lemma isA347769_injective {a : ℕ → ℕ} (ha : IsA347769 a) : Function.Injective a := by
  have hlt : ∀ j n : ℕ, j < n → a j ≠ a n := by
    intro j n hjn
    rcases n with _ | _ | n
    · omega
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [ha.1, ha.2.1]
      omega
    · have hstep := ha.2.2 (n + 2) (by omega)
      by_cases hmem : ∀ i < n + 2, a i ≠ aliquot (a (n + 1))
      · rw [hstep.1 hmem]
        exact hmem j hjn
      · push Not at hmem
        exact (hstep.2 hmem).1 j hjn
  intro i j hij
  rcases lt_trichotomy i j with h1 | rfl | h2
  · exact False.elim (hlt i j h1 hij)
  · rfl
  · exact False.elim (hlt j i h2 hij.symm)

lemma bijective_of_catalan {a : ℕ → ℕ} (ha : IsA347769 a) (hcat : CatalanDickson) :
    Function.Bijective a := by
  have hinj := isA347769_injective ha
  refine ⟨hinj, ?_⟩
  by_contra hnsurj
  dsimp [Function.Surjective] at hnsurj
  push Not at hnsurj
  obtain ⟨m, hm⟩ := hnsurj
  have htail : ∃ N : ℕ, 2 ≤ N ∧ ∀ n, N ≤ n → m < a n := by
    by_contra hbad
    push Not at hbad
    choose f hf1 hf2 using fun k : ℕ => hbad (k + 2) (by omega)
    let g : ℕ → ℕ := Nat.rec (f 0) (fun _ acc => f acc)
    have hg_mono : StrictMono g := strictMono_nat_of_lt_succ fun k => by
      change g k < f (g k)
      have := hf1 (g k)
      omega
    have hg_le : ∀ k : ℕ, a (g k) ≤ m := fun k => by
      cases k with
      | zero => exact hf2 0
      | succ k => exact hf2 (g k)
    have hsub : (Finset.range (m + 2)).image (fun k => a (g k)) ⊆ Finset.range (m + 1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hg_le k))
    have hcard := Finset.card_le_card hsub
    have hinj_ag : Function.Injective (fun k => a (g k)) :=
      fun _ _ hxy => hg_mono.injective (hinj hxy)
    rw [Finset.card_image_of_injective _ hinj_ag, Finset.card_range, Finset.card_range] at hcard
    omega
  obtain ⟨N, hN2, hNgt⟩ := htail
  have hstep : ∀ n : ℕ, N ≤ n → a n = aliquot (a (n - 1)) := by
    intro n hn
    have h2 := ha.2.2 n (by omega)
    by_cases hmem : ∀ j < n, a j ≠ aliquot (a (n - 1))
    · exact h2.1 hmem
    · push Not at hmem
      have hleast := h2.2 hmem
      have hm_mem : m ∈ {x : ℕ | ∀ j < n, a j ≠ x} := fun j _ => hm j
      have hle := hleast.2 hm_mem
      have hgt := hNgt n hn
      omega
  have hiter : ∀ k : ℕ, a (N - 1 + k) = aliquot^[k] (a (N - 1)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih, show N - 1 + (k + 1) = (N - 1 + k) + 1 by omega]
      exact hstep (N - 1 + k + 1) (by omega)
  obtain ⟨B, hB⟩ := hcat (a (N - 1))
  have hsub : (Finset.range (B + 2)).image (fun k => a (N - 1 + k)) ⊆ Finset.range (B + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    rw [hiter k]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB k))
  have hcard := Finset.card_le_card hsub
  have hinj_tail : Function.Injective (fun k => a (N - 1 + k)) := fun _ _ hxy => by
    have := hinj hxy
    omega
  rw [Finset.card_image_of_injective _ hinj_tail, Finset.card_range, Finset.card_range] at hcard
  omega

lemma catalan_of_bijective {a : ℕ → ℕ} (ha : IsA347769 a) (hbij : Function.Bijective a) :
    CatalanDickson := by
  intro s0
  by_contra hunb
  push Not at hunb
  let x : ℕ → ℕ := fun k => aliquot^[k] s0
  have hx_inj_lt : ∀ i j : ℕ, i < j → x i = x j → False := by
    intro i j hlt hij
    let d := j - i
    have hper : ∀ m : ℕ, x m ∈ (Finset.range j).image x := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        by_cases hm : m < j
        · exact Finset.mem_image_of_mem x (Finset.mem_range.mpr hm)
        · have hij' : aliquot^[j] s0 = aliquot^[i] s0 := hij.symm
          have hstep : x m = x (m - d) := by
            calc x m = aliquot^[m - d - i + j] s0 := by
                  dsimp [x]; congr 1; omega
              _ = aliquot^[m - d - i] (aliquot^[j] s0) := Function.iterate_add_apply _ _ _ _
              _ = aliquot^[m - d - i] (aliquot^[i] s0) := by rw [hij']
              _ = aliquot^[m - d] s0 := by
                  rw [← Function.iterate_add_apply]; congr 1; omega
          rw [hstep]
          exact ih (m - d) (by omega)
    let B := (Finset.range j).sup x
    obtain ⟨k, hk⟩ := hunb B
    rcases Finset.mem_image.mp (hper k) with ⟨r, hr, hr_eq⟩
    have hle : x r ≤ B := Finset.le_sup (f := x) hr
    rw [hr_eq] at hle
    change B < x k at hk
    omega
  have hx_inj : Function.Injective x := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hx_inj_lt i j hlt hij)
    · rfl
    · exact False.elim (hx_inj_lt j i hgt hij.symm)
  have hx_ne_zero : ∀ k : ℕ, x k ≠ 0 := by
    intro k hk
    have hk' : aliquot^[k] s0 = 0 := hk
    have hk1 : x (k + 1) = 0 := by
      change aliquot^[k + 1] s0 = 0
      rw [Function.iterate_succ_apply', hk', aliquot_zero]
    have hkk : k = k + 1 := hx_inj (hk.trans hk1.symm)
    omega
  choose pos hpos using hbij.2
  have hpos_ge_one : ∀ k : ℕ, 1 ≤ pos (x k) := by
    intro k
    by_contra h0
    have hz : pos (x k) = 0 := by omega
    have hxk : x k = 0 := by
      have := hpos (x k)
      rw [hz, ha.1] at this
      exact this.symm
    exact hx_ne_zero k hxk
  have hdich : ∀ k : ℕ,
      pos (x (k + 1)) = pos (x k) + 1 ∨ pos (x (k + 1)) < pos (x k) := by
    intro k
    have hk1 := hpos_ge_one k
    have h2 := ha.2.2 (pos (x k) + 1) (by omega)
    have hx_succ : aliquot (a (pos (x k))) = x (k + 1) := by
      rw [hpos (x k)]
      exact (Function.iterate_succ_apply' aliquot k s0).symm
    by_cases hmem : ∀ j < pos (x k) + 1, a j ≠ aliquot (a (pos (x k) + 1 - 1))
    · left
      have ha_eq : a (pos (x k) + 1) = x (k + 1) := by
        rw [h2.1 hmem, Nat.add_sub_cancel, hx_succ]
      exact hbij.1 ((hpos (x (k + 1))).trans ha_eq.symm)
    · right
      push Not at hmem
      obtain ⟨j, hj1, hj2⟩ := hmem
      rw [Nat.add_sub_cancel, hx_succ] at hj2
      have hj_eq : j = pos (x (k + 1)) := hbij.1 (hj2.trans (hpos (x (k + 1))).symm)
      subst hj_eq
      have hne : pos (x (k + 1)) ≠ pos (x k) := by
        intro hq
        have hx_eq : x (k + 1) = x k := (hpos (x (k + 1))).symm.trans (congrArg a hq |>.trans (hpos (x k)))
        have : k + 1 = k := hx_inj hx_eq
        omega
      omega
  have hsucc : ∀ k : ℕ, pos (x (k + 1)) = pos (x k) + 1 := by
    intro k
    rcases hdich k with heq | hlt
    · exact heq
    · exfalso
      have htrap : ∀ t : ℕ, pos (x (k + 1 + t)) < pos (x k) := by
        intro t
        induction t with
        | zero => simpa using hlt
        | succ t ih =>
          have hle : pos (x (k + 1 + (t + 1))) ≤ pos (x k) := by
            rcases hdich (k + 1 + t) with h1 | h2
            · rw [show k + 1 + (t + 1) = k + 1 + t + 1 by omega, h1]; omega
            · rw [show k + 1 + (t + 1) = k + 1 + t + 1 by omega]; omega
          have hne : pos (x (k + 1 + (t + 1))) ≠ pos (x k) := by
            intro hq
            have hx_eq : x (k + 1 + (t + 1)) = x k :=
              (hpos (x (k + 1 + (t + 1)))).symm.trans (congrArg a hq |>.trans (hpos (x k)))
            have : k + 1 + (t + 1) = k := hx_inj hx_eq
            omega
          omega
      have hsub : (Finset.range (pos (x k) + 1)).image (fun t => pos (x (k + 1 + t))) ⊆
          Finset.range (pos (x k)) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
        exact Finset.mem_range.mpr (htrap t)
      have hinj_sub : Function.Injective (fun t => pos (x (k + 1 + t))) := by
        intro t1 t2 ht
        have hx1 : x (k + 1 + t1) = x (k + 1 + t2) :=
          (hpos _).symm.trans (congrArg a ht |>.trans (hpos _))
        have hidx := hx_inj hx1
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj_sub, Finset.card_range, Finset.card_range] at hcard
      omega
  have hpos_eq : ∀ k : ℕ, pos (x k) = pos s0 + k := by
    intro k
    induction k with
    | zero => simp [x]
    | succ k ih => rw [hsucc k, ih, Nat.add_assoc]
  let M := (Finset.range (pos s0)).sup a
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (M + 1)
  have hp_ge_pos : pos s0 ≤ pos p := by
    by_contra hlt
    have hmem : pos p ∈ Finset.range (pos s0) := Finset.mem_range.mpr (by omega)
    have hle : a (pos p) ≤ M := Finset.le_sup (f := a) hmem
    rw [hpos p] at hle
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp_ge_pos
  have hxk_p : x k = p := by
    have h1 : pos (x k) = pos p := by rw [hpos_eq k, ← hk]
    exact (hpos (x k)).symm.trans (congrArg a h1 |>.trans (hpos p))
  have hxk1 : x (k + 1) = 1 := by
    have hxk_p' : aliquot^[k] s0 = p := hxk_p
    change aliquot^[k + 1] s0 = 1
    rw [Function.iterate_succ_apply', hxk_p', aliquot_prime hp_prime]
  have hxk2 : x (k + 2) = 0 := by
    have hxk1' : aliquot^[k + 1] s0 = 1 := hxk1
    change aliquot^[k + 2] s0 = 0
    rw [Function.iterate_succ_apply', hxk1', aliquot_one]
  exact hx_ne_zero (k + 2) hxk2

end ProofA347769

theorem OMA.solution : type_of% @OMA.S_oeis_a347769.main := by
  intro a ha
  exact ⟨ProofA347769.catalan_of_bijective ha, ProofA347769.bijective_of_catalan ha⟩
