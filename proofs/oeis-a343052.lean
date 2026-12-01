import OMAStatements.S_oeis_a343052

/-!
Proof of OEIS A343052 (`OMA.S_oeis_a343052.main`): `T3 k = A265225 (k - 1)` for all `k ≥ 3`.

We show that both sides equal
`target k := if k % 2 = 1 then k * (k + 1) / 2 else k * (k + 2) / 2`.

1. **Rule 54 closed form (`A265225 (k - 1) = target k`)**: By induction on `j`, the Rule 54
   cellular automaton satisfies
   * `gen (2*j) x = true ↔ -(2*j) ≤ x ≤ 2*j ∧ (x + 2*j) % 4 = 0` (`j + 1` ON cells), and
   * `gen (2*j + 1) x = true ↔ -(2*j + 1) ≤ x ≤ 2*j + 1 ∧ (x + 2*j + 1) % 4 ≠ 3`
     (`3 * (j + 1)` ON cells).
   Summing over `t = 0, ..., k - 1` yields `target k`.

2. **Lower bound (`target k ≤ T3 k`)**: For any perimeter-magic `k`-gon `(v, m)` with side sum `S`
   and vertex sum `s = ∑ v`, summing `v i + m i + v (i + 1) = S` gives `s + k(2k + 1) = k S`, so
   `k ∣ s`. Moreover `v` takes `k` distinct positive values, so `s ≥ k(k + 1) / 2`. Combining
   `k ∣ s` with `s ≥ k(k + 1) / 2` forces `s ≥ target k`.

3. **Explicit constructions (`T3 k ≤ target k`)**:
   * Odd `k = 2r + 1 ≥ 3`: vertices `{1, ..., 2r + 1}` interleaved as `1, r+2, 2, r+3, ..., r+1`
     with magic sum `5r + 4`.
   * Even `k = 4, 6`: explicit witnesses with `S = 12, 17`.
   * Even `k = 2r ≥ 8`: vertices `{1, ..., 2r - 1} ∪ {3r}` arranged in a piecewise-linear
     bipartite cycle with magic sum `5r + 2` (parameterized by `(s, p) = (t + 2, t - 1)` for
     `r = 2t ≥ 4` and `(s, p) = (t + 1, t)` for `r = 2t + 1 ≥ 5`).
-/

namespace OMA.P_oeis_a343052

open OMA.S_oeis_a343052

def target (k : ℕ) : ℕ :=
  if k % 2 = 1 then k * (k + 1) / 2 else k * (k + 2) / 2

lemma mul_two_div_two (a b : ℕ) : 2 * a * b / 2 = a * b := by
  rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]

lemma mul_two_right_div_two (a b : ℕ) : a * (2 * b) / 2 = a * b := by
  rw [mul_comm, mul_two_div_two, mul_comm]

/-! ### Part 1: Exact evaluation of Rule 54 (`A265225`) -/

lemma xor_eq_true_iff (a b : Bool) : xor a b = true ↔ (a = true ↔ ¬(b = true)) := by
  cases a <;> cases b <;> decide

lemma gen_even_and_odd (j : ℕ) :
    (∀ x : ℤ, gen (2 * j) x = decide (-(2 * j : ℤ) ≤ x ∧ x ≤ 2 * j ∧ (x + 2 * j) % 4 = 0)) ∧
    (∀ x : ℤ, gen (2 * j + 1) x =
      decide (-(2 * j + 1 : ℤ) ≤ x ∧ x ≤ 2 * j + 1 ∧ (x + 2 * j + 1) % 4 ≠ 3)) := by
  induction j with
  | zero =>
    constructor
    · intro x
      simp only [Nat.cast_zero, gen]
      by_cases hx : x = 0
      · simp [hx]
      · simp [hx]; omega
    · intro x
      simp only [Nat.cast_zero, gen]
      by_cases h1 : x = -1
      · subst h1; decide
      by_cases h2 : x = 0
      · subst h2; decide
      by_cases h3 : x = 1
      · subst h3; decide
      have : ¬ (-(1 : ℤ) ≤ x ∧ x ≤ 1 ∧ (x + 1) % 4 ≠ 3) := by omega
      have hxm : x - 1 ≠ 0 := by omega
      have hxp : x + 1 ≠ 0 := by omega
      simp [h2, hxm, hxp, this]
  | succ j ih =>
    rcases ih with ⟨_, hodd⟩
    have heven : ∀ x : ℤ,
        gen (2 * (j + 1)) x =
          decide (-(2 * (j + 1) : ℤ) ≤ x ∧ x ≤ 2 * (j + 1) ∧ (x + 2 * (j + 1)) % 4 = 0) := by
      intro x
      have hstep : gen (2 * (j + 1)) x =
          xor (gen (2 * j + 1) (x - 1) || gen (2 * j + 1) (x + 1)) (gen (2 * j + 1) x) := rfl
      rw [hstep, hodd (x - 1), hodd (x + 1), hodd x]
      apply Bool.eq_iff_iff.mpr
      simp only [xor_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq]
      omega
    refine ⟨heven, ?_⟩
    intro x
    have hstep : gen (2 * (j + 1) + 1) x =
        xor (gen (2 * (j + 1)) (x - 1) || gen (2 * (j + 1)) (x + 1)) (gen (2 * (j + 1)) x) := rfl
    rw [hstep, heven (x - 1), heven (x + 1), heven x]
    apply Bool.eq_iff_iff.mpr
    simp only [xor_eq_true_iff, Bool.or_eq_true, decide_eq_true_eq]
    push_cast
    omega

lemma card_gen_even (j : ℕ) :
    ((Finset.Icc (-(2 * j : ℤ)) (2 * j)).filter fun x => gen (2 * j) x = true).card = j + 1 := by
  have hev := (gen_even_and_odd j).1
  symm
  rw [← Finset.card_range (j + 1)]
  refine Finset.card_bij (fun a _ => 4 * (a : ℤ) - 2 * j) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.mem_filter, Finset.mem_Icc, hev, decide_eq_true_eq]
    omega
  · intro a1 _ a2 _ h
    omega
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc, hev, decide_eq_true_eq] at hx
    refine ⟨((x + 2 * j) / 4).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega

lemma card_gen_odd (j : ℕ) :
    ((Finset.Icc (-(2 * j + 1 : ℤ)) (2 * j + 1)).filter
      fun x => gen (2 * j + 1) x = true).card = 3 * (j + 1) := by
  have hodd := (gen_even_and_odd j).2
  set S := Finset.Icc (-(2 * j + 1 : ℤ)) (2 * j + 1)
  have htot : S.card = 4 * j + 3 := by
    simp only [S, Int.card_Icc]
    omega
  have hpart := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun x => gen (2 * j + 1) x = true)
  have hneg : (S.filter fun x => ¬ gen (2 * j + 1) x = true).card = j := by
    have hbij : (Finset.range j).card = (S.filter fun x => ¬ gen (2 * j + 1) x = true).card := by
      refine Finset.card_bij (fun a _ => 4 * (a : ℤ) + 3 - (2 * j + 1)) ?_ ?_ ?_
      · intro a ha
        rw [Finset.mem_range] at ha
        rw [Finset.mem_filter, Finset.mem_Icc, hodd, decide_eq_true_eq]
        omega
      · intro a1 _ a2 _ h
        omega
      · intro x hx
        rw [Finset.mem_filter, Finset.mem_Icc, hodd, decide_eq_true_eq] at hx
        refine ⟨((x + 2 * j + 1 - 3) / 4).toNat, ?_, ?_⟩
        · rw [Finset.mem_range]; omega
        · omega
    rw [← hbij, Finset.card_range]
  omega

lemma A265225_eq_target (k : ℕ) (hk : 1 ≤ k) : A265225 (k - 1) = target k := by
  have hsum : ∀ n : ℕ, 1 ≤ n →
      (∑ t ∈ Finset.range n,
        ((Finset.Icc (-(t : ℤ)) t).filter fun x => gen t x = true).card) = target n := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => omega
      | 1 =>
        simp only [Finset.range_one, Finset.sum_singleton, target]
        have h0 := card_gen_even 0
        simpa using h0
      | 2 =>
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : ((Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ)).filter fun x => gen 0 x = true).card = 1 := by
          decide
        have h1 : ((Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).filter fun x => gen 1 x = true).card = 3 := by
          decide
        rw [h0, h1]
        decide
      | m' + 3 =>
        set m := m' + 1
        have hm_pos : 1 ≤ m := by omega
        have hstep_eq : m' + 3 = m + 2 := by omega
        rw [hstep_eq, Finset.sum_range_succ, Finset.sum_range_succ]
        have ihm := ih m (by omega) hm_pos
        rw [ihm]
        by_cases hm : m % 2 = 0
        · obtain ⟨j, hj⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
          rw [hj]
          have h1 := card_gen_even j
          have h2 := card_gen_odd j
          have hc1 : ((Finset.Icc (-(2 * j : ℕ) : ℤ) (2 * j : ℕ)).filter
              fun x => gen (2 * j) x = true).card = j + 1 := by
            simpa [Nat.cast_mul] using h1
          have hc2 : ((Finset.Icc (-(2 * j + 1 : ℕ) : ℤ) (2 * j + 1 : ℕ)).filter
              fun x => gen (2 * j + 1) x = true).card = 3 * (j + 1) := by
            simpa [Nat.cast_add, Nat.cast_mul] using h2
          rw [hc1, hc2]
          simp only [target]
          have he1 : (2 * j) % 2 = 0 := by omega
          have he2 : (2 * j + 2) % 2 = 0 := by omega
          simp only [he1, he2, Nat.zero_ne_one, ↓reduceIte]
          have hd1 : 2 * j * (2 * j + 2) / 2 = j * (2 * j + 2) := mul_two_div_two j (2 * j + 2)
          have hd2 : (2 * j + 2) * (2 * j + 2 + 2) / 2 = (j + 1) * (2 * j + 4) := by
            rw [show 2 * j + 2 = 2 * (j + 1) by omega, show 2 * (j + 1) + 2 = 2 * j + 4 by omega]
            exact mul_two_div_two (j + 1) (2 * j + 4)
          rw [hd1, hd2]
          ring
        · obtain ⟨j, hj⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
          rw [hj]
          have h1 := card_gen_odd j
          have h2 := card_gen_even (j + 1)
          have hc1 : ((Finset.Icc (-(2 * j + 1 : ℕ) : ℤ) (2 * j + 1 : ℕ)).filter
              fun x => gen (2 * j + 1) x = true).card = 3 * (j + 1) := by
            simpa [Nat.cast_add, Nat.cast_mul] using h1
          have hc2 : ((Finset.Icc (-(2 * j + 1 + 1 : ℕ) : ℤ) (2 * j + 1 + 1 : ℕ)).filter
              fun x => gen (2 * j + 1 + 1) x = true).card = j + 2 := by
            have heq : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
            rw [heq]
            simpa [Nat.cast_mul, Nat.cast_add] using h2
          rw [hc1, hc2]
          simp only [target]
          have ho1 : (2 * j + 1) % 2 = 1 := by omega
          have ho2 : (2 * j + 1 + 2) % 2 = 1 := by omega
          simp only [ho1, ho2, ↓reduceIte]
          have hd1 : (2 * j + 1) * (2 * j + 1 + 1) / 2 = (2 * j + 1) * (j + 1) := by
            rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
            exact mul_two_right_div_two (2 * j + 1) (j + 1)
          have hd2 : (2 * j + 1 + 2) * (2 * j + 1 + 2 + 1) / 2 = (2 * j + 3) * (j + 2) := by
            rw [show 2 * j + 1 + 2 = 2 * j + 3 by omega,
                show 2 * j + 3 + 1 = 2 * (j + 2) by omega]
            exact mul_two_right_div_two (2 * j + 3) (j + 2)
          rw [hd1, hd2]
          ring
  simpa [A265225, Nat.sub_add_cancel hk] using hsum k hk

/-! ### Part 2: Lower bound `target k ≤ T3 k` -/

lemma sum_Icc_one (n : ℕ) : (∑ x ∈ Finset.Icc 1 n, x) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp), ih]
    have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have h2 : 2 * ((n + 1) * (n + 1 + 1) / 2) = (n + 1) * (n + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
    apply Nat.mul_left_cancel (by norm_num : 0 < 2)
    linarith

lemma sum_ge_triangular (s : Finset ℕ) (hpos : ∀ x ∈ s, 1 ≤ x) :
    s.card * (s.card + 1) / 2 ≤ ∑ x ∈ s, x := by
  induction hcard : s.card generalizing s with
  | zero => simp
  | succ n ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let M := s.max' hne
    have hM_mem : M ∈ s := Finset.max'_mem s hne
    have hsub : s ⊆ Finset.Icc 1 M := fun x hx =>
      Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' s x hx⟩
    have hM_ge : n + 1 ≤ M := by
      have hc := Finset.card_le_card hsub
      simp only [Nat.card_Icc, hcard] at hc
      omega
    have her_card : (s.erase M).card = n := by
      rw [Finset.card_erase_of_mem hM_mem, hcard]
      omega
    have her_pos : ∀ x ∈ s.erase M, 1 ≤ x := fun x hx => hpos x (Finset.mem_of_mem_erase hx)
    have hih := ih (s.erase M) her_pos her_card
    have hsplit : ∑ x ∈ s, x = (∑ x ∈ s.erase M, x) + M :=
      (Finset.sum_erase_add s id hM_mem).symm
    have h1 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
    have h2 : 2 * ((n + 1) * (n + 1 + 1) / 2) = (n + 1) * (n + 1 + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
    apply Nat.le_of_mul_le_mul_left _ (by norm_num : 0 < 2)
    linarith

lemma lower_bound_of_isMagic {k : ℕ} {v m : Fin k → ℕ} (hk : 1 ≤ k) (h : IsMagic k v m) :
    target k ≤ ∑ i, v i := by
  rcases h with ⟨hinj, hmem, S, hS⟩
  have himg : Finset.univ.image (Sum.elim v m) = Finset.Icc 1 (2 * k) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact hmem x
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Nat.card_Icc]
      omega
  have htot : (∑ i, v i) + (∑ i, m i) = k * (2 * k + 1) := by
    have h1 : (∑ x : Fin k ⊕ Fin k, Sum.elim v m x) = ∑ y ∈ Finset.Icc 1 (2 * k), y := by
      rw [← himg, Finset.sum_image (fun _ _ _ _ heq => hinj heq)]
    rw [Fintype.sum_sum_type] at h1
    simp only [Sum.elim_inl, Sum.elim_inr] at h1
    rw [h1, sum_Icc_one]
    exact mul_two_div_two k (2 * k + 1)
  have hmagic_sum : 2 * (∑ i, v i) + (∑ i, m i) = k * S := by
    have h1 : (∑ i : Fin k, (v i + m i + v (finRotate k i))) = ∑ _i : Fin k, S :=
      Finset.sum_congr rfl fun i _ => hS i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    have hrot : (∑ i : Fin k, v (finRotate k i)) = ∑ i : Fin k, v i :=
      Equiv.sum_comp (finRotate k) v
    rw [hrot] at h1
    omega
  have hdvd : k ∣ ∑ i, v i := by
    refine ⟨S - (2 * k + 1), ?_⟩
    have hle : 2 * k + 1 ≤ S := by
      have : k * (2 * k + 1) ≤ k * S := by omega
      exact Nat.le_of_mul_le_mul_left this hk
    have : k * (S - (2 * k + 1)) = k * S - k * (2 * k + 1) := Nat.mul_sub_left_distrib ..
    omega
  have hv_inj : Function.Injective v := fun i j hij =>
    Sum.inl.inj (hinj (by simpa using hij))
  have hv_pos : ∀ y ∈ Finset.univ.image v, 1 ≤ y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact (Finset.mem_Icc.mp (hmem (Sum.inl i))).1
  have hv_lb : k * (k + 1) / 2 ≤ ∑ i, v i := by
    have htri := sum_ge_triangular (Finset.univ.image v) hv_pos
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin,
      Finset.sum_image (fun _ _ _ _ heq => hv_inj heq)] at htri
    exact htri
  simp only [target]
  split_ifs with hodd
  · exact hv_lb
  · rcases hdvd with ⟨q, hq⟩
    obtain ⟨r, hr⟩ : ∃ r, k = 2 * r := ⟨k / 2, by omega⟩
    subst hr
    have hdiv : 2 * r * (2 * r + 1) / 2 = r * (2 * r + 1) := mul_two_div_two r (2 * r + 1)
    have h1 : r * (2 * r + 1) ≤ 2 * r * q := by rw [← hdiv, ← hq]; exact hv_lb
    have hrpos : 0 < r := by omega
    have h2 : 2 * r + 1 ≤ 2 * q := Nat.le_of_mul_le_mul_left (by linarith) hrpos
    have h3 : r + 1 ≤ q := by omega
    have hdiv2 : 2 * r * (2 * r + 2) / 2 = 2 * r * (r + 1) := by
      rw [show 2 * r + 2 = 2 * (r + 1) by omega]
      exact mul_two_right_div_two (2 * r) (r + 1)
    rw [hdiv2, hq]
    exact Nat.mul_le_mul_left (2 * r) h3

/-! ### Part 3: Explicit constructions achieving `target k` -/

lemma finRotate_val {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    (finRotate k i).val = if i.val + 1 = k then 0 else i.val + 1 := by
  cases k with
  | zero => omega
  | succ k' =>
    by_cases h : i.val + 1 = k' + 1
    · have hi : i = Fin.last k' := Fin.ext (by simp [Fin.last]; omega)
      simp [hi]
    · simp only [h, ↓reduceIte]
      have hlt : i.val < k' := by omega
      simpa using congrArg Fin.val (finRotate_of_lt hlt)

/-- Construction for odd `k = 2 * r + 1` (`r ≥ 1`). -/
lemma exists_magic_odd (r : ℕ) (hr : 1 ≤ r) :
    ∃ v m : Fin (2 * r + 1) → ℕ, IsMagic (2 * r + 1) v m ∧
      (∑ i, v i) = target (2 * r + 1) := by
  let k := 2 * r + 1
  let v : Fin k → ℕ := fun i =>
    if i.val % 2 = 0 then i.val / 2 + 1 else r + 2 + i.val / 2
  let m : Fin k → ℕ := fun i =>
    if i.val = 2 * r then 4 * r + 2 else 4 * r + 1 - i.val
  have hv_range : ∀ i : Fin k, 1 ≤ v i ∧ v i ≤ 2 * r + 1 := by
    intro i; dsimp only [v]; split_ifs <;> omega
  have hm_range : ∀ i : Fin k, 2 * r + 2 ≤ m i ∧ m i ≤ 4 * r + 2 := by
    intro i; dsimp only [m]; split_ifs <;> omega
  have hv_inj : Function.Injective v := by
    intro i j hij
    ext
    dsimp only [v] at hij
    split_ifs at hij <;> omega
  have hm_inj : Function.Injective m := by
    intro i j hij
    ext
    dsimp only [m] at hij
    split_ifs at hij <;> omega
  have hinj : Function.Injective (Sum.elim v m) := by
    intro x y hxy
    rcases x with i | i <;> rcases y with j | j
    · exact congrArg Sum.inl (hv_inj hxy)
    · exfalso; have := (hv_range i).2; have := (hm_range j).1; simp only [Sum.elim_inl, Sum.elim_inr] at hxy; omega
    · exfalso; have := (hv_range j).2; have := (hm_range i).1; simp only [Sum.elim_inl, Sum.elim_inr] at hxy; omega
    · exact congrArg Sum.inr (hm_inj hxy)
  have hmem : ∀ x : Fin k ⊕ Fin k, Sum.elim v m x ∈ Finset.Icc 1 (2 * k) := by
    rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Finset.mem_Icc]
    · have := hv_range i; omega
    · have := hm_range i; omega
  have hside : ∀ i : Fin k, v i + m i + v (finRotate k i) = 5 * r + 4 := by
    intro i
    have hrot := finRotate_val (by omega : 1 ≤ k) i
    dsimp only [v, m]
    rw [hrot]
    split_ifs <;> omega
  have hv_img : Finset.univ.image v = Finset.Icc 1 k := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      rw [Finset.mem_Icc]; exact hv_range i
    · rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin,
        Nat.card_Icc]
      omega
  have hsum : (∑ i, v i) = target k := by
    have h1 : (∑ i : Fin k, v i) = ∑ y ∈ Finset.Icc 1 k, y := by
      rw [← hv_img, Finset.sum_image (fun _ _ _ _ heq => hv_inj heq)]
    rw [h1, sum_Icc_one]
    simp only [target, k]
    have hodd : (2 * r + 1) % 2 = 1 := by omega
    simp [hodd]
  exact ⟨v, m, ⟨hinj, hmem, 5 * r + 4, hside⟩, hsum⟩

/-- Explicit witness for `k = 4`. -/
lemma exists_magic_four :
    ∃ v m : Fin 4 → ℕ, IsMagic 4 v m ∧ (∑ i, v i) = target 4 := by
  let v : Fin 4 → ℕ := ![1, 6, 2, 3]
  let m : Fin 4 → ℕ := ![5, 4, 7, 8]
  refine ⟨v, m, ⟨?_, ?_, 12, ?_⟩, ?_⟩
  · intro x y hxy
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [v, m] at hxy ⊢
  · rintro (i | i) <;> fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · decide

/-- Explicit witness for `k = 6`. -/
lemma exists_magic_six :
    ∃ v m : Fin 6 → ℕ, IsMagic 6 v m ∧ (∑ i, v i) = target 6 := by
  let v : Fin 6 → ℕ := ![1, 9, 2, 3, 4, 5]
  let m : Fin 6 → ℕ := ![7, 6, 12, 10, 8, 11]
  refine ⟨v, m, ⟨?_, ?_, 17, ?_⟩, ?_⟩
  · intro x y hxy
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [v, m] at hxy ⊢
  · rintro (i | i) <;> fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · decide

/-- Unified vertex-set sum helper for `V = {1, ..., 2r - 1} ∪ {3r}` (`r ≥ 2`). -/
lemma sum_even_V {k r : ℕ} (hk : k = 2 * r) (hr : 2 ≤ r) {v : Fin k → ℕ}
    (hv_inj : Function.Injective v)
    (hv_mem : ∀ i, v i ∈ insert (3 * r) (Finset.Icc 1 (2 * r - 1))) :
    (∑ i, v i) = target k := by
  subst hk
  have hnotmem : 3 * r ∉ Finset.Icc 1 (2 * r - 1) := by
    simp only [Finset.mem_Icc]; omega
  have himg : Finset.univ.image v = insert (3 * r) (Finset.Icc 1 (2 * r - 1)) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact hv_mem i
    · rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hnotmem, Nat.card_Icc]
      omega
  have hsum : (∑ i, v i) = ∑ y ∈ insert (3 * r) (Finset.Icc 1 (2 * r - 1)), y := by
    rw [← himg, Finset.sum_image (fun _ _ _ _ heq => hv_inj heq)]
  rw [hsum, Finset.sum_insert hnotmem, sum_Icc_one]
  simp only [target]
  have hev : (2 * r) % 2 = 0 := by omega
  simp only [hev, Nat.zero_ne_one, ↓reduceIte]
  have h1 : (2 * r - 1) * (2 * r - 1 + 1) / 2 = r * (2 * r - 1) := by
    rw [show 2 * r - 1 + 1 = 2 * r by omega]
    rw [mul_two_right_div_two (2 * r - 1) r, mul_comm]
  have h2 : 2 * r * (2 * r + 2) / 2 = 2 * r * (r + 1) := by
    rw [show 2 * r + 2 = 2 * (r + 1) by omega]
    exact mul_two_right_div_two (2 * r) (r + 1)
  rw [h1, h2]
  zify [show 1 ≤ 2 * r by omega]
  ring

/-- Construction for `k = 4 * t` (`r = 2 * t`, `t ≥ 2`), with `s = t + 2, p = t - 1`. -/
lemma exists_magic_mod4_zero (t : ℕ) (ht : 2 ≤ t) :
    ∃ v m : Fin (4 * t) → ℕ, IsMagic (4 * t) v m ∧ (∑ i, v i) = target (4 * t) := by
  let r := 2 * t
  let k := 4 * t
  let A : ℕ → ℕ := fun j => if j < t + 1 then j + 1 else j + 2
  let B : ℕ → ℕ := fun j =>
    if j = 0 then 6 * t
    else if j < t - 1 then 2 * t + 1 + j
    else if j = t - 1 then t + 2
    else 2 * t + j
  let v : Fin k → ℕ := fun i => if i.val % 2 = 0 then A (i.val / 2) else B (i.val / 2)
  let m : Fin k → ℕ := fun i =>
    if i.val = 0 then 4 * t + 1
    else if i.val = 1 then 4 * t
    else if i.val < 2 * t - 2 then 8 * t - i.val
    else if i.val = 2 * t - 2 then 8 * t
    else if i.val = 2 * t - 1 then 8 * t - 1
    else if i.val = 2 * t then 6 * t + 1
    else if i.val = 2 * t + 1 then 6 * t - 1
    else if i.val < 4 * t - 1 then 8 * t - i.val
    else 6 * t + 2
  have hv_mem : ∀ i : Fin k, v i ∈ insert (3 * r) (Finset.Icc 1 (2 * r - 1)) := by
    intro i
    simp only [Finset.mem_insert, Finset.mem_Icc, v, A, B, r]
    split_ifs <;> omega
  have hv_inj : Function.Injective v := by
    intro i j hij
    ext
    dsimp only [v, A, B] at hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
      simp only [hi, hj, ↓reduceIte] at hij <;> split_ifs at hij <;> omega
  have hm_bounds : ∀ i : Fin k, 4 * t ≤ m i ∧ m i ≤ 8 * t ∧ m i ≠ 6 * t := by
    intro i
    dsimp only [m]
    split_ifs <;> omega
  have hm_inj : Function.Injective m := by
    let mInv : ℕ → ℕ := fun y =>
      if y = 4 * t + 1 then 0
      else if y = 4 * t then 1
      else if 6 * t + 3 ≤ y ∧ y ≤ 8 * t - 2 then 8 * t - y
      else if y = 8 * t then 2 * t - 2
      else if y = 8 * t - 1 then 2 * t - 1
      else if y = 6 * t + 1 then 2 * t
      else if y = 6 * t - 1 then 2 * t + 1
      else if 4 * t + 2 ≤ y ∧ y ≤ 6 * t - 2 then 8 * t - y
      else 4 * t - 1
    have hinv : ∀ i : Fin k, mInv (m i) = i.val := by
      intro i
      by_cases h0 : i.val = 0
      · have hm : m i = 4 * t + 1 := by dsimp only [m]; rw [if_pos h0]
        rw [hm]; dsimp only [mInv]; rw [if_pos rfl]; omega
      by_cases h1 : i.val = 1
      · have hm : m i = 4 * t := by dsimp only [m]; rw [if_neg h0, if_pos h1]
        rw [hm]; dsimp only [mInv]; rw [if_neg (by omega), if_pos rfl]; omega
      by_cases h2 : i.val < 2 * t - 2
      · have hm : m i = 8 * t - i.val := by dsimp only [m]; rw [if_neg h0, if_neg h1, if_pos h2]
        rw [hm]; dsimp only [mInv]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      by_cases h3 : i.val = 2 * t - 2
      · have hm : m i = 8 * t := by dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
        rw [hm]; dsimp only [mInv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; omega
      by_cases h4 : i.val = 2 * t - 1
      · have hm : m i = 8 * t - 1 := by
          dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
        rw [hm]; dsimp only [mInv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; omega
      by_cases h5 : i.val = 2 * t
      · have hm : m i = 6 * t + 1 := by
          dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
        rw [hm]; dsimp only [mInv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos rfl]; omega
      by_cases h6 : i.val = 2 * t + 1
      · have hm : m i = 6 * t - 1 := by
          dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
        rw [hm]; dsimp only [mInv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos rfl]; omega
      by_cases h7 : i.val < 4 * t - 1
      · have hm : m i = 8 * t - i.val := by
          dsimp only [m]
          rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
        rw [hm]; dsimp only [mInv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      · have hm : m i = 6 * t + 2 := by
          dsimp only [m]
          rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7]
        rw [hm]; dsimp only [mInv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
    intro i j hij
    ext
    have := congrArg mInv hij
    rwa [hinv i, hinv j] at this
  have hinj : Function.Injective (Sum.elim v m) := by
    intro x y hxy
    rcases x with i | i <;> rcases y with j | j
    · exact congrArg Sum.inl (hv_inj hxy)
    · exfalso
      have hv1 := hv_mem i
      have hm1 := hm_bounds j
      simp only [Finset.mem_insert, Finset.mem_Icc, r] at hv1
      simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      omega
    · exfalso
      have hv1 := hv_mem j
      have hm1 := hm_bounds i
      simp only [Finset.mem_insert, Finset.mem_Icc, r] at hv1
      simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      omega
    · exact congrArg Sum.inr (hm_inj hxy)
  have hmem : ∀ x : Fin k ⊕ Fin k, Sum.elim v m x ∈ Finset.Icc 1 (2 * k) := by
    rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Finset.mem_Icc]
    · have hv1 := hv_mem i
      simp only [Finset.mem_insert, Finset.mem_Icc, r] at hv1
      omega
    · have hm1 := hm_bounds i
      omega
  have hside : ∀ i : Fin k, v i + m i + v (finRotate k i) = 10 * t + 2 := by
    intro i
    have hrot := finRotate_val (by omega : 1 ≤ k) i
    have hv_even : ∀ q : Fin k, q.val % 2 = 0 → v q = A (q.val / 2) := fun q hq => by
      dsimp only [v]; rw [if_pos hq]
    have hv_odd : ∀ q : Fin k, q.val % 2 ≠ 0 → v q = B (q.val / 2) := fun q hq => by
      dsimp only [v]; rw [if_neg hq]
    by_cases h0 : i.val = 0
    · have hm : m i = 4 * t + 1 := by dsimp only [m]; rw [if_pos h0]
      have hr1 : (finRotate k i).val = 1 := by rw [hrot, if_neg (by omega)]; omega
      rw [hm, hv_even i (by omega), hv_odd (finRotate k i) (by omega), h0, hr1]
      dsimp only [A, B]; split_ifs <;> omega
    by_cases h1 : i.val = 1
    · have hm : m i = 4 * t := by dsimp only [m]; rw [if_neg h0, if_pos h1]
      have hr1 : (finRotate k i).val = 2 := by rw [hrot, if_neg (by omega)]; omega
      rw [hm, hv_odd i (by omega), hv_even (finRotate k i) (by omega), h1, hr1]
      dsimp only [A, B]; split_ifs <;> omega
    by_cases h2 : i.val < 2 * t - 2
    · have hm : m i = 8 * t - i.val := by dsimp only [m]; rw [if_neg h0, if_neg h1, if_pos h2]
      have hr1 : (finRotate k i).val = i.val + 1 := by rw [hrot, if_neg (by omega)]
      rw [hm]
      by_cases hp : i.val % 2 = 0
      · rw [hv_even i hp, hv_odd (finRotate k i) (by omega), hr1]
        dsimp only [A, B]; split_ifs <;> omega
      · rw [hv_odd i hp, hv_even (finRotate k i) (by omega), hr1]
        dsimp only [A, B]; split_ifs <;> omega
    by_cases h3 : i.val = 2 * t - 2
    · have hm : m i = 8 * t := by dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
      have hr1 : (finRotate k i).val = 2 * t - 1 := by rw [hrot, if_neg (by omega)]; omega
      rw [hm, hv_even i (by omega), hv_odd (finRotate k i) (by omega), h3, hr1]
      dsimp only [A, B]; split_ifs <;> omega
    by_cases h4 : i.val = 2 * t - 1
    · have hm : m i = 8 * t - 1 := by
        dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
      have hr1 : (finRotate k i).val = 2 * t := by rw [hrot, if_neg (by omega)]; omega
      rw [hm, hv_odd i (by omega), hv_even (finRotate k i) (by omega), h4, hr1]
      dsimp only [A, B]; split_ifs <;> omega
    by_cases h5 : i.val = 2 * t
    · have hm : m i = 6 * t + 1 := by
        dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
      have hr1 : (finRotate k i).val = 2 * t + 1 := by rw [hrot, if_neg (by omega)]; omega
      rw [hm, hv_even i (by omega), hv_odd (finRotate k i) (by omega), h5, hr1]
      dsimp only [A, B]; split_ifs <;> omega
    by_cases h6 : i.val = 2 * t + 1
    · have hm : m i = 6 * t - 1 := by
        dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
      have hr1 : (finRotate k i).val = 2 * t + 2 := by rw [hrot, if_neg (by omega)]; omega
      rw [hm, hv_odd i (by omega), hv_even (finRotate k i) (by omega), h6, hr1]
      dsimp only [A, B]; split_ifs <;> omega
    by_cases h7 : i.val < 4 * t - 1
    · have hm : m i = 8 * t - i.val := by
        dsimp only [m]
        rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_pos h7]
      have hr1 : (finRotate k i).val = i.val + 1 := by rw [hrot, if_neg (by omega)]
      rw [hm]
      by_cases hp : i.val % 2 = 0
      · rw [hv_even i hp, hv_odd (finRotate k i) (by omega), hr1]
        dsimp only [A, B]; split_ifs <;> omega
      · rw [hv_odd i hp, hv_even (finRotate k i) (by omega), hr1]
        dsimp only [A, B]; split_ifs <;> omega
    · have h8 : i.val = 4 * t - 1 := by omega
      have hm : m i = 6 * t + 2 := by
        dsimp only [m]
        rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7]
      have hr1 : (finRotate k i).val = 0 := by rw [hrot, if_pos (by omega)]
      rw [hm, hv_odd i (by omega), hv_even (finRotate k i) (by omega), h8, hr1]
      dsimp only [A, B]; split_ifs <;> omega
  have hv_sum : (∑ i : Fin k, v i) = target k :=
    sum_even_V (k := k) (r := 2 * t) (by omega) (by omega) hv_inj hv_mem
  exact ⟨v, m, ⟨hinj, hmem, 10 * t + 2, hside⟩, hv_sum⟩

/-- Construction for `k = 4 * t + 2` (`r = 2 * t + 1`, `t ≥ 2`), with `s = t + 1, p = t`. -/
lemma exists_magic_mod4_two (t : ℕ) (ht : 2 ≤ t) :
    ∃ v m : Fin (4 * t + 2) → ℕ, IsMagic (4 * t + 2) v m ∧ (∑ i, v i) = target (4 * t + 2) := by
  let r := 2 * t + 1
  let k := 4 * t + 2
  let A : ℕ → ℕ := fun j => if j < t then j + 1 else j + 2
  let B : ℕ → ℕ := fun j =>
    if j = 0 then 6 * t + 3
    else if j < t then 2 * t + 2 + j
    else if j = t then t + 1
    else 2 * t + 1 + j
  let v : Fin k → ℕ := fun i => if i.val % 2 = 0 then A (i.val / 2) else B (i.val / 2)
  let m : Fin k → ℕ := fun i =>
    if i.val = 0 then 4 * t + 3
    else if i.val = 1 then 4 * t + 2
    else if i.val < 2 * t - 1 then 8 * t + 4 - i.val
    else if i.val = 2 * t - 1 then 6 * t + 4
    else if i.val = 2 * t then 8 * t + 4
    else if i.val = 2 * t + 1 then 8 * t + 3
    else if i.val < 4 * t + 1 then 8 * t + 4 - i.val
    else 6 * t + 5
  have hv_mem : ∀ i : Fin k, v i ∈ insert (3 * r) (Finset.Icc 1 (2 * r - 1)) := by
    intro i
    simp only [Finset.mem_insert, Finset.mem_Icc, v, A, B, r]
    split_ifs <;> omega
  have hv_inj : Function.Injective v := by
    intro i j hij
    ext
    dsimp only [v, A, B] at hij
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
      simp only [hi, hj, ↓reduceIte] at hij <;> split_ifs at hij <;> omega
  have hm_bounds : ∀ i : Fin k, 4 * t + 2 ≤ m i ∧ m i ≤ 8 * t + 4 ∧ m i ≠ 6 * t + 3 := by
    intro i
    dsimp only [m]
    split_ifs <;> omega
  have hm_inj : Function.Injective m := by
    let mInv : ℕ → ℕ := fun y =>
      if y = 4 * t + 3 then 0
      else if y = 4 * t + 2 then 1
      else if 6 * t + 6 ≤ y ∧ y ≤ 8 * t + 2 then 8 * t + 4 - y
      else if y = 6 * t + 4 then 2 * t - 1
      else if y = 8 * t + 4 then 2 * t
      else if y = 8 * t + 3 then 2 * t + 1
      else if 4 * t + 4 ≤ y ∧ y ≤ 6 * t + 2 then 8 * t + 4 - y
      else 4 * t + 1
    have hinv : ∀ i : Fin k, mInv (m i) = i.val := by
      intro i
      by_cases h0 : i.val = 0
      · have hm : m i = 4 * t + 3 := by dsimp only [m]; rw [if_pos h0]
        rw [hm]; dsimp only [mInv]; rw [if_pos rfl]; omega
      by_cases h1 : i.val = 1
      · have hm : m i = 4 * t + 2 := by dsimp only [m]; rw [if_neg h0, if_pos h1]
        rw [hm]; dsimp only [mInv]; rw [if_neg (by omega), if_pos rfl]; omega
      by_cases h2 : i.val < 2 * t - 1
      · have hm : m i = 8 * t + 4 - i.val := by dsimp only [m]; rw [if_neg h0, if_neg h1, if_pos h2]
        rw [hm]; dsimp only [mInv]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      by_cases h3 : i.val = 2 * t - 1
      · have hm : m i = 6 * t + 4 := by dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
        rw [hm]; dsimp only [mInv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; omega
      by_cases h4 : i.val = 2 * t
      · have hm : m i = 8 * t + 4 := by
          dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
        rw [hm]; dsimp only [mInv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]; omega
      by_cases h5 : i.val = 2 * t + 1
      · have hm : m i = 8 * t + 3 := by
          dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
        rw [hm]; dsimp only [mInv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos rfl]; omega
      by_cases h6 : i.val < 4 * t + 1
      · have hm : m i = 8 * t + 4 - i.val := by
          dsimp only [m]
          rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
        rw [hm]; dsimp only [mInv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
      · have hm : m i = 6 * t + 5 := by
          dsimp only [m]
          rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
        rw [hm]; dsimp only [mInv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
    intro i j hij
    ext
    have := congrArg mInv hij
    rwa [hinv i, hinv j] at this
  have hinj : Function.Injective (Sum.elim v m) := by
    intro x y hxy
    rcases x with i | i <;> rcases y with j | j
    · exact congrArg Sum.inl (hv_inj hxy)
    · exfalso
      have hv1 := hv_mem i
      have hm1 := hm_bounds j
      simp only [Finset.mem_insert, Finset.mem_Icc, r] at hv1
      simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      omega
    · exfalso
      have hv1 := hv_mem j
      have hm1 := hm_bounds i
      simp only [Finset.mem_insert, Finset.mem_Icc, r] at hv1
      simp only [Sum.elim_inl, Sum.elim_inr] at hxy
      omega
    · exact congrArg Sum.inr (hm_inj hxy)
  have hmem : ∀ x : Fin k ⊕ Fin k, Sum.elim v m x ∈ Finset.Icc 1 (2 * k) := by
    rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Finset.mem_Icc]
    · have hv1 := hv_mem i
      simp only [Finset.mem_insert, Finset.mem_Icc, r] at hv1
      omega
    · have hm1 := hm_bounds i
      omega
  have hside : ∀ i : Fin k, v i + m i + v (finRotate k i) = 10 * t + 7 := by
    intro i
    have hrot := finRotate_val (by omega : 1 ≤ k) i
    have hv_even : ∀ q : Fin k, q.val % 2 = 0 → v q = A (q.val / 2) := fun q hq => by
      dsimp only [v]; rw [if_pos hq]
    have hv_odd : ∀ q : Fin k, q.val % 2 ≠ 0 → v q = B (q.val / 2) := fun q hq => by
      dsimp only [v]; rw [if_neg hq]
    by_cases h0 : i.val = 0
    · have hm : m i = 4 * t + 3 := by dsimp only [m]; rw [if_pos h0]
      have hr1 : (finRotate k i).val = 1 := by rw [hrot, if_neg (by omega)]; omega
      rw [hm, hv_even i (by omega), hv_odd (finRotate k i) (by omega), h0, hr1]
      dsimp only [A, B]; split_ifs <;> omega
    by_cases h1 : i.val = 1
    · have hm : m i = 4 * t + 2 := by dsimp only [m]; rw [if_neg h0, if_pos h1]
      have hr1 : (finRotate k i).val = 2 := by rw [hrot, if_neg (by omega)]; omega
      rw [hm, hv_odd i (by omega), hv_even (finRotate k i) (by omega), h1, hr1]
      dsimp only [A, B]; split_ifs <;> omega
    by_cases h2 : i.val < 2 * t - 1
    · have hm : m i = 8 * t + 4 - i.val := by dsimp only [m]; rw [if_neg h0, if_neg h1, if_pos h2]
      have hr1 : (finRotate k i).val = i.val + 1 := by rw [hrot, if_neg (by omega)]
      rw [hm]
      by_cases hp : i.val % 2 = 0
      · rw [hv_even i hp, hv_odd (finRotate k i) (by omega), hr1]
        dsimp only [A, B]; split_ifs <;> omega
      · rw [hv_odd i hp, hv_even (finRotate k i) (by omega), hr1]
        dsimp only [A, B]; split_ifs <;> omega
    by_cases h3 : i.val = 2 * t - 1
    · have hm : m i = 6 * t + 4 := by dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3]
      have hr1 : (finRotate k i).val = 2 * t := by rw [hrot, if_neg (by omega)]; omega
      rw [hm, hv_odd i (by omega), hv_even (finRotate k i) (by omega), h3, hr1]
      dsimp only [A, B]; split_ifs <;> omega
    by_cases h4 : i.val = 2 * t
    · have hm : m i = 8 * t + 4 := by
        dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
      have hr1 : (finRotate k i).val = 2 * t + 1 := by rw [hrot, if_neg (by omega)]; omega
      rw [hm, hv_even i (by omega), hv_odd (finRotate k i) (by omega), h4, hr1]
      dsimp only [A, B]; split_ifs <;> omega
    by_cases h5 : i.val = 2 * t + 1
    · have hm : m i = 8 * t + 3 := by
        dsimp only [m]; rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
      have hr1 : (finRotate k i).val = 2 * t + 2 := by rw [hrot, if_neg (by omega)]; omega
      rw [hm, hv_odd i (by omega), hv_even (finRotate k i) (by omega), h5, hr1]
      dsimp only [A, B]; split_ifs <;> omega
    by_cases h6 : i.val < 4 * t + 1
    · have hm : m i = 8 * t + 4 - i.val := by
        dsimp only [m]
        rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
      have hr1 : (finRotate k i).val = i.val + 1 := by rw [hrot, if_neg (by omega)]
      rw [hm]
      by_cases hp : i.val % 2 = 0
      · rw [hv_even i hp, hv_odd (finRotate k i) (by omega), hr1]
        dsimp only [A, B]; split_ifs <;> omega
      · rw [hv_odd i hp, hv_even (finRotate k i) (by omega), hr1]
        dsimp only [A, B]; split_ifs <;> omega
    · have h7 : i.val = 4 * t + 1 := by omega
      have hm : m i = 6 * t + 5 := by
        dsimp only [m]
        rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
      have hr1 : (finRotate k i).val = 0 := by rw [hrot, if_pos (by omega)]
      rw [hm, hv_odd i (by omega), hv_even (finRotate k i) (by omega), h7, hr1]
      dsimp only [A, B]; split_ifs <;> omega
  have hv_sum : (∑ i : Fin k, v i) = target k :=
    sum_even_V (k := k) (r := 2 * t + 1) (by omega) (by omega) hv_inj hv_mem
  exact ⟨v, m, ⟨hinj, hmem, 10 * t + 7, hside⟩, hv_sum⟩

lemma exists_magic (k : ℕ) (hk : 3 ≤ k) :
    ∃ v m : Fin k → ℕ, IsMagic k v m ∧ (∑ i, v i) = target k := by
  by_cases hodd : k % 2 = 1
  · obtain ⟨r, hr⟩ : ∃ r, k = 2 * r + 1 := ⟨k / 2, by omega⟩
    subst hr
    exact exists_magic_odd r (by omega)
  · by_cases h4 : k = 4
    · subst h4; exact exists_magic_four
    · by_cases h6 : k = 6
      · subst h6; exact exists_magic_six
      · by_cases hm4 : k % 4 = 0
        · obtain ⟨t, ht⟩ : ∃ t, k = 4 * t := ⟨k / 4, by omega⟩
          subst ht
          exact exists_magic_mod4_zero t (by omega)
        · obtain ⟨t, ht⟩ : ∃ t, k = 4 * t + 2 := ⟨k / 4, by omega⟩
          subst ht
          exact exists_magic_mod4_two t (by omega)

end OMA.P_oeis_a343052

open OMA.P_oeis_a343052 OMA.S_oeis_a343052 in
theorem OMA.solution : type_of% @OMA.S_oeis_a343052.main := by
  intro k hk
  rw [A265225_eq_target k (by omega)]
  unfold T3
  obtain ⟨v, m, hmagic, hsum⟩ := exists_magic k hk
  apply le_antisymm
  · exact Nat.sInf_le ⟨v, m, hmagic, hsum⟩
  · refine le_csInf ⟨target k, v, m, hmagic, hsum⟩ ?_
    rintro s ⟨v', m', hmagic', rfl⟩
    exact lower_bound_of_isMagic (by omega) hmagic'
