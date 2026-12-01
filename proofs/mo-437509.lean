import OMAStatements.S_mo_437509

/-!
Proof of `OMA.S_mo_437509.main` by strong induction on `w.length` for arbitrary `w : List Bool`.
Let `zBits w m := w.map (!) ++ [false] ++ List.replicate (m + 1) true`, `r := w.count true`,
and `revEval r p y := ∑ k ∈ Finset.Icc 1 (r + 2), y ^ (k - 1) * p.coeff (r + 2 - k)`.
We prove `aBits (zBits w m).length (zBits w m) * (r + 1)! = revEval r (row w.length w) (m + 1)`
for all `w : List Bool` and `m : ℕ`:
- `w = []`: both equal `m + 2`.
- `w = false :: w'`: both `aBits` and `row` drop the leading `false`/`true` and reduce to `w'`.
- `w = true :: w'`: write `w' = replicate k false ++ w₂` (`w₂ = []` or `w₂ = true :: w₃`).
  - If `w₂ = []`, both equal `(2 * k + m + 3) * (m + 2)`.
  - If `w₂ = true :: w₃` and `false ∉ w₃` (`w₃ = replicate s true`), both reduce via
    `aBits (replicate a false ++ replicate b true) = choose (a + b) a` and the closed form
    for `revEval s (row s (replicate s true)) (m + 1)`.
  - If `w₂ = true :: w₃` and `false ∈ w₃`, `(fillRun w₃).map (!) = clearFirst (w₃.map (!))`
    identifies the second `aBits` branch with `zBits (fill w₂) m`, closing the induction on
    `w'` and `fill w₂` (both strictly shorter than `w`).
-/

namespace OMA.P_mo_437509

open OMA.S_mo_437509
open scoped BigOperators

private def zBits (w : List Bool) (m : ℕ) : List Bool :=
  w.map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true

private lemma zBits_length (w : List Bool) (m : ℕ) :
    (zBits w m).length = w.length + m + 2 := by
  simp [zBits]; omega

private lemma true_mem_zBits (w : List Bool) (m : ℕ) : true ∈ zBits w m := by
  simp [zBits]

private noncomputable def revEval (r : ℕ) (p : Polynomial ℕ) (y : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 (r + 2), y ^ (k - 1) * p.coeff (r + 2 - k)

private lemma revEval_add (r : ℕ) (p q : Polynomial ℕ) (y : ℕ) :
    revEval r (p + q) y = revEval r p y + revEval r q y := by
  simp only [revEval, Polynomial.coeff_add, mul_add, Finset.sum_add_distrib]

private lemma revEval_C_mul_X_mul (r c : ℕ) (p : Polynomial ℕ) (y : ℕ) :
    revEval (r + 1) (Polynomial.C c * Polynomial.X * p) y = c * revEval r p y := by
  dsimp [revEval]
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hlast : y ^ (r + 3 - 1) * (Polynomial.C c * Polynomial.X * p).coeff (r + 3 - (r + 3)) = 0 := by
    simp [mul_assoc]
  rw [show r + 1 + 2 = r + 3 by omega, hlast, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hsub : r + 3 - k = (r + 2 - k) + 1 := by omega
  rw [hsub, mul_assoc (Polynomial.C c), Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  ring

private lemma revEval_shift (r : ℕ) (p : Polynomial ℕ) (y : ℕ) (hp : p.natDegree ≤ r + 1) :
    revEval (r + 1) p y = y * revEval r p y := by
  dsimp [revEval]
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega), Finset.sum_insert (by simp)]
  have h0 : p.coeff (r + 1 + 2 - 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [h0, mul_zero, zero_add]
  have hmap : ∑ k ∈ Finset.Icc (1 + 1) (r + 1 + 2), y ^ (k - 1) * p.coeff (r + 1 + 2 - k) =
      ∑ k ∈ Finset.Icc 1 (r + 2), y ^ ((k + 1) - 1) * p.coeff (r + 1 + 2 - (k + 1)) := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 2; omega
  rw [hmap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
  have hk2 : r + 1 + 2 - (k + 1) = r + 2 - k := by omega
  rw [hk1, hk2, pow_succ']
  ring

private lemma aBits_replicate_true_append (k d : ℕ) (xs : List Bool) (hk : k ≤ d) :
    aBits d (List.replicate k true ++ xs) = aBits (d - k) xs := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [List.replicate_succ, List.cons_append]
    have hstep : aBits (d + (k + 1)) (true :: (List.replicate k true ++ xs)) =
        aBits (d + k) (List.replicate k true ++ xs) := by
      rw [show d + (k + 1) = (d + k) + 1 by omega]; rfl
    rw [hstep, ih (d + k) (by omega)]
    congr 1; omega

private lemma aBits_false_replicate_true_append (k : ℕ) (xs : List Bool) (_ht : true ∈ xs) :
    aBits (1 + k + xs.length) (false :: (List.replicate k true ++ xs)) =
      k * aBits xs.length xs + aBits (1 + xs.length) (false :: xs) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlen : 1 + (k + 1) + xs.length = (1 + k + xs.length) + 1 := by omega
    rw [List.replicate_succ, List.cons_append]
    have hstep : aBits ((1 + k + xs.length) + 1) (false :: true :: (List.replicate k true ++ xs)) =
        aBits (1 + k + xs.length) (true :: (List.replicate k true ++ xs)) +
          aBits (1 + k + xs.length) (clearFirst (true :: (List.replicate k true ++ xs))) := by
      simp [aBits]
    rw [hlen, hstep]
    have h1 : aBits (1 + k + xs.length) (true :: (List.replicate k true ++ xs)) = aBits xs.length xs := by
      rw [show true :: (List.replicate k true ++ xs) = List.replicate (k + 1) true ++ xs by
        rw [List.replicate_succ, List.cons_append]]
      rw [aBits_replicate_true_append (k + 1) (1 + k + xs.length) xs (by omega)]
      congr 1; omega
    have hcf : clearFirst (true :: (List.replicate k true ++ xs)) =
        false :: (List.replicate k true ++ xs) := rfl
    rw [h1, hcf, ih]
    ring

private lemma clearFirst_replicate_false_true (a b : ℕ) :
    clearFirst (List.replicate a false ++ List.replicate (b + 1) true) =
      List.replicate (a + 1) false ++ List.replicate b true := by
  induction a with
  | zero => simp [List.replicate_succ, clearFirst]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, clearFirst, ih]
    simp [List.replicate_succ]

private lemma aBits_replicate_false_true_aux (n : ℕ) :
    ∀ a b : ℕ, a + b = n →
      aBits (a + b) (List.replicate a false ++ List.replicate b true) = Nat.choose (a + b) a := by
  induction n with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | succ n ih =>
    intro a b hab
    cases a with
    | zero =>
      simp only [Nat.zero_add, List.replicate_zero, List.nil_append, Nat.choose_zero_right]
      cases b with
      | zero => rfl
      | succ b =>
        rw [List.replicate_succ, aBits]
        have := ih 0 b (by omega)
        simpa using this
    | succ a =>
      cases b with
      | zero =>
        simp only [Nat.add_zero, List.replicate_zero, List.append_nil, Nat.choose_self]
        rw [List.replicate_succ, aBits]
        have hnot : ¬ (true ∈ List.replicate a false) := by simp
        simp only [hnot, ↓reduceIte, add_zero]
        have := ih a 0 (by omega)
        simpa using this
      | succ b =>
        have hlen : (a + 1) + (b + 1) = n + 1 := by omega
        have hmem : true ∈ List.replicate a false ++ List.replicate (b + 1) true := by simp
        rw [List.replicate_succ, List.cons_append, hlen, aBits]
        simp only [hmem, ↓reduceIte]
        rw [clearFirst_replicate_false_true a b, ← hlen]
        have h1 := ih a (b + 1) (by omega)
        have h2 := ih (a + 1) b (by omega)
        rw [show a + (b + 1) = n by omega] at h1
        rw [show (a + 1) + b = n by omega] at h2
        rw [h1, h2]
        rw [show (a + 1) + (b + 1) = n + 1 by omega]
        rw [Nat.choose_succ_succ n a, add_comm]

private lemma aBits_replicate_false_true (a b : ℕ) :
    aBits (a + b) (List.replicate a false ++ List.replicate b true) = Nat.choose (a + b) a :=
  aBits_replicate_false_true_aux (a + b) a b rfl

private lemma row_replicate_false_append (k d : ℕ) (xs : List Bool) (hk : k ≤ d) :
    row d (List.replicate k false ++ xs) = row (d - k) xs := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [List.replicate_succ, List.cons_append]
    have hstep : row (d + (k + 1)) (false :: (List.replicate k false ++ xs)) =
        row (d + k) (List.replicate k false ++ xs) := by
      rw [show d + (k + 1) = (d + k) + 1 by omega]; rfl
    rw [hstep, ih (d + k) (by omega)]
    congr 1; omega

private lemma fill_replicate_false_append (k : ℕ) (xs : List Bool) :
    fill (List.replicate k false ++ xs) = List.replicate k false ++ fill xs := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, fill, ih]
    rfl

private lemma mul_choose_succ (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      calc
        (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1))
            = (k + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) +
                (k + 1 + 1) * (n + 1).choose (k + 1 + 1) := by ring
        _ = (n + 1) * n.choose k + (n + 1).choose (k + 1) + (n + 1) * n.choose (k + 1) := by
              rw [h1, h2]
        _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by
              rw [← Nat.choose_succ_succ n k]
        _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by ring

private lemma takeWhile_append_dropWhile_eq (p : Bool → Bool) (w : List Bool) :
    w.takeWhile p ++ w.dropWhile p = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases h : p b
    · simp [List.takeWhile, List.dropWhile, h]
    · simp [List.takeWhile, List.dropWhile, h, ih]

private lemma takeWhile_not_replicate_false_append (k : ℕ) (xs : List Bool)
    (hxs : xs = [] ∨ ∃ x xs', x = true ∧ xs = x :: xs') :
    (List.replicate k false ++ xs).takeWhile (fun b => !b) = List.replicate k false := by
  induction k with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rcases hxs with rfl | ⟨x, xs', rfl, rfl⟩ <;> simp [List.takeWhile]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.takeWhile]
    simp [ih]

private lemma repTrueRow_props (s m : ℕ) :
    (row s (List.replicate s true)).natDegree ≤ s + 1 ∧
      revEval s (row s (List.replicate s true)) (m + 1) =
        Nat.factorial (s + 1) * Nat.choose (m + s + 2) (s + 1) := by
  induction s with
  | zero =>
    simp only [row, Nat.zero_add, Nat.factorial_one, one_mul, Nat.choose_one_right]
    refine ⟨?_, ?_⟩
    · compute_degree!
    · dsimp [revEval]
      rw [Finset.sum_Icc_succ_top (by omega)]
      simp [Polynomial.coeff_one, Polynomial.coeff_X]
      ring
  | succ s ih =>
    rcases ih with ⟨ih_deg, ih_eval⟩
    have htake : (List.replicate s true).takeWhile (fun b => !b) = [] := by
      cases s <;> simp [List.replicate_succ]
    have hcount : (List.replicate s true).count true = s := by simp
    have hfill : fill (List.replicate s true) = List.replicate s true := by
      cases s with
      | zero => rfl
      | succ s =>
        rw [List.replicate_succ, fill]
        congr 1
        clear ih_deg ih_eval htake hcount
        induction s with
        | zero => rfl
        | succ s ihs => rw [List.replicate_succ, fillRun, ihs]
    have hrow : row (s + 1) (List.replicate (s + 1) true) =
        Polynomial.C (s + 2) * Polynomial.X * row s (List.replicate s true) +
          row s (List.replicate s true) := by
      rw [List.replicate_succ, row]
      simp only [htake, List.length_nil, hcount, hfill, Nat.zero_add, mul_one]
    refine ⟨?_, ?_⟩
    · rw [hrow]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by omega))
      calc
        (Polynomial.C (s + 2) * Polynomial.X * row s (List.replicate s true)).natDegree
            ≤ (Polynomial.C (s + 2) * Polynomial.X).natDegree +
                (row s (List.replicate s true)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + (s + 1) := by
              have h1 : (Polynomial.C (s + 2) * Polynomial.X).natDegree ≤ 1 := by compute_degree!
              omega
        _ = s + 2 := by omega
    · rw [hrow, revEval_add, revEval_C_mul_X_mul, revEval_shift s _ (m + 1) ih_deg, ih_eval]
      have hch : (s + 2) * Nat.choose (m + s + 3) (s + 2) =
          (m + s + 3) * Nat.choose (m + s + 2) (s + 1) :=
        mul_choose_succ (m + s + 2) (s + 1)
      have hfac : Nat.factorial (s + 2) = (s + 2) * Nat.factorial (s + 1) :=
        Nat.factorial_succ (s + 1)
      calc
        (s + 2) * (Nat.factorial (s + 1) * Nat.choose (m + s + 2) (s + 1)) +
            (m + 1) * (Nat.factorial (s + 1) * Nat.choose (m + s + 2) (s + 1))
            = Nat.factorial (s + 1) * ((m + s + 3) * Nat.choose (m + s + 2) (s + 1)) := by ring
        _ = Nat.factorial (s + 1) * ((s + 2) * Nat.choose (m + s + 3) (s + 2)) := by rw [hch]
        _ = Nat.factorial (s + 2) * Nat.choose (m + (s + 1) + 2) (s + 2) := by
            rw [hfac]; ring

private lemma clearFirst_append_of_mem (u v : List Bool) (hu : true ∈ u) :
    clearFirst (u ++ v) = clearFirst u ++ v := by
  induction u with
  | nil => simp at hu
  | cons b u ih =>
    cases b with
    | false =>
      simp only [List.mem_cons] at hu
      rw [List.cons_append, clearFirst, ih (hu.resolve_left (by decide)), clearFirst,
        List.cons_append]
    | true =>
      rw [List.cons_append, clearFirst, clearFirst, List.cons_append]

private lemma fillRun_props (w : List Bool) (hw : false ∈ w) :
    (fillRun w).length = w.length ∧
      (fillRun w).count true = w.count true + 1 ∧
      (fillRun w).map (fun b => !b) = clearFirst (w.map (fun b => !b)) := by
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    cases b with
    | false => simp [fillRun, clearFirst]
    | true =>
      simp only [List.mem_cons] at hw
      obtain ⟨hlen, hcnt, hmap⟩ := ih (hw.resolve_left (by decide))
      simp [fillRun, clearFirst, hlen, hcnt, hmap]

private lemma false_not_mem_eq_replicate (w : List Bool) (hw : false ∉ w) :
    w = List.replicate w.length true := by
  rw [List.eq_replicate_iff]
  refine ⟨rfl, ?_⟩
  intro x hx
  cases x
  · exact False.elim (hw hx)
  · rfl

private lemma dropWhile_not_head_true (w : List Bool) :
    w.dropWhile (fun b => !b) = [] ∨
      ∃ w₃, w.dropWhile (fun b => !b) = true :: w₃ := by
  induction w with
  | nil => left; rfl
  | cons b w ih =>
    cases b with
    | false => simpa [List.dropWhile] using ih
    | true => right; exact ⟨w, by simp [List.dropWhile]⟩

private lemma main_general_aux (n : ℕ) :
    ∀ w : List Bool, w.length ≤ n → ∀ m : ℕ,
      aBits (zBits w m).length (zBits w m) * Nat.factorial (w.count true + 1) =
        revEval (w.count true) (row w.length w) (m + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hwn m
    cases w with
    | nil =>
      simp only [zBits, List.map_nil, List.nil_append, List.count_nil, Nat.zero_add,
        Nat.factorial_one, mul_one, List.length_nil, row]
      have ha : ∀ t : ℕ, aBits (t + 1) (false :: List.replicate t true) = t + 1 := by
        intro t
        have h := aBits_replicate_false_true 1 t
        rw [show List.replicate 1 false ++ List.replicate t true =
            false :: List.replicate t true from rfl, show 1 + t = t + 1 by omega] at h
        simpa using h
      have hlen : ([false] ++ List.replicate (m + 1) true).length = (m + 1) + 1 := by simp
      rw [hlen, List.singleton_append, ha (m + 1)]
      dsimp [revEval]
      rw [Finset.sum_Icc_succ_top (by omega)]
      simp [Polynomial.coeff_one, Polynomial.coeff_X]
      omega
    | cons b w' =>
      cases b with
      | false =>
        have hlen_w : w'.length ≤ n - 1 := by simp only [List.length_cons] at hwn; omega
        have hih := ih (n - 1) (by simp only [List.length_cons] at hwn; omega) w' hlen_w m
        have hrow : row (false :: w').length (false :: w') = row w'.length w' := rfl
        have hcnt : (false :: w').count true = w'.count true := by simp
        have hz : zBits (false :: w') m = true :: zBits w' m := by simp [zBits]
        have ha : aBits (zBits (false :: w') m).length (zBits (false :: w') m) =
            aBits (zBits w' m).length (zBits w' m) := by
          rw [hz, List.length_cons]; rfl
        rw [hrow, hcnt, ha]
        exact hih
      | true =>
        let k := (w'.takeWhile (fun b => !b)).length
        let w₂ := w'.dropWhile (fun b => !b)
        have htake_eq : w'.takeWhile (fun b => !b) = List.replicate k false := by
          rw [List.eq_replicate_iff]
          refine ⟨rfl, ?_⟩
          intro x hx
          have := List.mem_takeWhile_imp hx
          simpa using this
        have hw'_split : w' = List.replicate k false ++ w₂ := by
          have := takeWhile_append_dropWhile_eq (fun b => !b) w'
          rw [htake_eq] at this
          exact this.symm
        have hk_le : k ≤ w'.length := by
          have hlen := congr_arg List.length hw'_split
          simp only [List.length_append, List.length_replicate] at hlen
          omega
        have hw₂_len : w₂.length + k = w'.length := by
          have hlen := congr_arg List.length hw'_split
          simp only [List.length_append, List.length_replicate] at hlen
          omega
        rcases dropWhile_not_head_true w' with hw₂_nil | ⟨w₃, hw₂_cons⟩
        · -- Case w₂ = []
          have hw'_rep : w' = List.replicate k false := by
            have h' := hw'_split
            change w' = List.replicate k false ++ w'.dropWhile (fun b => !b) at h'
            rw [hw₂_nil, List.append_nil] at h'
            exact h'
          have hcnt : (true :: w').count true = 1 := by
            rw [List.count_cons, hw'_rep, List.count_replicate]
            simp
          have htake' : (w'.takeWhile (fun b => !b)).length = k := rfl
          have hrow_eq : row (true :: w').length (true :: w') =
              Polynomial.C (2 * (k + 1)) * Polynomial.X * (1 + Polynomial.X) +
                (1 + Polynomial.X) := by
            rw [List.length_cons, row]
            have hcnt' : w'.count true = 0 := by rw [hw'_rep, List.count_replicate]; simp
            have hk_len : w'.length = k := by simp [hw'_rep]
            have hr1 : row w'.length w' = 1 + Polynomial.X := by
              rw [hk_len]; conv_lhs => arg 2; rw [hw'_rep]
              rw [← List.append_nil (List.replicate k false),
                row_replicate_false_append k k [] le_rfl, Nat.sub_self]
              rfl
            have hr2 : row w'.length (fill w') = 1 + Polynomial.X := by
              rw [hk_len]; conv_lhs => arg 2; rw [hw'_rep]
              rw [← List.append_nil (List.replicate k false), fill_replicate_false_append,
                row_replicate_false_append k k (fill []) le_rfl, Nat.sub_self]
              rfl
            simp only [hcnt', Nat.zero_add, htake', hr1, hr2]
          have hrev : revEval 1 (row (true :: w').length (true :: w')) (m + 1) =
              (2 * (k + 1) + (m + 1)) * (m + 2) := by
            rw [hrow_eq, revEval_add, revEval_C_mul_X_mul,
              revEval_shift 0 (1 + Polynomial.X) (m + 1) (by compute_degree!)]
            have h0 : revEval 0 (1 + Polynomial.X) (m + 1) = m + 2 := by
              dsimp [revEval]
              rw [Finset.sum_Icc_succ_top (by omega)]
              simp [Polynomial.coeff_one, Polynomial.coeff_X]
              omega
            rw [h0]; ring
          have hz_eq : zBits (true :: w') m =
              false :: (List.replicate k true ++ (false :: List.replicate (m + 1) true)) := by
            simp [zBits, hw'_rep, List.map_replicate]
          have hz_len : (zBits (true :: w') m).length =
              1 + k + (false :: List.replicate (m + 1) true).length := by
            rw [hz_eq]; simp; omega
          have ha_lhs : aBits (zBits (true :: w') m).length (zBits (true :: w') m) =
              k * (m + 2) + Nat.choose (m + 3) 2 := by
            rw [hz_len, hz_eq, aBits_false_replicate_true_append k _ (by simp)]
            have ha1 : aBits (false :: List.replicate (m + 1) true).length
                (false :: List.replicate (m + 1) true) = m + 2 := by
              have h := aBits_replicate_false_true 1 (m + 1)
              rw [show List.replicate 1 false ++ List.replicate (m + 1) true =
                  false :: List.replicate (m + 1) true from rfl,
                show 1 + (m + 1) = (false :: List.replicate (m + 1) true).length by simp; omega] at h
              rw [h, Nat.choose_one_right]; simp
            have ha2 : aBits (1 + (false :: List.replicate (m + 1) true).length)
                (false :: (false :: List.replicate (m + 1) true)) = Nat.choose (m + 3) 2 := by
              have h := aBits_replicate_false_true 2 (m + 1)
              rw [show List.replicate 2 false ++ List.replicate (m + 1) true =
                  false :: false :: List.replicate (m + 1) true from rfl,
                show 2 + (m + 1) = 1 + (false :: List.replicate (m + 1) true).length by simp; omega] at h
              rw [h]; congr 1; simp; omega
            rw [ha1, ha2]
          have hch2 : 2 * Nat.choose (m + 3) 2 = (m + 3) * (m + 2) := by
            have := Nat.choose_two_right (m + 3)
            rw [this]
            have hdiv : 2 ∣ (m + 3) * (m + 3 - 1) := Nat.even_mul_pred_self (m + 3) |>.two_dvd
            rw [Nat.mul_div_cancel' hdiv]
            have hsub : m + 3 - 1 = m + 2 := by omega
            rw [hsub]
          rw [hcnt, hrev, ha_lhs]
          norm_num [Nat.factorial]
          linarith
        · -- Case w₂ = true :: w₃
          have hw₂_eq : w₂ = true :: w₃ := hw₂_cons
          by_cases hfalse : false ∈ w₃
          · -- Subcase false ∈ w₃: both w' and fill w₂ are strictly shorter than true :: w'
            have hcnt_w' : w'.count true = w₂.count true := by
              conv_lhs => rw [hw'_split]
              rw [List.count_append, List.count_replicate]
              simp
            have hcnt_w : (true :: w').count true = w₂.count true + 1 := by
              simp [hcnt_w']
            have hfill_w' : fill w' = List.replicate k false ++ fill w₂ := by
              conv_lhs => rhs; rw [hw'_split]
              exact fill_replicate_false_append k w₂
            have hfill_w₂ : fill w₂ = true :: fillRun w₃ := by
              rw [hw₂_eq, fill]
            have hfr := fillRun_props w₃ hfalse
            have hfill_len : (fill w₂).length = w₂.length := by
              rw [hfill_w₂, hw₂_eq, List.length_cons, List.length_cons, hfr.1]
            have hfill_cnt : (fill w₂).count true = w₂.count true + 1 := by
              rw [hfill_w₂, hw₂_eq, List.count_cons, List.count_cons, hfr.2.1]; omega
            have hrow_w' : row w'.length w' = row w₂.length w₂ := by
              conv_lhs => arg 2; rw [hw'_split]
              rw [row_replicate_false_append k w'.length w₂ hk_le]
              congr 1; omega
            have hrow_fill : row w'.length (fill w') = row (fill w₂).length (fill w₂) := by
              rw [hfill_w', row_replicate_false_append k w'.length (fill w₂) hk_le, hfill_len]
              congr 1; omega
            have hih_w₂ := ih w₂.length (by simp only [List.length_cons] at hwn; omega) w₂ le_rfl m
            have hih_fill := ih (fill w₂).length (by
              simp only [List.length_cons] at hwn; rw [hfill_len]; omega) (fill w₂) le_rfl m
            rw [hfill_cnt] at hih_fill
            have hz_eq : zBits (true :: w') m =
                false :: (List.replicate k true ++ zBits w₂ m) := by
              simp [zBits, hw'_split, List.map_replicate, List.append_assoc]
            have hz_len : (zBits (true :: w') m).length = 1 + k + (zBits w₂ m).length := by
              rw [hz_eq]; simp; omega
            have hz_cf : clearFirst (zBits w₂ m) = zBits (fill w₂) m := by
              conv_lhs => rw [hw₂_eq]
              conv_rhs => rw [hfill_w₂]
              simp only [zBits, List.map_cons, Bool.not_true, List.cons_append, clearFirst,
                List.append_assoc]
              congr 1
              rw [clearFirst_append_of_mem (w₃.map (fun b => !b)) _ (by
                simp only [List.mem_map]; exact ⟨false, hfalse, rfl⟩)]
              rw [hfr.2.2]
            have ha_step : aBits (1 + (zBits w₂ m).length) (false :: zBits w₂ m) =
                aBits (zBits w₂ m).length (zBits w₂ m) +
                  aBits (zBits (fill w₂) m).length (zBits (fill w₂) m) := by
              rw [show 1 + (zBits w₂ m).length = (zBits w₂ m).length + 1 by omega, aBits,
                if_pos (true_mem_zBits w₂ m), hz_cf, zBits_length, zBits_length, hfill_len]
            have ha_lhs : aBits (zBits (true :: w') m).length (zBits (true :: w') m) =
                (k + 1) * aBits (zBits w₂ m).length (zBits w₂ m) +
                  aBits (zBits (fill w₂) m).length (zBits (fill w₂) m) := by
              rw [hz_len, hz_eq, aBits_false_replicate_true_append k _ (true_mem_zBits w₂ m), ha_step]
              ring
            have hrow_w : row (true :: w').length (true :: w') =
                Polynomial.C ((w₂.count true + 2) * (k + 1)) * Polynomial.X * row w₂.length w₂ +
                  row (fill w₂).length (fill w₂) := by
              rw [List.length_cons, row, hcnt_w', show (w'.takeWhile (fun b => !b)).length = k from rfl,
                hrow_w', hrow_fill]
            rw [hcnt_w, hrow_w, revEval_add, revEval_C_mul_X_mul, ← hih_w₂, ← hih_fill,
              ha_lhs, Nat.factorial_succ]
            ring
          · -- Subcase false ∉ w₃: w₂ = replicate (s + 1) true
            let s := w₃.length
            have hw₃_rep : w₃ = List.replicate s true := false_not_mem_eq_replicate w₃ hfalse
            have hw₂_rep : w₂ = List.replicate (s + 1) true := by
              rw [hw₂_eq, hw₃_rep, List.replicate_succ]
            have hcnt_w' : w'.count true = s + 1 := by
              conv_lhs => rw [hw'_split]
              rw [hw₂_rep, List.count_append, List.count_replicate, List.count_replicate]
              simp
            have hcnt_w : (true :: w').count true = s + 2 := by
              simp [hcnt_w']
            have hfill_w' : fill w' = w' := by
              conv_lhs => rhs; rw [hw'_split]
              rw [fill_replicate_false_append, hw₂_rep, List.replicate_succ, fill]
              have hfill_rep : fillRun (List.replicate s true) = List.replicate s true := by
                clear hwn ih hw'_split hk_le hw₂_len hw₂_eq hfalse hw₃_rep hw₂_rep hcnt_w' hcnt_w
                induction s with
                | zero => rfl
                | succ s ihs => rw [List.replicate_succ, fillRun, ihs]
              rw [hfill_rep, ← List.replicate_succ, ← hw₂_rep, ← hw'_split]
            have hrow_w' : row w'.length w' = row (s + 1) (List.replicate (s + 1) true) := by
              conv_lhs => rhs; rw [hw'_split, hw₂_rep]
              rw [row_replicate_false_append k w'.length _ hk_le]
              congr 1; simp only [hw₂_rep, List.length_replicate] at hw₂_len; omega
            have hrow_w : row (true :: w').length (true :: w') =
                Polynomial.C ((s + 3) * (k + 1)) * Polynomial.X *
                  row (s + 1) (List.replicate (s + 1) true) +
                  row (s + 1) (List.replicate (s + 1) true) := by
              rw [List.length_cons, row, hcnt_w',
                show (w'.takeWhile (fun b => !b)).length = k from rfl, hfill_w', hrow_w']
            obtain ⟨hdeg_rep, heval_rep⟩ := repTrueRow_props (s + 1) m
            have hrev : revEval (s + 2) (row (true :: w').length (true :: w')) (m + 1) =
                ((s + 3) * (k + 1) + (m + 1)) *
                  (Nat.factorial (s + 2) * Nat.choose (m + s + 3) (s + 2)) := by
              rw [hrow_w, revEval_add, revEval_C_mul_X_mul,
                revEval_shift (s + 1) _ (m + 1) hdeg_rep, heval_rep]
              rw [show m + (s + 1) + 2 = m + s + 3 by omega,
                show s + 1 + 1 = s + 2 by omega]
              ring
            have hz_eq : zBits (true :: w') m =
                false :: (List.replicate k true ++
                  (List.replicate (s + 2) false ++ List.replicate (m + 1) true)) := by
              rw [zBits, List.map_cons, Bool.not_true, List.cons_append]
              rw [hw'_split, hw₂_rep, List.map_append, List.map_replicate, Bool.not_false,
                List.map_replicate, Bool.not_true, List.cons_append, List.append_assoc,
                List.append_assoc]
              congr 2
              rw [← List.append_assoc, ← List.replicate_succ', show s + 1 + 1 = s + 2 by omega]
            have hz_len : (zBits (true :: w') m).length =
                1 + k + (List.replicate (s + 2) false ++ List.replicate (m + 1) true).length := by
              rw [hz_eq]; simp; omega
            have ha_lhs : aBits (zBits (true :: w') m).length (zBits (true :: w') m) =
                k * Nat.choose (m + s + 3) (s + 2) + Nat.choose (m + s + 4) (s + 3) := by
              rw [hz_len, hz_eq, aBits_false_replicate_true_append k _ (by simp)]
              have ha1 := aBits_replicate_false_true (s + 2) (m + 1)
              have ha2 := aBits_replicate_false_true (s + 3) (m + 1)
              have hlen1 : (List.replicate (s + 2) false ++ List.replicate (m + 1) true).length =
                  (s + 2) + (m + 1) := by simp
              have hlen2 : 1 + (List.replicate (s + 2) false ++ List.replicate (m + 1) true).length =
                  (s + 3) + (m + 1) := by simp; omega
              have hcons : false :: (List.replicate (s + 2) false ++ List.replicate (m + 1) true) =
                  List.replicate (s + 3) false ++ List.replicate (m + 1) true := by
                rw [← List.cons_append, ← List.replicate_succ]
              rw [hlen2, hlen1, hcons, ha1, ha2]
              rw [show (s + 2) + (m + 1) = m + s + 3 by omega,
                show (s + 3) + (m + 1) = m + s + 4 by omega]
            have hch : (s + 3) * Nat.choose (m + s + 4) (s + 3) =
                (m + s + 4) * Nat.choose (m + s + 3) (s + 2) :=
              mul_choose_succ (m + s + 3) (s + 2)
            rw [hcnt_w, hrev, ha_lhs, show s + 2 + 1 = s + 3 by omega, Nat.factorial_succ]
            calc
              (k * Nat.choose (m + s + 3) (s + 2) + Nat.choose (m + s + 4) (s + 3)) *
                  ((s + 3) * Nat.factorial (s + 2))
                  = k * Nat.choose (m + s + 3) (s + 2) * ((s + 3) * Nat.factorial (s + 2)) +
                      ((s + 3) * Nat.choose (m + s + 4) (s + 3)) * Nat.factorial (s + 2) := by ring
              _ = k * Nat.choose (m + s + 3) (s + 2) * ((s + 3) * Nat.factorial (s + 2)) +
                      ((m + s + 4) * Nat.choose (m + s + 3) (s + 2)) * Nat.factorial (s + 2) := by
                    rw [hch]
              _ = ((s + 3) * (k + 1) + (m + 1)) *
                      (Nat.factorial (s + 2) * Nat.choose (m + s + 3) (s + 2)) := by ring

theorem main : ∀ n m : ℕ, 0 < n →
    let w := true :: lowBits (Nat.log2 n) n
    let z := w.map (fun b => !b) ++ [false] ++ List.replicate (m + 1) true
    let r := w.count true
    (aBits z.length z : ℚ) = (1 / (Nat.factorial (r + 1) : ℚ)) *
      (∑ k ∈ Finset.Icc 1 (r + 2),
        ((m + 1 : ℕ) : ℚ) ^ (k - 1) * ((row w.length w).coeff (r + 2 - k) : ℚ)) := by
  intro n m _
  dsimp only
  let w := true :: lowBits (Nat.log2 n) n
  have hnat := main_general_aux w.length w le_rfl m
  have hq : ((aBits (zBits w m).length (zBits w m) * Nat.factorial (w.count true + 1) : ℕ) : ℚ) =
      ((revEval (w.count true) (row w.length w) (m + 1) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  have hfac_ne : (Nat.factorial (w.count true + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [Nat.cast_mul] at hq
  have hdiv : (aBits (zBits w m).length (zBits w m) : ℚ) =
      (1 / (Nat.factorial (w.count true + 1) : ℚ)) *
        ((revEval (w.count true) (row w.length w) (m + 1) : ℕ) : ℚ) := by
    field_simp [hfac_ne]
    linarith
  simpa [zBits, revEval, w] using hdiv

end OMA.P_mo_437509

theorem OMA.solution : type_of% @OMA.S_mo_437509.main := OMA.P_mo_437509.main
