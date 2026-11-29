import OMAStatements.S_oeis_a367621
import Mathlib

/-!
Proof of oeis-a367621: the base-3 comma sequence starting at 1 is infinite and visits
1 2^{1+4j} and 2 0^{2+4j} in order for every j >= 0.

Following the initial block [1, 5, 12, 13] reaching 2 * 3^2 = 18 at j = 0, each cycle
from v(j) = 18 * 81^j to u(j+1) = 486 * 81^j - 1 and v(j+1) = 1458 * 81^j decomposes into
eight arithmetic-progression runs (steps +12 in leading-1 intervals and +15 in leading-2
intervals, parametrized by k = (81^j - 1) / 80) connected by short bounded transitions.
-/

namespace OMAP_oeis_a367621

open OMA.S_oeis_a367621

theorem lead1_comma (m x y : ℕ) (hlo : 3 ^ m ≤ y) (hhi : y < 2 * 3 ^ m)
    (hstep : y = x + 3 * (x % 3) + 1) : commaChild x y := by
  have hypos : 0 < y := lt_of_lt_of_le (by positivity) hlo
  have hpow : y < 3 ^ (m + 1) := by rw [pow_succ]; omega
  have hlog : Nat.log 3 y = m := (Nat.log_eq_iff (Or.inr ⟨by decide, hypos.ne'⟩)).mpr ⟨hlo, hpow⟩
  have hdiv : y / 3 ^ m = 1 := by
    have hp : 0 < 3 ^ m := by positivity
    rw [show y = 3 ^ m * 1 + (y - 3 ^ m) by omega, Nat.mul_add_div hp,
      Nat.div_eq_of_lt (by omega), add_zero]
  exact ⟨hypos, by rw [hlog, hdiv]; exact hstep⟩

theorem lead2_comma (m x y : ℕ) (hlo : 2 * 3 ^ m ≤ y) (hhi : y < 3 ^ (m + 1))
    (hstep : y = x + 3 * (x % 3) + 2) : commaChild x y := by
  have hypos : 0 < y := lt_of_lt_of_le (by positivity) hlo
  have h1 : 3 ^ m ≤ y := by omega
  have hlog : Nat.log 3 y = m := (Nat.log_eq_iff (Or.inr ⟨by decide, hypos.ne'⟩)).mpr ⟨h1, hhi⟩
  have hdiv : y / 3 ^ m = 2 := by
    have hp : 0 < 3 ^ m := by positivity
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
    rw [show y = 3 ^ m * 2 + (y - 2 * 3 ^ m) by omega, Nat.mul_add_div hp,
      Nat.div_eq_of_lt (by omega), add_zero]
  exact ⟨hypos, by rw [hlog, hdiv]; exact hstep⟩

theorem list_len_pos {α : Type*} {L : List α} (h : L ≠ []) : 0 < L.length := by
  cases L with
  | nil => exact absurd rfl h
  | cons _ _ => simp

structure GoodChain (L : List ℕ) (a b : ℕ) : Prop where
  head_eq : ∀ h : L ≠ [], L.head h = a
  chain : ∀ i, (hi : i + 1 < L.length) → commaChild L[i] L[i + 1]
  empty_eq : L = [] → a = b
  last_step : ∀ h : L ≠ [], commaChild (L.getLast h) b

theorem goodChain_nil (a : ℕ) : GoodChain [] a a where
  head_eq h := absurd rfl h
  chain i hi := by simp at hi
  empty_eq _ := rfl
  last_step h := absurd rfl h

theorem goodChain_singleton {a b : ℕ} (hab : commaChild a b) : GoodChain [a] a b where
  head_eq _ := rfl
  chain i hi := by simp at hi
  empty_eq h := by simp at h
  last_step _ := hab

theorem goodChain_cons {a b c : ℕ} {L : List ℕ} (hab : commaChild a b)
    (hbc : GoodChain L b c) : GoodChain (a :: L) a c where
  head_eq _ := rfl
  chain i hi := by
    cases i with
    | zero =>
      have hne : L ≠ [] := by intro he; rw [he] at hi; simp at hi
      have h0 : L[0]'(list_len_pos hne) = b := by
        rw [← List.head_eq_getElem]; exact hbc.head_eq hne
      simpa [h0] using hab
    | succ k =>
      exact hbc.chain k (by simpa using hi)
  empty_eq h := by simp at h
  last_step _ := by
    by_cases hL : L = []
    · subst hL; rw [← hbc.empty_eq rfl]; simpa using hab
    · simpa [List.getLast_cons hL] using hbc.last_step hL

theorem goodChain_append {L1 L2 : List ℕ} {a b c : ℕ}
    (h1 : GoodChain L1 a b) (h2 : GoodChain L2 b c) : GoodChain (L1 ++ L2) a c := by
  by_cases h1e : L1 = []
  · subst h1e; rw [h1.empty_eq rfl]; simpa using h2
  by_cases h2e : L2 = []
  · subst h2e; rw [← h2.empty_eq rfl]; simpa using h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _; rw [List.head_append_of_ne_nil h1e]; exact h1.head_eq h1e
  · intro i hi
    have hi' : i + 1 < L1.length + L2.length := by simpa [List.length_append] using hi
    by_cases hi1 : i + 1 < L1.length
    · have hl : (L1 ++ L2)[i]'(by omega) = L1[i]'(by omega) := List.getElem_append_left (by omega)
      have hr : (L1 ++ L2)[i + 1]'hi = L1[i + 1]'hi1 := List.getElem_append_left hi1
      rw [hl, hr]
      exact h1.chain i hi1
    · by_cases hi2 : i < L1.length
      · have hleft : (L1 ++ L2)[i]'(by omega) = L1.getLast h1e := by
          rw [List.getElem_append_left hi2, List.getLast_eq_getElem]; congr 1; omega
        have hright : (L1 ++ L2)[i + 1]'hi = b := by
          rw [List.getElem_append_right (by omega)]
          have hlen2 : 0 < L2.length := list_len_pos h2e
          have h0 : L2[i + 1 - L1.length]'(by omega) = L2[0]'hlen2 := by congr 1; omega
          rw [h0, ← List.head_eq_getElem]
          exact h2.head_eq h2e
        rw [hleft, hright]
        exact h1.last_step h1e
      · have hl : (L1 ++ L2)[i]'(by omega) = L2[i - L1.length]'(by omega) :=
          List.getElem_append_right (by omega)
        have hr : (L1 ++ L2)[i + 1]'hi = L2[(i - L1.length) + 1]'(by omega) := by
          rw [List.getElem_append_right (by omega)]; congr 1; omega
        rw [hl, hr]
        exact h2.chain (i - L1.length) (by omega)
  · intro h; simp [h1e] at h
  · intro hne; rw [List.getLast_append_of_ne_nil hne h2e]; exact h2.last_step h2e

def block1 (x : ℕ) : List ℕ := [x, x + 1, x + 5]

theorem block1_ok (m x : ℕ) (hmod : x % 3 = 0) (hlo : 3 ^ m ≤ x)
    (hhi : x + 12 < 2 * 3 ^ m) : GoodChain (block1 x) x (x + 12) := by
  refine goodChain_cons (lead1_comma m x (x + 1) (by omega) (by omega) (by omega))
    (goodChain_cons (lead1_comma m (x + 1) (x + 5) (by omega) (by omega) (by omega))
      (goodChain_singleton (lead1_comma m (x + 5) (x + 12) (by omega) (by omega) (by omega))))

def run1 (x q : ℕ) : List ℕ := (List.range q).flatMap (fun i => block1 (x + 12 * i))

theorem run1_ok (m x q : ℕ) (hmod : x % 3 = 0) (hlo : 3 ^ m ≤ x)
    (hhi : x + 12 * q < 2 * 3 ^ m) : GoodChain (run1 x q) x (x + 12 * q) := by
  induction q with
  | zero => simp [run1, goodChain_nil]
  | succ k ih =>
    rw [run1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hb : GoodChain (block1 (x + 12 * k)) (x + 12 * k) (x + 12 * (k + 1)) := by
      have h := block1_ok m (x + 12 * k) (by omega) (by omega) (by omega)
      rwa [show x + 12 * k + 12 = x + 12 * (k + 1) by omega] at h
    exact goodChain_append (ih (by omega)) hb

def block2 (x : ℕ) : List ℕ := [x, x + 2, x + 10]

theorem block2_ok (m x : ℕ) (hmod : x % 3 = 0) (hlo : 2 * 3 ^ m ≤ x)
    (hhi : x + 15 < 3 ^ (m + 1)) : GoodChain (block2 x) x (x + 15) := by
  refine goodChain_cons (lead2_comma m x (x + 2) (by omega) (by omega) (by omega))
    (goodChain_cons (lead2_comma m (x + 2) (x + 10) (by omega) (by omega) (by omega))
      (goodChain_singleton (lead2_comma m (x + 10) (x + 15) (by omega) (by omega) (by omega))))

def run2 (x q : ℕ) : List ℕ := (List.range q).flatMap (fun i => block2 (x + 15 * i))

theorem run2_ok (m x q : ℕ) (hmod : x % 3 = 0) (hlo : 2 * 3 ^ m ≤ x)
    (hhi : x + 15 * q < 3 ^ (m + 1)) : GoodChain (run2 x q) x (x + 15 * q) := by
  induction q with
  | zero => simp [run2, goodChain_nil]
  | succ k ih =>
    rw [run2, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hb : GoodChain (block2 (x + 15 * k)) (x + 15 * k) (x + 15 * (k + 1)) := by
      have h := block2_ok m (x + 15 * k) (by omega) (by omega) (by omega)
      rwa [show x + 15 * k + 15 = x + 15 * (k + 1) by omega] at h
    exact goodChain_append (ih (by omega)) hb

def kpow (j : ℕ) : ℕ := (81 ^ j - 1) / 80

theorem kpow_spec (j : ℕ) : 81 ^ j = 80 * kpow j + 1 := by
  have h : 80 ∣ 81 ^ j - 1 := by
    induction j with
    | zero => simp
    | succ m ih =>
      have h1 : 1 ≤ 81 ^ m := Nat.one_le_pow _ _ (by decide)
      have heq : 81 ^ (m + 1) - 1 = 81 * (81 ^ m - 1) + 80 := by rw [pow_succ]; omega
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right ih 81) dvd_rfl
  have h1 : 1 ≤ 81 ^ j := Nat.one_le_pow _ _ (by decide)
  have hd := Nat.mul_div_cancel' h
  dsimp [kpow]; omega

def cycList (j : ℕ) : List ℕ :=
  let t := 81 ^ j
  let k := kpow j
  run2 (18 * t) (48 * k) ++
  [27 * t - 9, 27 * t - 7] ++
  run1 (27 * t) (180 * k + 1) ++
  [54 * t - 15, 54 * t - 14, 54 * t - 10, 54 * t - 3, 54 * t - 2] ++
  run2 (54 * t + 3) (144 * k) ++
  [81 * t - 24, 81 * t - 22, 81 * t - 14, 81 * t - 9, 81 * t - 7] ++
  run1 (81 * t) (540 * k + 6) ++
  [162 * t - 9, 162 * t - 8, 162 * t - 4, 162 * t + 4] ++
  run2 (162 * t + 9) (432 * k + 4) ++
  [243 * t - 12, 243 * t - 10, 243 * t - 2, 243 * t + 2] ++
  run1 (243 * t + 9) (1620 * k + 19) ++
  [486 * t - 6, 486 * t - 5, 486 * t - 1, 486 * t + 7] ++
  run2 (486 * t + 12) (1296 * k + 15) ++
  [729 * t - 6, 729 * t - 4] ++
  run1 (729 * t + 3) (4860 * k + 60) ++
  [1458 * t - 6, 1458 * t - 5]

theorem pow3_4j (j : ℕ) : 3 ^ (4 * j) = 81 ^ j := by
  rw [pow_mul, show (3 : ℕ) ^ 4 = 81 by decide]

theorem cycList_ne_nil (j : ℕ) : cycList j ≠ [] := by
  intro h
  simp only [cycList, List.append_eq_nil_iff, List.cons_ne_nil, and_false, false_and] at h

theorem u_mem_cycList (j : ℕ) : 2 * 3 ^ (1 + 4 * j + 4) - 1 ∈ cycList j := by
  have heq : 2 * 3 ^ (1 + 4 * j + 4) - 1 = 486 * 81 ^ j - 1 := by
    rw [show 1 + 4 * j + 4 = 5 + 4 * j by omega, pow_add, pow3_4j]
    congr 1; ring
  rw [heq]
  simp [cycList]

theorem cycList_ok (j : ℕ) :
    GoodChain (cycList j) (18 * 81 ^ j) (1458 * 81 ^ j) := by
  dsimp only [cycList]
  set t := 81 ^ j
  set k := kpow j
  have hk : t = 80 * k + 1 := kpow_spec j
  have hp2 : 3 ^ (2 + 4 * j) = 9 * t := by rw [pow_add, pow3_4j]; ring
  have hp3 : 3 ^ (3 + 4 * j) = 27 * t := by rw [pow_add, pow3_4j]; ring
  have hp4 : 3 ^ (4 + 4 * j) = 81 * t := by rw [pow_add, pow3_4j]; ring
  have hp5 : 3 ^ (5 + 4 * j) = 243 * t := by rw [pow_add, pow3_4j]; ring
  have hp6 : 3 ^ (6 + 4 * j) = 729 * t := by rw [pow_add, pow3_4j]; ring
  have hp7 : 3 ^ (7 + 4 * j) = 2187 * t := by rw [pow_add, pow3_4j]; ring
  have hr1 : GoodChain (run2 (18 * t) (48 * k)) (18 * t) (27 * t - 9) := by
    have h := run2_ok (2 + 4 * j) (18 * t) (48 * k) (by omega) (by rw [hp2]; omega) (by rw [pow_succ, hp2]; omega)
    rwa [show 18 * t + 15 * (48 * k) = 27 * t - 9 by omega] at h
  have hb12 : GoodChain [27 * t - 9, 27 * t - 7] (27 * t - 9) (27 * t) :=
    goodChain_cons (lead2_comma (2 + 4 * j) (27 * t - 9) (27 * t - 7) (by rw [hp2]; omega) (by rw [pow_succ, hp2]; omega) (by omega))
      (goodChain_singleton (lead1_comma (3 + 4 * j) (27 * t - 7) (27 * t) (by rw [hp3]) (by rw [hp3]; omega) (by omega)))
  have hr2 : GoodChain (run1 (27 * t) (180 * k + 1)) (27 * t) (54 * t - 15) := by
    have h := run1_ok (3 + 4 * j) (27 * t) (180 * k + 1) (by omega) (by rw [hp3]) (by rw [hp3]; omega)
    rwa [show 27 * t + 12 * (180 * k + 1) = 54 * t - 15 by omega] at h
  have hb23 : GoodChain [54 * t - 15, 54 * t - 14, 54 * t - 10, 54 * t - 3, 54 * t - 2] (54 * t - 15) (54 * t + 3) :=
    goodChain_cons (lead1_comma (3 + 4 * j) _ _ (by rw [hp3]; omega) (by rw [hp3]; omega) (by omega))
      (goodChain_cons (lead1_comma (3 + 4 * j) _ _ (by rw [hp3]; omega) (by rw [hp3]; omega) (by omega))
        (goodChain_cons (lead1_comma (3 + 4 * j) _ _ (by rw [hp3]; omega) (by rw [hp3]; omega) (by omega))
          (goodChain_cons (lead1_comma (3 + 4 * j) _ _ (by rw [hp3]; omega) (by rw [hp3]; omega) (by omega))
            (goodChain_singleton (lead2_comma (3 + 4 * j) _ _ (by rw [hp3]; omega) (by rw [pow_succ, hp3]; omega) (by omega))))))
  have hr3 : GoodChain (run2 (54 * t + 3) (144 * k)) (54 * t + 3) (81 * t - 24) := by
    have h := run2_ok (3 + 4 * j) (54 * t + 3) (144 * k) (by omega) (by rw [hp3]; omega) (by rw [pow_succ, hp3]; omega)
    rwa [show 54 * t + 3 + 15 * (144 * k) = 81 * t - 24 by omega] at h
  have hb34 : GoodChain [81 * t - 24, 81 * t - 22, 81 * t - 14, 81 * t - 9, 81 * t - 7] (81 * t - 24) (81 * t) :=
    goodChain_cons (lead2_comma (3 + 4 * j) _ _ (by rw [hp3]; omega) (by rw [pow_succ, hp3]; omega) (by omega))
      (goodChain_cons (lead2_comma (3 + 4 * j) _ _ (by rw [hp3]; omega) (by rw [pow_succ, hp3]; omega) (by omega))
        (goodChain_cons (lead2_comma (3 + 4 * j) _ _ (by rw [hp3]; omega) (by rw [pow_succ, hp3]; omega) (by omega))
          (goodChain_cons (lead2_comma (3 + 4 * j) _ _ (by rw [hp3]; omega) (by rw [pow_succ, hp3]; omega) (by omega))
            (goodChain_singleton (lead1_comma (4 + 4 * j) _ _ (by rw [hp4]) (by rw [hp4]; omega) (by omega))))))
  have hr4 : GoodChain (run1 (81 * t) (540 * k + 6)) (81 * t) (162 * t - 9) := by
    have h := run1_ok (4 + 4 * j) (81 * t) (540 * k + 6) (by omega) (by rw [hp4]) (by rw [hp4]; omega)
    rwa [show 81 * t + 12 * (540 * k + 6) = 162 * t - 9 by omega] at h
  have hb45 : GoodChain [162 * t - 9, 162 * t - 8, 162 * t - 4, 162 * t + 4] (162 * t - 9) (162 * t + 9) :=
    goodChain_cons (lead1_comma (4 + 4 * j) _ _ (by rw [hp4]; omega) (by rw [hp4]; omega) (by omega))
      (goodChain_cons (lead1_comma (4 + 4 * j) _ _ (by rw [hp4]; omega) (by rw [hp4]; omega) (by omega))
        (goodChain_cons (lead2_comma (4 + 4 * j) _ _ (by rw [hp4]; omega) (by rw [pow_succ, hp4]; omega) (by omega))
          (goodChain_singleton (lead2_comma (4 + 4 * j) _ _ (by rw [hp4]; omega) (by rw [pow_succ, hp4]; omega) (by omega)))))
  have hr5 : GoodChain (run2 (162 * t + 9) (432 * k + 4)) (162 * t + 9) (243 * t - 12) := by
    have h := run2_ok (4 + 4 * j) (162 * t + 9) (432 * k + 4) (by omega) (by rw [hp4]; omega) (by rw [pow_succ, hp4]; omega)
    rwa [show 162 * t + 9 + 15 * (432 * k + 4) = 243 * t - 12 by omega] at h
  have hb56 : GoodChain [243 * t - 12, 243 * t - 10, 243 * t - 2, 243 * t + 2] (243 * t - 12) (243 * t + 9) :=
    goodChain_cons (lead2_comma (4 + 4 * j) _ _ (by rw [hp4]; omega) (by rw [pow_succ, hp4]; omega) (by omega))
      (goodChain_cons (lead2_comma (4 + 4 * j) _ _ (by rw [hp4]; omega) (by rw [pow_succ, hp4]; omega) (by omega))
        (goodChain_cons (lead1_comma (5 + 4 * j) _ _ (by rw [hp5]; omega) (by rw [hp5]; omega) (by omega))
          (goodChain_singleton (lead1_comma (5 + 4 * j) _ _ (by rw [hp5]; omega) (by rw [hp5]; omega) (by omega)))))
  have hr6 : GoodChain (run1 (243 * t + 9) (1620 * k + 19)) (243 * t + 9) (486 * t - 6) := by
    have h := run1_ok (5 + 4 * j) (243 * t + 9) (1620 * k + 19) (by omega) (by rw [hp5]; omega) (by rw [hp5]; omega)
    rwa [show 243 * t + 9 + 12 * (1620 * k + 19) = 486 * t - 6 by omega] at h
  have hb67 : GoodChain [486 * t - 6, 486 * t - 5, 486 * t - 1, 486 * t + 7] (486 * t - 6) (486 * t + 12) :=
    goodChain_cons (lead1_comma (5 + 4 * j) _ _ (by rw [hp5]; omega) (by rw [hp5]; omega) (by omega))
      (goodChain_cons (lead1_comma (5 + 4 * j) _ _ (by rw [hp5]; omega) (by rw [hp5]; omega) (by omega))
        (goodChain_cons (lead2_comma (5 + 4 * j) _ _ (by rw [hp5]; omega) (by rw [pow_succ, hp5]; omega) (by omega))
          (goodChain_singleton (lead2_comma (5 + 4 * j) _ _ (by rw [hp5]; omega) (by rw [pow_succ, hp5]; omega) (by omega)))))
  have hr7 : GoodChain (run2 (486 * t + 12) (1296 * k + 15)) (486 * t + 12) (729 * t - 6) := by
    have h := run2_ok (5 + 4 * j) (486 * t + 12) (1296 * k + 15) (by omega) (by rw [hp5]; omega) (by rw [pow_succ, hp5]; omega)
    rwa [show 486 * t + 12 + 15 * (1296 * k + 15) = 729 * t - 6 by omega] at h
  have hb78 : GoodChain [729 * t - 6, 729 * t - 4] (729 * t - 6) (729 * t + 3) :=
    goodChain_cons (lead2_comma (5 + 4 * j) _ _ (by rw [hp5]; omega) (by rw [pow_succ, hp5]; omega) (by omega))
      (goodChain_singleton (lead1_comma (6 + 4 * j) _ _ (by rw [hp6]; omega) (by rw [hp6]; omega) (by omega)))
  have hr8 : GoodChain (run1 (729 * t + 3) (4860 * k + 60)) (729 * t + 3) (1458 * t - 6) := by
    have h := run1_ok (6 + 4 * j) (729 * t + 3) (4860 * k + 60) (by omega) (by rw [hp6]; omega) (by rw [hp6]; omega)
    rwa [show 729 * t + 3 + 12 * (4860 * k + 60) = 1458 * t - 6 by omega] at h
  have hb8v : GoodChain [1458 * t - 6, 1458 * t - 5] (1458 * t - 6) (1458 * t) :=
    goodChain_cons (lead1_comma (6 + 4 * j) _ _ (by rw [hp6]; omega) (by rw [hp6]; omega) (by omega))
      (goodChain_singleton (lead2_comma (6 + 4 * j) _ _ (by rw [hp6]; omega) (by rw [pow_succ, hp6]; omega) (by omega)))
  exact goodChain_append (goodChain_append (goodChain_append (goodChain_append
    (goodChain_append (goodChain_append (goodChain_append (goodChain_append
      (goodChain_append (goodChain_append (goodChain_append (goodChain_append
        (goodChain_append (goodChain_append (goodChain_append hr1 hb12) hr2) hb23) hr3) hb34) hr4) hb45)
          hr5) hb56) hr6) hb67) hr7) hb78) hr8) hb8v

def blocks : ℕ → List ℕ
  | 0 => [1, 5, 12, 13]
  | j + 1 => cycList j

def blockTarget : ℕ → ℕ
  | 0 => 1
  | j + 1 => 18 * 81 ^ j

theorem blocks_ne_nil (m : ℕ) : blocks m ≠ [] := by
  cases m with
  | zero => simp [blocks]
  | succ j => exact cycList_ne_nil j

theorem blocks_ok (m : ℕ) : GoodChain (blocks m) (blockTarget m) (blockTarget (m + 1)) := by
  cases m with
  | zero =>
    dsimp [blocks, blockTarget]
    refine goodChain_cons ?_ (goodChain_cons ?_ (goodChain_cons ?_ (goodChain_singleton ?_))) <;>
      unfold commaChild <;> decide
  | succ j =>
    have h := cycList_ok j
    rwa [show blockTarget (j + 2) = 1458 * 81 ^ j by simp [blockTarget, pow_succ]; ring]

def nthFrom (m k : ℕ) : ℕ :=
  if h : k < (blocks m).length then (blocks m)[k]
  else nthFrom (m + 1) (k - (blocks m).length)
termination_by k
decreasing_by
  have hpos : 0 < (blocks m).length := list_len_pos (blocks_ne_nil m)
  omega

theorem nthFrom_lt {m k : ℕ} (h : k < (blocks m).length) : nthFrom m k = (blocks m)[k] := by
  rw [nthFrom, dif_pos h]

theorem nthFrom_ge {m k : ℕ} (h : ¬ k < (blocks m).length) :
    nthFrom m k = nthFrom (m + 1) (k - (blocks m).length) := by
  rw [nthFrom, dif_neg h]

theorem nthFrom_zero_eq (m : ℕ) :
    nthFrom m 0 = blockTarget m := by
  have hpos : 0 < (blocks m).length := list_len_pos (blocks_ne_nil m)
  rw [nthFrom_lt hpos]
  simpa [List.head_eq_getElem] using (blocks_ok m).head_eq (blocks_ne_nil m)

theorem nthFrom_step (m k : ℕ) :
    commaChild (nthFrom m k) (nthFrom m (k + 1)) := by
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    by_cases h1 : k + 1 < (blocks m).length
    · have h0 : k < (blocks m).length := by omega
      rw [nthFrom_lt h0, nthFrom_lt h1]
      exact (blocks_ok m).chain k h1
    · by_cases h0 : k < (blocks m).length
      · rw [nthFrom_lt h0, nthFrom_ge h1, show k + 1 - (blocks m).length = 0 by omega, nthFrom_zero_eq]
        have hlast : (blocks m)[k] = (blocks m).getLast (blocks_ne_nil m) := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        rw [hlast]
        exact (blocks_ok m).last_step (blocks_ne_nil m)
      · rw [nthFrom_ge h0, nthFrom_ge h1]
        have hk : k + 1 - (blocks m).length = (k - (blocks m).length) + 1 := by omega
        have hlt : k - (blocks m).length < k := by
          have hpos : 0 < (blocks m).length := list_len_pos (blocks_ne_nil m)
          omega
        rw [hk]
        exact ih (k - (blocks m).length) hlt (m + 1)

def cumLen : ℕ → ℕ
  | 0 => 0
  | m + 1 => cumLen m + (blocks m).length

theorem nthFrom_cumLen (m r : ℕ) : nthFrom 0 (cumLen m + r) = nthFrom m r := by
  induction m generalizing r with
  | zero => simp [cumLen]
  | succ k ih =>
    rw [cumLen, add_assoc, ih ((blocks k).length + r), nthFrom_ge (by omega),
      show (blocks k).length + r - (blocks k).length = r by omega]

theorem ofDigits_rep2 (k : ℕ) : Nat.ofDigits 3 (List.replicate k 2 ++ [1]) = 2 * 3 ^ k - 1 := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih, pow_succ]
    have hpos : 1 ≤ 2 * 3 ^ m := by have := Nat.one_le_pow m 3 (by decide); omega
    omega

theorem ofDigits_rep0 (k : ℕ) : Nat.ofDigits 3 (List.replicate k 0 ++ [2]) = 2 * 3 ^ k := by
  induction k with
  | zero => decide
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, Nat.ofDigits_cons, ih, pow_succ]
    ring

theorem main_proof : ∃ f : ℕ → ℕ, f 0 = 1 ∧ (∀ n, commaChild (f n) (f (n + 1))) ∧
    ∀ j : ℕ, ∃ a b : ℕ, a < b ∧
      f a = Nat.ofDigits 3 (List.replicate (1 + 4 * j) 2 ++ [1]) ∧
      f b = Nat.ofDigits 3 (List.replicate (2 + 4 * j) 0 ++ [2]) := by
  refine ⟨nthFrom 0, nthFrom_zero_eq 0, nthFrom_step 0, ?_⟩
  intro j
  rw [ofDigits_rep2, ofDigits_rep0]
  cases j with
  | zero =>
    refine ⟨1, 4, by decide, ?_, ?_⟩
    · simp [nthFrom, blocks]
    · have hlen : (blocks 0).length = 4 := rfl
      have h1 : cumLen 1 + 0 = 4 := by simp [cumLen, hlen]
      rw [← h1, nthFrom_cumLen, nthFrom_zero_eq, blockTarget]
      decide
  | succ j' =>
    obtain ⟨idx, hlt, hidx⟩ := List.mem_iff_getElem.mp (u_mem_cycList j')
    have hidx' : (cycList j')[idx] = 2 * 3 ^ (1 + 4 * (j' + 1)) - 1 := by
      rwa [show 1 + 4 * (j' + 1) = 1 + 4 * j' + 4 by omega]
    have hlt' : idx < (blocks (j' + 1)).length := hlt
    refine ⟨cumLen (j' + 1) + idx, cumLen (j' + 2), by simp only [cumLen]; omega, ?_, ?_⟩
    · rw [nthFrom_cumLen, nthFrom_lt hlt']
      simpa [blocks] using hidx'
    · rw [← add_zero (cumLen (j' + 2)), nthFrom_cumLen, nthFrom_zero_eq]
      simp only [blockTarget, show 2 + 4 * (j' + 1) = 6 + 4 * j' by omega, pow_add, pow3_4j]
      ring

end OMAP_oeis_a367621

theorem OMA.solution : type_of% @OMA.S_oeis_a367621.main :=
  OMAP_oeis_a367621.main_proof
