import OMAStatements.S_mo_351457
import Mathlib

open OMA.S_mo_351457

private def tri (k : ℕ) : ℕ := k * (k + 1) / 2

private lemma sum_Icc_eq_tri (t : ℕ) : ∑ k ∈ Finset.Icc 1 t, k = tri t := by
  induction t with
  | zero => simp [tri]
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h2 : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
    have h2' : 2 ∣ (t + 1) * (t + 2) := (Nat.even_mul_succ_self (t + 1)).two_dvd
    have hmul : 2 * (tri t + (t + 1)) = 2 * tri (t + 1) := by
      simp only [tri]
      rw [Nat.mul_add, Nat.mul_div_cancel' h2, Nat.mul_div_cancel' h2']
      ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) hmul

private lemma sum_Icc_le_mul {n x : ℕ} (hx : 1 ≤ x) :
    ∑ y ∈ Finset.Icc 1 n, (if x * y ≤ n then 1 else 0) = n / x := by
  have hdiv : n / x ≤ n := Nat.div_le_self n x
  have heq : (Finset.Icc 1 n).filter (fun y => x * y ≤ n) = Finset.Icc 1 (n / x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hy1, _⟩, hmul⟩
      exact ⟨hy1, (Nat.le_div_iff_mul_le hx).mpr (by simpa [mul_comm] using hmul)⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨⟨hy1, hy2.trans hdiv⟩, ?_⟩
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hx).mp hy2
  rw [← Finset.sum_filter, Finset.sum_const, heq, Nat.card_Icc]
  simp

private lemma sum_Icc_mul_le_mul {n x : ℕ} (hx : 1 ≤ x) :
    ∑ y ∈ Finset.Icc 1 n, (if x * y ≤ n then y else 0) = tri (n / x) := by
  have hdiv : n / x ≤ n := Nat.div_le_self n x
  have heq : (Finset.Icc 1 n).filter (fun y => x * y ≤ n) = Finset.Icc 1 (n / x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hy1, _⟩, hmul⟩
      exact ⟨hy1, (Nat.le_div_iff_mul_le hx).mpr (by simpa [mul_comm] using hmul)⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨⟨hy1, hy2.trans hdiv⟩, ?_⟩
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hx).mp hy2
  rw [← Finset.sum_filter, heq, sum_Icc_eq_tri]

private def sqrtStep (n acc : ℕ) : ℕ → ℕ
  | 0 => acc
  | d + 1 =>
    let cand := acc + 2 ^ d
    if cand * cand ≤ n then sqrtStep n cand d else sqrtStep n acc d

private lemma sqrtStep_spec (n d acc : ℕ) (hlo : acc * acc ≤ n)
    (hhi : n < (acc + 2 ^ d) * (acc + 2 ^ d)) :
    let m := sqrtStep n acc d
    m * m ≤ n ∧ n < (m + 1) * (m + 1) := by
  induction d generalizing acc with
  | zero =>
    simp only [sqrtStep, pow_zero] at hhi ⊢
    exact ⟨hlo, hhi⟩
  | succ d ih =>
    simp only [sqrtStep]
    split_ifs with hcand
    · apply ih (acc + 2 ^ d) hcand
      simpa [pow_succ, mul_two, add_assoc] using hhi
    · apply ih acc hlo
      exact lt_of_not_ge hcand

private def fastSqrt (n : ℕ) : ℕ := sqrtStep n 0 6

private lemma fastSqrt_spec {n : ℕ} (hn : n < 4096) :
    let m := fastSqrt n
    m * m ≤ n ∧ n < (m + 1) * (m + 1) :=
  sqrtStep_spec n 6 0 (by simp) (by simpa using hn)

private lemma fastSqrt_le_self {n : ℕ} (hn : n < 4096) : fastSqrt n ≤ n := by
  have hsq := (fastSqrt_spec hn).1
  by_contra hlt
  have : n + 1 ≤ fastSqrt n := by omega
  have : (n + 1) * (n + 1) ≤ fastSqrt n * fastSqrt n := Nat.mul_le_mul this this
  nlinarith

private lemma sum_T_eq_hyper {n : ℕ} (hn : n < 4096) :
    ∑ k ∈ Finset.Icc 1 n, k * (n / k) + fastSqrt n * tri (fastSqrt n) =
      ∑ q ∈ Finset.Icc 1 (fastSqrt n), tri (n / q) +
        ∑ k ∈ Finset.Icc 1 (fastSqrt n), k * (n / k) := by
  let m := fastSqrt n
  have hmspec := fastSqrt_spec hn
  have hm_le : m ≤ n := fastSqrt_le_self hn
  let A : Finset (ℕ × ℕ) := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.1 * p.2 ≤ n)
  let A1 : Finset (ℕ × ℕ) := A.filter (fun p => p.1 ≤ m)
  let A2 : Finset (ℕ × ℕ) := A.filter (fun p => p.2 ≤ m)
  have hT : ∑ k ∈ Finset.Icc 1 n, k * (n / k) = ∑ p ∈ A, p.2 := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have h1 : ∑ q ∈ Finset.Icc 1 n, (if q * k ≤ n then k else 0) =
        k * ∑ q ∈ Finset.Icc 1 n, (if k * q ≤ n then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs with ha hb hb
      · ring
      · exfalso; exact hb (by simpa [mul_comm] using ha)
      · exfalso; exact ha (by simpa [mul_comm] using hb)
      · rfl
    rw [h1, sum_Icc_le_mul hk.1]
  have hUnion : A1 ∪ A2 = A := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, A1, A2, A, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      by_cases h1 : p.1 ≤ m
      · exact Or.inl ⟨hp, h1⟩
      · right
        refine ⟨hp, ?_⟩
        by_contra h2
        have hlt1 : m + 1 ≤ p.1 := by omega
        have hlt2 : m + 1 ≤ p.2 := by omega
        have hsq : n < (m + 1) * (m + 1) := hmspec.2
        have hmul : (m + 1) * (m + 1) ≤ p.1 * p.2 := Nat.mul_le_mul hlt1 hlt2
        omega
  have hInter : A1 ∩ A2 = Finset.Icc 1 m ×ˢ Finset.Icc 1 m := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter, A1, A2, A, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨⟨hp1, _⟩, _⟩, _⟩, h1⟩, ⟨⟨⟨_, ⟨hp2, _⟩⟩, _⟩, h2⟩⟩
      exact ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
    · rintro ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩
      have hmul : p.1 * p.2 ≤ n := (Nat.mul_le_mul h1 h2).trans hmspec.1
      refine ⟨⟨⟨⟨⟨hp1, h1.trans hm_le⟩, ⟨hp2, h2.trans hm_le⟩⟩, hmul⟩, h1⟩,
              ⟨⟨⟨⟨hp1, h1.trans hm_le⟩, ⟨hp2, h2.trans hm_le⟩⟩, hmul⟩, h2⟩⟩
  have hIE : ∑ p ∈ A, p.2 + ∑ p ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, p.2 =
      ∑ p ∈ A1, p.2 + ∑ p ∈ A2, p.2 := by
    rw [← hUnion, ← hInter, Finset.sum_union_inter]
  have hInterSum : ∑ p ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, p.2 = m * tri m := by
    rw [Finset.sum_product]
    simp [sum_Icc_eq_tri]
  have hA1Sum : ∑ p ∈ A1, p.2 = ∑ q ∈ Finset.Icc 1 m, tri (n / q) := by
    simp only [A1, A, Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
    have hsplit : ∑ q ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        (if q * k ≤ n ∧ q ≤ m then k else 0) =
        ∑ q ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 n, (if q * k ≤ n then k else 0) := by
      have hfilt : (Finset.Icc 1 n).filter (· ≤ m) = Finset.Icc 1 m := by
        ext q; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hqm : q ≤ m
      · simp [hqm]
      · simp [hqm]
    rw [hsplit]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_Icc] at hq
    exact sum_Icc_mul_le_mul hq.1
  have hA2Sum : ∑ p ∈ A2, p.2 = ∑ k ∈ Finset.Icc 1 m, k * (n / k) := by
    simp only [A2, A, Finset.filter_filter, Finset.sum_filter, Finset.sum_product_right]
    have hsplit : ∑ k ∈ Finset.Icc 1 n, ∑ q ∈ Finset.Icc 1 n,
        (if q * k ≤ n ∧ k ≤ m then k else 0) =
        ∑ k ∈ Finset.Icc 1 m, ∑ q ∈ Finset.Icc 1 n, (if k * q ≤ n then k else 0) := by
      have hfilt : (Finset.Icc 1 n).filter (· ≤ m) = Finset.Icc 1 m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkm : k ≤ m
      · simp only [hkm, and_true, ↓reduceIte]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp [mul_comm]
      · simp [hkm]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have h1 : ∑ q ∈ Finset.Icc 1 n, (if k * q ≤ n then k else 0) =
        k * ∑ q ∈ Finset.Icc 1 n, (if k * q ≤ n then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> ring
    rw [h1, sum_Icc_le_mul hk.1]
  rw [hT]
  change ∑ p ∈ A, p.2 + m * tri m = ∑ q ∈ Finset.Icc 1 m, tri (n / q) + ∑ k ∈ Finset.Icc 1 m, k * (n / k)
  rw [← hInterSum, hIE, hA1Sum, hA2Sum]

private def hyperLoop (n i acc : ℕ) : ℕ :=
  match i with
  | 0 => acc
  | j + 1 => hyperLoop n j (acc + (tri (n / (j + 1)) + (j + 1) * (n / (j + 1))))

private lemma hyperLoop_eq (n i acc : ℕ) :
    hyperLoop n i acc = acc + ∑ j ∈ Finset.Icc 1 i, (tri (n / j) + j * (n / j)) := by
  induction i generalizing acc with
  | zero => simp [hyperLoop]
  | succ j ih =>
    rw [hyperLoop, ih, Finset.sum_Icc_succ_top (by omega)]
    omega

private def fastS (n : ℕ) : ℕ :=
  let m := fastSqrt n
  n * n + m * tri m - hyperLoop n m 0

private lemma S_eq_fastS {n : ℕ} (hn : n < 4096) : S n = fastS n := by
  have hST : S n + ∑ k ∈ Finset.Icc 1 n, k * (n / k) = n * n := by
    rw [S, ← Finset.sum_add_distrib]
    have hpt : ∑ k ∈ Finset.Icc 1 n, (n % k + k * (n / k)) = ∑ _k ∈ Finset.Icc 1 n, n :=
      Finset.sum_congr rfl fun k _ => Nat.mod_add_div n k
    rw [hpt, Finset.sum_const, Nat.card_Icc]
    simp
  have hHyp := sum_T_eq_hyper hn
  have hLoop := hyperLoop_eq n (fastSqrt n) 0
  rw [zero_add, Finset.sum_add_distrib] at hLoop
  simp only [fastS]
  omega

private def hasNoFactor (p : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => (p % (d + 2) != 0) && hasNoFactor p (d + 1)

private lemma hasNoFactor_eq_true (p d : ℕ) :
    hasNoFactor p d = true ↔ ∀ m, 2 ≤ m → m ≤ d → ¬ m ∣ p := by
  induction d with
  | zero =>
    simp only [hasNoFactor, true_iff]
    intro m hm1 hm2
    omega
  | succ d ih =>
    cases d with
    | zero =>
      simp only [hasNoFactor, true_iff]
      intro m hm1 hm2
      omega
    | succ d =>
      simp only [hasNoFactor, Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero, ih]
      constructor
      · rintro ⟨hne, hall⟩ m hm1 hm2
        rcases Nat.eq_or_lt_of_le hm2 with rfl | hlt
        · exact hne
        · exact hall m hm1 (by omega)
      · intro hall
        exact ⟨hall (d + 2) (by omega) le_rfl, fun m hm1 hm2 => hall m hm1 (by omega)⟩

private def isPrimeFast (p : ℕ) : Bool :=
  decide (2 ≤ p) && hasNoFactor p (fastSqrt p)

private lemma isPrimeFast_iff {p : ℕ} (hp : p < 4096) : isPrimeFast p = true ↔ p.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, hasNoFactor_eq_true]
  rw [Nat.prime_def_le_sqrt]
  have hspec := fastSqrt_spec hp
  have hsqrt_le : Nat.sqrt p ≤ fastSqrt p := by
    by_contra hlt
    have h1 : fastSqrt p + 1 ≤ Nat.sqrt p := by omega
    have h2 : (fastSqrt p + 1) * (fastSqrt p + 1) ≤ Nat.sqrt p * Nat.sqrt p := Nat.mul_le_mul h1 h1
    have h3 : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
    omega
  have hfast_le : fastSqrt p ≤ Nat.sqrt p :=
    Nat.le_sqrt.mpr (by simpa [sq] using hspec.1)
  have heq : fastSqrt p = Nat.sqrt p := le_antisymm hfast_le hsqrt_le
  rw [heq]

private def checkStep (p : ℕ) : Bool :=
  let lhs := isPrimeFast p && (fastS p % p == 0)
  let rhs := (p == 2 || p == 11 || p == 17 || p == 2161)
  lhs == rhs

private def checkPow2 : ℕ → ℕ → Bool
  | 0, lo => if lo ≤ 2161 then checkStep lo else true
  | d + 1, lo => checkPow2 d lo && checkPow2 d (lo + 2 ^ d)

private lemma checkPow2_true : checkPow2 12 1 = true := rfl

private lemma checkStep_of_pow2 {d lo p : ℕ} (hlo : lo ≤ p) (hhi : p < lo + 2 ^ d)
    (hp2161 : p ≤ 2161) (hall : checkPow2 d lo = true) : checkStep p = true := by
  induction d generalizing lo with
  | zero =>
    simp only [pow_zero] at hhi
    have : p = lo := by omega
    subst this
    simpa [checkPow2, hp2161] using hall
  | succ d ih =>
    simp only [checkPow2, Bool.and_eq_true] at hall
    by_cases hp : p < lo + 2 ^ d
    · exact ih hlo hp hall.1
    · refine ih (by omega) ?_ hall.2
      rw [pow_succ, mul_two] at hhi
      omega

private lemma prime_gcd_gt_one_iff {p a : ℕ} (hp : p.Prime) :
    1 < Nat.gcd p a ↔ a % p = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hgt
    have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    rcases (Nat.dvd_prime hp).mp hd with h1 | heq
    · omega
    · exact heq ▸ Nat.gcd_dvd_right p a
  · intro hd
    have hgcd : Nat.gcd p a = p := Nat.gcd_eq_left hd
    rw [hgcd]
    exact hp.one_lt

theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  intro p hp2161
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · simp [Nat.not_prime_zero]
  · have hp4096 : p < 4096 := by omega
    have hstep := checkStep_of_pow2 hp1 (by norm_num; omega : p < 1 + 2 ^ 12) hp2161 checkPow2_true
    simp only [checkStep, beq_iff_eq] at hstep
    have hiff : (p.Prime ∧ fastS p % p = 0) ↔ (p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 2161) := by
      have := congrArg (· = true) hstep
      simpa [Bool.and_eq_true, Bool.or_eq_true, isPrimeFast_iff hp4096, or_assoc] using this
    rw [S_eq_fastS hp4096]
    constructor
    · rintro ⟨hp, hgcd⟩
      have hmod := (prime_gcd_gt_one_iff hp).mp hgcd
      have hrhs := hiff.mp ⟨hp, hmod⟩
      simpa [Finset.mem_insert, Finset.mem_singleton] using hrhs
    · intro hmem
      have hrhs : p = 2 ∨ p = 11 ∨ p = 17 ∨ p = 2161 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
      obtain ⟨hp, hmod⟩ := hiff.mpr hrhs
      exact ⟨hp, (prime_gcd_gt_one_iff hp).mpr hmod⟩
