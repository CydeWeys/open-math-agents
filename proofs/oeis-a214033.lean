import OMAStatements.S_oeis_a214033

/-!
# Proof of oeis-a214033 (`A214033` terms are prime)
-/

namespace OMA.P_oeis_a214033

open OMA.S_oeis_a214033

private def T : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => (if k % 2 = 0 then 2 else 3) * T (k + 1) + T k

private lemma U_even_step (m : ℕ) : U (2 * m + 2) = 2 * U (2 * m + 1) + U (2 * m) := by
  have h : (2 * m) % 2 = 0 := by omega
  change (if (2 * m) % 2 = 0 then 2 else 3) * U (2 * m + 1) + U (2 * m) = _
  simp only [h, ↓reduceIte]

private lemma U_odd_step (m : ℕ) : U (2 * m + 3) = 3 * U (2 * m + 2) + U (2 * m + 1) := by
  have h : (2 * m + 1) % 2 ≠ 0 := by omega
  change (if (2 * m + 1) % 2 = 0 then 2 else 3) * U (2 * m + 2) + U (2 * m + 1) = _
  simp only [h, ↓reduceIte]

private lemma U_even_rec_int (m : ℕ) :
    (U (2 * m + 4) : ℤ) = 8 * (U (2 * m + 2) : ℤ) - (U (2 * m) : ℤ) := by
  have h1 := U_even_step m
  have h2 := U_odd_step m
  have h3 : U (2 * m + 4) = 2 * U (2 * m + 3) + U (2 * m + 2) := by
    simpa [mul_add] using U_even_step (m + 1)
  omega

private lemma T_pair (m : ℕ) :
    T (2 * m + 2) = U (2 * m + 1) ∧ 2 * T (2 * m + 1) = 3 * U (2 * m) := by
  induction m with
  | zero => simp [T, U]
  | succ m ih =>
    have hT1 : T (2 * m + 3) = 3 * T (2 * m + 2) + T (2 * m + 1) := by
      have h : (2 * m + 1) % 2 ≠ 0 := by omega
      change (if (2 * m + 1) % 2 = 0 then 2 else 3) * T (2 * m + 2) + T (2 * m + 1) = _
      simp only [h, ↓reduceIte]
    have hT2 : T (2 * m + 4) = 2 * T (2 * m + 3) + T (2 * m + 2) := by
      have h : (2 * m + 2) % 2 = 0 := by omega
      change (if (2 * m + 2) % 2 = 0 then 2 else 3) * T (2 * m + 3) + T (2 * m + 2) = _
      simp only [h, ↓reduceIte]
    have hU1 := U_even_step m
    have hU2 := U_odd_step m
    have h2m2 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    have h2m1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have h2m0 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m2, h2m1, h2m0]
    omega

private lemma U_mod2 (k : ℕ) : U k % 2 = k % 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rfl
    · rfl
    · have hk := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      simp only [U]
      split_ifs <;> omega

private lemma U_mod3_aux (k : ℕ) :
    U k % 3 = match k % 6 with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | _ => 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · rfl
    · rfl
    · have hk := ih k (by omega)
      have hk1 := ih (k + 1) (by omega)
      simp only [U]
      have h1 : (k + 2) % 6 = (k % 6 + 2) % 6 := by omega
      have h2 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
      have h3 : k % 2 = (k % 6) % 2 := by omega
      rcases Nat.mod_lt k (by omega : 0 < 6) with hlt
      interval_cases hr : k % 6 <;>
        simp [h1, h2, h3] at hk hk1 ⊢ <;> omega

private lemma three_dvd_U_iff (k : ℕ) : 3 ∣ U k ↔ 6 ∣ k := by
  have h := U_mod3_aux k
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, h]
  rcases Nat.mod_lt k (by omega : 0 < 6) with hlt
  interval_cases hr : k % 6 <;> simp

private lemma gcd_add_mul (x y k : ℕ) : Nat.gcd (x + k * y) y = Nat.gcd x y := by
  rw [mul_comm, Nat.gcd_comm, Nat.gcd_add_mul_left_right, Nat.gcd_comm]

private lemma gcd_mul_add (x y k : ℕ) : Nat.gcd (k * y + x) y = Nat.gcd x y := by
  rw [add_comm]
  exact gcd_add_mul x y k

private lemma gcd_U_succ (k : ℕ) : Nat.gcd (U k) (U (k + 1)) = 1 := by
  induction k with
  | zero => simp [U]
  | succ k ih =>
    have hk : U (k + 2) = U k + (if k % 2 = 0 then 2 else 3) * U (k + 1) := by
      change (if k % 2 = 0 then 2 else 3) * U (k + 1) + U k = _
      ring
    rw [hk, Nat.gcd_comm, gcd_add_mul]
    exact ih

private lemma U_add_even (m b : ℕ) :
    U (2 * m + b) = U (2 * m + 1) * U b + U (2 * m) * T b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases b with _ | _ | b
    · simp [U, T]
    · simp [U, T]
    · have ih1 := ih (b + 1) (by omega)
      have ih2 := ih b (by omega)
      have hpar : (2 * m + b) % 2 = b % 2 := by omega
      have hU : U (2 * m + (b + 2)) =
          (if b % 2 = 0 then 2 else 3) * U (2 * m + (b + 1)) + U (2 * m + b) := by
        have : 2 * m + (b + 2) = (2 * m + b) + 2 := by omega
        rw [this, U, hpar]
        rfl
      have hUb : U (b + 2) = (if b % 2 = 0 then 2 else 3) * U (b + 1) + U b := rfl
      have hTb : T (b + 2) = (if b % 2 = 0 then 2 else 3) * T (b + 1) + T b := rfl
      rw [hU, hUb, hTb, ih1, ih2]
      ring

private lemma gcd_U_add (a b : ℕ) : Nat.gcd (U (a + b)) (U b) = Nat.gcd (U a) (U b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [U]
  rcases eq_or_ne a 0 with rfl | ha
  · simp [U]
  rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
  · rw [U_add_even]
    rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
    · rcases k with _ | k
      · contradiction
      have hT := (T_pair k).1
      have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h1, hT, gcd_mul_add]
      exact Nat.Coprime.gcd_mul_right_cancel _
        (by simpa [Nat.gcd_comm] using gcd_U_succ (2 * k + 1))
    · have hT := (T_pair k).2
      have h2m : 2 ∣ U (2 * m) := Nat.dvd_of_mod_eq_zero (by rw [U_mod2]; omega)
      rcases h2m with ⟨q, hq⟩
      rw [hq]
      have hmul : 2 * q * T (2 * k + 1) = q * (3 * U (2 * k)) := by
        calc 2 * q * T (2 * k + 1) = q * (2 * T (2 * k + 1)) := by ring
          _ = q * (3 * U (2 * k)) := by rw [hT]
      rw [hmul, gcd_mul_add]
      have hcop3 : Nat.Coprime 3 (U (2 * k + 1)) := by
        rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
        intro h3
        rw [three_dvd_U_iff] at h3
        omega
      have hcop2 : Nat.Coprime 2 (U (2 * k + 1)) := by
        rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
        have := U_mod2 (2 * k + 1)
        omega
      have hcopU : Nat.Coprime (U (2 * k)) (U (2 * k + 1)) := gcd_U_succ (2 * k)
      rw [mul_comm q (3 * U (2 * k)), mul_assoc,
        Nat.Coprime.gcd_mul_left_cancel _ hcop3,
        Nat.Coprime.gcd_mul_left_cancel _ hcopU]
      exact (Nat.Coprime.gcd_mul_left_cancel _ hcop2).symm
  · rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
    · rcases k with _ | k
      · contradiction
      rw [add_comm, U_add_even]
      have h1 : U (2 * (k + 1) + 1) * U (2 * m + 1) + U (2 * (k + 1)) * T (2 * m + 1) =
          U (2 * (k + 1) + 1) * U (2 * m + 1) + T (2 * m + 1) * U (2 * (k + 1)) := by ring
      rw [h1, gcd_add_mul]
      exact Nat.Coprime.gcd_mul_left_cancel _ (Nat.Coprime.symm (gcd_U_succ (2 * (k + 1))))
    · have hsum : 2 * m + 1 + (2 * k + 1) = 2 * m + (2 * k + 2) := by omega
      rw [hsum, U_add_even]
      have hT := (T_pair k).1
      have hU := U_even_step k
      have hrw : U (2 * m + 1) * U (2 * k + 2) + U (2 * m) * T (2 * k + 2) =
          U (2 * m + 1) * U (2 * k) + (2 * U (2 * m + 1) + U (2 * m)) * U (2 * k + 1) := by
        rw [hT, hU]; ring
      rw [hrw, gcd_add_mul]
      exact Nat.Coprime.gcd_mul_right_cancel _ (gcd_U_succ (2 * k))

private lemma gcd_U_eq_U_gcd (a b : ℕ) : Nat.gcd (U a) (U b) = U (Nat.gcd a b) := by
  induction n_sum : a + b using Nat.strong_induction_on generalizing a b with
  | _ s ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp [U]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [U]
    rcases lt_trichotomy a b with hab | rfl | hba
    · have h1 : Nat.gcd (U a) (U b) = Nat.gcd (U a) (U (b - a + a)) := by
        congr 2; omega
      rw [h1, Nat.gcd_comm, gcd_U_add, Nat.gcd_comm]
      have h2 := ih (a + (b - a)) (by omega) a (b - a) rfl
      rw [h2]
      congr 1
      have : b = b - a + a := by omega
      conv_rhs => rw [this]
      rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
    · simp
    · have h1 : Nat.gcd (U a) (U b) = Nat.gcd (U (a - b + b)) (U b) := by
        congr 2; omega
      rw [h1, gcd_U_add]
      have h2 := ih ((a - b) + b) (by omega) (a - b) b rfl
      rw [h2]
      congr 1
      have hgcd : (a - b + b).gcd b = (a - b).gcd b := by
        rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_comm]
      have : a = a - b + b := by omega
      conv_rhs => rw [this, hgcd]

private lemma U_dvd_U_of_dvd {a b : ℕ} (h : a ∣ b) : U a ∣ U b := by
  have hg := gcd_U_eq_U_gcd a b
  rw [Nat.gcd_eq_left h] at hg
  rw [← hg]
  exact Nat.gcd_dvd_right _ _

-- Quadratic integer ring ℤ[√15]
private structure Z15 where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace Z15

private def add (x y : Z15) : Z15 := ⟨x.re + y.re, x.im + y.im⟩
private def neg (x : Z15) : Z15 := ⟨-x.re, -x.im⟩
private def mul (x y : Z15) : Z15 := ⟨x.re * y.re + 15 * x.im * y.im, x.re * y.im + x.im * y.re⟩

instance : Zero Z15 := ⟨⟨0, 0⟩⟩
instance : One Z15 := ⟨⟨1, 0⟩⟩
instance : Add Z15 := ⟨add⟩
instance : Neg Z15 := ⟨neg⟩
instance : Sub Z15 := ⟨fun x y => add x (neg y)⟩
instance : Mul Z15 := ⟨mul⟩

private lemma ext {x y : Z15} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private lemma zero_re : (0 : Z15).re = 0 := rfl
private lemma zero_im : (0 : Z15).im = 0 := rfl
private lemma one_re : (1 : Z15).re = 1 := rfl
private lemma one_im : (1 : Z15).im = 0 := rfl
private lemma add_re (x y : Z15) : (x + y).re = x.re + y.re := rfl
private lemma add_im (x y : Z15) : (x + y).im = x.im + y.im := rfl
private lemma neg_re (x : Z15) : (-x).re = -x.re := rfl
private lemma neg_im (x : Z15) : (-x).im = -x.im := rfl
private lemma mul_re (x y : Z15) : (x * y).re = x.re * y.re + 15 * x.im * y.im := rfl
private lemma mul_im (x y : Z15) : (x * y).im = x.re * y.im + x.im * y.re := rfl

private lemma neg_add_cancel_aux (a : Z15) : -a + a = 0 := by
  apply Z15.ext <;> simp only [add_re, add_im, neg_re, neg_im, zero_re, zero_im] <;> ring

instance : CommRing Z15 where
  add := add
  add_assoc := by intro a b c; apply Z15.ext <;> simp only [add_re, add_im] <;> ring
  zero := ⟨0, 0⟩
  zero_add := by intro a; apply Z15.ext <;> simp only [add_re, add_im, zero_re, zero_im] <;> ring
  add_zero := by intro a; apply Z15.ext <;> simp only [add_re, add_im, zero_re, zero_im] <;> ring
  nsmul := nsmulRec
  neg := neg
  zsmul := zsmulRec
  neg_add_cancel := neg_add_cancel_aux
  add_comm := by intro a b; apply Z15.ext <;> simp only [add_re, add_im] <;> ring
  mul := mul
  left_distrib := by intro a b c; apply Z15.ext <;> simp only [add_re, add_im, mul_re, mul_im] <;> ring
  right_distrib := by intro a b c; apply Z15.ext <;> simp only [add_re, add_im, mul_re, mul_im] <;> ring
  zero_mul := by intro a; apply Z15.ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_zero := by intro a; apply Z15.ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> ring
  mul_assoc := by intro a b c; apply Z15.ext <;> simp only [mul_re, mul_im] <;> ring
  one := ⟨1, 0⟩
  one_mul := by intro a; apply Z15.ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  mul_one := by intro a; apply Z15.ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> ring
  mul_comm := by intro a b; apply Z15.ext <;> simp only [mul_re, mul_im] <;> ring

private lemma re_natCast (n : ℕ) : (n : Z15).re = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [add_re, one_re, ih]

private lemma im_natCast (n : ℕ) : (n : Z15).im = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [add_im, one_im, ih]

private lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → Z15) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => simp [zero_re]
  | cons a s ha ih => simp [Finset.sum_cons, add_re, ih]

private lemma im_sum {ι : Type*} (s : Finset ι) (f : ι → Z15) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.cons_induction with
  | empty => simp [zero_im]
  | cons a s ha ih => simp [Finset.sum_cons, add_im, ih]

private def norm (x : Z15) : ℤ := x.re ^ 2 - 15 * x.im ^ 2

private lemma norm_mul (x y : Z15) : norm (x * y) = norm x * norm y := by
  simp only [norm, mul_re, mul_im]
  ring

private lemma norm_one : norm 1 = 1 := by simp [norm, one_re, one_im]

private lemma norm_pow (x : Z15) (m : ℕ) : norm (x ^ m) = (norm x) ^ m := by
  induction m with
  | zero => simp [norm_one]
  | succ m ih => rw [pow_succ, norm_mul, ih, pow_succ]

end Z15

private def ω : Z15 := ⟨4, 1⟩
private def ω' : Z15 := ⟨4, -1⟩

private lemma ω_mul_ω' : ω * ω' = 1 := by
  apply Z15.ext <;> simp [ω, ω', Z15.mul_re, Z15.mul_im, Z15.one_re, Z15.one_im]

private lemma norm_ω : Z15.norm ω = 1 := by
  simp [Z15.norm, ω]

private lemma V_rec (m : ℕ) :
    (ω ^ (m + 2)).im = 8 * (ω ^ (m + 1)).im - (ω ^ m).im := by
  have h1 : ω ^ (m + 1) = ω ^ m * ω := pow_succ ω m
  have h2 : ω ^ (m + 2) = ω ^ (m + 1) * ω := pow_succ ω (m + 1)
  rw [h2, h1, Z15.mul_im, Z15.mul_re, Z15.mul_im]
  simp only [ω]
  ring

private lemma U_two_mul (m : ℕ) : (U (2 * m) : ℤ) = 2 * (ω ^ m).im := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp [U, Z15.one_im]
    · simp [U, ω]
    · have ih1 := ih (m + 1) (by omega)
      have ih2 := ih m (by omega)
      have hU := U_even_rec_int m
      have hV := V_rec m
      have h2m4 : 2 * (m + 2) = 2 * m + 4 := by omega
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [h2m4, hU, ← h2m2, ih1, ih2, hV]
      ring

private lemma W_two_mul (m : ℕ) : (ω ^ (2 * m)).re = 1 + 30 * (ω ^ m).im ^ 2 := by
  have h1 : ω ^ (2 * m) = ω ^ m * ω ^ m := by rw [two_mul, pow_add]
  have hnorm : (ω ^ m).re ^ 2 - 15 * (ω ^ m).im ^ 2 = 1 := by
    have := Z15.norm_pow ω m
    rw [norm_ω, one_pow] at this
    exact this
  rw [h1, Z15.mul_re]
  linarith

private lemma ω_pow_pure_im (a : ℤ) (k : ℕ) :
    (⟨0, a⟩ : Z15) ^ (2 * k) = ⟨15 ^ k * a ^ (2 * k), 0⟩ ∧
    (⟨0, a⟩ : Z15) ^ (2 * k + 1) = ⟨0, 15 ^ k * a ^ (2 * k + 1)⟩ := by
  induction k with
  | zero =>
    constructor
    · apply Z15.ext <;> simp [Z15.one_re, Z15.one_im]
    · apply Z15.ext <;> simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    have h1 : (⟨0, a⟩ : Z15) ^ (2 * (k + 1)) = (⟨0, a⟩ : Z15) ^ (2 * k + 1) * ⟨0, a⟩ := by
      rw [h2, pow_succ]
    have h3 : (⟨0, a⟩ : Z15) ^ (2 * (k + 1) + 1) = (⟨0, a⟩ : Z15) ^ (2 * (k + 1)) * ⟨0, a⟩ := by
      rw [pow_succ]
    constructor
    · rw [h1, ih.2]
      apply Z15.ext
      · simp [Z15.mul_re]; ring
      · simp [Z15.mul_im]
    · rw [h3, h1, ih.2]
      apply Z15.ext
      · simp [Z15.mul_re, Z15.mul_im]
      · simp [Z15.mul_re, Z15.mul_im]; ring

private lemma ω_pow_pure_re (a : ℤ) (k : ℕ) : (⟨a, 0⟩ : Z15) ^ k = ⟨a ^ k, 0⟩ := by
  induction k with
  | zero => apply Z15.ext <;> simp [Z15.one_re, Z15.one_im]
  | succ k ih =>
    rw [pow_succ, ih]
    apply Z15.ext
    · simp [Z15.mul_re]; ring
    · simp [Z15.mul_im]

private lemma prime_ge7_dvd_U_pm_one (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    p ∣ U (p - 1) ∨ p ∣ U (p + 1) := by
  rcases hp.odd_of_ne_two (by omega) with ⟨m, hpm⟩
  have hω_split : ω = (⟨4, 0⟩ : Z15) + ⟨0, 1⟩ := by apply Z15.ext <;> simp [ω, Z15.add_re, Z15.add_im]
  have hbin : ω ^ p = ∑ k ∈ Finset.range (p + 1),
      (↑(Nat.choose p k) : Z15) * (⟨4, 0⟩ : Z15) ^ k * (⟨0, 1⟩ : Z15) ^ (p - k) := by
    conv_lhs => rw [hω_split, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have : Fact p.Prime := ⟨hp⟩
  have hp_im_pow : (⟨0, 1⟩ : Z15) ^ p = ⟨0, 15 ^ m⟩ := by
    rw [hpm, (ω_pow_pure_im 1 m).2]
    simp
  have hre_p : ((ω ^ p).re : ZMod p) = 4 := by
    rw [hbin, Z15.re_sum]
    push_cast
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ioo 0 p)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      omega
    have h0_not : (0 : ℕ) ∉ insert p (Finset.Ioo 0 p) := by simp; omega
    have hp_not : p ∉ Finset.Ioo 0 p := by simp
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert hp_not]
    have hmid : ∑ x ∈ Finset.Ioo 0 p,
        ((↑(Nat.choose p x) * (⟨4, 0⟩ : Z15) ^ x * (⟨0, 1⟩ : Z15) ^ (p - x)).re : ZMod p) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_Ioo] at hk
      have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self hk.1.ne' hk.2
      rw [mul_assoc, Z15.mul_re, Z15.re_natCast, Z15.im_natCast]
      simp only [mul_zero, zero_mul, add_zero]
      push_cast
      have : ((Nat.choose p k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      simp [this]
    rw [hmid, add_zero]
    have hterm0 : (((↑(Nat.choose p 0) : Z15) * (⟨4, 0⟩ : Z15) ^ 0 * (⟨0, 1⟩ : Z15) ^ (p - 0)).re : ZMod p) = 0 := by
      rw [Nat.choose_zero_right, Nat.sub_zero, pow_zero, mul_one]
      have : (↑(1 : ℕ) : Z15) = 1 := by norm_num
      rw [this, one_mul, hp_im_pow]
      simp
    have htermp : (((↑(Nat.choose p p) : Z15) * (⟨4, 0⟩ : Z15) ^ p * (⟨0, 1⟩ : Z15) ^ (p - p)).re : ZMod p) = 4 := by
      rw [Nat.choose_self, Nat.sub_self, pow_zero, mul_one]
      have : (↑(1 : ℕ) : Z15) = 1 := by norm_num
      rw [this, one_mul, ω_pow_pure_re]
      push_cast
      exact ZMod.pow_card 4
    rw [hterm0, htermp, zero_add]
  have him_p : ((ω ^ p).im : ZMod p) = (15 : ZMod p) ^ m := by
    rw [hbin, Z15.im_sum]
    push_cast
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ioo 0 p)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      omega
    have h0_not : (0 : ℕ) ∉ insert p (Finset.Ioo 0 p) := by simp; omega
    have hp_not : p ∉ Finset.Ioo 0 p := by simp
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_insert hp_not]
    have hmid : ∑ x ∈ Finset.Ioo 0 p,
        ((↑(Nat.choose p x) * (⟨4, 0⟩ : Z15) ^ x * (⟨0, 1⟩ : Z15) ^ (p - x)).im : ZMod p) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_Ioo] at hk
      have hdvd : p ∣ Nat.choose p k := hp.dvd_choose_self hk.1.ne' hk.2
      rw [mul_assoc, Z15.mul_im, Z15.re_natCast, Z15.im_natCast]
      simp only [zero_mul, add_zero]
      push_cast
      have : ((Nat.choose p k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
      simp [this]
    rw [hmid, add_zero]
    have hterm0 : (((↑(Nat.choose p 0) : Z15) * (⟨4, 0⟩ : Z15) ^ 0 * (⟨0, 1⟩ : Z15) ^ (p - 0)).im : ZMod p) = (15 : ZMod p) ^ m := by
      rw [Nat.choose_zero_right, Nat.sub_zero, pow_zero, mul_one]
      have : (↑(1 : ℕ) : Z15) = 1 := by norm_num
      rw [this, one_mul, hp_im_pow]
      simp
    have htermp : (((↑(Nat.choose p p) : Z15) * (⟨4, 0⟩ : Z15) ^ p * (⟨0, 1⟩ : Z15) ^ (p - p)).im : ZMod p) = 0 := by
      rw [Nat.choose_self, Nat.sub_self, pow_zero, mul_one]
      have : (↑(1 : ℕ) : Z15) = 1 := by norm_num
      rw [this, one_mul, ω_pow_pure_re]
      simp
    rw [hterm0, htermp, add_zero]
  have hp_ndvd15 : ¬ p ∣ 15 := by
    intro hd
    rw [show (15 : ℕ) = 3 * 5 by norm_num, hp.dvd_mul] at hd
    rcases hd with hd3 | hd5
    · have := Nat.le_of_dvd (by decide) hd3; omega
    · have := Nat.le_of_dvd (by decide) hd5; omega
  have hp_ndvd30 : ¬ p ∣ 30 := by
    intro hd
    rw [show (30 : ℕ) = 2 * 15 by norm_num, hp.dvd_mul] at hd
    rcases hd with hd2 | hd15
    · have := Nat.le_of_dvd (by decide) hd2; omega
    · exact hp_ndvd15 hd15
  have h15_sq : ((15 : ZMod p) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm m 2, show 2 * m = p - 1 by omega]
    apply ZMod.pow_card_sub_one_eq_one
    intro h0
    rw [show (15 : ZMod p) = ((15 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h0
    exact hp_ndvd15 h0
  have h30_ne : ((30 : ℤ) : ZMod p) ≠ 0 := by
    rw [show (30 : ℤ) = ((30 : ℕ) : ℤ) by rfl, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact hp_ndvd30
  rcases sq_eq_one_iff.1 h15_sq with hs | hs
  · left
    have hpow : ω ^ (2 * m) = ω ^ p * ω' := by
      rw [show p = 2 * m + 1 by omega, pow_succ, mul_assoc, ω_mul_ω', mul_one]
    have hW : ((ω ^ (2 * m)).re : ZMod p) = 1 := by
      rw [hpow, Z15.mul_re]
      have hre' : ω'.re = 4 := rfl
      have him' : ω'.im = -1 := rfl
      rw [hre', him']
      push_cast
      rw [hre_p, him_p, hs]
      ring
    rw [W_two_mul] at hW
    have hV : ((ω ^ m).im : ZMod p) = 0 := by
      have h0 : ((30 : ℤ) : ZMod p) * ((ω ^ m).im : ZMod p) ^ 2 = 0 := by
        push_cast at hW
        linear_combination hW
      rcases mul_eq_zero.1 h0 with h30 | hsq
      · exact absurd h30 h30_ne
      · exact eq_zero_of_pow_eq_zero hsq
    rw [← Int.natCast_dvd_natCast, show p - 1 = 2 * m by omega, U_two_mul]
    have hZ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((ω ^ m).im) p).1 hV
    exact dvd_mul_of_dvd_right hZ 2
  · right
    have hpow : ω ^ (2 * (m + 1)) = ω ^ p * ω := by
      rw [show 2 * (m + 1) = p + 1 by omega, pow_succ]
    have hW : ((ω ^ (2 * (m + 1))).re : ZMod p) = 1 := by
      rw [hpow, Z15.mul_re]
      have hreω : ω.re = 4 := rfl
      have himω : ω.im = 1 := rfl
      rw [hreω, himω]
      push_cast
      rw [hre_p, him_p, hs]
      ring
    rw [W_two_mul] at hW
    have hV : ((ω ^ (m + 1)).im : ZMod p) = 0 := by
      have h0 : ((30 : ℤ) : ZMod p) * ((ω ^ (m + 1)).im : ZMod p) ^ 2 = 0 := by
        push_cast at hW
        linear_combination hW
      rcases mul_eq_zero.1 h0 with h30 | hsq
      · exact absurd h30 h30_ne
      · exact eq_zero_of_pow_eq_zero hsq
    rw [← Int.natCast_dvd_natCast, show p + 1 = 2 * (m + 1) by omega, U_two_mul]
    have hZ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((ω ^ (m + 1)).im) p).1 hV
    exact dvd_mul_of_dvd_right hZ 2

private lemma prime_pow_dvd_U_mul (p e k : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (he : 1 ≤ e) (hk : 1 ≤ k)
    (hd : p ^ e ∣ U k) : p ^ (e + 1) ∣ U (p * k) := by
  have hd2 : p ^ e ∣ U (2 * k) := dvd_trans hd (U_dvd_U_of_dvd ⟨2, by ring⟩)
  rw [← Int.natCast_dvd_natCast, U_two_mul] at hd2
  have hcop2 : IsCoprime ((p : ℤ) ^ e) 2 := by
    have hc : Nat.Coprime (p ^ e) 2 := Nat.Coprime.pow_left e <| by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h; have := Nat.le_of_dvd (by decide) h; omega
    exact_mod_cast hc
  have hVk : (p : ℤ) ^ e ∣ (ω ^ k).im :=
    hcop2.dvd_of_dvd_mul_left hd2
  have hsplit : ω ^ k = (⟨(ω ^ k).re, 0⟩ : Z15) + ⟨0, (ω ^ k).im⟩ := by
    apply Z15.ext <;> simp [Z15.add_re, Z15.add_im]
  have hbin : ω ^ (p * k) = ∑ j ∈ Finset.range (p + 1),
      (↑(Nat.choose p j) : Z15) * (⟨(ω ^ k).re, 0⟩ : Z15) ^ (p - j) * (⟨0, (ω ^ k).im⟩ : Z15) ^ j := by
    rw [mul_comm, pow_mul]
    conv_lhs => rw [hsplit, add_comm (⟨(ω ^ k).re, 0⟩ : Z15), add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hVpk : (p : ℤ) ^ (e + 1) ∣ (ω ^ (p * k)).im := by
    rw [hbin, Z15.im_sum]
    refine Finset.dvd_sum fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [ω_pow_pure_re]
    rcases eq_or_ne j 1 with rfl | hj1
    · rw [Nat.choose_one_right, pow_one, ω_pow_pure_re, mul_assoc]
      have hterm : ((↑p : Z15) * ((⟨(ω ^ k).re ^ (p - 1), 0⟩ : Z15) * ⟨0, (ω ^ k).im⟩)).im =
          (p : ℤ) * ((ω ^ k).re ^ (p - 1) * (ω ^ k).im) := by
        simp [Z15.mul_im, Z15.mul_re, Z15.re_natCast, Z15.im_natCast]
      rw [hterm, pow_succ']
      exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right hVk _)
    · have hj2 : 2 ≤ j := by omega
      have hpow_dvd : (p : ℤ) ^ (e + 1) ∣ (ω ^ k).im ^ 2 := by
        have h2e : e + 1 ≤ 2 * e := by omega
        calc (p : ℤ) ^ (e + 1) ∣ (p : ℤ) ^ (2 * e) := pow_dvd_pow _ h2e
          _ = ((p : ℤ) ^ e) ^ 2 := by ring
          _ ∣ (ω ^ k).im ^ 2 := pow_dvd_pow_of_dvd hVk 2
      have him_sq_dvd : ∀ r : ℕ, 2 ≤ r →
          (ω ^ k).im ^ 2 ∣ ((⟨0, (ω ^ k).im⟩ : Z15) ^ r).re ∧
          (ω ^ k).im ^ 2 ∣ ((⟨0, (ω ^ k).im⟩ : Z15) ^ r).im := by
        intro r hr
        rcases Nat.even_or_odd' r with ⟨t, rfl | rfl⟩
        · rcases t with _ | t
          · omega
          rw [(ω_pow_pure_im _ _).1]
          refine ⟨?_, dvd_zero _⟩
          have : 2 ≤ 2 * (t + 1) := by omega
          exact dvd_mul_of_dvd_right (pow_dvd_pow ((ω ^ k).im) this) _
        · rcases t with _ | t
          · omega
          rw [(ω_pow_pure_im _ _).2]
          refine ⟨dvd_zero _, ?_⟩
          have : 2 ≤ 2 * (t + 1) + 1 := by omega
          exact dvd_mul_of_dvd_right (pow_dvd_pow ((ω ^ k).im) this) _
      have hre_j := dvd_trans hpow_dvd (him_sq_dvd j hj2).1
      have him_j := dvd_trans hpow_dvd (him_sq_dvd j hj2).2
      rw [mul_assoc, Z15.mul_im]
      refine dvd_add ?_ ?_
      · refine dvd_mul_of_dvd_right ?_ _
        rw [Z15.mul_im]
        exact dvd_add (dvd_mul_of_dvd_right him_j _) (dvd_mul_of_dvd_right hre_j _)
      · refine dvd_mul_of_dvd_right ?_ _
        rw [Z15.mul_re]
        exact dvd_add (dvd_mul_of_dvd_right hre_j _) (dvd_mul_of_dvd_right him_j _)
  have hd_U2pk : p ^ (e + 1) ∣ U (2 * (p * k)) := by
    rw [← Int.natCast_dvd_natCast, U_two_mul]
    exact dvd_mul_of_dvd_right hVpk 2
  set a := p * k
  have ha1 : 1 ≤ a := Nat.mul_pos hp.pos hk
  have hU2a : U (2 * a) = U a * (U (a + 1) + U (a - 1)) := by
    rcases Nat.even_or_odd' a with ⟨m, hm | hm⟩
    · rcases m with _ | m
      · omega
      have h1 : 2 * a = 2 * (m + 1) + 2 * (m + 1) := by omega
      rw [h1, U_add_even]
      have hT := (T_pair m).1
      have h2m2 : 2 * (m + 1) = 2 * m + 2 := by omega
      have ha_sub : a - 1 = 2 * m + 1 := by omega
      have ha_add : a + 1 = 2 * (m + 1) + 1 := by omega
      rw [h2m2, hT, ← h2m2, ← hm, ha_sub, ha_add]
      ring
    · have h1 : 2 * a = 2 * m + (2 * m + 2) := by omega
      rw [h1, U_add_even]
      have hT := (T_pair m).1
      have hU := U_even_step m
      have ha_sub : a - 1 = 2 * m := by omega
      have ha_add : a + 1 = 2 * m + 2 := by omega
      have h2m1 : 2 * m + 1 = a := hm.symm
      rw [hT, h2m1, ha_add, hU, h2m1, ← ha_sub]
      ring
  rw [hU2a] at hd_U2pk
  have hp_dvd_Ua : p ∣ U a := by
    have h1 : p ^ 1 ∣ p ^ e := Nat.pow_dvd_pow p he
    have h2 : p ∣ U k := dvd_trans (by simpa using h1) hd
    exact dvd_trans h2 (U_dvd_U_of_dvd ⟨p, by ring⟩)
  have hp_ndvd_sum : ¬ p ∣ (U (a + 1) + U (a - 1)) := by
    have hrec : U (a + 1) + U (a - 1) =
        (if (a - 1) % 2 = 0 then 2 else 3) * U a + 2 * U (a - 1) := by
      have ha2 : a + 1 = (a - 1) + 2 := by omega
      have ha1' : a - 1 + 1 = a := by omega
      rw [ha2, U, ha1']
      ring
    rw [hrec]
    intro hd_sum
    have hd_2Ua : p ∣ 2 * U (a - 1) := by
      have hd1 : p ∣ (if (a - 1) % 2 = 0 then 2 else 3) * U a := dvd_mul_of_dvd_right hp_dvd_Ua _
      exact (Nat.dvd_add_right hd1).1 hd_sum
    have hcop2p : Nat.Coprime p 2 := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h; have := Nat.le_of_dvd (by decide) h; omega
    have hp_dvd_Usub : p ∣ U (a - 1) := hcop2p.dvd_of_dvd_mul_left hd_2Ua
    have hg := gcd_U_succ (a - 1)
    have hsub1 : (a - 1) + 1 = a := by omega
    rw [hsub1] at hg
    have hp_dvd_1 : p ∣ 1 := hg ▸ Nat.dvd_gcd hp_dvd_Usub hp_dvd_Ua
    have := Nat.le_of_dvd (by decide) hp_dvd_1
    omega
  have hcop : Nat.Coprime (p ^ (e + 1)) (U (a + 1) + U (a - 1)) :=
    Nat.Coprime.pow_left (e + 1) (hp.coprime_iff_not_dvd.2 hp_ndvd_sum)
  exact hcop.dvd_of_dvd_mul_right hd_U2pk

private noncomputable def z (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ n ∣ U k}

private lemma z_spec_of_nonempty {n : ℕ} (hne : ({k : ℕ | 1 ≤ k ∧ n ∣ U k}).Nonempty) :
    1 ≤ z n ∧ n ∣ U (z n) ∧ ∀ k, 1 ≤ k → n ∣ U k → z n ≤ k := by
  have hmem := Nat.sInf_mem hne
  exact ⟨hmem.1, hmem.2, fun k hk1 hkd => Nat.sInf_le ⟨hk1, hkd⟩⟩

private lemma z_dvd_of_dvd {d k : ℕ} (hne : ({m : ℕ | 1 ≤ m ∧ d ∣ U m}).Nonempty)
    (hk : 1 ≤ k) (hd : d ∣ U k) : z d ∣ k := by
  have ⟨hz1, hzd, hmin⟩ := z_spec_of_nonempty hne
  have hg : d ∣ U (Nat.gcd k (z d)) := by
    rw [← gcd_U_eq_U_gcd]
    exact Nat.dvd_gcd hd hzd
  have hgcd_pos : 1 ≤ Nat.gcd k (z d) := Nat.gcd_pos_of_pos_left _ hk
  have hle := hmin (Nat.gcd k (z d)) hgcd_pos hg
  have hle' : Nat.gcd k (z d) ≤ z d := Nat.gcd_le_right _ hz1
  have heq : Nat.gcd k (z d) = z d := le_antisymm hle' hle
  exact heq ▸ Nat.gcd_dvd_left k (z d)

private lemma prime_z_nonempty {p : ℕ} (hp : p.Prime) :
    ({k : ℕ | 1 ≤ k ∧ p ∣ U k}).Nonempty := by
  rcases lt_or_ge p 7 with hp7 | hp7
  · have : p = 2 ∨ p = 3 ∨ p = 5 := by
      interval_cases p <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd hp (by decide)
    rcases this with rfl | rfl | rfl
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨6, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
  · rcases prime_ge7_dvd_U_pm_one p hp hp7 with h | h
    · exact ⟨p - 1, by omega, h⟩
    · exact ⟨p + 1, by omega, h⟩

private lemma main_proof : ∀ n : ℕ, 2 ≤ n → (A030 n = n ∨ A030 n = n - 2) → Nat.Prime n := by
  intro n hn2 hA
  rcases eq_or_ne n 2 with rfl | hn2_ne
  · decide
  have hn3 : 3 ≤ n := by omega
  have hA_pos : 1 ≤ A030 n := by
    rcases hA with h | h <;> omega
  have hzn_ge2 : 2 ≤ z n := by
    have : A030 n = z n - 1 := rfl
    omega
  have hne_n : ({k : ℕ | 1 ≤ k ∧ n ∣ U k}).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have : z n = 0 := by simp [z, hne]
    omega
  have ⟨hzn1, hzn_dvd, hzn_min⟩ := z_spec_of_nonempty hne_n
  have hzn_val : z n = n + 1 ∨ z n = n - 1 := by
    have : A030 n = z n - 1 := rfl
    rcases hA with h | h <;> omega
  have hcop_zn : Nat.Coprime (z n) n := by
    rcases hzn_val with h | h
    · rw [h]
      simp [Nat.Coprime]
    · rw [h]
      have : n = (n - 1) + 1 := by omega
      conv_rhs => rw [this]
      simp [Nat.Coprime]
  by_contra hnot_prime
  have h2_ndvd : ¬ 2 ∣ n := by
    intro h2
    have h2U : 2 ∣ U (z n) := dvd_trans h2 hzn_dvd
    have h2z : 2 ∣ z n := by
      have := U_mod2 (z n)
      omega
    have := Nat.dvd_gcd h2z h2
    rw [hcop_zn.gcd_eq_one] at this
    omega
  have h3_ndvd : ¬ 3 ∣ n := by
    intro h3
    have h3U : 3 ∣ U (z n) := dvd_trans h3 hzn_dvd
    rw [three_dvd_U_iff] at h3U
    have h3z : 3 ∣ z n := dvd_trans ⟨2, by norm_num⟩ h3U
    have := Nat.dvd_gcd h3z h3
    rw [hcop_zn.gcd_eq_one] at this
    omega
  have h5_ndvd : ¬ 5 ∣ n := by
    intro h5
    have h5U : 5 ∣ U (z n) := dvd_trans h5 hzn_dvd
    have hne5 : ({k : ℕ | 1 ≤ k ∧ 5 ∣ U k}).Nonempty := ⟨5, by decide, by decide⟩
    have hz5_dvd : z 5 ∣ z n := z_dvd_of_dvd hne5 hzn1 h5U
    have hz5_le : z 5 ≤ 5 := (z_spec_of_nonempty hne5).2.2 5 (by decide) (by decide)
    have hz5_ge1 : 1 ≤ z 5 := (z_spec_of_nonempty hne5).1
    have hz5_dvd_U : 5 ∣ U (z 5) := (z_spec_of_nonempty hne5).2.1
    have hz5_eq : z 5 = 5 := by
      interval_cases h : z 5 <;> simp_all [U]
    rw [hz5_eq] at hz5_dvd
    have := Nat.dvd_gcd hz5_dvd h5
    rw [hcop_zn.gcd_eq_one] at this
    omega
  have hp_ge7 : ∀ p ∈ n.primeFactors, 7 ≤ p := by
    intro p hp_mem
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hpn := Nat.dvd_of_mem_primeFactors hp_mem
    by_contra hp7
    have hp_lt : p < 7 := by omega
    have : p = 2 ∨ p = 3 ∨ p = 5 := by
      interval_cases p <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | exact absurd hp (by decide)
    rcases this with rfl | rfl | rfl
    · exact h2_ndvd hpn
    · exact h3_ndvd hpn
    · exact h5_ndvd hpn
  have hpe_dvd_Uzp : ∀ p ∈ n.primeFactors, p ^ (n.factorization p) ∣ U (z p) := by
    intro p hp_mem
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hp7 := hp_ge7 p hp_mem
    have hne_p := prime_z_nonempty hp
    have ⟨hzp1, hzp_dvd, _⟩ := z_spec_of_nonempty hne_p
    set e := n.factorization p
    have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
    have hpe_dvd_U : ∀ j, 1 ≤ j → p ^ j ∣ U (p ^ (j - 1) * z p) := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ih =>
        rcases eq_or_ne j 0 with rfl | hj0
        · simpa using hzp_dvd
        · have hj1 : 1 ≤ j := by omega
          have ih' := ih hj1
          have hmul : p ^ j * z p = p * (p ^ (j - 1) * z p) := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj1]
          rw [Nat.add_sub_cancel, hmul]
          exact prime_pow_dvd_U_mul p j (p ^ (j - 1) * z p) hp hp7 hj1
            (Nat.mul_pos (pow_pos hp.pos _) hzp1) ih'
    have hpe_U1 : p ^ e ∣ U (p ^ (e - 1) * z p) := hpe_dvd_U e he1
    have hpe_U2 : p ^ e ∣ U (z n) := dvd_trans (Nat.ordProj_dvd n p) hzn_dvd
    have hpe_gcd : p ^ e ∣ U (Nat.gcd (p ^ (e - 1) * z p) (z n)) := by
      rw [← gcd_U_eq_U_gcd]
      exact Nat.dvd_gcd hpe_U1 hpe_U2
    have hcop_zp : Nat.Coprime (z n) p := hcop_zn.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp_mem)
    have hcop_pow : Nat.Coprime (p ^ (e - 1)) (z n) := (hcop_zp.symm).pow_left _
    have hgcd_eq : Nat.gcd (p ^ (e - 1) * z p) (z n) = Nat.gcd (z p) (z n) :=
      hcop_pow.gcd_mul_left_cancel (z p)
    rw [hgcd_eq] at hpe_gcd
    exact dvd_trans hpe_gcd (U_dvd_U_of_dvd (Nat.gcd_dvd_left _ _))
  have hzp_dvd_pm : ∀ p ∈ n.primeFactors, z p ∣ p - 1 ∨ z p ∣ p + 1 := by
    intro p hp_mem
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hp7 := hp_ge7 p hp_mem
    have hne_p := prime_z_nonempty hp
    rcases prime_ge7_dvd_U_pm_one p hp hp7 with h | h
    · left; exact z_dvd_of_dvd hne_p (by omega) h
    · right; exact z_dvd_of_dvd hne_p (by omega) h
  set P := n.primeFactors
  set L := P.lcm z
  have hP_ne : P.Nonempty := Finset.nonempty_iff_ne_empty.2 (by
    intro h
    simp [P, Nat.primeFactors_eq_empty] at h
    omega)
  have hn_prod : ∏ p ∈ P, p ^ n.factorization p = n :=
    Nat.prod_factorization_pow_eq_self (by omega)
  have hL_pos : 1 ≤ L := by
    rw [Nat.one_le_iff_ne_zero]
    intro hL0
    rw [Finset.lcm_eq_zero_iff] at hL0
    rcases hL0 with ⟨p, hp_mem, hzp0⟩
    have hne_p := prime_z_nonempty (Nat.prime_of_mem_primeFactors hp_mem)
    have h1 := (z_spec_of_nonempty hne_p).1
    omega
  have hn_dvd_UL : n ∣ U L := by
    rw [← hn_prod]
    have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ P) →
        (∏ p ∈ s, p ^ n.factorization p) ∣ U L := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ ?_
          (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
        · exact Nat.Coprime.prod_right fun b hb => by
            have hap := Nat.prime_of_mem_primeFactors (hs a (Finset.mem_insert_self a s))
            have hbp := Nat.prime_of_mem_primeFactors (hs b (Finset.mem_insert_of_mem hb))
            have hab : a ≠ b := fun h => ha (h ▸ hb)
            exact (Nat.coprime_primes hap hbp).2 hab |>.pow _ _
        · have ha_mem := hs a (Finset.mem_insert_self a s)
          exact dvd_trans (hpe_dvd_Uzp a ha_mem) (U_dvd_U_of_dvd (Finset.dvd_lcm ha_mem))
    exact hprod_dvd P fun p hp => hp
  have hzn_le_L : z n ≤ L := hzn_min L hL_pos hn_dvd_UL
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.Nonempty.card_pos hP_ne)) with hcard1 | hcard2
  · rcases Finset.card_eq_one.1 hcard1.symm with ⟨p, hP_eq⟩
    have hp_mem : p ∈ P := by rw [hP_eq]; simp
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hp7 := hp_ge7 p hp_mem
    have hL_eq : L = z p := by simp [L, hP_eq]
    have hn_eq : n = p ^ n.factorization p := by
      conv_lhs => rw [← hn_prod, hP_eq, Finset.prod_singleton]
    have he2 : 2 ≤ n.factorization p := by
      have he1 : 1 ≤ n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)
      by_contra he_lt
      have he_eq : n.factorization p = 1 := by omega
      rw [he_eq, pow_one] at hn_eq
      rw [hn_eq] at hnot_prime
      exact hnot_prime hp
    have hzp_le : z p ≤ p + 1 := by
      rcases hzp_dvd_pm p hp_mem with h | h
      · exact le_trans (Nat.le_of_dvd (by omega) h) (by omega)
      · exact Nat.le_of_dvd (by omega) h
    have hp2_le : p ^ 2 ≤ n := by
      conv_rhs => rw [hn_eq]
      exact Nat.pow_le_pow_right hp.pos he2
    have hsq_bound : p + 1 + 1 < p ^ 2 := by
      have : 7 ≤ p := hp7
      nlinarith
    omega
  · let v2 : ℕ → ℕ := fun p => (z p).factorization 2
    obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image P v2 hP_ne
    let o : ℕ → ℕ := fun p => z p / 2 ^ v2 p
    have hzp_eq : ∀ p ∈ P, z p = 2 ^ v2 p * o p := fun p _ =>
      (Nat.mul_div_cancel' (Nat.ordProj_dvd (z p) 2)).symm
    have hL_dvd : L ∣ 2 ^ v2 k * ∏ p ∈ P, o p := by
      refine Finset.lcm_dvd fun p hp_mem => ?_
      rw [hzp_eq p hp_mem]
      exact mul_dvd_mul (Nat.pow_dvd_pow 2 (hk_max p hp_mem)) (Finset.dvd_prod_of_mem _ hp_mem)
    have hprod_pos : 0 < 2 ^ v2 k * ∏ p ∈ P, o p := by
      refine mul_pos (pow_pos (by decide) _) (Finset.prod_pos fun p hp_mem => ?_)
      have hne_p := prime_z_nonempty (Nat.prime_of_mem_primeFactors hp_mem)
      have h1 := (z_spec_of_nonempty hne_p).1
      have h2 := Nat.ordProj_dvd (z p) 2
      have hle : 2 ^ v2 p ≤ z p := Nat.le_of_dvd h1 h2
      exact Nat.div_pos hle (pow_pos (by decide) _)
    have hL_le : L ≤ z k * ∏ p ∈ P.erase k, o p := by
      have h1 := Nat.le_of_dvd hprod_pos hL_dvd
      have h2 : 2 ^ v2 k * ∏ p ∈ P, o p = z k * ∏ p ∈ P.erase k, o p := by
        rw [← Finset.mul_prod_erase P o hk_mem, ← mul_assoc, ← hzp_eq k hk_mem]
      exact h2 ▸ h1
    have hzk_le : z k ≤ k + 1 := by
      have hk7 := hp_ge7 k hk_mem
      rcases hzp_dvd_pm k hk_mem with h | h
      · exact le_trans (Nat.le_of_dvd (by omega) h) (by omega)
      · exact Nat.le_of_dvd (by omega) h
    have ho_le : ∀ p ∈ P.erase k, o p ≤ (p + 1) / 2 := by
      intro p hp_er
      have hp_mem := Finset.mem_of_mem_erase hp_er
      have hp := Nat.prime_of_mem_primeFactors hp_mem
      have hp7 := hp_ge7 p hp_mem
      have hne_p := prime_z_nonempty hp
      have hzp1 := (z_spec_of_nonempty hne_p).1
      rcases hp.odd_of_ne_two (by omega) with ⟨t, hpt⟩
      rcases eq_or_ne (v2 p) 0 with hv0 | hv_pos
      · have h2_ndvd_zp : ¬ 2 ∣ z p := by
          intro h2d
          have := (Nat.Prime.dvd_iff_one_le_factorization (by decide : Nat.Prime 2) (by omega : z p ≠ 0)).1 h2d
          change 1 ≤ v2 p at this
          omega
        have hcop2 : Nat.Coprime (z p) 2 :=
          (Nat.Prime.coprime_iff_not_dvd (by decide)).2 h2_ndvd_zp |>.symm
        have ho_eq : o p = z p := by simp [o, hv0]
        rw [ho_eq]
        rcases hzp_dvd_pm p hp_mem with h | h
        · have hdiv : z p ∣ (p - 1) / 2 := by
            have hev : p - 1 = 2 * t := by omega
            rw [hev] at h ⊢
            rw [Nat.mul_div_cancel_left _ (by decide)]
            exact hcop2.dvd_of_dvd_mul_left h
          have : (p - 1) / 2 ≤ (p + 1) / 2 := by omega
          exact le_trans (Nat.le_of_dvd (by omega) hdiv) this
        · have hdiv : z p ∣ (p + 1) / 2 := by
            have hev : p + 1 = 2 * (t + 1) := by omega
            rw [hev] at h ⊢
            rw [Nat.mul_div_cancel_left _ (by decide)]
            exact hcop2.dvd_of_dvd_mul_left h
          exact Nat.le_of_dvd (by omega) hdiv
      · have h2_le : 2 ≤ 2 ^ v2 p := by
          have : 1 ≤ v2 p := by omega
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ v2 p := Nat.pow_le_pow_right (by decide) this
        have hzp_le : z p ≤ p + 1 := by
          rcases hzp_dvd_pm p hp_mem with h | h
          · exact le_trans (Nat.le_of_dvd (by omega) h) (by omega)
          · exact Nat.le_of_dvd (by omega) h
        have hmul_le : 2 * o p ≤ 2 ^ v2 p * o p := Nat.mul_le_mul_right _ h2_le
        rw [← hzp_eq p hp_mem] at hmul_le
        omega
    have h7L : 7 ^ P.card * L ≤ 8 * 4 ^ (P.card - 1) * ∏ p ∈ P, p := by
      have hcard_er : (P.erase k).card = P.card - 1 := Finset.card_erase_of_mem hk_mem
      have hpow_split : 7 ^ P.card = 7 * 7 ^ (P.erase k).card := by
        rw [hcard_er, ← pow_succ', Nat.sub_add_cancel (by omega)]
      calc 7 ^ P.card * L
          ≤ (7 * 7 ^ (P.erase k).card) * (z k * ∏ p ∈ P.erase k, o p) := by
            rw [hpow_split]; exact Nat.mul_le_mul_left _ hL_le
        _ = (7 * z k) * ((7 ^ (P.erase k).card) * ∏ p ∈ P.erase k, o p) := by ring
        _ = (7 * z k) * ∏ p ∈ P.erase k, (7 * o p) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ ≤ (8 * k) * ∏ p ∈ P.erase k, (4 * p) := by
            refine Nat.mul_le_mul ?_ (Finset.prod_le_prod' fun p hp_er => ?_)
            · have := hp_ge7 k hk_mem
              omega
            · have hp7 := hp_ge7 p (Finset.mem_of_mem_erase hp_er)
              have hop := ho_le p hp_er
              omega
        _ = (8 * k) * (4 ^ (P.erase k).card * ∏ p ∈ P.erase k, p) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
        _ = 8 * 4 ^ (P.card - 1) * (k * ∏ p ∈ P.erase k, p) := by
            rw [hcard_er]; ring
        _ = 8 * 4 ^ (P.card - 1) * ∏ p ∈ P, p := by
            rw [Finset.mul_prod_erase P (fun p => p) hk_mem]
    have hP_dvd_n : ∏ p ∈ P, p ∣ n := by
      have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ P) → (∏ p ∈ s, p) ∣ n := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_
            (Nat.dvd_of_mem_primeFactors (hs a (Finset.mem_insert_self a s)))
            (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
          exact Nat.Coprime.prod_right fun b hb => by
            have hap := Nat.prime_of_mem_primeFactors (hs a (Finset.mem_insert_self a s))
            have hbp := Nat.prime_of_mem_primeFactors (hs b (Finset.mem_insert_of_mem hb))
            have hab : a ≠ b := fun h => ha (h ▸ hb)
            exact (Nat.coprime_primes hap hbp).2 hab
      exact hprod_dvd P fun p hp => hp
    have hprod_le_n : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd (by omega) hP_dvd_n
    have h49_le_prod : 49 ≤ ∏ p ∈ P, p := by
      have h7_le : 7 ^ P.card ≤ ∏ p ∈ P, p := by
        calc 7 ^ P.card = ∏ _p ∈ P, 7 := (Finset.prod_const _).symm
          _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' fun p hp_mem => hp_ge7 p hp_mem
      have h49_le_7 : 49 ≤ 7 ^ P.card := by
        calc 49 = 7 ^ 2 := by norm_num
          _ ≤ 7 ^ P.card := Nat.pow_le_pow_right (by decide) hcard2
      exact le_trans h49_le_7 h7_le
    have h49L : 49 * L ≤ 32 * n := by
      have hconst : 49 * (8 * 4 ^ (P.card - 1)) ≤ 32 * 7 ^ P.card := by
        have h4pow : 4 ^ (P.card - 1) = 4 * 4 ^ (P.card - 2) := by
          conv_lhs => rw [show P.card - 1 = (P.card - 2) + 1 by omega, pow_succ']
        have h7pow : 7 ^ P.card = 49 * 7 ^ (P.card - 2) := by
          conv_lhs => rw [show P.card = (P.card - 2) + 2 by omega, pow_add]
          ring
        rw [h4pow, h7pow]
        have h47 : 4 ^ (P.card - 2) ≤ 7 ^ (P.card - 2) := Nat.pow_le_pow_left (by decide) _
        nlinarith
      have hmul : 7 ^ P.card * (49 * L) ≤ 7 ^ P.card * (32 * n) := by
        calc 7 ^ P.card * (49 * L) = 49 * (7 ^ P.card * L) := by ring
          _ ≤ 49 * (8 * 4 ^ (P.card - 1) * ∏ p ∈ P, p) := Nat.mul_le_mul_left 49 h7L
          _ = (49 * (8 * 4 ^ (P.card - 1))) * ∏ p ∈ P, p := by ring
          _ ≤ (32 * 7 ^ P.card) * n := Nat.mul_le_mul hconst hprod_le_n
          _ = 7 ^ P.card * (32 * n) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by decide) _)
    have h49_le_n : 49 ≤ n := le_trans h49_le_prod hprod_le_n
    omega

end OMA.P_oeis_a214033

theorem OMA.solution : type_of% @OMA.S_oeis_a214033.main := OMA.P_oeis_a214033.main_proof
