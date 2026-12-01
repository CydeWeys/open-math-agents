import OMAStatements.S_mo_403943

open OMA.S_mo_403943
open Polynomial

namespace OMA.S_mo_403943.Proof

private lemma mult_apply {k : Type*} [Field k] (f h : k[X]) : mult f h = f * h := rfl

private lemma mult_mul {k : Type*} [Field k] (f g : k[X]) : mult (f * g) = mult f * mult g := by
  refine LinearMap.ext fun h => ?_
  change (f * g) * h = f * (g * h)
  rw [mul_assoc]

private lemma mult_add {k : Type*} [Field k] (f g : k[X]) : mult (f + g) = mult f + mult g := by
  refine LinearMap.ext fun h => ?_
  change (f + g) * h = f * h + g * h
  rw [add_mul]

private lemma mult_smul {k : Type*} [Field k] (c : k) (f : k[X]) : mult (c • f) = c • mult f := by
  refine LinearMap.ext fun h => ?_
  change (c • f) * h = c • (f * h)
  rw [smul_mul_assoc]

private lemma mult_zero {k : Type*} [Field k] : mult (0 : k[X]) = 0 := by
  refine LinearMap.ext fun h => ?_
  change (0 : k[X]) * h = 0
  rw [zero_mul]

private lemma mult_one {k : Type*} [Field k] : mult (1 : k[X]) = 1 := by
  refine LinearMap.ext fun h => ?_
  change (1 : k[X]) * h = h
  rw [one_mul]

private lemma mult_comm {k : Type*} [Field k] (f g : k[X]) : Commute (mult f) (mult g) := by
  rw [Commute, SemiconjBy, ← mult_mul, ← mult_mul, mul_comm]

private lemma signOp_apply {k : Type*} [Field k] (f : k[X]) : signOp k f = aeval (-X) f := rfl

private lemma signOp_mul {k : Type*} [Field k] (f g : k[X]) :
    signOp k (f * g) = signOp k f * signOp k g := by
  simp [signOp_apply]

private lemma signOp_X_pow {k : Type*} [Field k] (n : ℕ) :
    signOp k (X ^ n) = (-1 : k) ^ n • (X ^ n : k[X]) := by
  induction n with
  | zero => simp [signOp_apply]
  | succ n ih =>
    rw [pow_succ, signOp_mul, ih, show signOp k X = -X by simp [signOp_apply]]
    simp [pow_succ]

private lemma signOp_monomial {k : Type*} [Field k] (n : ℕ) (r : k) :
    signOp k (monomial n r) = (-1 : k) ^ n • monomial n r := by
  rw [← C_mul_X_pow_eq_monomial, signOp_mul, show signOp k (C r) = C r by simp [signOp_apply],
    signOp_X_pow, mul_smul_comm]

private lemma signOp_hasseDeriv {k : Type*} [Field k] (j : ℕ) (h : k[X]) :
    signOp k (hasseDeriv j h) = (-1 : k) ^ j • hasseDeriv j (signOp k h) := by
  induction h using Polynomial.induction_on' with
  | add f g hf hg => simp [map_add, hf, hg]
  | monomial n r =>
    rw [hasseDeriv_monomial, signOp_monomial, signOp_monomial, map_smul, hasseDeriv_monomial]
    by_cases hjn : j ≤ n
    · rw [smul_smul, ← pow_add, show j + n = (n - j) + 2 * j by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]
    · have h0 : n.choose j = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjn)
      simp [h0]

private lemma commute_signOp_of_even_mult {k : Type*} [Field k] (f : k[X])
    (hf : signOp k f = f) : Commute (signOp k) (mult f) := by
  refine LinearMap.ext fun h => ?_
  change signOp k (f * h) = f * signOp k h
  rw [signOp_mul, hf]

private lemma commute_signOp_X_sq {k : Type*} [Field k] :
    Commute (signOp k) (mult (X ^ 2)) := by
  apply commute_signOp_of_even_mult
  simp [signOp_apply]

private lemma commute_signOp_hasseDeriv_even {k : Type*} [Field k] (j : ℕ) (hj : Even j) :
    Commute (signOp k) (hasseDeriv j) := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨m, rfl⟩ := hj
  change signOp k (hasseDeriv (m + m) h) = hasseDeriv (m + m) (signOp k h)
  rw [signOp_hasseDeriv, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

private lemma commute_signOp_X_mul_hasseDeriv_odd {k : Type*} [Field k] (j : ℕ) (hj : Odd j) :
    Commute (signOp k) (mult X * hasseDeriv j) := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨m, rfl⟩ := hj
  change signOp k (X * hasseDeriv (2 * m + 1) h) = X * hasseDeriv (2 * m + 1) (signOp k h)
  rw [signOp_mul, signOp_hasseDeriv]
  have hX : signOp k X = -X := by simp [signOp_apply]
  have hpow : (-1 : k) ^ (2 * m + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [hX, hpow, neg_smul, one_smul, neg_mul_neg]

private lemma hasseDeriv_comm_mult_of_zero {k : Type*} [Field k] (f : k[X]) (j : ℕ)
    (hf : ∀ i, 1 ≤ i → i ≤ j → hasseDeriv i f = 0) :
    Commute (hasseDeriv j) (mult f) := by
  refine LinearMap.ext fun h => ?_
  change hasseDeriv j (f * h) = f * hasseDeriv j h
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => hasseDeriv a f * hasseDeriv b h)]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hne
    have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hne
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [hf i hi1 hij]
  · simp

private lemma choose_p_pow_mul_cast {k : Type*} [Field k] (p s q : ℕ) [CharP k p] (hp : p.Prime) :
    ((Nat.choose (p ^ s * q) (p ^ s) : ℕ) : k) = (q : k) := by
  rcases q with _ | q
  · simp [Nat.choose_eq_zero_of_lt (pow_pos hp.pos s)]
  have hps : 0 < p ^ s := pow_pos hp.pos s
  have : CharP k[X] p := Polynomial.charP
  have hfact : Fact p.Prime := ⟨hp⟩
  have h1 : ((X + 1 : k[X]) ^ (p ^ s * (q + 1))) = (X ^ (p ^ s) + 1 : k[X]) ^ (q + 1) := by
    rw [pow_mul, add_pow_char_pow, one_pow]
  have h2 := congrArg (fun P : k[X] => P.coeff (p ^ s)) h1
  rw [add_pow, add_pow] at h2
  simp only [one_pow, mul_one, finsetSum_coeff] at h2
  have hle : p ^ s ≤ p ^ s * (q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos q)
  have hlhs : (∑ x ∈ Finset.range (p ^ s * (q + 1) + 1),
      (X ^ x).coeff (p ^ s) * ((p ^ s * (q + 1)).choose x : k)) =
      ((Nat.choose (p ^ s * (q + 1)) (p ^ s) : ℕ) : k) := by
    rw [Finset.sum_eq_single (p ^ s)]
    · simp
    · intro b _ hb
      simp [coeff_X_pow, hb.symm]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  have hrhs : (∑ x ∈ Finset.range (q + 2),
      ((X ^ (p ^ s)) ^ x).coeff (p ^ s) * ((q + 1).choose x : k)) = ((q + 1 : ℕ) : k) := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb
      rw [← pow_mul, coeff_X_pow]
      have hne : p ^ s * b ≠ p ^ s := by
        intro heq
        apply hb
        have : p ^ s * b = p ^ s * 1 := by simpa using heq
        exact Nat.mul_left_cancel hps this
      simp [hne.symm]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  simpa [hlhs, hrhs, hle] using h2

private lemma choose_cast_eq_zero_of_dvd {k : Type*} [Field k] (p r i a : ℕ) [CharP k p]
    (hp : p.Prime) (hi1 : 1 ≤ i) (hir : i < p ^ (r + 1)) (ha : p ^ (r + 1) ∣ a) :
    ((Nat.choose a i : ℕ) : k) = 0 := by
  by_cases hia : i ≤ a
  · have hapos : 0 < a := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hia
    obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hapos)
    obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (by omega : 0 < i))
    have hidvd : i * Nat.choose a i = a * Nat.choose a' i' := by
      rw [ha', hi', mul_comm (i' + 1)]
      exact (Nat.add_one_mul_choose_eq a' i').symm
    have hchoose_ne : Nat.choose a i ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hia)
    have hi_ne : i ≠ 0 := by omega
    have hfact : Fact p.Prime := ⟨hp⟩
    have hvp_i : padicValNat p i ≤ r := by
      by_contra! hgt
      have hdvd : p ^ (r + 1) ∣ i :=
        (padicValNat_dvd_iff_le hi_ne).mpr hgt
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le_of_gt hir)
    have hmul : p ^ (r + 1) ∣ i * Nat.choose a i := by
      rw [hidvd]
      exact dvd_mul_of_dvd_left ha _
    have hvp_mul : r + 1 ≤ padicValNat p (i * Nat.choose a i) :=
      (padicValNat_dvd_iff_le (Nat.mul_ne_zero hi_ne hchoose_ne)).mp hmul
    rw [padicValNat.mul hi_ne hchoose_ne] at hvp_mul
    have hvp_c : 1 ≤ padicValNat p (Nat.choose a i) := by omega
    have hp_dvd : p ∣ Nat.choose a i := by
      rw [← pow_one p]
      exact (padicValNat_dvd_iff_le hchoose_ne).mpr hvp_c
    exact (CharP.cast_eq_zero_iff k p (Nat.choose a i)).mpr hp_dvd
  · have hlt : a < i := Nat.lt_of_not_ge hia
    simp [Nat.choose_eq_zero_of_lt hlt]

private lemma hasseDeriv_eq_zero_of_dvd {k : Type*} [Field k] (p r i : ℕ) [CharP k p]
    (hp : p.Prime) (hi1 : 1 ≤ i) (hir : i < p ^ (r + 1)) (f : k[X])
    (hf : ∀ a ∈ f.support, p ^ (r + 1) ∣ a) :
    hasseDeriv i f = 0 := by
  rw [hasseDeriv_apply, Polynomial.sum_def]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [choose_cast_eq_zero_of_dvd p r i a hp hi1 hir (hf a ha), zero_mul, monomial_zero_right]

private lemma hasseDeriv_mul_eq {k : Type*} [Field k] (j1 j2 : ℕ) (g1 g2 : k[X]) :
    (mult g1 * hasseDeriv j1) * (mult g2 * hasseDeriv j2) =
      ∑ i ∈ Finset.range (j1 + 1),
        (((j1 - i) + j2).choose (j1 - i) : k) •
          (mult (g1 * hasseDeriv i g2) * hasseDeriv (j1 - i + j2)) := by
  refine LinearMap.ext fun h => ?_
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, mult_apply]
  rw [hasseDeriv_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => hasseDeriv a g2 * hasseDeriv b (hasseDeriv j2 h)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp := congrArg (fun L => L h) (hasseDeriv_comp (R := k) (j1 - i) j2)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
  rw [hcomp, mul_smul_comm, mul_smul_comm, ← mul_assoc, nsmul_eq_mul, Algebra.smul_def,
    ← C_eq_natCast, algebraMap_eq]

private def hasseSubmodule (k : Type*) [Field k] : Submodule k (Module.End k k[X]) where
  carrier := {T | ∃ (M : ℕ) (g : ℕ → k[X]), T = ∑ j ∈ Finset.range M, mult (g j) * hasseDeriv j}
  zero_mem' := ⟨0, fun _ => 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨M1, g1, rfl⟩ ⟨M2, g2, rfl⟩
    refine ⟨max M1 M2, fun j => (if j < M1 then g1 j else 0) + (if j < M2 then g2 j else 0), ?_⟩
    have hsum1 : (∑ j ∈ Finset.range M1, mult (g1 j) * hasseDeriv j) =
        ∑ j ∈ Finset.range (max M1 M2), mult (if j < M1 then g1 j else 0) * hasseDeriv j := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left M1 M2))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_pos (Finset.mem_range.mp hj)]
      · intro j _ hj
        have hj' : ¬ j < M1 := fun h => hj (Finset.mem_range.mpr h)
        simp [hj', mult_zero]
    have hsum2 : (∑ j ∈ Finset.range M2, mult (g2 j) * hasseDeriv j) =
        ∑ j ∈ Finset.range (max M1 M2), mult (if j < M2 then g2 j else 0) * hasseDeriv j := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right M1 M2))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_pos (Finset.mem_range.mp hj)]
      · intro j _ hj
        have hj' : ¬ j < M2 := fun h => hj (Finset.mem_range.mpr h)
        simp [hj', mult_zero]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mult_add, add_mul]
  smul_mem' := by
    rintro c _ ⟨M, g, rfl⟩
    refine ⟨M, fun j => c • g j, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mult_smul, smul_mul_assoc]

private lemma mem_hasseSubmodule_single {k : Type*} [Field k] (j : ℕ) (g : k[X]) :
    mult g * hasseDeriv j ∈ hasseSubmodule k := by
  refine ⟨j + 1, fun i => if i = j then g else 0, ?_⟩
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij, mult_zero]
  · intro hj
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj

private def hasseSubalgebra (k : Type*) [Field k] : Subalgebra k (Module.End k k[X]) where
  carrier := (hasseSubmodule k).carrier
  zero_mem' := (hasseSubmodule k).zero_mem'
  add_mem' := (hasseSubmodule k).add_mem'
  one_mem' := by
    have : (1 : Module.End k k[X]) = mult 1 * hasseDeriv 0 := by
      rw [hasseDeriv_zero, mult_one]
      rfl
    rw [this]
    exact mem_hasseSubmodule_single 0 1
  mul_mem' := by
    rintro _ _ ⟨M1, g1, rfl⟩ ⟨M2, g2, rfl⟩
    rw [Finset.sum_mul]
    refine Submodule.sum_mem (hasseSubmodule k) fun j1 _ => ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem (hasseSubmodule k) fun j2 _ => ?_
    rw [hasseDeriv_mul_eq]
    refine Submodule.sum_mem (hasseSubmodule k) fun ij _ => ?_
    exact Submodule.smul_mem (hasseSubmodule k) _ (mem_hasseSubmodule_single _ _)
  algebraMap_mem' := fun c => by
    have : algebraMap k (Module.End k k[X]) c = mult (C c) * hasseDeriv 0 := by
      refine LinearMap.ext fun h => ?_
      change c • h = C c * hasseDeriv 0 h
      rw [hasseDeriv_zero', Algebra.smul_def, algebraMap_eq]
    rw [this]
    exact mem_hasseSubmodule_single 0 (C c)

private lemma operators_le_hasseSubalgebra {k : Type*} [Field k] (p r : ℕ) :
    operators k p r ≤ hasseSubalgebra k := by
  apply Algebra.adjoin_le
  intro T hT
  have hspan : T ∈ Submodule.span k {S | ∃ (j : ℕ) (g : k[X]), j < 2 * p ^ r ∧ S = mult g * hasseDeriv j} := hT.2
  refine (Submodule.span_le.mpr ?_) hspan
  rintro S ⟨j, g, _, rfl⟩
  exact mem_hasseSubmodule_single j g

private lemma operators_le_comm_signOp {k : Type*} [Field k] (p r : ℕ) :
    operators k p r ≤ Subalgebra.centralizer k ({signOp k} : Set (Module.End k k[X])) := by
  apply Algebra.adjoin_le
  intro T hT S hS
  rw [Set.mem_singleton_iff] at hS
  subst hS
  exact hT.1.eq

private lemma hasse_sum_unique {k : Type*} [Field k] (M : ℕ) (g : ℕ → k[X])
    (h : ∑ j ∈ Finset.range M, mult (g j) * hasseDeriv j = 0) :
    ∀ j < M, g j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hval := congrArg (fun L : Module.End k k[X] => L (X ^ j)) h
    simp only [LinearMap.sum_apply, LinearMap.zero_apply, Module.End.mul_apply, mult_apply] at hval
    rw [Finset.sum_eq_single j] at hval
    · have hX : hasseDeriv j (X ^ j : k[X]) = 1 := by
        rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial, Nat.sub_self, Nat.choose_self,
          Nat.cast_one, mul_one, monomial_zero_left, map_one]
      simpa [hX] using hval
    · intro i hi hij
      have hiM : i < M := Finset.mem_range.mp hi
      rcases lt_trichotomy i j with hilt | rfl | hjlt
      · rw [ih i hilt hiM, zero_mul]
      · exact absurd rfl hij
      · have hdeg : (X ^ j : k[X]).natDegree < i :=
          lt_of_le_of_lt (natDegree_X_pow_le j) hjlt
        rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ hdeg, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hj) hnot

private lemma hasseDeriv_comm_X {k : Type*} [Field k] (j : ℕ) :
    hasseDeriv (j + 1) * mult (X : k[X]) - mult (X : k[X]) * hasseDeriv (j + 1) = hasseDeriv j := by
  refine LinearMap.ext fun h => ?_
  change hasseDeriv (j + 1) (X * h) - X * hasseDeriv (j + 1) h = hasseDeriv j h
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => hasseDeriv a X * hasseDeriv b h)]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, hasseDeriv_zero']
  rw [Finset.sum_range_succ']
  simp only [hasseDeriv_one', derivative_X, one_mul, zero_add]
  have hrest : ∑ i ∈ Finset.range j,
      hasseDeriv (i + 1 + 1) (X : k[X]) * hasseDeriv (j + 1 - (i + 1 + 1)) h = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hasseDeriv_X (i + 1 + 1) (by omega), zero_mul]
  rw [hrest, zero_add]
  simp only [Nat.add_sub_cancel]
  ring

private lemma hasseDeriv_comm_X_sq {k : Type*} [Field k] (j : ℕ) (h : k[X]) :
    hasseDeriv j (X ^ 2 * h) - X ^ 2 * hasseDeriv j h =
      (if 1 ≤ j then (2 : k) • (X * hasseDeriv (j - 1) h) else 0) +
      (if 2 ≤ j then hasseDeriv (j - 2) h else 0) := by
  rw [hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => hasseDeriv a (X ^ 2) * hasseDeriv b h)]
  rcases j with _ | _ | j
  · simp
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.sub_zero, hasseDeriv_zero']
    have h1 : hasseDeriv 1 (X ^ 2 : k[X]) = (2 : k) • X := by
      rw [hasseDeriv_one', derivative_X_pow]
      simp [Algebra.smul_def, algebraMap_eq]
    rw [h1, smul_mul_assoc]
    simp
  · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have h1 : hasseDeriv 1 (X ^ 2 : k[X]) = (2 : k) • X := by
      rw [hasseDeriv_one', derivative_X_pow]
      simp [Algebra.smul_def, algebraMap_eq]
    have h2 : hasseDeriv 2 (X ^ 2 : k[X]) = 1 := by
      rw [← monomial_one_right_eq_X_pow, hasseDeriv_monomial]
      simp
    have hrest : ∑ i ∈ Finset.range j, hasseDeriv (i + 3) (X ^ 2 : k[X]) * hasseDeriv (j + 2 - (i + 3)) h = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hdeg : (X ^ 2 : k[X]).natDegree < i + 3 :=
        lt_of_le_of_lt (natDegree_X_pow_le 2) (by omega)
      rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ hdeg, zero_mul]
    simp only [Nat.sub_zero, hasseDeriv_zero']
    rw [hrest, zero_add, h2, one_mul, h1, smul_mul_assoc]
    simp only [Nat.add_sub_cancel_right]
    rw [if_pos (by omega : 1 ≤ j + 1 + 1), if_pos (by omega : 2 ≤ j + 1 + 1)]
    have hs1 : j + 1 + 1 - (0 + 1 + 1) = j := by omega
    rw [hs1]
    ring

private lemma exists_mult_of_comm {k : Type*} [Field k] (p r : ℕ) [CharP k p] (hp : p.Prime)
    (T : Module.End k k[X]) (hT : T ∈ operators k p r)
    (hcomm : ∀ S ∈ operators k p r, Commute S T) :
    ∃ f : k[X], T = mult f := by
  have hmem := operators_le_hasseSubalgebra p r hT
  obtain ⟨M, g, rfl⟩ := hmem
  rcases M with _ | M
  · exact ⟨0, by simp [mult_zero]⟩
  have h2pr : 0 < 2 * p ^ r := by
    have := pow_pos hp.pos r
    omega
  by_cases hp2 : p = 2
  · subst hp2
    have hXmem : mult (X : k[X]) ∈ operators k 2 r := by
      apply Algebra.subset_adjoin
      refine ⟨?_, Submodule.subset_span ⟨0, X, h2pr, by rw [hasseDeriv_zero]; exact (mul_one _).symm⟩⟩
      apply commute_signOp_of_even_mult
      simp only [signOp_apply, aeval_X]
      have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
      have hneg : (-1 : k) = 1 := by
        rw [eq_comm, ← sub_eq_zero, sub_neg_eq_add, one_add_one_eq_two, h2]
      rw [← neg_one_smul k X, hneg, one_smul]
    have hcommX : (∑ j ∈ Finset.range (M + 1), mult (g j) * hasseDeriv j) * mult X -
        mult X * (∑ j ∈ Finset.range (M + 1), mult (g j) * hasseDeriv j) = 0 := by
      rw [(hcomm (mult X) hXmem).eq, sub_self]
    have hrewrite : (∑ j ∈ Finset.range (M + 1), mult (g j) * hasseDeriv j) * mult X -
        mult X * (∑ j ∈ Finset.range (M + 1), mult (g j) * hasseDeriv j) =
        ∑ j ∈ Finset.range M, mult (g (j + 1)) * hasseDeriv j := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
      have h0 : mult (g 0) * hasseDeriv 0 * mult X - mult X * (mult (g 0) * hasseDeriv 0) = 0 := by
        rw [hasseDeriv_zero]
        change mult (g 0) * 1 * mult X - mult X * (mult (g 0) * 1) = 0
        rw [mul_one, (mult_comm _ _).eq, sub_self]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc (mult X), (mult_comm X (g (j + 1))).eq, mul_assoc (mult (g (j + 1))),
        mul_assoc (mult (g (j + 1))), ← mul_sub, hasseDeriv_comm_X]
    rw [hrewrite] at hcommX
    have hg0 := hasse_sum_unique M (fun j => g (j + 1)) hcommX
    refine ⟨g 0, ?_⟩
    rw [Finset.sum_range_succ']
    have hrest : ∑ j ∈ Finset.range M, mult (g (j + 1)) * hasseDeriv (j + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hg0 j (Finset.mem_range.mp hj), mult_zero, zero_mul]
    rw [hrest, zero_add, hasseDeriv_zero]
    exact mul_one (mult (g 0))
  · have h2ne : (2 : k) ≠ 0 := by
      intro h2
      have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp h2
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
    have hX2mem : mult (X ^ 2 : k[X]) ∈ operators k p r := by
      apply Algebra.subset_adjoin
      exact ⟨commute_signOp_X_sq,
        Submodule.subset_span ⟨0, X ^ 2, h2pr, by rw [hasseDeriv_zero]; exact (mul_one _).symm⟩⟩
    have hcommX2 : (∑ j ∈ Finset.range (M + 1), mult (g j) * hasseDeriv j) * mult (X ^ 2) -
        mult (X ^ 2) * (∑ j ∈ Finset.range (M + 1), mult (g j) * hasseDeriv j) = 0 := by
      rw [(hcomm (mult (X ^ 2)) hX2mem).eq, sub_self]
    let c : ℕ → k[X] := fun j =>
      (2 : k) • (X * g (j + 1)) + (if j + 2 < M + 1 then g (j + 2) else 0)
    have hrewrite : (∑ j ∈ Finset.range (M + 1), mult (g j) * hasseDeriv j) * mult (X ^ 2) -
        mult (X ^ 2) * (∑ j ∈ Finset.range (M + 1), mult (g j) * hasseDeriv j) =
        ∑ j ∈ Finset.range M, mult (c j) * hasseDeriv j := by
      refine LinearMap.ext fun h => ?_
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply, mult_apply,
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hlhs : ∑ j ∈ Finset.range (M + 1),
          (g j * hasseDeriv j (X ^ 2 * h) - X ^ 2 * (g j * hasseDeriv j h)) =
          ∑ j ∈ Finset.range (M + 1),
            g j * (hasseDeriv j (X ^ 2 * h) - X ^ 2 * hasseDeriv j h) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hlhs]
      simp_rw [hasseDeriv_comm_X_sq, mul_add]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ j ∈ Finset.range (M + 1),
          g j * (if 1 ≤ j then (2 : k) • (X * hasseDeriv (j - 1) h) else 0)) =
          ∑ j ∈ Finset.range M, ((2 : k) • (X * g (j + 1))) * hasseDeriv j h := by
        rw [Finset.sum_range_succ']
        simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]
        rw [mul_smul_comm, smul_mul_assoc]
        congr 1
        ring
      have h2 : (∑ j ∈ Finset.range (M + 1),
          g j * (if 2 ≤ j then hasseDeriv (j - 2) h else 0)) =
          ∑ j ∈ Finset.range M, (if j + 2 < M + 1 then g (j + 2) else 0) * hasseDeriv j h := by
        rcases M with _ | M'
        · simp
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.not_le.mpr (by omega : 0 < 2), Nat.not_le.mpr (by omega : 1 < 2),
          ↓reduceIte, mul_zero, add_zero]
        rw [Finset.sum_range_succ]
        have hlast : (if M' + 2 < M' + 1 + 1 then g (M' + 2) else 0) * hasseDeriv M' h = 0 := by
          simp
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < M' := Finset.mem_range.mp hj
        rw [if_pos (by omega : 2 ≤ j + 2), if_pos (by omega : j + 2 < M' + 1 + 1)]
        simp
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c, add_mul]
    rw [hrewrite] at hcommX2
    have hc0 := hasse_sum_unique M c hcommX2
    have hg_zero : ∀ d < M, g (M - d) = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro hd
        have hidx : M - d - 1 < M := by omega
        have hcj := hc0 (M - d - 1) hidx
        simp only [c] at hcj
        have hnext : (if M - d - 1 + 2 < M + 1 then g (M - d - 1 + 2) else 0) = 0 := by
          split_ifs with hif
          · have hdpos : 0 < d := by omega
            have heq : M - d - 1 + 2 = M - (d - 1) := by omega
            rw [heq]
            exact ih (d - 1) (by omega) (by omega)
          · rfl
        rw [hnext, add_zero, Algebra.smul_def, algebraMap_eq] at hcj
        have hC : C (2 : k) ≠ 0 := C_ne_zero.mpr h2ne
        have hX : (X : k[X]) ≠ 0 := X_ne_zero
        have heq : M - d - 1 + 1 = M - d := by omega
        rw [heq] at hcj
        rcases mul_eq_zero.mp hcj with hC0 | hXg
        · exact absurd hC0 hC
        · exact (mul_eq_zero.mp hXg).resolve_left hX
    refine ⟨g 0, ?_⟩
    rw [Finset.sum_range_succ']
    have hrest : ∑ j ∈ Finset.range M, mult (g (j + 1)) * hasseDeriv (j + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjM : j < M := Finset.mem_range.mp hj
      have hgj : g (j + 1) = 0 := by
        have := hg_zero (M - (j + 1)) (by omega)
        rwa [show M - (M - (j + 1)) = j + 1 by omega] at this
      rw [hgj, mult_zero, zero_mul]
    rw [hrest, zero_add, hasseDeriv_zero]
    exact mul_one (mult (g 0))

end OMA.S_mo_403943.Proof

theorem OMA.solution : type_of% @OMA.S_mo_403943.main := by
  intro k _ p r _ hp T
  constructor
  · rintro ⟨hT, hcomm⟩
    obtain ⟨f, rfl⟩ := OMA.S_mo_403943.Proof.exists_mult_of_comm p r hp T hT hcomm
    refine ⟨f, rfl, fun a ha => ?_⟩
    have h2pr : 0 < 2 * p ^ r := by
      have := pow_pos hp.pos r
      omega
    have hhasse : ∀ j, 1 ≤ j → j < 2 * p ^ r → hasseDeriv j f = 0 := by
      intro j hj1 hjlt
      rcases Nat.even_or_odd j with hje | hjo
      · have hjmem : hasseDeriv j ∈ operators k p r := by
          apply Algebra.subset_adjoin
          exact ⟨OMA.S_mo_403943.Proof.commute_signOp_hasseDeriv_even j hje,
            Submodule.subset_span ⟨j, 1, hjlt, by rw [OMA.S_mo_403943.Proof.mult_one, one_mul]⟩⟩
        have hc := congrArg (fun L : Module.End k k[X] => L 1) (hcomm (hasseDeriv j) hjmem).eq
        change hasseDeriv j (mult f 1) = mult f (hasseDeriv j 1) at hc
        simp only [OMA.S_mo_403943.Proof.mult_apply, mul_one,
          hasseDeriv_apply_one j hj1, mul_zero] at hc
        exact hc
      · have hjmem : mult X * hasseDeriv j ∈ operators k p r := by
          apply Algebra.subset_adjoin
          exact ⟨OMA.S_mo_403943.Proof.commute_signOp_X_mul_hasseDeriv_odd j hjo,
            Submodule.subset_span ⟨j, X, hjlt, rfl⟩⟩
        have hc := congrArg (fun L : Module.End k k[X] => L 1)
          (hcomm (mult X * hasseDeriv j) hjmem).eq
        change mult X (hasseDeriv j (mult f 1)) = mult f (mult X (hasseDeriv j 1)) at hc
        simp only [OMA.S_mo_403943.Proof.mult_apply, mul_one,
          hasseDeriv_apply_one j hj1, mul_zero] at hc
        exact (mul_eq_zero.mp hc).resolve_left X_ne_zero
    have hpdvd : ∀ s ≤ r + 1, p ^ s ∣ a := by
      intro s hs
      induction s with
      | zero => simp
      | succ s ih =>
        have ihs : p ^ s ∣ a := ih (by omega)
        obtain ⟨q, rfl⟩ := ihs
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · simp
        have hps_lt : p ^ s < 2 * p ^ r := by
          have : p ^ s ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
          have : 0 < p ^ r := pow_pos hp.pos r
          omega
        have hps_pos : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
        have hhd := congrArg (fun P : k[X] => P.coeff (p ^ s * q - p ^ s))
          (hhasse (p ^ s) hps_pos hps_lt)
        rw [hasseDeriv_coeff, coeff_zero] at hhd
        have hadd : p ^ s * q - p ^ s + p ^ s = p ^ s * q :=
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hq)
        rw [hadd] at hhd
        have hfcoeff : f.coeff (p ^ s * q) ≠ 0 := mem_support_iff.mp ha
        have hch0 : ((Nat.choose (p ^ s * q) (p ^ s) : ℕ) : k) = 0 :=
          (mul_eq_zero.mp hhd).resolve_right hfcoeff
        rw [OMA.S_mo_403943.Proof.choose_p_pow_mul_cast p s q hp] at hch0
        have hpq : p ∣ q := (CharP.cast_eq_zero_iff k p q).mp hch0
        obtain ⟨q', rfl⟩ := hpq
        exact ⟨q', by rw [pow_succ]; ring⟩
    have hpr1 : p ^ (r + 1) ∣ a := hpdvd (r + 1) le_rfl
    have h2dvd : 2 ∣ a := by
      by_cases hp2 : p = 2
      · subst hp2
        exact dvd_trans ⟨2 ^ r, by rw [pow_succ']⟩ hpr1
      · have h2ne : (2 : k) ≠ 0 := by
          intro h2
          have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff k p 2).mp h2
          exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)
        have hsign : Commute (signOp k) (mult f) :=
          OMA.S_mo_403943.Proof.operators_le_comm_signOp p r hT (signOp k) (Set.mem_singleton _)
        have hfeq := congrArg (fun L : Module.End k k[X] => L 1) hsign.eq
        change signOp k (mult f 1) = mult f (signOp k 1) at hfeq
        have hs1 : signOp k 1 = 1 := by simp [OMA.S_mo_403943.Proof.signOp_apply]
        simp only [OMA.S_mo_403943.Proof.mult_apply, mul_one, hs1] at hfeq
        have hcoeff := congrArg (fun P : k[X] => P.coeff a) hfeq
        have haeval : (signOp k f).coeff a = (-1 : k) ^ a * f.coeff a := by
          conv_lhs => rw [← sum_monomial_eq f, Polynomial.sum_def, map_sum]
          simp_rw [OMA.S_mo_403943.Proof.signOp_monomial, finsetSum_coeff, coeff_smul,
            coeff_monomial, smul_eq_mul]
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba
            simp [hba]
          · intro hnot
            exact absurd ha hnot
        rw [haeval] at hcoeff
        have hfcoeff : f.coeff a ≠ 0 := mem_support_iff.mp ha
        have hpow1 : (-1 : k) ^ a = 1 := by
          have : ((-1 : k) ^ a - 1) * f.coeff a = 0 := by linear_combination hcoeff
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hfcoeff)
        rcases Nat.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m, by ring⟩
        · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hpow1
          exfalso
          apply h2ne
          linear_combination -hpow1
    exact Nat.lcm_dvd h2dvd hpr1
  · rintro ⟨f, rfl, hdiv⟩
    have h2pr : 0 < 2 * p ^ r := by
      have := pow_pos hp.pos r
      omega
    have hsign_f : signOp k f = f := by
      rw [← sum_monomial_eq f, Polynomial.sum_def, map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [OMA.S_mo_403943.Proof.signOp_monomial]
      have h2a : 2 ∣ a := dvd_trans (Nat.dvd_lcm_left 2 (p ^ (r + 1))) (hdiv a ha)
      obtain ⟨m, rfl⟩ := h2a
      rw [pow_mul, neg_one_sq, one_pow, one_smul]
    refine ⟨?_, ?_⟩
    · apply Algebra.subset_adjoin
      refine ⟨OMA.S_mo_403943.Proof.commute_signOp_of_even_mult f hsign_f,
        Submodule.subset_span ⟨0, f, h2pr, by rw [hasseDeriv_zero]; exact (mul_one (mult f)).symm⟩⟩
    · intro S hS
      have hle : operators k p r ≤ Subalgebra.centralizer k ({mult f} : Set (Module.End k k[X])) := by
        apply Algebra.adjoin_le
        intro U hU
        have hspan : U ∈ Submodule.span k
            {V | ∃ (j : ℕ) (g : k[X]), j < 2 * p ^ r ∧ V = mult g * hasseDeriv j} := hU.2
        have hle_sub : Submodule.span k
            {V | ∃ (j : ℕ) (g : k[X]), j < 2 * p ^ r ∧ V = mult g * hasseDeriv j} ≤
            (Subalgebra.centralizer k ({mult f} : Set (Module.End k k[X]))).toSubmodule := by
          refine Submodule.span_le.mpr ?_
          rintro V ⟨j, g, hjlt, rfl⟩ W hW
          rw [Set.mem_singleton_iff] at hW
          subst hW
          have hjlt' : j < p ^ (r + 1) := by
            have : 2 ≤ p := hp.two_le
            have : 2 * p ^ r ≤ p * p ^ r := Nat.mul_le_mul_right _ this
            rw [← pow_succ'] at this
            exact lt_of_lt_of_le hjlt this
          have hc_deriv : Commute (hasseDeriv j) (mult f) := by
            apply OMA.S_mo_403943.Proof.hasseDeriv_comm_mult_of_zero
            intro i hi1 hij
            exact OMA.S_mo_403943.Proof.hasseDeriv_eq_zero_of_dvd p r i hp hi1
              (lt_of_le_of_lt hij hjlt') f
              fun a ha => dvd_trans (Nat.dvd_lcm_right 2 (p ^ (r + 1))) (hdiv a ha)
          exact ((OMA.S_mo_403943.Proof.mult_comm g f).mul_left hc_deriv).eq.symm
        exact hle_sub hspan
      exact (hle hS (mult f) (Set.mem_singleton _)).symm
