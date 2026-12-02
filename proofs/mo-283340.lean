import OMAStatements.S_mo_283340

open OMA.S_mo_283340

section Helpers

variable {k : Type} {p : ℕ} [Field k] [CharP k p] [Fact p.Prime]

private lemma prime_pos : 0 < p := (Fact.out : p.Prime).pos
private lemma prime_two_le : 2 ≤ p := (Fact.out : p.Prime).two_le

private lemma choose_pred_sign :
    ∀ j ≤ p - 1, ((-1 : k) ^ (p - 1 - j)) * ((Nat.choose (p - 1) j : ℕ) : k) = 1 := by
  intro j hj
  induction j with
  | zero =>
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rcases (Fact.out : p.Prime).eq_two_or_odd with hp2 | hodd
    · subst hp2
      have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
      have hneg : (-1 : k) = 1 := by
        apply neg_eq_iff_add_eq_zero.mpr
        have : (1 : k) + 1 = (2 : k) := by norm_num
        rw [this, h2]
      simp [hneg]
    · have heven : Even (p - 1) := by
        obtain ⟨t, ht⟩ := Nat.odd_iff.mpr hodd
        exact ⟨t, by omega⟩
      exact heven.neg_one_pow
  | succ j ih =>
    have hj_le : j ≤ p - 1 := by omega
    have ih' := ih hj_le
    have hnat : Nat.choose (p - 1) (j + 1) * (j + 1) = Nat.choose (p - 1) j * (p - 1 - j) := by
      have h1 := Nat.choose_succ_right_eq (p - 1) j
      linarith
    have hcast : ((Nat.choose (p - 1) (j + 1) : ℕ) : k) * ((j + 1 : ℕ) : k) =
        ((Nat.choose (p - 1) j : ℕ) : k) * ((p - 1 - j : ℕ) : k) := by
      have h := congrArg (Nat.cast (R := k)) hnat
      simpa only [Nat.cast_mul] using h
    have hp_sub : ((p - 1 - j : ℕ) : k) = -((j + 1 : ℕ) : k) := by
      have hadd : (p - 1 - j) + (j + 1) = p := by omega
      have hsum : ((p - 1 - j : ℕ) : k) + ((j + 1 : ℕ) : k) = 0 := by
        rw [← Nat.cast_add, hadd, CharP.cast_eq_zero k p]
      exact eq_neg_of_add_eq_zero_left hsum
    have hj_ne : ((j + 1 : ℕ) : k) ≠ 0 := by
      intro h0
      have hdvd : p ∣ j + 1 := (CharP.cast_eq_zero_iff k p (j + 1)).mp h0
      have hle := Nat.le_of_dvd (Nat.succ_pos j) hdvd
      omega
    rw [hp_sub, mul_neg] at hcast
    have hch : ((Nat.choose (p - 1) (j + 1) : ℕ) : k) = -((Nat.choose (p - 1) j : ℕ) : k) := by
      apply mul_right_cancel₀ hj_ne
      rw [hcast, neg_mul]
    have hexp : p - 1 - j = (p - 1 - (j + 1)) + 1 := by omega
    rw [hch, mul_neg]
    rw [hexp, pow_succ] at ih'
    have : -((-1 : k) ^ (p - 1 - (j + 1)) * ((Nat.choose (p - 1) j : ℕ) : k)) =
        (-1 : k) ^ (p - 1 - (j + 1)) * (-1) * ((Nat.choose (p - 1) j : ℕ) : k) := by ring
    rw [this, ih']

private lemma choose_prime_cast_zero {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < p) :
    ((Nat.choose p r : ℕ) : k) = 0 :=
  (CharP.cast_eq_zero_iff k p _).mpr ((Fact.out : p.Prime).dvd_choose_self (by omega) hr2)

private lemma ad_pow_succ {M : Type*} [LieRing M] [LieAlgebra k M] (x y : M) (n : ℕ) :
    (LieAlgebra.ad k M x ^ (n + 1)) y = ⁅x, (LieAlgebra.ad k M x ^ n) y⁆ := by
  rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]

private lemma ad_pow_smul {M : Type*} [LieRing M] [LieAlgebra k M] (c : k) (x y : M) (n : ℕ) :
    (LieAlgebra.ad k M (c • x) ^ n) y = c ^ n • (LieAlgebra.ad k M x ^ n) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ad_pow_succ, ih, smul_lie, lie_smul, pow_succ', mul_smul, ad_pow_succ]

private lemma ad_ad_pow {M : Type*} [LieRing M] [LieAlgebra k M] (a b : M) (m : ℕ) :
    LieAlgebra.ad k M ((LieAlgebra.ad k M a ^ m) b) =
      ∑ j ∈ Finset.range (m + 1),
        ((-1 : k) ^ (m - j) * ((Nat.choose m j : ℕ) : k)) •
          (LieAlgebra.ad k M a ^ j * LieAlgebra.ad k M b * LieAlgebra.ad k M a ^ (m - j)) := by
  let A := LieAlgebra.ad k M a
  let B := LieAlgebra.ad k M b
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec : LieAlgebra.ad k M ((A ^ (m + 1)) b) =
        A * LieAlgebra.ad k M ((A ^ m) b) - LieAlgebra.ad k M ((A ^ m) b) * A := by
      ext y
      dsimp only [A]
      rw [ad_pow_succ, LieAlgebra.ad_apply, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply, LieAlgebra.ad_apply,
        LieAlgebra.ad_apply, leibniz_lie]
      abel
    rw [hrec, ih, Finset.mul_sum, Finset.sum_mul]
    have hL : (∑ j ∈ Finset.range (m + 1),
        A * (((-1 : k) ^ (m - j) * ((Nat.choose m j : ℕ) : k)) • (A ^ j * B * A ^ (m - j)))) =
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : k) ^ (m - j) * ((Nat.choose m j : ℕ) : k)) • (A ^ (j + 1) * B * A ^ (m - j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, pow_succ']
    have hR : (∑ j ∈ Finset.range (m + 1),
        (((-1 : k) ^ (m - j) * ((Nat.choose m j : ℕ) : k)) • (A ^ j * B * A ^ (m - j))) * A) =
        ∑ j ∈ Finset.range (m + 1),
          ((-1 : k) ^ (m - j) * ((Nat.choose m j : ℕ) : k)) • (A ^ j * B * A ^ (m - j + 1)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_assoc, pow_succ]
    rw [hL, hR]
    have hsplitL : (∑ j ∈ Finset.range (m + 1),
        ((-1 : k) ^ (m - j) * ((Nat.choose m j : ℕ) : k)) • (A ^ (j + 1) * B * A ^ (m - j))) =
        (∑ j ∈ Finset.range m,
          ((-1 : k) ^ (m - j) * ((Nat.choose m j : ℕ) : k)) • (A ^ (j + 1) * B * A ^ (m - j))) +
          (((-1 : k) ^ 0 * ((Nat.choose m m : ℕ) : k)) • (A ^ (m + 1) * B * A ^ 0)) := by
      rw [Finset.sum_range_succ, Nat.sub_self]
    have hsplitR : (∑ j ∈ Finset.range (m + 1),
        ((-1 : k) ^ (m - j) * ((Nat.choose m j : ℕ) : k)) • (A ^ j * B * A ^ (m - j + 1))) =
        (((-1 : k) ^ m * ((Nat.choose m 0 : ℕ) : k)) • (A ^ 0 * B * A ^ (m + 1))) +
        ∑ j ∈ Finset.range m,
          ((-1 : k) ^ (m - (j + 1)) * ((Nat.choose m (j + 1) : ℕ) : k)) •
            (A ^ (j + 1) * B * A ^ (m - (j + 1) + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, add_comm]
    have hsplitRHS : (∑ j ∈ Finset.range (m + 2),
        ((-1 : k) ^ (m + 1 - j) * ((Nat.choose (m + 1) j : ℕ) : k)) •
          (A ^ j * B * A ^ (m + 1 - j))) =
        (((-1 : k) ^ (m + 1) * ((Nat.choose (m + 1) 0 : ℕ) : k)) • (A ^ 0 * B * A ^ (m + 1))) +
        (∑ j ∈ Finset.range m,
          ((-1 : k) ^ (m - j) * ((Nat.choose (m + 1) (j + 1) : ℕ) : k)) •
            (A ^ (j + 1) * B * A ^ (m - j))) +
        (((-1 : k) ^ 0 * ((Nat.choose (m + 1) (m + 1) : ℕ) : k)) • (A ^ (m + 1) * B * A ^ 0)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, Nat.sub_zero, Nat.add_sub_add_right]
      abel
    rw [hsplitL, hsplitR, hsplitRHS]
    have hmid : (∑ j ∈ Finset.range m,
          ((-1 : k) ^ (m - j) * ((Nat.choose m j : ℕ) : k)) • (A ^ (j + 1) * B * A ^ (m - j))) -
        (∑ j ∈ Finset.range m,
          ((-1 : k) ^ (m - (j + 1)) * ((Nat.choose m (j + 1) : ℕ) : k)) •
            (A ^ (j + 1) * B * A ^ (m - (j + 1) + 1))) =
        ∑ j ∈ Finset.range m,
          ((-1 : k) ^ (m - j) * ((Nat.choose (m + 1) (j + 1) : ℕ) : k)) •
            (A ^ (j + 1) * B * A ^ (m - j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j < m := Finset.mem_range.mp hj
      have hexp1 : m - (j + 1) + 1 = m - j := by omega
      rw [hexp1, ← sub_smul]
      congr 1
      rw [Nat.choose_succ_succ, Nat.cast_add, mul_add]
      have hexp2 : (-1 : k) ^ (m - j) = -((-1 : k) ^ (m - (j + 1))) := by
        rw [← hexp1, pow_succ]; ring
      rw [hexp2]; ring
    have h0 : -(((-1 : k) ^ m * ((Nat.choose m 0 : ℕ) : k)) • (A ^ 0 * B * A ^ (m + 1))) =
        ((-1 : k) ^ (m + 1) * ((Nat.choose (m + 1) 0 : ℕ) : k)) • (A ^ 0 * B * A ^ (m + 1)) := by
      rw [← neg_smul]; congr 1; simp [pow_succ]
    have htop : (((-1 : k) ^ 0 * ((Nat.choose m m : ℕ) : k)) • (A ^ (m + 1) * B * A ^ 0)) =
        (((-1 : k) ^ 0 * ((Nat.choose (m + 1) (m + 1) : ℕ) : k)) • (A ^ (m + 1) * B * A ^ 0)) := by
      simp
    rw [← hmid, ← h0, ← htop]
    abel

private lemma ad_ad_pow_pred {M : Type*} [LieRing M] [LieAlgebra k M] (a b : M) :
    LieAlgebra.ad k M ((LieAlgebra.ad k M a ^ (p - 1)) b) =
      ∑ j ∈ Finset.range p,
        LieAlgebra.ad k M a ^ j * LieAlgebra.ad k M b * LieAlgebra.ad k M a ^ (p - 1 - j) := by
  have hp : p - 1 + 1 = p := Nat.sub_add_cancel (prime_pos (p := p))
  rw [ad_ad_pow (k := k) a b (p - 1), hp]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j ≤ p - 1 := by have := Finset.mem_range.mp hj; omega
  rw [choose_pred_sign (k := k) j hle, one_smul]

private lemma ad_pow_lie_leibniz {M : Type*} [LieRing M] [LieAlgebra k M] (X a b : M) (n : ℕ) :
    (LieAlgebra.ad k M X ^ n) ⁅a, b⁆ =
      ∑ r ∈ Finset.range (n + 1),
        ((Nat.choose n r : ℕ) : k) •
          ⁅(LieAlgebra.ad k M X ^ r) a, (LieAlgebra.ad k M X ^ (n - r)) b⁆ := by
  let A := LieAlgebra.ad k M X
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ad_pow_succ, ih, lie_sum]
    have hstep : (∑ r ∈ Finset.range (n + 1),
        ⁅X, ((Nat.choose n r : ℕ) : k) • ⁅(A ^ r) a, (A ^ (n - r)) b⁆⁆) =
        (∑ r ∈ Finset.range (n + 1),
          ((Nat.choose n r : ℕ) : k) • ⁅(A ^ (r + 1)) a, (A ^ (n - r)) b⁆) +
        (∑ r ∈ Finset.range (n + 1),
          ((Nat.choose n r : ℕ) : k) • ⁅(A ^ r) a, (A ^ (n - r + 1)) b⁆) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [lie_smul, leibniz_lie, ← ad_pow_succ, ← ad_pow_succ, smul_add]
    rw [hstep]
    rw [Finset.sum_range_succ (f := fun r => ((Nat.choose n r : ℕ) : k) • ⁅(A ^ (r + 1)) a, (A ^ (n - r)) b⁆),
      Finset.sum_range_succ' (f := fun r => ((Nat.choose n r : ℕ) : k) • ⁅(A ^ r) a, (A ^ (n - r + 1)) b⁆),
      Finset.sum_range_succ (f := fun r => ((Nat.choose (n + 1) r : ℕ) : k) • ⁅(A ^ r) a, (A ^ (n + 1 - r)) b⁆),
      Finset.sum_range_succ' (f := fun r => ((Nat.choose (n + 1) r : ℕ) : k) • ⁅(A ^ r) a, (A ^ (n + 1 - r)) b⁆)]
    simp only [Nat.sub_self, Nat.sub_zero, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one,
      one_smul, Nat.add_sub_add_right]
    have hmid : (∑ r ∈ Finset.range n, ((Nat.choose n r : ℕ) : k) • ⁅(A ^ (r + 1)) a, (A ^ (n - r)) b⁆) +
        (∑ r ∈ Finset.range n, ((Nat.choose n (r + 1) : ℕ) : k) • ⁅(A ^ (r + 1)) a, (A ^ (n - (r + 1) + 1)) b⁆) =
        ∑ r ∈ Finset.range n, ((Nat.choose (n + 1) (r + 1) : ℕ) : k) • ⁅(A ^ (r + 1)) a, (A ^ (n - r)) b⁆ := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : r < n := Finset.mem_range.mp hr
      have hexp : n - (r + 1) + 1 = n - r := by omega
      rw [hexp, ← add_smul, Nat.choose_succ_succ, Nat.cast_add]
    rw [← hmid]
    abel

private lemma sum_choose_hockey (r n : ℕ) :
    (∑ j ∈ Finset.Ico r n, Nat.choose j r) = Nat.choose n (r + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    by_cases hrm : r ≤ m
    · rw [Finset.sum_Ico_succ_top hrm, ih, Nat.choose_succ_succ, add_comm]
    · have h1 : Finset.Ico r (m + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [h1, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]

private lemma ad_sum_swap_eq {M : Type*} [LieRing M] [LieAlgebra k M] (X U x : M) :
    (∑ j ∈ Finset.range (p - 1),
      (LieAlgebra.ad k M X ^ j) ⁅x, (LieAlgebra.ad k M X ^ (p - 2 - j)) U⁆) =
    (∑ j ∈ Finset.range (p - 1),
      (LieAlgebra.ad k M X ^ j) ⁅U, (LieAlgebra.ad k M X ^ (p - 2 - j)) x⁆) := by
  let A := LieAlgebra.ad k M X
  have hexpand : ∀ (a b : M),
      (∑ j ∈ Finset.range (p - 1), (A ^ j) ⁅a, (A ^ (p - 2 - j)) b⁆) =
      ∑ r ∈ Finset.range (p - 1),
        ((Nat.choose (p - 1) (r + 1) : ℕ) : k) • ⁅(A ^ r) a, (A ^ (p - 2 - r)) b⁆ := by
    intro a b
    have h1 : (∑ j ∈ Finset.range (p - 1), (A ^ j) ⁅a, (A ^ (p - 2 - j)) b⁆) =
        ∑ j ∈ Finset.range (p - 1), ∑ r ∈ Finset.range (j + 1),
          ((Nat.choose j r : ℕ) : k) • ⁅(A ^ r) a, (A ^ (p - 2 - r)) b⁆ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < p - 1 := Finset.mem_range.mp hj
      rw [ad_pow_lie_leibniz (k := k)]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hexp : j - r + (p - 2 - j) = p - 2 - r := by omega
      rw [← Module.End.mul_apply, ← pow_add, hexp]
    rw [h1]
    have hswap : (∑ j ∈ Finset.range (p - 1), ∑ r ∈ Finset.range (j + 1),
          ((Nat.choose j r : ℕ) : k) • ⁅(A ^ r) a, (A ^ (p - 2 - r)) b⁆) =
        ∑ r ∈ Finset.range (p - 1), ∑ j ∈ Finset.Ico r (p - 1),
          ((Nat.choose j r : ℕ) : k) • ⁅(A ^ r) a, (A ^ (p - 2 - r)) b⁆ := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun s _ => ⟨s.2, s.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨j, r⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hs ⊢
        omega
      · rintro ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ h
        cases h; rfl
      · rintro ⟨r, j⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hs
        exact ⟨⟨j, r⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
      · intros; rfl
    rw [hswap]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_smul, ← Nat.cast_sum, sum_choose_hockey]
  rw [hexpand x U, hexpand U x]
  have hreindex : (∑ s ∈ Finset.range (p - 1),
        ((Nat.choose (p - 1) (s + 1) : ℕ) : k) • ⁅(A ^ s) U, (A ^ (p - 2 - s)) x⁆) =
      ∑ r ∈ Finset.range (p - 1),
        -(((Nat.choose (p - 1) r : ℕ) : k) • ⁅(A ^ r) x, (A ^ (p - 2 - r)) U⁆) := by
    refine Finset.sum_bij (fun s _ => p - 2 - s) ?_ ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_range] at hs ⊢; omega
    · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_range] at hs₁ hs₂; omega
    · intro r hr
      simp only [Finset.mem_range] at hr
      exact ⟨p - 2 - r, by simp only [Finset.mem_range]; omega, by omega⟩
    · intro s hs
      simp only [Finset.mem_range] at hs
      have hsym : Nat.choose (p - 1) (s + 1) = Nat.choose (p - 1) (p - 2 - s) := by
        have h1 : p - 1 - (p - 2 - s) = s + 1 := by omega
        rw [← h1, Nat.choose_symm (by omega)]
      have h2 : p - 2 - (p - 2 - s) = s := by omega
      rw [hsym, h2, ← lie_skew ((A ^ (p - 2 - s)) x) ((A ^ s) U), smul_neg, neg_neg]
  rw [hreindex, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hrlt : r < p - 1 := Finset.mem_range.mp hr
  rw [sub_neg_eq_add, ← add_smul, ← Nat.cast_add]
  have hpascal : Nat.choose (p - 1) (r + 1) + Nat.choose (p - 1) r = Nat.choose p (r + 1) := by
    have hp1 : (p - 1).succ = p := Nat.sub_add_cancel (prime_pos (p := p))
    rw [add_comm, ← Nat.choose_succ_succ, hp1]
  rw [hpascal, choose_prime_cast_zero (k := k) (by omega) (by omega), zero_smul]

/-! ### Formal power series Lie algebra `SeriesLie M` -/

private structure SeriesLie (M : Type*) where
  coeff : ℕ → M

private lemma SeriesLie.ext {M : Type*} {f g : SeriesLie M} (h : ∀ n, f.coeff n = g.coeff n) :
    f = g := by
  cases f; cases g; congr; funext n; exact h n

private instance {M : Type*} [AddCommGroup M] : AddCommGroup (SeriesLie M) :=
  letI : Zero (SeriesLie M) := ⟨⟨fun _ => 0⟩⟩
  letI : Add (SeriesLie M) := ⟨fun f g => ⟨fun n => f.coeff n + g.coeff n⟩⟩
  letI : Neg (SeriesLie M) := ⟨fun f => ⟨fun n => -f.coeff n⟩⟩
  letI : Sub (SeriesLie M) := ⟨fun f g => ⟨fun n => f.coeff n - g.coeff n⟩⟩
  letI : SMul ℕ (SeriesLie M) := ⟨fun m f => ⟨fun n => m • f.coeff n⟩⟩
  letI : SMul ℤ (SeriesLie M) := ⟨fun m f => ⟨fun n => m • f.coeff n⟩⟩
  Function.Injective.addCommGroup SeriesLie.coeff
    (fun _ _ h => SeriesLie.ext (congrFun h))
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private instance {M : Type*} [AddCommGroup M] [Module k M] : Module k (SeriesLie M) where
  smul c f := ⟨fun n => c • f.coeff n⟩
  one_smul _ := SeriesLie.ext fun _ => one_smul k _
  mul_smul c d _ := SeriesLie.ext fun _ => mul_smul c d _
  smul_zero c := SeriesLie.ext fun _ => smul_zero c
  smul_add c _ _ := SeriesLie.ext fun _ => smul_add c _ _
  add_smul c d _ := SeriesLie.ext fun _ => add_smul c d _
  zero_smul _ := SeriesLie.ext fun _ => zero_smul k _

private instance {M : Type*} [LieRing M] : Bracket (SeriesLie M) (SeriesLie M) where
  bracket f g := ⟨fun n => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅f.coeff q.1, g.coeff q.2⁆⟩

private instance {M : Type*} [LieRing M] : LieRing (SeriesLie M) where
  add_lie f g h := SeriesLie.ext fun n => by
    change (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅f.coeff q.1 + g.coeff q.1, h.coeff q.2⁆) =
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅f.coeff q.1, h.coeff q.2⁆) +
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅g.coeff q.1, h.coeff q.2⁆)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => add_lie _ _ _
  lie_add f g h := SeriesLie.ext fun n => by
    change (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅f.coeff q.1, g.coeff q.2 + h.coeff q.2⁆) =
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅f.coeff q.1, g.coeff q.2⁆) +
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅f.coeff q.1, h.coeff q.2⁆)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => lie_add _ _ _
  lie_self f := SeriesLie.ext fun n => by
    change (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅f.coeff q.1, f.coeff q.2⁆) = 0
    let S := Finset.HasAntidiagonal.antidiagonal n
    have hsplit : (∑ q ∈ S, ⁅f.coeff q.1, f.coeff q.2⁆) =
        (∑ q ∈ S.filter (fun q => q.1 < q.2), ⁅f.coeff q.1, f.coeff q.2⁆) +
        (∑ q ∈ S.filter (fun q => ¬ q.1 < q.2), ⁅f.coeff q.1, f.coeff q.2⁆) :=
      (Finset.sum_filter_add_sum_filter_not S (fun q => q.1 < q.2) _).symm
    have hsplit2 : (∑ q ∈ S.filter (fun q => ¬ q.1 < q.2), ⁅f.coeff q.1, f.coeff q.2⁆) =
        (∑ q ∈ S.filter (fun q => q.2 < q.1), ⁅f.coeff q.1, f.coeff q.2⁆) +
        (∑ q ∈ S.filter (fun q => q.1 = q.2), ⁅f.coeff q.1, f.coeff q.2⁆) := by
      have hpart : S.filter (fun q => ¬ q.1 < q.2) =
          S.filter (fun q => q.2 < q.1) ∪ S.filter (fun q => q.1 = q.2) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hq, hge⟩; rcases lt_or_eq_of_le (not_lt.mp hge) with h | h
          · exact Or.inl ⟨hq, h⟩
          · exact Or.inr ⟨hq, h.symm⟩
        · rintro (⟨hq, h⟩ | ⟨hq, h⟩) <;> exact ⟨hq, by omega⟩
      have hdisj : Disjoint (S.filter (fun q => q.2 < q.1)) (S.filter (fun q => q.1 = q.2)) :=
        Finset.disjoint_filter.mpr fun q _ h1 h2 => by omega
      rw [hpart, Finset.sum_union hdisj]
    have hdiag : (∑ q ∈ S.filter (fun q => q.1 = q.2), ⁅f.coeff q.1, f.coeff q.2⁆) = 0 :=
      Finset.sum_eq_zero fun q hq => by
        rw [(Finset.mem_filter.mp hq).2, lie_self]
    have hgt : (∑ q ∈ S.filter (fun q => q.2 < q.1), ⁅f.coeff q.1, f.coeff q.2⁆) =
        -(∑ q ∈ S.filter (fun q => q.1 < q.2), ⁅f.coeff q.1, f.coeff q.2⁆) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
        omega
      · intro q₁ _ q₂ _ h
        cases q₁; cases q₂; simp at h; exact Prod.ext h.2 h.1
      · intro q hq
        simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hq
        exact ⟨(q.2, q.1), by simp only [S, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]; omega, rfl⟩
      · intro q _; exact (lie_skew _ _).symm
    rw [hsplit, hsplit2, hdiag, add_zero, hgt, add_neg_cancel]
  leibniz_lie f g h := SeriesLie.ext fun n => by
    change (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        ⁅f.coeff q.1, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q.2, ⁅g.coeff r.1, h.coeff r.2⁆⁆) =
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        ⁅∑ r ∈ Finset.HasAntidiagonal.antidiagonal q.1, ⁅f.coeff r.1, g.coeff r.2⁆, h.coeff q.2⁆) +
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        ⁅g.coeff q.1, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q.2, ⁅f.coeff r.1, h.coeff r.2⁆⁆)
    let T := ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)) ×ˢ Finset.range (n + 1)).filter
      (fun t => t.1.1 + t.1.2 + t.2 = n)
    have hL : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        ⁅f.coeff q.1, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q.2, ⁅g.coeff r.1, h.coeff r.2⁆⁆) =
        ∑ t ∈ T, ⁅f.coeff t.1.1, ⁅g.coeff t.1.2, h.coeff t.2⁆⁆ := by
      simp_rw [lie_sum]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun s _ => ((s.1.1, s.2.1), s.2.2)) ?_ ?_ ?_ ?_
      · rintro ⟨⟨a, bc⟩, ⟨b, c⟩⟩ hs
        simp only [T, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range] at hs ⊢
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · rintro ⟨⟨a₁, bc₁⟩, ⟨b₁, c₁⟩⟩ hs₁ ⟨⟨a₂, bc₂⟩, ⟨b₂, c₂⟩⟩ hs₂ heq
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hs₁ hs₂
        simp only [Prod.mk.injEq] at heq
        have : bc₁ = bc₂ := by omega
        subst this; cases heq.1.1; cases heq.1.2; cases heq.2; rfl
      · rintro ⟨⟨a, b⟩, c⟩ ht
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        exact ⟨⟨(a, b + c), (b, c)⟩,
          by simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]; exact ⟨by omega, trivial⟩, rfl⟩
      · intros; rfl
    have hR1 : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        ⁅∑ r ∈ Finset.HasAntidiagonal.antidiagonal q.1, ⁅f.coeff r.1, g.coeff r.2⁆, h.coeff q.2⁆) =
        ∑ t ∈ T, ⁅⁅f.coeff t.1.1, g.coeff t.1.2⁆, h.coeff t.2⁆ := by
      simp_rw [sum_lie]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun s _ => ((s.2.1, s.2.2), s.1.2)) ?_ ?_ ?_ ?_
      · rintro ⟨⟨ab, c⟩, ⟨a, b⟩⟩ hs
        simp only [T, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range] at hs ⊢
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · rintro ⟨⟨ab₁, c₁⟩, ⟨a₁, b₁⟩⟩ hs₁ ⟨⟨ab₂, c₂⟩, ⟨a₂, b₂⟩⟩ hs₂ heq
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hs₁ hs₂
        simp only [Prod.mk.injEq] at heq
        have : ab₁ = ab₂ := by omega
        subst this; cases heq.1.1; cases heq.1.2; cases heq.2; rfl
      · rintro ⟨⟨a, b⟩, c⟩ ht
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        exact ⟨⟨(a + b, c), (a, b)⟩,
          by simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]; exact ⟨by omega, trivial⟩, rfl⟩
      · intros; rfl
    have hR2 : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
        ⁅g.coeff q.1, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal q.2, ⁅f.coeff r.1, h.coeff r.2⁆⁆) =
        ∑ t ∈ T, ⁅g.coeff t.1.2, ⁅f.coeff t.1.1, h.coeff t.2⁆⁆ := by
      simp_rw [lie_sum]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun s _ => ((s.2.1, s.1.1), s.2.2)) ?_ ?_ ?_ ?_
      · rintro ⟨⟨b, ac⟩, ⟨a, c⟩⟩ hs
        simp only [T, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter,
          Finset.mem_product, Finset.mem_range] at hs ⊢
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · rintro ⟨⟨b₁, ac₁⟩, ⟨a₁, c₁⟩⟩ hs₁ ⟨⟨b₂, ac₂⟩, ⟨a₂, c₂⟩⟩ hs₂ heq
        simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hs₁ hs₂
        simp only [Prod.mk.injEq] at heq
        have : ac₁ = ac₂ := by omega
        subst this; cases heq.1.1; cases heq.1.2; cases heq.2; rfl
      · rintro ⟨⟨a, b⟩, c⟩ ht
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        exact ⟨⟨(b, a + c), (a, c)⟩,
          by simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]; exact ⟨by omega, trivial⟩, rfl⟩
      · intros; rfl
    rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => leibniz_lie _ _ _

private instance {M : Type*} [LieRing M] [LieAlgebra k M] : LieAlgebra k (SeriesLie M) where
  lie_smul c f g := SeriesLie.ext fun n => by
    change (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅f.coeff q.1, c • g.coeff q.2⁆) =
      c • ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅f.coeff q.1, g.coeff q.2⁆
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => lie_smul c _ _

private def SeriesLie.deriv {M : Type*} [LieRing M] [LieAlgebra k M] (f : SeriesLie M) :
    SeriesLie M :=
  ⟨fun n => ((n + 1 : ℕ) : k) • f.coeff (n + 1)⟩

private lemma SeriesLie.deriv_lie {M : Type*} [LieRing M] [LieAlgebra k M]
    (f g : SeriesLie M) :
    SeriesLie.deriv (k := k) ⁅f, g⁆ =
      ⁅SeriesLie.deriv (k := k) f, g⁆ + ⁅f, SeriesLie.deriv (k := k) g⁆ := by
  apply SeriesLie.ext
  intro n
  change ((n + 1 : ℕ) : k) • (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), ⁅f.coeff q.1, g.coeff q.2⁆) =
    (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅((q.1 + 1 : ℕ) : k) • f.coeff (q.1 + 1), g.coeff q.2⁆) +
    (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅f.coeff q.1, ((q.2 + 1 : ℕ) : k) • g.coeff (q.2 + 1)⁆)
  rw [Finset.smul_sum]
  have h1 : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), ((n + 1 : ℕ) : k) • ⁅f.coeff q.1, g.coeff q.2⁆) =
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), ((q.1 : ℕ) : k) • ⁅f.coeff q.1, g.coeff q.2⁆) +
      (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), ((q.2 : ℕ) : k) • ⁅f.coeff q.1, g.coeff q.2⁆) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← add_smul, ← Nat.cast_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hq]
  have hA : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), ((q.1 : ℕ) : k) • ⁅f.coeff q.1, g.coeff q.2⁆) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅((q.1 + 1 : ℕ) : k) • f.coeff (q.1 + 1), g.coeff q.2⁆ := by
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun q _ => (smul_lie ((q.1 + 1 : ℕ) : k) _ _).symm
  have hB : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), ((q.2 : ℕ) : k) • ⁅f.coeff q.1, g.coeff q.2⁆) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, ⁅f.coeff q.1, ((q.2 + 1 : ℕ) : k) • g.coeff (q.2 + 1)⁆ := by
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, zero_smul, zero_add]
    refine Finset.sum_congr rfl fun (q : ℕ × ℕ) _ => (lie_smul ((q.2 + 1 : ℕ) : k) _ _).symm
  rw [h1, hA, hB]

private lemma SeriesLie.deriv_ad_pow {M : Type*} [LieRing M] [LieAlgebra k M]
    (X U : SeriesLie M) (n : ℕ) :
    SeriesLie.deriv (k := k) ((LieAlgebra.ad k (SeriesLie M) X ^ n) U) =
      (LieAlgebra.ad k (SeriesLie M) X ^ n) (SeriesLie.deriv (k := k) U) +
      ∑ j ∈ Finset.range n,
        (LieAlgebra.ad k (SeriesLie M) X ^ j)
          ⁅SeriesLie.deriv (k := k) X, (LieAlgebra.ad k (SeriesLie M) X ^ (n - 1 - j)) U⁆ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ad_pow_succ, SeriesLie.deriv_lie, ih, lie_add, ad_pow_succ, lie_sum]
    have hsum : (∑ j ∈ Finset.range n,
        ⁅X, (LieAlgebra.ad k (SeriesLie M) X ^ j)
          ⁅SeriesLie.deriv (k := k) X, (LieAlgebra.ad k (SeriesLie M) X ^ (n - 1 - j)) U⁆⁆) =
        ∑ j ∈ Finset.range n,
          (LieAlgebra.ad k (SeriesLie M) X ^ (j + 1))
            ⁅SeriesLie.deriv (k := k) X, (LieAlgebra.ad k (SeriesLie M) X ^ (n - (j + 1))) U⁆ := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : n - 1 - j = n - (j + 1) := by omega
      rw [← ad_pow_succ, hexp]
    rw [hsum, Finset.sum_range_succ' (n := n)]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, Module.End.one_apply]
    abel

private def SeriesLie.const {M : Type*} [Zero M] (x : M) : SeriesLie M :=
  ⟨fun n => if n = 0 then x else 0⟩

private def SeriesLie.lin {M : Type*} [Zero M] (y x : M) : SeriesLie M :=
  ⟨fun n => if n = 0 then y else if n = 1 then x else 0⟩

private lemma SeriesLie.deriv_lin {M : Type*} [LieRing M] [LieAlgebra k M] (y x : M) :
    SeriesLie.deriv (k := k) (SeriesLie.lin y x) = SeriesLie.const x := by
  apply SeriesLie.ext
  intro n
  cases n with
  | zero => simp [SeriesLie.deriv, SeriesLie.lin, SeriesLie.const]
  | succ n => simp [SeriesLie.deriv, SeriesLie.lin, SeriesLie.const]

private lemma SeriesLie.lie_lin_coeff {M : Type*} [LieRing M] (y x : M) (f : SeriesLie M) :
    (⁅SeriesLie.lin y x, f⁆.coeff 0 = ⁅y, f.coeff 0⁆) ∧
    (∀ r, ⁅SeriesLie.lin y x, f⁆.coeff (r + 1) = ⁅x, f.coeff r⁆ + ⁅y, f.coeff (r + 1)⁆) := by
  constructor
  · change (∑ q ∈ Finset.HasAntidiagonal.antidiagonal 0, ⁅(SeriesLie.lin y x).coeff q.1, f.coeff q.2⁆) = _
    simp [SeriesLie.lin]
  · intro r
    change (∑ q ∈ Finset.HasAntidiagonal.antidiagonal (r + 1), ⁅(SeriesLie.lin y x).coeff q.1, f.coeff q.2⁆) = _
    rw [Finset.Nat.sum_antidiagonal_succ]
    cases r with
    | zero => simp [SeriesLie.lin, add_comm]
    | succ r =>
      rw [Finset.Nat.sum_antidiagonal_succ]
      have hrest : (∑ q ∈ Finset.HasAntidiagonal.antidiagonal r,
          ⁅(SeriesLie.lin y x).coeff (q.1 + 1 + 1), f.coeff q.2⁆) = 0 :=
        Finset.sum_eq_zero fun q _ => by simp [SeriesLie.lin]
      rw [hrest, add_zero]
      simp [SeriesLie.lin, add_comm]

private lemma SeriesLie.ad_pow_lin_const {M : Type*} [LieRing M] [LieAlgebra k M]
    (x y : M) (n r : ℕ) :
    ((LieAlgebra.ad k (SeriesLie M) (SeriesLie.lin y x) ^ n) (SeriesLie.const x)).coeff r =
      adPoly x y n r := by
  induction n generalizing r with
  | zero =>
    cases r <;> simp [SeriesLie.const, adPoly]
  | succ n ih =>
    rw [ad_pow_succ]
    cases r with
    | zero =>
      rw [(SeriesLie.lie_lin_coeff y x _).1, ih 0]; rfl
    | succ r =>
      rw [(SeriesLie.lie_lin_coeff y x _).2 r, ih r, ih (r + 1)]; rfl

private lemma SeriesLie.ad_pow_lin_lin_props {M : Type*} [LieRing M] [LieAlgebra k M]
    (x y u v : M) (n : ℕ) :
    (((LieAlgebra.ad k (SeriesLie M) (SeriesLie.lin y x) ^ n) (SeriesLie.lin v u)).coeff 0 =
      (LieAlgebra.ad k M y ^ n) v) ∧
    (((LieAlgebra.ad k (SeriesLie M) (SeriesLie.lin y x) ^ n) (SeriesLie.lin v u)).coeff (n + 1) =
      (LieAlgebra.ad k M x ^ n) u) ∧
    (∀ r > n + 1,
      ((LieAlgebra.ad k (SeriesLie M) (SeriesLie.lin y x) ^ n) (SeriesLie.lin v u)).coeff r = 0) ∧
    (∑ r ∈ Finset.range (n + 2),
      ((LieAlgebra.ad k (SeriesLie M) (SeriesLie.lin y x) ^ n) (SeriesLie.lin v u)).coeff r) =
      (LieAlgebra.ad k M (x + y) ^ n) (u + v) := by
  induction n with
  | zero =>
    refine ⟨by simp [SeriesLie.lin], by simp [SeriesLie.lin], fun r hr => ?_, ?_⟩
    · simp only [pow_zero, Module.End.one_apply, SeriesLie.lin]
      split_ifs
      · omega
      · omega
      · rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp [SeriesLie.lin, add_comm]
  | succ n ih =>
    rcases ih with ⟨h0, htop, hvan, heval⟩
    set F := (LieAlgebra.ad k (SeriesLie M) (SeriesLie.lin y x) ^ n) (SeriesLie.lin v u)
    have hstep : (LieAlgebra.ad k (SeriesLie M) (SeriesLie.lin y x) ^ (n + 1)) (SeriesLie.lin v u) =
        ⁅SeriesLie.lin y x, F⁆ := ad_pow_succ (k := k) _ _ n
    rw [hstep]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(SeriesLie.lie_lin_coeff y x F).1, h0, ad_pow_succ]
    · rw [(SeriesLie.lie_lin_coeff y x F).2 (n + 1), htop, hvan (n + 2) (by omega),
        lie_zero, add_zero, ad_pow_succ]
    · intro r hr
      cases r with
      | zero => omega
      | succ r =>
        rw [(SeriesLie.lie_lin_coeff y x F).2 r, hvan r (by omega), hvan (r + 1) (by omega),
          lie_zero, lie_zero, add_zero]
    · rw [Finset.sum_range_succ']
      simp_rw [(SeriesLie.lie_lin_coeff y x F).2, (SeriesLie.lie_lin_coeff y x F).1]
      rw [Finset.sum_add_distrib]
      have hX : (∑ r ∈ Finset.range (n + 2), ⁅x, F.coeff r⁆) = ⁅x, ∑ r ∈ Finset.range (n + 2), F.coeff r⁆ :=
        (lie_sum _ _ _).symm
      have hY : (∑ r ∈ Finset.range (n + 2), ⁅y, F.coeff (r + 1)⁆) + ⁅y, F.coeff 0⁆ =
          ⁅y, ∑ r ∈ Finset.range (n + 2), F.coeff r⁆ := by
        have hdrop : (∑ r ∈ Finset.range (n + 2), ⁅y, F.coeff (r + 1)⁆) =
            ∑ r ∈ Finset.range (n + 1), ⁅y, F.coeff (r + 1)⁆ := by
          rw [Finset.sum_range_succ, hvan (n + 2) (by omega), lie_zero, add_zero]
        rw [hdrop, ← Finset.sum_range_succ' (fun r => ⁅y, F.coeff r⁆), ← lie_sum]
      rw [add_assoc, hX, hY, ← add_lie, heval, ad_pow_succ]

/-! ### Dual-numbers restricted Lie algebra `DualLie M` -/

private structure DualLie (M : Type*) where
  fst : M
  snd : M

private lemma DualLie.ext {M : Type*} {a b : DualLie M}
    (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

private instance {M : Type*} [AddCommGroup M] : AddCommGroup (DualLie M) :=
  letI : Zero (DualLie M) := ⟨⟨0, 0⟩⟩
  letI : Add (DualLie M) := ⟨fun a b => ⟨a.fst + b.fst, a.snd + b.snd⟩⟩
  letI : Neg (DualLie M) := ⟨fun a => ⟨-a.fst, -a.snd⟩⟩
  letI : Sub (DualLie M) := ⟨fun a b => ⟨a.fst - b.fst, a.snd - b.snd⟩⟩
  letI : SMul ℕ (DualLie M) := ⟨fun m a => ⟨m • a.fst, m • a.snd⟩⟩
  letI : SMul ℤ (DualLie M) := ⟨fun m a => ⟨m • a.fst, m • a.snd⟩⟩
  Function.Injective.addCommGroup (fun a : DualLie M => (a.fst, a.snd))
    (fun _ _ h => DualLie.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private instance {M : Type*} [AddCommGroup M] [Module k M] : Module k (DualLie M) where
  smul c a := ⟨c • a.fst, c • a.snd⟩
  one_smul a := DualLie.ext (one_smul k _) (one_smul k _)
  mul_smul c d a := DualLie.ext (mul_smul c d _) (mul_smul c d _)
  smul_zero c := DualLie.ext (smul_zero c) (smul_zero c)
  smul_add c a b := DualLie.ext (smul_add c _ _) (smul_add c _ _)
  add_smul c d a := DualLie.ext (add_smul c d _) (add_smul c d _)
  zero_smul a := DualLie.ext (zero_smul k _) (zero_smul k _)

private instance {M : Type*} [LieRing M] : Bracket (DualLie M) (DualLie M) where
  bracket a b := ⟨⁅a.fst, b.fst⁆, ⁅a.fst, b.snd⁆ + ⁅a.snd, b.fst⁆⟩

private instance {M : Type*} [LieRing M] : LieRing (DualLie M) where
  add_lie a b c := DualLie.ext (add_lie _ _ _) (by
    change ⁅a.fst + b.fst, c.snd⁆ + ⁅a.snd + b.snd, c.fst⁆ =
      (⁅a.fst, c.snd⁆ + ⁅a.snd, c.fst⁆) + (⁅b.fst, c.snd⁆ + ⁅b.snd, c.fst⁆)
    rw [add_lie, add_lie]; abel)
  lie_add a b c := DualLie.ext (lie_add _ _ _) (by
    change ⁅a.fst, b.snd + c.snd⁆ + ⁅a.snd, b.fst + c.fst⁆ =
      (⁅a.fst, b.snd⁆ + ⁅a.snd, b.fst⁆) + (⁅a.fst, c.snd⁆ + ⁅a.snd, c.fst⁆)
    rw [lie_add, lie_add]; abel)
  lie_self a := DualLie.ext (lie_self _) (by
    change ⁅a.fst, a.snd⁆ + ⁅a.snd, a.fst⁆ = 0
    rw [← lie_skew a.fst a.snd, neg_add_cancel])
  leibniz_lie a b c := DualLie.ext (leibniz_lie _ _ _) (by
    change ⁅a.fst, ⁅b.fst, c.snd⁆ + ⁅b.snd, c.fst⁆⁆ + ⁅a.snd, ⁅b.fst, c.fst⁆⁆ =
      (⁅⁅a.fst, b.fst⁆, c.snd⁆ + ⁅⁅a.fst, b.snd⁆ + ⁅a.snd, b.fst⁆, c.fst⁆) +
      (⁅b.fst, ⁅a.fst, c.snd⁆ + ⁅a.snd, c.fst⁆⁆ + ⁅b.snd, ⁅a.fst, c.fst⁆⁆)
    rw [lie_add, add_lie, lie_add,
      leibniz_lie a.fst b.fst c.snd, leibniz_lie a.fst b.snd c.fst, leibniz_lie a.snd b.fst c.fst]
    abel)

private instance {M : Type*} [LieRing M] [LieAlgebra k M] : LieAlgebra k (DualLie M) where
  lie_smul c a b := DualLie.ext (lie_smul _ _ _) (by
    change ⁅a.fst, c • b.snd⁆ + ⁅a.snd, c • b.fst⁆ = c • (⁅a.fst, b.snd⁆ + ⁅a.snd, b.fst⁆)
    rw [lie_smul, lie_smul, smul_add])

private lemma dualAdPow {M : Type*} [LieRing M] [LieAlgebra k M]
    (a b : DualLie M) (n : ℕ) :
    ((LieAlgebra.ad k (DualLie M) a ^ n) b).fst = (LieAlgebra.ad k M a.fst ^ n) b.fst ∧
    ((LieAlgebra.ad k (DualLie M) a ^ n) b).snd =
      (LieAlgebra.ad k M a.fst ^ n) b.snd +
        ∑ j ∈ Finset.range n,
          (LieAlgebra.ad k M a.fst ^ j) ⁅a.snd, (LieAlgebra.ad k M a.fst ^ (n - 1 - j)) b.fst⁆ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ad_pow_succ]
    refine ⟨?_, ?_⟩
    · change ⁅a.fst, ((LieAlgebra.ad k (DualLie M) a ^ n) b).fst⁆ = _
      rw [ih.1, ← ad_pow_succ]
    · change ⁅a.fst, ((LieAlgebra.ad k (DualLie M) a ^ n) b).snd⁆ +
          ⁅a.snd, ((LieAlgebra.ad k (DualLie M) a ^ n) b).fst⁆ = _
      rw [ih.2, ih.1, lie_add, lie_sum, ← ad_pow_succ]
      have hsum : (∑ j ∈ Finset.range n,
          ⁅a.fst, (LieAlgebra.ad k M a.fst ^ j)
            ⁅a.snd, (LieAlgebra.ad k M a.fst ^ (n - 1 - j)) b.fst⁆⁆) =
          ∑ j ∈ Finset.range n,
            (LieAlgebra.ad k M a.fst ^ (j + 1))
              ⁅a.snd, (LieAlgebra.ad k M a.fst ^ (n - (j + 1))) b.fst⁆ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hexp : n - 1 - j = n - (j + 1) := by omega
        rw [← ad_pow_succ, hexp]
      rw [hsum, Finset.sum_range_succ' (n := n)]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, Module.End.one_apply]
      abel

private lemma adPoly_dual_fst {M : Type*} [LieRing M] (a b : DualLie M) (n r : ℕ) :
    (adPoly a b n r).fst = adPoly a.fst b.fst n r := by
  induction n generalizing r with
  | zero => cases r <;> rfl
  | succ n ih =>
    cases r with
    | zero => change ⁅b.fst, (adPoly a b n 0).fst⁆ = _; rw [ih 0]; rfl
    | succ r =>
      change ⁅a.fst, (adPoly a b n r).fst⁆ + ⁅b.fst, (adPoly a b n (r + 1)).fst⁆ = _
      rw [ih r, ih (r + 1)]; rfl

private lemma adPoly_dual_snd {M : Type*} [LieRing M] [LieAlgebra k M]
    (a b : DualLie M) (n r : ℕ) :
    (adPoly a b n r).snd =
      ((LieAlgebra.ad k (SeriesLie M) (SeriesLie.lin b.fst a.fst) ^ n) (SeriesLie.const a.snd) +
        ∑ j ∈ Finset.range n,
          (LieAlgebra.ad k (SeriesLie M) (SeriesLie.lin b.fst a.fst) ^ j)
            ⁅SeriesLie.lin b.snd a.snd,
              (LieAlgebra.ad k (SeriesLie M) (SeriesLie.lin b.fst a.fst) ^ (n - 1 - j))
                (SeriesLie.const a.fst)⁆).coeff r := by
  have h1 := SeriesLie.ad_pow_lin_const (k := k) a b n r
  rw [← h1]
  -- Identify `SeriesLie (DualLie M)` with `DualLie (SeriesLie M)` via coeff projection
  have hfst_sum : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → DualLie M),
      (∑ i ∈ s, g i).fst = ∑ i ∈ s, (g i).fst := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact congrArg (_ + ·) ih
  have hsnd_sum : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → DualLie M),
      (∑ i ∈ s, g i).snd = ∑ i ∈ s, (g i).snd := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact congrArg (_ + ·) ih
  let toDual : SeriesLie (DualLie M) →ₗ⁅k⁆ DualLie (SeriesLie M) :=
    { toFun := fun f => ⟨⟨fun m => (f.coeff m).fst⟩, ⟨fun m => (f.coeff m).snd⟩⟩
      map_add' := fun f g => DualLie.ext (SeriesLie.ext fun _ => rfl) (SeriesLie.ext fun _ => rfl)
      map_smul' := fun c f => DualLie.ext (SeriesLie.ext fun _ => rfl) (SeriesLie.ext fun _ => rfl)
      map_lie' := fun {f g} => DualLie.ext
        (SeriesLie.ext fun m => by
          exact hfst_sum (Finset.HasAntidiagonal.antidiagonal m)
            (fun q => ⁅f.coeff q.1, g.coeff q.2⁆))
        (SeriesLie.ext fun m => by
          have h1 := hsnd_sum (Finset.HasAntidiagonal.antidiagonal m)
            (fun q => ⁅f.coeff q.1, g.coeff q.2⁆)
          change (∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, ⁅f.coeff q.1, g.coeff q.2⁆).snd =
            (∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, ⁅(f.coeff q.1).fst, (g.coeff q.2).snd⁆) +
            (∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, ⁅(f.coeff q.1).snd, (g.coeff q.2).fst⁆)
          rw [h1, ← Finset.sum_add_distrib]; rfl) }
  have hmap : ∀ m (X Y : SeriesLie (DualLie M)),
      toDual ((LieAlgebra.ad k (SeriesLie (DualLie M)) X ^ m) Y) =
        (LieAlgebra.ad k (DualLie (SeriesLie M)) (toDual X) ^ m) (toDual Y) := by
    intro m X Y
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [ad_pow_succ, ad_pow_succ, LieHom.map_lie, ih]
  have hlin : toDual (SeriesLie.lin b a) =
      ⟨SeriesLie.lin b.fst a.fst, SeriesLie.lin b.snd a.snd⟩ := by
    apply DualLie.ext <;> apply SeriesLie.ext <;> intro m <;>
      cases m with
      | zero => rfl
      | succ m => cases m <;> rfl
  have hconst : toDual (SeriesLie.const a) =
      ⟨SeriesLie.const a.fst, SeriesLie.const a.snd⟩ := by
    apply DualLie.ext <;> apply SeriesLie.ext <;> intro m <;> cases m <;> rfl
  have hres := congrArg (fun z : DualLie (SeriesLie M) => z.snd.coeff r)
    (hmap n (SeriesLie.lin b a) (SeriesLie.const a))
  change (((LieAlgebra.ad k (SeriesLie (DualLie M)) (SeriesLie.lin b a) ^ n)
      (SeriesLie.const a)).coeff r).snd = _ at hres
  rw [hres, hlin, hconst, (dualAdPow (k := k) _ _ n).2]

private def dualRestricted {M : Type} [LieRing M] [LieAlgebra k M]
    (RM : RestrictedLieStructure k p M) : RestrictedLieStructure k p (DualLie M) where
  pmap a := ⟨RM.pmap a.fst, (LieAlgebra.ad k M a.fst ^ (p - 1)) a.snd⟩
  pmap_smul c a := by
    apply DualLie.ext
    · exact RM.pmap_smul c a.fst
    · change (LieAlgebra.ad k M (c • a.fst) ^ (p - 1)) (c • a.snd) =
        c ^ p • (LieAlgebra.ad k M a.fst ^ (p - 1)) a.snd
      rw [map_smul, ad_pow_smul, smul_smul, ← pow_succ']
      have hp : p - 1 + 1 = p := Nat.sub_add_cancel (prime_pos (p := p))
      rw [hp]
  ad_pmap a b := by
    apply DualLie.ext
    · change ⁅RM.pmap a.fst, b.fst⁆ = ((LieAlgebra.ad k (DualLie M) a ^ p) b).fst
      rw [(dualAdPow (k := k) a b p).1, RM.ad_pmap]
    · change ⁅RM.pmap a.fst, b.snd⁆ + ⁅(LieAlgebra.ad k M a.fst ^ (p - 1)) a.snd, b.fst⁆ =
        ((LieAlgebra.ad k (DualLie M) a ^ p) b).snd
      rw [(dualAdPow (k := k) a b p).2, RM.ad_pmap]
      congr 1
      have had := congrArg (fun f : Module.End k M => f b.fst) (ad_ad_pow_pred (k := k) a.fst a.snd)
      simpa only [LieAlgebra.ad_apply, LinearMap.sum_apply, Module.End.mul_apply] using had
  pmap_add a b := by
    apply DualLie.ext
    · change RM.pmap (a.fst + b.fst) = RM.pmap a.fst + RM.pmap b.fst +
        (∑ i ∈ Finset.Ico 1 p, (i : k)⁻¹ • adPoly a b (p - 1) (i - 1)).fst
      have hfst : ∀ (s : Finset ℕ) (f : ℕ → DualLie M),
          (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact congrArg (_ + ·) ih
      rw [hfst, RM.pmap_add]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = (i : k)⁻¹ • (adPoly a b (p - 1) (i - 1)).fst
      rw [adPoly_dual_fst]
    · change (LieAlgebra.ad k M (a.fst + b.fst) ^ (p - 1)) (a.snd + b.snd) =
        (LieAlgebra.ad k M a.fst ^ (p - 1)) a.snd + (LieAlgebra.ad k M b.fst ^ (p - 1)) b.snd +
        (∑ i ∈ Finset.Ico 1 p, (i : k)⁻¹ • adPoly a b (p - 1) (i - 1)).snd
      have hsnd : ∀ (s : Finset ℕ) (f : ℕ → DualLie M),
          (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
        intro s f
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx]; exact congrArg (_ + ·) ih
      rw [hsnd]
      let X := SeriesLie.lin b.fst a.fst
      let U := SeriesLie.lin b.snd a.snd
      let G := (LieAlgebra.ad k (SeriesLie M) X ^ (p - 1)) U
      have hprops := SeriesLie.ad_pow_lin_lin_props (k := k) a.fst b.fst a.snd b.snd (p - 1)
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (prime_pos (p := p))
      have hp2 : p - 1 + 2 = p + 1 := by omega
      have hderiv : SeriesLie.deriv (k := k) G =
          (LieAlgebra.ad k (SeriesLie M) X ^ (p - 1)) (SeriesLie.const a.snd) +
          ∑ j ∈ Finset.range (p - 1),
            (LieAlgebra.ad k (SeriesLie M) X ^ j)
              ⁅U, (LieAlgebra.ad k (SeriesLie M) X ^ (p - 2 - j)) (SeriesLie.const a.fst)⁆ := by
        dsimp only [G]
        rw [SeriesLie.deriv_ad_pow, SeriesLie.deriv_lin, SeriesLie.deriv_lin]
        congr 1
        have hsub : p - 1 - 1 = p - 2 := rfl
        simp_rw [hsub]
        exact ad_sum_swap_eq (k := k) X U (SeriesLie.const a.fst)
      have hcoeff : ∀ i ∈ Finset.Ico 1 p,
          (i : k)⁻¹ • (adPoly a b (p - 1) (i - 1)).snd = G.coeff i := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hip : i < p := (Finset.mem_Ico.mp hi).2
        have hne : (i : k) ≠ 0 := by
          intro h0
          have hdvd := (CharP.cast_eq_zero_iff k p i).mp h0
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        have h1 := adPoly_dual_snd (k := k) a b (p - 1) (i - 1)
        have h2 := congrArg (fun f : SeriesLie M => f.coeff (i - 1)) hderiv
        have h3 : (SeriesLie.deriv (k := k) G).coeff (i - 1) = (i : k) • G.coeff i := by
          dsimp only [SeriesLie.deriv]
          have : i - 1 + 1 = i := Nat.sub_add_cancel hi1
          rw [this]
        have hsub : p - 1 - 1 = p - 2 := rfl
        rw [h1]
        change (i : k)⁻¹ • _ = G.coeff i
        have hEq : ((LieAlgebra.ad k (SeriesLie M) X ^ (p - 1)) (SeriesLie.const a.snd) +
            ∑ j ∈ Finset.range (p - 1),
              (LieAlgebra.ad k (SeriesLie M) X ^ j)
                ⁅U, (LieAlgebra.ad k (SeriesLie M) X ^ (p - 1 - 1 - j)) (SeriesLie.const a.fst)⁆).coeff
              (i - 1) = (i : k) • G.coeff i := by
          simpa only [hsub, h3] using h2.symm
        rw [hEq, inv_smul_smul₀ hne]
      have hsum_Ico : (∑ i ∈ Finset.Ico 1 p,
            ((i : k)⁻¹ • adPoly a b (p - 1) (i - 1)).snd) =
          ∑ i ∈ Finset.Ico 1 p, G.coeff i :=
        Finset.sum_congr rfl fun i hi => hcoeff i hi
      rw [hsum_Ico]
      have hsum_all : (∑ r ∈ Finset.range (p + 1), G.coeff r) =
          G.coeff 0 + G.coeff p + ∑ i ∈ Finset.Ico 1 p, G.coeff i := by
        rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ (prime_pos (p := p))]
        abel
      have hev : (∑ r ∈ Finset.range (p + 1), G.coeff r) =
          (LieAlgebra.ad k M (a.fst + b.fst) ^ (p - 1)) (a.snd + b.snd) := by
        simpa only [hp2] using hprops.2.2.2
      have h0 : G.coeff 0 = (LieAlgebra.ad k M b.fst ^ (p - 1)) b.snd := hprops.1
      have hp_c : G.coeff p = (LieAlgebra.ad k M a.fst ^ (p - 1)) a.snd := by
        simpa only [hp1] using hprops.2.1
      rw [← hev, hsum_all, h0, hp_c]
      abel

/-! ### Pullback restricted central extension `E` -/

private structure PullbackExt {Lhat L : Type} [LieRing Lhat] [LieAlgebra k Lhat]
    [LieRing L] [LieAlgebra k L]
    {RLhat : RestrictedLieStructure k p Lhat} {RL : RestrictedLieStructure k p L}
    (π : RestrictedLieHom RLhat RL) (D : LieDerivation k L L) where
  val : DualLie Lhat
  compat : π.toLieHom val.snd = D (π.toLieHom val.fst)

private lemma PullbackExt.ext {Lhat L : Type} [LieRing Lhat] [LieAlgebra k Lhat]
    [LieRing L] [LieAlgebra k L]
    {RLhat : RestrictedLieStructure k p Lhat} {RL : RestrictedLieStructure k p L}
    {π : RestrictedLieHom RLhat RL} {D : LieDerivation k L L}
    {x y : PullbackExt π D} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private lemma ad_pow_map_lieHom {M₁ M₂ : Type*} [LieRing M₁] [LieAlgebra k M₁]
    [LieRing M₂] [LieAlgebra k M₂] (f : M₁ →ₗ⁅k⁆ M₂) (a b : M₁) (n : ℕ) :
    f ((LieAlgebra.ad k M₁ a ^ n) b) = (LieAlgebra.ad k M₂ (f a) ^ n) (f b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ad_pow_succ, ad_pow_succ, LieHom.map_lie, ih]

private lemma restrictedLieHom_ext {M₁ M₂ : Type}
    [LieRing M₁] [LieAlgebra k M₁] [LieRing M₂] [LieAlgebra k M₂]
    {R₁ : RestrictedLieStructure k p M₁} {R₂ : RestrictedLieStructure k p M₂}
    {f g : RestrictedLieHom R₁ R₂} (h : ∀ a, f.toLieHom a = g.toLieHom a) : f = g := by
  cases f; cases g; congr; exact DFunLike.ext _ _ h

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_283340.main := by
  intro k p _ _ _ Lhat L _ _ _ _ RLhat RL π hUniv D hD
  let RD := dualRestricted (k := k) (p := p) RLhat
  letI : Zero (PullbackExt π D) :=
    ⟨⟨0, by change π.toLieHom 0 = D (π.toLieHom 0); simp⟩⟩
  letI : Add (PullbackExt π D) :=
    ⟨fun x y => ⟨x.val + y.val, by
      change π.toLieHom (x.val.snd + y.val.snd) = D (π.toLieHom (x.val.fst + y.val.fst))
      rw [map_add, map_add, map_add, x.compat, y.compat]⟩⟩
  letI : Neg (PullbackExt π D) :=
    ⟨fun x => ⟨-x.val, by
      change π.toLieHom (-x.val.snd) = D (π.toLieHom (-x.val.fst))
      rw [map_neg, map_neg, map_neg, x.compat]⟩⟩
  letI : Sub (PullbackExt π D) :=
    ⟨fun x y => ⟨x.val - y.val, by
      change π.toLieHom (x.val.snd - y.val.snd) = D (π.toLieHom (x.val.fst - y.val.fst))
      rw [map_sub, map_sub, map_sub, x.compat, y.compat]⟩⟩
  letI : SMul ℕ (PullbackExt π D) :=
    ⟨fun m x => ⟨m • x.val, by
      change π.toLieHom (m • x.val.snd) = D (π.toLieHom (m • x.val.fst))
      rw [map_nsmul, map_nsmul, map_nsmul, x.compat]⟩⟩
  letI : SMul ℤ (PullbackExt π D) :=
    ⟨fun m x => ⟨m • x.val, by
      change π.toLieHom (m • x.val.snd) = D (π.toLieHom (m • x.val.fst))
      rw [map_zsmul, map_zsmul, map_zsmul, x.compat]⟩⟩
  letI : AddCommGroup (PullbackExt π D) :=
    Function.Injective.addCommGroup PullbackExt.val (fun _ _ h => PullbackExt.ext h)
      rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  letI : Module k (PullbackExt π D) :=
    { smul := fun c x => ⟨c • x.val, by
        change π.toLieHom (c • x.val.snd) = D (π.toLieHom (c • x.val.fst))
        rw [map_smul, map_smul, map_smul, x.compat]⟩
      one_smul := fun a => PullbackExt.ext (one_smul k _)
      mul_smul := fun c d a => PullbackExt.ext (mul_smul c d _)
      smul_zero := fun c => PullbackExt.ext (smul_zero c)
      smul_add := fun c a b => PullbackExt.ext (smul_add c _ _)
      add_smul := fun c d a => PullbackExt.ext (add_smul c d _)
      zero_smul := fun a => PullbackExt.ext (zero_smul k _) }
  letI : Bracket (PullbackExt π D) (PullbackExt π D) :=
    { bracket := fun x y => ⟨⁅x.val, y.val⁆, by
        change π.toLieHom (⁅x.val.fst, y.val.snd⁆ + ⁅x.val.snd, y.val.fst⁆) =
          D (π.toLieHom ⁅x.val.fst, y.val.fst⁆)
        have hDl : D ⁅π.toLieHom x.val.fst, π.toLieHom y.val.fst⁆ =
            ⁅π.toLieHom x.val.fst, D (π.toLieHom y.val.fst)⁆ -
            ⁅π.toLieHom y.val.fst, D (π.toLieHom x.val.fst)⁆ :=
          D.leibniz' (π.toLieHom x.val.fst) (π.toLieHom y.val.fst)
        rw [map_add, LieHom.map_lie, LieHom.map_lie, LieHom.map_lie, x.compat, y.compat, hDl,
          ← lie_skew (D (π.toLieHom x.val.fst)) (π.toLieHom y.val.fst), sub_eq_add_neg]⟩ }
  letI : LieRing (PullbackExt π D) :=
    { add_lie := fun a b c => PullbackExt.ext (add_lie _ _ _)
      lie_add := fun a b c => PullbackExt.ext (lie_add _ _ _)
      lie_self := fun a => PullbackExt.ext (lie_self _)
      leibniz_lie := fun a b c => PullbackExt.ext (leibniz_lie _ _ _) }
  letI : LieAlgebra k (PullbackExt π D) :=
    { lie_smul := fun c a b => PullbackExt.ext (lie_smul _ _ _) }
  have hval_adPow : ∀ (a b : PullbackExt π D) (n : ℕ),
      ((LieAlgebra.ad k (PullbackExt π D) a ^ n) b).val =
        (LieAlgebra.ad k (DualLie Lhat) a.val ^ n) b.val := by
    intro a b n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ad_pow_succ, ad_pow_succ]
      change ⁅a.val, ((LieAlgebra.ad k (PullbackExt π D) a ^ n) b).val⁆ = _
      rw [ih]
  have hval_adPoly : ∀ (x y : PullbackExt π D) (n r : ℕ),
      (adPoly x y n r).val = adPoly x.val y.val n r := by
    intro x y n r
    induction n generalizing r with
    | zero => cases r <;> rfl
    | succ n ih =>
      cases r with
      | zero => change ⁅y.val, (adPoly x y n 0).val⁆ = _; rw [ih 0]; rfl
      | succ r =>
        change ⁅x.val, (adPoly x y n r).val⁆ + ⁅y.val, (adPoly x y n (r + 1)).val⁆ = _
        rw [ih r, ih (r + 1)]; rfl
  let RE : RestrictedLieStructure k p (PullbackExt π D) :=
    { pmap := fun x => ⟨RD.pmap x.val, by
        change π.toLieHom ((LieAlgebra.ad k Lhat x.val.fst ^ (p - 1)) x.val.snd) =
          D (π.toLieHom (RLhat.pmap x.val.fst))
        rw [ad_pow_map_lieHom (k := k), x.compat, π.map_pmap, hD]⟩
      pmap_smul := fun c x => PullbackExt.ext (RD.pmap_smul c x.val)
      ad_pmap := fun x y => PullbackExt.ext (by
        change ⁅RD.pmap x.val, y.val⁆ = ((LieAlgebra.ad k (PullbackExt π D) x ^ p) y).val
        rw [hval_adPow, RD.ad_pmap])
      pmap_add := fun x y => PullbackExt.ext (by
        have hsum : ∀ (s : Finset ℕ) (f : ℕ → PullbackExt π D),
            (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
          intro s f
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
        change RD.pmap (x.val + y.val) = RD.pmap x.val + RD.pmap y.val +
          (∑ i ∈ Finset.Ico 1 p, (i : k)⁻¹ • adPoly x y (p - 1) (i - 1)).val
        rw [hsum, RD.pmap_add]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ = (i : k)⁻¹ • (adPoly x y (p - 1) (i - 1)).val
        rw [hval_adPoly]) }
  let φ : RestrictedLieHom RE RL :=
    { toLieHom :=
        { toFun := fun x => π.toLieHom x.val.fst
          map_add' := fun x y => map_add π.toLieHom x.val.fst y.val.fst
          map_smul' := fun c x => map_smul π.toLieHom c x.val.fst
          map_lie' := fun {x y} => LieHom.map_lie π.toLieHom x.val.fst y.val.fst }
      map_pmap := fun x => π.map_pmap x.val.fst }
  have hφ_ext : IsRestrictedCentralExtension φ := by
    refine ⟨?_, ?_⟩
    · intro y
      obtain ⟨a, ha⟩ := hUniv.1.1 y
      obtain ⟨b, hb⟩ := hUniv.1.1 (D y)
      exact ⟨⟨⟨a, b⟩, by rw [ha, hb]⟩, ha⟩
    · intro z e hz
      have hz1 : π.toLieHom z.val.fst = 0 := hz
      have hz2 : π.toLieHom z.val.snd = 0 := by rw [z.compat, hz1, map_zero]
      apply PullbackExt.ext
      apply DualLie.ext
      · exact hUniv.1.2 z.val.fst e.val.fst hz1
      · change ⁅z.val.fst, e.val.snd⁆ + ⁅z.val.snd, e.val.fst⁆ = 0
        rw [hUniv.1.2 z.val.fst e.val.snd hz1, hUniv.1.2 z.val.snd e.val.fst hz2, add_zero]
  obtain ⟨ψ, hψ_comp, hψ_uniq⟩ := hUniv.2 (PullbackExt π D) RE φ hφ_ext
  -- Show `(ψ a).val.fst = a` by uniqueness of `Lhat → Lhat` over `π`
  let pr1 : RestrictedLieHom RE RLhat :=
    { toLieHom :=
        { toFun := fun x => x.val.fst
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          map_lie' := fun {_ _} => rfl }
      map_pmap := fun _ => rfl }
  let idHom : RestrictedLieHom RLhat RLhat :=
    { toLieHom := LieHom.id
      map_pmap := fun _ => rfl }
  have hψ1_id : pr1.comp ψ = idHom := by
    obtain ⟨u, _, hu_uniq⟩ := hUniv.2 Lhat RLhat π hUniv.1
    have h1 : π.comp (pr1.comp ψ) = π :=
      restrictedLieHom_ext fun a =>
        congrArg (fun f : RestrictedLieHom RLhat RL => f.toLieHom a) hψ_comp
    have h2 : π.comp idHom = π := restrictedLieHom_ext fun _ => rfl
    exact (hu_uniq (pr1.comp ψ) h1).trans (hu_uniq idHom h2).symm
  have hfst : ∀ a : Lhat, (ψ.toLieHom a).val.fst = a := fun a => by
    have := congrArg (fun f : RestrictedLieHom RLhat RLhat => f.toLieHom a) hψ1_id
    exact this
  let Dhat : LieDerivation k Lhat Lhat :=
    { toFun := fun a => (ψ.toLieHom a).val.snd
      map_add' := fun a b => by
        have := map_add ψ.toLieHom a b
        exact congrArg (fun x : PullbackExt π D => x.val.snd) this
      map_smul' := fun c a => by
        have := map_smul ψ.toLieHom c a
        exact congrArg (fun x : PullbackExt π D => x.val.snd) this
      leibniz' := fun a b => by
        have hlie := congrArg (fun x : PullbackExt π D => x.val.snd) (LieHom.map_lie ψ.toLieHom a b)
        change (ψ.toLieHom ⁅a, b⁆).val.snd =
          ⁅(ψ.toLieHom a).val.fst, (ψ.toLieHom b).val.snd⁆ +
          ⁅(ψ.toLieHom a).val.snd, (ψ.toLieHom b).val.fst⁆ at hlie
        rw [hfst a, hfst b] at hlie
        change (ψ.toLieHom ⁅a, b⁆).val.snd =
          ⁅a, (ψ.toLieHom b).val.snd⁆ - ⁅b, (ψ.toLieHom a).val.snd⁆
        rw [hlie, ← lie_skew (ψ.toLieHom a).val.snd b, sub_eq_add_neg] }
  refine ⟨Dhat, ⟨?_, ?_⟩, ?_⟩
  · intro a
    have hp := congrArg (fun x : PullbackExt π D => x.val.snd) (ψ.map_pmap a)
    change (ψ.toLieHom (RLhat.pmap a)).val.snd =
      (LieAlgebra.ad k Lhat (ψ.toLieHom a).val.fst ^ (p - 1)) (ψ.toLieHom a).val.snd at hp
    rw [hfst a] at hp
    exact hp
  · intro a
    have hc := (ψ.toLieHom a).compat
    rwa [hfst a] at hc
  · intro Dhat' ⟨hDhat'_res, hDhat'_lift⟩
    let ψ' : RestrictedLieHom RLhat RE :=
      { toLieHom :=
          { toFun := fun a => ⟨⟨a, Dhat' a⟩, hDhat'_lift a⟩
            map_add' := fun a b => PullbackExt.ext (DualLie.ext rfl (map_add Dhat' a b))
            map_smul' := fun c a => PullbackExt.ext (DualLie.ext rfl (map_smul Dhat' c a))
            map_lie' := fun {a b} => PullbackExt.ext (DualLie.ext rfl (by
              have hDl : Dhat' ⁅a, b⁆ = ⁅a, Dhat' b⁆ - ⁅b, Dhat' a⁆ := Dhat'.leibniz' a b
              change Dhat' ⁅a, b⁆ = ⁅a, Dhat' b⁆ + ⁅Dhat' a, b⁆
              rw [hDl, ← lie_skew (Dhat' a) b, sub_eq_add_neg])) }
        map_pmap := fun a => PullbackExt.ext (DualLie.ext rfl (hDhat'_res a)) }
    have hcomp' : φ.comp ψ' = π := by
      cases π; rfl
    have heq : ψ' = ψ := hψ_uniq ψ' hcomp'
    apply DFunLike.ext
    intro a
    exact congrArg (fun f : RestrictedLieHom RLhat RE => (f.toLieHom a).val.snd) heq
