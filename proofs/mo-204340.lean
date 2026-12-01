import OMAStatements.S_mo_204340

namespace OMA.S_mo_204340

open scoped BigOperators

private lemma sum_divisors_moebius {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ)) = if n = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply] at h
  have hsum : ∑ x ∈ n.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    calc ∑ x ∈ n.divisorsAntidiagonal,
          ArithmeticFunction.moebius x.1 * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2
        = ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx2 : x.2 ≠ 0 := by
            rw [Nat.mem_divisorsAntidiagonal] at hx
            intro h0
            rw [h0, mul_zero] at hx
            exact hn hx.1.symm
          change ArithmeticFunction.moebius x.1 * ((ArithmeticFunction.zeta x.2 : ℕ) : ℤ) = _
          simp [ArithmeticFunction.zeta_apply_ne hx2]
      _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) := by
          rw [Nat.sum_divisorsAntidiagonal (f := fun d _ => (ArithmeticFunction.moebius d : ℤ))]
  rw [hsum] at h
  simpa [ArithmeticFunction.one_apply] using h

private lemma natAbs_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, Int.natAbs_mul, ih]

private lemma minor_natAbs_le {m n k K : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : InBox K A) (ij : MinorIndex m n k) :
    (minor A ij).natAbs ≤ k.factorial * K ^ k := by
  rw [minor, Matrix.det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ • ∏ i : Fin k, (A.submatrix ij.1 ij.2) (σ i) i).natAbs
      ≤ ∑ _σ : Equiv.Perm (Fin k), K ^ k := by
        refine Finset.sum_le_sum fun σ _ => ?_
        change ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin k, (A.submatrix ij.1 ij.2) (σ i) i).natAbs ≤ K ^ k
        rw [Int.natAbs_mul]
        have hsign : ((Equiv.Perm.sign σ : ℤ).natAbs) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, natAbs_prod]
        calc ∏ i : Fin k, (A (ij.1 (σ i)) (ij.2 i)).natAbs
            ≤ ∏ _i : Fin k, K := Finset.prod_le_prod' fun i _ => hA _ _
          _ = K ^ k := by simp
    _ = k.factorial * K ^ k := by simp [Fintype.card_perm]

private lemma determinantalDivisor_le {m n k K : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : InBox K A) : determinantalDivisor A k ≤ k.factorial * K ^ k := by
  by_cases h0 : ∀ ij : MinorIndex m n k, (minor A ij).natAbs = 0
  · have hz : determinantalDivisor A k = 0 := by
      rw [determinantalDivisor, Finset.gcd_eq_zero_iff]
      intro ij _
      exact h0 ij
    omega
  · push Not at h0
    obtain ⟨ij, hij⟩ := h0
    have hdvd : determinantalDivisor A k ∣ (minor A ij).natAbs :=
      Finset.gcd_dvd (f := fun ij : MinorIndex m n k => (minor A ij).natAbs) (Finset.mem_univ ij)
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hij) hdvd).trans (minor_natAbs_le hA ij)

private lemma gcd_testModulus_eq_iff {x y M : ℕ} (hx : x ≤ M) (hy : y ≤ M) :
    x.gcd (M + 1).factorial = y.gcd (M + 1).factorial ↔ x = y := by
  have hlt : M < (M + 1).factorial := Nat.lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.self_le_factorial (M + 1))
  have char : ∀ z ≤ M, (z = 0 ∧ z.gcd (M + 1).factorial = (M + 1).factorial) ∨
      (0 < z ∧ z.gcd (M + 1).factorial = z) := by
    intro z hz
    rcases Nat.eq_zero_or_pos z with rfl | hzpos
    · exact Or.inl ⟨rfl, by simp⟩
    · refine Or.inr ⟨hzpos, Nat.gcd_eq_left (Nat.dvd_factorial hzpos (by omega))⟩
  constructor
  · intro heq
    rcases char x hx with ⟨rfl, hx0⟩ | ⟨hxpos, hxz⟩ <;>
    rcases char y hy with ⟨rfl, hy0⟩ | ⟨hypos, hyz⟩
    · rfl
    · omega
    · omega
    · omega
  · rintro rfl; rfl

private lemma moebius_gcd_indicator (x c N : ℕ) (hN : 0 < N) (hc : c ∣ N) :
    (if x.gcd N = c then (1 : ℤ) else 0) =
      ∑ d ∈ (N / c).divisors, (ArithmeticFunction.moebius d : ℤ) *
        (if (c * d : ℤ) ∣ (x : ℤ) then 1 else 0) := by
  have hc_pos : 0 < c := Nat.pos_of_dvd_of_pos hc hN
  by_cases hcx : c ∣ x
  · obtain ⟨x', rfl⟩ := hcx
    obtain ⟨q, hNq⟩ := hc
    have hq_ne : q ≠ 0 := by rintro rfl; simp [hNq] at hN
    have hdiv : N / c = q := by rw [hNq, Nat.mul_div_cancel_left q hc_pos]
    rw [hdiv, hNq, Nat.gcd_mul_left]
    have hiff : c * x'.gcd q = c ↔ x'.gcd q = 1 := by
      simpa [mul_one] using mul_left_cancel_iff_of_pos hc_pos (b := x'.gcd q) (c := 1)
    rw [if_congr hiff rfl rfl]
    have hg_ne : x'.gcd q ≠ 0 := fun h => hq_ne (Nat.eq_zero_of_gcd_eq_zero_right h)
    calc (if x'.gcd q = 1 then (1 : ℤ) else 0)
        = ∑ d ∈ (x'.gcd q).divisors, (ArithmeticFunction.moebius d : ℤ) :=
          (sum_divisors_moebius hg_ne).symm
      _ = ∑ d ∈ q.divisors with d ∣ x', (ArithmeticFunction.moebius d : ℤ) := by
          congr 1
          ext d
          simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hq_ne, hg_ne, and_comm]
      _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℤ) *
            (if (c * d : ℤ) ∣ ((c * x' : ℕ) : ℤ) then 1 else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          have hdvd : ((c * d : ℤ) ∣ ((c * x' : ℕ) : ℤ)) ↔ d ∣ x' := by
            norm_cast
            exact Nat.mul_dvd_mul_iff_left hc_pos
          push_cast at hdvd
          simp [hdvd]
  · have hne : x.gcd N ≠ c := fun h => hcx (h ▸ Nat.gcd_dvd_left x N)
    rw [if_neg hne]
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    have hndvd : ¬ ((c * d : ℤ) ∣ (x : ℤ)) := by
      norm_cast
      intro hd
      exact hcx (dvd_trans (dvd_mul_right c d) hd)
    simp [hndvd]

private lemma dvd_determinantalDivisor_iff {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {t : ℕ} :
    (t : ℤ) ∣ (determinantalDivisor A k : ℤ) ↔ ∀ ij : MinorIndex m n k, (t : ℤ) ∣ minor A ij := by
  have hnat : t ∣ determinantalDivisor A k ↔ ∀ ij : MinorIndex m n k, t ∣ (minor A ij).natAbs := by
    simp [determinantalDivisor, Finset.dvd_gcd_iff]
  simpa [Int.natCast_dvd] using hnat

private lemma prod_sum_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, DecidableEq (κ i)] (S : (i : ι) → Finset (κ i)) (f : (i : ι) → κ i → ℤ) :
    ∏ i : ι, ∑ j ∈ S i, f i j = ∑ d ∈ Fintype.piFinset S, ∏ i : ι, f i (d i) := by
  have h := Fintype.prod_sum (fun i (j : {x // x ∈ S i}) => f i j.1)
  have h' : ∀ i : ι, ∑ j ∈ S i, f i j = ∑ j : {x // x ∈ S i}, f i j.1 := by
    intro i
    exact (Finset.sum_coe_sort (S i) (fun j => f i j)).symm
  simp_rw [h']
  rw [h]
  let e : (∀ i, {x // x ∈ S i}) ≃ {d : ∀ i, κ i // d ∈ Fintype.piFinset S} :=
    { toFun := fun g => ⟨fun i => (g i).1, Fintype.mem_piFinset.mpr fun i => (g i).2⟩
      invFun := fun g i => ⟨g.1 i, Fintype.mem_piFinset.mp g.2 i⟩
      left_inv := fun g => rfl
      right_inv := fun g => Subtype.ext rfl }
  rw [← Finset.sum_coe_sort (Fintype.piFinset S)]
  exact Fintype.sum_equiv e _ _ (fun g => rfl)

private lemma card_filter_mod_eq (L q r : ℕ) (hq : 0 < q) (hr : r < q) :
    (Finset.univ.filter (fun x : Fin L => x.val % q = r)).card = liftWeight L q r := by
  rw [liftWeight]
  have hLmod : L % q < q := Nat.mod_lt L hq
  have h2 : L = q * (L / q) + L % q := (Nat.div_add_mod L q).symm
  let e : {x : Fin L // x.val % q = r} ≃ Fin (L / q + if r < L % q then 1 else 0) :=
    { toFun := fun x => ⟨x.1.val / q, by
        have hx := x.1.isLt
        have hm := x.2
        have h1 : x.1.val = q * (x.1.val / q) + r := by linarith [Nat.div_add_mod x.1.val q]
        split_ifs with hlt
        · by_contra hge
          have hge' : L / q + 1 ≤ x.1.val / q := by omega
          have := Nat.mul_le_mul_left q hge'
          linarith
        · by_contra hge
          have hge' : L / q ≤ x.1.val / q := by omega
          have := Nat.mul_le_mul_left q hge'
          have : L % q ≤ r := by omega
          linarith⟩
      invFun := fun k => ⟨⟨q * k.val + r, by
        have hk := k.isLt
        split_ifs at hk with hlt
        · have hle : k.val ≤ L / q := by omega
          calc q * k.val + r < q * k.val + L % q := by omega
            _ ≤ q * (L / q) + L % q := Nat.add_le_add_right (Nat.mul_le_mul_left q hle) _
            _ = L := h2.symm
        · have hle : k.val + 1 ≤ L / q := by omega
          calc q * k.val + r < q * k.val + q := by omega
            _ = q * (k.val + 1) := by ring
            _ ≤ q * (L / q) := Nat.mul_le_mul_left q hle
            _ ≤ q * (L / q) + L % q := Nat.le_add_right _ _
            _ = L := h2.symm⟩, by
        simp [Nat.mod_eq_of_lt hr]⟩
      left_inv := fun x => by
        ext
        have hm := x.2
        change q * (x.1.val / q) + r = x.1.val
        linarith [Nat.div_add_mod x.1.val q]
      right_inv := fun k => by
        ext
        simp [Nat.mul_add_div hq, Nat.div_eq_of_lt hr] }
  rw [← Fintype.card_coe]
  simpa using Fintype.card_congr e

private lemma minor_dvd_congr {m n k : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ} {t q : ℕ}
    (htq : t ∣ q) (hAB : ∀ i j, A i j ≡ B i j [ZMOD (q : ℤ)]) (ij : MinorIndex m n k) :
    (t : ℤ) ∣ minor A ij ↔ (t : ℤ) ∣ minor B ij := by
  have hz : ∀ M : Matrix (Fin m) (Fin n) ℤ,
      ((t : ℤ) ∣ minor M ij) ↔
        ((M.map (Int.cast : ℤ → ZMod t)).submatrix ij.1 ij.2).det = 0 := by
    intro M
    rw [minor, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod t)) (M.submatrix ij.1 ij.2).det = 0 ↔ _
    rw [RingHom.map_det]
    rfl
  rw [hz A, hz B]
  have hmap : A.map (Int.cast : ℤ → ZMod t) = B.map (Int.cast : ℤ → ZMod t) := by
    ext i j
    simp only [Matrix.map_apply]
    rw [ZMod.intCast_eq_intCast_iff]
    exact (hAB i j).of_dvd (Int.natCast_dvd_natCast.mpr htq)
  rw [hmap]

private lemma lcm_pos_of_pos {ι : Type*} (s : Finset ι) (t : ι → ℕ) (ht : ∀ k ∈ s, 0 < t k) :
    0 < s.lcm t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.lcm_insert]
    have ha_pos : 0 < t a := ht a (Finset.mem_insert_self a s)
    have hs_pos : 0 < s.lcm t := ih fun k hk => ht k (Finset.mem_insert_of_mem hk)
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha_pos.ne' hs_pos.ne')

private lemma congruenceCount_eq (m n K : ℕ) (t : Fin (min m n) → ℕ) (ht : ∀ k, 0 < t k) :
    (∑ X : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)),
      if ∀ (k : Fin (min m n)) (ij : MinorIndex m n (k.val + 1)),
        (t k : ℤ) ∣ minor (shiftEntries K X) ij then (1 : ℤ) else 0) =
      congruenceCount m n K t := by
  rw [congruenceCount]
  set q := Finset.univ.lcm t
  have hq : 0 < q := lcm_pos_of_pos Finset.univ t fun k _ => ht k
  let proj : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)) → Matrix (Fin m) (Fin n) (Fin q) :=
    fun X i j => ⟨(X i j).val % q, Nat.mod_lt _ hq⟩
  have hcongr : ∀ X,
      (∀ (k : Fin (min m n)) (ij : MinorIndex m n (k.val + 1)),
        (t k : ℤ) ∣ minor (shiftEntries K X) ij) ↔
      (∀ (k : Fin (min m n)) (ij : MinorIndex m n (k.val + 1)),
        (t k : ℤ) ∣ minor (shiftEntries K (proj X)) ij) := by
    intro X
    refine forall₂_congr fun k ij => minor_dvd_congr (Finset.dvd_lcm (Finset.mem_univ k)) (fun i j => ?_) ij
    simp only [shiftEntries, proj]
    refine Int.ModEq.sub_right _ ?_
    rw [Int.natCast_modEq_iff]
    exact (Nat.mod_modEq _ _).symm
  simp_rw [hcongr]
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun R _ => ?_
  have hfiber : ∀ X ∈ Finset.univ.filter (fun X => proj X = R),
      (if ∀ (k : Fin (min m n)) (ij : MinorIndex m n (k.val + 1)),
          (t k : ℤ) ∣ minor (shiftEntries K (proj X)) ij then (1 : ℤ) else 0) =
        (if ∀ (k : Fin (min m n)) (ij : MinorIndex m n (k.val + 1)),
          (t k : ℤ) ∣ minor (shiftEntries K R) ij then (1 : ℤ) else 0) := by
    intro X hX
    rw [Finset.mem_filter] at hX
    rw [hX.2]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hP
  · rw [mul_one]
    let e : {X : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)) // proj X = R} ≃
        ∀ (p : Fin m × Fin n), {x : Fin (2 * K + 1) // x.val % q = (R p.1 p.2).val} :=
      { toFun := fun X p => ⟨X.1 p.1 p.2, by
          have := congr_fun (congr_fun X.2 p.1) p.2
          exact congr_arg Fin.val this⟩
        invFun := fun f => ⟨fun i j => (f (i, j)).1, by
          ext i j
          exact (f (i, j)).2⟩
        left_inv := fun X => rfl
        right_inv := fun f => rfl }
    have hcard : (Finset.univ.filter fun X => proj X = R).card =
        ∏ i : Fin m, ∏ j : Fin n, liftWeight (2 * K + 1) q (R i j).val := by
      rw [← Fintype.card_subtype (fun X => proj X = R)]
      rw [Fintype.card_congr e, Fintype.card_pi]
      simp_rw [Fintype.card_subtype, card_filter_mod_eq (2 * K + 1) q _ hq (R _ _).isLt]
      exact Fintype.prod_prod_type _
    exact_mod_cast hcard
  · rw [mul_zero]

section
open Classical

private lemma card_inBox_eq_sum_shift (m n K : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) :
    (Nat.card {A : Matrix (Fin m) (Fin n) ℤ // InBox K A ∧ HasSmithNormalForm A B} : ℤ) =
      ∑ X : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)),
        if HasSmithNormalForm (shiftEntries K X) B then (1 : ℤ) else 0 := by
  let e : {A : Matrix (Fin m) (Fin n) ℤ // InBox K A ∧ HasSmithNormalForm A B} ≃
      {X : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)) // HasSmithNormalForm (shiftEntries K X) B} :=
    { toFun := fun A => ⟨fun i j => ⟨(A.1 i j + K).toNat, by
        have hle := A.2.1 i j
        omega⟩, by
        convert A.2.2 using 2
        ext i j
        have hle := A.2.1 i j
        simp [shiftEntries]
        omega⟩
      invFun := fun X => ⟨shiftEntries K X.1, ⟨fun i j => by
        have hx := (X.1 i j).isLt
        simp [shiftEntries]
        omega, X.2⟩⟩
      left_inv := fun A => by
        ext i j
        have hle := A.2.1 i j
        simp [shiftEntries]
        omega
      right_inv := fun X => by
        ext i j
        simp [shiftEntries] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [Finset.sum_boole]

end
end OMA.S_mo_204340

open OMA.S_mo_204340

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_204340.main := by
  intro m n K B hB_box hB_snf
  rw [card_inBox_eq_sum_shift]
  dsimp only [smithCount]
  set N := fun k : Fin (min m n) => testModulus K (k.val + 1)
  set c := fun k : Fin (min m n) => (determinantalDivisor B (k.val + 1)).gcd (N k)
  have hX_ind : ∀ X : Matrix (Fin m) (Fin n) (Fin (2 * K + 1)),
      (if HasSmithNormalForm (shiftEntries K X) B then (1 : ℤ) else 0) =
        ∑ d ∈ Fintype.piFinset (fun k => ((N k) / (c k)).divisors),
          (∏ k, ArithmeticFunction.moebius (d k)) *
            (if ∀ (k : Fin (min m n)) (ij : MinorIndex m n (k.val + 1)),
              ((c k * d k : ℕ) : ℤ) ∣ minor (shiftEntries K X) ij then (1 : ℤ) else 0) := by
    intro X
    have hX_box : InBox K (shiftEntries K X) := fun i j => by
      have hx := (X i j).isLt
      simp [shiftEntries]
      omega
    have hs_iff : HasSmithNormalForm (shiftEntries K X) B ↔
        ∀ k : Fin (min m n), (determinantalDivisor (shiftEntries K X) (k.val + 1)).gcd (N k) = c k := by
      simp only [HasSmithNormalForm, hB_snf, true_and]
      refine forall_congr' fun k => ?_
      exact (gcd_testModulus_eq_iff (determinantalDivisor_le hX_box) (determinantalDivisor_le hB_box)).symm
    rw [if_congr hs_iff rfl rfl]
    calc (if ∀ k : Fin (min m n),
            (determinantalDivisor (shiftEntries K X) (k.val + 1)).gcd (N k) = c k then (1 : ℤ) else 0)
        = ∏ k : Fin (min m n),
            (if (determinantalDivisor (shiftEntries K X) (k.val + 1)).gcd (N k) = c k then (1 : ℤ) else 0) := by
          simp [Finset.prod_boole]
      _ = ∏ k : Fin (min m n),
            ∑ d ∈ ((N k) / (c k)).divisors, (ArithmeticFunction.moebius d : ℤ) *
              (if (c k * d : ℤ) ∣ (determinantalDivisor (shiftEntries K X) (k.val + 1) : ℤ) then 1 else 0) := by
          refine Finset.prod_congr rfl fun k _ => ?_
          exact moebius_gcd_indicator _ (c k) (N k) (Nat.factorial_pos _) (Nat.gcd_dvd_right _ _)
      _ = ∑ d ∈ Fintype.piFinset (fun k => ((N k) / (c k)).divisors),
            ∏ k : Fin (min m n), (ArithmeticFunction.moebius (d k) : ℤ) *
              (if (c k * d k : ℤ) ∣ (determinantalDivisor (shiftEntries K X) (k.val + 1) : ℤ) then 1 else 0) :=
          prod_sum_piFinset _ _
      _ = ∑ d ∈ Fintype.piFinset (fun k => ((N k) / (c k)).divisors),
            (∏ k, ArithmeticFunction.moebius (d k)) *
              (if ∀ (k : Fin (min m n)) (ij : MinorIndex m n (k.val + 1)),
                ((c k * d k : ℕ) : ℤ) ∣ minor (shiftEntries K X) ij then (1 : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.prod_mul_distrib, Finset.prod_boole]
          congr 2
          simp only [Finset.mem_univ, forall_true_left, ← Nat.cast_mul, dvd_determinantalDivisor_iff]
  simp_rw [hX_ind]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.mul_sum]
  congr 1
  refine congruenceCount_eq m n K (fun k => c k * d k) fun k => ?_
  have hd_mem : d k ∈ ((N k) / (c k)).divisors := Fintype.mem_piFinset.mp hd k
  have hNk : 0 < N k := Nat.factorial_pos _
  have hck : 0 < c k := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right _ _) hNk
  have hdk : 0 < d k := Nat.pos_of_mem_divisors hd_mem
  exact Nat.mul_pos hck hdk
