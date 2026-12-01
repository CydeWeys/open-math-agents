import OMAStatements.S_mo_42084

open Equiv BigOperators

namespace OMA.P_mo_42084

private lemma factorial_mul_pow_dvd (m d : ℕ) (hd : 1 ≤ d) :
    m.factorial * d.factorial ^ m ∣ (m * d).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (m * d).factorial * (d - 1).factorial ∣ (m * d + (d - 1)).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add _ _
    have hmul : (m + 1) * d = m * d + (d - 1) + 1 := by
      rw [Nat.add_one_mul]
      omega
    rw [hmul, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    have h2 : (m + 1) * d * ((m * d).factorial * (d - 1).factorial) ∣
        (m * d + (d - 1) + 1) * (m * d + (d - 1)).factorial := by
      rw [← hmul]
      exact Nat.mul_dvd_mul_left _ h1
    have hd_fac : d * (d - 1).factorial = d.factorial := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_rhs => rw [hd1, Nat.factorial_succ, ← hd1]
    have h3 : (m + 1) * m.factorial * (d.factorial ^ m * d.factorial) ∣
        (m + 1) * d * ((m * d).factorial * (d - 1).factorial) := by
      calc (m + 1) * m.factorial * (d.factorial ^ m * d.factorial)
          = (m + 1) * (d * (d - 1).factorial) * (m.factorial * d.factorial ^ m) := by
            rw [hd_fac]; ring
        _ = (m + 1) * d * (m.factorial * d.factorial ^ m * (d - 1).factorial) := by ring
        _ ∣ (m + 1) * d * ((m * d).factorial * (d - 1).factorial) :=
            Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right ih _)
    exact dvd_trans h3 h2

private lemma finset_prod_factorial_dvd (S : Finset ℕ) (a : ℕ → ℕ) :
    (∏ k ∈ S, (a k).factorial) ∣ (∑ k ∈ S, a k).factorial := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact dvd_trans (Nat.mul_dvd_mul_left _ ih)
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private lemma multiset_prod_factorial_dvd (n : ℕ) (S : Finset ℕ) (c : ℕ → ℕ)
    (hsum : ∑ k ∈ S, c k * k = n) (hpos : ∀ k ∈ S, 1 ≤ k) :
    (∏ k ∈ S, (c k).factorial * k ^ c k) ∣ n.factorial := by
  have h1 : ∀ k ∈ S, (c k).factorial * k ^ c k ∣ (c k * k).factorial := by
    intro k hk
    have hd : k ∣ k.factorial := Nat.dvd_factorial (hpos k hk) le_rfl
    exact dvd_trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hd _))
      (factorial_mul_pow_dvd (c k) k (hpos k hk))
  calc (∏ k ∈ S, (c k).factorial * k ^ c k)
      ∣ (∏ k ∈ S, (c k * k).factorial) := Finset.prod_dvd_prod_of_dvd _ _ h1
    _ ∣ (∑ k ∈ S, c k * k).factorial := finset_prod_factorial_dvd S (fun k => c k * k)
    _ = n.factorial := by rw [hsum]

private lemma padicValNat_finset_prod {p : ℕ} [Fact p.Prime] (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ k ∈ S, f k ≠ 0) :
    padicValNat p (∏ k ∈ S, f k) = ∑ k ∈ S, padicValNat p (f k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx_ne : f x ≠ 0 := hf x (Finset.mem_insert_self _ _)
    have hS_ne : (∏ k ∈ S, f k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    rw [padicValNat.mul hx_ne hS_ne, ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

private lemma card_orbit_mul_centralizer {n : ℕ} (σ : Perm (Fin n)) :
    (Finset.univ.filter fun g : Perm (Fin n) => g.cycleType = σ.cycleType).card *
      OMA.S_mo_42084.centralizerCard σ = n.factorial := by
  classical
  have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct (Perm (Fin n))) σ
  have horb : Fintype.card ↑(MulAction.orbit (ConjAct (Perm (Fin n))) σ) =
      (Finset.univ.filter fun g : Perm (Fin n) => g.cycleType = σ.cycleType).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    refine ⟨fun ⟨g, hg⟩ => ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩,
      fun ⟨g, hg⟩ => ⟨g, ?_⟩, fun ⟨g, _⟩ => rfl, fun ⟨g, _⟩ => rfl⟩
    · rw [MulAction.mem_orbit_iff] at hg
      rcases hg with ⟨τ, rfl⟩
      have hc : IsConj σ (τ • σ) := isConj_iff.mpr ⟨ConjAct.ofConjAct τ, rfl⟩
      exact (Perm.isConj_iff_cycleType_eq.mp hc).symm
    · rw [Finset.mem_filter] at hg
      have hc : IsConj σ g := Perm.isConj_iff_cycleType_eq.mpr hg.2.symm
      rcases isConj_iff.mp hc with ⟨τ, hτ⟩
      rw [MulAction.mem_orbit_iff]
      refine ⟨ConjAct.toConjAct τ, ?_⟩
      change ConjAct.ofConjAct (ConjAct.toConjAct τ) * σ *
        (ConjAct.ofConjAct (ConjAct.toConjAct τ))⁻¹ = g
      simpa [ConjAct.ofConjAct_toConjAct] using hτ
  have hstab : Fintype.card ↥(MulAction.stabilizer (ConjAct (Perm (Fin n))) σ) =
      OMA.S_mo_42084.centralizerCard σ := by
    refine Fintype.card_congr ?_
    refine ⟨fun τ => ⟨ConjAct.ofConjAct τ.1, ?_⟩,
      fun τ => ⟨ConjAct.toConjAct τ.1, ?_⟩, ?_, ?_⟩
    · have hmem := τ.2
      rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def] at hmem
      exact mul_inv_eq_iff_eq_mul.mp hmem
    · rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct]
      exact mul_inv_eq_iff_eq_mul.mpr τ.2
    · intro ⟨x, _⟩; ext; rfl
    · intro ⟨x, _⟩; ext; rfl
  rw [horb, hstab] at h1
  simpa [Fintype.card_perm, Fintype.card_fin] using h1

private lemma centralizerCard_eq {n : ℕ} (σ : Perm (Fin n)) :
    OMA.S_mo_42084.centralizerCard σ =
      (n - σ.cycleType.sum).factorial * σ.cycleType.prod *
        ∏ k ∈ σ.cycleType.toFinset, (σ.cycleType.count k).factorial := by
  have hmul := card_orbit_mul_centralizer σ
  have hcard := Perm.card_of_cycleType (Fin n) σ.cycleType
  have hsum : σ.cycleType.sum ≤ n := by
    have h1 := Perm.sum_cycleType σ
    have h2 : σ.support.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ σ.support
    omega
  have htwo : ∀ a ∈ σ.cycleType, 2 ≤ a := fun a ha => Perm.two_le_of_mem_cycleType ha
  rw [Fintype.card_fin] at hcard
  rw [if_pos ⟨hsum, htwo⟩] at hcard
  set D := (n - σ.cycleType.sum).factorial * σ.cycleType.prod *
    ∏ k ∈ σ.cycleType.toFinset, (σ.cycleType.count k).factorial
  have hD_pos : 0 < D := by
    refine mul_pos (mul_pos (Nat.factorial_pos _) ?_) ?_
    · exact Multiset.prod_pos (fun a ha => by have := htwo a ha; omega)
    · exact Finset.prod_pos (fun k _ => Nat.factorial_pos _)
  have hD_dvd : D ∣ n.factorial := by
    let T := insert 1 σ.cycleType.toFinset
    let c : ℕ → ℕ := fun k => if k = 1 then n - σ.cycleType.sum else σ.cycleType.count k
    have h1_not_mem : 1 ∉ σ.cycleType.toFinset := by
      rw [Multiset.mem_toFinset]
      intro h1
      have := htwo 1 h1
      omega
    have hT_sum : ∑ k ∈ T, c k * k = n := by
      rw [Finset.sum_insert h1_not_mem]
      simp only [c, ↓reduceIte, mul_one]
      have hsub : ∑ k ∈ σ.cycleType.toFinset, (if k = 1 then n - σ.cycleType.sum else σ.cycleType.count k) * k =
          σ.cycleType.sum := by
        calc ∑ k ∈ σ.cycleType.toFinset, (if k = 1 then n - σ.cycleType.sum else σ.cycleType.count k) * k
            = ∑ k ∈ σ.cycleType.toFinset, σ.cycleType.count k * k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hk2 := htwo k (Multiset.mem_toFinset.mp hk)
              simp [show k ≠ 1 by omega]
          _ = (σ.cycleType.map id).sum := by
              have h := Finset.sum_multiset_map_count σ.cycleType id
              simpa [smul_eq_mul] using h.symm
          _ = σ.cycleType.sum := by simp
      rw [hsub]
      omega
    have hT_pos : ∀ k ∈ T, 1 ≤ k := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · omega
      · have := htwo k (Multiset.mem_toFinset.mp hk')
        omega
    have hdvd := multiset_prod_factorial_dvd n T c hT_sum hT_pos
    have hDeq : D = ∏ k ∈ T, (c k).factorial * k ^ c k := by
      rw [Finset.prod_insert h1_not_mem]
      simp only [c, ↓reduceIte, one_pow, mul_one]
      have hprod : σ.cycleType.prod = ∏ k ∈ σ.cycleType.toFinset, k ^ σ.cycleType.count k := by
        have hpm := Finset.prod_multiset_map_count σ.cycleType id
        simpa [Multiset.map_id] using hpm
      have hrest : ∏ k ∈ σ.cycleType.toFinset, (if k = 1 then n - σ.cycleType.sum else σ.cycleType.count k).factorial *
          k ^ (if k = 1 then n - σ.cycleType.sum else σ.cycleType.count k) =
          ∏ k ∈ σ.cycleType.toFinset, (σ.cycleType.count k).factorial * k ^ σ.cycleType.count k := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have hk2 := htwo k (Multiset.mem_toFinset.mp hk)
        simp [show k ≠ 1 by omega]
      rw [hrest, Finset.prod_mul_distrib, ← hprod]
      dsimp [D]
      ring
    rw [hDeq]
    exact hdvd
  rw [hcard] at hmul
  have h1 : (n.factorial / D) * D = n.factorial := Nat.div_mul_cancel hD_dvd
  have hq_pos : 0 < n.factorial / D := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) hD_dvd) hD_pos
  conv_rhs at hmul => rw [← h1]
  exact Nat.eq_of_mul_eq_mul_left hq_pos hmul

private lemma padicValNat_choose_ge (p n m : ℕ) [hp : Fact p.Prime] (hm : 0 < m) (hmn : m ≤ n) :
    padicValNat p n - padicValNat p m ≤ padicValNat p (n.choose m) := by
  have hn_pos : 0 < n := lt_of_lt_of_le hm hmn
  have hmul : m * n.choose m = n * (n - 1).choose (m - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
    rw [show (n - 1) + 1 = n by omega, show (m - 1) + 1 = m by omega] at h
    calc m * n.choose m = n.choose m * m := mul_comm _ _
      _ = n * (n - 1).choose (m - 1) := h.symm
  have hc1 : n.choose m ≠ 0 := (Nat.choose_pos hmn).ne'
  have hc2 : (n - 1).choose (m - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv := congrArg (padicValNat p) hmul
  rw [padicValNat.mul hm.ne' hc1, padicValNat.mul hn_pos.ne' hc2] at hv
  omega

private lemma digits_sum_le (p M : ℕ) (hp : 1 < p) : (p.digits M).sum ≤ M := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · rw [Nat.digits_def' hp hM, List.sum_cons]
      have hlt : M / p < M := Nat.div_lt_self hM hp
      have hih := ih (M / p) hlt
      have hdiv : M = p * (M / p) + M % p := (Nat.div_add_mod M p).symm
      have hmp : M / p ≤ p * (M / p) := Nat.le_mul_of_pos_left _ (by omega)
      omega

private lemma padicValNat_factorial_mul_pow (p M e : ℕ) [hp : Fact p.Prime] :
    padicValNat p ((M * p ^ e).factorial) =
      M * (∑ i ∈ Finset.range e, p ^ i) + padicValNat p M.factorial := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hp1 : 1 < p := hp.out.one_lt
  have hdig : (p.digits (p ^ e * M)).sum = (p.digits M).sum := by
    rw [Nat.digits_base_pow_mul hp1 hM, List.sum_append, List.sum_replicate, smul_zero, zero_add]
  have h1 := sub_one_mul_padicValNat_factorial (p := p) (M * p ^ e)
  have h2 := sub_one_mul_padicValNat_factorial (p := p) M
  rw [mul_comm M (p ^ e), hdig] at h1
  have hgeom : (p - 1) * ∑ i ∈ Finset.range e, p ^ i = p ^ e - 1 := by
    have hgz := geom_sum_mul (p : ℤ) e
    zify [hp1.le, Nat.one_le_pow e p hp.out.pos]
    linarith
  have hMdig : (p.digits M).sum ≤ M := digits_sum_le p M hp1
  have hmul_eq : (p - 1) * padicValNat p ((M * p ^ e).factorial) =
      (p - 1) * (M * (∑ i ∈ Finset.range e, p ^ i) + padicValNat p M.factorial) := by
    calc (p - 1) * padicValNat p ((M * p ^ e).factorial)
        = p ^ e * M - (p.digits M).sum := by simpa [mul_comm] using h1
      _ = M * (p ^ e - 1) + (M - (p.digits M).sum) := by
          have hpe : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.out.pos
          zify [hpe, hMdig, show (p.digits M).sum ≤ p ^ e * M by nlinarith]
          ring
      _ = M * ((p - 1) * ∑ i ∈ Finset.range e, p ^ i) + (p - 1) * padicValNat p M.factorial := by
          rw [hgeom, h2]
      _ = (p - 1) * (M * (∑ i ∈ Finset.range e, p ^ i) + padicValNat p M.factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp1) hmul_eq

private lemma padicValNat_factorial_pow_ge (p d : ℕ) [hp : Fact p.Prime] :
    (∑ i ∈ Finset.range d, p ^ i) ≤ padicValNat p ((p ^ d).factorial) := by
  have h := padicValNat_factorial_mul_pow p 1 d
  simp at h
  omega

private lemma geom_sum_ge (p d : ℕ) (hp : 2 ≤ p) : d ≤ ∑ i ∈ Finset.range d, p ^ i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hp1 : 1 ≤ p ^ d := Nat.one_le_pow _ _ (by omega)
    omega

private lemma pow_ge_add_one (p d : ℕ) (hp : 2 ≤ p) : d + 1 ≤ p ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    have : 1 ≤ p ^ d := Nat.one_le_pow _ _ (by omega)
    nlinarith

private lemma geom_sum_two_ge_two_mul (e : ℕ) (he : 3 ≤ e) : 2 * e ≤ ∑ i ∈ Finset.range e, 2 ^ i := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ e _ ih =>
    rw [Finset.sum_range_succ]
    have : 4 ≤ 2 ^ e := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma geom_sum_odd_ge_two_mul (p e : ℕ) (hp : 3 ≤ p) (he : 2 ≤ e) :
    2 * e ≤ ∑ i ∈ Finset.range e, p ^ i := by
  induction e, he using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp; omega
  | succ e _ ih =>
    rw [Finset.sum_range_succ]
    have : 3 ≤ p ^ e := by
      calc 3 ≤ p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma classify_term (p a k₀ c₀ : ℕ) [hp_fact : Fact p.Prime] (ha : 1 ≤ a)
    (hk₀_pos : 1 ≤ k₀) (hc₀_pos : 1 ≤ c₀)
    (hbd : (padicValNat p (c₀ * k₀).factorial - (padicValNat p c₀.factorial + c₀ * padicValNat p k₀)) +
        (a - padicValNat p (c₀ * k₀)) ≤ a - 1) :
    k₀ = 1 ∨ k₀ = p ∨ (p = 2 ∧ k₀ = 4 ∧ 2 ≤ a) := by
  have hp_prime := hp_fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  let e := padicValNat p k₀
  have hpe_dvd : p ^ e ∣ k₀ := padicValNat_dvd_iff_le (by omega) |>.mpr le_rfl
  let u := k₀ / p ^ e
  have hk₀_eq : k₀ = u * p ^ e := (Nat.div_mul_cancel hpe_dvd).symm
  have hu_pos : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd hk₀_pos hpe_dvd) (pow_pos hp_prime.pos e)
  let d := padicValNat p c₀
  have hpd_dvd : p ^ d ∣ c₀ := padicValNat_dvd_iff_le (by omega) |>.mpr le_rfl
  have hpd_le : p ^ d ≤ c₀ := Nat.le_of_dvd hc₀_pos hpd_dvd
  have hvp_M : padicValNat p (c₀ * k₀) = d + e := by
    rw [padicValNat.mul (by omega) (by omega)]
  have hvp_c_fac : (∑ i ∈ Finset.range d, p ^ i) ≤ padicValNat p c₀.factorial := by
    have hfac_dvd : (p ^ d).factorial ∣ c₀.factorial := Nat.factorial_dvd_factorial hpd_le
    rcases hfac_dvd with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by intro hr0; rw [hr0, mul_zero] at hr; exact (Nat.factorial_pos _).ne' hr
    have hv := congrArg (padicValNat p) hr
    rw [padicValNat.mul (Nat.factorial_pos _).ne' hr_ne] at hv
    exact le_trans (padicValNat_factorial_pow_ge p d) (by omega)
  have hvp_prod_fac : u * (c₀ * (∑ i ∈ Finset.range e, p ^ i) + padicValNat p c₀.factorial) ≤
      padicValNat p (c₀ * k₀).factorial := by
    have hmul_eq : c₀ * k₀ = u * (c₀ * p ^ e) := by rw [hk₀_eq]; ring
    rw [hmul_eq]
    have hdvd_u : u.factorial * ((c₀ * p ^ e).factorial) ^ u ∣ (u * (c₀ * p ^ e)).factorial :=
      factorial_mul_pow_dvd u (c₀ * p ^ e) (mul_pos hc₀_pos (pow_pos hp_prime.pos e))
    rcases hdvd_u with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by intro hq0; rw [hq0, mul_zero] at hq; exact (Nat.factorial_pos _).ne' hq
    have hv := congrArg (padicValNat p) hq
    rw [padicValNat.mul (mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ (Nat.factorial_ne_zero _))) hq_ne,
      padicValNat.mul (Nat.factorial_ne_zero _) (pow_ne_zero _ (Nat.factorial_ne_zero _)),
      padicValNat.pow, padicValNat_factorial_mul_pow] at hv
    omega
  by_cases hu1 : u = 1
  · have hk₀_pow : k₀ = p ^ e := by rw [hk₀_eq, hu1, one_mul]
    rcases Nat.lt_trichotomy e 1 with he0 | he1 | he2
    · have he_eq : e = 0 := by omega
      left; rw [hk₀_pow, he_eq, pow_zero]
    · right; left; rw [hk₀_pow, he1, pow_one]
    · by_cases hp_eq2 : p = 2
      · by_cases he_eq2 : e = 2
        · right; right
          refine ⟨hp_eq2, by rw [hk₀_pow, hp_eq2, he_eq2]; norm_num, ?_⟩
          have h2 : padicValNat 2 (c₀ * k₀).factorial =
              c₀ * (∑ i ∈ Finset.range 2, 2 ^ i) + padicValNat 2 c₀.factorial := by
            have := padicValNat_factorial_mul_pow 2 c₀ 2
            rwa [← show k₀ = 2 ^ 2 by rw [hk₀_pow, hp_eq2, he_eq2]] at this
          have hsum2 : ∑ i ∈ Finset.range 2, 2 ^ i = 3 := by decide
          rw [hsum2] at h2
          have hbd2 := hbd
          have he2' : padicValNat 2 k₀ = e := by rw [← hp_eq2]
          rw [hvp_M, hp_eq2, he2'] at hbd2
          rw [he_eq2, h2] at hbd2
          omega
        · exfalso
          have he3 : 3 ≤ e := by omega
          have hsum_e := geom_sum_two_ge_two_mul e he3
          have hfac_eq := padicValNat_factorial_mul_pow 2 c₀ e
          rw [← show k₀ = 2 ^ e by rw [hk₀_pow, hp_eq2]] at hfac_eq
          have hc_ge : d + 1 ≤ c₀ := le_trans (pow_ge_add_one 2 d (by omega)) (by simpa [hp_eq2] using hpd_le)
          have hex_ge : d + e ≤ c₀ * (∑ i ∈ Finset.range e, 2 ^ i - e) := by
            have h1 : e ≤ ∑ i ∈ Finset.range e, 2 ^ i - e := by omega
            nlinarith
          have hbd2 := hbd
          have he2' : padicValNat 2 k₀ = e := by rw [← hp_eq2]
          rw [hvp_M, hp_eq2, he2'] at hbd2
          rw [hfac_eq] at hbd2
          have : c₀ * ∑ i ∈ Finset.range e, 2 ^ i - c₀ * e = c₀ * (∑ i ∈ Finset.range e, 2 ^ i - e) := by
            zify [show e ≤ ∑ i ∈ Finset.range e, 2 ^ i by omega,
                  show c₀ * e ≤ c₀ * ∑ i ∈ Finset.range e, 2 ^ i by nlinarith]
            ring
          omega
      · exfalso
        have hp3 : 3 ≤ p := by omega
        have hsum_e := geom_sum_odd_ge_two_mul p e hp3 he2
        have hfac_eq := padicValNat_factorial_mul_pow p c₀ e
        rw [← hk₀_pow] at hfac_eq
        have hc_ge : d + 1 ≤ c₀ := le_trans (pow_ge_add_one p d hp2) hpd_le
        have hex_ge : d + e ≤ c₀ * (∑ i ∈ Finset.range e, p ^ i - e) := by
          have h1 : e ≤ ∑ i ∈ Finset.range e, p ^ i - e := by omega
          nlinarith
        have hbd2 := hbd
        rw [hvp_M] at hbd2
        change (padicValNat p (c₀ * k₀).factorial - (padicValNat p c₀.factorial + c₀ * e)) + (a - (d + e)) ≤ a - 1 at hbd2
        rw [hfac_eq] at hbd2
        have : c₀ * ∑ i ∈ Finset.range e, p ^ i - c₀ * e = c₀ * (∑ i ∈ Finset.range e, p ^ i - e) := by
          zify [show e ≤ ∑ i ∈ Finset.range e, p ^ i by omega,
                show c₀ * e ≤ c₀ * ∑ i ∈ Finset.range e, p ^ i by nlinarith]
          ring
        omega
  · exfalso
    have hu2 : 2 ≤ u := by omega
    have hgeom_e := geom_sum_ge p e hp2
    have hgeom_d := geom_sum_ge p d hp2
    by_cases he0 : e = 0
    · by_cases hd0 : d = 0
      · have hbd2 := hbd
        rw [hvp_M] at hbd2
        change _ + (a - (d + e)) ≤ a - 1 at hbd2
        rw [hd0, he0] at hbd2
        omega
      · have hd1 : 1 ≤ d := by omega
        have h1 : 2 * padicValNat p c₀.factorial ≤ padicValNat p (c₀ * k₀).factorial := by
          have : 2 * padicValNat p c₀.factorial ≤ u * (c₀ * ∑ i ∈ Finset.range e, p ^ i + padicValNat p c₀.factorial) := by
            nlinarith [Nat.zero_le (c₀ * ∑ i ∈ Finset.range e, p ^ i)]
          omega
        have h2 : d ≤ padicValNat p c₀.factorial := le_trans hgeom_d hvp_c_fac
        have hbd2 := hbd
        rw [hvp_M] at hbd2
        change (padicValNat p (c₀ * k₀).factorial - (padicValNat p c₀.factorial + c₀ * e)) + (a - (d + e)) ≤ a - 1 at hbd2
        rw [he0] at hbd2
        omega
    · have he1 : 1 ≤ e := by omega
      have hc_ge : d + 1 ≤ c₀ := le_trans (pow_ge_add_one p d hp2) hpd_le
      have h1 : d + e + (padicValNat p c₀.factorial + c₀ * e) ≤ padicValNat p (c₀ * k₀).factorial := by
        have h2u : 2 * (c₀ * ∑ i ∈ Finset.range e, p ^ i + padicValNat p c₀.factorial) ≤
            u * (c₀ * ∑ i ∈ Finset.range e, p ^ i + padicValNat p c₀.factorial) :=
          Nat.mul_le_mul_right _ hu2
        have hce : c₀ * e ≤ c₀ * ∑ i ∈ Finset.range e, p ^ i := Nat.mul_le_mul_left c₀ hgeom_e
        have hde : d + e ≤ c₀ * e := by nlinarith
        omega
      have hbd2 := hbd
      rw [hvp_M] at hbd2
      change (padicValNat p (c₀ * k₀).factorial - (padicValNat p c₀.factorial + c₀ * e)) + (a - (d + e)) ≤ a - 1 at hbd2
      omega

private lemma claim2 (n : ℕ) (hn : 0 < n) (σ : Perm (Fin n))
    (hndvd : ¬ OMA.S_mo_42084.centralizerCard σ ∣ (n - 1).factorial) :
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
      (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4) := by
  by_cases hn1 : n = 1
  · subst hn1
    exfalso
    apply hndvd
    have hc : OMA.S_mo_42084.centralizerCard σ = 1 := by
      have h := card_orbit_mul_centralizer σ
      simp at h
      exact h.2
    rw [hc]; simp
  have hn2 : 2 ≤ n := by omega
  by_cases hσ1 : σ = 1
  · left
    refine ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n, ?_⟩
    simp [hσ1]
  have hC_pos : 0 < OMA.S_mo_42084.centralizerCard σ := by
    rw [centralizerCard_eq]
    refine mul_pos (mul_pos (Nat.factorial_pos _) ?_) ?_
    · exact Multiset.prod_pos (fun a ha => by have := Perm.two_le_of_mem_cycleType ha; omega)
    · exact Finset.prod_pos (fun k _ => Nat.factorial_pos _)
  have hC_dvd_nfac : OMA.S_mo_42084.centralizerCard σ ∣ n.factorial := by
    have h := card_orbit_mul_centralizer σ
    exact ⟨(Finset.univ.filter fun g : Perm (Fin n) => g.cycleType = σ.cycleType).card,
      by linarith⟩
  have hexp : ∃ p : ℕ, p.Prime ∧
      padicValNat p (n - 1).factorial < padicValNat p (OMA.S_mo_42084.centralizerCard σ) := by
    by_contra hnone
    push Not at hnone
    apply hndvd
    rw [← Nat.factorization_le_iff_dvd hC_pos.ne' (Nat.factorial_pos _).ne']
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      simpa [Nat.factorization_def _ hp] using hnone p hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rcases hexp with ⟨p, hp_prime, hp_gt⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  have hC_le_nfac : padicValNat p (OMA.S_mo_42084.centralizerCard σ) ≤ padicValNat p n.factorial := by
    rcases hC_dvd_nfac with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      intro hq0; rw [hq0, mul_zero] at hq; exact (Nat.factorial_pos n).ne' hq
    rw [hq, padicValNat.mul hC_pos.ne' hq_ne]
    omega
  have hn_fac_eq : padicValNat p n.factorial = padicValNat p n + padicValNat p (n - 1).factorial := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ, show (n - 1) + 1 = n by omega]
    exact padicValNat.mul hn.ne' (Nat.factorial_pos _).ne'
  set a := padicValNat p n
  have ha_pos : 1 ≤ a := by omega
  have hp_dvd_n : p ∣ n := by
    simpa using (padicValNat_dvd_iff_le hn.ne').mpr ha_pos
  let c : ℕ → ℕ := fun k => if k = 1 then n - σ.cycleType.sum else σ.cycleType.count k
  let T : Finset ℕ := (insert 1 σ.cycleType.toFinset).filter (fun k => 0 < c k)
  have hsum_le : σ.cycleType.sum ≤ n := by
    have h1 := Perm.sum_cycleType σ
    have h2 : σ.support.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ σ.support
    omega
  have htwo : ∀ k ∈ σ.cycleType, 2 ≤ k := fun k hk => Perm.two_le_of_mem_cycleType hk
  have h1_not_mem : 1 ∉ σ.cycleType.toFinset := by
    rw [Multiset.mem_toFinset]
    intro h1; have := htwo 1 h1; omega
  have hT_sum : ∑ k ∈ T, c k * k = n := by
    have hfull : ∑ k ∈ insert 1 σ.cycleType.toFinset, c k * k = n := by
      rw [Finset.sum_insert h1_not_mem]
      simp only [c, ↓reduceIte, mul_one]
      have hsub : ∑ k ∈ σ.cycleType.toFinset, (if k = 1 then n - σ.cycleType.sum else σ.cycleType.count k) * k =
          σ.cycleType.sum := by
        calc ∑ k ∈ σ.cycleType.toFinset, (if k = 1 then n - σ.cycleType.sum else σ.cycleType.count k) * k
            = ∑ k ∈ σ.cycleType.toFinset, σ.cycleType.count k * k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have := htwo k (Multiset.mem_toFinset.mp hk)
              simp [show k ≠ 1 by omega]
          _ = (σ.cycleType.map id).sum := by
              have h := Finset.sum_multiset_map_count σ.cycleType id
              simpa [smul_eq_mul] using h.symm
          _ = σ.cycleType.sum := by simp
      rw [hsub]; omega
    rw [← hfull, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · have : c k = 0 := by omega
      simp [this]
  have hT_pos : ∀ k ∈ T, 1 ≤ k ∧ 1 ≤ c k := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_insert] at hk
    refine ⟨?_, hk.2⟩
    rcases hk.1 with rfl | hk'
    · omega
    · have := htwo k (Multiset.mem_toFinset.mp hk'); omega
  have hC_prod : OMA.S_mo_42084.centralizerCard σ = ∏ k ∈ T, (c k).factorial * k ^ c k := by
    rw [centralizerCard_eq]
    have hfull : (n - σ.cycleType.sum).factorial * σ.cycleType.prod *
        ∏ k ∈ σ.cycleType.toFinset, (σ.cycleType.count k).factorial =
        ∏ k ∈ insert 1 σ.cycleType.toFinset, (c k).factorial * k ^ c k := by
      rw [Finset.prod_insert h1_not_mem]
      simp only [c, ↓reduceIte, one_pow, mul_one]
      have hprod : σ.cycleType.prod = ∏ k ∈ σ.cycleType.toFinset, k ^ σ.cycleType.count k := by
        have hpm := Finset.prod_multiset_map_count σ.cycleType id
        simpa [Multiset.map_id] using hpm
      have hrest : ∏ k ∈ σ.cycleType.toFinset, (if k = 1 then n - σ.cycleType.sum else σ.cycleType.count k).factorial *
          k ^ (if k = 1 then n - σ.cycleType.sum else σ.cycleType.count k) =
          ∏ k ∈ σ.cycleType.toFinset, (σ.cycleType.count k).factorial * k ^ σ.cycleType.count k := by
        refine Finset.prod_congr rfl fun k hk => ?_
        have := htwo k (Multiset.mem_toFinset.mp hk)
        simp [show k ≠ 1 by omega]
      rw [hrest, Finset.prod_mul_distrib, ← hprod]
      ring
    rw [hfull, Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · have : c k = 0 := by omega
      simp [this]
  have hvp_C : padicValNat p (OMA.S_mo_42084.centralizerCard σ) =
      ∑ k ∈ T, (padicValNat p (c k).factorial + c k * padicValNat p k) := by
    rw [hC_prod]
    have hnz : ∀ k ∈ T, (c k).factorial * k ^ c k ≠ 0 := fun k hk =>
      mul_ne_zero (Nat.factorial_ne_zero _)
        (pow_ne_zero _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (hT_pos k hk).1).ne')
    rw [padicValNat_finset_prod T _ hnz]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_ne : k ≠ 0 := (Nat.lt_of_lt_of_le Nat.zero_lt_one (hT_pos k hk).1).ne'
    rw [padicValNat.mul (Nat.factorial_ne_zero _) (pow_ne_zero _ hk_ne), padicValNat.pow]
  have hdiff_le : padicValNat p n.factorial - padicValNat p (OMA.S_mo_42084.centralizerCard σ) ≤ a - 1 := by
    omega
  have hterm_bound : ∀ k₀ ∈ T,
      (padicValNat p (c k₀ * k₀).factorial - (padicValNat p (c k₀).factorial + c k₀ * padicValNat p k₀)) +
        (a - padicValNat p (c k₀ * k₀)) ≤ a - 1 := by
    intro k₀ hk₀
    have hk₀_pos : 1 ≤ k₀ := (hT_pos k₀ hk₀).1
    have hc₀_pos : 1 ≤ c k₀ := (hT_pos k₀ hk₀).2
    have hM_pos : 0 < c k₀ * k₀ := mul_pos hc₀_pos hk₀_pos
    have hM_le : c k₀ * k₀ ≤ n := by
      have hle : c k₀ * k₀ ≤ ∑ k ∈ T, c k * k :=
        Finset.single_le_sum (f := fun k => c k * k) (fun k _ => Nat.zero_le _) hk₀
      linarith
    have hchoose : a - padicValNat p (c k₀ * k₀) ≤ padicValNat p (n.choose (c k₀ * k₀)) :=
      padicValNat_choose_ge p n (c k₀ * k₀) hM_pos hM_le
    let T' := T.erase k₀
    have hT'_sum : ∑ k ∈ T', c k * k = n - c k₀ * k₀ := by
      have hadd := Finset.add_sum_erase T (fun k => c k * k) hk₀
      rw [hT_sum] at hadd
      have := hM_le
      dsimp only [T']
      omega
    have hT'_dvd_rem : (∏ k ∈ T', (c k).factorial * k ^ c k) ∣ (n - c k₀ * k₀).factorial :=
      multiset_prod_factorial_dvd (n - c k₀ * k₀) T' c hT'_sum (fun k hk => (hT_pos k (Finset.mem_of_mem_erase hk)).1)
    have hT'_vp : ∑ k ∈ T', (padicValNat p (c k).factorial + c k * padicValNat p k) ≤
        padicValNat p (n - c k₀ * k₀).factorial := by
      have hnz : ∀ k ∈ T', (c k).factorial * k ^ c k ≠ 0 := fun k hk =>
        mul_ne_zero (Nat.factorial_ne_zero _)
          (pow_ne_zero _ (Nat.lt_of_lt_of_le Nat.zero_lt_one (hT_pos k (Finset.mem_of_mem_erase hk)).1).ne')
      have hprod_ne : (∏ k ∈ T', (c k).factorial * k ^ c k) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnz
      rcases hT'_dvd_rem with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by intro hq0; rw [hq0, mul_zero] at hq; exact (Nat.factorial_pos _).ne' hq
      have hv := congrArg (padicValNat p) hq
      rw [padicValNat.mul hprod_ne hq_ne, padicValNat_finset_prod T' _ hnz] at hv
      have hterm : ∑ k ∈ T', padicValNat p ((c k).factorial * k ^ c k) =
          ∑ k ∈ T', (padicValNat p (c k).factorial + c k * padicValNat p k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 := (hT_pos k (Finset.mem_of_mem_erase hk)).1
        rw [padicValNat.mul (Nat.factorial_ne_zero _) (pow_ne_zero _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1).ne'),
          padicValNat.pow]
      omega
    have hn_choose : n.choose (c k₀ * k₀) * (c k₀ * k₀).factorial * (n - c k₀ * k₀).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hM_le
    have hvn : padicValNat p n.factorial =
        padicValNat p (n.choose (c k₀ * k₀)) + padicValNat p (c k₀ * k₀).factorial +
          padicValNat p (n - c k₀ * k₀).factorial := by
      have hc_ne : n.choose (c k₀ * k₀) ≠ 0 := (Nat.choose_pos hM_le).ne'
      have hv := congrArg (padicValNat p) hn_choose
      rw [padicValNat.mul (mul_ne_zero hc_ne (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
        padicValNat.mul hc_ne (Nat.factorial_ne_zero _)] at hv
      exact hv.symm
    have hC_split : padicValNat p (OMA.S_mo_42084.centralizerCard σ) =
        (padicValNat p (c k₀).factorial + c k₀ * padicValNat p k₀) +
          ∑ k ∈ T', (padicValNat p (c k).factorial + c k * padicValNat p k) := by
      rw [hvp_C, ← Finset.add_sum_erase T _ hk₀]
    have hdvd0 : (c k₀).factorial * k₀ ^ c k₀ ∣ (c k₀ * k₀).factorial :=
      dvd_trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (Nat.dvd_factorial hk₀_pos le_rfl) _))
        (factorial_mul_pow_dvd (c k₀) k₀ hk₀_pos)
    have hvp0 : padicValNat p (c k₀).factorial + c k₀ * padicValNat p k₀ ≤
        padicValNat p (c k₀ * k₀).factorial := by
      rcases hdvd0 with ⟨q, hq⟩
      have hq_ne : q ≠ 0 := by intro hq0; rw [hq0, mul_zero] at hq; exact (Nat.factorial_pos _).ne' hq
      have hnz0 : (c k₀).factorial * k₀ ^ c k₀ ≠ 0 :=
        mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₀_pos).ne')
      have hv := congrArg (padicValNat p) hq
      rw [padicValNat.mul hnz0 hq_ne,
        padicValNat.mul (Nat.factorial_ne_zero _) (pow_ne_zero _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk₀_pos).ne'),
        padicValNat.pow] at hv
      omega
    omega
  have hk_class : ∀ k₀ ∈ T, k₀ = 1 ∨ k₀ = p ∨ (p = 2 ∧ k₀ = 4 ∧ 2 ≤ a) := fun k₀ hk₀ =>
    classify_term p a k₀ (c k₀) ha_pos (hT_pos k₀ hk₀).1 (hT_pos k₀ hk₀).2 (hterm_bound k₀ hk₀)
  by_cases h4 : ∃ k ∈ σ.cycleType, k = 4
  · rcases h4 with ⟨k4, hk4_mem, rfl⟩
    have hk4_T : 4 ∈ T := by
      rw [Finset.mem_filter, Finset.mem_insert]
      refine ⟨Or.inr (Multiset.mem_toFinset.mpr hk4_mem), ?_⟩
      simp only [c, show (4 : ℕ) ≠ 1 by omega, ↓reduceIte]
      exact Multiset.count_pos.mpr hk4_mem
    have hk4_cl := hk_class 4 hk4_T
    have hp2_eq : p = 2 ∧ 2 ≤ a := by
      rcases hk4_cl with h | h | h
      · omega
      · exfalso; subst h; exact absurd hp_prime (by decide)
      · exact ⟨h.1, h.2.2⟩
    right
    refine ⟨?_, ?_⟩
    · have h2a : 2 ≤ padicValNat 2 n := by simpa [a, hp2_eq.1] using hp2_eq.2
      have : 2 ^ 2 ∣ n := (padicValNat_dvd_iff_le hn.ne').mpr h2a
      simpa using this
    · intro k hk
      have hk_T : k ∈ T := by
        rw [Finset.mem_filter, Finset.mem_insert]
        refine ⟨Or.inr (Multiset.mem_toFinset.mpr hk), ?_⟩
        have := htwo k hk
        simp only [c, show k ≠ 1 by omega, ↓reduceIte]
        exact Multiset.count_pos.mpr hk
      have hkc := hk_class k hk_T
      have := htwo k hk
      rcases hkc with h | h | h
      · omega
      · left; rw [h, hp2_eq.1]
      · right; exact h.2.1
  · left
    refine ⟨p, hp_prime, hp_dvd_n, ?_⟩
    intro k hk
    have hk_T : k ∈ T := by
      rw [Finset.mem_filter, Finset.mem_insert]
      refine ⟨Or.inr (Multiset.mem_toFinset.mpr hk), ?_⟩
      have := htwo k hk
      simp only [c, show k ≠ 1 by omega, ↓reduceIte]
      exact Multiset.count_pos.mpr hk
    have hkc := hk_class k hk_T
    have := htwo k hk
    rcases hkc with h | h | h
    · omega
    · exact h
    · exfalso; exact h4 ⟨k, hk, h.2.1⟩

private lemma nonperm_aut_dvd (n : ℕ) (hn : 0 < n) (f : Fin n → Fin n)
    (hnb : ¬ Function.Bijective f) :
    Fintype.card {τ : Perm (Fin n) // (τ : Fin n → Fin n) ∘ f = f ∘ τ} ∣ (n - 1).factorial := by
  classical
  let IsPer : Fin n → Prop := fun x => ∃ k : ℕ, 0 < k ∧ (f^[k]) x = x
  let P : Finset (Fin n) := Finset.univ.filter IsPer
  have hreaches : ∀ x : Fin n, ∃ k : ℕ, (f^[k]) x ∈ P := by
    intro x
    have hnotinj : ¬ Function.Injective (fun k : Fin (n + 1) => (f^[k.val]) x) := by
      intro hinj
      have := Fintype.card_le_of_injective _ hinj
      simp at this
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨i, j, hij, hne⟩
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.val - i.val, by omega, ?_⟩⟩
      rw [← Function.iterate_add_apply, show j.val - i.val + i.val = j.val by omega, hij.symm]
    · refine ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.val - j.val, by omega, ?_⟩⟩
      rw [← Function.iterate_add_apply, show i.val - j.val + j.val = i.val by omega, hij]
  have hP_ne : P.Nonempty := by
    rcases hreaches ⟨0, hn⟩ with ⟨k, hk⟩
    exact ⟨_, hk⟩
  have hP_ne_univ : P ≠ Finset.univ := by
    intro hPu
    apply hnb
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, rfl⟩
    intro y
    have hy : y ∈ P := hPu ▸ Finset.mem_univ y
    rw [Finset.mem_filter] at hy
    rcases hy.2 with ⟨k, hk0, hfk⟩
    refine ⟨(f^[k - 1]) y, ?_⟩
    rw [← Function.iterate_succ_apply' f (k - 1) y, show (k - 1).succ = k by omega, hfk]
  let h : Fin n → ℕ := fun x => Nat.find (hreaches x)
  let π : Fin n → Fin n := fun x => (f^[h x]) x
  have hπ_mem : ∀ x, π x ∈ P := fun x => Nat.find_spec (hreaches x)
  let G : Subgroup (Perm (Fin n)) :=
    { carrier := {τ | (τ : Fin n → Fin n) ∘ f = f ∘ τ}
      one_mem' := rfl
      mul_mem' := by
        intro a b ha hb
        funext x
        simp only [Perm.coe_mul, Function.comp_apply]
        have hb1 : b (f x) = f (b x) := congr_fun hb x
        have ha1 : a (f (b x)) = f (a (b x)) := congr_fun ha (b x)
        rw [hb1, ha1]
      inv_mem' := by
        intro a ha
        funext x
        simp only [Function.comp_apply]
        have harl : ∀ z, a (a⁻¹ z) = z := fun z => by
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.coe_one, id_eq]
        apply a.injective
        rw [harl]
        have ha1 : a (f (a⁻¹ x)) = f (a (a⁻¹ x)) := congr_fun ha (a⁻¹ x)
        rw [harl] at ha1
        exact ha1.symm }
  have hG_card : Fintype.card {τ : Perm (Fin n) // (τ : Fin n → Fin n) ∘ f = f ∘ τ} =
      Fintype.card G := Fintype.card_congr (Equiv.refl _)
  have hG_comm : ∀ (τ : G) (k : ℕ) (x : Fin n), τ.1 ((f^[k]) x) = (f^[k]) (τ.1 x) := by
    intro τ k x
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      exact congrArg (f^[k]) (congr_fun τ.2 x)
  have hG_per : ∀ (τ : G) (x : Fin n), τ.1 x ∈ P ↔ x ∈ P := by
    intro τ x
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, IsPer]
    constructor
    · rintro ⟨k, hk, hfk⟩
      refine ⟨k, hk, τ.1.injective ?_⟩
      rw [hG_comm, hfk]
    · rintro ⟨k, hk, hfk⟩
      refine ⟨k, hk, ?_⟩
      rw [← hG_comm, hfk]
  have hG_h : ∀ (τ : G) (x : Fin n), h (τ.1 x) = h x := by
    intro τ x
    apply le_antisymm
    · apply Nat.find_min'
      have h1 := hπ_mem x
      rw [← hG_per τ] at h1
      rwa [hG_comm] at h1
    · apply Nat.find_min'
      have h1 := hπ_mem (τ.1 x)
      dsimp only [π] at h1
      rw [← hG_comm, hG_per τ] at h1
      exact h1
  have hG_π : ∀ (τ : G) (x : Fin n), π (τ.1 x) = τ.1 (π x) := by
    intro τ x
    dsimp [π]
    rw [hG_h τ x, ← hG_comm]
  let T : Fin n → Finset (Fin n) := fun y => Finset.univ.filter (fun x => x ∉ P ∧ π x = y)
  have hG_T : ∀ (τ : G) (y x : Fin n), τ.1 x ∈ T (τ.1 y) ↔ x ∈ T y := by
    intro τ y x
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hG_per, hG_π]
    exact and_congr_right (fun _ => τ.1.injective.eq_iff)
  have hG_T_card : ∀ (τ : G) (y : Fin n), (T (τ.1 y)).card = (T y).card := by
    intro τ y
    symm
    refine Finset.card_bij (fun x _ => τ.1 x) (fun x hx => (hG_T τ y x).mpr hx)
      (fun x₁ _ x₂ _ h => τ.1.injective h) ?_
    intro z hz
    have hrl : τ.1 (τ.1⁻¹ z) = z := by
      rw [← Perm.mul_apply, mul_inv_cancel, Perm.coe_one, id_eq]
    refine ⟨τ.1⁻¹ z, ?_, hrl⟩
    have := (hG_T τ y (τ.1⁻¹ z)).mp
    rw [hrl] at this
    exact this hz
  let Pd : ℕ → Finset (Fin n) := fun d => P.filter (fun y => (T y).card = d)
  let m : ℕ → ℕ := fun d => (Pd d).card
  have hT_disj : (P : Set (Fin n)).PairwiseDisjoint T := by
    intro y₁ _ y₂ _ hne
    change Disjoint (T y₁) (T y₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hne (hx1.2.symm.trans hx2.2)
  have hT_union : P.biUnion T = Finset.univ \ P := by
    ext x
    simp only [Finset.mem_biUnion, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨y, _, hxP, _⟩
      exact hxP
    · intro hxP
      exact ⟨π x, hπ_mem x, hxP, rfl⟩
  have hsum_P : ∑ y ∈ P, ((T y).card + 1) = n := by
    have h1 : ∑ y ∈ P, (T y).card = (Finset.univ \ P).card := by
      rw [← hT_union, Finset.card_biUnion hT_disj]
    have h2 : (Finset.univ \ P).card + P.card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ]
      have hPle : P.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ P
      simp only [Finset.card_univ, Fintype.card_fin] at hPle ⊢
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, h1, h2]
  have hT_card_le : ∀ y ∈ P, (T y).card ≤ n := fun y _ => by
    have := Finset.card_le_univ (T y)
    simpa [Fintype.card_fin] using this
  have hPd_sum : ∑ d ∈ Finset.range (n + 1), m d * (d + 1) = n := by
    have hPd_disj : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint Pd := by
      intro d₁ _ d₂ _ hne
      change Disjoint (Pd d₁) (Pd d₂)
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Pd, Finset.mem_filter] at hy1 hy2
      exact hne (hy1.2.symm.trans hy2.2)
    have hPd_union : (Finset.range (n + 1)).biUnion Pd = P := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_range, Pd, Finset.mem_filter]
      constructor
      · rintro ⟨d, _, hyP, _⟩; exact hyP
      · intro hyP
        exact ⟨(T y).card, Nat.lt_succ_of_le (hT_card_le y hyP), hyP, rfl⟩
    calc ∑ d ∈ Finset.range (n + 1), m d * (d + 1)
        = ∑ d ∈ Finset.range (n + 1), ∑ y ∈ Pd d, ((T y).card + 1) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          calc m d * (d + 1) = (Pd d).card • (d + 1) := by simp [m]
            _ = ∑ _y ∈ Pd d, (d + 1) := (Finset.sum_const _).symm
            _ = ∑ y ∈ Pd d, ((T y).card + 1) :=
              Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
      _ = ∑ y ∈ (Finset.range (n + 1)).biUnion Pd, ((T y).card + 1) :=
          (Finset.sum_biUnion hPd_disj).symm
      _ = ∑ y ∈ P, ((T y).card + 1) := by rw [hPd_union]
      _ = n := hsum_P
  have hd0_exists : ∃ d₀ ∈ Finset.range (n + 1), 1 ≤ d₀ ∧ 1 ≤ m d₀ := by
    have hdiff_ne : (Finset.univ \ P).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      apply hP_ne_univ
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [h0] at this
      exact Finset.notMem_empty x this
    rcases hdiff_ne with ⟨x₁, hx₁⟩
    rw [Finset.mem_sdiff] at hx₁
    let y₀ := π x₁
    have hy₀ : y₀ ∈ P := hπ_mem x₁
    have hx₁_T : x₁ ∈ T y₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁.2, rfl⟩
    have hd₀_pos : 1 ≤ (T y₀).card := Finset.card_pos.mpr ⟨x₁, hx₁_T⟩
    refine ⟨(T y₀).card, Finset.mem_range.mpr (Nat.lt_succ_of_le (hT_card_le y₀ hy₀)), hd₀_pos, ?_⟩
    exact Finset.card_pos.mpr ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, rfl⟩⟩
  let H_P := (d : Finset.range (n + 1)) → Perm (Pd d.1)
  let φ : G →* H_P :=
    { toFun := fun τ d =>
        { toFun := fun ⟨y, hy⟩ => ⟨τ.1 y, by
            simp only [Pd, Finset.mem_filter] at hy ⊢
            exact ⟨(hG_per τ y).mpr hy.1, (hG_T_card τ y).trans hy.2⟩⟩
          invFun := fun ⟨y, hy⟩ => ⟨τ.1⁻¹ y, by
            simp only [Pd, Finset.mem_filter] at hy ⊢
            have hrl : τ.1 (τ.1⁻¹ y) = y := by
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.coe_one, id_eq]
            have hy1 := (hG_per τ (τ.1⁻¹ y)).mp
            rw [hrl] at hy1
            have hy2 := hG_T_card τ (τ.1⁻¹ y)
            rw [hrl] at hy2
            exact ⟨hy1 hy.1, hy2.symm.trans hy.2⟩⟩
          left_inv := fun ⟨y, _⟩ => Subtype.ext (by
            change (τ.1⁻¹ * τ.1) y = y
            rw [inv_mul_cancel, Perm.coe_one, id_eq])
          right_inv := fun ⟨y, _⟩ => Subtype.ext (by
            change (τ.1 * τ.1⁻¹) y = y
            rw [mul_inv_cancel, Perm.coe_one, id_eq]) }
      map_one' := funext fun _ => Perm.ext fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => funext fun _ => Perm.ext fun _ => Subtype.ext rfl }
  have hrange_dvd : Nat.card φ.range ∣ ∏ d ∈ Finset.range (n + 1), (m d).factorial := by
    have h1 := Subgroup.card_subgroup_dvd_card φ.range
    have h2 : Nat.card H_P = ∏ d ∈ Finset.range (n + 1), (m d).factorial := by
      simp only [H_P, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_perm, Fintype.card_coe]
      have hcoe : (∏ x : Finset.range (n + 1), (m ↑x).factorial) =
          ∏ d ∈ Finset.range (n + 1), (m d).factorial :=
        Finset.prod_coe_sort (Finset.range (n + 1)) (fun d => (m d).factorial)
      rw [hcoe]
    rwa [h2] at h1
  let H_T := (y : P) → Perm (T y.1)
  have hker_fix : ∀ (τ : φ.ker) (y : Fin n), y ∈ P → τ.1.1 y = y := by
    intro τ y hyP
    have hmem : (τ.1 : G) ∈ φ.ker := τ.2
    rw [MonoidHom.mem_ker] at hmem
    have hTle : (T y).card ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hT_card_le y hyP))
    have hev := congrFun (congrArg (fun (f : H_P) => ⇑(f ⟨(T y).card, hTle⟩)) hmem)
      (⟨y, Finset.mem_filter.mpr ⟨hyP, rfl⟩⟩ : Pd (T y).card)
    exact congrArg Subtype.val hev
  let ψ : φ.ker →* H_T :=
    { toFun := fun τ y =>
        { toFun := fun ⟨x, hx⟩ => ⟨(τ.1.1 : Perm (Fin n)) x, by
            have hT1 := (hG_T τ.1 y.1 x).mpr hx
            rwa [hker_fix τ y.1 y.2] at hT1⟩
          invFun := fun ⟨x, hx⟩ => ⟨(τ.1.1 : Perm (Fin n))⁻¹ x, by
            have hrl : (τ.1.1 : Perm (Fin n)) ((τ.1.1 : Perm (Fin n))⁻¹ x) = x := by
              rw [← Perm.mul_apply, mul_inv_cancel, Perm.coe_one, id_eq]
            have hT1 := (hG_T τ.1 y.1 ((τ.1.1 : Perm (Fin n))⁻¹ x)).mp
            rw [hrl, hker_fix τ y.1 y.2] at hT1
            exact hT1 hx⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change ((τ.1.1 : Perm (Fin n))⁻¹ * (τ.1.1 : Perm (Fin n))) x = x
            rw [inv_mul_cancel, Perm.coe_one, id_eq])
          right_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change ((τ.1.1 : Perm (Fin n)) * (τ.1.1 : Perm (Fin n))⁻¹) x = x
            rw [mul_inv_cancel, Perm.coe_one, id_eq]) }
      map_one' := funext fun _ => Perm.ext fun _ => Subtype.ext rfl
      map_mul' := fun _ _ => funext fun _ => Perm.ext fun _ => Subtype.ext rfl }
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    refine Subtype.ext (Subtype.ext (Perm.ext fun x => ?_))
    by_cases hxP : x ∈ P
    · exact (hker_fix a x hxP).trans (hker_fix b x hxP).symm
    · have hy : π x ∈ P := hπ_mem x
      have hxT : x ∈ T (π x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxP, rfl⟩
      have hev := congrFun (congrArg (fun (f : H_T) => ⇑(f ⟨π x, hy⟩)) hab) (⟨x, hxT⟩ : T (π x))
      exact congrArg Subtype.val hev
  have hker_dvd : Nat.card φ.ker ∣ ∏ d ∈ Finset.range (n + 1), (d.factorial) ^ (m d) := by
    have h1 : Nat.card φ.ker ∣ Nat.card H_T := by
      have hrg := Subgroup.card_subgroup_dvd_card ψ.range
      have hcard_eq : Nat.card φ.ker = Nat.card ψ.range := by
        rw [Nat.card_congr (Equiv.ofInjective ψ hψ_inj)]
        rfl
      rwa [← hcard_eq] at hrg
    have h2 : Nat.card H_T = ∏ d ∈ Finset.range (n + 1), (d.factorial) ^ (m d) := by
      simp only [H_T, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_perm, Fintype.card_coe]
      have hcoe : (∏ x : P, (T ↑x).card.factorial) = ∏ y ∈ P, (T y).card.factorial :=
        Finset.prod_coe_sort P (fun y => (T y).card.factorial)
      rw [hcoe]
      have hPd_disj : ((Finset.range (n + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint Pd := by
        intro d₁ _ d₂ _ hne
        change Disjoint (Pd d₁) (Pd d₂)
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [Pd, Finset.mem_filter] at hy1 hy2
        exact hne (hy1.2.symm.trans hy2.2)
      have hPd_union : (Finset.range (n + 1)).biUnion Pd = P := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_range, Pd, Finset.mem_filter]
        constructor
        · rintro ⟨d, _, hyP, _⟩; exact hyP
        · intro hyP; exact ⟨(T y).card, Nat.lt_succ_of_le (hT_card_le y hyP), hyP, rfl⟩
      rw [← hPd_union, Finset.prod_biUnion hPd_disj]
      refine Finset.prod_congr rfl fun d _ => ?_
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun y hy => ?_
      rw [(Finset.mem_filter.mp hy).2]
    rwa [h2] at h1
  have hG_dvd : Fintype.card G ∣ ∏ d ∈ Finset.range (n + 1), (m d).factorial * (d.factorial) ^ (m d) := by
    have hmul_eq : Nat.card φ.range * Nat.card φ.ker = Fintype.card G := by
      classical
      simp only [Nat.card_eq_fintype_card]
      rw [← Fintype.card_prod]
      let rep : φ.range → G := fun y => Classical.choose y.2
      have hrep : ∀ y : φ.range, φ (rep y) = y.1 := fun y => Classical.choose_spec y.2
      refine Fintype.card_congr
        { toFun := fun ⟨y, k⟩ => rep y * k.1
          invFun := fun g =>
            (⟨φ g, g, rfl⟩, ⟨(rep ⟨φ g, g, rfl⟩)⁻¹ * g, by
              rw [MonoidHom.mem_ker, map_mul, map_inv, hrep, inv_mul_cancel]⟩)
          left_inv := fun ⟨y, k⟩ => by
            have hy : (⟨φ (rep y * k.1), rep y * k.1, rfl⟩ : φ.range) = y :=
              Subtype.ext (by
                change φ (rep y * k.1) = y.1
                rw [map_mul, hrep, MonoidHom.mem_ker.mp k.2, mul_one])
            refine Prod.ext hy (Subtype.ext ?_)
            dsimp
            have hrep_eq : rep ⟨φ (rep y * k.1), rep y * k.1, rfl⟩ = rep y := congrArg rep hy
            rw [hrep_eq]
            simp
          right_inv := fun g => by
            dsimp
            simp }
    rw [Finset.prod_mul_distrib, ← hmul_eq]
    exact mul_dvd_mul hrange_dvd hker_dvd
  rcases hd0_exists with ⟨d₀, hd₀_mem, hd₀_ge1, hm₀_ge1⟩
  let M := m d₀
  have hM_le : M ≤ n := by
    have h1 : M * (d₀ + 1) ≤ ∑ d ∈ Finset.range (n + 1), m d * (d + 1) :=
      Finset.single_le_sum (f := fun d => m d * (d + 1)) (fun d _ => Nat.zero_le _) hd₀_mem
    rw [hPd_sum] at h1
    nlinarith
  have hn_dvd_M : n ∣ M.factorial * n.choose M := by
    have h1 : M * n.choose M = n * (n - 1).choose (M - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (M - 1)
      rw [show (n - 1) + 1 = n by omega, show (M - 1) + 1 = M by omega] at h
      calc M * n.choose M = n.choose M * M := mul_comm _ _
        _ = n * (n - 1).choose (M - 1) := h.symm
    have hM_dvd : M ∣ M.factorial := Nat.dvd_factorial hm₀_ge1 le_rfl
    exact dvd_trans ⟨(n - 1).choose (M - 1), h1⟩ (Nat.mul_dvd_mul_right hM_dvd _)
  let R := (Finset.range (n + 1)).erase d₀
  have hR_sum : ∑ d ∈ R, m d * (d + 1) + M * d₀ = n - M := by
    have h1 := Finset.add_sum_erase (Finset.range (n + 1)) (fun d => m d * (d + 1)) hd₀_mem
    rw [hPd_sum] at h1
    have h2 : m d₀ * (d₀ + 1) = m d₀ * d₀ + m d₀ := by ring
    rw [h2] at h1
    have hM_le' : m d₀ ≤ n := hM_le
    dsimp only [R, M]
    omega
  have hR_dvd : (∏ d ∈ R, (m d).factorial * (d.factorial) ^ (m d)) * (M.factorial * (d₀.factorial) ^ M) ∣
      (n - M).factorial := by
    have h1 : ∀ d ∈ R, (m d).factorial * (d.factorial) ^ (m d) ∣ (m d * (d + 1)).factorial := by
      intro d _
      have hd_dvd : d.factorial ∣ (d + 1).factorial := by
        rw [Nat.factorial_succ]
        exact dvd_mul_left _ _
      exact dvd_trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hd_dvd _))
        (factorial_mul_pow_dvd (m d) (d + 1) (by omega))
    have h2 : (∏ d ∈ R, (m d).factorial * (d.factorial) ^ (m d)) ∣ (∑ d ∈ R, m d * (d + 1)).factorial :=
      dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ h1) (finset_prod_factorial_dvd R (fun d => m d * (d + 1)))
    have h3 : M.factorial * (d₀.factorial) ^ M ∣ (M * d₀).factorial :=
      factorial_mul_pow_dvd M d₀ hd₀_ge1
    have h4 : (∑ d ∈ R, m d * (d + 1)).factorial * (M * d₀).factorial ∣ (n - M).factorial := by
      rw [← hR_sum]
      exact Nat.factorial_mul_factorial_dvd_factorial_add _ _
    exact dvd_trans (Nat.mul_dvd_mul h2 h3) h4
  have hP_split : ∏ d ∈ Finset.range (n + 1), (m d).factorial * (d.factorial) ^ (m d) =
      (M.factorial * (d₀.factorial) ^ M) * ∏ d ∈ R, (m d).factorial * (d.factorial) ^ (m d) :=
    (Finset.mul_prod_erase (Finset.range (n + 1)) _ hd₀_mem).symm
  have hn_P_dvd : n * (∏ d ∈ Finset.range (n + 1), (m d).factorial * (d.factorial) ^ (m d)) ∣
      n * (n - 1).factorial := by
    have hnfac : n.choose M * M.factorial * (n - M).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hM_le
    have hnf_eq : n * (n - 1).factorial = n.factorial := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ, show (n - 1) + 1 = n by omega]
    rw [hnf_eq, ← hnfac, hP_split]
    calc n * (M.factorial * d₀.factorial ^ M * ∏ d ∈ R, (m d).factorial * d.factorial ^ m d)
        ∣ (M.factorial * n.choose M) *
            ((∏ d ∈ R, (m d).factorial * d.factorial ^ m d) * (M.factorial * d₀.factorial ^ M)) := by
          rw [mul_comm (∏ d ∈ R, _)]
          exact Nat.mul_dvd_mul_right hn_dvd_M _
      _ ∣ (M.factorial * n.choose M) * (n - M).factorial := Nat.mul_dvd_mul_left _ hR_dvd
      _ = n.choose M * M.factorial * (n - M).factorial := by ring
  have hP_dvd : (∏ d ∈ Finset.range (n + 1), (m d).factorial * (d.factorial) ^ (m d)) ∣ (n - 1).factorial :=
    (Nat.mul_dvd_mul_iff_left hn).mp hn_P_dvd
  rw [hG_card]
  exact dvd_trans hG_dvd hP_dvd

private lemma perm_comm_dvd (n : ℕ) (hn : 0 < n) (σ : Perm (Fin n))
    (hclass : (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
      (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4)) :
    n ∣ Fintype.card {g : Fin n → Fin n // (σ : Fin n → Fin n) ∘ g = g ∘ σ} := by
  classical
  by_cases hσ1 : σ = 1
  · subst hσ1
    have heq : Fintype.card {g : Fin n → Fin n // ((1 : Perm (Fin n)) : Fin n → Fin n) ∘ g = g ∘ (1 : Perm (Fin n))} =
        n ^ n := by
      have h1 : Fintype.card {g : Fin n → Fin n // ((1 : Perm (Fin n)) : Fin n → Fin n) ∘ g = g ∘ (1 : Perm (Fin n))} =
          Fintype.card (Fin n → Fin n) := by
        refine Fintype.card_congr ?_
        refine ⟨fun g => g.1, fun g => ⟨g, rfl⟩, fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
      rw [h1, Fintype.card_fun, Fintype.card_fin]
    rw [heq]
    exact dvd_pow_self n hn.ne'
  have hne_ct : σ.cycleType ≠ 0 := by
    intro h0; apply hσ1; exact Perm.cycleType_eq_zero.mp h0
  have hcf_ne : σ.cycleFactorsFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0; apply hne_ct; rw [Perm.cycleType_def, h0]; simp
  have hex_c : ∃ c ∈ σ.cycleFactorsFinset, σ ^ c.support.card = 1 := by
    rcases hclass with ⟨p, _, _, hp⟩ | ⟨_, h24⟩
    · rcases hcf_ne with ⟨c, hc⟩
      have hct : c.support.card ∈ σ.cycleType := by
        rw [Perm.cycleType_def]
        exact Multiset.mem_map.mpr ⟨c, hc, rfl⟩
      have hcp : c.support.card = p := hp _ hct
      refine ⟨c, hc, ?_⟩
      rw [← orderOf_dvd_iff_pow_eq_one, ← Perm.lcm_cycleType]
      exact Multiset.lcm_dvd.mpr fun k hk => by rw [hp k hk, hcp]
    · by_cases h4 : 4 ∈ σ.cycleType
      · rw [Perm.cycleType_def] at h4
        rcases Multiset.mem_map.mp h4 with ⟨c, hc, hc4⟩
        change c.support.card = 4 at hc4
        refine ⟨c, hc, ?_⟩
        rw [← orderOf_dvd_iff_pow_eq_one, ← Perm.lcm_cycleType, hc4]
        exact Multiset.lcm_dvd.mpr fun k hk => by
          rcases h24 k hk with rfl | rfl <;> norm_num
      · rcases hcf_ne with ⟨c, hc⟩
        have hct : c.support.card ∈ σ.cycleType := by
          rw [Perm.cycleType_def]
          exact Multiset.mem_map.mpr ⟨c, hc, rfl⟩
        have hc2 : c.support.card = 2 := by
          rcases h24 _ hct with h | h
          · exact h
          · exfalso; exact h4 (h ▸ hct)
        refine ⟨c, hc, ?_⟩
        rw [← orderOf_dvd_iff_pow_eq_one, ← Perm.lcm_cycleType, hc2]
        exact Multiset.lcm_dvd.mpr fun k hk => by
          rcases h24 k hk with rfl | rfl
          · exact dvd_rfl
          · exfalso; exact h4 hk
  rcases hex_c with ⟨c, hc_mem, hpow⟩
  have hc_cyc : c.IsCycle := (Perm.mem_cycleFactorsFinset_iff.mp hc_mem).1
  have hc_agree : ∀ x ∈ c.support, σ x = c x := by
    intro x hx
    exact ((Perm.mem_cycleFactorsFinset_iff.mp hc_mem).2 x hx).symm
  rcases hc_cyc.nonempty_support with ⟨x₀, hx₀⟩
  set k := c.support.card
  have hk_pos : 0 < k := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have hc_sup_inv : ∀ x ∈ c.support, c x ∈ c.support := by
    intro x hx
    rw [Perm.mem_support]
    intro hfix
    exact (Perm.mem_support.mp hx) (c.injective hfix)
  have hσ_sup_inv : ∀ x, x ∈ c.support ↔ σ x ∈ c.support := by
    intro x
    constructor
    · intro hx; rw [hc_agree x hx]; exact hc_sup_inv x hx
    · intro hsx
      by_contra hx
      have hcfix : c x = x := Perm.notMem_support.mp hx
      have hc_inv : c⁻¹ (σ x) ∈ c.support := by
        rw [Perm.mem_support]
        intro hfix
        apply Perm.mem_support.mp hsx
        have := congrArg c hfix
        simpa using this
      have := (Perm.mem_cycleFactorsFinset_iff.mp hc_mem).2 (σ x) hsx
      have hinv : c⁻¹ (σ x) = x := σ.injective (by
        have h1 : σ (c⁻¹ (σ x)) = c (c⁻¹ (σ x)) := hc_agree _ hc_inv
        have hcc : c (c⁻¹ (σ x)) = σ x := by
          rw [← Perm.mul_apply, mul_inv_cancel]; rfl
        rw [hcc] at h1
        exact h1)
      rw [← hinv] at hx
      exact hx hc_inv
  have hpow_c_eq : ∀ j : ℕ, (σ ^ j) x₀ = (c ^ j) x₀ ∧ (c ^ j) x₀ ∈ c.support := by
    intro j
    induction j with
    | zero => exact ⟨rfl, hx₀⟩
    | succ j ih =>
      rw [pow_succ', Perm.coe_mul, Function.comp_apply, pow_succ', Perm.coe_mul, Function.comp_apply]
      rw [ih.1, hc_agree _ ih.2]
      exact ⟨rfl, hc_sup_inv _ ih.2⟩
  have hord_c : orderOf c = k := hc_cyc.orderOf
  have hpow_c_k : c ^ k = 1 := hord_c ▸ pow_orderOf_eq_one c
  have hex_j : ∀ x, x ∈ c.support → ∃ j : ℕ, (σ ^ j) x₀ = x := by
    intro x hx
    rcases hc_cyc.exists_pow_eq (Perm.mem_support.mp hx₀) (Perm.mem_support.mp hx) with ⟨j, hj⟩
    exact ⟨j, (hpow_c_eq j).1.trans hj⟩
  let idx : ∀ x, x ∈ c.support → ℕ := fun x hx => Nat.find (hex_j x hx)
  have hidx_spec : ∀ x (hx : x ∈ c.support), (σ ^ idx x hx) x₀ = x := fun x hx =>
    Nat.find_spec (hex_j x hx)
  have hpow_inj : ∀ i j : ℕ, (σ ^ i) x₀ = (σ ^ j) x₀ → ∀ y : Fin n, (σ ^ i) y = (σ ^ j) y := by
    intro i j hij y
    have hij_c : (c ^ i) x₀ = (c ^ j) x₀ := by
      rw [← (hpow_c_eq i).1, ← (hpow_c_eq j).1, hij]
    have hpow_mod : ∀ a b : ℕ, a ≤ b → (c ^ a) x₀ = (c ^ b) x₀ → c ^ (b - a) = 1 := by
      intro a b hab heq
      have hfix : (c ^ (b - a)) x₀ = x₀ := by
        apply (c ^ a).injective
        rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega, heq]
      refine Perm.ext fun z => ?_
      by_cases hz : z ∈ c.support
      · rcases hc_cyc.exists_pow_eq (Perm.mem_support.mp hx₀) (Perm.mem_support.mp hz) with ⟨m, rfl⟩
        rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hfix]
        simp
      · have hz_fix : c z = z := Perm.notMem_support.mp hz
        clear heq hfix
        induction (b - a) with
        | zero => simp
        | succ t iht => rw [pow_succ', Perm.coe_mul, Function.comp_apply, iht, Perm.coe_one, id_eq, hz_fix]
    have hmod_eq : c ^ i = c ^ j := by
      rcases le_total i j with hij_le | hji_le
      · have h1 := hpow_mod i j hij_le hij_c
        rw [show j = i + (j - i) by omega, pow_add, h1, mul_one]
      · have h1 := hpow_mod j i hji_le hij_c.symm
        rw [show i = j + (i - j) by omega, pow_add, h1, mul_one]
    have hord_dvd : (k : ℤ) ∣ ((i : ℤ) - j) := by
      have : (c ^ ((i : ℤ) - j)) = 1 := by
        rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, hmod_eq, mul_inv_cancel]
      have h1 : (orderOf c : ℤ) ∣ ((i : ℤ) - j) := orderOf_dvd_iff_zpow_eq_one.mpr this
      rwa [hord_c] at h1
    have hσ_eq : σ ^ i = σ ^ j := by
      have hpow_k_z : (σ : Perm (Fin n)) ^ (k : ℤ) = 1 := by simpa using hpow
      have h1 : (σ ^ ((i : ℤ) - j)) = 1 := by
        rcases hord_dvd with ⟨q, hq⟩
        rw [hq, zpow_mul, hpow_k_z, one_zpow]
      have h2 : (σ ^ (i : ℤ)) * (σ ^ (j : ℤ))⁻¹ = 1 := by
        simpa [sub_eq_add_neg, zpow_add, zpow_neg] using h1
      have h3 : (σ ^ (i : ℤ)) = (σ ^ (j : ℤ)) := eq_of_mul_inv_eq_one h2
      simpa using h3
    rw [hσ_eq]
  -- Define equivalence between {g // σ ∘ g = g ∘ σ} and Fin n × {g // σ ∘ g = g ∘ σ ∧ g x₀ = ⟨0, hn⟩}
  let A := {g : Fin n → Fin n // (σ : Fin n → Fin n) ∘ g = g ∘ σ}
  let B := {g : Fin n → Fin n // (σ : Fin n → Fin n) ∘ g = g ∘ σ ∧ g x₀ = ⟨0, hn⟩}
  let shift (g : Fin n → Fin n) (y : Fin n) : Fin n → Fin n := fun x =>
    if hx : x ∈ c.support then (σ ^ idx x hx) y else g x
  have hshift_comm : ∀ (g : Fin n → Fin n), ((σ : Fin n → Fin n) ∘ g = g ∘ σ) →
      ∀ (y : Fin n), (σ : Fin n → Fin n) ∘ shift g y = shift g y ∘ σ := by
    intro g hg y
    funext x
    simp only [Function.comp_apply, shift]
    by_cases hx : x ∈ c.support
    · have hsx : σ x ∈ c.support := (hσ_sup_inv x).mp hx
      rw [dif_pos hx, dif_pos hsx]
      have h1 : (σ ^ (idx x hx + 1)) x₀ = (σ ^ idx (σ x) hsx) x₀ := by
        rw [pow_succ', Perm.coe_mul, Function.comp_apply, hidx_spec x hx, hidx_spec (σ x) hsx]
      have h2 := hpow_inj (idx x hx + 1) (idx (σ x) hsx) h1 y
      simpa [pow_succ', Perm.coe_mul, Function.comp_apply] using h2
    · have hsx : σ x ∉ c.support := fun h => hx ((hσ_sup_inv x).mpr h)
      rw [dif_neg hx, dif_neg hsx]
      exact congr_fun hg x
  have hshift_x0 : ∀ g y, shift g y x₀ = y := by
    intro g y
    dsimp [shift]
    rw [dif_pos hx₀]
    have h0 : idx x₀ hx₀ = 0 := by
      rw [Nat.find_eq_zero]
      rfl
    rw [h0, pow_zero, Perm.coe_one, id_eq]
  have hshift_rec : ∀ (g : Fin n → Fin n), ((σ : Fin n → Fin n) ∘ g = g ∘ σ) →
      shift g (g x₀) = g := by
    intro g hg
    funext x
    dsimp [shift]
    split_ifs with hx
    · have hiter : ∀ (j : ℕ) (z : Fin n), g ((σ ^ j) z) = (σ ^ j) (g z) := by
        intro j z
        induction j with
        | zero => rfl
        | succ j ih =>
          simp only [pow_succ', Perm.coe_mul, Function.comp_apply]
          have hgx : g (σ ((σ ^ j) z)) = σ (g ((σ ^ j) z)) := (congr_fun hg ((σ ^ j) z)).symm
          rw [hgx, ih]
      rw [← hiter, hidx_spec x hx]
    · rfl
  have hshift_idem : ∀ g y₁ y₂, shift (shift g y₁) y₂ = shift g y₂ := by
    intro g y₁ y₂
    funext x
    dsimp [shift]
    split_ifs <;> rfl
  have hequiv : A ≃ Fin n × B :=
    { toFun := fun g => (g.1 x₀, ⟨shift g.1 ⟨0, hn⟩, hshift_comm g.1 g.2 ⟨0, hn⟩, hshift_x0 g.1 ⟨0, hn⟩⟩)
      invFun := fun ⟨y, g⟩ => ⟨shift g.1 y, hshift_comm g.1 g.2.1 y⟩
      left_inv := fun g => Subtype.ext (funext fun x => by
        change shift (shift g.1 ⟨0, hn⟩) (g.1 x₀) x = g.1 x
        rw [hshift_idem, hshift_rec g.1 g.2])
      right_inv := fun ⟨y, g⟩ => by
        refine Prod.ext (hshift_x0 g.1 y) (Subtype.ext ?_)
        funext x
        change shift (shift g.1 y) ⟨0, hn⟩ x = g.1 x
        have h1 : shift g.1 ⟨0, hn⟩ = g.1 := by
          calc shift g.1 ⟨0, hn⟩ = shift g.1 (g.1 x₀) := by rw [g.2.2]
            _ = g.1 := hshift_rec g.1 g.2.1
        rw [hshift_idem, h1] }
  rw [Fintype.card_congr hequiv, Fintype.card_prod, Fintype.card_fin]
  exact dvd_mul_right _ _

private structure EndFn (n : ℕ) where
  fn : Fin n → Fin n

private lemma EndFn.ext {n : ℕ} {a b : EndFn n} (h : a.fn = b.fn) : a = b := by
  cases a; cases b; cases h; rfl

private instance (n : ℕ) : Fintype (EndFn n) :=
  Fintype.ofEquiv (Fin n → Fin n) ⟨EndFn.mk, EndFn.fn, fun _ => rfl, fun ⟨_⟩ => rfl⟩

private instance (n : ℕ) : MulAction (Perm (Fin n)) (EndFn n) where
  smul τ f := ⟨fun x => τ (f.fn (τ⁻¹ x))⟩
  one_smul f := EndFn.ext (by funext x; rfl)
  mul_smul τ₁ τ₂ f := EndFn.ext (by
    funext x
    change τ₁ (τ₂ (f.fn ((τ₁ * τ₂)⁻¹ x))) = τ₁ (τ₂ (f.fn (τ₂⁻¹ (τ₁⁻¹ x))))
    rw [mul_inv_rev, Perm.coe_mul, Function.comp_apply])

end OMA.P_mo_42084

open OMA.P_mo_42084

theorem OMA.solution : type_of% @OMA.S_mo_42084.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    classical
    let α := EndFn n
    let G := Perm (Fin n)
    let c : α → ℕ := fun f => Fintype.card {g : Fin n → Fin n // f.fn ∘ g = g ∘ f.fn}
    have hcp_eq : OMA.S_mo_42084.cp n = ∑ f : α, c f := by
      unfold OMA.S_mo_42084.cp
      have h1 : {fg : (Fin n → Fin n) × (Fin n → Fin n) // fg.1 ∘ fg.2 = fg.2 ∘ fg.1} ≃
          (f : α) × {g : Fin n → Fin n // f.fn ∘ g = g ∘ f.fn} :=
        ⟨fun ⟨⟨f, g⟩, h⟩ => ⟨⟨f⟩, ⟨g, h⟩⟩, fun ⟨⟨f⟩, ⟨g, h⟩⟩ => ⟨⟨f, g⟩, h⟩,
          fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨⟨_⟩, ⟨_, _⟩⟩ => rfl⟩
      rw [Fintype.card_congr h1, Fintype.card_sigma]
    have hc_conj : ∀ (τ : G) (f : α), c (τ • f) = c f := by
      intro τ f
      have hrl : ∀ x, τ (τ⁻¹ x) = x := fun x => by
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.coe_one, id_eq]
      have hlr : ∀ x, τ⁻¹ (τ x) = x := fun x => by
        rw [← Perm.mul_apply, inv_mul_cancel, Perm.coe_one, id_eq]
      refine Fintype.card_congr ?_
      refine ⟨fun ⟨g, hg⟩ => ⟨fun x => τ⁻¹ (g (τ x)), ?_⟩,
        fun ⟨g, hg⟩ => ⟨fun x => τ (g (τ⁻¹ x)), ?_⟩, ?_, ?_⟩
      · funext x
        have hg1 := congr_fun hg (τ x)
        simp only [HSMul.hSMul, SMul.smul, Function.comp_apply] at hg1 ⊢
        rw [hlr] at hg1
        apply τ.injective
        rw [hrl, hg1]
      · funext x
        have hg1 := congr_fun hg (τ⁻¹ x)
        simp only [HSMul.hSMul, SMul.smul, Function.comp_apply] at hg1 ⊢
        simp only [hlr, hg1]
      · intro ⟨g, _⟩; exact Subtype.ext (funext fun x => by simp [hrl])
      · intro ⟨g, _⟩; exact Subtype.ext (funext fun x => by simp [hlr])
    let R := MulAction.orbitRel G α
    have hsum_quot : ∑ f : α, c f =
        ∑ q : Quotient R, Fintype.card (MulAction.orbit G (Quotient.out q)) * c (Quotient.out q) := by
      have hfib : ∑ f : α, c f = ∑ q : Quotient R, ∑ f : {f : α // Quotient.mk R f = q}, c f.1 := by
        simpa using (Fintype.sum_fiberwise (fun f : α => Quotient.mk R f) c).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hconst : ∀ f : {f : α // Quotient.mk R f = q}, c f.1 = c (Quotient.out q) := by
        rintro ⟨f, hf⟩
        have hrel : R f (Quotient.out q) := Quotient.exact (hf.trans (Quotient.out_eq q).symm)
        rcases (MulAction.orbitRel_apply (G := G) (a := f) (b := Quotient.out q)).mp hrel with ⟨τ, hτ⟩
        change c f = c (Quotient.out q)
        rw [← hτ, hc_conj]
      have hsum_c : ∑ f : {f : α // Quotient.mk R f = q}, c f.1 =
          Fintype.card {f : α // Quotient.mk R f = q} * c (Quotient.out q) := by
        rw [Finset.sum_congr rfl (fun f _ => hconst f), Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hcard_orb : Fintype.card {f : α // Quotient.mk R f = q} =
          Fintype.card (MulAction.orbit G (Quotient.out q)) := by
        refine Fintype.card_congr ?_
        refine ⟨fun ⟨f, hf⟩ => ⟨f, by
            rw [MulAction.mem_orbit_iff]
            have hrel : R f (Quotient.out q) := Quotient.exact (hf.trans (Quotient.out_eq q).symm)
            exact (MulAction.orbitRel_apply (G := G) (a := f) (b := Quotient.out q)).mp hrel⟩,
          fun ⟨f, hf⟩ => ⟨f, by
            rw [MulAction.mem_orbit_iff] at hf
            exact (Quotient.sound ((MulAction.orbitRel_apply (G := G) (a := f) (b := Quotient.out q)).mpr hf)).trans
              (Quotient.out_eq q)⟩,
          fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
      rw [hsum_c, hcard_orb]
    rw [hcp_eq, hsum_quot]
    refine Finset.dvd_sum fun q _ => ?_
    set f := Quotient.out q
    have horb_stab : Fintype.card (MulAction.orbit G f) * Fintype.card (MulAction.stabilizer G f) =
        n.factorial := by
      have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G f
      simpa [G, Fintype.card_perm, Fintype.card_fin] using h
    have hstab_eq : Fintype.card (MulAction.stabilizer G f) =
        Fintype.card {τ : Perm (Fin n) // (τ : Fin n → Fin n) ∘ f.fn = f.fn ∘ τ} := by
      refine Fintype.card_congr ?_
      refine ⟨fun ⟨τ, hτ⟩ => ⟨τ, ?_⟩, fun ⟨τ, hτ⟩ => ⟨τ, ?_⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
      · rw [MulAction.mem_stabilizer_iff] at hτ
        funext x
        have hx := congr_fun (congrArg EndFn.fn hτ) (τ x)
        simp only [HSMul.hSMul, SMul.smul] at hx
        have hlr : τ⁻¹ (τ x) = x := by rw [← Perm.mul_apply, inv_mul_cancel, Perm.coe_one, id_eq]
        rw [hlr] at hx
        exact hx
      · rw [MulAction.mem_stabilizer_iff]
        apply EndFn.ext
        funext x
        have hx := congr_fun hτ (τ⁻¹ x)
        simp only [Function.comp_apply] at hx
        change τ (f.fn (τ⁻¹ x)) = f.fn x
        have hrl : τ (τ⁻¹ x) = x := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.coe_one, id_eq]
        rw [hx, hrl]
    have hdvd_stab : Fintype.card (MulAction.stabilizer G f) ∣ (n - 1).factorial * c f := by
      rw [hstab_eq]
      by_cases hbij : Function.Bijective f.fn
      · let σ : Perm (Fin n) := Equiv.ofBijective f.fn hbij
        have hσ_coe : (σ : Fin n → Fin n) = f.fn := rfl
        have hstab_cent : Fintype.card {τ : Perm (Fin n) // (τ : Fin n → Fin n) ∘ f.fn = f.fn ∘ τ} =
            OMA.S_mo_42084.centralizerCard σ := by
          refine Fintype.card_congr ?_
          refine ⟨fun ⟨τ, hτ⟩ => ⟨τ, ?_⟩, fun ⟨τ, hτ⟩ => ⟨τ, ?_⟩, fun ⟨_, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
          · exact Perm.ext fun x => congr_fun hτ x
          · exact funext fun x => Perm.ext_iff.mp hτ x
        rw [hstab_cent]
        by_cases hdvd : OMA.S_mo_42084.centralizerCard σ ∣ (n - 1).factorial
        · exact dvd_mul_of_dvd_left hdvd _
        · have hcl := claim2 n hn σ hdvd
          have hnc := perm_comm_dvd n hn σ hcl
          have hcf_eq : c f = Fintype.card {g : Fin n → Fin n // (σ : Fin n → Fin n) ∘ g = g ∘ σ} := rfl
          rw [hcf_eq]
          have hcent_dvd_nfac : OMA.S_mo_42084.centralizerCard σ ∣ n.factorial := by
            rw [← hstab_cent, ← hstab_eq]
            exact ⟨Fintype.card (MulAction.orbit G f), by linarith⟩
          have hn_fac : n.factorial = (n - 1).factorial * n := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ, show (n - 1) + 1 = n by omega, mul_comm]
          rw [hn_fac] at hcent_dvd_nfac
          exact dvd_trans hcent_dvd_nfac (Nat.mul_dvd_mul_left _ hnc)
      · exact dvd_mul_of_dvd_left (nonperm_aut_dvd n hn f.fn hbij) _
    rcases hdvd_stab with ⟨k, hk⟩
    have hn_fac : n.factorial = n * (n - 1).factorial := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ, show (n - 1) + 1 = n by omega]
    have hmul : Fintype.card (MulAction.orbit G f) * c f * (n - 1).factorial =
        (n * k) * (n - 1).factorial := by
      calc Fintype.card (MulAction.orbit G f) * c f * (n - 1).factorial
          = Fintype.card (MulAction.orbit G f) * ((n - 1).factorial * c f) := by ring
        _ = Fintype.card (MulAction.orbit G f) * (Fintype.card (MulAction.stabilizer G f) * k) := by rw [hk]
        _ = (Fintype.card (MulAction.orbit G f) * Fintype.card (MulAction.stabilizer G f)) * k := by ring
        _ = n.factorial * k := by rw [horb_stab]
        _ = (n * k) * (n - 1).factorial := by rw [hn_fac]; ring
    exact ⟨k, Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) hmul⟩
  · exact claim2
