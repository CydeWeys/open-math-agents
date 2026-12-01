import OMAStatements.S_mo_236908

/-!
# Proof of mo-236908 (Global ℤ-order in ℚ[G] localizing to maximal ℤ_p-orders on S and ℤ_p[G] off S)
-/

namespace OMA.P_mo_236908

open OMA.S_mo_236908

private lemma nat_dvd_of_padic_dvd (p : ℕ) [hp : Fact p.Prime] {k : ℤ}
    (hdvd : (p : ℤ_[p]) ∣ (k : ℤ_[p])) : (p : ℤ) ∣ k := by
  have hmap := map_dvd (PadicInt.toZModPow 1) hdvd
  have hp0 : PadicInt.toZModPow 1 (p : ℤ_[p]) = 0 := by
    rw [map_natCast, pow_one, ZMod.natCast_self]
  rw [hp0, zero_dvd_iff, map_intCast, pow_one] at hmap
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k p).1 hmap

private lemma isUnit_padicInt_of_not_dvd (p : ℕ) [hp : Fact p.Prime] {k : ℕ}
    (hk : ¬ p ∣ k) : IsUnit (k : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  have hle : ‖(k : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
  by_contra hne
  have hlt : ‖(k : ℤ_[p])‖ < 1 := lt_of_le_of_ne hle hne
  rw [PadicInt.norm_lt_one_iff_dvd] at hlt
  have hzd := nat_dvd_of_padic_dvd p (k := (k : ℤ)) hlt
  exact hk (Int.natCast_dvd_natCast.1 hzd)

private lemma padicInt_mul_inv_mem (p : ℕ) [hp : Fact p.Prime] {k : ℕ}
    (hk : ¬ p ∣ k) (x : ℚ_[p]) (hx : ∃ z : ℤ_[p], (z : ℚ_[p]) = (k : ℚ_[p]) * x) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = x := by
  rcases hx with ⟨z, hz⟩
  obtain ⟨u, hu⟩ := isUnit_padicInt_of_not_dvd p hk
  refine ⟨(↑u⁻¹ : ℤ_[p]) * z, ?_⟩
  have hu' : ((u : ℤ_[p]) : ℚ_[p]) = (k : ℚ_[p]) := by
    have := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hu
    simpa using this
  have hkne : (k : ℚ_[p]) ≠ 0 := by
    intro h0
    rw [Nat.cast_eq_zero] at h0
    exact hk (h0 ▸ dvd_zero p)
  have hmul : ((↑u⁻¹ : ℤ_[p]) : ℚ_[p]) * ((u : ℤ_[p]) : ℚ_[p]) = 1 := by
    calc ((↑u⁻¹ : ℤ_[p]) : ℚ_[p]) * ((u : ℤ_[p]) : ℚ_[p])
        = (((↑u⁻¹ * (u : ℤ_[p]) : ℤ_[p])) : ℚ_[p]) := by push_cast; rfl
      _ = (((↑(u⁻¹ * u) : ℤ_[p])) : ℚ_[p]) := by rw [Units.val_mul]
      _ = 1 := by rw [inv_mul_cancel]; simp
  calc (((↑u⁻¹ : ℤ_[p]) * z : ℤ_[p]) : ℚ_[p])
      = ((↑u⁻¹ : ℤ_[p]) : ℚ_[p]) * (z : ℚ_[p]) := by push_cast; rfl
    _ = ((u : ℤ_[p]) : ℚ_[p])⁻¹ * ((k : ℚ_[p]) * x) := by
      rw [hz, eq_inv_of_mul_eq_one_left hmul]
    _ = (k : ℚ_[p])⁻¹ * ((k : ℚ_[p]) * x) := by rw [hu']
    _ = x := inv_mul_cancel_left₀ hkne x

private lemma rat_int_of_sq_mul_and_padic (N : ℕ) (S : Finset ℕ)
    (hN_fac : ∀ p, p.Prime → p ∣ N → p ∈ S)
    (r : ℚ) (hsq : ∃ m : ℤ, (m : ℚ) = ((N : ℚ) ^ 2) * r)
    (hpad : ∀ (p : ℕ) [Fact p.Prime], p ∈ S →
      ∃ z : ℤ_[p], (z : ℚ_[p]) = (N : ℚ_[p]) * (r : ℚ_[p])) :
    ∃ k : ℤ, (k : ℚ) = (N : ℚ) * r := by
  set q : ℚ := (N : ℚ) * r
  rcases hsq with ⟨m, hm⟩
  have hNq : (N : ℚ) * q = (m : ℚ) := by
    dsimp [q]
    calc (N : ℚ) * ((N : ℚ) * r) = (N : ℚ) ^ 2 * r := by ring
      _ = (m : ℚ) := hm.symm
  have hden_dvd_N : q.den ∣ N := by
    have h1 : ((N : ℤ) * q.num : ℚ) = (m : ℚ) * (q.den : ℚ) := by
      have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
      have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := by
        conv_lhs => lhs; rw [← Rat.num_div_den q]
        exact div_mul_cancel₀ _ hden0
      calc ((N : ℤ) * q.num : ℚ)
          = (N : ℚ) * (q.num : ℚ) := by push_cast; rfl
        _ = (N : ℚ) * (q * (q.den : ℚ)) := by rw [hq_mul]
        _ = ((N : ℚ) * q) * (q.den : ℚ) := by ring
        _ = (m : ℚ) * (q.den : ℚ) := by rw [hNq]
    have h2 : (N : ℤ) * q.num = m * (q.den : ℤ) := by exact_mod_cast h1
    have h3 : (q.den : ℤ) ∣ (N : ℤ) * q.num := ⟨m, by linarith⟩
    have h4 : q.den ∣ N * q.num.natAbs := by
      have habs := Int.natAbs_dvd_natAbs.2 h3
      simpa [Int.natAbs_mul] using habs
    have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
    exact hcop.dvd_of_dvd_mul_right h4
  have hden_eq_1 : q.den = 1 := by
    by_contra hne1
    set p := q.den.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hne1
    have hp_dvd_den : p ∣ q.den := Nat.minFac_dvd q.den
    have hp_dvd_N : p ∣ N := dvd_trans hp_dvd_den hden_dvd_N
    have hp_mem : p ∈ S := hN_fac p hp_prime hp_dvd_N
    have : Fact p.Prime := ⟨hp_prime⟩
    rcases hpad p hp_mem with ⟨z, hz⟩
    have hq_pad : (q : ℚ_[p]) = (z : ℚ_[p]) := by
      dsimp [q] at hz ⊢
      push_cast
      exact hz.symm
    have hnum_pad : (q.num : ℚ_[p]) = (q.den : ℚ_[p]) * (z : ℚ_[p]) := by
      have hden0 : (q.den : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
      calc (q.num : ℚ_[p])
          = (q : ℚ_[p]) * (q.den : ℚ_[p]) := by
            have hq' : ((q.num : ℚ) / (q.den : ℚ) : ℚ) = q := Rat.num_div_den q
            have hq'' : ((q.num : ℚ_[p]) / (q.den : ℚ_[p])) = (q : ℚ_[p]) := by
              simpa [map_div₀] using congrArg (Rat.castHom ℚ_[p]) hq'
            rw [← hq'', div_mul_cancel₀ _ hden0]
        _ = (q.den : ℚ_[p]) * (z : ℚ_[p]) := by rw [hq_pad, mul_comm]
    have hnum_int : (q.num : ℤ_[p]) = (q.den : ℤ_[p]) * z := by
      apply IsFractionRing.injective ℤ_[p] ℚ_[p]
      change ((q.num : ℤ_[p]) : ℚ_[p]) = (((q.den : ℤ_[p]) * z : ℤ_[p]) : ℚ_[p])
      push_cast
      exact hnum_pad
    have hp_dvd_num : (p : ℤ_[p]) ∣ (q.num : ℤ_[p]) := by
      rw [hnum_int]
      exact dvd_mul_of_dvd_left (map_dvd (Nat.castRingHom ℤ_[p]) hp_dvd_den) z
    have hp_dvd_num_int : (p : ℤ) ∣ q.num := nat_dvd_of_padic_dvd p hp_dvd_num
    have hp_dvd_num_nat : p ∣ q.num.natAbs := Int.natCast_dvd.1 hp_dvd_num_int
    have hp_dvd_1 : p ∣ 1 := q.reduced ▸ Nat.dvd_gcd hp_dvd_num_nat hp_dvd_den
    exact hp_prime.not_dvd_one hp_dvd_1
  refine ⟨q.num, ?_⟩
  have hq := Rat.num_div_den q
  rw [hden_eq_1, Nat.cast_one, div_one] at hq
  exact hq

private lemma coeff_padicExtension (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
    (x : MonoidAlgebra ℚ G) (g : G) :
    (padicExtension p G x).coeff g = ((x.coeff g : ℚ) : ℚ_[p]) := by
  simp [padicExtension, MonoidAlgebra.mapRingHom]

private lemma coeff_sum_smul_of {S G : Type*} [CommRing S]
    [Fintype G] [Group G] [DecidableEq G] (f : G → S) (h : G) :
    (∑ g : G, f g • MonoidAlgebra.of S G g).coeff h = f h := by
  simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]

private lemma coeff_sum_smul_of_sub {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype G] [Group G] [DecidableEq G] (f : G → R) (h : G) :
    (∑ g : G, f g • MonoidAlgebra.of S G g).coeff h = algebraMap R S (f h) := by
  have heq : (∑ g : G, f g • MonoidAlgebra.of S G g) =
      ∑ g : G, algebraMap R S (f g) • MonoidAlgebra.of S G g := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [algebraMap_smul]
  rw [heq]
  exact coeff_sum_smul_of (fun g => algebraMap R S (f g)) h

private lemma monoidAlgebra_mul_single_apply {R G : Type*} [CommSemiring R] [Group G]
    (y : MonoidAlgebra R G) (g h : G) :
    (y * MonoidAlgebra.of R G g).coeff h = y.coeff (h * g⁻¹) := by
  let _ : DecidableEq G := Classical.decEq G
  change (y * MonoidAlgebra.single g (1 : R)).coeff h = y.coeff (h * g⁻¹)
  rw [MonoidAlgebra.coeff_mul_single_apply]
  simp

private noncomputable def boundMod (p : ℕ) [Fact p.Prime] (G : Type) [Group G] :
    Submodule ℤ_[p] (MonoidAlgebra ℚ_[p] G) :=
  Submodule.span ℤ_[p]
    (Set.range fun g : G => ((Nat.card G : ℚ_[p])⁻¹) • MonoidAlgebra.of ℚ_[p] G g)

private lemma boundMod_fg (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] :
    (boundMod p G).FG :=
  Submodule.fg_span (Set.finite_range _)

private lemma mem_boundMod_iff (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]
    (y : MonoidAlgebra ℚ_[p] G) :
    y ∈ boundMod p G ↔ ∀ g : G, ∃ z : ℤ_[p], (z : ℚ_[p]) = (Nat.card G : ℚ_[p]) * y.coeff g := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  have hcard_ne : (Nat.card G : ℚ_[p]) ≠ 0 := by
    rw [Nat.cast_ne_zero, Nat.card_eq_fintype_card]
    exact Fintype.card_ne_zero
  constructor
  · intro hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨g, rfl⟩ h
      rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
      split_ifs with hgh
      · refine ⟨1, ?_⟩
        simp
      · refine ⟨0, ?_⟩
        simp
    · intro g
      exact ⟨0, by simp⟩
    · intro x y _ _ hx hy g
      rcases hx g with ⟨zx, hzx⟩
      rcases hy g with ⟨zy, hzy⟩
      refine ⟨zx + zy, ?_⟩
      simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
      push_cast
      rw [hzx, hzy]
      ring
    · intro c x _ hx g
      rcases hx g with ⟨zx, hzx⟩
      refine ⟨c * zx, ?_⟩
      simp only [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply]
      change (c * zx : ℤ_[p]) = (Nat.card G : ℚ_[p]) * ((c : ℚ_[p]) * x.coeff g)
      push_cast
      rw [hzx]
      ring
  · intro hy
    choose z hz using hy
    have hsum : y = ∑ g : G, z g • (((Nat.card G : ℚ_[p])⁻¹) • MonoidAlgebra.of ℚ_[p] G g) := by
      apply MonoidAlgebra.ext
      ext h
      simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        MonoidAlgebra.coeff_smul, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
      change y.coeff h = ∑ g : G, (z g : ℚ_[p]) * ((Nat.card G : ℚ_[p])⁻¹ * (if g = h then 1 else 0))
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hz h, mul_comm ((Nat.card G : ℚ_[p]) * y.coeff h), inv_mul_cancel_left₀ hcard_ne]
    rw [hsum]
    exact Submodule.sum_mem _ fun g _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

private lemma order_le_boundMod (p : ℕ) [hp : Fact p.Prime] (G : Type) [Group G] [Finite G]
    (Γ : Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G))
    (hord : IsOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) Γ)
    (hgrp : ∀ g : G, MonoidAlgebra.of ℚ_[p] G g ∈ Γ) :
    Subalgebra.toSubmodule Γ ≤ boundMod p G := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  have hfg : (Subalgebra.toSubmodule Γ).FG := hord.1
  have hfin : Module.Finite ℤ_[p] Γ := Module.Finite.iff_fg.2 hfg
  rcases hfg with ⟨S, hS⟩
  have hsp_S : Submodule.span ℤ_[p]
      (Set.range fun x : S => (⟨x.1, by rw [← Subalgebra.mem_toSubmodule, ← hS]; exact Submodule.subset_span x.2⟩ : Γ)) = ⊤ := by
    rw [eq_top_iff]
    intro ⟨y, hy⟩ _
    have hyS : y ∈ Submodule.span ℤ_[p] (S : Set (MonoidAlgebra ℚ_[p] G)) := hS.symm ▸ hy
    have hmem : ∀ z, z ∈ Submodule.span ℤ_[p] (S : Set (MonoidAlgebra ℚ_[p] G)) →
        ∃ hz : z ∈ Γ, (⟨z, hz⟩ : Γ) ∈ Submodule.span ℤ_[p]
          (Set.range fun x : S => (⟨x.1, by rw [← Subalgebra.mem_toSubmodule, ← hS]; exact Submodule.subset_span x.2⟩ : Γ)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx => exact ⟨_, Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩⟩
      | zero => exact ⟨zero_mem _, zero_mem _⟩
      | add _ _ _ _ ih1 ih2 =>
        rcases ih1 with ⟨h1, hm1⟩
        rcases ih2 with ⟨h2, hm2⟩
        exact ⟨add_mem h1 h2, add_mem hm1 hm2⟩
      | smul c _ _ ih =>
        rcases ih with ⟨h1, hm1⟩
        exact ⟨(Subalgebra.toSubmodule Γ).smul_mem c h1, Submodule.smul_mem _ c hm1⟩
    rcases hmem y hyS with ⟨_, hmy⟩
    exact hmy
  let _ : Module.Free ℤ_[p] Γ := Module.free_of_finite_type_torsion_free hsp_S
  let ι := Module.Free.ChooseBasisIndex ℤ_[p] Γ
  let b : Module.Basis ι ℤ_[p] Γ := Module.Free.chooseBasis ℤ_[p] Γ
  have : Finite ι := Module.Finite.finite_basis b
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : DecidableEq ι := Classical.decEq ι
  let bA_vec : ι → MonoidAlgebra ℚ_[p] G := fun i => (b i : MonoidAlgebra ℚ_[p] G)
  have hli_Z : LinearIndependent ℤ_[p] bA_vec :=
    b.linearIndependent.map' (Subalgebra.toSubmodule Γ).subtype (Submodule.ker_subtype _)
  have hli_Q : LinearIndependent ℚ_[p] bA_vec :=
    (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 hli_Z
  have hsp_Q : ⊤ ≤ Submodule.span ℚ_[p] (Set.range bA_vec) := by
    rw [← hord.2, Submodule.span_le]
    intro y hy
    have hmem : (⟨y, hy⟩ : Γ) ∈ Submodule.span ℤ_[p] (Set.range b) := b.span_eq.symm ▸ trivial
    have hlift : ∀ t : Γ, t ∈ Submodule.span ℤ_[p] (Set.range b) →
        (t : MonoidAlgebra ℚ_[p] G) ∈ Submodule.span ℚ_[p] (Set.range bA_vec) := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => exact zero_mem _
      | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
      | smul c _ _ ih =>
        change ((c : ℚ_[p]) • (_ : MonoidAlgebra ℚ_[p] G)) ∈ Submodule.span ℚ_[p] (Set.range bA_vec)
        exact Submodule.smul_mem _ _ ih
    exact hlift ⟨y, hy⟩ hmem
  let bA : Module.Basis ι ℚ_[p] (MonoidAlgebra ℚ_[p] G) := Module.Basis.mk hli_Q hsp_Q
  have htrace_one : ∀ y ∈ Γ, ∃ z : ℤ_[p], (z : ℚ_[p]) = (Nat.card G : ℚ_[p]) * y.coeff 1 := by
    intro y hy
    let fA := LinearMap.mulLeft ℚ_[p] y
    have htr1 : LinearMap.trace ℚ_[p] (MonoidAlgebra ℚ_[p] G) fA =
        ((∑ i : ι, b.repr ⟨y * bA_vec i, Γ.mul_mem hy (b i).2⟩ i : ℤ_[p]) : ℚ_[p]) := by
      rw [LinearMap.trace_eq_matrix_trace ℚ_[p] bA fA]
      dsimp [Matrix.trace]
      rw [PadicInt.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.toMatrix_apply]
      have hmul_eq : fA (bA i) = ∑ j : ι,
          (algebraMap ℤ_[p] ℚ_[p] (b.repr ⟨y * bA_vec i, Γ.mul_mem hy (b i).2⟩ j)) • bA j := by
        have hsum_b := b.sum_repr ⟨y * bA_vec i, Γ.mul_mem hy (b i).2⟩
        have hval := congrArg (fun t : Γ => (t : MonoidAlgebra ℚ_[p] G)) hsum_b
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at hval
        change fA (bA i) = _
        have hfAi : fA (bA i) = y * bA_vec i := by
          change y * bA i = y * bA_vec i
          rw [Module.Basis.mk_apply]
        conv_lhs => rw [hfAi, ← hval]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Module.Basis.mk_apply, algebraMap_smul]
      rw [hmul_eq]
      simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rfl
    let bstd : Module.Basis G ℚ_[p] (MonoidAlgebra ℚ_[p] G) := MonoidAlgebra.basis G ℚ_[p]
    have htr2 : LinearMap.trace ℚ_[p] (MonoidAlgebra ℚ_[p] G) fA = (Nat.card G : ℚ_[p]) * y.coeff 1 := by
      rw [LinearMap.trace_eq_matrix_trace ℚ_[p] bstd fA]
      dsimp [Matrix.trace]
      have hdiag : ∀ g : G, (LinearMap.toMatrix bstd bstd fA) g g = y.coeff 1 := by
        intro g
        rw [LinearMap.toMatrix_apply]
        change bstd.repr (y * bstd g) g = y.coeff 1
        have hbg : bstd g = MonoidAlgebra.of ℚ_[p] G g := rfl
        rw [hbg]
        change (y * MonoidAlgebra.of ℚ_[p] G g).coeff g = y.coeff 1
        rw [monoidAlgebra_mul_single_apply, mul_inv_cancel]
      simp only [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    refine ⟨∑ i : ι, b.repr ⟨y * bA_vec i, Γ.mul_mem hy (b i).2⟩ i, ?_⟩
    rw [← htr1, htr2]
  intro y hy
  rw [mem_boundMod_iff]
  intro g
  have hyg : y * MonoidAlgebra.of ℚ_[p] G g⁻¹ ∈ Γ := Γ.mul_mem hy (hgrp g⁻¹)
  rcases htrace_one _ hyg with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  rw [hz, monoidAlgebra_mul_single_apply, inv_inv, one_mul]

private noncomputable def padicGroupAlg (p : ℕ) [Fact p.Prime] (G : Type) [Group G] :
    Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G) where
  carrier := padicIntegralGroupRing p G
  zero_mem' := zero_mem _
  add_mem' := add_mem
  one_mem' := Submodule.subset_span ⟨1, rfl⟩
  mul_mem' := by
    intro x y hx hy
    have hmul_left : ∀ a, a ∈ padicIntegralGroupRing p G →
        ∀ b, b ∈ padicIntegralGroupRing p G → a * b ∈ padicIntegralGroupRing p G := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem _ hga =>
        rcases hga with ⟨g, rfl⟩
        intro b hb
        induction hb using Submodule.span_induction with
        | mem _ hgb =>
          rcases hgb with ⟨h, rfl⟩
          exact Submodule.subset_span ⟨g * h, by simp⟩
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact add_mem ih1 ih2
        | smul c _ _ ih => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ c ih
      | zero => intro b _; simp
      | add _ _ _ _ ih1 ih2 =>
        intro b hb
        rw [add_mul]
        exact add_mem (ih1 b hb) (ih2 b hb)
      | smul c _ _ ih =>
        intro b hb
        rw [Algebra.smul_mul_assoc]
        exact Submodule.smul_mem _ c (ih b hb)
    exact hmul_left x hx y hy
  algebraMap_mem' := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, rfl⟩)

private lemma padicGroupAlg_isOrder (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] :
    IsOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) (padicGroupAlg p G) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  constructor
  · exact Submodule.fg_span (Set.finite_range (MonoidAlgebra.of ℚ_[p] G))
  · rw [eq_top_iff]
    intro x _
    have hsp : x ∈ Submodule.span ℚ_[p] (Set.range (MonoidAlgebra.of ℚ_[p] G)) := by
      have hx : x = ∑ g : G, x.coeff g • MonoidAlgebra.of ℚ_[p] G g := by
        apply MonoidAlgebra.ext
        ext h
        exact (coeff_sum_smul_of x.coeff h).symm
      rw [hx]
      exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    refine Submodule.span_mono ?_ hsp
    rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span ⟨g, rfl⟩

private lemma exists_maximal_padic_order (p : ℕ) [hp : Fact p.Prime] (G : Type) [Group G] [Finite G] :
    ∃ Γ : Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G),
      IsMaximalOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) Γ ∧
      (∀ g : G, MonoidAlgebra.of ℚ_[p] G g ∈ Γ) := by
  let B := boundMod p G
  have hnoeth : IsNoetherian ℤ_[p] B := isNoetherian_of_fg_of_noetherian B (boundMod_fg p G)
  let S_ord : Set (Submodule ℤ_[p] B) :=
    { M | ∃ Γ : Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G),
      IsOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) Γ ∧
      (∀ g : G, MonoidAlgebra.of ℚ_[p] G g ∈ Γ) ∧
      M = Submodule.comap B.subtype (Subalgebra.toSubmodule Γ) }
  have hne : S_ord.Nonempty := by
    refine ⟨_, padicGroupAlg p G, padicGroupAlg_isOrder p G, fun g => Submodule.subset_span ⟨g, rfl⟩, rfl⟩
  obtain ⟨M₀, hM₀_mem, hM₀_max⟩ := (set_has_maximal_iff_noetherian.2 hnoeth) S_ord hne
  rcases hM₀_mem with ⟨Γ₀, hΓ₀_ord, hΓ₀_grp, rfl⟩
  refine ⟨Γ₀, ⟨hΓ₀_ord, fun Γ' hΓ'_ord hle => ?_⟩, hΓ₀_grp⟩
  have hΓ'_grp : ∀ g : G, MonoidAlgebra.of ℚ_[p] G g ∈ Γ' := fun g => hle (hΓ₀_grp g)
  have hΓ'_le_B : Subalgebra.toSubmodule Γ' ≤ B := order_le_boundMod p G Γ' hΓ'_ord hΓ'_grp
  let M' : Submodule ℤ_[p] B := Submodule.comap B.subtype (Subalgebra.toSubmodule Γ')
  have hM'_mem : M' ∈ S_ord := ⟨Γ', hΓ'_ord, hΓ'_grp, rfl⟩
  have hM_le : Submodule.comap B.subtype (Subalgebra.toSubmodule Γ₀) ≤ M' :=
    Submodule.comap_mono hle
  have hM_eq : Submodule.comap B.subtype (Subalgebra.toSubmodule Γ₀) = M' := by
    by_contra hne_M
    exact hM₀_max M' hM'_mem (lt_of_le_of_ne hM_le hne_M)
  have hsub_eq : Subalgebra.toSubmodule Γ₀ = Subalgebra.toSubmodule Γ' := by
    have hΓ₀_le_B : Subalgebra.toSubmodule Γ₀ ≤ B := order_le_boundMod p G Γ₀ hΓ₀_ord hΓ₀_grp
    have h1 := congrArg (Submodule.map B.subtype) hM_eq
    rwa [Submodule.map_comap_subtype, Submodule.map_comap_subtype,
      inf_of_le_right hΓ₀_le_B, inf_of_le_right hΓ'_le_B] at h1
  exact SetLike.ext fun x => (congrArg (fun M : Submodule ℤ_[p] (MonoidAlgebra ℚ_[p] G) => x ∈ M) hsub_eq.symm).to_iff

private noncomputable def maxPadicOrder (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] :
    Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G) :=
  Classical.choose (exists_maximal_padic_order p G)

private lemma maxPadicOrder_isMaximal (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] :
    IsMaximalOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) (maxPadicOrder p G) :=
  (Classical.choose_spec (exists_maximal_padic_order p G)).1

private lemma maxPadicOrder_grp (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (g : G) :
    MonoidAlgebra.of ℚ_[p] G g ∈ maxPadicOrder p G :=
  (Classical.choose_spec (exists_maximal_padic_order p G)).2 g

private lemma maxPadicOrder_bound (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]
    (N : ℕ) (hN_dvd_card : N ∣ Nat.card G) (hN_cop : ¬ p ∣ (Nat.card G / N))
    (y : MonoidAlgebra ℚ_[p] G) (hy : y ∈ maxPadicOrder p G) (g : G) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = (N : ℚ_[p]) * y.coeff g := by
  have hle := order_le_boundMod p G (maxPadicOrder p G)
    (maxPadicOrder_isMaximal p G).1 (maxPadicOrder_grp p G) hy
  rw [mem_boundMod_iff] at hle
  have hy' := hle g
  have hcard_eq : (Nat.card G : ℚ_[p]) = ((Nat.card G / N : ℕ) : ℚ_[p]) * (N : ℚ_[p]) := by
    have : Nat.card G / N * N = Nat.card G := Nat.div_mul_cancel hN_dvd_card
    conv_rhs => norm_cast; rw [this]
  rw [hcard_eq, mul_assoc] at hy'
  exact padicInt_mul_inv_mem p hN_cop _ hy'

private noncomputable def globalOrder (G : Type) [Group G] [Finite G] (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (N : ℕ) (hN_pos : 1 ≤ N)
    (hN_dvd_card : N ∣ Nat.card G) (hN_fac : ∀ p, p.Prime → p ∣ N → p ∈ S)
    (hN_cop_card : ∀ p ∈ S, ¬ p ∣ (Nat.card G / N)) :
    Subalgebra ℤ (MonoidAlgebra ℚ G) where
  carrier := { x | (∀ g : G, ∃ k : ℤ, (k : ℚ) = (N : ℚ) * x.coeff g) ∧
    ∀ (p : ℕ) [Fact p.Prime], p ∈ S → padicExtension p G x ∈ maxPadicOrder p G }
  one_mem' := by
    let _ : DecidableEq G := Classical.decEq G
    constructor
    · intro g
      rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact ⟨N, by simp⟩
      · exact ⟨0, by simp⟩
    · intro p _ _
      rw [map_one]
      exact one_mem _
  zero_mem' := by
    constructor
    · intro g; exact ⟨0, by simp⟩
    · intro p _ _
      rw [map_zero]
      exact zero_mem _
  add_mem' := by
    intro x y hx hy
    constructor
    · intro g
      rcases hx.1 g with ⟨kx, hkx⟩
      rcases hy.1 g with ⟨ky, hky⟩
      refine ⟨kx + ky, ?_⟩
      simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
      push_cast
      rw [hkx, hky]
      ring
    · intro p _ hp
      rw [map_add]
      exact add_mem (hx.2 p hp) (hy.2 p hp)
  mul_mem' := by
    let _ : Fintype G := Fintype.ofFinite G
    let _ : DecidableEq G := Classical.decEq G
    intro x y hx hy
    constructor
    · intro g
      have hsq : ∃ m : ℤ, (m : ℚ) = ((N : ℚ) ^ 2) * (x * y).coeff g := by
        have hmul_sum : (x * y).coeff g = ∑ a : G, x.coeff a * y.coeff (a⁻¹ * g) := by
          rw [MonoidAlgebra.coeff_mul]
          rw [Finsupp.sum_fintype x.coeff (fun m₁ r₁ => y.coeff.sum fun m₂ r₂ => if m₁ * m₂ = g then r₁ * r₂ else 0) (fun _ => by simp)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finsupp.sum_fintype y.coeff (fun m₂ r₂ => if a * m₂ = g then x.coeff a * r₂ else 0) (fun _ => by simp)]
          have huniq : ∀ b : G, (a * b = g) ↔ (b = a⁻¹ * g) := fun b =>
            (eq_inv_mul_iff_mul_eq (a := b) (b := a) (c := g)).symm
          simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        choose kx hkx using hx.1
        choose ky hky using hy.1
        refine ⟨∑ a : G, kx a * ky (a⁻¹ * g), ?_⟩
        rw [hmul_sum, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hkx a, hky (a⁻¹ * g)]
        ring
      refine rat_int_of_sq_mul_and_padic N S hN_fac ((x * y).coeff g) hsq ?_
      intro p hfp hp_mem
      have hxy_pad : padicExtension p G (x * y) ∈ maxPadicOrder p G := by
        rw [map_mul]
        exact mul_mem (hx.2 p hp_mem) (hy.2 p hp_mem)
      rw [← coeff_padicExtension p G (x * y) g]
      exact maxPadicOrder_bound p G N hN_dvd_card (hN_cop_card p hp_mem) _ hxy_pad g
    · intro p _ hp
      rw [map_mul]
      exact mul_mem (hx.2 p hp) (hy.2 p hp)
  algebraMap_mem' := by
    let _ : DecidableEq G := Classical.decEq G
    intro r
    have hcast : algebraMap ℤ (MonoidAlgebra ℚ G) r = (r : MonoidAlgebra ℚ G) := rfl
    rw [hcast]
    constructor
    · intro g
      have hcoeff : ((r : MonoidAlgebra ℚ G).coeff g) = if 1 = g then (r : ℚ) else 0 := by
        rw [← zsmul_one r, MonoidAlgebra.coeff_smul, MonoidAlgebra.one_def,
          MonoidAlgebra.coeff_single, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply,
          zsmul_eq_mul]
        split_ifs <;> simp
      rw [hcoeff]
      split_ifs
      · exact ⟨N * r, by push_cast; rfl⟩
      · exact ⟨0, by simp⟩
    · intro p _ _
      rw [map_intCast]
      exact intCast_mem _ r

private lemma globalOrder_grp (G : Type) [Group G] [Finite G] (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (N : ℕ) (hN_pos : 1 ≤ N)
    (hN_dvd_card : N ∣ Nat.card G) (hN_fac : ∀ p, p.Prime → p ∣ N → p ∈ S)
    (hN_cop_card : ∀ p ∈ S, ¬ p ∣ (Nat.card G / N)) (g : G) :
    MonoidAlgebra.of ℚ G g ∈ globalOrder G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card := by
  let _ : DecidableEq G := Classical.decEq G
  constructor
  · intro h
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact ⟨N, by simp⟩
    · exact ⟨0, by simp⟩
  · intro p _ _
    have hof : padicExtension p G (MonoidAlgebra.of ℚ G g) = MonoidAlgebra.of ℚ_[p] G g := by
      apply MonoidAlgebra.ext
      ext h
      rw [coeff_padicExtension, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
        MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> simp
    rw [hof]
    exact maxPadicOrder_grp p G g

private lemma globalOrder_isOrder (G : Type) [Group G] [Finite G] (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (N : ℕ) (hN_pos : 1 ≤ N)
    (hN_dvd_card : N ∣ Nat.card G) (hN_fac : ∀ p, p.Prime → p ∣ N → p ∈ S)
    (hN_cop_card : ∀ p ∈ S, ¬ p ∣ (Nat.card G / N)) :
    IsOrder ℤ ℚ (MonoidAlgebra ℚ G)
      (globalOrder G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let Λ := globalOrder G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card
  constructor
  · let B_Q : Submodule ℤ (MonoidAlgebra ℚ G) :=
      Submodule.span ℤ (Set.range fun g : G => ((N : ℚ)⁻¹) • MonoidAlgebra.of ℚ G g)
    have hB_fg : B_Q.FG := Submodule.fg_span (Set.finite_range _)
    have hnoeth : IsNoetherian ℤ B_Q := isNoetherian_of_fg_of_noetherian B_Q hB_fg
    have hΛ_le : Subalgebra.toSubmodule Λ ≤ B_Q := by
      intro x hx
      choose k hk using hx.1
      have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have hsum : x = ∑ g : G, k g • (((N : ℚ)⁻¹) • MonoidAlgebra.of ℚ G g) := by
        apply MonoidAlgebra.ext
        ext h
        simp only [MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
          MonoidAlgebra.coeff_smul, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        change x.coeff h = ∑ g : G, (k g : ℚ) * ((N : ℚ)⁻¹ * (if g = h then 1 else 0))
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hk h, mul_comm ((N : ℚ) * x.coeff h), inv_mul_cancel_left₀ hN_ne]
      rw [hsum]
      exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    exact (isNoetherian_submodule.1 hnoeth) _ hΛ_le
  · rw [eq_top_iff]
    intro x _
    have hx : x = ∑ g : G, x.coeff g • MonoidAlgebra.of ℚ G g := by
      apply MonoidAlgebra.ext
      ext h
      exact (coeff_sum_smul_of x.coeff h).symm
    rw [hx]
    exact Submodule.sum_mem _ fun g _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span
        (globalOrder_grp G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card g))

private lemma padicCompletion_eq_maxPadicOrder (G : Type) [Group G] [Finite G] (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (N : ℕ) (hN_pos : 1 ≤ N)
    (hN_dvd_card : N ∣ Nat.card G) (hN_fac : ∀ p, p.Prime → p ∣ N → p ∈ S)
    (hN_cop_card : ∀ p ∈ S, ¬ p ∣ (Nat.card G / N))
    (p : ℕ) [hfp : Fact p.Prime] (hp_mem : p ∈ S) :
    Subalgebra.toSubmodule (maxPadicOrder p G) =
      padicCompletion p G (globalOrder G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  let Λ := globalOrder G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card
  have hΛ_grp := globalOrder_grp G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card
  apply le_antisymm
  · intro y hy
    let a := N.factorization p
    let M := N / p ^ a
    have hN_eq : N = p ^ a * M := (Nat.mul_div_cancel' (Nat.ordProj_dvd N p)).symm
    have hM_ndvd : ¬ p ∣ M := by
      intro hpd
      have h1 : p ^ (a + 1) ∣ N := by
        rw [hN_eq, pow_succ]
        exact mul_dvd_mul (dvd_refl _) hpd
      have h2 := (hfp.out.pow_dvd_iff_le_factorization (by omega : N ≠ 0)).1 h1
      omega
    have hc_exists : ∀ g : G, ∃ c : ℤ_[p], (c : ℚ_[p]) = (p ^ a : ℚ_[p]) * y.coeff g := by
      intro g
      have hNy := maxPadicOrder_bound p G N hN_dvd_card (hN_cop_card p hp_mem) y hy g
      rw [hN_eq] at hNy
      push_cast at hNy
      rw [mul_comm ((p : ℚ_[p]) ^ a), mul_assoc] at hNy
      exact padicInt_mul_inv_mem p hM_ndvd _ hNy
    choose c hc using hc_exists
    let w : G → ℕ := fun g => (c g).appr a
    have hd_exists : ∀ g : G, ∃ d : ℤ_[p], c g - (w g : ℤ_[p]) = (p : ℤ_[p]) ^ a * d := by
      intro g
      have hsp := PadicInt.appr_spec a (c g)
      rw [Ideal.mem_span_singleton] at hsp
      exact hsp
    choose d hd using hd_exists
    let x : MonoidAlgebra ℚ G :=
      ∑ g : G, ((w g : ℚ) / (p ^ a : ℚ)) • MonoidAlgebra.of ℚ G g
    have hx_mem : x ∈ Λ := by
      constructor
      · intro h
        have hxh : x.coeff h = (w h : ℚ) / (p ^ a : ℚ) :=
          coeff_sum_smul_of (fun g => (w g : ℚ) / (p ^ a : ℚ)) h
        rw [hxh]
        refine ⟨M * w h, ?_⟩
        have hpa_ne : (p : ℚ) ^ a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hfp.out.ne_zero)
        calc ((M * w h : ℤ) : ℚ)
            = (M : ℚ) * (w h : ℚ) := by push_cast; rfl
          _ = ((M : ℚ) * (p : ℚ) ^ a) * ((w h : ℚ) / (p : ℚ) ^ a) := by
            rw [mul_assoc, mul_div_cancel₀ _ hpa_ne]
          _ = (N : ℚ) * ((w h : ℚ) / (p ^ a : ℚ)) := by
            rw [hN_eq]; push_cast; ring
      · intro q hfq hq_mem
        by_cases hqp : q = p
        · subst hqp
          have heq : padicExtension q G x =
              y - ∑ g : G, (d g : ℤ_[q]) • MonoidAlgebra.of ℚ_[q] G g := by
            apply MonoidAlgebra.ext
            ext h
            have hxh : (padicExtension q G x).coeff h = (w h : ℚ_[q]) / (q : ℚ_[q]) ^ a := by
              rw [coeff_padicExtension, coeff_sum_smul_of]
              push_cast
              rfl
            have hdh : (∑ g : G, (d g : ℤ_[q]) • MonoidAlgebra.of ℚ_[q] G g).coeff h = (d h : ℚ_[q]) :=
              coeff_sum_smul_of_sub d h
            rw [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, hxh, hdh]
            have hqa_ne : (q : ℚ_[q]) ^ a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hfq.out.ne_zero)
            have h1 : ((c h : ℤ_[q]) : ℚ_[q]) - (w h : ℚ_[q]) = (q : ℚ_[q]) ^ a * (d h : ℚ_[q]) := by
              have := congrArg ((↑) : ℤ_[q] → ℚ_[q]) (hd h)
              push_cast at this
              exact this
            rw [hc h] at h1
            have hw : (w h : ℚ_[q]) = (q : ℚ_[q]) ^ a * (y.coeff h - (d h : ℚ_[q])) := by
              linear_combination -h1
            rw [hw, mul_div_cancel_left₀ _ hqa_ne]
          rw [heq]
          refine sub_mem hy (sum_mem fun g _ => ?_)
          rw [Algebra.smul_def]
          exact mul_mem (algebraMap_mem _ _) (maxPadicOrder_grp q G g)
        · have hq_ndvd_pa : ¬ q ∣ p ^ a := by
            intro hqd
            have := hfq.out.dvd_of_dvd_pow hqd
            exact hqp ((Nat.prime_dvd_prime_iff_eq hfq.out hfp.out).1 this)
          obtain ⟨u, hu⟩ := isUnit_padicInt_of_not_dvd q hq_ndvd_pa
          have heq : padicExtension q G x =
              ∑ g : G, ((w g : ℤ_[q]) * (↑u⁻¹ : ℤ_[q])) • MonoidAlgebra.of ℚ_[q] G g := by
            apply MonoidAlgebra.ext
            ext h
            have hxh : (padicExtension q G x).coeff h = (w h : ℚ_[q]) / (p : ℚ_[q]) ^ a := by
              rw [coeff_padicExtension, coeff_sum_smul_of]
              push_cast
              rfl
            have hrhs : (∑ g : G, ((w g : ℤ_[q]) * (↑u⁻¹ : ℤ_[q])) • MonoidAlgebra.of ℚ_[q] G g).coeff h =
                (w h : ℚ_[q]) * ((↑u⁻¹ : ℤ_[q]) : ℚ_[q]) := by
              rw [coeff_sum_smul_of_sub]
              change (((w h : ℤ_[q]) * (↑u⁻¹ : ℤ_[q]) : ℤ_[q]) : ℚ_[q]) = _
              push_cast
              rfl
            rw [hxh, hrhs, div_eq_mul_inv]
            congr 1
            have hu' : ((u : ℤ_[q]) : ℚ_[q]) = (p : ℚ_[q]) ^ a := by
              have := congrArg ((↑) : ℤ_[q] → ℚ_[q]) hu
              simpa using this
            rw [← hu']
            have hmul : ((↑u⁻¹ : ℤ_[q]) : ℚ_[q]) * ((u : ℤ_[q]) : ℚ_[q]) = 1 := by
              calc ((↑u⁻¹ : ℤ_[q]) : ℚ_[q]) * ((u : ℤ_[q]) : ℚ_[q])
                  = (((↑u⁻¹ * (u : ℤ_[q]) : ℤ_[q])) : ℚ_[q]) := by push_cast; rfl
                _ = (((↑(u⁻¹ * u) : ℤ_[q])) : ℚ_[q]) := by rw [Units.val_mul]
                _ = 1 := by rw [inv_mul_cancel]; simp
            exact (eq_inv_of_mul_eq_one_left hmul).symm
          rw [heq]
          refine sum_mem fun g _ => ?_
          rw [Algebra.smul_def]
          exact mul_mem (algebraMap_mem _ _) (maxPadicOrder_grp q G g)
    have hy_decomp : y = padicExtension p G x + ∑ g : G, (d g : ℤ_[p]) • MonoidAlgebra.of ℚ_[p] G g := by
      apply MonoidAlgebra.ext
      ext h
      have hxh : (padicExtension p G x).coeff h = (w h : ℚ_[p]) / (p : ℚ_[p]) ^ a := by
        rw [coeff_padicExtension, coeff_sum_smul_of]
        push_cast
        rfl
      have hdh : (∑ g : G, (d g : ℤ_[p]) • MonoidAlgebra.of ℚ_[p] G g).coeff h = (d h : ℚ_[p]) :=
        coeff_sum_smul_of_sub d h
      rw [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hxh, hdh]
      have hpa_ne : (p : ℚ_[p]) ^ a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hfp.out.ne_zero)
      have h1 : ((c h : ℤ_[p]) : ℚ_[p]) - (w h : ℚ_[p]) = (p : ℚ_[p]) ^ a * (d h : ℚ_[p]) := by
        have := congrArg ((↑) : ℤ_[p] → ℚ_[p]) (hd h)
        push_cast at this
        exact this
      rw [hc h] at h1
      have hw : (w h : ℚ_[p]) = (p : ℚ_[p]) ^ a * (y.coeff h - (d h : ℚ_[p])) := by
        linear_combination -h1
      rw [hw, mul_div_cancel_left₀ _ hpa_ne]
      ring
    rw [hy_decomp]
    refine add_mem (Submodule.subset_span ⟨x, hx_mem, rfl⟩) (Submodule.sum_mem _ fun g _ => ?_)
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨MonoidAlgebra.of ℚ G g, hΛ_grp g, ?_⟩)
    apply MonoidAlgebra.ext
    ext h
    rw [coeff_padicExtension, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  · rw [padicCompletion, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2 p hp_mem

private lemma padicCompletion_eq_integralGroupRing (G : Type) [Group G] [Finite G] (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (N : ℕ) (hN_pos : 1 ≤ N)
    (hN_dvd_card : N ∣ Nat.card G) (hN_fac : ∀ p, p.Prime → p ∣ N → p ∈ S)
    (hN_cop_card : ∀ p ∈ S, ¬ p ∣ (Nat.card G / N))
    (p : ℕ) [hfp : Fact p.Prime] (hp_not : p ∉ S) :
    padicCompletion p G (globalOrder G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card) =
      padicIntegralGroupRing p G := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : DecidableEq G := Classical.decEq G
  have hΛ_grp := globalOrder_grp G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card
  apply le_antisymm
  · rw [padicCompletion, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hp_ndvd_N : ¬ p ∣ N := fun hpd => hp_not (hN_fac p hfp.out hpd)
    have hcoeff : ∀ g : G, ∃ z : ℤ_[p], (z : ℚ_[p]) = (padicExtension p G x).coeff g := by
      intro g
      rcases hx.1 g with ⟨k, hk⟩
      rw [coeff_padicExtension]
      refine padicInt_mul_inv_mem p hp_ndvd_N _ ?_
      refine ⟨(k : ℤ_[p]), ?_⟩
      have hk' := congrArg (Rat.castHom ℚ_[p]) hk
      simpa using hk'
    choose z hz using hcoeff
    have hsum : padicExtension p G x = ∑ g : G, z g • MonoidAlgebra.of ℚ_[p] G g := by
      apply MonoidAlgebra.ext
      ext h
      rw [coeff_sum_smul_of_sub z h]
      exact (hz h).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  · rw [padicIntegralGroupRing, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    refine Submodule.subset_span ⟨MonoidAlgebra.of ℚ G g, hΛ_grp g, ?_⟩
    apply MonoidAlgebra.ext
    ext h
    rw [coeff_padicExtension, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

theorem main_proof : ∀ (G : Type) [Group G] [Finite G] (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
    ∃ Λ : Subalgebra ℤ (MonoidAlgebra ℚ G),
      IsOrder ℤ ℚ (MonoidAlgebra ℚ G) Λ ∧
      (∀ g : G, MonoidAlgebra.of ℚ G g ∈ Λ) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ S →
        ∃ Γ : Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G),
          IsMaximalOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) Γ ∧
          Subalgebra.toSubmodule Γ = padicCompletion p G Λ) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∉ S →
        padicCompletion p G Λ = padicIntegralGroupRing p G) := by
  intro G _ _ S hS
  let _ : Fintype G := Fintype.ofFinite G
  let N : ℕ := ∏ p ∈ S, p ^ (Nat.card G).factorization p
  have hN_pos : 1 ≤ N := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  have hN_dvd_card : N ∣ Nat.card G := by
    have hprod_dvd : ∀ T : Finset ℕ, T ⊆ S → (∏ p ∈ T, p ^ (Nat.card G).factorization p) ∣ Nat.card G := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.prod_insert ha]
        refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_
          (Nat.ordProj_dvd (Nat.card G) a)
          (ih (Finset.Subset.trans (Finset.subset_insert a T) hT))
        exact Nat.Coprime.prod_right fun b hb => by
          have hap := hS a (hT (Finset.mem_insert_self a T))
          have hbp := hS b (hT (Finset.mem_insert_of_mem hb))
          have hab : a ≠ b := fun h => ha (h ▸ hb)
          exact (Nat.coprime_primes hap hbp).2 hab |>.pow _ _
    exact hprod_dvd S Finset.Subset.rfl
  have hN_fac : ∀ p, p.Prime → p ∣ N → p ∈ S := by
    intro p hp hpd
    rw [hp.prime.dvd_finsetProd_iff] at hpd
    rcases hpd with ⟨q, hq, hqd⟩
    have := hp.dvd_of_dvd_pow hqd
    rw [(Nat.prime_dvd_prime_iff_eq hp (hS q hq)).1 this]
    exact hq
  have hN_cop_card : ∀ p ∈ S, ¬ p ∣ (Nat.card G / N) := by
    intro p hp hpd
    have hcard_pos : 0 < Nat.card G := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
    have hp_prime := hS p hp
    have hord : p ^ (Nat.card G).factorization p ∣ N := Finset.dvd_prod_of_mem _ hp
    have hmul : p ^ ((Nat.card G).factorization p + 1) ∣ Nat.card G := by
      have h1 : N * (Nat.card G / N) = Nat.card G := Nat.mul_div_cancel' hN_dvd_card
      conv_rhs => rw [← h1]
      rw [pow_succ]
      exact mul_dvd_mul hord hpd
    have hle := (hp_prime.pow_dvd_iff_le_factorization hcard_pos.ne').1 hmul
    omega
  refine ⟨globalOrder G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card,
    globalOrder_isOrder G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card,
    globalOrder_grp G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card,
    fun p _ hp_mem => ⟨maxPadicOrder p G, maxPadicOrder_isMaximal p G,
      padicCompletion_eq_maxPadicOrder G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card p hp_mem⟩,
    fun p _ hp_not =>
      padicCompletion_eq_integralGroupRing G S hS N hN_pos hN_dvd_card hN_fac hN_cop_card p hp_not⟩

end OMA.P_mo_236908

theorem OMA.solution : type_of% @OMA.S_mo_236908.main := OMA.P_mo_236908.main_proof
