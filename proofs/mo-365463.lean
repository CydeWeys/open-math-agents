import OMAStatements.S_mo_365463

namespace OMA.P_mo_365463

open OMA.S_mo_365463

private def σ {n : ℕ} (i : Generator n) : BraidGroup n :=
  PresentedGroup.of i

private lemma σ_comm {n : ℕ} {i j : Generator n} (h : i.val + 2 ≤ j.val) :
    σ i * σ j = σ j * σ i := by
  have hr : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∈
      artinRelators n := ⟨i, j, Or.inl ⟨h, rfl⟩⟩
  have h1 := PresentedGroup.one_of_mem hr
  change PresentedGroup.mk (artinRelators n)
    (FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹) = 1 at h1
  rw [map_mul, map_mul, map_inv] at h1
  exact eq_of_mul_inv_eq_one h1

private lemma σ_braid {n : ℕ} {i j : Generator n} (h : i.val + 1 = j.val) :
    σ i * σ j * σ i = σ j * σ i * σ j := by
  have hr : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈
      artinRelators n := ⟨i, j, Or.inr ⟨h, rfl⟩⟩
  have h1 := PresentedGroup.one_of_mem hr
  change PresentedGroup.mk (artinRelators n)
    (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) = 1 at h1
  rw [map_mul, map_mul, map_mul, map_inv] at h1
  exact eq_of_mul_inv_eq_one h1

private noncomputable def braidToGroup {n : ℕ} {G : Type*} [Group G]
    (f : Generator n → G)
    (hcomm : ∀ i j : Generator n, i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Generator n, i.val + 1 = j.val → f i * f j * f i = f j * f i * f j) :
    BraidGroup n →* G :=
  PresentedGroup.toGroup fun r hr => by
    rcases hr with ⟨i, j, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hcomm i j h, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [hbraid i j h, mul_inv_cancel]

private lemma braidToGroup_σ {n : ℕ} {G : Type*} [Group G]
    (f : Generator n → G)
    (hcomm : ∀ i j : Generator n, i.val + 2 ≤ j.val → f i * f j = f j * f i)
    (hbraid : ∀ i j : Generator n, i.val + 1 = j.val → f i * f j * f i = f j * f i * f j)
    (i : Generator n) :
    braidToGroup f hcomm hbraid (σ i) = f i :=
  PresentedGroup.toGroup.of _

private noncomputable def ab (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  braidToGroup (fun _ => Multiplicative.ofAdd (1 : ℤ))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

private lemma ab_σ {n : ℕ} (i : Generator n) :
    ab n (σ i) = Multiplicative.ofAdd (1 : ℤ) :=
  braidToGroup_σ _ _ _ i

private lemma braid_hom_comm_eq {n : ℕ} (hn : 2 ≤ n) {A : Type*} [CommGroup A]
    (φ : BraidGroup n →* A) (i : Generator n) :
    φ (σ i) = φ (σ ⟨0, by omega⟩) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk0 : k < n - 1 := by omega
    have hbr := congrArg φ (σ_braid (i := ⟨k, hk0⟩) (j := ⟨k + 1, hk⟩) rfl)
    rw [map_mul, map_mul, map_mul, map_mul] at hbr
    have hstep : φ (σ ⟨k + 1, hk⟩) = φ (σ ⟨k, hk0⟩) := by
      have h2 : φ (σ ⟨k, hk0⟩) * φ (σ ⟨k, hk0⟩) * φ (σ ⟨k + 1, hk⟩) =
          φ (σ ⟨k + 1, hk⟩) * φ (σ ⟨k, hk0⟩) * φ (σ ⟨k + 1, hk⟩) := by
        rw [mul_assoc, mul_comm (φ (σ ⟨k, hk0⟩)) (φ (σ ⟨k + 1, hk⟩)), ← mul_assoc, hbr]
      exact (mul_right_cancel (mul_right_cancel h2)).symm
    exact hstep.trans (ih hk0)

private lemma braid_hom_ab_factor {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (f : BraidGroup m →* BraidGroup n) (hf : Function.Surjective f) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      ∀ x : BraidGroup m, Multiplicative.toAdd (ab n (f x)) =
        c * Multiplicative.toAdd (ab m x) := by
  let φ : BraidGroup m →* Multiplicative ℤ := (ab n).comp f
  let c : ℤ := Multiplicative.toAdd (φ (σ ⟨0, by omega⟩))
  have hmem : ∀ x : BraidGroup m,
      Multiplicative.toAdd (φ x) = c * Multiplicative.toAdd (ab m x) := by
    let H : Subgroup (BraidGroup m) :=
      { carrier := { x | Multiplicative.toAdd (φ x) = c * Multiplicative.toAdd (ab m x) }
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change Multiplicative.toAdd (φ (a * b)) = c * Multiplicative.toAdd (ab m (a * b))
          change Multiplicative.toAdd (φ a) = c * Multiplicative.toAdd (ab m a) at ha
          change Multiplicative.toAdd (φ b) = c * Multiplicative.toAdd (ab m b) at hb
          simp only [map_mul, toAdd_mul]
          rw [ha, hb]
          ring
        inv_mem' := fun {a} ha => by
          change Multiplicative.toAdd (φ a⁻¹) = c * Multiplicative.toAdd (ab m a⁻¹)
          change Multiplicative.toAdd (φ a) = c * Multiplicative.toAdd (ab m a) at ha
          simp only [map_inv, toAdd_inv]
          rw [ha]
          ring }
    intro x
    refine PresentedGroup.generated_by (artinRelators m) H (fun j => ?_) x
    change Multiplicative.toAdd (φ (σ j)) = c * Multiplicative.toAdd (ab m (σ j))
    rw [braid_hom_comm_eq hm φ j, ab_σ, toAdd_ofAdd, mul_one]
  obtain ⟨x, hx⟩ := hf (σ ⟨0, by omega⟩)
  have h1 : (1 : ℤ) = c * Multiplicative.toAdd (ab m x) := by
    have h0 := hmem x
    change Multiplicative.toAdd (ab n (f x)) = c * Multiplicative.toAdd (ab m x) at h0
    rw [hx, ab_σ, toAdd_ofAdd] at h0
    exact h0
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h1.symm with hc | hc
  · exact ⟨c, Or.inl hc, hmem⟩
  · exact ⟨c, Or.inr hc, hmem⟩

private noncomputable def permRep (n : ℕ) : BraidGroup n →* Equiv.Perm (Fin n) :=
  braidToGroup
    (fun i => Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
    (fun i j hij => by
      let i0 : Fin n := ⟨i.val, by omega⟩
      let i1 : Fin n := ⟨i.val + 1, by omega⟩
      let j0 : Fin n := ⟨j.val, by omega⟩
      let j1 : Fin n := ⟨j.val + 1, by omega⟩
      have hi0j0 : i0 ≠ j0 := by simp [i0, j0, Fin.mk.injEq]; omega
      have hi0j1 : i0 ≠ j1 := by simp [i0, j1, Fin.mk.injEq]; omega
      have hi1j0 : i1 ≠ j0 := by simp [i1, j0, Fin.mk.injEq]; omega
      have hi1j1 : i1 ≠ j1 := by simp [i1, j1, Fin.mk.injEq]; omega
      let si := Equiv.swap i0 i1
      let sj := Equiv.swap j0 j1
      have hsi_def : Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ = si := rfl
      have hsj_def : Equiv.swap (⟨j.val, by omega⟩ : Fin n) ⟨j.val + 1, by omega⟩ = sj := rfl
      rw [hsi_def, hsj_def]
      ext x
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      rcases eq_or_ne x i0 with rfl | h0
      · simp only [si, sj, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi0j0 hi0j1,
          Equiv.swap_apply_of_ne_of_ne hi1j0 hi1j1]
      · rcases eq_or_ne x i1 with rfl | h1
        · simp only [si, sj, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi1j0 hi1j1,
            Equiv.swap_apply_of_ne_of_ne hi0j0 hi0j1]
        · rcases eq_or_ne x j0 with rfl | h2
          · simp only [si, sj, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi0j0.symm hi1j0.symm,
              Equiv.swap_apply_of_ne_of_ne hi0j1.symm hi1j1.symm]
          · rcases eq_or_ne x j1 with rfl | h3
            · simp only [si, sj, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hi0j1.symm hi1j1.symm,
                Equiv.swap_apply_of_ne_of_ne hi0j0.symm hi1j0.symm]
            · simp only [si, sj, Equiv.swap_apply_of_ne_of_ne h0 h1,
                Equiv.swap_apply_of_ne_of_ne h2 h3])
    (fun i j hij => by
      let a : Fin n := ⟨i.val, by omega⟩
      let b : Fin n := ⟨i.val + 1, by omega⟩
      let c : Fin n := ⟨j.val + 1, by omega⟩
      have hjb : (⟨j.val, by omega⟩ : Fin n) = b := by ext; simp [b, hij]
      have hab : a ≠ b := by simp [a, b, Fin.mk.injEq]
      have hbc : b ≠ c := by simp [b, c, Fin.mk.injEq]; omega
      have hac : a ≠ c := by simp [a, c, Fin.mk.injEq]; omega
      let si := Equiv.swap a b
      let sj := Equiv.swap b c
      have hsi_a : si a = b := Equiv.swap_apply_left a b
      have hsi_b : si b = a := Equiv.swap_apply_right a b
      have hsi_c : si c = c := Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
      have hsj_a : sj a = a := Equiv.swap_apply_of_ne_of_ne hab hac
      have hsj_b : sj b = c := Equiv.swap_apply_left b c
      have hsj_c : sj c = b := Equiv.swap_apply_right b c
      have hsi_def : Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ = si := rfl
      have hsj_def : Equiv.swap (⟨j.val, by omega⟩ : Fin n) ⟨j.val + 1, by omega⟩ = sj := by
        rw [hjb]
      rw [hsi_def, hsj_def]
      ext x
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      rcases eq_or_ne x a with rfl | hxa
      · simp only [hsi_a, hsi_c, hsj_a, hsj_b]
      · rcases eq_or_ne x b with rfl | hxb
        · simp only [hsi_a, hsi_b, hsi_c, hsj_a, hsj_b, hsj_c]
        · rcases eq_or_ne x c with rfl | hxc
          · simp only [hsi_b, hsi_c, hsj_a, hsj_c]
          · simp only [si, sj, Equiv.swap_apply_of_ne_of_ne hxa hxb,
              Equiv.swap_apply_of_ne_of_ne hxb hxc])

private lemma braid2_comm (x y : BraidGroup 2) : x * y = y * x := by
  have hcomm_gen : ∀ z : BraidGroup 2, z * σ ⟨0, by omega⟩ = σ ⟨0, by omega⟩ * z := by
    let H : Subgroup (BraidGroup 2) :=
      { carrier := { z | z * σ ⟨0, by omega⟩ = σ ⟨0, by omega⟩ * z }
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb => by
          change (a * b) * σ ⟨0, by omega⟩ = σ ⟨0, by omega⟩ * (a * b)
          rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
        inv_mem' := fun {a} ha => by
          change a⁻¹ * σ ⟨0, by omega⟩ = σ ⟨0, by omega⟩ * a⁻¹
          exact inv_mul_eq_of_eq_mul (by rw [← mul_assoc, ha, mul_assoc, mul_inv_cancel, mul_one]) }
    exact PresentedGroup.generated_by (artinRelators 2) H fun j => by
      have hj : j = ⟨0, by omega⟩ := by ext; omega
      subst hj
      rfl
  let K : Subgroup (BraidGroup 2) :=
    { carrier := { w | x * w = w * x }
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change x * (a * b) = (a * b) * x
        rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
      inv_mem' := fun {a} ha => by
        change x * a⁻¹ = a⁻¹ * x
        exact eq_inv_mul_of_mul_eq (by rw [← mul_assoc, ← ha, mul_assoc, mul_inv_cancel, mul_one]) }
  exact PresentedGroup.generated_by (artinRelators 2) K (fun j => by
    have hj : j = ⟨0, by omega⟩ := by ext; omega
    subst hj
    change x * σ ⟨0, by omega⟩ = σ ⟨0, by omega⟩ * x
    exact hcomm_gen x) y

private lemma not_surj_braid2 {n : ℕ} (hn : 3 ≤ n) (f : BraidGroup 2 →* BraidGroup n) :
    ¬ Function.Surjective f := by
  intro hf
  have hcomm_n : ∀ u v : BraidGroup n, u * v = v * u := by
    intro u v
    obtain ⟨x, rfl⟩ := hf u
    obtain ⟨y, rfl⟩ := hf v
    rw [← map_mul, ← map_mul, braid2_comm]
  have h01 := congrArg (permRep n) (hcomm_n (σ ⟨0, by omega⟩) (σ ⟨1, by omega⟩))
  rw [map_mul, map_mul, permRep, braidToGroup_σ, braidToGroup_σ] at h01
  have h01_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.mk.injEq]
  have h02_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.mk.injEq]
  have hv := congrArg (fun p : Equiv.Perm (Fin n) => (p ⟨0, by omega⟩).val) h01
  change ((Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ *
      Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩) ⟨0, by omega⟩).val =
    ((Equiv.swap (⟨1, by omega⟩ : Fin n) ⟨2, by omega⟩ *
      Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) ⟨0, by omega⟩).val at hv
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne h01_ne h02_ne, Equiv.swap_apply_left,
    Equiv.swap_apply_left] at hv
  simp at hv

private def pref (m : ℕ) : ℕ → BraidGroup m
  | 0 => 1
  | k + 1 => if h : k < m - 1 then pref m k * σ ⟨k, h⟩ else pref m k

private def suf (m : ℕ) : ℕ → BraidGroup m
  | 0 => 1
  | k + 1 => if h : k < m - 1 then σ ⟨k, h⟩ * suf m k else suf m k

private def halfTwist (m : ℕ) : ℕ → BraidGroup m
  | 0 => 1
  | k + 1 => pref m (k + 1) * halfTwist m k

private lemma σ_comm_pref {m : ℕ} (k : ℕ) (i : Generator m) (hk : k < i.val) :
    σ i * pref m k = pref m k * σ i := by
  induction k with
  | zero => simp [pref]
  | succ k ih =>
    simp only [pref]
    split_ifs with h
    · rw [← mul_assoc, ih (by omega), mul_assoc, ← σ_comm (i := ⟨k, h⟩) (j := i) (by simp; omega),
        ← mul_assoc]
    · exact ih (by omega)

private lemma σ_comm_suf {m : ℕ} (k : ℕ) (i : Generator m) (hk : k < i.val) :
    σ i * suf m k = suf m k * σ i := by
  induction k with
  | zero => simp [suf]
  | succ k ih =>
    simp only [suf]
    split_ifs with h
    · rw [← mul_assoc, ← σ_comm (i := ⟨k, h⟩) (j := i) (by simp; omega), mul_assoc,
        ih (by omega), ← mul_assoc]
    · exact ih (by omega)

private lemma σ_comm_halfTwist {m : ℕ} (k : ℕ) (i : Generator m) (hk : k < i.val) :
    σ i * halfTwist m k = halfTwist m k * σ i := by
  induction k with
  | zero => simp [halfTwist]
  | succ k ih =>
    rw [halfTwist, ← mul_assoc, σ_comm_pref (k + 1) i hk, mul_assoc, ih (by omega), ← mul_assoc]

private lemma halfTwist_eq_mul_suf {m : ℕ} :
    ∀ k : ℕ, k + 1 ≤ m - 1 → halfTwist m (k + 1) = halfTwist m k * suf m (k + 1)
  | 0, h => by
    simp [halfTwist, pref, suf, show 0 < m - 1 by omega]
  | k + 1, h => by
    have hk : k + 1 < m - 1 := by omega
    have hcomm := σ_comm_halfTwist k ⟨k + 1, hk⟩ (by simp)
    have ih := @halfTwist_eq_mul_suf m k (by omega)
    calc halfTwist m (k + 2)
        = pref m (k + 2) * halfTwist m (k + 1) := rfl
      _ = (pref m (k + 1) * σ ⟨k + 1, hk⟩) * (halfTwist m k * suf m (k + 1)) := by
          rw [pref, dif_pos hk, ih]
      _ = pref m (k + 1) * ((σ ⟨k + 1, hk⟩ * halfTwist m k) * suf m (k + 1)) := by
          simp only [mul_assoc]
      _ = pref m (k + 1) * ((halfTwist m k * σ ⟨k + 1, hk⟩) * suf m (k + 1)) := by
          rw [hcomm]
      _ = (pref m (k + 1) * halfTwist m k) * (σ ⟨k + 1, hk⟩ * suf m (k + 1)) := by
          simp only [mul_assoc]
      _ = halfTwist m (k + 1) * suf m (k + 2) := by
          simp [halfTwist, suf, hk]

private lemma σ_mul_pref {m : ℕ} :
    ∀ k i : ℕ, 1 ≤ i → i < k → k ≤ m - 1 →
      ∀ (hi : i < m - 1) (hi1 : i - 1 < m - 1),
      σ ⟨i, hi⟩ * pref m k = pref m k * σ ⟨i - 1, hi1⟩
  | 0, _, _, hi0, _, _, _ => by omega
  | k + 1, i, hi_ge, hik, hkm, hi, hi1 => by
    have hk : k < m - 1 := by omega
    rw [pref, dif_pos hk]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hik) with hik' | rfl
    · rw [← mul_assoc, σ_mul_pref k i hi_ge hik' (by omega) hi hi1, mul_assoc,
        σ_comm (i := ⟨i - 1, hi1⟩) (j := ⟨k, hk⟩) (by simp; omega), ← mul_assoc]
    · have hk1 : i - 1 < m - 1 := hi1
      have hpref : pref m i = pref m (i - 1) * σ ⟨i - 1, hk1⟩ := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        simp [pref, hk1]
      have hcomm := σ_comm_pref (i - 1) ⟨i, hi⟩ (by simp; omega)
      calc σ ⟨i, hi⟩ * (pref m i * σ ⟨i, hk⟩)
          = σ ⟨i, hi⟩ * ((pref m (i - 1) * σ ⟨i - 1, hk1⟩) * σ ⟨i, hi⟩) := by rw [hpref]
        _ = (σ ⟨i, hi⟩ * pref m (i - 1)) * σ ⟨i - 1, hk1⟩ * σ ⟨i, hi⟩ := by
            simp only [mul_assoc]
        _ = (pref m (i - 1) * σ ⟨i, hi⟩) * σ ⟨i - 1, hk1⟩ * σ ⟨i, hi⟩ := by rw [hcomm]
        _ = pref m (i - 1) * (σ ⟨i, hi⟩ * σ ⟨i - 1, hk1⟩ * σ ⟨i, hi⟩) := by
            simp only [mul_assoc]
        _ = pref m (i - 1) * (σ ⟨i - 1, hk1⟩ * σ ⟨i, hi⟩ * σ ⟨i - 1, hk1⟩) := by
            rw [← σ_braid (i := ⟨i - 1, hk1⟩) (j := ⟨i, hi⟩) (by simp; omega)]
        _ = ((pref m (i - 1) * σ ⟨i - 1, hk1⟩) * σ ⟨i, hi⟩) * σ ⟨i - 1, hk1⟩ := by
            simp only [mul_assoc]
        _ = pref m i * σ ⟨i, hi⟩ * σ ⟨i - 1, hi1⟩ := by rw [← hpref]

private lemma σ_mul_suf {m : ℕ} :
    ∀ k j : ℕ, j + 1 < k → k ≤ m - 1 →
      ∀ (hj : j < m - 1) (hj1 : j + 1 < m - 1),
      σ ⟨j, hj⟩ * suf m k = suf m k * σ ⟨j + 1, hj1⟩
  | 0, _, hj0, _, _, _ => by omega
  | k + 1, j, hjk, hkm, hj, hj1 => by
    have hk : k < m - 1 := by omega
    rw [suf, dif_pos hk]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hjk' | rfl
    · rw [← mul_assoc, σ_comm (i := ⟨j, hj⟩) (j := ⟨k, hk⟩) (by simp; omega), mul_assoc,
        σ_mul_suf k j hjk' (by omega) hj hj1, ← mul_assoc]
    · have hk1 : j < m - 1 := hj
      have hsuf : suf m (j + 1) = σ ⟨j, hk1⟩ * suf m j := by
        simp [suf, hk1]
      have hcomm := σ_comm_suf j ⟨j + 1, hk⟩ (by simp)
      calc σ ⟨j, hj⟩ * (σ ⟨j + 1, hk⟩ * suf m (j + 1))
          = σ ⟨j, hj⟩ * (σ ⟨j + 1, hk⟩ * (σ ⟨j, hk1⟩ * suf m j)) := by rw [hsuf]
        _ = (σ ⟨j, hj⟩ * σ ⟨j + 1, hk⟩ * σ ⟨j, hk1⟩) * suf m j := by
            simp only [mul_assoc]
        _ = (σ ⟨j + 1, hk⟩ * σ ⟨j, hk1⟩ * σ ⟨j + 1, hk⟩) * suf m j := by
            rw [σ_braid (i := ⟨j, hj⟩) (j := ⟨j + 1, hk⟩) rfl]
        _ = σ ⟨j + 1, hk⟩ * σ ⟨j, hk1⟩ * (σ ⟨j + 1, hk⟩ * suf m j) := by
            simp only [mul_assoc]
        _ = σ ⟨j + 1, hk⟩ * σ ⟨j, hk1⟩ * (suf m j * σ ⟨j + 1, hk⟩) := by rw [hcomm]
        _ = σ ⟨j + 1, hk⟩ * (σ ⟨j, hk1⟩ * suf m j) * σ ⟨j + 1, hj1⟩ := by
            simp only [mul_assoc]
        _ = σ ⟨j + 1, hk⟩ * suf m (j + 1) * σ ⟨j + 1, hj1⟩ := by rw [← hsuf]

private lemma σ_mul_halfTwist {m : ℕ} :
    ∀ k i : ℕ, k ≤ m - 1 → i < k →
      ∀ (hi : i < m - 1) (hi' : k - 1 - i < m - 1),
      σ ⟨i, hi⟩ * halfTwist m k = halfTwist m k * σ ⟨k - 1 - i, hi'⟩
  | 0, _, _, hi0, _, _ => by omega
  | 1, 0, hkm, _, hi, hi' => by
    simp only [halfTwist, pref, dif_pos (by omega : 0 < m - 1), one_mul, mul_one]
  | k + 2, i, hkm, hik, hi, hi' => by
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · have h0' : k < m - 1 := by omega
      have ih := σ_mul_halfTwist (k + 1) 0 (by omega) (by omega) hi h0'
      have hidx0 : (⟨k + 1 - 1 - 0, h0'⟩ : Generator m) = ⟨k, h0'⟩ := by ext; simp
      rw [hidx0] at ih
      have hsuf := σ_mul_suf (k + 2) k (by omega) hkm h0' hi'
      calc σ ⟨0, hi⟩ * halfTwist m (k + 2)
          = σ ⟨0, hi⟩ * (halfTwist m (k + 1) * suf m (k + 2)) := by
            rw [halfTwist_eq_mul_suf (k + 1) hkm]
        _ = (σ ⟨0, hi⟩ * halfTwist m (k + 1)) * suf m (k + 2) := (mul_assoc _ _ _).symm
        _ = (halfTwist m (k + 1) * σ ⟨k, h0'⟩) * suf m (k + 2) := by rw [ih]
        _ = halfTwist m (k + 1) * (σ ⟨k, h0'⟩ * suf m (k + 2)) := mul_assoc _ _ _
        _ = halfTwist m (k + 1) * (suf m (k + 2) * σ ⟨k + 1, hi'⟩) := by rw [hsuf]
        _ = (halfTwist m (k + 1) * suf m (k + 2)) * σ ⟨k + 1, hi'⟩ := (mul_assoc _ _ _).symm
        _ = halfTwist m (k + 2) * σ ⟨k + 1, hi'⟩ := by
            rw [← halfTwist_eq_mul_suf (k + 1) hkm]
    · have hi1 : i - 1 < m - 1 := by omega
      have hpref := σ_mul_pref (k + 2) i hi_pos hik hkm hi hi1
      have ih := σ_mul_halfTwist (k + 1) (i - 1) (by omega) (by omega) hi1 (by omega)
      have hidx' : (⟨k + 1 - 1 - (i - 1), by omega⟩ : Generator m) = ⟨k + 2 - 1 - i, hi'⟩ := by
        ext; simp; omega
      rw [hidx'] at ih
      calc σ ⟨i, hi⟩ * halfTwist m (k + 2)
          = (σ ⟨i, hi⟩ * pref m (k + 2)) * halfTwist m (k + 1) := (mul_assoc _ _ _).symm
        _ = (pref m (k + 2) * σ ⟨i - 1, hi1⟩) * halfTwist m (k + 1) := by rw [hpref]
        _ = pref m (k + 2) * (σ ⟨i - 1, hi1⟩ * halfTwist m (k + 1)) := mul_assoc _ _ _
        _ = pref m (k + 2) * (halfTwist m (k + 1) * σ ⟨k + 2 - 1 - i, hi'⟩) := by rw [ih]
        _ = halfTwist m (k + 2) * σ ⟨k + 2 - 1 - i, hi'⟩ := by rw [← mul_assoc]; rfl

private lemma halfTwist_sq_mem_center {m : ℕ} (hm : 2 ≤ m) :
    (halfTwist m (m - 1)) ^ 2 ∈ Subgroup.center (BraidGroup m) := by
  rw [Subgroup.mem_center_iff]
  let z := (halfTwist m (m - 1)) ^ 2
  let H : Subgroup (BraidGroup m) :=
    { carrier := { x | x * z = z * x }
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        change (a * b) * z = z * (a * b)
        rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
      inv_mem' := fun {a} ha => by
        change a⁻¹ * z = z * a⁻¹
        exact inv_mul_eq_of_eq_mul (by rw [← mul_assoc, ha, mul_assoc, mul_inv_cancel, mul_one]) }
  intro g
  refine PresentedGroup.generated_by (artinRelators m) H (fun i => ?_) g
  change σ i * z = z * σ i
  dsimp [z]
  rw [sq]
  have h1 := σ_mul_halfTwist (m - 1) i.val le_rfl i.isLt i.isLt (by omega)
  have h2 := σ_mul_halfTwist (m - 1) (m - 1 - 1 - i.val) le_rfl (by omega) (by omega) (by omega)
  have heq : (⟨m - 1 - 1 - (m - 1 - 1 - i.val), by omega⟩ : Generator m) = i := by
    ext; simp; omega
  rw [heq] at h2
  calc σ i * (halfTwist m (m - 1) * halfTwist m (m - 1))
      = (σ i * halfTwist m (m - 1)) * halfTwist m (m - 1) := (mul_assoc _ _ _).symm
    _ = (halfTwist m (m - 1) * σ ⟨m - 1 - 1 - i.val, by omega⟩) * halfTwist m (m - 1) := by
        rw [h1]
    _ = halfTwist m (m - 1) * (σ ⟨m - 1 - 1 - i.val, by omega⟩ * halfTwist m (m - 1)) :=
        mul_assoc _ _ _
    _ = halfTwist m (m - 1) * (halfTwist m (m - 1) * σ i) := by rw [h2]
    _ = (halfTwist m (m - 1) * halfTwist m (m - 1)) * σ i := (mul_assoc _ _ _).symm

private lemma ab_pref {m : ℕ} :
    ∀ k : ℕ, k ≤ m - 1 → Multiplicative.toAdd (ab m (pref m k)) = (k : ℤ)
  | 0, _ => by simp [pref]
  | k + 1, hk => by
    have hk' : k < m - 1 := by omega
    rw [pref, dif_pos hk', map_mul, toAdd_mul, ab_σ, toAdd_ofAdd, ab_pref k (by omega)]
    omega

private lemma ab_halfTwist_sq {m : ℕ} (hm : 2 ≤ m) :
    Multiplicative.toAdd (ab m ((halfTwist m (m - 1)) ^ 2)) = (m : ℤ) * ((m : ℤ) - 1) := by
  have h2 : ∀ k : ℕ, k ≤ m - 1 →
      2 * Multiplicative.toAdd (ab m (halfTwist m k)) = (k : ℤ) * ((k : ℤ) + 1) := by
    intro k hk
    induction k with
    | zero => simp [halfTwist]
    | succ k ih =>
      rw [halfTwist, map_mul, toAdd_mul, ab_pref (k + 1) hk, mul_add, ih (by omega)]
      push_cast
      ring
  have h := h2 (m - 1) le_rfl
  rw [sq, map_mul, toAdd_mul, ← two_mul, h]
  have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := Int.ofNat_sub (by omega)
  rw [hm1]
  ring

private structure CrossGroup (n : ℕ) where
  count : Sym2 (Fin n) → ℤ
  perm : Equiv.Perm (Fin n)

private lemma CrossGroup.ext {n : ℕ} {x y : CrossGroup n}
    (hc : x.count = y.count) (hp : x.perm = y.perm) : x = y := by
  cases x
  cases y
  congr

private instance {n : ℕ} : Group (CrossGroup n) where
  one := ⟨0, 1⟩
  mul x y := ⟨fun p => x.count p + y.count (Sym2.map x.perm p), y.perm * x.perm⟩
  inv x := ⟨fun p => -x.count (Sym2.map (x.perm⁻¹ : Equiv.Perm (Fin n)) p), x.perm⁻¹⟩
  mul_assoc x y z := by
    apply CrossGroup.ext
    · ext p
      change x.count p + y.count (Sym2.map x.perm p) +
          z.count (Sym2.map (y.perm * x.perm) p) =
        x.count p + (y.count (Sym2.map x.perm p) +
          z.count (Sym2.map y.perm (Sym2.map x.perm p)))
      rw [Sym2.map_map]
      have hcomp : ((y.perm : Fin n → Fin n) ∘ x.perm) = (y.perm * x.perm : Equiv.Perm (Fin n)) := rfl
      rw [hcomp, add_assoc]
    · exact (mul_assoc z.perm y.perm x.perm).symm
  one_mul x := by
    apply CrossGroup.ext
    · ext p
      change 0 + x.count (Sym2.map (1 : Equiv.Perm (Fin n)) p) = x.count p
      rw [zero_add]
      have hid : ((1 : Equiv.Perm (Fin n)) : Fin n → Fin n) = id := rfl
      rw [hid, Sym2.map_id]
      rfl
    · exact mul_one x.perm
  mul_one x := by
    apply CrossGroup.ext
    · ext p
      change x.count p + 0 = x.count p
      rw [add_zero]
    · exact one_mul x.perm
  inv_mul_cancel x := by
    apply CrossGroup.ext
    · ext p
      change -x.count (Sym2.map (x.perm⁻¹ : Equiv.Perm (Fin n)) p) +
          x.count (Sym2.map (x.perm⁻¹ : Equiv.Perm (Fin n)) p) = 0
      rw [neg_add_cancel]
    · exact mul_inv_cancel x.perm

private lemma CrossGroup.mul_count {n : ℕ} (x y : CrossGroup n) (p : Sym2 (Fin n)) :
    (x * y).count p = x.count p + y.count (Sym2.map x.perm p) := rfl

private lemma CrossGroup.mul_perm {n : ℕ} (x y : CrossGroup n) :
    (x * y).perm = y.perm * x.perm := rfl

private lemma CrossGroup.inv_count {n : ℕ} (x : CrossGroup n) (p : Sym2 (Fin n)) :
    (x⁻¹).count p = -x.count (Sym2.map (x.perm⁻¹ : Equiv.Perm (Fin n)) p) := rfl

private lemma CrossGroup.inv_perm {n : ℕ} (x : CrossGroup n) :
    (x⁻¹).perm = x.perm⁻¹ := rfl

private def crossGen {n : ℕ} (i : Generator n) : CrossGroup n :=
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  ⟨fun p => if p = s(a, b) then 1 else 0, Equiv.swap a b⟩

private lemma crossGen_count {n : ℕ} (i : Generator n) (p : Sym2 (Fin n)) :
    (crossGen i).count p =
      if p = s((⟨i.val, by omega⟩ : Fin n), ⟨i.val + 1, by omega⟩) then 1 else 0 := rfl

private lemma crossGen_perm {n : ℕ} (i : Generator n) :
    (crossGen i).perm = Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ := rfl

private noncomputable def crossRep (n : ℕ) : BraidGroup n →* CrossGroup n :=
  braidToGroup crossGen
    (fun i j hij => by
      let i0 : Fin n := ⟨i.val, by omega⟩
      let i1 : Fin n := ⟨i.val + 1, by omega⟩
      let j0 : Fin n := ⟨j.val, by omega⟩
      let j1 : Fin n := ⟨j.val + 1, by omega⟩
      let si := Equiv.swap i0 i1
      let sj := Equiv.swap j0 j1
      have hi0j0 : i0 ≠ j0 := by simp [i0, j0, Fin.mk.injEq]; omega
      have hi0j1 : i0 ≠ j1 := by simp [i0, j1, Fin.mk.injEq]; omega
      have hi1j0 : i1 ≠ j0 := by simp [i1, j0, Fin.mk.injEq]; omega
      have hi1j1 : i1 ≠ j1 := by simp [i1, j1, Fin.mk.injEq]; omega
      have hij_perm : sj * si = si * sj := by
        ext x
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        rcases eq_or_ne x i0 with rfl | h0
        · simp only [si, sj, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi0j0 hi0j1,
            Equiv.swap_apply_of_ne_of_ne hi1j0 hi1j1]
        · rcases eq_or_ne x i1 with rfl | h1
          · simp only [si, sj, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hi1j0 hi1j1,
              Equiv.swap_apply_of_ne_of_ne hi0j0 hi0j1]
          · rcases eq_or_ne x j0 with rfl | h2
            · simp only [si, sj, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hi0j0.symm hi1j0.symm,
                Equiv.swap_apply_of_ne_of_ne hi0j1.symm hi1j1.symm]
            · rcases eq_or_ne x j1 with rfl | h3
              · simp only [si, sj, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne hi0j1.symm hi1j1.symm,
                  Equiv.swap_apply_of_ne_of_ne hi0j0.symm hi1j0.symm]
              · simp only [si, sj, Equiv.swap_apply_of_ne_of_ne h0 h1,
                  Equiv.swap_apply_of_ne_of_ne h2 h3]
      have hsi_j : Sym2.map si s(j0, j1) = s(j0, j1) := by
        have h0 : si j0 = j0 := Equiv.swap_apply_of_ne_of_ne hi0j0.symm hi1j0.symm
        have h1 : si j1 = j1 := Equiv.swap_apply_of_ne_of_ne hi0j1.symm hi1j1.symm
        rw [Sym2.map_mk, h0, h1]
      have hsj_i : Sym2.map sj s(i0, i1) = s(i0, i1) := by
        have h0 : sj i0 = i0 := Equiv.swap_apply_of_ne_of_ne hi0j0 hi0j1
        have h1 : sj i1 = i1 := Equiv.swap_apply_of_ne_of_ne hi1j0 hi1j1
        rw [Sym2.map_mk, h0, h1]
      apply CrossGroup.ext
      · ext p
        change (if p = s(i0, i1) then (1 : ℤ) else 0) +
            (if Sym2.map si p = s(j0, j1) then 1 else 0) =
          (if p = s(j0, j1) then 1 else 0) +
            (if Sym2.map sj p = s(i0, i1) then 1 else 0)
        have hi_iff : Sym2.map si p = s(j0, j1) ↔ p = s(j0, j1) := by
          conv_lhs => rw [← hsi_j]
          exact (Sym2.map.injective si.injective).eq_iff
        have hj_iff : Sym2.map sj p = s(i0, i1) ↔ p = s(i0, i1) := by
          conv_lhs => rw [← hsj_i]
          exact (Sym2.map.injective sj.injective).eq_iff
        simp only [hi_iff, hj_iff, add_comm]
      · exact hij_perm)
    (fun i j hij => by
      let a : Fin n := ⟨i.val, by omega⟩
      let b : Fin n := ⟨i.val + 1, by omega⟩
      let c : Fin n := ⟨j.val + 1, by omega⟩
      have hjb : (⟨j.val, by omega⟩ : Fin n) = b := by ext; simp [b, hij]
      let si := Equiv.swap a b
      let sj := Equiv.swap b c
      have hab : a ≠ b := by simp [a, b, Fin.mk.injEq]
      have hbc : b ≠ c := by simp [b, c, Fin.mk.injEq]; omega
      have hac : a ≠ c := by simp [a, c, Fin.mk.injEq]; omega
      have hsi_a : si a = b := Equiv.swap_apply_left a b
      have hsi_b : si b = a := Equiv.swap_apply_right a b
      have hsi_c : si c = c := Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
      have hsj_a : sj a = a := Equiv.swap_apply_of_ne_of_ne hab hac
      have hsj_b : sj b = c := Equiv.swap_apply_left b c
      have hsj_c : sj c = b := Equiv.swap_apply_right b c
      have hbraid_perm : si * (sj * si) = sj * (si * sj) := by
        ext x
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        rcases eq_or_ne x a with rfl | hxa
        · simp only [hsi_a, hsi_c, hsj_a, hsj_b]
        · rcases eq_or_ne x b with rfl | hxb
          · simp only [hsi_a, hsi_b, hsi_c, hsj_a, hsj_b, hsj_c]
          · rcases eq_or_ne x c with rfl | hxc
            · simp only [hsi_b, hsi_c, hsj_a, hsj_c]
            · simp only [si, sj, Equiv.swap_apply_of_ne_of_ne hxa hxb,
                Equiv.swap_apply_of_ne_of_ne hxb hxc]
      have h1_eq : Sym2.map si s(a, c) = s(b, c) := by
        rw [Sym2.map_mk, hsi_a, hsi_c]
      have h2_eq : Sym2.map (sj * si) s(b, c) = s(a, b) := by
        rw [Sym2.map_mk, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsi_b, hsi_c, hsj_a, hsj_c]
      have h3_eq : Sym2.map sj s(a, c) = s(a, b) := by
        rw [Sym2.map_mk, hsj_a, hsj_c]
      have h4_eq : Sym2.map (si * sj) s(a, b) = s(b, c) := by
        rw [Sym2.map_mk, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsj_a, hsj_b, hsi_a, hsi_c]
      have hia : (⟨i.val, by omega⟩ : Fin n) = a := rfl
      have hib : (⟨i.val + 1, by omega⟩ : Fin n) = b := rfl
      have hjc : (⟨j.val + 1, by omega⟩ : Fin n) = c := rfl
      have hsi_def : Equiv.swap a b = si := rfl
      have hsj_def : Equiv.swap b c = sj := rfl
      apply CrossGroup.ext
      · ext p
        simp only [CrossGroup.mul_count, CrossGroup.mul_perm, crossGen_count, crossGen_perm,
          hia, hib, hjb, hjc, hsi_def, hsj_def]
        have e1 : Sym2.map si p = s(b, c) ↔ p = s(a, c) := by
          conv_lhs => rw [← h1_eq]
          exact (Sym2.map.injective si.injective).eq_iff
        have e2 : Sym2.map (sj * si) p = s(a, b) ↔ p = s(b, c) := by
          conv_lhs => rw [← h2_eq]
          exact (Sym2.map.injective (sj * si).injective).eq_iff
        have e3 : Sym2.map sj p = s(a, b) ↔ p = s(a, c) := by
          conv_lhs => rw [← h3_eq]
          exact (Sym2.map.injective sj.injective).eq_iff
        have e4 : Sym2.map (si * sj) p = s(b, c) ↔ p = s(a, b) := by
          conv_lhs => rw [← h4_eq]
          exact (Sym2.map.injective (si * sj).injective).eq_iff
        simp only [e1, e2, e3, e4]
        ac_rfl
      · simp only [CrossGroup.mul_perm, crossGen_perm, hia, hib, hjb, hjc, hsi_def, hsj_def]
        exact hbraid_perm)

private def offDiagPairs (n : ℕ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun p => ¬ p.IsDiag

private def sumOffDiag {n : ℕ} (c : Sym2 (Fin n) → ℤ) : ℤ :=
  ∑ p ∈ offDiagPairs n, c p

private lemma sumOffDiag_map {n : ℕ} (π : Equiv.Perm (Fin n)) (c : Sym2 (Fin n) → ℤ) :
    sumOffDiag (fun p => c (Sym2.map π p)) = sumOffDiag c := by
  refine Finset.sum_bij (fun p _ => Sym2.map π p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [Sym2.isDiag_map π.injective]
  · intro p1 _ p2 _ h
    exact (Sym2.map.injective π.injective) h
  · intro q hq
    refine ⟨Sym2.map (π⁻¹ : Equiv.Perm (Fin n)) q, ?_, ?_⟩
    · simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      rwa [Sym2.isDiag_map π⁻¹.injective]
    · rw [Sym2.map_map]
      have hcomp : ((π : Fin n → Fin n) ∘ (π⁻¹ : Equiv.Perm (Fin n))) = id :=
        funext fun x => π.apply_symm_apply x
      rw [hcomp, Sym2.map_id]
      rfl

private lemma sumOffDiag_crossRep {n : ℕ} (x : BraidGroup n) :
    sumOffDiag (crossRep n x).count = Multiplicative.toAdd (ab n x) := by
  let ψ : BraidGroup n →* Multiplicative ℤ :=
    { toFun := fun y => Multiplicative.ofAdd (sumOffDiag (crossRep n y).count)
      map_one' := by
        have h1 : (1 : CrossGroup n).count = 0 := rfl
        simp [sumOffDiag, h1]
      map_mul' := fun y z => by
        rw [map_mul]
        change Multiplicative.ofAdd (sumOffDiag ((crossRep n y * crossRep n z).count)) =
          Multiplicative.ofAdd (sumOffDiag (crossRep n y).count) *
            Multiplicative.ofAdd (sumOffDiag (crossRep n z).count)
        dsimp only [sumOffDiag]
        simp only [CrossGroup.mul_count]
        rw [Finset.sum_add_distrib]
        change Multiplicative.ofAdd (sumOffDiag (crossRep n y).count +
            sumOffDiag fun p => (crossRep n z).count (Sym2.map (crossRep n y).perm p)) =
          Multiplicative.ofAdd (sumOffDiag (crossRep n y).count) *
            Multiplicative.ofAdd (sumOffDiag (crossRep n z).count)
        rw [sumOffDiag_map, ofAdd_add] }
  have hψ : ψ = ab n := by
    apply PresentedGroup.ext
    intro i
    change Multiplicative.ofAdd (sumOffDiag (crossRep n (σ i)).count) = ab n (σ i)
    rw [crossRep, braidToGroup_σ, ab_σ]
    congr 1
    dsimp [sumOffDiag, crossGen]
    have hmem : s((⟨i.val, by omega⟩ : Fin n), ⟨i.val + 1, by omega⟩) ∈ offDiagPairs n := by
      simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
      simp [Fin.ext_iff]
    rw [Finset.sum_ite_eq']
    simp [hmem]
  exact congrArg (fun φ : BraidGroup n →* Multiplicative ℤ => Multiplicative.toAdd (φ x)) hψ

private def paritySubgroup (n : ℕ) : Subgroup (CrossGroup n) where
  carrier := { x | ∀ a b : Fin n, a < b →
    (x.count s(a, b) : ZMod 2) = if x.perm a < x.perm b then 0 else 1 }
  one_mem' := fun a b hab => by
    change ((0 : ℤ) : ZMod 2) = if (1 : Equiv.Perm (Fin n)) a < (1 : Equiv.Perm (Fin n)) b then 0 else 1
    simp [hab]
  mul_mem' := fun {x y} hx hy a b hab => by
    change ((x.count s(a, b) + y.count (Sym2.map (x.perm : Equiv.Perm (Fin n)) s(a, b)) : ℤ) : ZMod 2) =
      if y.perm (x.perm a) < y.perm (x.perm b) then 0 else 1
    rw [Int.cast_add, hx a b hab, Sym2.map_mk]
    have hne : x.perm a ≠ x.perm b := x.perm.injective.ne hab.ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [if_pos hlt, zero_add, hy _ _ hlt]
    · rw [if_neg (not_lt_of_gt hgt), Sym2.eq_swap, hy _ _ hgt]
      have hne2 : y.perm (x.perm a) ≠ y.perm (x.perm b) := y.perm.injective.ne hne
      rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
      · rw [if_neg (not_lt_of_gt hlt2), if_pos hlt2]
        decide
      · rw [if_pos hgt2, if_neg (not_lt_of_gt hgt2), add_zero]
  inv_mem' := fun {x} hx a b hab => by
    rw [CrossGroup.inv_count, CrossGroup.inv_perm]
    rw [Int.cast_neg, Sym2.map_mk]
    have hne : x.perm⁻¹ a ≠ x.perm⁻¹ b := x.perm⁻¹.injective.ne hab.ne
    have hneg : ∀ z : ZMod 2, -z = z := fun z => by fin_cases z <;> rfl
    rw [hneg]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hx _ _ hlt, if_pos hlt]
      simp [hab]
    · rw [Sym2.eq_swap, hx _ _ hgt, if_neg (not_lt_of_gt hgt)]
      simp [not_lt_of_gt hab]

private lemma crossRep_mem_paritySubgroup {n : ℕ} (z : BraidGroup n) :
    crossRep n z ∈ paritySubgroup n := by
  refine PresentedGroup.generated_by (artinRelators n)
    ((paritySubgroup n).comap (crossRep n)) (fun i => ?_) z
  change crossRep n (σ i) ∈ paritySubgroup n
  rw [crossRep, braidToGroup_σ]
  intro a b hab
  dsimp only [crossGen]
  rcases a with ⟨av, ha⟩
  rcases b with ⟨bv, hb⟩
  simp only [Sym2.eq_iff, Equiv.swap_apply_def, Fin.lt_def, Fin.mk.injEq] at hab ⊢
  split_ifs <;> simp_all <;> omega

private lemma perm_eq_one_of_comm_adj {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n))
    (hcomm : ∀ i : Generator n,
      Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ * π =
        π * Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) :
    π = 1 := by
  have hpair : ∀ (i : ℕ) (hi : i + 1 < n) (x : Fin n),
      (x.val = i ∨ x.val = i + 1) ↔ ((π x).val = i ∨ (π x).val = i + 1) := by
    intro i hi x
    let s := Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩
    have hs : s * π = π * s := hcomm ⟨i, by omega⟩
    have h1 : s (π x) = π (s x) := by
      have := congrArg (fun p : Equiv.Perm (Fin n) => p x) hs
      exact this
    have hneq : ∀ y : Fin n, s y ≠ y ↔ (y.val = i ∨ y.val = i + 1) := by
      intro y
      rcases y with ⟨yv, hyv⟩
      simp only [s, Equiv.swap_apply_def, Fin.mk.injEq]
      split_ifs <;> simp [Fin.mk.injEq] <;> omega
    rw [← hneq x, ← hneq (π x), h1]
    exact ⟨fun hx hpx => hx (π.injective hpx), fun hpx hx => hpx (congrArg π hx)⟩
  have hmid : ∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k + 1 < n), π ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
    intro k hk1 hk2
    have ha := (hpair (k - 1) (by omega) ⟨k, by omega⟩).mp (Or.inr (by simp; omega))
    have hb := (hpair k hk2 ⟨k, by omega⟩).mp (Or.inl rfl)
    ext
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega
  ext x
  rcases x with ⟨k, hk⟩
  by_cases h0 : k = 0
  · subst h0
    have h1 : π ⟨1, by omega⟩ = ⟨1, by omega⟩ := hmid 1 (by omega) (by omega)
    have h01 := (hpair 0 (by omega) ⟨0, hk⟩).mp (Or.inl rfl)
    rcases h01 with h01 | h01
    · exact h01
    · exfalso
      have hinj : π ⟨0, hk⟩ = π ⟨1, by omega⟩ := by ext; exact h01.trans (congrArg Fin.val h1).symm
      have := congrArg Fin.val (π.injective hinj)
      simp at this
  · by_cases hlast : k + 1 = n
    · have hprev : π ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩ := hmid (n - 2) (by omega) (by omega)
      have hpair_last := (hpair (n - 2) (by omega) ⟨k, hk⟩).mp (Or.inr (by simp; omega))
      rcases hpair_last with hl | hl
      · exfalso
        have hinj : π ⟨k, hk⟩ = π ⟨n - 2, by omega⟩ := by
          ext; exact hl.trans (congrArg Fin.val hprev).symm
        have := congrArg Fin.val (π.injective hinj)
        simp at this
        omega
      · simp; omega
    · exact congrArg Fin.val (hmid k (by omega) (by omega))

private lemma offDiagPairs_card_mul_two (n : ℕ) :
    (offDiagPairs n).card * 2 = n * (n - 1) := by
  let ordPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1 < q.2
  have hbij : (offDiagPairs n).card = ordPairs.card := by
    refine Finset.card_bij (fun p _ => p.lift ⟨fun a b => (min a b, max a b),
        fun a b => by simp [min_comm, max_comm]⟩) ?_ ?_ ?_
    · intro p hp
      induction p using Sym2.ind with
      | _ a b =>
        simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and,
          Sym2.mk_isDiag_iff] at hp
        simp only [ordPairs, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.lift_mk]
        exact min_lt_max.mpr hp
    · intro p1 hp1 p2 hp2 h
      induction p1 using Sym2.ind with
      | _ a1 b1 =>
        induction p2 using Sym2.ind with
        | _ a2 b2 =>
          simp only [Sym2.lift_mk, Prod.mk.injEq] at h
          rcases le_total a1 b1 with h1 | h1 <;> rcases le_total a2 b2 with h2 | h2
          · rw [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2] at h
            rw [h.1, h.2]
          · rw [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2] at h
            rw [h.1, h.2, Sym2.eq_swap]
          · rw [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2] at h
            rw [h.1, h.2, Sym2.eq_swap]
          · rw [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2] at h
            rw [h.1, h.2]
    · intro q hq
      simp only [ordPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨s(q.1, q.2), ?_, ?_⟩
      · simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and,
          Sym2.mk_isDiag_iff]
        exact hq.ne
      · simp [min_eq_left hq.le, max_eq_right hq.le]
  let revPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.2 < q.1
  have hrev : revPairs.card = ordPairs.card := by
    refine Finset.card_bij (fun q _ => q.swap) ?_ ?_ ?_
    · intro q hq
      simpa [revPairs, ordPairs] using hq
    · intro q1 _ q2 _ h
      exact Prod.swap_inj.mp h
    · intro q hq
      exact ⟨q.swap, by simpa [revPairs, ordPairs] using hq, Prod.swap_swap q⟩
  let nePairs : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1 ≠ q.2
  have hunion : nePairs = ordPairs ∪ revPairs := by
    ext q
    simp only [nePairs, ordPairs, revPairs, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint ordPairs revPairs := by
    rw [Finset.disjoint_filter]
    intro q _ h1 h2
    exact asymm h1 h2
  have hne_card : nePairs.card = n * (n - 1) := by
    let eqPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun q => q.1 = q.2
    have hdiag_univ : eqPairs.card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun q _ => q.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro q1 hq1 q2 hq2 h
        simp only [eqPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
        exact Prod.ext h (hq1.symm.trans (h.trans hq2))
      · intro a _
        exact ⟨(a, a), by simp [eqPairs], rfl⟩
    have hdiag : eqPairs.card = n := by simpa using hdiag_univ
    have hdisj_eq : Disjoint nePairs eqPairs := by
      rw [Finset.disjoint_filter]
      intro q _ h1 h2
      exact h1 h2
    have hunion_all : nePairs ∪ eqPairs = Finset.univ := by
      ext q
      simp only [nePairs, eqPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (ne_or_eq q.1 q.2)
    have hsplit : nePairs.card + eqPairs.card = (Finset.univ : Finset (Fin n × Fin n)).card := by
      rw [← Finset.card_union_of_disjoint hdisj_eq, hunion_all]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsplit
    have hne : nePairs.card + n = n * n := by
      simpa [hdiag] using hsplit
    have hmul : n * n = n * (n - 1) + n := by
      cases n with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  rw [hbij, mul_two]
  conv_lhs => rhs; rw [← hrev]
  rw [← Finset.card_union_of_disjoint hdisj, ← hunion, hne_card]

private lemma center_ab_dvd {n : ℕ} (hn : 3 ≤ n) (z : BraidGroup n)
    (hz : z ∈ Subgroup.center (BraidGroup n)) :
    (n : ℤ) * ((n : ℤ) - 1) ∣ Multiplicative.toAdd (ab n z) := by
  have hcomm_cross : ∀ i : Generator n,
      crossRep n (σ i) * crossRep n z = crossRep n z * crossRep n (σ i) := by
    intro i
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz (σ i)]
  have hperm : (crossRep n z).perm = 1 := by
    refine perm_eq_one_of_comm_adj hn (crossRep n z).perm fun i => ?_
    have h := congrArg CrossGroup.perm (hcomm_cross i)
    change (crossRep n z).perm * (crossRep n (σ i)).perm =
      (crossRep n (σ i)).perm * (crossRep n z).perm at h
    rw [crossRep, braidToGroup_σ] at h
    exact h.symm
  have hcount_inv : ∀ (i : Generator n) (p : Sym2 (Fin n)),
      (crossRep n z).count p =
        (crossRep n z).count (Sym2.map (Equiv.swap (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩) p) := by
    intro i p
    have h := congrArg (fun g : CrossGroup n => g.count p) (hcomm_cross i)
    rw [CrossGroup.mul_count, CrossGroup.mul_count, hperm] at h
    have hid : ((1 : Equiv.Perm (Fin n)) : Fin n → Fin n) = id := rfl
    have hσ : crossRep n (σ i) = crossGen i := braidToGroup_σ _ _ _ i
    rw [hid, Sym2.map_id, hσ, crossGen_perm, id_eq] at h
    linarith
  let K : ℤ := (crossRep n z).count s(⟨0, by omega⟩, ⟨1, by omega⟩)
  have hconst_adj : ∀ (j : ℕ) (hj : j + 1 < n),
      (crossRep n z).count s(⟨j, by omega⟩, ⟨j + 1, hj⟩) = K := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      let j0 : Fin n := ⟨j, by omega⟩
      let j1 : Fin n := ⟨j + 1, by omega⟩
      let j2 : Fin n := ⟨j + 2, hj⟩
      have h01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
      have h02 : j0 ≠ j2 := by simp [j0, j2, Fin.ext_iff]
      have h12 : j1 ≠ j2 := by simp [j1, j2, Fin.ext_iff]
      have h1 := hcount_inv ⟨j, by omega⟩ s(j0, j2)
      rw [Sym2.map_mk, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm] at h1
      have h2 := hcount_inv ⟨j + 1, by omega⟩ s(j0, j1)
      rw [Sym2.map_mk, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left] at h2
      exact h1.symm.trans (h2.symm.trans (ih (by omega)))
  have hconst_diff : ∀ (d a : ℕ) (ha : a < n) (hb : a + d + 1 < n),
      (crossRep n z).count s(⟨a, ha⟩, ⟨a + d + 1, hb⟩) = K := by
    intro d
    induction d with
    | zero => intro a ha hb; exact hconst_adj a hb
    | succ d ih =>
      intro a ha hb
      let fa : Fin n := ⟨a, ha⟩
      let fb1 : Fin n := ⟨a + d + 1, by omega⟩
      let fb2 : Fin n := ⟨a + d + 2, hb⟩
      have ha1 : fa ≠ fb1 := by simp [fa, fb1, Fin.mk.injEq]; omega
      have ha2 : fa ≠ fb2 := by simp [fa, fb2, Fin.mk.injEq]; omega
      have hstep := hcount_inv ⟨a + d + 1, by omega⟩ s(fa, fb1)
      rw [Sym2.map_mk, Equiv.swap_apply_of_ne_of_ne ha1 ha2, Equiv.swap_apply_left] at hstep
      exact hstep.symm.trans (ih a ha (by omega))
  have hconst_lt : ∀ a b : Fin n, a < b → (crossRep n z).count s(a, b) = K := by
    intro a b hab
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    change a < b at hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    have hbd : a + d + 1 = b := by omega
    subst hbd
    exact hconst_diff d a ha hb
  have hconst : ∀ p ∈ offDiagPairs n, (crossRep n z).count p = K := by
    intro p hp
    induction p using Sym2.ind with
    | _ a b =>
      simp only [offDiagPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        Sym2.mk_isDiag_iff] at hp
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · exact hconst_lt a b hlt
      · rw [Sym2.eq_swap]
        exact hconst_lt b a hgt
  have hpar := crossRep_mem_paritySubgroup z ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.lt_def])
  rw [hperm] at hpar
  simp only [Equiv.Perm.one_apply, show (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ from by simp [Fin.lt_def],
    ↓reduceIte] at hpar
  have h2K : (2 : ℤ) ∣ K := (ZMod.intCast_zmod_eq_zero_iff_dvd K 2).mp hpar
  rcases h2K with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [← sumOffDiag_crossRep z, sumOffDiag, Finset.sum_congr rfl hconst, Finset.sum_const,
    nsmul_eq_mul, hk]
  have hcard : ((offDiagPairs n).card : ℤ) * 2 = (n : ℤ) * ((n : ℤ) - 1) := by
    have hnat := offDiagPairs_card_mul_two n
    have hcast := congrArg (Nat.cast : ℕ → ℤ) hnat
    push_cast at hcast
    rw [Int.ofNat_sub (by omega)] at hcast
    exact hcast
  calc ((offDiagPairs n).card : ℤ) * (2 * k)
      = (((offDiagPairs n).card : ℤ) * 2) * k := by ring
    _ = (n : ℤ) * ((n : ℤ) - 1) * k := by rw [hcard]

end OMA.P_mo_365463

theorem OMA.solution : type_of% @OMA.S_mo_365463.main := by
  intro m n hm hmn ⟨f, hf⟩
  rcases Nat.eq_or_lt_of_le hm with rfl | hm3
  · exact OMA.P_mo_365463.not_surj_braid2 (by omega) f hf
  · obtain ⟨c, hc, hfac⟩ := OMA.P_mo_365463.braid_hom_ab_factor hm (by omega) f hf
    let z := (OMA.P_mo_365463.halfTwist m (m - 1)) ^ 2
    have hz_center : z ∈ Subgroup.center (OMA.S_mo_365463.BraidGroup m) :=
      OMA.P_mo_365463.halfTwist_sq_mem_center hm
    have hfz_center : f z ∈ Subgroup.center (OMA.S_mo_365463.BraidGroup n) := by
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨x, rfl⟩ := hf y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz_center x]
    have hdvd := OMA.P_mo_365463.center_ab_dvd (by omega) (f z) hfz_center
    rw [hfac z, OMA.P_mo_365463.ab_halfTwist_sq hm] at hdvd
    rcases hdvd with ⟨k, hk⟩
    have hpos_m : (0 : ℤ) < (m : ℤ) * ((m : ℤ) - 1) := by nlinarith
    have hlt_mn : (m : ℤ) * ((m : ℤ) - 1) < (n : ℤ) * ((n : ℤ) - 1) := by nlinarith
    rcases hc with rfl | rfl
    · have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      omega
    · have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      omega
