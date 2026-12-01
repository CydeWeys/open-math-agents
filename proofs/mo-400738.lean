import OMAStatements.S_mo_400738

open OMA.S_mo_400738

namespace OMA.S_mo_400738.Proof

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl
private lemma zmod2_neg (a : ZMod 2) : -a = a := by fin_cases a <;> rfl
private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma b_formula (m : ℕ) (u w : V m) :
    b m u w = ∑ i, (u.1 i * w.2 i + u.2 i * w.1 i) := by
  simp only [b, q, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  have h1 : ∀ i, (u.1 i + w.1 i) * (u.2 i + w.2 i) =
      u.1 i * u.2 i + w.1 i * w.2 i + (u.1 i * w.2 i + u.2 i * w.1 i) := fun i => by ring
  simp_rw [h1, Finset.sum_add_distrib]
  ring

private lemma b_pres {m : ℕ} (g : V m ≃ₗ[ZMod 2] V m) (hg : ∀ x, q m (g x) = q m x)
    (u w : V m) : b m (g u) (g w) = b m u w := by
  simp only [b, ← map_add, hg]

private def e_vec {m : ℕ} (k : Fin m) : V m := (Pi.single k 1, 0)
private def f_vec {m : ℕ} (k : Fin m) : V m := (0, Pi.single k 1)

private lemma b_e0_eq {m : ℕ} (h0 : 0 < m) (w : V m) :
    b m (e_vec ⟨0, h0⟩) w = w.2 ⟨0, h0⟩ := by
  rw [b_formula]
  simp [e_vec, Pi.single_apply]

/-- Swap x_k ↔ y_k at coordinate k. -/
private def F_equiv {m : ℕ} (k : Fin m) : V m ≃ₗ[ZMod 2] V m where
  toFun p := (fun i => if i = k then p.2 i else p.1 i, fun i => if i = k then p.1 i else p.2 i)
  invFun p := (fun i => if i = k then p.2 i else p.1 i, fun i => if i = k then p.1 i else p.2 i)
  left_inv p := by ext i <;> by_cases h : i = k <;> simp [h]
  right_inv p := by ext i <;> by_cases h : i = k <;> simp [h]
  map_add' p₁ p₂ := by ext i <;> by_cases h : i = k <;> simp [h]
  map_smul' c p := by ext i <;> by_cases h : i = k <;> simp [h]

private lemma F_pres {m : ℕ} (k : Fin m) (p : V m) : q m (F_equiv k p) = q m p := by
  simp only [q, F_equiv, LinearEquiv.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i = k <;> simp [h, mul_comm]

private lemma F_f_eq_e {m : ℕ} (k : Fin m) : F_equiv k (f_vec k) = e_vec k := by
  ext i <;> by_cases hi : i = k <;> simp [F_equiv, f_vec, e_vec, hi, Pi.single_apply]

private lemma F_fix_e {m : ℕ} {j k : Fin m} (hjk : j ≠ k) :
    F_equiv k (e_vec j) = e_vec j := by
  ext i <;> by_cases hi : i = k <;> simp [F_equiv, e_vec, hi, hjk, hjk.symm, Pi.single_apply]

/-- Swap coordinates j ↔ k in both x and y. -/
private def S_equiv {m : ℕ} (j k : Fin m) : V m ≃ₗ[ZMod 2] V m where
  toFun p := (p.1 ∘ Equiv.swap j k, p.2 ∘ Equiv.swap j k)
  invFun p := (p.1 ∘ Equiv.swap j k, p.2 ∘ Equiv.swap j k)
  left_inv p := by ext i <;> simp
  right_inv p := by ext i <;> simp
  map_add' p₁ p₂ := by ext i <;> simp
  map_smul' c p := by ext i <;> simp

private lemma S_pres {m : ℕ} (j k : Fin m) (p : V m) : q m (S_equiv j k p) = q m p := by
  simp only [q, S_equiv, LinearEquiv.coe_mk]
  exact Equiv.sum_comp (Equiv.swap j k) fun i => p.1 i * p.2 i

private lemma S_fix_e {m : ℕ} {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) :
    S_equiv j k (e_vec i) = e_vec i := by
  ext t
  · change (e_vec i).1 (Equiv.swap j k t) = (e_vec i).1 t
    dsimp only [e_vec]
    have hsw : Equiv.swap j k t = i ↔ t = i := by
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hij hik]
    simp only [Pi.single_apply, hsw]
  · simp [S_equiv, e_vec]

/-- Shear on distinct coordinates j ≠ k: x_j ↦ x_j + x_k, y_k ↦ y_k + y_j. -/
private def Sh_equiv {m : ℕ} (j k : Fin m) (hjk : j ≠ k) : V m ≃ₗ[ZMod 2] V m where
  toFun p := (fun i => if i = j then p.1 j + p.1 k else p.1 i,
              fun i => if i = k then p.2 k + p.2 j else p.2 i)
  invFun p := (fun i => if i = j then p.1 j + p.1 k else p.1 i,
               fun i => if i = k then p.2 k + p.2 j else p.2 i)
  left_inv p := by
    ext i
    · by_cases hi : i = j
      · subst hi; simp [hjk.symm, add_assoc, zmod2_add_self]
      · simp [hi]
    · by_cases hi : i = k
      · subst hi; simp [hjk, add_assoc, zmod2_add_self]
      · simp [hi]
  right_inv p := by
    ext i
    · by_cases hi : i = j
      · subst hi; simp [hjk.symm, add_assoc, zmod2_add_self]
      · simp [hi]
    · by_cases hi : i = k
      · subst hi; simp [hjk, add_assoc, zmod2_add_self]
      · simp [hi]
  map_add' p₁ p₂ := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    · by_cases hi : i = j <;> simp [hi]; ring
    · by_cases hi : i = k <;> simp [hi]; ring
  map_smul' c p := by
    ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    · by_cases hi : i = j <;> simp [hi]; ring
    · by_cases hi : i = k <;> simp [hi]; ring

private lemma Sh_pres {m : ℕ} (j k : Fin m) (hjk : j ≠ k) (p : V m) :
    q m (Sh_equiv j k hjk p) = q m p := by
  change ∑ i, (if i = j then p.1 j + p.1 k else p.1 i) *
      (if i = k then p.2 k + p.2 j else p.2 i) = ∑ i, p.1 i * p.2 i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  conv_rhs =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)]
  have hterm_j : (if j = j then p.1 j + p.1 k else p.1 j) *
      (if j = k then p.2 k + p.2 j else p.2 j) = (p.1 j + p.1 k) * p.2 j := by
    simp [hjk]
  have hterm_k : (if k = j then p.1 j + p.1 k else p.1 k) *
      (if k = k then p.2 k + p.2 j else p.2 k) = p.1 k * (p.2 k + p.2 j) := by
    simp [hjk.symm]
  have hrest : ∑ i ∈ (Finset.univ.erase j).erase k,
      (if i = j then p.1 j + p.1 k else p.1 i) *
      (if i = k then p.2 k + p.2 j else p.2 i) =
      ∑ i ∈ (Finset.univ.erase j).erase k, p.1 i * p.2 i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    have hij : i ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [hij, hik]
  rw [hterm_j, hterm_k, hrest, ← add_assoc]
  have h1 : (p.1 j + p.1 k) * p.2 j + p.1 k * (p.2 k + p.2 j) =
      p.1 j * p.2 j + p.1 k * p.2 k + (p.1 k * p.2 j + p.1 k * p.2 j) := by ring
  rw [h1, zmod2_add_self, add_zero, add_assoc]

private lemma Sh_fix_e {m : ℕ} (j k : Fin m) (hjk : j ≠ k) :
    Sh_equiv j k hjk (e_vec j) = e_vec j := by
  ext i <;> by_cases hi : i = j <;> by_cases hik : i = k <;>
    simp [Sh_equiv, e_vec, hi, hik, hjk, hjk.symm, Pi.single_apply]

/-- Explicit involution in O(V m, q) mapping f_p ↔ w when w.2 p = 1 and q m w = 0. -/
private def L_fun {m : ℕ} (p : Fin m) (w : V m) (z : V m) : V m :=
  (fun i => if i = p then
      z.1 p + w.1 p * z.2 p + ∑ j ∈ Finset.univ.erase p, (w.2 j * z.1 j + w.1 j * z.2 j)
    else z.1 i + w.1 i * z.2 p,
   fun i => if i = p then z.2 p else z.2 i + w.2 i * z.2 p)

private lemma L_invol {m : ℕ} (p : Fin m) (w z : V m) : L_fun p w (L_fun p w z) = z := by
  ext i
  · by_cases hi : i = p
    · subst hi
      simp only [L_fun, ↓reduceIte]
      have hterm : ∀ j ∈ Finset.univ.erase i,
          w.2 j * (if j = i then z.1 i + w.1 i * z.2 i +
              ∑ k ∈ Finset.univ.erase i, (w.2 k * z.1 k + w.1 k * z.2 k)
            else z.1 j + w.1 j * z.2 i) +
          w.1 j * (if j = i then z.2 i else z.2 j + w.2 j * z.2 i) =
          (w.2 j * z.1 j + w.1 j * z.2 j) +
            (w.2 j * w.1 j * z.2 i + w.1 j * w.2 j * z.2 i) := fun j hj => by
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [hji, ↓reduceIte]
        ring
      have hsum : ∑ j ∈ Finset.univ.erase i,
          (w.2 j * (if j = i then z.1 i + w.1 i * z.2 i +
              ∑ k ∈ Finset.univ.erase i, (w.2 k * z.1 k + w.1 k * z.2 k)
            else z.1 j + w.1 j * z.2 i) +
          w.1 j * (if j = i then z.2 i else z.2 j + w.2 j * z.2 i)) =
          ∑ j ∈ Finset.univ.erase i, (w.2 j * z.1 j + w.1 j * z.2 j) := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        have h0 : ∑ j ∈ Finset.univ.erase i,
            (w.2 j * w.1 j * z.2 i + w.1 j * w.2 j * z.2 i) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have : w.2 j * w.1 j * z.2 i = w.1 j * w.2 j * z.2 i := by ring
          rw [this, zmod2_add_self]
        rw [h0, add_zero]
      rw [hsum]
      set S := ∑ j ∈ Finset.univ.erase i, (w.2 j * z.1 j + w.1 j * z.2 j)
      calc z.1 i + w.1 i * z.2 i + S + w.1 i * z.2 i + S
          = z.1 i + (w.1 i * z.2 i + w.1 i * z.2 i) + (S + S) := by ring
        _ = z.1 i := by rw [zmod2_add_self, zmod2_add_self]; ring
    · simp only [L_fun, hi, ↓reduceIte]
      rw [add_assoc, zmod2_add_self, add_zero]
  · by_cases hi : i = p
    · subst hi; simp [L_fun]
    · simp only [L_fun, hi, ↓reduceIte]
      rw [add_assoc, zmod2_add_self, add_zero]

private def L_equiv {m : ℕ} (p : Fin m) (w : V m) : V m ≃ₗ[ZMod 2] V m where
  toFun := L_fun p w
  invFun := L_fun p w
  left_inv := L_invol p w
  right_inv := L_invol p w
  map_add' z₁ z₂ := by
    ext i
    · by_cases hi : i = p
      · subst hi
        simp only [L_fun, ↓reduceIte, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        have hadd : ∑ j ∈ Finset.univ.erase i,
            (w.2 j * (z₁.1 j + z₂.1 j) + w.1 j * (z₁.2 j + z₂.2 j)) =
            (∑ j ∈ Finset.univ.erase i, (w.2 j * z₁.1 j + w.1 j * z₁.2 j)) +
            (∑ j ∈ Finset.univ.erase i, (w.2 j * z₂.1 j + w.1 j * z₂.2 j)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hadd]; ring
      · simp [L_fun, hi]; ring
    · by_cases hi : i = p
      · subst hi; simp [L_fun]
      · simp [L_fun, hi]; ring
  map_smul' c z := by
    ext i
    · by_cases hi : i = p
      · subst hi
        simp only [L_fun, ↓reduceIte, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        have hsmul : ∑ j ∈ Finset.univ.erase i,
            (w.2 j * (c * z.1 j) + w.1 j * (c * z.2 j)) =
            c * ∑ j ∈ Finset.univ.erase i, (w.2 j * z.1 j + w.1 j * z.2 j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsmul]; ring
      · simp [L_fun, hi]; ring
    · by_cases hi : i = p
      · subst hi; simp [L_fun]
      · simp [L_fun, hi]; ring

private lemma L_pres {m : ℕ} (p : Fin m) (w : V m) (hwp : w.2 p = 1) (hwq : q m w = 0)
    (z : V m) : q m (L_equiv p w z) = q m z := by
  have hwp_eq : w.1 p = ∑ j ∈ Finset.univ.erase p, w.1 j * w.2 j := by
    have hq := hwq
    rw [q, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), hwp, mul_one] at hq
    have := eq_neg_of_add_eq_zero_left hq
    rw [zmod2_neg] at this
    exact this
  change q m (L_fun p w z) = q m z
  simp only [q, L_fun]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  simp only [↓reduceIte]
  have hrest : ∑ j ∈ Finset.univ.erase p,
      (if j = p then z.1 p + w.1 p * z.2 p +
          ∑ k ∈ Finset.univ.erase p, (w.2 k * z.1 k + w.1 k * z.2 k)
        else z.1 j + w.1 j * z.2 p) *
      (if j = p then z.2 p else z.2 j + w.2 j * z.2 p) =
      (∑ j ∈ Finset.univ.erase p, z.1 j * z.2 j) +
      (∑ j ∈ Finset.univ.erase p, (w.2 j * z.1 j + w.1 j * z.2 j)) * z.2 p +
      (∑ j ∈ Finset.univ.erase p, w.1 j * w.2 j) * z.2 p := by
    have hterm : ∀ j ∈ Finset.univ.erase p,
        (if j = p then z.1 p + w.1 p * z.2 p +
            ∑ k ∈ Finset.univ.erase p, (w.2 k * z.1 k + w.1 k * z.2 k)
          else z.1 j + w.1 j * z.2 p) *
        (if j = p then z.2 p else z.2 j + w.2 j * z.2 p) =
        z.1 j * z.2 j + (w.2 j * z.1 j + w.1 j * z.2 j) * z.2 p +
          (w.1 j * w.2 j) * z.2 p := fun j hj => by
      have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
      simp only [hjp, ↓reduceIte]
      calc (z.1 j + w.1 j * z.2 p) * (z.2 j + w.2 j * z.2 p)
          = z.1 j * z.2 j + (w.2 j * z.1 j + w.1 j * z.2 j) * z.2 p +
              (w.1 j * w.2 j) * (z.2 p * z.2 p) := by ring
        _ = z.1 j * z.2 j + (w.2 j * z.1 j + w.1 j * z.2 j) * z.2 p +
              (w.1 j * w.2 j) * z.2 p := by rw [zmod2_mul_self]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul]
  rw [hrest, ← hwp_eq]
  set S := ∑ j ∈ Finset.univ.erase p, (w.2 j * z.1 j + w.1 j * z.2 j)
  have hp_mul : (z.1 p + w.1 p * z.2 p + S) * z.2 p =
      z.1 p * z.2 p + w.1 p * (z.2 p * z.2 p) + S * z.2 p := by ring
  rw [hp_mul, zmod2_mul_self]
  calc z.1 p * z.2 p + w.1 p * z.2 p + S * z.2 p +
        (∑ j ∈ Finset.univ.erase p, z.1 j * z.2 j + S * z.2 p + w.1 p * z.2 p)
      = z.1 p * z.2 p + ∑ j ∈ Finset.univ.erase p, z.1 j * z.2 j +
          (w.1 p * z.2 p + w.1 p * z.2 p) + (S * z.2 p + S * z.2 p) := by ring
    _ = z.1 p * z.2 p + ∑ j ∈ Finset.univ.erase p, z.1 j * z.2 j := by
        rw [zmod2_add_self, zmod2_add_self]; ring

private lemma L_map_f {m : ℕ} (p : Fin m) (w : V m) (hwp : w.2 p = 1) :
    L_equiv p w (f_vec p) = w := by
  ext i <;> by_cases hi : i = p
  · subst hi; simp [L_equiv, L_fun, f_vec, Pi.single_apply]
  · simp [L_equiv, L_fun, f_vec, hi, Pi.single_apply]
  · subst hi; simp [L_equiv, L_fun, f_vec, hwp, Pi.single_apply]
  · simp [L_equiv, L_fun, f_vec, hi, Pi.single_apply]

private lemma L_map_self {m : ℕ} (p : Fin m) (w : V m) (hwp : w.2 p = 1) :
    L_equiv p w w = f_vec p := by
  conv_lhs => arg 2; rw [← L_map_f p w hwp]
  exact L_invol p w (f_vec p)

private lemma L_fix_e_self {m : ℕ} (p : Fin m) (w : V m) :
    L_equiv p w (e_vec p) = e_vec p := by
  ext i
  · by_cases hi : i = p
    · subst hi
      change (L_fun i w (e_vec i)).1 i = (e_vec i).1 i
      dsimp only [L_fun, e_vec]
      simp only [↓reduceIte, Pi.zero_apply, mul_zero, add_zero]
      rw [Finset.sum_eq_zero, add_zero]
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [Pi.single_apply, hki]
    · simp [L_equiv, L_fun, e_vec, hi]
  · by_cases hi : i = p <;> simp [L_equiv, L_fun, e_vec, hi]

private lemma L_fix_e {m : ℕ} (p j : Fin m) (w : V m) (hw2 : w.2 j = 0) :
    L_equiv p w (e_vec j) = e_vec j := by
  ext i
  · by_cases hi : i = p
    · subst hi
      change (L_fun i w (e_vec j)).1 i = (e_vec j).1 i
      dsimp only [L_fun, e_vec]
      simp only [↓reduceIte, Pi.zero_apply, mul_zero, add_zero]
      rw [Finset.sum_eq_zero, add_zero]
      intro k _
      by_cases hkj : k = j
      · subst hkj; simp [hw2]
      · simp [Pi.single_apply, hkj]
    · simp [L_equiv, L_fun, e_vec, hi]
  · by_cases hi : i = p <;> simp [L_equiv, L_fun, e_vec, hi]

private lemma exists_map_to_e0 {m : ℕ} (h0 : 0 < m) (v : V m) (hv0 : v ≠ 0) (hvq : q m v = 0) :
    ∃ g : V m ≃ₗ[ZMod 2] V m, (∀ x, q m (g x) = q m x) ∧ g v = e_vec ⟨0, h0⟩ := by
  let p0 : Fin m := ⟨0, h0⟩
  have hstep1 : ∃ g₁ : V m ≃ₗ[ZMod 2] V m, (∀ x, q m (g₁ x) = q m x) ∧ (g₁ v).1 p0 = 1 := by
    have hex : ∃ k : Fin m, v.1 k = 1 ∨ v.2 k = 1 := by
      by_contra hcon
      push Not at hcon
      apply hv0
      ext k
      · rcases zmod2_eq_zero_or_one (v.1 k) with h | h
        · exact h
        · exact absurd h (hcon k).1
      · rcases zmod2_eq_zero_or_one (v.2 k) with h | h
        · exact h
        · exact absurd h (hcon k).2
    obtain ⟨k, hk | hk⟩ := hex
    · refine ⟨S_equiv p0 k, S_pres p0 k, ?_⟩
      simp [S_equiv, hk]
    · refine ⟨(F_equiv k).trans (S_equiv p0 k), fun x => by simp [S_pres, F_pres], ?_⟩
      simp [S_equiv, F_equiv, hk]
  obtain ⟨g₁, hg₁_pres, hg₁_val⟩ := hstep1
  let v₁ := g₁ v
  have hv₁q : q m v₁ = 0 := by rw [hg₁_pres v, hvq]
  let v₂ := F_equiv p0 v₁
  have hv₂q : q m v₂ = 0 := by rw [F_pres p0 v₁, hv₁q]
  have hv₂_val : v₂.2 p0 = 1 := by simp [v₂, F_equiv]; exact hg₁_val
  refine ⟨g₁.trans ((F_equiv p0).trans ((L_equiv p0 v₂).trans (F_equiv p0))), ?_, ?_⟩
  · intro x
    simp only [LinearEquiv.trans_apply, F_pres, L_pres p0 v₂ hv₂_val hv₂q, hg₁_pres]
  · change F_equiv p0 (L_equiv p0 v₂ (F_equiv p0 (g₁ v))) = e_vec p0
    change F_equiv p0 (L_equiv p0 v₂ v₂) = e_vec p0
    rw [L_map_self p0 v₂ hv₂_val, F_f_eq_e p0]

private lemma exists_map_fix_e0_to_f0 {m : ℕ} (h0 : 0 < m) (w : V m)
    (hwq : q m w = 0) (hbw : b m (e_vec ⟨0, h0⟩) w = 1) :
    ∃ g : V m ≃ₗ[ZMod 2] V m, (∀ x, q m (g x) = q m x) ∧
      g (e_vec ⟨0, h0⟩) = e_vec ⟨0, h0⟩ ∧ g w = f_vec ⟨0, h0⟩ := by
  let p0 : Fin m := ⟨0, h0⟩
  have hw2 : w.2 p0 = 1 := by simpa [b_e0_eq h0] using hbw
  exact ⟨L_equiv p0 w, L_pres p0 w hw2 hwq, L_fix_e_self p0 w, L_map_self p0 w hw2⟩

private lemma exists_map_fix_e0_to_e1 {m : ℕ} (h1 : 1 < m) (w : V m)
    (hw0 : w ≠ 0) (hwne : w ≠ e_vec ⟨0, by omega⟩) (hwq : q m w = 0)
    (hbw : b m (e_vec ⟨0, by omega⟩) w = 0) :
    ∃ g : V m ≃ₗ[ZMod 2] V m, (∀ x, q m (g x) = q m x) ∧
      g (e_vec ⟨0, by omega⟩) = e_vec ⟨0, by omega⟩ ∧ g w = e_vec ⟨1, h1⟩ := by
  let p0 : Fin m := ⟨0, by omega⟩
  let p1 : Fin m := ⟨1, h1⟩
  have hp01 : p0 ≠ p1 := by simp [p0, p1, Fin.ext_iff]
  have hw2_0 : w.2 p0 = 0 := by simpa [b_e0_eq (by omega) w] using hbw
  have hex : ∃ k : Fin m, k ≠ p0 ∧ (w.1 k = 1 ∨ w.2 k = 1) := by
    by_contra hcon
    push Not at hcon
    have hrest : ∀ k : Fin m, k ≠ p0 → w.1 k = 0 ∧ w.2 k = 0 := fun k hk => by
      have hk' := hcon k hk
      constructor
      · rcases zmod2_eq_zero_or_one (w.1 k) with h | h; exact h; exact absurd h hk'.1
      · rcases zmod2_eq_zero_or_one (w.2 k) with h | h; exact h; exact absurd h hk'.2
    rcases zmod2_eq_zero_or_one (w.1 p0) with hp | hp
    · apply hw0
      ext k
      · by_cases hk : k = p0; subst hk; exact hp; exact (hrest k hk).1
      · by_cases hk : k = p0; subst hk; exact hw2_0; exact (hrest k hk).2
    · apply hwne
      change w = e_vec p0
      ext k
      · by_cases hk : k = p0
        · subst hk; simp [e_vec, hp]
        · simp [e_vec, Pi.single_apply, hk, (hrest k hk).1]
      · by_cases hk : k = p0
        · subst hk; exact hw2_0
        · exact (hrest k hk).2
  have hstep1 : ∃ g₁ : V m ≃ₗ[ZMod 2] V m, (∀ x, q m (g₁ x) = q m x) ∧
      g₁ (e_vec p0) = e_vec p0 ∧ (g₁ w).1 p1 = 1 ∧ (g₁ w).2 p0 = 0 := by
    obtain ⟨k, hkp0, hk | hk⟩ := hex
    · refine ⟨S_equiv p1 k, S_pres p1 k, S_fix_e hp01 hkp0.symm, ?_, ?_⟩
      · simp [S_equiv, hk]
      · have hsw : Equiv.swap p1 k p0 = p0 := Equiv.swap_apply_of_ne_of_ne hp01 hkp0.symm
        simp [S_equiv, hsw, hw2_0]
    · refine ⟨(F_equiv k).trans (S_equiv p1 k), fun x => by simp [S_pres, F_pres], ?_, ?_, ?_⟩
      · rw [LinearEquiv.trans_apply, F_fix_e hkp0.symm, S_fix_e hp01 hkp0.symm]
      · simp [S_equiv, F_equiv, hk]
      · have hsw : Equiv.swap p1 k p0 = p0 := Equiv.swap_apply_of_ne_of_ne hp01 hkp0.symm
        simp [S_equiv, F_equiv, hsw, hkp0.symm, hw2_0]
  obtain ⟨g₁, hg₁_pres, hg₁_e0, hg₁_p1, hg₁_p0⟩ := hstep1
  let w₁ := g₁ w
  have hw₁q : q m w₁ = 0 := by rw [hg₁_pres w, hwq]
  have hstep2 : ∃ g₂ : V m ≃ₗ[ZMod 2] V m, (∀ x, q m (g₂ x) = q m x) ∧
      g₂ (e_vec p0) = e_vec p0 ∧ (g₂ w₁).1 p0 = 0 ∧ (g₂ w₁).2 p0 = 0 ∧ (g₂ w₁).1 p1 = 1 := by
    rcases zmod2_eq_zero_or_one (w₁.1 p0) with hp | hp
    · exact ⟨LinearEquiv.refl _ _, fun _ => rfl, rfl, hp, hg₁_p0, hg₁_p1⟩
    · refine ⟨Sh_equiv p0 p1 hp01, Sh_pres p0 p1 hp01, Sh_fix_e p0 p1 hp01, ?_, ?_, ?_⟩
      · dsimp [w₁] at hp; simp [Sh_equiv]; rw [hp, hg₁_p1]; decide
      · simp [Sh_equiv, hp01]; exact hg₁_p0
      · simp [Sh_equiv, hp01.symm]; exact hg₁_p1
  obtain ⟨g₂, hg₂_pres, hg₂_e0, hg₂_10, hg₂_20, hg₂_11⟩ := hstep2
  let w₂ := g₂ w₁
  have hw₂q : q m w₂ = 0 := by rw [hg₂_pres w₁, hw₁q]
  let w₃ := F_equiv p1 w₂
  have hw₃q : q m w₃ = 0 := by rw [F_pres p1 w₂, hw₂q]
  have hw₃_20 : w₃.2 p0 = 0 := by simp [w₃, F_equiv, hp01]; exact hg₂_20
  have hw₃_21 : w₃.2 p1 = 1 := by simp [w₃, F_equiv]; exact hg₂_11
  refine ⟨g₁.trans (g₂.trans ((F_equiv p1).trans ((L_equiv p1 w₃).trans (F_equiv p1)))), ?_, ?_, ?_⟩
  · intro x
    simp only [LinearEquiv.trans_apply, F_pres, L_pres p1 w₃ hw₃_21 hw₃q, hg₂_pres, hg₁_pres]
  · change F_equiv p1 (L_equiv p1 w₃ (F_equiv p1 (g₂ (g₁ (e_vec p0))))) = e_vec p0
    rw [hg₁_e0, hg₂_e0, F_fix_e hp01, L_fix_e p1 p0 w₃ hw₃_20, F_fix_e hp01]
  · change F_equiv p1 (L_equiv p1 w₃ (F_equiv p1 (g₂ (g₁ w)))) = e_vec p1
    change F_equiv p1 (L_equiv p1 w₃ w₃) = e_vec p1
    rw [L_map_self p1 w₃ hw₃_21, F_f_eq_e p1]

end OMA.S_mo_400738.Proof

theorem OMA.solution : type_of% @OMA.S_mo_400738.main := by
  intro m v w w' hv0 hvq hwq hw0 hwv hw'q hw'0 hw'v
  constructor
  · rintro ⟨g, hg, hgv, hgw⟩
    calc b m v w = b m (g v) (g w) := (Proof.b_pres g hg v w).symm
      _ = b m v w' := by rw [hgv, hgw]
  · intro hbeq
    have hm0 : 0 < m := by
      by_contra hm
      have hm0 : m = 0 := by omega
      subst hm0
      exact hv0 (Subsingleton.elim v 0)
    let p0 : Fin m := ⟨0, hm0⟩
    obtain ⟨g0, hg0_pres, hg0_v⟩ := Proof.exists_map_to_e0 hm0 v hv0 hvq
    let u := g0 w
    let u' := g0 w'
    have huq : q m u = 0 := by rw [hg0_pres w, hwq]
    have hu'q : q m u' = 0 := by rw [hg0_pres w', hw'q]
    have hu0 : u ≠ 0 := fun h => hw0 (g0.injective (by simpa [u] using h))
    have hu'0 : u' ≠ 0 := fun h => hw'0 (g0.injective (by simpa [u'] using h))
    have huv : u ≠ Proof.e_vec p0 := fun h => hwv (g0.injective (by rw [← hg0_v] at h; exact h))
    have hu'v : u' ≠ Proof.e_vec p0 := fun h => hw'v (g0.injective (by rw [← hg0_v] at h; exact h))
    have hbu_eq : b m (Proof.e_vec p0) u = b m (Proof.e_vec p0) u' := by
      rw [← hg0_v]
      dsimp [u, u']
      rw [Proof.b_pres g0 hg0_pres v w, Proof.b_pres g0 hg0_pres v w', hbeq]
    rcases Proof.zmod2_eq_zero_or_one (b m (Proof.e_vec p0) u) with hbu0 | hbu1
    · have hbu'0 : b m (Proof.e_vec p0) u' = 0 := hbu_eq.symm.trans hbu0
      have hm1 : 1 < m := by
        by_contra hm1
        have hu2 : u.2 p0 = 0 := (Proof.b_e0_eq hm0 u).symm.trans hbu0
        have hm_eq : m = 1 := by omega
        subst hm_eq
        rcases Proof.zmod2_eq_zero_or_one (u.1 p0) with h | h
        · apply hu0
          ext i
          · have hi : i = p0 := Subsingleton.elim i p0; subst hi; exact h
          · have hi : i = p0 := Subsingleton.elim i p0; subst hi; exact hu2
        · apply huv
          ext i
          · have hi : i = p0 := Subsingleton.elim i p0; subst hi; simp [Proof.e_vec, h]
          · have hi : i = p0 := Subsingleton.elim i p0; subst hi; exact hu2
      obtain ⟨g1, hg1_pres, hg1_e0, hg1_u⟩ :=
        Proof.exists_map_fix_e0_to_e1 hm1 u hu0 huv huq hbu0
      obtain ⟨g2, hg2_pres, hg2_e0, hg2_u'⟩ :=
        Proof.exists_map_fix_e0_to_e1 hm1 u' hu'0 hu'v hu'q hbu'0
      refine ⟨g0.trans (g1.trans (g2.symm.trans g0.symm)), ?_, ?_, ?_⟩
      · intro x
        have hg2_symm_pres : ∀ y, q m (g2.symm y) = q m y := fun y => by
          conv_rhs => rw [← g2.apply_symm_apply y, hg2_pres]
        have hg0_symm_pres : ∀ y, q m (g0.symm y) = q m y := fun y => by
          conv_rhs => rw [← g0.apply_symm_apply y, hg0_pres]
        simp only [LinearEquiv.trans_apply, hg0_symm_pres, hg2_symm_pres, hg1_pres, hg0_pres]
      · simp only [LinearEquiv.trans_apply, hg0_v, hg1_e0]
        rw [← hg2_e0, g2.symm_apply_apply, ← hg0_v, g0.symm_apply_apply]
      · simp only [LinearEquiv.trans_apply]
        change g0.symm (g2.symm (g1 u)) = w'
        rw [hg1_u, ← hg2_u', g2.symm_apply_apply]
        exact g0.symm_apply_apply w'
    · have hbu'1 : b m (Proof.e_vec p0) u' = 1 := hbu_eq.symm.trans hbu1
      obtain ⟨g1, hg1_pres, hg1_e0, hg1_u⟩ := Proof.exists_map_fix_e0_to_f0 hm0 u huq hbu1
      obtain ⟨g2, hg2_pres, hg2_e0, hg2_u'⟩ := Proof.exists_map_fix_e0_to_f0 hm0 u' hu'q hbu'1
      refine ⟨g0.trans (g1.trans (g2.symm.trans g0.symm)), ?_, ?_, ?_⟩
      · intro x
        have hg2_symm_pres : ∀ y, q m (g2.symm y) = q m y := fun y => by
          conv_rhs => rw [← g2.apply_symm_apply y, hg2_pres]
        have hg0_symm_pres : ∀ y, q m (g0.symm y) = q m y := fun y => by
          conv_rhs => rw [← g0.apply_symm_apply y, hg0_pres]
        simp only [LinearEquiv.trans_apply, hg0_symm_pres, hg2_symm_pres, hg1_pres, hg0_pres]
      · simp only [LinearEquiv.trans_apply, hg0_v, hg1_e0]
        rw [← hg2_e0, g2.symm_apply_apply, ← hg0_v, g0.symm_apply_apply]
      · simp only [LinearEquiv.trans_apply]
        change g0.symm (g2.symm (g1 u)) = w'
        rw [hg1_u, ← hg2_u', g2.symm_apply_apply]
        exact g0.symm_apply_apply w'
