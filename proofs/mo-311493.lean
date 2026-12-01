import OMAStatements.S_mo_311493

open OMA.S_mo_311493

private def cInt : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun (kl ij : Fin 2 × Fin 2) =>
    if kl = (0, 0) ∧ ij = (0, 0) then -1
    else if kl = (0, 0) ∧ ij = (1, 1) then 1
    else if kl = (0, 1) ∧ ij = (1, 0) then -1
    else if kl = (1, 0) ∧ ij = (0, 1) then -1
    else if kl = (1, 1) ∧ ij = (1, 1) then -1
    else 0

private def cInvInt : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ :=
  Matrix.of fun (kl ij : Fin 2 × Fin 2) =>
    if kl = (0, 0) ∧ ij = (0, 0) then -1
    else if kl = (0, 0) ∧ ij = (1, 1) then -1
    else if kl = (0, 1) ∧ ij = (1, 0) then -1
    else if kl = (1, 0) ∧ ij = (0, 1) then -1
    else if kl = (1, 1) ∧ ij = (1, 1) then -1
    else 0

private lemma cInt_mul_cInvInt : cInt * cInvInt = 1 := by decide
private lemma cInvInt_mul_cInt : cInvInt * cInt = 1 := by decide

private lemma cInt_ybe :
    braidAt (n := 3) cInt 0 * braidAt (n := 3) cInt 1 * braidAt (n := 3) cInt 0 =
      braidAt (n := 3) cInt 1 * braidAt (n := 3) cInt 0 * braidAt (n := 3) cInt 1 := by
  decide

private lemma braidAt_int_map {n : ℕ} (i : ℕ) :
    (braidAt (n := n) cInt i).map (Int.cast : ℤ → ℂ) =
      braidAt (n := n) (cInt.map (Int.cast : ℤ → ℂ)) i := by
  ext u w
  simp only [braidAt, Matrix.map_apply]
  split_ifs <;> simp

private lemma matrix_map_mulVec {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (v : n → ℤ) :
    (A.map (Int.cast : ℤ → ℂ)).mulVec (fun j => (v j : ℂ)) =
      fun i => ((A.mulVec v) i : ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma perm_fin2_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

private lemma lift_one {d : ℕ} (c : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    lift c 2 (1 : Equiv.Perm (Fin 2)) = 1 := by
  have h1 : IsReducedWord 2 (1 : Equiv.Perm (Fin 2)) [] :=
    ⟨⟨fun _ h => by simp at h, by simp⟩, fun _ _ => Nat.zero_le _⟩
  have hs := Classical.epsilon_spec ⟨[], h1⟩
  have hlen : (Classical.epsilon (IsReducedWord 2 (1 : Equiv.Perm (Fin 2)))).length = 0 :=
    Nat.le_zero.mp (hs.2 [] h1.1)
  have heq : Classical.epsilon (IsReducedWord 2 (1 : Equiv.Perm (Fin 2))) = [] :=
    List.length_eq_zero_iff.mp hlen
  simp [lift, heq]

private lemma lift_swap {d : ℕ} (c : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    lift c 2 (Equiv.swap 0 1) = braidAt (n := 2) c 0 := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hword : IsWord 2 (Equiv.swap 0 1) [0] := by
    refine ⟨fun i hi => ?_, ?_⟩
    · simp only [List.mem_singleton] at hi
      subst hi
      omega
    · simp [adjSwap]
  have hred : IsReducedWord 2 (Equiv.swap 0 1) [0] := by
    refine ⟨hword, fun l' hl' => ?_⟩
    by_cases hnil : l' = []
    · subst hnil
      exfalso
      exact hne (by simpa [IsWord] using hl'.2)
    · exact List.length_pos_iff.mpr hnil
  have hs := Classical.epsilon_spec ⟨[0], hred⟩
  set w := Classical.epsilon (IsReducedWord 2 (Equiv.swap 0 1))
  have hle : w.length ≤ 1 := hs.2 [0] hword
  have hwnil : w ≠ [] := by
    intro h
    exact hne (by simpa [h, IsWord] using hs.1.2)
  have hwpos : 0 < w.length := List.length_pos_iff.mpr hwnil
  have hw1 : w.length = 1 := le_antisymm hle hwpos
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hw1
  have ha_lt : a + 1 < 2 := hs.1.1 a (by simp [ha])
  have ha0 : a = 0 := by omega
  have hw_eq : w = [0] := by rw [ha, ha0]
  simp [lift, w, hw_eq]

private def x0 : (Fin 2 → Fin 2) → ℤ := fun u => if u 0 = 1 ∧ u 1 = 1 then 1 else 0

private lemma step1_nonzero : ((1 + braidAt (n := 2) cInt 0).mulVec x0) ![0, 0] = 1 := by
  decide

private lemma step2_zero : ((1 + braidAt (n := 2) cInt 0) ^ 2).mulVec x0 = 0 := by
  decide

private lemma mat_map_mul {m n k : Type} [Fintype n] (A : Matrix m n ℤ) (B : Matrix n k ℤ) :
    A.map (Int.cast : ℤ → ℂ) * B.map (Int.cast : ℤ → ℂ) = (A * B).map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma mat_map_one {m : Type} [DecidableEq m] :
    (1 : Matrix m m ℤ).map (Int.cast : ℤ → ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311493.main) := by
  intro hmain
  let c : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := cInt.map (Int.cast : ℤ → ℂ)
  let cInv : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := cInvInt.map (Int.cast : ℤ → ℂ)
  have hunit : IsUnit c := by
    refine ⟨⟨c, cInv, ?_, ?_⟩, rfl⟩
    · calc c * cInv = (cInt * cInvInt).map (Int.cast : ℤ → ℂ) := mat_map_mul cInt cInvInt
        _ = 1 := by rw [cInt_mul_cInvInt]; exact mat_map_one
    · calc cInv * c = (cInvInt * cInt).map (Int.cast : ℤ → ℂ) := mat_map_mul cInvInt cInt
        _ = 1 := by rw [cInvInt_mul_cInt]; exact mat_map_one
  have hybe : braidAt (n := 3) c 0 * braidAt (n := 3) c 1 * braidAt (n := 3) c 0 =
      braidAt (n := 3) c 1 * braidAt (n := 3) c 0 * braidAt (n := 3) c 1 := by
    rw [show c = cInt.map (Int.cast : ℤ → ℂ) from rfl, ← braidAt_int_map 0, ← braidAt_int_map 1,
      mat_map_mul, mat_map_mul, cInt_ybe, ← mat_map_mul, ← mat_map_mul]
  have hsh : shuffle c 2 = ((2 : ℂ)⁻¹) • (1 + braidAt (n := 2) c 0) := by
    unfold shuffle
    have hsum : ∑ τ : Equiv.Perm (Fin 2), lift c 2 τ = 1 + braidAt (n := 2) c 0 := by
      rw [perm_fin2_univ, Finset.sum_insert (Finset.notMem_singleton.mpr (by decide)),
        Finset.sum_singleton, lift_one, lift_swap]
    rw [hsum]
    norm_num
  let x : (Fin 2 → Fin 2) → ℂ := fun u => (x0 u : ℂ)
  have hm1 : 1 + braidAt (n := 2) c 0 = (1 + braidAt (n := 2) cInt 0).map (Int.cast : ℤ → ℂ) := by
    rw [show c = cInt.map (Int.cast : ℤ → ℂ) from rfl, ← braidAt_int_map 0]
    ext i j
    by_cases h : i = j <;> simp [h]
  have hx_mul1 : (shuffle c 2).mulVec x ![0, 0] = (2 : ℂ)⁻¹ := by
    rw [hsh, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have hmap : (1 + braidAt (n := 2) c 0).mulVec x =
        fun u => (((1 + braidAt (n := 2) cInt 0).mulVec x0) u : ℂ) := by
      rw [hm1]
      exact matrix_map_mulVec (1 + braidAt (n := 2) cInt 0) x0
    rw [hmap]
    dsimp only
    rw [step1_nonzero, Int.cast_one, mul_one]
  have hx_ne : (shuffle c 2).mulVec x ≠ 0 := by
    intro h0
    have hval := congrFun h0 ![0, 0]
    rw [hx_mul1, Pi.zero_apply] at hval
    exact inv_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hval
  have hx_sq : ((shuffle c 2) ^ 2).mulVec x = 0 := by
    have hsq : (shuffle c 2) ^ 2 = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) • ((1 + braidAt (n := 2) c 0) ^ 2) := by
      rw [hsh, sq, sq, smul_mul_smul_comm]
    rw [hsq, Matrix.smul_mulVec]
    have hm2 : (1 + braidAt (n := 2) c 0) ^ 2 =
        ((1 + braidAt (n := 2) cInt 0) ^ 2).map (Int.cast : ℤ → ℂ) := by
      rw [sq, sq, hm1, mat_map_mul]
    have hmap : ((1 + braidAt (n := 2) c 0) ^ 2).mulVec x =
        fun u => ((((1 + braidAt (n := 2) cInt 0) ^ 2).mulVec x0) u : ℂ) := by
      rw [hm2]
      exact matrix_map_mulVec ((1 + braidAt (n := 2) cInt 0) ^ 2) x0
    rw [hmap, step2_zero]
    ext u
    simp
  exact hx_ne ((hmain 2 c hunit hybe 2 x).mpr hx_sq)
