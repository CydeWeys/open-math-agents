import OMAStatements.S_mo_232216

open OMA.S_mo_232216
open scoped BigOperators Kronecker

private noncomputable def blockEquiv (n : ℕ) : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
  finSumFinEquiv.trans (finCongr (by ring))

private noncomputable def antiFamily : (n : ℕ) → Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | 0 => Fin.elim0
  | n + 1 =>
    Fin.snoc
      (fun i => Matrix.reindex (blockEquiv n) (blockEquiv n)
        (Matrix.fromBlocks (antiFamily n i) 0 0 (-antiFamily n i)))
      (Matrix.reindex (blockEquiv n) (blockEquiv n)
        (Matrix.fromBlocks 0 1 1 0))

private lemma antiFamily_herm (n : ℕ) (i : Fin n) : (antiFamily n i).IsHermitian := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ i
    · simp only [antiFamily, Fin.snoc_last, Matrix.IsHermitian, Matrix.conjTranspose_reindex,
        Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_one]
    · intro j
      simp only [antiFamily, Fin.snoc_castSucc, Matrix.IsHermitian, Matrix.conjTranspose_reindex,
        Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg,
        (ih j).eq]

private lemma antiFamily_sq (n : ℕ) (i : Fin n) : antiFamily n i * antiFamily n i = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ ?_ i
    · simp only [antiFamily, Fin.snoc_last, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one,
        add_zero, zero_add, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
    · intro j
      simp only [antiFamily, Fin.snoc_castSucc, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg, neg_zero, add_zero, zero_add, ih j, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

private lemma submatrix_add_eq_zero {α β R : Type*} [AddZeroClass R] (f : α → β)
    {X Y : Matrix β β R} (h : X + Y = 0) :
    X.submatrix f f + Y.submatrix f f = 0 := by
  ext i j
  exact congrArg (fun M : Matrix β β R => M (f i) (f j)) h

private lemma antiFamily_anti (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    antiFamily n i * antiFamily n j + antiFamily n j * antiFamily n i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert hij
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · intro h; exact (h rfl).elim
    · intro j' _
      simp only [antiFamily, Fin.snoc_last, Fin.snoc_castSucc, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv]
      refine submatrix_add_eq_zero _ ?_
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    · intro i' _
      simp only [antiFamily, Fin.snoc_last, Fin.snoc_castSucc, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv]
      refine submatrix_add_eq_zero _ ?_
      simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    · intro i' j' hne
      have hne' : i' ≠ j' := fun h => hne (by subst h; rfl)
      have hij' := ih hne'
      have hij'' : -antiFamily n i' * -antiFamily n j' + -antiFamily n j' * -antiFamily n i' = 0 := by
        simpa [Matrix.neg_mul, Matrix.mul_neg, neg_neg] using hij'
      simp only [antiFamily, Fin.snoc_castSucc, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      refine submatrix_add_eq_zero _ ?_
      simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.fromBlocks_add]
      rw [add_comm (antiFamily n j' * antiFamily n i'), hij',
        add_comm (-antiFamily n j' * -antiFamily n i'), hij'', Matrix.fromBlocks_zero]

private lemma spectrum_unit_norm_of_sq_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hsq : A * A = 1) {z : ℂ} (hz : z ∈ spectrum ℂ A) : 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
  rw [spectrum.mem_iff] at hz
  have hz2 : z ^ 2 = 1 := by
    by_contra hne
    have hz1 : z ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hne
    let B : Matrix (Fin N) (Fin N) ℂ := (z ^ 2 - 1)⁻¹ • (z • 1 + A)
    have hmul1 : (z • (1 : Matrix (Fin N) (Fin N) ℂ) + A) * (z • 1 - A) = (z ^ 2 - 1) • 1 := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
        hsq, smul_smul, ← sq, sub_smul, one_smul]
      abel
    have hmul2 : (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A) * (z • 1 + A) = (z ^ 2 - 1) • 1 := by
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
        hsq, smul_smul, ← sq, sub_smul, one_smul]
      abel
    have hL : B * (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z - A) = 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      dsimp [B]
      rw [Matrix.smul_mul, hmul1, smul_smul, inv_mul_cancel₀ hz1, one_smul]
    have hR : (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z - A) * B = 1 := by
      rw [Algebra.algebraMap_eq_smul_one]
      dsimp [B]
      rw [Matrix.mul_smul, hmul2, smul_smul, inv_mul_cancel₀ hz1, one_smul]
    exact hz ⟨⟨_, B, hR, hL⟩, rfl⟩
  rcases sq_eq_one_iff.1 hz2 with rfl | rfl <;> simp

private lemma signed_sum_antiFamily_sq (n m : ℕ) (hm : m ≤ n) (σ : Fin m → ℂ)
    (hσ : ∀ i, σ i ^ 2 = 1) :
    (∑ i : Fin m, σ i • antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩) *
      (∑ i : Fin m, σ i • antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩) = (m : ℂ) • 1 := by
  have hdiag : ∀ i : Fin m,
      ∑ j : Fin m, (σ i • antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩) *
        (σ j • antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩) =
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) +
        ∑ j ∈ Finset.univ.erase i, (σ i * σ j) •
          (antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩ *
            antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hσ i, one_smul, antiFamily_sq]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  calc
    (∑ i : Fin m, σ i • antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩) *
        (∑ i : Fin m, σ i • antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩)
      = ∑ i : Fin m, ∑ j : Fin m,
          (σ i • antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩) *
            (σ j • antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
    _ = ∑ i : Fin m, ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) +
          ∑ j ∈ Finset.univ.erase i, (σ i * σ j) •
            (antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩ *
              antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩)) := by
        refine Finset.sum_congr rfl fun i _ => hdiag i
    _ = (m : ℂ) • 1 + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (σ i * σ j) •
          (antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩ *
            antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
    _ = (m : ℂ) • 1 := by
        have hzero : ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (σ i * σ j) •
            (antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩ *
              antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩) = 0 := by
          have hpair :
              (2 : ℂ) • ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (σ i * σ j) •
                (antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩ *
                  antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩) = 0 := by
            have hswap :
                ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (σ i * σ j) •
                  (antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩ *
                    antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩) =
                ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (σ i * σ j) •
                  (antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩ *
                    antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩) := by
              have h1 : ∀ S : Fin m → Fin m → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
                  ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, S i j =
                  ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, S j i := by
                intro S
                simp only [Finset.sum_sigma']
                refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
                · intro ⟨i, j⟩ hp
                  simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase,
                    true_and, ne_eq] at hp ⊢
                  exact ⟨Ne.symm hp.1, trivial⟩
                · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
                  cases h; rfl
                · intro ⟨i, j⟩ hp
                  simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase,
                    true_and, ne_eq] at hp
                  exact ⟨⟨j, i⟩, by simp [Ne.symm hp.1], rfl⟩
                · intro ⟨i, j⟩ _
                  rfl
              rw [h1 (fun i j => (σ i * σ j) •
                (antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩ *
                  antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩))]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [mul_comm (σ j) (σ i)]
            have h2_eq : (2 : ℂ) • ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (σ i * σ j) •
                (antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩ *
                  antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩) =
                (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (σ i * σ j) •
                  (antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩ *
                    antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩)) +
                (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, (σ i * σ j) •
                  (antiFamily n ⟨i, lt_of_lt_of_le i.isLt hm⟩ *
                    antiFamily n ⟨j, lt_of_lt_of_le j.isLt hm⟩)) := by
              rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
            rw [h2_eq]
            nth_rw 2 [hswap]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hij : (⟨i, lt_of_lt_of_le i.isLt hm⟩ : Fin n) ≠
                ⟨j, lt_of_lt_of_le j.isLt hm⟩ := by
              intro h
              have := congrArg Fin.val h
              exact (Finset.mem_erase.1 hj).1 (Fin.ext this.symm)
            rw [← smul_add, antiFamily_anti n hij, smul_zero]
          exact (smul_eq_zero.1 hpair).resolve_left (by norm_num)
        rw [hzero, add_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232216.main) := by
  intro H
  obtain ⟨δ', hδ', k₀, hk₀⟩ := H 1 (by norm_num) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  let m : ℕ := k₀ + 1
  let k : ℕ := 2 * m
  let D : ℕ := 2 ^ (m + 1)
  let N : ℕ := D * D
  have hm_pos : 0 < m := Nat.succ_pos k₀
  have hk_ge : k₀ ≤ k := by omega
  have hk_pos : 0 < k := by omega
  have hN_pos : 0 < N := by positivity
  let e : Fin D × Fin D ≃ Fin N := finProdFinEquiv
  let Γ : Fin m → Matrix (Fin D) (Fin D) ℂ :=
    fun i => antiFamily (m + 1) ⟨i, Nat.lt_succ_of_lt i.isLt⟩
  let S : Matrix (Fin D) (Fin D) ℂ := antiFamily (m + 1) ⟨m, Nat.lt_succ_self m⟩
  let M : Fin k → Matrix (Fin N) (Fin N) ℂ := fun i =>
    if h : i.val < m then
      Matrix.reindex e e (Γ ⟨i.val, h⟩ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ))
    else
      Matrix.reindex e e ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ Γ ⟨i.val - m, by omega⟩)
  have hHerm : ∀ i : Fin k, (M i).IsHermitian := by
    intro i
    dsimp [M]
    split_ifs with hi
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
        (antiFamily_herm (m + 1) _).eq, Matrix.conjTranspose_one]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
        (antiFamily_herm (m + 1) _).eq, Matrix.conjTranspose_one]
  have hSq : ∀ i : Fin k, M i * M i = 1 := by
    intro i
    dsimp [M]
    split_ifs with hi
    · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
        antiFamily_sq, mul_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
    · rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
        antiFamily_sq, mul_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  have hSpec : ∀ i : Fin k, ∀ z ∈ spectrum ℂ (M i), (1 : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 :=
    fun i z hz => spectrum_unit_norm_of_sq_one (M i) (hSq i) hz
  have hprob := hk₀ k hk_ge hk_pos N hN_pos M hHerm hSpec
  have h_empty : {s : Fin k → Bool | (smallCount (signedSum M s) δ' : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ)} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    let σ₁ : Fin m → ℂ := fun i => if s ⟨i.val, by omega⟩ = true then 1 else -1
    let σ₂ : Fin m → ℂ := fun i => if s ⟨m + i.val, by omega⟩ = true then 1 else -1
    have hσ₁ : ∀ i, σ₁ i ^ 2 = 1 := fun i => by dsimp [σ₁]; split_ifs <;> norm_num
    have hσ₂ : ∀ i, σ₂ i ^ 2 = 1 := fun i => by dsimp [σ₂]; split_ifs <;> norm_num
    let A₁ : Matrix (Fin D) (Fin D) ℂ := ∑ i : Fin m, σ₁ i • Γ i
    let A₂ : Matrix (Fin D) (Fin D) ℂ := ∑ i : Fin m, σ₂ i • Γ i
    let A : Matrix (Fin N) (Fin N) ℂ := Matrix.reindex e e (A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂)
    let B : Matrix (Fin N) (Fin N) ℂ := Matrix.reindex e e (A₁ ⊗ₖ 1 - 1 ⊗ₖ A₂)
    let U : Matrix (Fin N) (Fin N) ℂ := Matrix.reindex e e (S ⊗ₖ 1)
    have hA_eq : (∑ i : Fin k, if s i = true then M i else -M i) = A := by
      have hsplit : (∑ i : Fin k, if s i = true then M i else -M i) =
          (∑ i : Fin m, if s ⟨i.val, by omega⟩ = true then M ⟨i.val, by omega⟩ else -M ⟨i.val, by omega⟩) +
          (∑ i : Fin m, if s ⟨m + i.val, by omega⟩ = true then M ⟨m + i.val, by omega⟩ else -M ⟨m + i.val, by omega⟩) := by
        let e_sum : Fin m ⊕ Fin m ≃ Fin k := finSumFinEquiv.trans (finCongr (by omega : m + m = k))
        rw [← Equiv.sum_comp e_sum, Fintype.sum_sum_type]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun i _ => ?_
          have he : e_sum (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext (by simp [e_sum])
          rw [he]
        · refine Finset.sum_congr rfl fun i _ => ?_
          have he : e_sum (Sum.inr i) = ⟨m + i.val, by omega⟩ := Fin.ext (by simp [e_sum, Nat.add_comm])
          rw [he]
      rw [hsplit]
      have hL : (∑ i : Fin m, if s ⟨i.val, by omega⟩ = true then M ⟨i.val, by omega⟩ else -M ⟨i.val, by omega⟩) =
          Matrix.reindex e e (A₁ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) := by
        have h1 : ∀ i : Fin m,
            (if s ⟨i.val, by omega⟩ = true then M ⟨i.val, by omega⟩ else -M ⟨i.val, by omega⟩) =
            Matrix.reindex e e ((σ₁ i • Γ i) ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) := by
          intro i
          have hm1 : (⟨i.val, by omega⟩ : Fin k).val < m := i.isLt
          dsimp [M, σ₁]
          rw [dif_pos hm1]
          split_ifs <;> ext r c <;> simp
        simp_rw [h1]
        ext r c
        simp [A₁, Matrix.sum_apply, Finset.sum_mul]
      have hR : (∑ i : Fin m, if s ⟨m + i.val, by omega⟩ = true then M ⟨m + i.val, by omega⟩ else -M ⟨m + i.val, by omega⟩) =
          Matrix.reindex e e ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ A₂) := by
        have h1 : ∀ i : Fin m,
            (if s ⟨m + i.val, by omega⟩ = true then M ⟨m + i.val, by omega⟩ else -M ⟨m + i.val, by omega⟩) =
            Matrix.reindex e e ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ (σ₂ i • Γ i)) := by
          intro i
          have hm2 : ¬ ((⟨m + i.val, by omega⟩ : Fin k).val < m) := by dsimp; omega
          dsimp [M, σ₂]
          rw [dif_neg hm2]
          have hsub : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
          rw [hsub]
          split_ifs <;> ext r c <;> simp
        simp_rw [h1]
        ext r c
        simp [A₂, Matrix.sum_apply, Finset.mul_sum]
      rw [hL, hR]
      ext r c
      simp [A]
    have hA₁_sq : A₁ * A₁ = (m : ℂ) • 1 := signed_sum_antiFamily_sq (m + 1) m (Nat.le_succ m) σ₁ hσ₁
    have hA₂_sq : A₂ * A₂ = (m : ℂ) • 1 := signed_sum_antiFamily_sq (m + 1) m (Nat.le_succ m) σ₂ hσ₂
    have hSA₁ : S * A₁ = -(A₁ * S) := by
      simp only [A₁, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_neg]
      congr 1
      have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
        intro h; exact absurd (congrArg Fin.val h) (by dsimp; omega)
      exact eq_neg_of_add_eq_zero_left (antiFamily_anti (m + 1) hne)
    have hS_sq : S * S = 1 := antiFamily_sq (m + 1) ⟨m, Nat.lt_succ_self m⟩
    have hU_sq : U * U = 1 := by
      dsimp [U]
      rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, hS_sq, mul_one,
        Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
    have hAB : A * B = 0 := by
      dsimp [A, B]
      rw [Matrix.submatrix_mul_equiv]
      have hmul : (A₁ ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ) + 1 ⊗ₖ A₂) *
          (A₁ ⊗ₖ 1 - 1 ⊗ₖ A₂) = 0 := by
        rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
        simp only [← Matrix.mul_kronecker_mul, hA₁_sq, hA₂_sq, mul_one, one_mul,
          Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one]
        abel
      rw [hmul]
      ext r c; simp
    have hUAU : U * A * U = -B := by
      dsimp [U, A, B]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      have hmul : (S ⊗ₖ (1 : Matrix (Fin D) (Fin D) ℂ)) * (A₁ ⊗ₖ 1 + 1 ⊗ₖ A₂) * (S ⊗ₖ 1) =
          -(A₁ ⊗ₖ 1 - 1 ⊗ₖ A₂) := by
        rw [Matrix.mul_add, Matrix.add_mul]
        simp only [← Matrix.mul_kronecker_mul, mul_one, one_mul, hSA₁,
          Matrix.neg_mul, Matrix.mul_assoc, hS_sq]
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp
        ring
      rw [hmul]
      ext r c; simp
    let fA := Matrix.toLin' A
    let fB := Matrix.toLin' B
    let fU := Matrix.toLin' U
    let eU : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) :=
      { toLinearMap := fU
        invFun := fU
        left_inv := fun x => by
          change (fU ∘ₗ fU) x = x
          rw [← Matrix.toLin'_mul, hU_sq, Matrix.toLin'_one, LinearMap.id_apply]
        right_inv := fun x => by
          change (fU ∘ₗ fU) x = x
          rw [← Matrix.toLin'_mul, hU_sq, Matrix.toLin'_one, LinearMap.id_apply] }
    have hrank : Module.finrank ℂ (LinearMap.range fA) = Module.finrank ℂ (LinearMap.range fB) := by
      have hcomp : fU ∘ₗ fA ∘ₗ fU = -fB := by
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← mul_assoc, hUAU, map_neg]
      have hr1 : LinearMap.range (fU ∘ₗ fA ∘ₗ fU) = Submodule.map fU (LinearMap.range fA) := by
        rw [LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_eq_top.2 eU.surjective,
          Submodule.map_top]
      have hr2 : Module.finrank ℂ (Submodule.map fU (LinearMap.range fA)) =
          Module.finrank ℂ (LinearMap.range fA) :=
        LinearEquiv.finrank_map_eq eU (LinearMap.range fA)
      rw [← hr2, ← hr1, hcomp, LinearMap.range_neg]
    have hsub : LinearMap.range fB ≤ LinearMap.ker fA := by
      rintro y ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      change (fA ∘ₗ fB) x = 0
      rw [← Matrix.toLin'_mul, hAB, map_zero, LinearMap.zero_apply]
    have h_rk_le_ker : Module.finrank ℂ (LinearMap.range fA) ≤ Module.finrank ℂ (LinearMap.ker fA) := by
      rw [hrank]
      exact Submodule.finrank_mono hsub
    have h_rn := LinearMap.finrank_range_add_finrank_ker fA
    rw [Module.finrank_fin_fun] at h_rn
    have h_ker_ge : N ≤ 2 * Module.finrank ℂ (LinearMap.ker fA) := by omega
    have h_ker_le_sc : Module.finrank ℂ (LinearMap.ker fA) ≤ smallCount (signedSum M s) δ' := by
      refine Submodule.finrank_mono ?_
      refine le_trans ?_ (le_iSup (fun z : {w : ℂ // ‖w‖ < δ'} =>
        Module.End.eigenspace (Matrix.toLin' (signedSum M s)) z.val) ⟨0, by simpa using hδ'⟩)
      intro x hx
      rw [LinearMap.mem_ker] at hx
      rw [Module.End.mem_eigenspace_iff, zero_smul]
      simp only [signedSum, hA_eq, map_smul, LinearMap.smul_apply]
      change (Real.sqrt (k : ℝ) : ℂ)⁻¹ • fA x = 0
      rw [hx, smul_zero]
    have h_sc_ge : N ≤ 2 * smallCount (signedSum M s) δ' := le_trans h_ker_ge (Nat.mul_le_mul_left 2 h_ker_le_sc)
    have h_sc_real : (N : ℝ) ≤ 2 * (smallCount (signedSum M s) δ' : ℝ) := by exact_mod_cast h_sc_ge
    have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    linarith
  rw [h_empty, Set.ncard_empty] at hprob
  norm_num at hprob
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  linarith
