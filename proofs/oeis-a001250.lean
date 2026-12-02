import OMAStatements.S_oeis_a001250

open OMA.S_oeis_a001250

namespace OMA.P_oeis_a001250

noncomputable section

private def revEquiv (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := Fin.rev; invFun := Fin.rev; left_inv := Fin.rev_rev; right_inv := Fin.rev_rev

private lemma isUpDown_iff_isDownUp_rev {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    isUpDown n σ ↔ isDownUp n (σ.trans (revEquiv n)) := by
  simp only [isUpDown, isDownUp, Equiv.trans_apply, revEquiv, Equiv.coe_fn_mk]
  constructor <;> intro h i hi <;> have h' := h i hi <;> split_ifs with hp <;> simp only [hp, ↓reduceIte] at h' ⊢
  · exact Fin.rev_lt_rev.mpr h'
  · exact Fin.rev_lt_rev.mpr h'
  · exact Fin.rev_lt_rev.mp h'
  · exact Fin.rev_lt_rev.mp h'

private lemma isDownUp_iff_isUpDown_rev {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    isDownUp n σ ↔ isUpDown n (σ.trans (revEquiv n)) := by
  have := isUpDown_iff_isDownUp_rev (σ.trans (revEquiv n))
  have hid : (σ.trans (revEquiv n)).trans (revEquiv n) = σ := by ext i; simp [revEquiv]
  rw [hid] at this; exact this.symm

private def upDownCount (n : ℕ) : ℕ :=
  letI := Classical.decPred (isUpDown n); (Finset.univ.filter (isUpDown n)).card

private lemma downUpCount_eq (n : ℕ) :
    letI := Classical.decPred (isDownUp n); (Finset.univ.filter (isDownUp n)).card = upDownCount n := by
  classical
  change (Finset.univ.filter (isDownUp n)).card = (Finset.univ.filter (isUpDown n)).card
  refine Finset.card_bij (fun σ _ => σ.trans (revEquiv n)) ?_ ?_ ?_
  · intro σ hσ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact (isDownUp_iff_isUpDown_rev σ).mp hσ
  · intro a _ b _ hab; ext i; exact congrArg Fin.val (Fin.rev_inj.mp (congrArg (fun τ : Equiv.Perm (Fin n) => τ i) hab))
  · intro τ hτ; refine ⟨τ.trans (revEquiv n), ?_, by ext i; simp [revEquiv]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; exact (isUpDown_iff_isDownUp_rev τ).mp hτ

private lemma altPermCount_one : altPermCount 1 = 1 := by
  classical
  have h : Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) => isUpDown 1 σ ∨ isDownUp 1 σ) = Finset.univ := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; left; intro i hi; omega
  unfold altPermCount
  have : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) => isUpDown 1 σ ∨ isDownUp 1 σ)).card = 1 := by
    rw [h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  convert this

private lemma upDown_downUp_disjoint {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    ¬ (isUpDown n σ ∧ isDownUp n σ) := by
  rintro ⟨hu, hd⟩; have h1 := hu ⟨0, by omega⟩ (by simp; omega); have h2 := hd ⟨0, by omega⟩ (by simp; omega)
  simp only [Nat.zero_mod, ↓reduceIte] at h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)

private lemma altPermCount_eq_two_mul {n : ℕ} (hn : 2 ≤ n) : altPermCount n = 2 * upDownCount n := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (isUpDown n)) (Finset.univ.filter (isDownUp n)) := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact upDown_downUp_disjoint hn σ ⟨h1, h2⟩
  have huni : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => isUpDown n σ ∨ isDownUp n σ) =
      Finset.univ.filter (isUpDown n) ∪ Finset.univ.filter (isDownUp n) := by ext σ; simp [Finset.mem_union, Finset.mem_filter]
  have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => isUpDown n σ ∨ isDownUp n σ)).card = 2 * upDownCount n := by
    rw [huni, Finset.card_union_of_disjoint hdisj]
    have h1 : (Finset.univ.filter (isUpDown n)).card = upDownCount n := by unfold upDownCount; convert rfl
    have h2 : (Finset.univ.filter (isDownUp n)).card = upDownCount n := by convert downUpCount_eq n
    rw [h1, h2]; ring
  unfold altPermCount; convert hcard

private lemma upDownCount_zero : upDownCount 0 = 1 := by
  classical
  have : (Finset.univ.filter (isUpDown 0)).card = 1 := by
    have h : Finset.univ.filter (isUpDown 0) = Finset.univ := by ext σ; simp [isUpDown]
    rw [h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  unfold upDownCount; convert this

private lemma upDownCount_one : upDownCount 1 = 1 := by
  classical
  have : (Finset.univ.filter (isUpDown 1)).card = 1 := by
    have h : Finset.univ.filter (isUpDown 1) = Finset.univ := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; intro i hi; omega
    rw [h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  unfold upDownCount; convert this

private def altParity (k n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  if k % 2 = 1 then isUpDown n σ else isDownUp n σ

private lemma altParity_iff {k n : ℕ} (σ : Equiv.Perm (Fin n)) :
    altParity k n σ ↔ ∀ i : Fin n, ∀ h : (i : ℕ) + 1 < n,
        if ((i : ℕ) + k) % 2 = 1 then σ i < σ ⟨i + 1, h⟩ else σ ⟨i + 1, h⟩ < σ i := by
  unfold altParity isUpDown isDownUp
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · simp only [hk, Nat.zero_ne_one, ↓reduceIte]
    have hmod : ∀ a : ℕ, (a + k) % 2 = 1 ↔ a % 2 ≠ 0 := fun a => by omega
    simp only [hmod]; constructor <;> intro H i hi <;> by_cases h0 : (i : ℕ) % 2 = 0 <;> simpa [h0] using H i hi
  · simp only [hk, ↓reduceIte]
    have hmod : ∀ a : ℕ, (a + k) % 2 = 1 ↔ a % 2 = 0 := fun a => by omega
    simp only [hmod]

private def splitPerm {n k : ℕ} (hk : k ≤ n) (S : {S : Finset (Fin n) // S.card = k})
    (σL : Equiv.Perm (Fin k)) (σR : Equiv.Perm (Fin (n - k))) : Equiv.Perm (Fin (n + 1)) :=
  let eL := S.1.orderEmbOfFin S.2; let Sc := (Finset.univ : Finset (Fin n)) \ S.1
  have hSc : Sc.card = n - k := by simp [Sc, Finset.card_sdiff, S.2]
  let eR := Sc.orderEmbOfFin hSc
  let f : Fin (n + 1) → Fin (n + 1) := fun i =>
    if h1 : (i : ℕ) < k then (eL (σL ⟨i, h1⟩)).castSucc
    else if h2 : (i : ℕ) = k then Fin.last n
    else (eR (σR ⟨(i : ℕ) - k - 1, by omega⟩)).castSucc
  have hf_lt : ∀ i : Fin (n + 1), ∀ hi : (i : ℕ) < k, f i = (eL (σL ⟨i, hi⟩)).castSucc := fun i hi => by simp [f, hi]
  have hf_eq : ∀ i : Fin (n + 1), (i : ℕ) = k → f i = Fin.last n := fun i hi => by simp [f, hi]
  have hf_gt : ∀ i : Fin (n + 1), ∀ hi : k < (i : ℕ), f i = (eR (σR ⟨(i : ℕ) - k - 1, by omega⟩)).castSucc :=
    fun i hi => by simp [f, show ¬ (i : ℕ) < k by omega, show (i : ℕ) ≠ k by omega]
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy (i : ℕ) k with hi | hi | hi <;> rcases lt_trichotomy (j : ℕ) k with hj | hj | hj
    · rw [hf_lt i hi, hf_lt j hj] at hij
      exact Fin.ext (by simpa using congrArg (Fin.val : Fin k → ℕ) (σL.injective (eL.injective (Fin.castSucc_injective _ hij))))
    · rw [hf_lt i hi, hf_eq j hj] at hij
      exact absurd (congrArg Fin.val hij) (by simp only [Fin.val_castSucc, Fin.val_last]; exact ne_of_lt (eL _).isLt)
    · rw [hf_lt i hi, hf_gt j hj] at hij
      have hR := Finset.orderEmbOfFin_mem Sc hSc (σR ⟨(j : ℕ) - k - 1, by omega⟩)
      rw [← Fin.castSucc_injective _ hij] at hR
      exact absurd (Finset.orderEmbOfFin_mem S.1 S.2 (σL ⟨i, hi⟩)) (Finset.mem_sdiff.mp hR).2
    · rw [hf_eq i hi, hf_lt j hj] at hij
      exact absurd (congrArg Fin.val hij) (by simp only [Fin.val_castSucc, Fin.val_last]; exact (ne_of_lt (eL _).isLt).symm)
    · exact Fin.ext (by omega)
    · rw [hf_eq i hi, hf_gt j hj] at hij
      exact absurd (congrArg Fin.val hij) (by simp only [Fin.val_castSucc, Fin.val_last]; exact (ne_of_lt (eR _).isLt).symm)
    · rw [hf_gt i hi, hf_lt j hj] at hij
      have hR := Finset.orderEmbOfFin_mem Sc hSc (σR ⟨(i : ℕ) - k - 1, by omega⟩)
      rw [Fin.castSucc_injective _ hij] at hR
      exact absurd (Finset.orderEmbOfFin_mem S.1 S.2 (σL ⟨j, hj⟩)) (Finset.mem_sdiff.mp hR).2
    · rw [hf_gt i hi, hf_eq j hj] at hij
      exact absurd (congrArg Fin.val hij) (by simp only [Fin.val_castSucc, Fin.val_last]; exact ne_of_lt (eR _).isLt)
    · rw [hf_gt i hi, hf_gt j hj] at hij
      have := congrArg (Fin.val : Fin (n - k) → ℕ) (σR.injective (eR.injective (Fin.castSucc_injective _ hij)))
      dsimp at this; exact Fin.ext (by omega)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)

private lemma splitPerm_apply_lt {n k : ℕ} (hk : k ≤ n) (S : {S : Finset (Fin n) // S.card = k})
    (σL : Equiv.Perm (Fin k)) (σR : Equiv.Perm (Fin (n - k))) (i : Fin (n + 1)) (hi : (i : ℕ) < k) :
    splitPerm hk S σL σR i = (S.1.orderEmbOfFin S.2 (σL ⟨i, hi⟩)).castSucc := by simp [splitPerm, hi]

private lemma splitPerm_apply_eq {n k : ℕ} (hk : k ≤ n) (S : {S : Finset (Fin n) // S.card = k})
    (σL : Equiv.Perm (Fin k)) (σR : Equiv.Perm (Fin (n - k))) (i : Fin (n + 1)) (hi : (i : ℕ) = k) :
    splitPerm hk S σL σR i = Fin.last n := by simp [splitPerm, hi]

private lemma splitPerm_apply_gt {n k : ℕ} (hk : k ≤ n) (S : {S : Finset (Fin n) // S.card = k})
    (σL : Equiv.Perm (Fin k)) (σR : Equiv.Perm (Fin (n - k))) (i : Fin (n + 1)) (hi : k < (i : ℕ)) :
    splitPerm hk S σL σR i = (((Finset.univ : Finset (Fin n)) \ S.1).orderEmbOfFin (by simp [Finset.card_sdiff, S.2])
        (σR ⟨(i : ℕ) - k - 1, by omega⟩)).castSucc := by
  simp [splitPerm, show ¬ (i : ℕ) < k by omega, show (i : ℕ) ≠ k by omega]

private lemma splitPerm_mem {n k : ℕ} (hk : k ≤ n) (S : {S : Finset (Fin n) // S.card = k})
    (σL : Equiv.Perm (Fin k)) (σR : Equiv.Perm (Fin (n - k)))
    (hL : altParity k k σL) (hR : isUpDown (n - k) σR) :
    let τ := splitPerm hk S σL σR; altParity k (n + 1) τ ∧ τ ⟨k, by omega⟩ = Fin.last n := by
  intro τ; refine ⟨(altParity_iff τ).mpr fun i hi => ?_, splitPerm_apply_eq hk S σL σR ⟨k, by omega⟩ rfl⟩
  have hL' := (altParity_iff σL).mp hL; have hSk := S.2
  by_cases hlt : (i : ℕ) + 1 < k
  · have hi1 : (i : ℕ) < k := by omega
    have hcomp := hL' ⟨i, hi1⟩ hlt
    rw [splitPerm_apply_lt hk S σL σR i hi1, splitPerm_apply_lt hk S σL σR ⟨i + 1, hi⟩ hlt]
    split_ifs with hp <;> simp only [hp, ↓reduceIte] at hcomp <;>
      exact Fin.castSucc_lt_castSucc_iff.mpr ((S.1.orderEmbOfFin S.2).strictMono hcomp)
  · by_cases heq1 : (i : ℕ) + 1 = k
    · have hi1 : (i : ℕ) < k := by omega
      rw [if_pos (by omega : ((i : ℕ) + k) % 2 = 1),
        splitPerm_apply_lt hk S σL σR i hi1, splitPerm_apply_eq hk S σL σR ⟨i + 1, hi⟩ heq1]
      exact Fin.lt_def.mpr (by simp)
    · by_cases heq2 : (i : ℕ) = k
      · rw [if_neg (by omega : ((i : ℕ) + k) % 2 ≠ 1),
          splitPerm_apply_eq hk S σL σR i heq2, splitPerm_apply_gt hk S σL σR ⟨i + 1, hi⟩ (by simp; omega)]
        exact Fin.lt_def.mpr (by simp)
      · let j : ℕ := (i : ℕ) - k - 1; have hj1 : j + 1 < n - k := by have := i.isLt; omega
        have hcomp := hR ⟨j, by omega⟩ hj1
        rw [splitPerm_apply_gt hk S σL σR i (by omega), splitPerm_apply_gt hk S σL σR ⟨i + 1, hi⟩ (by simp; omega)]
        have hidx1 : (⟨(i : ℕ) - k - 1, by omega⟩ : Fin (n - k)) = ⟨j, by omega⟩ := Fin.ext rfl
        have hidx2 : (⟨(↑(⟨(i : ℕ) + 1, hi⟩ : Fin (n + 1)) : ℕ) - k - 1, by omega⟩ : Fin (n - k)) =
            ⟨j + 1, hj1⟩ := Fin.ext (by simp [j]; omega)
        rw [hidx1, hidx2]; have hpar : ((i : ℕ) + k) % 2 = 1 ↔ j % 2 = 0 := by omega
        split_ifs with hp
        · rw [if_pos (hpar.mp hp)] at hcomp
          exact Fin.castSucc_lt_castSucc_iff.mpr (((Finset.univ \ S.1).orderEmbOfFin _).strictMono hcomp)
        · rw [if_neg (fun h => hp (hpar.mpr h))] at hcomp
          exact Fin.castSucc_lt_castSucc_iff.mpr (((Finset.univ \ S.1).orderEmbOfFin _).strictMono hcomp)

private lemma upDownCount_rec {n : ℕ} (hn : 1 ≤ n) :
    2 * upDownCount (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * upDownCount k * upDownCount (n - k) := by
  classical
  rw [← altPermCount_eq_two_mul (by omega : 2 ≤ n + 1)]
  let A := Finset.univ.filter (fun τ : Equiv.Perm (Fin (n + 1)) => isUpDown (n + 1) τ ∨ isDownUp (n + 1) τ)
  have hA_eq : altPermCount (n + 1) = A.card := by unfold altPermCount; convert rfl
  rw [hA_eq]
  let B := Finset.sigma (Finset.range (n + 1)) fun k =>
    Finset.sigma (Finset.powersetCard k (Finset.univ : Finset (Fin n))) fun _ =>
      (Finset.univ.filter (altParity k k)) ×ˢ (Finset.univ.filter (isUpDown (n - k)))
  have hcardB : B.card = ∑ k ∈ Finset.range (n + 1), n.choose k * upDownCount k * upDownCount (n - k) := by
    simp only [B, Finset.card_sigma, Finset.card_product, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hL : (Finset.univ.filter (altParity k k)).card = upDownCount k := by
      unfold altParity; split_ifs
      · unfold upDownCount; convert rfl
      · convert downUpCount_eq k
    have hR : (Finset.univ.filter (isUpDown (n - k))).card = upDownCount (n - k) := by
      unfold upDownCount; convert rfl
    rw [hL, hR, mul_assoc]
  rw [← hcardB]
  refine (Finset.card_bij (fun x hx => by
      have hx' := Finset.mem_sigma.mp hx
      exact splitPerm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx'.1))
        ⟨x.2.1, (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx'.2).1).2⟩ x.2.2.1 x.2.2.2)
    ?_ ?_ ?_).symm
  · intro x hx
    simp only [B, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hmem := (splitPerm_mem (Nat.lt_succ_iff.mp hx.1) ⟨x.2.1, hx.2.1.2⟩ x.2.2.1 x.2.2.2 hx.2.2.1 hx.2.2.2).1
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, altParity] at hmem ⊢
    split_ifs at hmem; exact Or.inl hmem; exact Or.inr hmem
  · intro x hx y hy hxy
    simp only [B, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have hkx := Nat.lt_succ_iff.mp hx.1; have hky := Nat.lt_succ_iff.mp hy.1
    have hx_last := (splitPerm_mem hkx ⟨x.2.1, hx.2.1.2⟩ x.2.2.1 x.2.2.2 hx.2.2.1 hx.2.2.2).2
    have hy_last := (splitPerm_mem hky ⟨y.2.1, hy.2.1.2⟩ y.2.2.1 y.2.2.2 hy.2.2.1 hy.2.2.2).2
    have hk_eq : x.1 = y.1 := by
      have h1 : splitPerm hkx ⟨x.2.1, hx.2.1.2⟩ x.2.2.1 x.2.2.2 ⟨x.1, by omega⟩ =
          splitPerm hky ⟨y.2.1, hy.2.1.2⟩ y.2.2.1 y.2.2.2 ⟨y.1, by omega⟩ := by rw [hx_last, hy_last]
      rw [hxy] at h1
      exact congrArg Fin.val ((splitPerm hky ⟨y.2.1, hy.2.1.2⟩ y.2.2.1 y.2.2.2).injective h1)
    rcases x with ⟨k1, S1, σL1, σR1⟩; rcases y with ⟨k2, S2, σL2, σR2⟩
    dsimp at hk_eq; subst hk_eq; have hk1 : k1 ≤ n := Nat.lt_succ_iff.mp hx.1
    have hS_eq : S1 = S2 := by
      ext z
      have hz : ∀ (S : {S : Finset (Fin n) // S.card = k1}) (σL : Equiv.Perm (Fin k1))
          (σR : Equiv.Perm (Fin (n - k1))),
          z ∈ S.1 ↔ ∃ i : Fin (n + 1), (i : ℕ) < k1 ∧ splitPerm hk1 S σL σR i = z.castSucc := by
        intro S σL σR; constructor
        · intro hzS
          have heq : ∃ m : Fin k1, S.1.orderEmbOfFin S.2 m = z := by
            have := Finset.range_orderEmbOfFin S.1 S.2; rwa [← Set.mem_range, this]
          rcases heq with ⟨m, hm⟩; have hlt := (σL.symm m).isLt
          refine ⟨⟨(σL.symm m).val, by omega⟩, hlt, ?_⟩
          rw [splitPerm_apply_lt hk1 S σL σR _ hlt]; simp [hm]
        · rintro ⟨i, hik, hi⟩
          rw [splitPerm_apply_lt hk1 S σL σR i hik] at hi
          rw [← Fin.castSucc_injective _ hi]; exact Finset.orderEmbOfFin_mem _ _ _
      rw [hz ⟨S1, hx.2.1.2⟩ σL1 σR1, hz ⟨S2, hy.2.1.2⟩ σL2 σR2, hxy]
    subst hS_eq
    have hσL_eq : σL1 = σL2 := by
      ext m; have hm := congrFun (congrArg DFunLike.coe hxy) ⟨m.val, by have := m.isLt; omega⟩
      rw [splitPerm_apply_lt hk1 ⟨S1, hx.2.1.2⟩ σL1 σR1 _ m.isLt,
        splitPerm_apply_lt hk1 ⟨S1, hy.2.1.2⟩ σL2 σR2 _ m.isLt] at hm
      exact congrArg Fin.val ((S1.orderEmbOfFin hx.2.1.2).injective (Fin.castSucc_injective _ hm))
    have hσR_eq : σR1 = σR2 := by
      ext m; have hm_lt := m.isLt
      have hm := congrFun (congrArg DFunLike.coe hxy) ⟨k1 + 1 + m.val, by omega⟩
      rw [splitPerm_apply_gt hk1 ⟨S1, hx.2.1.2⟩ σL1 σR1 _ (by simp; omega),
        splitPerm_apply_gt hk1 ⟨S1, hy.2.1.2⟩ σL2 σR2 _ (by simp; omega)] at hm
      rw [show (⟨(⟨k1 + 1 + m.val, by omega⟩ : Fin (n + 1)).val - k1 - 1, by omega⟩ :
        Fin (n - k1)) = m from Fin.ext (by simp; omega)] at hm
      exact congrArg Fin.val ((((Finset.univ : Finset (Fin n)) \ S1).orderEmbOfFin
        (by simp [Finset.card_sdiff, hx.2.1.2])).injective (Fin.castSucc_injective _ hm))
    subst hσL_eq hσR_eq; rfl
  · intro τ hτ; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    let k := (τ.symm (Fin.last n)).val
    have hk : k ≤ n := Nat.lt_succ_iff.mp (τ.symm (Fin.last n)).isLt
    have hτk : τ ⟨k, by omega⟩ = Fin.last n := τ.apply_symm_apply _
    have hpar_τ : altParity k (n + 1) τ := by
      unfold altParity; by_cases hp : k % 2 = 1 <;> simp only [hp, ↓reduceIte]
      · refine hτ.resolve_right fun hd => ?_
        have hk1 : k - 1 < n + 1 := by omega
        have h := hd ⟨k - 1, hk1⟩ (by simp; omega)
        simp only [show (k - 1 : ℕ) % 2 = 0 by omega, ↓reduceIte] at h
        rw [show (⟨(⟨k - 1, hk1⟩ : Fin (n + 1)).val + 1, by simp; omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩
          from Fin.ext (by simp; omega), hτk] at h
        exact absurd h (not_lt_of_ge (Fin.le_last _))
      · refine hτ.resolve_left fun hu => ?_
        by_cases hk0 : k = 0
        · have h := hu ⟨0, by omega⟩ (by simp; omega)
          simp only [Nat.zero_mod, ↓reduceIte] at h
          have hz : τ ⟨0, by omega⟩ = Fin.last n := by rw [← hτk]; congr 1; exact Fin.ext (by simp [hk0])
          rw [hz] at h; exact absurd h (not_lt_of_ge (Fin.le_last _))
        · have hk1 : k - 1 < n + 1 := by omega
          have h := hu ⟨k - 1, hk1⟩ (by simp; omega)
          simp only [show (k - 1 : ℕ) % 2 ≠ 0 by omega, ↓reduceIte] at h
          rw [show (⟨(⟨k - 1, hk1⟩ : Fin (n + 1)).val + 1, by simp; omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩
            from Fin.ext (by simp; omega), hτk] at h
          exact absurd h (not_lt_of_ge (Fin.le_last _))
    have hlt_n : ∀ i : Fin (n + 1), (i : ℕ) ≠ k → (τ i).val < n := fun i hik =>
      lt_of_le_of_ne (Fin.is_le _) (Fin.val_ne_of_ne fun h => hik (congrArg Fin.val (τ.injective (h.trans hτk.symm))))
    let S : Finset (Fin n) := (Finset.range k).attach.image fun j =>
      ⟨(τ ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩).val,
        hlt_n ⟨j.1, by have := Finset.mem_range.mp j.2; omega⟩ (by have := Finset.mem_range.mp j.2; dsimp; omega)⟩
    have hS : S.card = k := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have h1 : (τ ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩).val =
            (τ ⟨b.1, by have := Finset.mem_range.mp b.2; omega⟩).val := congrArg (Fin.val : Fin n → ℕ) hab
        exact Subtype.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) (τ.injective (Fin.ext h1)))
    let eL := S.orderEmbOfFin hS; let Sc := (Finset.univ : Finset (Fin n)) \ S
    have hSc : Sc.card = n - k := by simp [Sc, Finset.card_sdiff, hS]
    let eR := Sc.orderEmbOfFin hSc
    have hmemL : ∀ m : Fin k, (⟨(τ ⟨m.1, by have := m.isLt; omega⟩).val,
        hlt_n ⟨m.1, by have := m.isLt; omega⟩ (by dsimp; have := m.isLt; omega)⟩ : Fin n) ∈ S :=
      fun m => Finset.mem_image.mpr ⟨⟨m.1, Finset.mem_range.mpr m.isLt⟩, Finset.mem_attach _ _, rfl⟩
    let σL_fun : Fin k → Fin k := fun m => Classical.choose
      ((Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin S hS]; exact hmemL m)))
    have hσL_spec : ∀ m : Fin k, eL (σL_fun m) =
        ⟨(τ ⟨m.1, by have := m.isLt; omega⟩).val, hlt_n _ (by dsimp; have := m.isLt; omega)⟩ :=
      fun m => Classical.choose_spec (Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin S hS]; exact hmemL m))
    have hσL_inj : Function.Injective σL_fun := fun a b hab => by
      have := congrArg eL hab; rw [hσL_spec, hσL_spec] at this
      exact Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) (τ.injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) this))))
    let σL : Equiv.Perm (Fin k) :=
      Equiv.ofBijective σL_fun ((Fintype.bijective_iff_injective_and_card σL_fun).mpr ⟨hσL_inj, rfl⟩)
    have hmemR : ∀ m : Fin (n - k), (⟨(τ ⟨k + 1 + m.1, by have := m.isLt; omega⟩).val,
        hlt_n _ (by dsimp; have := m.isLt; omega)⟩ : Fin n) ∈ Sc := fun m => by
      simp only [Sc, Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_image, Finset.mem_attach, not_exists]
      intro j hj; have hv := congrArg (Fin.val : Fin (n + 1) → ℕ) (τ.injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) hj)))
      have hjr := Finset.mem_range.mp j.2; dsimp at hv; omega
    let σR_fun : Fin (n - k) → Fin (n - k) := fun m => Classical.choose
      ((Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin Sc hSc]; exact hmemR m)))
    have hσR_spec : ∀ m : Fin (n - k), eR (σR_fun m) =
        ⟨(τ ⟨k + 1 + m.1, by have := m.isLt; omega⟩).val, hlt_n _ (by dsimp; have := m.isLt; omega)⟩ :=
      fun m => Classical.choose_spec (Set.mem_range.mp (by rw [Finset.range_orderEmbOfFin Sc hSc]; exact hmemR m))
    have hσR_inj : Function.Injective σR_fun := fun a b hab => by
      have := congrArg eR hab; rw [hσR_spec, hσR_spec] at this
      have hv := congrArg (Fin.val : Fin (n + 1) → ℕ) (τ.injective (Fin.ext (congrArg (Fin.val : Fin n → ℕ) this)))
      dsimp at hv; ext; omega
    let σR : Equiv.Perm (Fin (n - k)) :=
      Equiv.ofBijective σR_fun ((Fintype.bijective_iff_injective_and_card σR_fun).mpr ⟨hσR_inj, rfl⟩)
    have hσL_app : ∀ x : Fin k, σL x = σL_fun x := fun _ => rfl
    have hσR_app : ∀ x : Fin (n - k), σR x = σR_fun x := fun _ => rfl
    have hpar_τ' := (altParity_iff τ).mp hpar_τ
    have hL_ok : altParity k k σL := (altParity_iff σL).mpr fun m hm => by
      have hcomp := hpar_τ' ⟨m.1, by omega⟩ (by simp; omega)
      have h1 : (⟨m.1 + 1, by omega⟩ : Fin (n + 1)) = ⟨(⟨m.1 + 1, hm⟩ : Fin k).1, by omega⟩ := rfl
      rw [h1] at hcomp; split_ifs with hp <;> simp only [hp, ↓reduceIte] at hcomp <;>
        exact eL.strictMono.lt_iff_lt.mp (by
          change eL _ < eL _; rw [hσL_app, hσL_app, hσL_spec, hσL_spec]; exact Fin.lt_def.mpr hcomp)
    have hR_ok : isUpDown (n - k) σR := fun m hm => by
      have hcomp := hpar_τ' ⟨k + 1 + m.1, by omega⟩ (by simp; omega)
      have hpar : ((k + 1 + m.1 : ℕ) + k) % 2 = 1 ↔ m.1 % 2 = 0 := by omega
      have h1 : (⟨(k + 1 + m.1 : ℕ) + 1, by simp; omega⟩ : Fin (n + 1)) =
          ⟨k + 1 + (⟨m.1 + 1, hm⟩ : Fin (n - k)).1, by omega⟩ := Fin.ext (by simp; omega)
      rw [h1] at hcomp; split_ifs with he
      · rw [if_pos (hpar.mpr he)] at hcomp
        exact eR.strictMono.lt_iff_lt.mp (by
          change eR _ < eR _; rw [hσR_app, hσR_app, hσR_spec, hσR_spec]; exact Fin.lt_def.mpr hcomp)
      · rw [if_neg (fun h => he (hpar.mp h))] at hcomp
        exact eR.strictMono.lt_iff_lt.mp (by
          change eR _ < eR _; rw [hσR_app, hσR_app, hσR_spec, hσR_spec]; exact Fin.lt_def.mpr hcomp)
    refine ⟨⟨k, S, σL, σR⟩, ?_, ?_⟩
    · simp only [B, Finset.mem_sigma, Finset.mem_range, Finset.mem_powersetCard, Finset.mem_product,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by omega, ⟨Finset.subset_univ _, hS⟩, hL_ok, hR_ok⟩
    · ext i; rcases lt_trichotomy (i : ℕ) k with hi | hi | hi
      · rw [splitPerm_apply_lt hk ⟨S, hS⟩ σL σR i hi, Fin.val_castSucc]
        exact congrArg (Fin.val : Fin n → ℕ) ((congrArg eL (hσL_app ⟨i.1, hi⟩)).trans (hσL_spec ⟨i.1, hi⟩))
      · rw [splitPerm_apply_eq hk ⟨S, hS⟩ σL σR i hi, show i = ⟨k, by omega⟩ from Fin.ext hi, hτk]
      · rw [splitPerm_apply_gt hk ⟨S, hS⟩ σL σR i hi, Fin.val_castSucc]
        have hv := congrArg (Fin.val : Fin n → ℕ)
          ((congrArg eR (hσR_app ⟨i.1 - k - 1, by omega⟩)).trans (hσR_spec ⟨i.1 - k - 1, by omega⟩))
        simpa [show k + 1 + (i.1 - k - 1) = i.1 by omega] using hv

private def USeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (upDownCount n : ℚ) / (n.factorial : ℚ)

private lemma derivative_USeries : PowerSeries.derivative ℚ USeries = 1 + USeries + (1 / 2 : ℚ) • USeries ^ 2 := by
  ext n; rw [PowerSeries.coeff_derivative]; simp only [map_add, map_smul, PowerSeries.coeff_one, smul_eq_mul]
  rcases n with _ | m
  · simp [USeries, upDownCount_one, sq]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, USeries, PowerSeries.coeff_mk, sq, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
      (if x = 0 then 0 else (upDownCount x : ℚ) / (x.factorial : ℚ)) *
        (if y = 0 then 0 else (upDownCount y : ℚ) / (y.factorial : ℚ))),
      Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.sub_self, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    have hmid : ∑ k ∈ Finset.range m,
        (if k + 1 = 0 then 0 else (upDownCount (k + 1) : ℚ) / ((k + 1).factorial : ℚ)) *
          (if m + 1 - (k + 1) = 0 then 0 else (upDownCount (m + 1 - (k + 1)) : ℚ) / ((m + 1 - (k + 1)).factorial : ℚ)) =
        (∑ k ∈ Finset.range m, ((m + 1).choose (k + 1) : ℚ) * upDownCount (k + 1) * upDownCount (m + 1 - (k + 1))) /
          ((m + 1).factorial : ℚ) := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := Finset.mem_range.mp hk; rw [if_neg (by omega), if_neg (by omega)]
      have hchq : ((m + 1).choose (k + 1) : ℚ) * ((k + 1).factorial : ℚ) * ((m + 1 - (k + 1)).factorial : ℚ) =
          ((m + 1).factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ m + 1 by omega)
      have hf1 : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((m + 1 - (k + 1)).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf3 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch0 : ((m + 1).choose (k + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      rw [← hchq]; field_simp [hf1, hf2, hch0]
    rw [hmid]
    have hrecq : (2 : ℚ) * upDownCount (m + 2) =
        ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℚ) * upDownCount k * upDownCount (m + 1 - k) := by
      exact_mod_cast upDownCount_rec (n := m + 1) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hrecq
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, upDownCount_zero,
      Nat.cast_one, mul_one, one_mul] at hrecq
    have hf1 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((m + 2).factorial : ℚ) = (m + 2 : ℚ) * ((m + 1).factorial : ℚ) := by rw [Nat.factorial_succ]; push_cast; ring
    have hidx : m + 1 + 1 = m + 2 := rfl
    simp only [Nat.add_sub_add_right] at hrecq
    rw [hidx, hf2]; push_cast; field_simp [hf1]; linear_combination ((m : ℚ) + 2) * hrecq

private def DPoly : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ where
  toFun P := (1 + Polynomial.X + (1 / 2 : ℚ) • Polynomial.X ^ 2) * Polynomial.derivative P
  map_add' P Q := by simp [mul_add]
  map_smul' c P := by simp [Algebra.smul_def]; ring

private lemma deriv_aeval_U (P : Polynomial ℚ) :
    PowerSeries.derivative ℚ (Polynomial.aeval USeries P) = Polynomial.aeval USeries (DPoly P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, Polynomial.aeval_C, DPoly, LinearMap.coe_mk, AddHom.coe_mk,
      Polynomial.derivative_C_mul_X_pow, map_pow, Polynomial.aeval_X, Polynomial.aeval_add,
      Polynomial.aeval_one, Algebra.smul_def, PowerSeries.algebraMap_eq, Polynomial.algebraMap_eq]
    cases n with
    | zero => simp [PowerSeries.derivative_C]
    | succ k =>
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, PowerSeries.derivative_pow,
        derivative_USeries]
      simp only [Algebra.smul_def, PowerSeries.algebraMap_eq, Algebra.algebraMap_self, RingHom.id_apply]
      rw [← map_natCast PowerSeries.C (k + 1)]; ring

private lemma iterate_deriv_U (n : ℕ) :
    (PowerSeries.derivative ℚ)^[n] USeries = Polynomial.aeval USeries ((DPoly^[n]) Polynomial.X) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, deriv_aeval_U, Function.iterate_succ_apply']

private lemma coeff_DPoly_zero_eq_coeff_one (Q : Polynomial ℚ) :
    (DPoly Q).coeff 0 = Q.coeff 1 := by simp [DPoly, Polynomial.coeff_mul, Polynomial.coeff_derivative]

private lemma upDownCount_succ_eq_coeff_one (n : ℕ) :
    (upDownCount (n + 1) : ℚ) = ((DPoly^[n]) Polynomial.X).coeff 1 := by
  have h1 := PowerSeries.constantCoeff_iterate_derivative USeries (n + 1); rw [iterate_deriv_U] at h1
  have hcc : PowerSeries.constantCoeff (Polynomial.aeval USeries ((DPoly^[n + 1]) Polynomial.X)) =
      ((DPoly^[n + 1]) Polynomial.X).coeff 0 := by
    have h0 : PowerSeries.constantCoeff USeries = 0 := by simp [USeries]
    induction ((DPoly^[n + 1]) Polynomial.X) using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        map_mul, PowerSeries.algebraMap_eq, PowerSeries.constantCoeff_C, map_pow, h0, Polynomial.coeff_C_mul_X_pow]
      cases m with
      | zero => simp
      | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hcc, Function.iterate_succ_apply', coeff_DPoly_zero_eq_coeff_one] at h1
  simp only [USeries, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte] at h1
  have hf : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf] at h1; exact h1.symm

private def fSeq : ℕ → ℕ → ℚ
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j => (j + 2 : ℚ) * fSeq n (j + 1) + (j + 1 : ℚ) * fSeq n j +
      if j = 0 then 0 else ((j : ℚ) / 2) * fSeq n (j - 1)

private lemma coeff_iterate_DPoly_X (n j : ℕ) : ((DPoly^[n]) Polynomial.X).coeff (j + 1) = fSeq n j := by
  induction n generalizing j with
  | zero => rcases j with _ | m <;> simp [fSeq, Polynomial.coeff_X]
  | succ k ih =>
    rw [Function.iterate_succ_apply']; set Q := (DPoly^[k]) Polynomial.X
    have hd : (DPoly Q).coeff (j + 1) = (Q.derivative).coeff (j + 1) + (Q.derivative).coeff j +
          if j = 0 then 0 else (1 / 2 : ℚ) * (Q.derivative).coeff (j - 1) := by
      have heq : DPoly Q = Q.derivative + Polynomial.X * Q.derivative +
          Polynomial.C (1 / 2 : ℚ) * (Polynomial.X ^ 2 * Q.derivative) := by
        simp only [DPoly, LinearMap.coe_mk, AddHom.coe_mk, Algebra.smul_def, Polynomial.algebraMap_eq]; ring
      rw [heq, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      cases j <;> simp
    rw [hd]; simp only [Polynomial.coeff_derivative, ih]
    cases j with
    | zero => simp [fSeq]; ring
    | succ m => simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, fSeq]; push_cast; ring

private lemma fSeq_lt {n j : ℕ} (h : n < j) : fSeq n j = 0 := by
  induction n generalizing j with
  | zero => simp [fSeq, show j ≠ 0 by omega]
  | succ k ih =>
    simp only [fSeq]; rw [ih (by omega), ih (by omega)]
    split_ifs with hj
    · simp
    · rw [ih (by omega)]; simp

private lemma fSeq_diag (k : ℕ) : fSeq k k = (k.factorial : ℚ) / (2 : ℚ) ^ k := by
  induction k with
  | zero => simp [fSeq]
  | succ m ih =>
    simp only [fSeq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [fSeq_lt (by omega), fSeq_lt (by omega), ih, Nat.factorial_succ, pow_succ]; push_cast; ring

private def vSeries (k : ℕ) : PowerSeries ℚ := PowerSeries.mk (fun n => fSeq n k)
private def wSeries (k : ℕ) : PowerSeries ℚ := PowerSeries.mk (fun m => fSeq (m + k) k)

private lemma coeff_X_mul_zero (f : PowerSeries ℚ) : PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']; simp

private lemma coeff_X_mul_succ (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']; simp

private lemma vSeries_eq (k : ℕ) : vSeries k = PowerSeries.X ^ k * wSeries k := by
  ext n; rw [PowerSeries.coeff_X_pow_mul']; simp only [vSeries, wSeries, PowerSeries.coeff_mk]
  split_ifs with h
  · rw [show n - k + k = n by omega]
  · exact fSeq_lt (by omega)

private lemma constantCoeff_wSeries (k : ℕ) :
    PowerSeries.constantCoeff (wSeries k) = (k.factorial : ℚ) / (2 : ℚ) ^ k := by simp [wSeries, fSeq_diag]

private lemma constantCoeff_wSeries_ne_zero (k : ℕ) :
    PowerSeries.constantCoeff (wSeries k) ≠ 0 := by rw [constantCoeff_wSeries]; positivity

private def sSeries : ℕ → PowerSeries ℚ
  | 0 => wSeries 0
  | k + 1 => (2 / (k + 1 : ℚ)) • (wSeries (k + 1) * (wSeries k)⁻¹)

private lemma constantCoeff_sSeries (k : ℕ) : PowerSeries.constantCoeff (sSeries k) = 1 := by
  cases k with
  | zero => simp [sSeries, constantCoeff_wSeries]
  | succ m =>
    have hinv : PowerSeries.constantCoeff (wSeries m)⁻¹ = (PowerSeries.constantCoeff (wSeries m))⁻¹ := by
      have hmul := congrArg PowerSeries.constantCoeff (PowerSeries.mul_inv_cancel (wSeries m) (constantCoeff_wSeries_ne_zero m))
      rw [map_mul, map_one] at hmul; exact eq_inv_of_mul_eq_one_right hmul
    simp only [sSeries, Algebra.smul_def, PowerSeries.algebraMap_eq, map_mul, PowerSeries.constantCoeff_C,
      hinv, constantCoeff_wSeries, Nat.factorial_succ, pow_succ]
    have hf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp : (2 : ℚ) ^ m ≠ 0 := by positivity
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hf, hp, hm1]

private lemma vSeries_succ_eq (k : ℕ) :
    vSeries (k + 1) = ((k + 1 : ℚ) / 2) • (PowerSeries.X * sSeries (k + 1) * vSeries k) := by
  rw [vSeries_eq (k + 1), vSeries_eq k]; simp only [sSeries, Algebra.smul_def, PowerSeries.algebraMap_eq]
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  calc PowerSeries.X ^ (k + 1) * wSeries (k + 1) = 1 * PowerSeries.X ^ (k + 1) * wSeries (k + 1) * 1 := by ring
    _ = PowerSeries.C (((k + 1 : ℚ) / 2) * (2 / (k + 1 : ℚ))) *
          (PowerSeries.X * PowerSeries.X ^ k) * wSeries (k + 1) * ((wSeries k)⁻¹ * wSeries k) := by
        rw [show ((k + 1 : ℚ) / 2) * (2 / (k + 1 : ℚ)) = 1 by field_simp, map_one, ← pow_succ',
          PowerSeries.inv_mul_cancel _ (constantCoeff_wSeries_ne_zero k)]
    _ = PowerSeries.C ((k + 1 : ℚ) / 2) *
          (PowerSeries.X * (PowerSeries.C (2 / (k + 1 : ℚ)) * (wSeries (k + 1) * (wSeries k)⁻¹)) *
            (PowerSeries.X ^ k * wSeries k)) := by rw [map_mul]; ring

private lemma vSeries_rec_zero : (1 - PowerSeries.X) * vSeries 0 - (2 : ℚ) • (PowerSeries.X * vSeries 1) = 1 := by
  ext n; simp only [sub_mul, one_mul, map_sub, map_smul, PowerSeries.coeff_one, smul_eq_mul]
  cases n with
  | zero => simp [coeff_X_mul_zero, vSeries, fSeq]
  | succ m =>
    rw [coeff_X_mul_succ, coeff_X_mul_succ]
    simp only [Nat.succ_ne_zero, ↓reduceIte, vSeries, PowerSeries.coeff_mk, fSeq, Nat.cast_zero, zero_add, add_zero]; ring

private lemma vSeries_rec_succ (k : ℕ) :
    (1 - (k + 2 : ℚ) • PowerSeries.X) * vSeries (k + 1) - (k + 3 : ℚ) • (PowerSeries.X * vSeries (k + 2)) =
        ((k + 1 : ℚ) / 2) • (PowerSeries.X * vSeries k) := by
  ext n; simp only [sub_mul, one_mul, map_sub, Algebra.smul_def, PowerSeries.algebraMap_eq, mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [coeff_X_mul_zero, vSeries, fSeq_lt (by omega : 0 < k + 1)]
  | succ m =>
    simp only [coeff_X_mul_succ, vSeries, PowerSeries.coeff_mk, fSeq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring

private lemma sSeries_cf (k : ℕ) :
    sSeries k * (1 - (k + 1 : ℚ) • PowerSeries.X -
      (((k + 1 : ℚ) * (k + 2 : ℚ)) / 2) • (PowerSeries.X ^ 2 * sSeries (k + 1))) = 1 := by
  cases k with
  | zero =>
    have h := vSeries_rec_zero; rw [vSeries_succ_eq 0] at h
    have hv0 : vSeries 0 = sSeries 0 := by simpa [sSeries] using vSeries_eq 0
    rw [hv0] at h
    have hfactor : sSeries 0 * (sSeries 0 * (1 - (0 + 1 : ℚ) • PowerSeries.X -
        (((0 + 1 : ℚ) * (0 + 2 : ℚ)) / 2) • (PowerSeries.X ^ 2 * sSeries 1)) - 1) = 0 := by
      simp only [Algebra.smul_def, PowerSeries.algebraMap_eq] at h ⊢
      rw [show (0 : ℕ) + 1 = 1 from rfl, Nat.cast_zero, zero_add] at h
      rw [show (0 : ℚ) + 1 = 1 by norm_num, show (0 : ℚ) + 2 = 2 by norm_num,
        show (1 : ℚ) * 2 / 2 = 1 by norm_num, map_one]
      have hc2 : PowerSeries.C (2 : ℚ) * PowerSeries.C ((1 : ℚ) / 2) = 1 := by rw [← map_mul]; norm_num
      have h' : (1 - PowerSeries.X) * sSeries 0 - PowerSeries.X ^ 2 * sSeries 1 * sSeries 0 = 1 := by
        linear_combination h + PowerSeries.X ^ 2 * sSeries 1 * sSeries 0 * hc2
      linear_combination sSeries 0 * h'
    have hnz : sSeries 0 ≠ 0 := fun hz => by
      have := constantCoeff_sSeries 0; rw [hz, map_zero] at this; norm_num at this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hnz)
  | succ m =>
    have h := vSeries_rec_succ m; rw [vSeries_succ_eq (m + 1), vSeries_succ_eq m] at h
    have hfactor : ((m + 1 : ℚ) / 2) • (PowerSeries.X * vSeries m) *
        (sSeries (m + 1) * (1 - (m + 2 : ℚ) • PowerSeries.X -
          (((m + 2 : ℚ) * (m + 3 : ℚ)) / 2) • (PowerSeries.X ^ 2 * sSeries (m + 2))) - 1) = 0 := by
      simp only [Algebra.smul_def, PowerSeries.algebraMap_eq] at h ⊢; push_cast at h ⊢
      rw [show (m : ℚ) + 1 + 1 = (m : ℚ) + 2 by ring] at h
      have hC : PowerSeries.C (((m : ℚ) + 2) * ((m : ℚ) + 3) / 2) =
          PowerSeries.C ((m : ℚ) + 3) * PowerSeries.C (((m : ℚ) + 2) / 2) := by rw [← map_mul]; congr 1; ring
      rw [hC]; linear_combination h
    have hnz : ((m + 1 : ℚ) / 2) • (PowerSeries.X * vSeries m) ≠ 0 := fun hz => by
      have hc := congrArg (PowerSeries.coeff (m + 1)) hz
      rw [map_smul, coeff_X_mul_succ, map_zero, smul_eq_mul] at hc
      simp only [vSeries, PowerSeries.coeff_mk, fSeq_diag] at hc
      exact (show ((m + 1 : ℚ) / 2) * ((m.factorial : ℚ) / (2 : ℚ) ^ m) ≠ 0 by positivity) hc
    have hzero := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hnz)
    convert hzero using 2; push_cast; ring

private def tCanon (k : ℕ) : PowerSeries ℚ := (1 - (k + 1 : ℚ) • PowerSeries.X) * sSeries k

private lemma tCanon_cc (k : ℕ) : PowerSeries.constantCoeff (tCanon k) ≠ 0 := by simp [tCanon, constantCoeff_sSeries]

private lemma cfStep_iff (k : ℕ) {t tNext : PowerSeries ℚ} (hcc : PowerSeries.constantCoeff tNext ≠ 0) :
    t = cfStep k tNext ↔
      t * ((2 : ℚ) • ((1 - (k + 1 : ℚ) • PowerSeries.X) * (1 - (k + 2 : ℚ) • PowerSeries.X)) -
        ((k + 1 : ℚ) * (k + 2 : ℚ)) • PowerSeries.X ^ 2 * tNext) =
      (2 : ℚ) • ((1 - (k + 1 : ℚ) • PowerSeries.X) * (1 - (k + 2 : ℚ) • PowerSeries.X)) := by
  set A : PowerSeries ℚ := ((k + 1 : ℚ) * (k + 2 : ℚ)) • PowerSeries.X ^ 2
  set B : PowerSeries ℚ := (2 : ℚ) • ((1 - (k + 1 : ℚ) • PowerSeries.X) * (1 - (k + 2 : ℚ) • PowerSeries.X))
  set D := A - B * tNext⁻¹
  have hD_cc : PowerSeries.constantCoeff D ≠ 0 := by
    have hinv : PowerSeries.constantCoeff tNext⁻¹ ≠ 0 := fun h0 => by
      have hmul := congrArg PowerSeries.constantCoeff (PowerSeries.mul_inv_cancel tNext hcc)
      rw [map_mul, h0, mul_zero, map_one] at hmul; norm_num at hmul
    have hA : PowerSeries.constantCoeff A = 0 := by simp [A]
    have hB : PowerSeries.constantCoeff B = 2 := by simp [B]
    rw [map_sub, map_mul, hA, hB, zero_sub, neg_ne_zero]; exact mul_ne_zero (by norm_num) hinv
  have hD_mul : D * tNext = A * tNext - B := by simp only [D, sub_mul, mul_assoc, PowerSeries.inv_mul_cancel tNext hcc, mul_one]
  unfold cfStep; change t = 1 - A * D⁻¹ ↔ t * (B - A * tNext) = B
  have hiff : (1 - A * D⁻¹) * D = D - A := by rw [sub_mul, one_mul, mul_assoc, PowerSeries.inv_mul_cancel D hD_cc, mul_one]
  constructor
  · intro h; have h1 : t * D = D - A := by rw [h]; exact hiff
    have h2 := congrArg (· * tNext) h1; rw [mul_assoc, hD_mul, sub_mul, hD_mul] at h2; linear_combination -h2
  · intro h; have h1 : (t * D - (D - A)) * tNext = 0 := by rw [sub_mul, sub_mul, mul_assoc, hD_mul]; linear_combination -h
    have h3 : t * D = D - A := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (fun hz => hcc (by rw [hz, map_zero])))
    have h4 : (t - (1 - A * D⁻¹)) * D = 0 := by rw [sub_mul, h3, hiff, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right (fun hz => hD_cc (by rw [hz, map_zero])))

private lemma tCanon_rec (k : ℕ) : tCanon k = cfStep k (tCanon (k + 1)) := by
  rw [cfStep_iff k (tCanon_cc (k + 1))]; have hcf := sSeries_cf k
  simp only [tCanon, Nat.cast_add, Nat.cast_one, show (k : ℚ) + 1 + 1 = (k : ℚ) + 2 by ring]
  have h1 : (1 - (k + 1 : ℚ) • PowerSeries.X) * sSeries k *
      ((2 : ℚ) • ((1 - (k + 1 : ℚ) • PowerSeries.X) * (1 - (k + 2 : ℚ) • PowerSeries.X)) -
        ((k + 1 : ℚ) * (k + 2 : ℚ)) • PowerSeries.X ^ 2 * ((1 - (k + 2 : ℚ) • PowerSeries.X) * sSeries (k + 1))) =
      (2 : ℚ) • ((1 - (k + 1 : ℚ) • PowerSeries.X) * (1 - (k + 2 : ℚ) • PowerSeries.X)) *
        (sSeries k * (1 - (k + 1 : ℚ) • PowerSeries.X -
          (((k + 1 : ℚ) * (k + 2 : ℚ)) / 2) • (PowerSeries.X ^ 2 * sSeries (k + 1)))) := by
    simp only [Algebra.smul_def, PowerSeries.algebraMap_eq]
    have hC2 : PowerSeries.C (((k : ℚ) + 1) * ((k : ℚ) + 2)) =
        PowerSeries.C (((k : ℚ) + 1) * ((k : ℚ) + 2) / 2) * PowerSeries.C 2 := by rw [← map_mul]; congr 1; ring
    rw [hC2]; ring
  rw [h1, hcf, mul_one]

private lemma cf_unique (T' : ℕ → PowerSeries ℚ)
    (hT' : ∀ k : ℕ, PowerSeries.constantCoeff (T' k) ≠ 0 ∧ T' k = cfStep k (T' (k + 1))) : T' = tCanon := by
  have hcoeff : ∀ n k : ℕ, PowerSeries.coeff n (T' k) = PowerSeries.coeff n (tCanon k) := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro k
      have heq1 := (cfStep_iff k (hT' (k + 1)).1).mp (hT' k).2
      have heq2 := (cfStep_iff k (tCanon_cc (k + 1))).mp (tCanon_rec k)
      set B : PowerSeries ℚ := (2 : ℚ) • ((1 - (k + 1 : ℚ) • PowerSeries.X) * (1 - (k + 2 : ℚ) • PowerSeries.X))
      set A : PowerSeries ℚ := ((k + 1 : ℚ) * (k + 2 : ℚ)) • PowerSeries.X ^ 2
      have hdiff : (T' k - tCanon k) * B = A * (T' k * T' (k + 1) - tCanon k * tCanon (k + 1)) := by linear_combination heq1 - heq2
      have hprod_lt : ∀ m < n, PowerSeries.coeff m (T' k * T' (k + 1) - tCanon k * tCanon (k + 1)) = 0 := by
        intro m hm
        rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x (T' k) * PowerSeries.coeff y (T' (k + 1))),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x (tCanon k) * PowerSeries.coeff y (tCanon (k + 1))),
          sub_eq_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj; rw [ih j (by omega) k, ih (m - j) (by omega) (k + 1)]
      have hRHS : PowerSeries.coeff n (A * (T' k * T' (k + 1) - tCanon k * tCanon (k + 1))) = 0 := by
        rw [show A * _ = ((k + 1 : ℚ) * (k + 2 : ℚ)) • (PowerSeries.X ^ 2 * (T' k * T' (k + 1) - tCanon k * tCanon (k + 1))) by
          simp only [A, Algebra.smul_def]; ring, map_smul, PowerSeries.coeff_X_pow_mul', smul_eq_mul]
        split_ifs with h2
        · rw [hprod_lt (n - 2) (by omega), mul_zero]
        · rw [mul_zero]
      have hLHS : PowerSeries.coeff n ((T' k - tCanon k) * B) = 2 * PowerSeries.coeff n (T' k - tCanon k) := by
        rw [PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x (T' k - tCanon k) * PowerSeries.coeff y B),
          Finset.sum_range_succ, Finset.sum_eq_zero]
        · have hB0 : PowerSeries.coeff 0 B = 2 := by simp [B, map_mul, map_sub]
          simp [hB0]; ring
        · intro j hj; rw [map_sub, ih j (Finset.mem_range.mp hj) k, sub_self, zero_mul]
      have hzero : PowerSeries.coeff n (T' k - tCanon k) = 0 := by
        have h2eq : 2 * PowerSeries.coeff n (T' k - tCanon k) = 0 := by rw [← hLHS, hdiff, hRHS]
        linarith
      rwa [map_sub, sub_eq_zero] at hzero
  funext k; ext n; exact hcoeff n k

end

end OMA.P_oeis_a001250

theorem OMA.solution : type_of% @OMA.S_oeis_a001250.main := by
  refine ⟨OMA.P_oeis_a001250.tCanon, fun k => ⟨OMA.P_oeis_a001250.tCanon_cc k, OMA.P_oeis_a001250.tCanon_rec k⟩,
    OMA.P_oeis_a001250.cf_unique, ?_⟩
  have h1x : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  have ht0 : OMA.P_oeis_a001250.tCanon 0 * (1 - PowerSeries.X)⁻¹ = OMA.P_oeis_a001250.sSeries 0 := by
    rw [OMA.P_oeis_a001250.tCanon, Nat.cast_zero, zero_add, one_smul, mul_comm (1 - PowerSeries.X),
      mul_assoc, PowerSeries.mul_inv_cancel _ h1x, mul_one]
  rw [ht0]; ext n
  simp only [map_sub, map_smul, PowerSeries.coeff_one, PowerSeries.coeff_mk,
    smul_eq_mul, OMA.P_oeis_a001250.sSeries, OMA.P_oeis_a001250.wSeries, add_zero]
  cases n with
  | zero => simp [OMA.P_oeis_a001250.fSeq, OMA.P_oeis_a001250.altPermCount_one]; norm_num
  | succ m =>
    have hcoeff : OMA.P_oeis_a001250.fSeq (m + 1) 0 = (OMA.P_oeis_a001250.upDownCount (m + 2) : ℚ) := by
      rw [← OMA.P_oeis_a001250.coeff_iterate_DPoly_X, ← OMA.P_oeis_a001250.upDownCount_succ_eq_coeff_one]
    rw [if_neg (Nat.succ_ne_zero m), sub_zero, hcoeff, OMA.P_oeis_a001250.altPermCount_eq_two_mul (by omega)]
    push_cast; ring
