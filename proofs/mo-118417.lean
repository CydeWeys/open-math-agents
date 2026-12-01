import OMAStatements.S_mo_118417
import Mathlib

namespace OMA.P_mo_118417

abbrev V4 := Fin 4 → ZMod 2
abbrev SL4 := Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)

def f0 (a b c : Fin 8) : Fin 8 :=
  ⟨a.1 ^^^ b.1 ^^^ c.1, by
    have ha := a.2; have hb := b.2; have hc := c.2
    have h1 : a.1 ^^^ b.1 < 8 := Nat.xor_lt_two_pow (n := 3) ha hb
    exact Nat.xor_lt_two_pow (n := 3) h1 hc⟩

lemma f0_xor_zero (x y z : Fin 8) : f0 (f0 x y 0) z 0 = f0 x y z := by
  ext; simp [f0]

lemma f0_cancel (u v w : Fin 8) : f0 (f0 u v w) w 0 = f0 u v 0 := by
  ext; simp [f0, Nat.xor_assoc]

lemma f0_assoc (u v w z : Fin 8) : f0 (f0 u v w) z w = f0 u v z := by
  revert u v w z; decide

def actF (σ : Equiv.Perm (Fin 8)) (f : Fin 8 → Fin 8 → Fin 8 → Fin 8) :
    Fin 8 → Fin 8 → Fin 8 → Fin 8 :=
  fun a b c => σ (f (σ.symm a) (σ.symm b) (σ.symm c))

lemma actF_one (f : Fin 8 → Fin 8 → Fin 8 → Fin 8) :
    actF 1 f = f := rfl

lemma actF_mul (σ τ : Equiv.Perm (Fin 8)) (f : Fin 8 → Fin 8 → Fin 8 → Fin 8) :
    actF (σ * τ) f = actF σ (actF τ f) := by
  funext a b c
  simp only [actF, Equiv.Perm.mul_apply]
  change σ (τ (f ((σ * τ)⁻¹ a) ((σ * τ)⁻¹ b) ((σ * τ)⁻¹ c))) =
    σ (τ (f (τ⁻¹ (σ⁻¹ a)) (τ⁻¹ (σ⁻¹ b)) (τ⁻¹ (σ⁻¹ c))))
  simp [mul_inv_rev]

lemma actF_eq_of_xor (τ : Equiv.Perm (Fin 8))
    (h : ∀ x y : Fin 8, τ (f0 x y 0) = f0 (τ x) (τ y) (τ 0)) :
    actF τ f0 = f0 := by
  funext a b c
  simp only [actF]
  have h1 : ∀ x y z : Fin 8, τ (f0 x y z) = f0 (τ x) (τ y) (τ z) := by
    intro x y z
    calc
      τ (f0 x y z) = τ (f0 (f0 x y 0) z 0) := by rw [f0_xor_zero]
      _ = f0 (τ (f0 x y 0)) (τ z) (τ 0) := h (f0 x y 0) z
      _ = f0 (f0 (τ x) (τ y) (τ 0)) (τ z) (τ 0) := by rw [h x y]
      _ = f0 (τ x) (τ y) (τ z) := f0_assoc _ _ _ _
  rw [h1]
  simp

def vecIdx (v : V4) : Fin 16 :=
  ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val, by
    have h0 := ZMod.val_lt (v 0)
    have h1 := ZMod.val_lt (v 1)
    have h2 := ZMod.val_lt (v 2)
    have h3 := ZMod.val_lt (v 3)
    omega⟩

def mPermArr : Fin 16 → Equiv.Perm (Fin 8) :=
  ![1, 1,
    Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 3,
    Equiv.swap 0 1 * Equiv.swap 1 4,
    Equiv.swap 0 1 * Equiv.swap 1 5,
    Equiv.swap 0 1 * Equiv.swap 1 7,
    Equiv.swap 0 1 * Equiv.swap 1 6,
    Equiv.swap 0 4 * Equiv.swap 1 2,
    Equiv.swap 0 7 * Equiv.swap 1 2,
    Equiv.swap 0 6 * Equiv.swap 1 2,
    Equiv.swap 0 5 * Equiv.swap 1 2,
    Equiv.swap 0 4 * Equiv.swap 1 3,
    Equiv.swap 0 6 * Equiv.swap 1 3,
    Equiv.swap 0 5 * Equiv.swap 1 3,
    Equiv.swap 0 7 * Equiv.swap 1 3]

def Q (v : V4) : Fin 8 → Fin 8 → Fin 8 → Fin 8 :=
  actF (mPermArr (vecIdx v)) f0

lemma Q_inj : ∀ u v : V4, u ≠ 0 → v ≠ 0 → Q u = Q v → u = v := by
  have hdec : ∀ u v : V4, u ≠ 0 → v ≠ 0 → u ≠ v →
      ∃ a b c : Fin 8, Q u a b c ≠ Q v a b c := by
    decide
  intro u v hu hv hQ
  by_contra hne
  obtain ⟨a, b, c, habc⟩ := hdec u v hu hv hne
  exact habc (congrFun (congrFun (congrFun hQ a) b) c)

def genPermVal : Fin 6 → Equiv.Perm (Fin 8) :=
  ![Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 3,
    Equiv.swap 0 1 * Equiv.swap 1 4,
    Equiv.swap 0 1 * Equiv.swap 1 5,
    Equiv.swap 0 1 * Equiv.swap 1 6,
    Equiv.swap 0 1 * Equiv.swap 1 7]

def genPerm (k : Fin 6) : alternatingGroup (Fin 8) :=
  ⟨genPermVal k, by
    fin_cases k <;> exact Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

def matOf (r0 r1 r2 r3 : V4) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of ![r0, r1, r2, r3]

def genMat : Fin 6 → Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  ![matOf ![0, 1, 1, 1] ![1, 1, 1, 0] ![0, 0, 1, 1] ![0, 0, 1, 0],
    matOf ![1, 1, 0, 1] ![1, 0, 1, 1] ![0, 0, 0, 1] ![0, 0, 1, 1],
    matOf ![0, 0, 1, 0] ![0, 0, 0, 1] ![1, 0, 1, 0] ![0, 1, 0, 1],
    matOf ![1, 1, 1, 1] ![0, 1, 0, 1] ![1, 0, 0, 1] ![0, 1, 0, 0],
    matOf ![1, 0, 1, 0] ![1, 1, 1, 1] ![1, 0, 0, 0] ![0, 1, 1, 0],
    matOf ![0, 1, 0, 1] ![1, 0, 1, 0] ![1, 0, 1, 1] ![0, 1, 1, 1]]

def genSL (k : Fin 6) : SL4 :=
  ⟨genMat k, by fin_cases k <;> decide⟩

def actIdx : Fin 6 → Fin 16 → Fin 16 :=
  ![![0, 2, 3, 1, 15, 13, 12, 14, 5, 7, 6, 4, 10, 8, 9, 11],
    ![0, 3, 1, 2, 10, 9, 11, 8, 15, 12, 14, 13, 5, 6, 4, 7],
    ![0, 4, 8, 12, 5, 1, 13, 9, 10, 14, 2, 6, 15, 11, 7, 3],
    ![0, 5, 11, 14, 1, 4, 10, 15, 7, 2, 12, 9, 6, 3, 13, 8],
    ![0, 7, 10, 13, 11, 12, 1, 6, 2, 5, 8, 15, 9, 14, 3, 4],
    ![0, 6, 9, 15, 14, 8, 7, 1, 13, 11, 4, 2, 3, 5, 10, 12]]

lemma vecIdx_mulVec_0 : ∀ v : V4, vecIdx (Matrix.mulVec (genSL 0).1 v) = actIdx 0 (vecIdx v) := by decide
lemma vecIdx_mulVec_1 : ∀ v : V4, vecIdx (Matrix.mulVec (genSL 1).1 v) = actIdx 1 (vecIdx v) := by decide
lemma vecIdx_mulVec_2 : ∀ v : V4, vecIdx (Matrix.mulVec (genSL 2).1 v) = actIdx 2 (vecIdx v) := by decide
lemma vecIdx_mulVec_3 : ∀ v : V4, vecIdx (Matrix.mulVec (genSL 3).1 v) = actIdx 3 (vecIdx v) := by decide
lemma vecIdx_mulVec_4 : ∀ v : V4, vecIdx (Matrix.mulVec (genSL 4).1 v) = actIdx 4 (vecIdx v) := by decide
lemma vecIdx_mulVec_5 : ∀ v : V4, vecIdx (Matrix.mulVec (genSL 5).1 v) = actIdx 5 (vecIdx v) := by decide

lemma gen_xor_0 : ∀ i : Fin 16, i ≠ 0 → ∀ x y : Fin 8,
    ((mPermArr (actIdx 0 i))⁻¹ * (genPermVal 0 * mPermArr i)) (f0 x y 0) =
      f0 (((mPermArr (actIdx 0 i))⁻¹ * (genPermVal 0 * mPermArr i)) x)
        (((mPermArr (actIdx 0 i))⁻¹ * (genPermVal 0 * mPermArr i)) y)
        (((mPermArr (actIdx 0 i))⁻¹ * (genPermVal 0 * mPermArr i)) 0) := by decide
lemma gen_xor_1 : ∀ i : Fin 16, i ≠ 0 → ∀ x y : Fin 8,
    ((mPermArr (actIdx 1 i))⁻¹ * (genPermVal 1 * mPermArr i)) (f0 x y 0) =
      f0 (((mPermArr (actIdx 1 i))⁻¹ * (genPermVal 1 * mPermArr i)) x)
        (((mPermArr (actIdx 1 i))⁻¹ * (genPermVal 1 * mPermArr i)) y)
        (((mPermArr (actIdx 1 i))⁻¹ * (genPermVal 1 * mPermArr i)) 0) := by decide
lemma gen_xor_2 : ∀ i : Fin 16, i ≠ 0 → ∀ x y : Fin 8,
    ((mPermArr (actIdx 2 i))⁻¹ * (genPermVal 2 * mPermArr i)) (f0 x y 0) =
      f0 (((mPermArr (actIdx 2 i))⁻¹ * (genPermVal 2 * mPermArr i)) x)
        (((mPermArr (actIdx 2 i))⁻¹ * (genPermVal 2 * mPermArr i)) y)
        (((mPermArr (actIdx 2 i))⁻¹ * (genPermVal 2 * mPermArr i)) 0) := by decide
lemma gen_xor_3 : ∀ i : Fin 16, i ≠ 0 → ∀ x y : Fin 8,
    ((mPermArr (actIdx 3 i))⁻¹ * (genPermVal 3 * mPermArr i)) (f0 x y 0) =
      f0 (((mPermArr (actIdx 3 i))⁻¹ * (genPermVal 3 * mPermArr i)) x)
        (((mPermArr (actIdx 3 i))⁻¹ * (genPermVal 3 * mPermArr i)) y)
        (((mPermArr (actIdx 3 i))⁻¹ * (genPermVal 3 * mPermArr i)) 0) := by decide
lemma gen_xor_4 : ∀ i : Fin 16, i ≠ 0 → ∀ x y : Fin 8,
    ((mPermArr (actIdx 4 i))⁻¹ * (genPermVal 4 * mPermArr i)) (f0 x y 0) =
      f0 (((mPermArr (actIdx 4 i))⁻¹ * (genPermVal 4 * mPermArr i)) x)
        (((mPermArr (actIdx 4 i))⁻¹ * (genPermVal 4 * mPermArr i)) y)
        (((mPermArr (actIdx 4 i))⁻¹ * (genPermVal 4 * mPermArr i)) 0) := by decide
lemma gen_xor_5 : ∀ i : Fin 16, i ≠ 0 → ∀ x y : Fin 8,
    ((mPermArr (actIdx 5 i))⁻¹ * (genPermVal 5 * mPermArr i)) (f0 x y 0) =
      f0 (((mPermArr (actIdx 5 i))⁻¹ * (genPermVal 5 * mPermArr i)) x)
        (((mPermArr (actIdx 5 i))⁻¹ * (genPermVal 5 * mPermArr i)) y)
        (((mPermArr (actIdx 5 i))⁻¹ * (genPermVal 5 * mPermArr i)) 0) := by decide

lemma vecIdx_ne_zero : ∀ v : V4, v ≠ 0 → vecIdx v ≠ 0 := by decide

lemma gen_equiv (k : Fin 6) (v : V4) (hv : v ≠ 0) :
    actF (genPermVal k) (Q v) = Q (Matrix.mulVec (genSL k).1 v) := by
  have hi : vecIdx v ≠ 0 := vecIdx_ne_zero v hv
  have hstab : actF ((mPermArr (actIdx k (vecIdx v)))⁻¹ * (genPermVal k * mPermArr (vecIdx v))) f0 = f0 := by
    refine actF_eq_of_xor _ ?_
    fin_cases k
    · exact gen_xor_0 (vecIdx v) hi
    · exact gen_xor_1 (vecIdx v) hi
    · exact gen_xor_2 (vecIdx v) hi
    · exact gen_xor_3 (vecIdx v) hi
    · exact gen_xor_4 (vecIdx v) hi
    · exact gen_xor_5 (vecIdx v) hi
  have hact : actF (genPermVal k) (actF (mPermArr (vecIdx v)) f0) =
      actF (mPermArr (actIdx k (vecIdx v))) f0 := by
    rw [← actF_mul]
    calc
      actF (genPermVal k * mPermArr (vecIdx v)) f0
          = actF (mPermArr (actIdx k (vecIdx v)) *
              ((mPermArr (actIdx k (vecIdx v)))⁻¹ * (genPermVal k * mPermArr (vecIdx v)))) f0 := by
            simp
      _ = actF (mPermArr (actIdx k (vecIdx v)))
            (actF ((mPermArr (actIdx k (vecIdx v)))⁻¹ * (genPermVal k * mPermArr (vecIdx v))) f0) :=
            actF_mul _ _ _
      _ = actF (mPermArr (actIdx k (vecIdx v))) f0 := by rw [hstab]
  have hidx : vecIdx (Matrix.mulVec (genSL k).1 v) = actIdx k (vecIdx v) := by
    fin_cases k
    · exact vecIdx_mulVec_0 v
    · exact vecIdx_mulVec_1 v
    · exact vecIdx_mulVec_2 v
    · exact vecIdx_mulVec_3 v
    · exact vecIdx_mulVec_4 v
    · exact vecIdx_mulVec_5 v
  simp only [Q, hidx]
  exact hact

lemma swap_0x1_eq : ∀ x : Fin 8, x ≠ 0 → x ≠ 1 →
    Equiv.swap (0 : Fin 8) x * Equiv.swap x 1 =
      (Equiv.swap 0 1 * Equiv.swap 1 x) * (Equiv.swap 0 1 * Equiv.swap 1 x) := by
  decide

lemma swap_0xy_eq : ∀ x y : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y → x ≠ 1 → y ≠ 1 →
    Equiv.swap (0 : Fin 8) x * Equiv.swap x y =
      (Equiv.swap 0 1 * Equiv.swap 1 y) *
        ((Equiv.swap 0 1 * Equiv.swap 1 x) * (Equiv.swap 0 1 * Equiv.swap 1 x)) := by
  decide

lemma swap_a0c_eq : ∀ a c : Fin 8, a ≠ c → a ≠ 0 → c ≠ 0 →
    Equiv.swap a 0 * Equiv.swap 0 c = Equiv.swap 0 c * Equiv.swap c a := by
  decide

lemma swap_ab0_eq : ∀ a b : Fin 8, a ≠ b → a ≠ 0 → b ≠ 0 →
    Equiv.swap a b * Equiv.swap b 0 = Equiv.swap 0 a * Equiv.swap a b := by
  decide

lemma swap_abc_eq : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c → a ≠ 0 → b ≠ 0 → c ≠ 0 →
    Equiv.swap a b * Equiv.swap b c =
      (Equiv.swap 0 a * Equiv.swap a b) * (Equiv.swap 0 b * Equiv.swap b c) := by
  decide

lemma cyc3_mem_closure :
    Subgroup.closure (Set.range genPerm) = ⊤ := by
  rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  intro g hg
  simp only [Set.mem_ofPred_eq] at hg
  have hmem : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c →
      ∀ h : (Equiv.swap a b * Equiv.swap b c) ∈ alternatingGroup (Fin 8),
        (⟨Equiv.swap a b * Equiv.swap b c, h⟩ : alternatingGroup (Fin 8)) ∈
          Subgroup.closure (Set.range genPerm) := by
    have h01 : ∀ x : Fin 8, x ≠ 0 → x ≠ 1 →
        ∀ hx : (Equiv.swap 0 1 * Equiv.swap 1 x) ∈ alternatingGroup (Fin 8),
          (⟨Equiv.swap 0 1 * Equiv.swap 1 x, hx⟩ : alternatingGroup (Fin 8)) ∈
            Subgroup.closure (Set.range genPerm) := by
      intro x hx0 hx1 hx
      have hk : ∃ k : Fin 6, genPerm k = ⟨Equiv.swap 0 1 * Equiv.swap 1 x, hx⟩ := by
        fin_cases x
        · exact absurd rfl hx0
        · exact absurd rfl hx1
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
      obtain ⟨k, hk⟩ := hk
      rw [← hk]
      exact Subgroup.subset_closure ⟨k, rfl⟩
    have h0xy : ∀ x y : Fin 8, x ≠ 0 → y ≠ 0 → x ≠ y →
        ∀ h : (Equiv.swap 0 x * Equiv.swap x y) ∈ alternatingGroup (Fin 8),
          (⟨Equiv.swap 0 x * Equiv.swap x y, h⟩ : alternatingGroup (Fin 8)) ∈
            Subgroup.closure (Set.range genPerm) := by
      intro x y hx0 hy0 hxy h
      by_cases hx1 : x = 1
      · subst hx1
        exact h01 y hy0 hxy.symm h
      · by_cases hy1 : y = 1
        · subst hy1
          have hx_mem := h01 x hx0 hx1 (Equiv.Perm.mem_alternatingGroup.2 (by
            rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (Ne.symm hx1)]
            norm_num))
          have hpow := Subgroup.pow_mem _ hx_mem 2
          have hswap := swap_0x1_eq x hx0 hx1
          have hsub : (⟨Equiv.swap 0 x * Equiv.swap x 1, h⟩ : alternatingGroup (Fin 8)) =
              ⟨Equiv.swap 0 1 * Equiv.swap 1 x, Equiv.Perm.mem_alternatingGroup.2 (by
                rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (Ne.symm hx1)]
                norm_num)⟩ ^ 2 := by
            apply Subtype.ext
            simpa [sq] using hswap
          rwa [hsub]
        · have hx_mem := h01 x hx0 hx1 (Equiv.Perm.mem_alternatingGroup.2 (by
            rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (Ne.symm hx1)]
            norm_num))
          have hy_mem := h01 y hy0 hy1 (Equiv.Perm.mem_alternatingGroup.2 (by
            rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (Ne.symm hy1)]
            norm_num))
          have hprod := Subgroup.mul_mem _ hy_mem (Subgroup.pow_mem _ hx_mem 2)
          have hswap := swap_0xy_eq x y hx0 hy0 hxy hx1 hy1
          have hsub : (⟨Equiv.swap 0 x * Equiv.swap x y, h⟩ : alternatingGroup (Fin 8)) =
              ⟨Equiv.swap 0 1 * Equiv.swap 1 y, Equiv.Perm.mem_alternatingGroup.2 (by
                rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (Ne.symm hy1)]
                norm_num)⟩ *
              (⟨Equiv.swap 0 1 * Equiv.swap 1 x, Equiv.Perm.mem_alternatingGroup.2 (by
                rw [map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (Ne.symm hx1)]
                norm_num)⟩ ^ 2) := by
            apply Subtype.ext
            simpa [sq] using hswap
          rwa [hsub]
    intro a b c hab hac hbc h
    by_cases ha0 : a = 0
    · subst ha0; exact h0xy b c hab.symm hac.symm hbc h
    · by_cases hb0 : b = 0
      · subst hb0
        have heq := swap_a0c_eq a c hac ha0 (Ne.symm hbc)
        have h' : (Equiv.swap 0 c * Equiv.swap c a) ∈ alternatingGroup (Fin 8) := heq ▸ h
        have hres := h0xy c a (Ne.symm hbc) ha0 hac.symm h'
        have hsub : (⟨Equiv.swap a 0 * Equiv.swap 0 c, h⟩ : alternatingGroup (Fin 8)) =
            ⟨Equiv.swap 0 c * Equiv.swap c a, h'⟩ := Subtype.ext heq
        rwa [hsub]
      · by_cases hc0 : c = 0
        · subst hc0
          have heq := swap_ab0_eq a b hab ha0 hb0
          have h' : (Equiv.swap 0 a * Equiv.swap a b) ∈ alternatingGroup (Fin 8) := heq ▸ h
          have hres := h0xy a b ha0 hb0 hab h'
          have hsub : (⟨Equiv.swap a b * Equiv.swap b 0, h⟩ : alternatingGroup (Fin 8)) =
              ⟨Equiv.swap 0 a * Equiv.swap a b, h'⟩ := Subtype.ext heq
          rwa [hsub]
        · have hab_mem := h0xy a b ha0 hb0 hab (Equiv.Perm.mem_alternatingGroup.2 (by
            rw [map_mul, Equiv.Perm.sign_swap (Ne.symm ha0), Equiv.Perm.sign_swap hab]
            norm_num))
          have hbc_mem := h0xy b c hb0 hc0 hbc (Equiv.Perm.mem_alternatingGroup.2 (by
            rw [map_mul, Equiv.Perm.sign_swap (Ne.symm hb0), Equiv.Perm.sign_swap hbc]
            norm_num))
          have hprod := Subgroup.mul_mem _ hab_mem hbc_mem
          have hswap := swap_abc_eq a b c hab hac hbc ha0 hb0 hc0
          have hsub : (⟨Equiv.swap a b * Equiv.swap b c, h⟩ : alternatingGroup (Fin 8)) =
              ⟨Equiv.swap 0 a * Equiv.swap a b, Equiv.Perm.mem_alternatingGroup.2 (by
                rw [map_mul, Equiv.Perm.sign_swap (Ne.symm ha0), Equiv.Perm.sign_swap hab]
                norm_num)⟩ *
              ⟨Equiv.swap 0 b * Equiv.swap b c, Equiv.Perm.mem_alternatingGroup.2 (by
                rw [map_mul, Equiv.Perm.sign_swap (Ne.symm hb0), Equiv.Perm.sign_swap hbc]
                norm_num)⟩ := Subtype.ext hswap
          rwa [hsub]
  have hsup := hg.card_support
  obtain ⟨a, ha⟩ : (g : Equiv.Perm (Fin 8)).support.Nonempty := by
    rw [← Finset.card_pos, hsup]; decide
  let b := (g : Equiv.Perm (Fin 8)) a
  let c := (g : Equiv.Perm (Fin 8)) b
  have hab : a ≠ b := fun h => by
    have := Equiv.Perm.mem_support.1 ha
    exact this h.symm
  have hb_mem : b ∈ (g : Equiv.Perm (Fin 8)).support := by
    rw [Equiv.Perm.mem_support]
    intro hgb
    exact hab ((g : Equiv.Perm (Fin 8)).injective hgb).symm
  have hbc : b ≠ c := fun h => by
    have := Equiv.Perm.mem_support.1 hb_mem
    exact this h.symm
  have hac : a ≠ c := by
    intro h
    have hcyc := hg.isCycle
    have hpow2 : ((g : Equiv.Perm (Fin 8)) ^ 2) a = a := by
      change (g : Equiv.Perm (Fin 8)) ((g : Equiv.Perm (Fin 8)) a) = a
      exact h.symm
    have hord := hg.orderOf
    have h2 : orderOf (g : Equiv.Perm (Fin 8)) ∣ 2 := orderOf_dvd_of_pow_eq_one (by
      refine Equiv.Perm.ext fun x => ?_
      by_cases hx : x ∈ (g : Equiv.Perm (Fin 8)).support
      · obtain ⟨i, hi⟩ := hcyc.exists_pow_eq (Equiv.Perm.mem_support.1 ha) (Equiv.Perm.mem_support.1 hx)
        change ((g : Equiv.Perm (Fin 8)) ^ 2) x = x
        rw [← hi, ← Equiv.Perm.mul_apply, ← pow_add, add_comm 2 i, pow_add, Equiv.Perm.mul_apply, hpow2]
      · have hxfix : (g : Equiv.Perm (Fin 8)) x = x := Equiv.Perm.notMem_support.1 hx
        change ((g : Equiv.Perm (Fin 8)) ^ 2) x = x
        simp [sq, hxfix])
    rw [hord] at h2
    revert h2; decide
  have hc_mem : c ∈ (g : Equiv.Perm (Fin 8)).support := by
    rw [Equiv.Perm.mem_support]
    intro hgc
    exact hbc ((g : Equiv.Perm (Fin 8)).injective hgc).symm
  have hsupp_eq : (g : Equiv.Perm (Fin 8)).support = {a, b, c} := by
    have hcard3 : ({a, b, c} : Finset (Fin 8)).card = 3 := by
      rw [Finset.card_insert_of_notMem (fun hm => by
          rcases Finset.mem_insert.1 hm with h | h
          · exact hab h
          · exact hac (Finset.mem_singleton.1 h)),
        Finset.card_insert_of_notMem (fun hm => hbc (Finset.mem_singleton.1 hm)),
        Finset.card_singleton]
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hsup, hcard3])).symm
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ha
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb_mem
      · rw [Finset.mem_singleton.1 hx]
        exact hc_mem
  have hca : (g : Equiv.Perm (Fin 8)) c = a := by
    have hcin : (g : Equiv.Perm (Fin 8)) c ∈ (g : Equiv.Perm (Fin 8)).support := by
      rw [Equiv.Perm.mem_support]
      intro hgc
      exact (Equiv.Perm.mem_support.1 hc_mem) ((g : Equiv.Perm (Fin 8)).injective hgc)
    rw [hsupp_eq] at hcin
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcin
    rcases hcin with h1 | h1 | h1
    · exact h1
    · exfalso; exact hac ((g : Equiv.Perm (Fin 8)).injective h1).symm
    · exfalso; exact (Equiv.Perm.mem_support.1 hc_mem) h1
  have hgeq : (g : Equiv.Perm (Fin 8)) = Equiv.swap a b * Equiv.swap b c := by
    refine Equiv.Perm.ext fun x => ?_
    by_cases hxa : x = a
    · subst hxa
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
    · by_cases hxb : x = b
      · subst hxb
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      · by_cases hxc : x = c
        · subst hxc
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
          exact hca
        · have hxnot : x ∉ (g : Equiv.Perm (Fin 8)).support := by
            rw [hsupp_eq]; simp [hxa, hxb, hxc]
          rw [Equiv.Perm.notMem_support.1 hxnot]
          simp [Equiv.swap_apply_of_ne_of_ne, hxa, hxb, hxc]
  have h' : (Equiv.swap a b * Equiv.swap b c) ∈ alternatingGroup (Fin 8) := hgeq ▸ g.2
  have hmem' := hmem a b c hab hac hbc h'
  have hsub : (⟨Equiv.swap a b * Equiv.swap b c, h'⟩ : alternatingGroup (Fin 8)) = g :=
    Subtype.ext hgeq.symm
  rwa [hsub] at hmem'

end OMA.P_mo_118417

open OMA.P_mo_118417

theorem OMA.solution : type_of% @OMA.S_mo_118417.main := by
  let P : alternatingGroup (Fin 8) → SL4 → Prop := fun σ M =>
    ∀ v : V4, v ≠ 0 → actF (σ : Equiv.Perm (Fin 8)) (Q v) = Q (Matrix.mulVec M.1 v)
  have hmulVec_ne_zero : ∀ (M : SL4) (v : V4), v ≠ 0 → Matrix.mulVec M.1 v ≠ 0 := by
    intro M v hv h0
    have hinv : Matrix.mulVec M⁻¹.1 (Matrix.mulVec M.1 v) = v := by
      rw [Matrix.mulVec_mulVec]
      have h1 : M⁻¹.1 * M.1 = 1 := by
        change M.1.adjugate * M.1 = 1
        rw [Matrix.adjugate_mul, M.2, one_smul]
      rw [h1, Matrix.one_mulVec]
    rw [h0, Matrix.mulVec_zero] at hinv
    exact hv hinv.symm
  let S : Subgroup (alternatingGroup (Fin 8)) :=
    { carrier := {σ | ∃ M : SL4, P σ M}
      one_mem' := ⟨1, fun v _ => by simp [actF_one]⟩
      mul_mem' := by
        rintro σ τ ⟨M, hM⟩ ⟨N, hN⟩
        refine ⟨M * N, fun v hv => ?_⟩
        simp only [Subgroup.coe_mul, actF_mul, hN v hv]
        rw [hM (Matrix.mulVec N.1 v) (hmulVec_ne_zero N v hv)]
        simp [Matrix.mulVec_mulVec]
      inv_mem' := by
        rintro σ ⟨M, hM⟩
        refine ⟨M⁻¹, fun v hv => ?_⟩
        have h1 : actF (σ : Equiv.Perm (Fin 8)) (Q (Matrix.mulVec M⁻¹.1 v)) = Q v := by
          rw [hM (Matrix.mulVec M⁻¹.1 v) (hmulVec_ne_zero M⁻¹ v hv), Matrix.mulVec_mulVec]
          have hMM : M.1 * M⁻¹.1 = 1 := by
            change M.1 * M.1.adjugate = 1
            rw [Matrix.mul_adjugate, M.2, one_smul]
          rw [hMM, Matrix.one_mulVec]
        rw [← h1, ← actF_mul]
        simp [actF_one] }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← cyc3_mem_closure, Subgroup.closure_le]
    rintro σ ⟨k, rfl⟩
    exact ⟨genSL k, fun v hv => gen_equiv k v hv⟩
  have hex : ∀ σ : alternatingGroup (Fin 8), ∃! M : SL4, P σ M := by
    intro σ
    have hmem : σ ∈ S := hS_top ▸ Subgroup.mem_top σ
    obtain ⟨M, hM⟩ := hmem
    refine ⟨M, hM, fun N hN => ?_⟩
    apply Subtype.ext
    ext i j
    have hv : (Pi.single j (1 : ZMod 2) : V4) ≠ 0 := by
      intro h0
      have := congrFun h0 j
      simp at this
    have hQ : Q (Matrix.mulVec M.1 (Pi.single j 1)) = Q (Matrix.mulVec N.1 (Pi.single j 1)) := by
      rw [← hM _ hv, ← hN _ hv]
    have heq := Q_inj _ _ (hmulVec_ne_zero M _ hv) (hmulVec_ne_zero N _ hv) hQ
    have hij := congrFun heq i
    simpa [Matrix.mulVec_single] using hij.symm
  let φ : alternatingGroup (Fin 8) →* SL4 :=
    { toFun := fun σ => (hex σ).choose
      map_one' := ((hex 1).choose_spec.2 1 fun v _ => by simp [actF_one]).symm
      map_mul' := fun σ τ => by
        refine ((hex (σ * τ)).choose_spec.2 ((hex σ).choose * (hex τ).choose) fun v hv => ?_).symm
        have hσ := (hex σ).choose_spec.1
        have hτ := (hex τ).choose_spec.1
        simp only [Subgroup.coe_mul, actF_mul, hτ v hv]
        rw [hσ _ (hmulVec_ne_zero _ v hv)]
        simp [Matrix.mulVec_mulVec] }
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    have hsimp : IsSimpleGroup (alternatingGroup (Fin 8)) :=
      alternatingGroup.isSimpleGroup (by simp)
    refine (hsimp.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right ?_
    intro htop
    have h0 : genPerm 0 ∈ φ.ker := htop ▸ Subgroup.mem_top _
    rw [MonoidHom.mem_ker] at h0
    have hgen : φ (genPerm 0) = genSL 0 :=
      ((hex (genPerm 0)).choose_spec.2 (genSL 0) fun v hv => gen_equiv 0 v hv).symm
    rw [hgen] at h0
    have h00 := congrArg (fun M : SL4 => M.1 0 0) h0
    revert h00; decide
  have hcard_alt : Nat.card (alternatingGroup (Fin 8)) = 20160 := by
    have h1 := Subgroup.card_mul_index (alternatingGroup (Fin 8))
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at h1
    have hfact : Nat.factorial 8 = 40320 := by decide
    rw [hfact] at h1
    omega
  have hcard_SL : Nat.card SL4 = 20160 := by
    have hbij : Function.Bijective (Matrix.SpecialLinearGroup.toGL (n := Fin 4) (R := ZMod 2)) := by
      refine ⟨fun x y hxy => Subtype.ext (congrArg (fun g : GL (Fin 4) (ZMod 2) => g.1) hxy), fun g => ?_⟩
      have hdet : g.1.det = 1 := by
        change (g.det : ZMod 2) = 1
        rw [Subsingleton.elim g.det 1]
        rfl
      exact ⟨⟨g.1, hdet⟩, by ext; rfl⟩
    rw [Nat.card_congr (Equiv.ofBijective _ hbij), Matrix.card_GL_field]
    decide
  have hφ_bij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hφ_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_alt, hcard_SL]
  let e : alternatingGroup (Fin 8) ≃* SL4 := MulEquiv.ofBijective φ hφ_bij
  let H0 : Subgroup (alternatingGroup (Fin 8)) := MulAction.stabilizer (alternatingGroup (Fin 8)) (0 : Fin 8)
  refine ⟨H0.map e.toMonoidHom, ?_⟩
  have hH0_idx : H0.index = 8 := by
    rw [Subgroup.index_eq_card, ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (alternatingGroup (Fin 8)) (0 : Fin 8))]
    have horb : MulAction.orbit (alternatingGroup (Fin 8)) (0 : Fin 8) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro i
      by_cases hi0 : i = 0
      · subst hi0; exact ⟨1, rfl⟩
      · by_cases hi1 : i = 1
        · subst hi1; exact ⟨genPerm 0, by decide⟩
        · let σ : alternatingGroup (Fin 8) :=
            ⟨Equiv.swap 0 i * Equiv.swap i 1, Equiv.Perm.mem_alternatingGroup.2 (by
              rw [map_mul, Equiv.Perm.sign_swap (Ne.symm hi0), Equiv.Perm.sign_swap hi1]
              norm_num)⟩
          refine ⟨σ, ?_⟩
          change (Equiv.swap (0 : Fin 8) i * Equiv.swap i 1) 0 = i
          simp [Equiv.swap_apply_of_ne_of_ne, Ne.symm hi0]
    rw [horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  have hmap_idx : (H0.map e.toMonoidHom).index = H0.index := by
    rw [Subgroup.index_eq_card, Subgroup.index_eq_card]
    refine Nat.card_congr ?_
    exact
      { toFun := Quotient.map' e.symm (fun a b hab => by
          rw [QuotientGroup.leftRel_apply] at hab ⊢
          change (e.symm a)⁻¹ * e.symm b ∈ H0
          rw [← map_inv, ← map_mul]
          obtain ⟨h, hh, heq⟩ := hab
          rw [← heq]
          simpa using hh)
        invFun := Quotient.map' e (fun a b hab => by
          rw [QuotientGroup.leftRel_apply] at hab ⊢
          exact ⟨a⁻¹ * b, hab, by simp⟩)
        left_inv := fun q => Quotient.inductionOn' q fun x => by
          change Quotient.mk'' (e (e.symm x)) = Quotient.mk'' x
          simp only [MulEquiv.apply_symm_apply]
        right_inv := fun q => Quotient.inductionOn' q fun x => by
          change Quotient.mk'' (e.symm (e x)) = Quotient.mk'' x
          simp only [MulEquiv.symm_apply_apply] }
  rw [hmap_idx, hH0_idx]
