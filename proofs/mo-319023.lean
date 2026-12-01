import OMAStatements.S_mo_319023

open scoped WithZero

namespace OMA.Mo319023

lemma le_exp_neg_one_iff (x : ℤᵐ⁰) : x ≤ WithZero.exp (-1 : ℤ) ↔ x < 1 := by
  cases x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    change WithZero.coe a ≤ WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)) ↔
      WithZero.coe a < (WithZero.coe (Multiplicative.ofAdd (0 : ℤ)) : ℤᵐ⁰)
    rw [WithZero.coe_le_coe, WithZero.coe_lt_coe]
    change (Multiplicative.toAdd a : ℤ) ≤ -1 ↔ (Multiplicative.toAdd a : ℤ) < 0
    omega

lemma mem_depthBall_one_iff {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    (b x : OMA.S_mo_319023.Integers K) :
    x ∈ OMA.S_mo_319023.depthBall 1 b ↔ (Valued.v : Valuation K ℤᵐ⁰) ((b : K) - (x : K)) < 1 := by
  simp only [OMA.S_mo_319023.depthBall, Set.mem_ofPred_eq, Nat.cast_one, le_exp_neg_one_iff]

lemma depthBall_one_symm {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    {b x : OMA.S_mo_319023.Integers K} (h : x ∈ OMA.S_mo_319023.depthBall 1 b) :
    b ∈ OMA.S_mo_319023.depthBall 1 x := by
  rw [mem_depthBall_one_iff] at h ⊢
  rwa [Valuation.map_sub_swap]

lemma depthBall_one_trans {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    {a b c : OMA.S_mo_319023.Integers K}
    (hab : a ∈ OMA.S_mo_319023.depthBall 1 b)
    (hbc : b ∈ OMA.S_mo_319023.depthBall 1 c) :
    a ∈ OMA.S_mo_319023.depthBall 1 c := by
  rw [mem_depthBall_one_iff] at hab hbc ⊢
  have hsub : (c : K) - (a : K) = ((c : K) - (b : K)) + ((b : K) - (a : K)) := by abel
  rw [hsub]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt hbc hab)

lemma depthBall_one_self {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    (b : OMA.S_mo_319023.Integers K) :
    b ∈ OMA.S_mo_319023.depthBall 1 b := by
  rw [mem_depthBall_one_iff, sub_self, map_zero]
  exact zero_lt_one

lemma isOpen_depthBall_one {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    (b : OMA.S_mo_319023.Integers K) :
    IsOpen (OMA.S_mo_319023.depthBall 1 b) := by
  have hopenK : IsOpen {y : K | (Valued.v : Valuation K ℤᵐ⁰) y < 1} := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    rw [Valued.mem_nhds]
    refine ⟨1, fun z hz => ?_⟩
    simp only [Set.mem_ofPred_eq] at hy hz ⊢
    have hz' : (Valued.v : Valuation K ℤᵐ⁰) (z - y) < 1 := by simpa using hz
    have hsum : z = (z - y) + y := by abel
    rw [hsum]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hz' hy)
  have heq : OMA.S_mo_319023.depthBall 1 b =
      (fun x : OMA.S_mo_319023.Integers K => (b : K) - (x : K)) ⁻¹'
        {y : K | (Valued.v : Valuation K ℤᵐ⁰) y < 1} := by
    ext x
    exact mem_depthBall_one_iff b x
  rw [heq]
  exact hopenK.preimage (continuous_const.sub continuous_subtype_val)

noncomputable def prune {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰] :
    List (OMA.S_mo_319023.Integers K) → Finset (OMA.S_mo_319023.Integers K)
  | [] => ∅
  | x :: xs => by
    classical
    exact let t := prune xs
      if ∃ y ∈ t, x ∈ OMA.S_mo_319023.depthBall 1 y then t else insert x t

lemma mem_prune_mem {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰] :
    ∀ (l : List (OMA.S_mo_319023.Integers K)) (b : OMA.S_mo_319023.Integers K),
      b ∈ prune l → b ∈ l
  | [], _, hb => by simp [prune] at hb
  | x :: xs, b, hb => by
    classical
    dsimp [prune] at hb
    split_ifs at hb with h
    · exact List.mem_cons_of_mem _ (mem_prune_mem xs b hb)
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_prune_mem xs b hb')

lemma prune_covers {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰] :
    ∀ (l : List (OMA.S_mo_319023.Integers K)) (x : OMA.S_mo_319023.Integers K),
      x ∈ l → ∃ b ∈ prune l, x ∈ OMA.S_mo_319023.depthBall 1 b
  | [], _, hx => by simp at hx
  | a :: xs, x, hx => by
    classical
    dsimp [prune]
    rcases List.mem_cons.mp hx with rfl | hx'
    · split_ifs with h
      · exact h
      · exact ⟨x, Finset.mem_insert_self _ _, depthBall_one_self x⟩
    · obtain ⟨b, hb, hxb⟩ := prune_covers xs x hx'
      split_ifs with h
      · exact ⟨b, hb, hxb⟩
      · exact ⟨b, Finset.mem_insert_of_mem hb, hxb⟩

lemma prune_disjoint {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰] :
    ∀ (l : List (OMA.S_mo_319023.Integers K)) (b c : OMA.S_mo_319023.Integers K),
      b ∈ prune l → c ∈ prune l → b ≠ c →
        b ∉ OMA.S_mo_319023.depthBall 1 c
  | [], _, _, hb, _, _ => by simp [prune] at hb
  | a :: xs, b, c, hb, hc, hne => by
    classical
    dsimp [prune] at hb hc
    split_ifs at hb hc with h
    · exact prune_disjoint xs b c hb hc hne
    · rcases Finset.mem_insert.mp hb with rfl | hb' <;>
        rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact (hne rfl).elim
      · intro hmem
        exact h ⟨c, hc', hmem⟩
      · intro hmem
        exact h ⟨b, hb', depthBall_one_symm hmem⟩
      · exact prune_disjoint xs b c hb' hc' hne

def ballRingCon (K : Type*) [DivisionRing K] [Valued K ℤᵐ⁰] :
    RingCon (OMA.S_mo_319023.Integers K) where
  r x y := (Valued.v : Valuation K ℤᵐ⁰) ((x : K) - (y : K)) < 1
  iseqv :=
    { refl := fun x => by simp
      symm := fun {x y} h => by rwa [Valuation.map_sub_swap]
      trans := fun {x y z} hxy hyz => by
        have hsub : (x : K) - (z : K) = ((x : K) - (y : K)) + ((y : K) - (z : K)) := by abel
        rw [hsub]
        exact (Valuation.map_add _ _ _).trans_lt (max_lt hxy hyz) }
  add' := fun {a₁ a₂ b₁ b₂} h₁ h₂ => by
    have hsub : ((a₁ + b₁ : OMA.S_mo_319023.Integers K) : K) -
        ((a₂ + b₂ : OMA.S_mo_319023.Integers K) : K) =
        ((a₁ : K) - (a₂ : K)) + ((b₁ : K) - (b₂ : K)) := by
      push_cast; abel
    rw [hsub]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt h₁ h₂)
  mul' := fun {a₁ a₂ b₁ b₂} h₁ h₂ => by
    have hsub : ((a₁ * b₁ : OMA.S_mo_319023.Integers K) : K) -
        ((a₂ * b₂ : OMA.S_mo_319023.Integers K) : K) =
        ((a₁ : K) - (a₂ : K)) * (b₁ : K) + (a₂ : K) * ((b₁ : K) - (b₂ : K)) := by
      push_cast; noncomm_ring
    rw [hsub]
    have hb₁ : (Valued.v : Valuation K ℤᵐ⁰) (b₁ : K) ≤ 1 := b₁.2
    have ha₂ : (Valued.v : Valuation K ℤᵐ⁰) (a₂ : K) ≤ 1 := a₂.2
    have hm₁ : (Valued.v : Valuation K ℤᵐ⁰) (((a₁ : K) - (a₂ : K)) * (b₁ : K)) < 1 := by
      rw [map_mul]
      calc (Valued.v : Valuation K ℤᵐ⁰) ((a₁ : K) - (a₂ : K)) *
            (Valued.v : Valuation K ℤᵐ⁰) (b₁ : K)
          ≤ (Valued.v : Valuation K ℤᵐ⁰) ((a₁ : K) - (a₂ : K)) * 1 :=
              mul_le_mul_of_nonneg_left hb₁ zero_le
        _ < 1 := by simpa using h₁
    have hm₂ : (Valued.v : Valuation K ℤᵐ⁰) ((a₂ : K) * ((b₁ : K) - (b₂ : K))) < 1 := by
      rw [map_mul]
      calc (Valued.v : Valuation K ℤᵐ⁰) (a₂ : K) *
            (Valued.v : Valuation K ℤᵐ⁰) ((b₁ : K) - (b₂ : K))
          ≤ 1 * (Valued.v : Valuation K ℤᵐ⁰) ((b₁ : K) - (b₂ : K)) :=
              mul_le_mul_of_nonneg_right ha₂ zero_le
        _ < 1 := by simpa using h₂
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hm₁ hm₂)

lemma residue_nontrivial (K : Type*) [DivisionRing K] [Valued K ℤᵐ⁰] :
    Nontrivial (ballRingCon K).Quotient := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  change (ballRingCon K).toQuotient 0 = (ballRingCon K).toQuotient 1 at h
  rw [RingCon.eq] at h
  have h1 : (Valued.v : Valuation K ℤᵐ⁰) ((0 : K) - 1) = 1 := by
    rw [zero_sub, Valuation.map_neg, map_one]
  change (Valued.v : Valuation K ℤᵐ⁰) ((0 : K) - 1) < 1 at h
  rw [h1] at h
  exact lt_irrefl 1 h

noncomputable def residueInv {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    (x : (ballRingCon K).Quotient) : (ballRingCon K).Quotient := by
  classical
  exact if h : x = 0 then 0
  else
    let r : OMA.S_mo_319023.Integers K := Quotient.out x
    have hr_not_lt : ¬ (Valued.v : Valuation K ℤᵐ⁰) (r : K) < 1 := by
      intro hlt
      apply h
      change x = (ballRingCon K).toQuotient 0
      rw [← Quotient.out_eq x]
      apply Quotient.sound
      change (Valued.v : Valuation K ℤᵐ⁰) ((r : K) - 0) < 1
      simpa using hlt
    have hr_eq : (Valued.v : Valuation K ℤᵐ⁰) (r : K) = 1 :=
      le_antisymm r.2 (not_lt.mp hr_not_lt)
    have hr_ne : (r : K) ≠ 0 := by
      intro hr0
      rw [hr0, map_zero] at hr_eq
      exact zero_ne_one hr_eq
    have hr_inv_mem : (r : K)⁻¹ ∈ OMA.S_mo_319023.Integers K := by
      change (Valued.v : Valuation K ℤᵐ⁰) ((r : K)⁻¹) ≤ 1
      rw [map_inv₀, hr_eq, inv_one]
    (ballRingCon K).toQuotient ⟨(r : K)⁻¹, hr_inv_mem⟩

noncomputable def residueDivisionRing (K : Type*) [DivisionRing K] [Valued K ℤᵐ⁰] :
    DivisionRing (ballRingCon K).Quotient :=
  letI := residue_nontrivial K
  letI : Inv (ballRingCon K).Quotient := ⟨residueInv⟩
  letI : Div (ballRingCon K).Quotient := ⟨fun a b => a * b⁻¹⟩
  letI : ZPow (ballRingCon K).Quotient := ⟨zpowRec⟩
  letI : NNRatCast (ballRingCon K).Quotient := ⟨NNRat.castRec⟩
  letI : RatCast (ballRingCon K).Quotient := ⟨Rat.castRec⟩
  { (inferInstance : Ring (ballRingCon K).Quotient) with
    inv := residueInv
    exists_pair_ne := ⟨0, 1, zero_ne_one⟩
    inv_zero := by simp [residueInv]
    mul_inv_cancel := fun x hx => by
      dsimp only [residueInv]
      rw [dif_neg hx]
      set r : OMA.S_mo_319023.Integers K := Quotient.out x
      have hr_not_lt : ¬ (Valued.v : Valuation K ℤᵐ⁰) (r : K) < 1 := by
        intro hlt
        apply hx
        change x = (ballRingCon K).toQuotient 0
        rw [← Quotient.out_eq x]
        apply Quotient.sound
        change (Valued.v : Valuation K ℤᵐ⁰) ((r : K) - 0) < 1
        simpa using hlt
      have hr_eq : (Valued.v : Valuation K ℤᵐ⁰) (r : K) = 1 :=
        le_antisymm r.2 (not_lt.mp hr_not_lt)
      have hr_ne : (r : K) ≠ 0 := by
        intro hr0
        rw [hr0, map_zero] at hr_eq
        exact zero_ne_one hr_eq
      have hr_inv_mem : (r : K)⁻¹ ∈ OMA.S_mo_319023.Integers K := by
        change (Valued.v : Valuation K ℤᵐ⁰) ((r : K)⁻¹) ≤ 1
        rw [map_inv₀, hr_eq, inv_one]
      have hx_eq : x = (ballRingCon K).mk' r := (Quotient.out_eq x).symm
      change x * (ballRingCon K).mk' ⟨(r : K)⁻¹, hr_inv_mem⟩ = (ballRingCon K).mk' 1
      rw [hx_eq, ← map_mul]
      congr 1
      ext
      simp [mul_inv_cancel₀ hr_ne]
    nnqsmul := fun q x => (q : (ballRingCon K).Quotient) * x
    qsmul := fun q x => (q : (ballRingCon K).Quotient) * x }

lemma finite_conj_invariant_subset_center {D : Type*} [DivisionRing D]
    (S : Set D) (hS_fin : S.Finite)
    (hS : ∀ b ∈ S, ∀ u : D, u ≠ 0 → u * b * u⁻¹ ∈ S) :
    ∀ b ∈ S, ∀ y : D, b * y = y * b := by
  intro b hb y
  by_contra hne
  let C : Set D := {c : D | c * b = b * c}
  have hC_sub : ∀ {a₁ a₂}, a₁ ∈ C → a₂ ∈ C → a₁ - a₂ ∈ C := by
    intro a₁ a₂ ha₁ ha₂
    change (a₁ - a₂) * b = b * (a₁ - a₂)
    rw [sub_mul, mul_sub, ha₁, ha₂]
  have hC_mul : ∀ {a₁ a₂}, a₁ ∈ C → a₂ ∈ C → a₁ * a₂ ∈ C := by
    intro a₁ a₂ ha₁ ha₂
    change a₁ * a₂ * b = b * (a₁ * a₂)
    rw [mul_assoc, ha₂, ← mul_assoc, ha₁, mul_assoc]
  have hC_inv : ∀ {a}, a ∈ C → a⁻¹ ∈ C := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0; simp [C]
    · change a⁻¹ * b = b * a⁻¹
      calc a⁻¹ * b = a⁻¹ * (b * (a * a⁻¹)) := by rw [mul_inv_cancel₀ ha0, mul_one]
        _ = a⁻¹ * (b * a * a⁻¹) := by rw [mul_assoc b a a⁻¹]
        _ = a⁻¹ * (a * b * a⁻¹) := by rw [ha]
        _ = (a⁻¹ * a) * b * a⁻¹ := by simp only [mul_assoc]
        _ = b * a⁻¹ := by rw [inv_mul_cancel₀ ha0, one_mul]
  have hC_one : (1 : D) ∈ C := by simp [C]
  have : Finite S := hS_fin.to_subtype
  by_cases hC_fin : C.Finite
  · classical
    have : Finite C := hC_fin.to_subtype
    let rep : D → Dˣ := fun s =>
      if hs : ∃ u : Dˣ, (u : D) * b * (u⁻¹ : D) = s then hs.choose else 1
    let ψ : Dˣ → S × C := fun u =>
      ⟨⟨(u : D) * b * (u⁻¹ : D), hS b hb u u.ne_zero⟩,
       ⟨((rep ((u : D) * b * (u⁻¹ : D)))⁻¹ * u : D), by
        have hs : ∃ v : Dˣ, (v : D) * b * (v⁻¹ : D) = (u : D) * b * (u⁻¹ : D) := ⟨u, rfl⟩
        have hrep : (rep ((u : D) * b * (u⁻¹ : D)) : D) * b *
            ((rep ((u : D) * b * (u⁻¹ : D)))⁻¹ : D) = (u : D) * b * (u⁻¹ : D) := by
          simp only [rep, dif_pos hs]
          exact hs.choose_spec
        set r := rep ((u : D) * b * (u⁻¹ : D))
        change ((r⁻¹ * u : Dˣ) : D) * b = b * ((r⁻¹ * u : Dˣ) : D)
        calc ((r⁻¹ * u : Dˣ) : D) * b
            = (r⁻¹ : D) * ((u : D) * b * (u⁻¹ : D)) * (u : D) := by
                simp [mul_assoc]
          _ = (r⁻¹ : D) * ((r : D) * b * (r⁻¹ : D)) * (u : D) := by rw [hrep]
          _ = b * (r⁻¹ : D) * (u : D) := by
                simp [mul_assoc]
          _ = b * ((r⁻¹ * u : Dˣ) : D) := by simp [mul_assoc]⟩⟩
    have hψ_inj : Function.Injective ψ := by
      intro u₁ u₂ heq
      have h1 : ((u₁ : D) * b * (u₁⁻¹ : D)) = ((u₂ : D) * b * (u₂⁻¹ : D)) := by
        simpa [ψ] using congrArg (fun p => (p.1 : D)) heq
      have h2 : (((rep ((u₁ : D) * b * (u₁⁻¹ : D)))⁻¹ * u₁ : Dˣ) : D) =
          (((rep ((u₂ : D) * b * (u₂⁻¹ : D)))⁻¹ * u₂ : Dˣ) : D) := by
        simpa [ψ] using congrArg (fun p => (p.2 : D)) heq
      rw [h1] at h2
      have h2' : (rep ((u₂ : D) * b * (u₂⁻¹ : D)))⁻¹ * u₁ =
          (rep ((u₂ : D) * b * (u₂⁻¹ : D)))⁻¹ * u₂ := Units.ext (by simpa using h2)
      exact mul_left_cancel h2'
    have : Finite Dˣ := Finite.of_injective ψ hψ_inj
    let surj : Option Dˣ → D := fun o => match o with | none => 0 | some u => (u : D)
    have hsurj : Function.Surjective surj := by
      intro x
      by_cases hx0 : x = 0
      · exact ⟨none, hx0.symm⟩
      · exact ⟨some (Units.mk0 x hx0), rfl⟩
    have : Finite D := Finite.of_surjective surj hsurj
    exact hne (mul_comm b y)
  · have : Infinite C := Set.infinite_coe_iff.mpr hC_fin
    have hcy_ne : ∀ c : C, (c : D) + y ≠ 0 := by
      intro c hc0
      have hy_eq : y = -(c : D) := eq_neg_of_add_eq_zero_right hc0
      have hyC : y ∈ C := by
        rw [hy_eq]
        simpa using hC_sub (show (0 : D) ∈ C by simp [C]) c.2
      exact hne hyC.symm
    let f : C → S := fun c =>
      ⟨((c : D) + y) * b * ((c : D) + y)⁻¹, hS b hb ((c : D) + y) (hcy_ne c)⟩
    obtain ⟨c₁, c₂, hcne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have heq : ((c₁ : D) + y) * b * ((c₁ : D) + y)⁻¹ =
        ((c₂ : D) + y) * b * ((c₂ : D) + y)⁻¹ := by
      simpa [f] using congrArg Subtype.val hfeq
    let w : D := ((c₁ : D) + y)⁻¹ * ((c₂ : D) + y)
    have hwC : w ∈ C := by
      change w * b = b * w
      calc w * b = ((c₁ : D) + y)⁻¹ * (((c₂ : D) + y) * b * ((c₂ : D) + y)⁻¹) * ((c₂ : D) + y) := by
              simp only [w, mul_assoc]
              rw [inv_mul_cancel₀ (hcy_ne c₂), mul_one]
        _ = ((c₁ : D) + y)⁻¹ * (((c₁ : D) + y) * b * ((c₁ : D) + y)⁻¹) * ((c₂ : D) + y) := by
              rw [heq]
        _ = b * w := by
              simp only [w, mul_assoc]
              rw [← mul_assoc ((c₁ : D) + y)⁻¹ ((c₁ : D) + y), inv_mul_cancel₀ (hcy_ne c₁), one_mul]
    have hw_split : ((c₁ : D) + y)⁻¹ * ((c₂ : D) - (c₁ : D)) = w - 1 := by
      have hdiff : (c₂ : D) + y = ((c₁ : D) + y) + ((c₂ : D) - (c₁ : D)) := by abel
      dsimp only [w]
      rw [hdiff, mul_add, inv_mul_cancel₀ (hcy_ne c₁)]
      abel
    have hc21_ne : (c₂ : D) - (c₁ : D) ≠ 0 :=
      sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hcne.symm)
    have hinv_c1y : ((c₁ : D) + y)⁻¹ ∈ C := by
      rw [← mul_one ((c₁ : D) + y)⁻¹, ← mul_inv_cancel₀ hc21_ne, ← mul_assoc, hw_split]
      exact hC_mul (hC_sub hwC hC_one) (hC_inv (hC_sub c₂.2 c₁.2))
    have hc1y : (c₁ : D) + y ∈ C := by simpa using hC_inv hinv_c1y
    have hyC : y ∈ C := by
      have hy_eq : y = ((c₁ : D) + y) - (c₁ : D) := by abel
      rw [hy_eq]
      exact hC_sub hc1y c₁.2
    exact hne hyC.symm

lemma residue_conj_invariant_ball {K : Type*} [DivisionRing K] [Valued K ℤᵐ⁰]
    (F : Set (OMA.S_mo_319023.Integers K))
    (hF_inv : ∀ x ∈ F, ∀ u : (OMA.S_mo_319023.Integers K)ˣ,
      OMA.S_mo_319023.unitConjugate u x ∈ F)
    (centers : Finset (OMA.S_mo_319023.Integers K))
    (hcenters_F : ∀ b ∈ centers, b ∈ F)
    (hcenters_cov : ∀ x ∈ F, ∃ b ∈ centers, x ∈ OMA.S_mo_319023.depthBall 1 b) :
    ∀ b ∈ centers, ∀ (u : (OMA.S_mo_319023.Integers K)ˣ) (x : OMA.S_mo_319023.Integers K),
      x ∈ OMA.S_mo_319023.depthBall 1 b →
        OMA.S_mo_319023.unitConjugate u x ∈ OMA.S_mo_319023.depthBall 1 b := by
  let q : OMA.S_mo_319023.Integers K →+* (ballRingCon K).Quotient := (ballRingCon K).mk'
  let S : Set (ballRingCon K).Quotient := q '' (centers : Set (OMA.S_mo_319023.Integers K))
  have hS_fin : S.Finite := centers.finite_toSet.image q
  have hS_inv : ∀ d ∈ S, ∀ v : (ballRingCon K).Quotient, v ≠ 0 →
      @HMul.hMul _ _ _ (@instHMul _ (residueDivisionRing K).toMul)
        (@HMul.hMul _ _ _ (@instHMul _ (residueDivisionRing K).toMul) v d)
        ((residueDivisionRing K).inv v) ∈ S := by
    intro d hd v hv0
    rcases hd with ⟨b, hb, rfl⟩
    let u₀ : OMA.S_mo_319023.Integers K := Quotient.out v
    have hu₀_not_lt : ¬ (Valued.v : Valuation K ℤᵐ⁰) (u₀ : K) < 1 := by
      intro hlt
      apply hv0
      change v = q 0
      rw [← Quotient.out_eq v]
      apply Quotient.sound
      change (Valued.v : Valuation K ℤᵐ⁰) ((u₀ : K) - 0) < 1
      simpa using hlt
    have hu₀_eq : (Valued.v : Valuation K ℤᵐ⁰) (u₀ : K) = 1 :=
      le_antisymm u₀.2 (not_lt.mp hu₀_not_lt)
    have hu₀_neK : (u₀ : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hu₀_eq; exact zero_ne_one hu₀_eq
    have hu₀_inv_mem : (u₀ : K)⁻¹ ∈ OMA.S_mo_319023.Integers K := by
      change (Valued.v : Valuation K ℤᵐ⁰) ((u₀ : K)⁻¹) ≤ 1
      rw [map_inv₀, hu₀_eq, inv_one]
    let u : (OMA.S_mo_319023.Integers K)ˣ :=
      ⟨u₀, ⟨(u₀ : K)⁻¹, hu₀_inv_mem⟩,
        Subtype.ext (mul_inv_cancel₀ hu₀_neK),
        Subtype.ext (inv_mul_cancel₀ hu₀_neK)⟩
    have hqu : q (u : OMA.S_mo_319023.Integers K) = v := Quotient.out_eq v
    have hqu_inv : q (u⁻¹ : (OMA.S_mo_319023.Integers K)ˣ) = (residueDivisionRing K).inv v := by
      change q ⟨(u₀ : K)⁻¹, hu₀_inv_mem⟩ = residueInv v
      dsimp only [residueInv]
      rw [dif_neg hv0]
      rfl
    have hconj_q : v * q b * (residueDivisionRing K).inv v =
        q (OMA.S_mo_319023.unitConjugate u b) := by
      simp only [OMA.S_mo_319023.unitConjugate, map_mul, hqu, hqu_inv]
    change v * q b * (residueDivisionRing K).inv v ∈ S
    rw [hconj_q]
    obtain ⟨c, hc, hmem⟩ := hcenters_cov (OMA.S_mo_319023.unitConjugate u b)
      (hF_inv b (hcenters_F b hb) u)
    have hqc : q (OMA.S_mo_319023.unitConjugate u b) = q c := by
      apply Quotient.sound
      rw [mem_depthBall_one_iff] at hmem
      rwa [Valuation.map_sub_swap] at hmem
    rw [hqc]
    exact ⟨c, hc, rfl⟩
  intro b hb u x hxb
  have hcomm : q b * q (u : OMA.S_mo_319023.Integers K) =
      q (u : OMA.S_mo_319023.Integers K) * q b :=
    @finite_conj_invariant_subset_center (ballRingCon K).Quotient (residueDivisionRing K)
      S hS_fin hS_inv (q b) ⟨b, hb, rfl⟩ (q (u : OMA.S_mo_319023.Integers K))
  have hqx : q x = q b := by
    apply Quotient.sound
    rw [mem_depthBall_one_iff] at hxb
    rwa [Valuation.map_sub_swap] at hxb
  have hqux : q (OMA.S_mo_319023.unitConjugate u x) = q b := by
    calc q (OMA.S_mo_319023.unitConjugate u x)
        = q (u : OMA.S_mo_319023.Integers K) * q x *
            q (u⁻¹ : (OMA.S_mo_319023.Integers K)ˣ) := by
            simp [OMA.S_mo_319023.unitConjugate]
      _ = q (u : OMA.S_mo_319023.Integers K) * q b *
            q (u⁻¹ : (OMA.S_mo_319023.Integers K)ˣ) := by rw [hqx]
      _ = q b * q (u : OMA.S_mo_319023.Integers K) *
            q (u⁻¹ : (OMA.S_mo_319023.Integers K)ˣ) := by rw [← hcomm]
      _ = q b * (q (u : OMA.S_mo_319023.Integers K) *
            q (u⁻¹ : (OMA.S_mo_319023.Integers K)ˣ)) := by rw [mul_assoc]
      _ = q b := by
            rw [← map_mul]
            simp
  have hrel : ballRingCon K (OMA.S_mo_319023.unitConjugate u x) b :=
    (RingCon.eq (ballRingCon K)).mp hqux
  rw [mem_depthBall_one_iff]
  change (Valued.v : Valuation K ℤᵐ⁰)
      (((OMA.S_mo_319023.unitConjugate u x : OMA.S_mo_319023.Integers K) : K) - (b : K)) < 1 at hrel
  rwa [Valuation.map_sub_swap] at hrel

end OMA.Mo319023

theorem OMA.solution : type_of% @OMA.S_mo_319023.main := by
  classical
  intro K _ _ _ _ F hF_comp hF_inv
  have hcov : F ⊆ ⋃ x : F, OMA.S_mo_319023.depthBall 1 x.1 := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, OMA.Mo319023.depthBall_one_self x⟩
  obtain ⟨t, ht⟩ := hF_comp.elim_finite_subcover
    (fun x : F => OMA.S_mo_319023.depthBall 1 x.1)
    (fun x => OMA.Mo319023.isOpen_depthBall_one x.1) hcov
  let s : Finset (OMA.S_mo_319023.Integers K) := t.image Subtype.val
  let centers : Finset (OMA.S_mo_319023.Integers K) := OMA.Mo319023.prune s.toList
  have hcenters_F : ∀ b ∈ centers, b ∈ F := by
    intro b hb
    have hbs : b ∈ s := Finset.mem_toList.mp (OMA.Mo319023.mem_prune_mem s.toList b hb)
    rcases Finset.mem_image.mp hbs with ⟨x, _, rfl⟩
    exact x.2
  have hcenters_cov : ∀ x ∈ F, ∃ b ∈ centers, x ∈ OMA.S_mo_319023.depthBall 1 b := by
    intro x hx
    have hxt := ht hx
    simp only [Set.mem_iUnion, exists_prop] at hxt
    rcases hxt with ⟨y, hy, hxy⟩
    have hys : y.1 ∈ s := Finset.mem_image_of_mem Subtype.val hy
    obtain ⟨b, hb, hyb⟩ := OMA.Mo319023.prune_covers s.toList y.1 (Finset.mem_toList.mpr hys)
    exact ⟨b, hb, OMA.Mo319023.depthBall_one_trans hxy hyb⟩
  have hcenters_disj : ∀ b ∈ centers, ∀ c ∈ centers, b ≠ c →
      Disjoint (OMA.S_mo_319023.depthBall 1 b) (OMA.S_mo_319023.depthBall 1 c) := by
    intro b hb c hc hne
    rw [Set.disjoint_left]
    intro x hxb hxc
    have hbc := OMA.Mo319023.depthBall_one_trans (OMA.Mo319023.depthBall_one_symm hxb) hxc
    exact OMA.Mo319023.prune_disjoint s.toList b c hb hc hne hbc
  exact ⟨1, centers, one_pos, hcenters_F, hcenters_disj, hcenters_cov,
    OMA.Mo319023.residue_conj_invariant_ball F hF_inv centers hcenters_F hcenters_cov⟩
