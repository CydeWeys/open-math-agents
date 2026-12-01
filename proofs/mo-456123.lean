import OMAStatements.S_mo_456123

namespace OMA.P456123

open OMA.S_mo_456123

/-! ### Part 1: Higman's lemma — any finite quotient of `G` kills `a` -/

section FiniteQuotient

private lemma inv_conj_pow {F : Type*} [Group F] (y x : F) (k : ℕ) :
    (y⁻¹ * x * y) ^ k = y⁻¹ * x ^ k * y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp [mul_assoc]

private lemma conj_pow_eq {F : Type*} [Group F] {x y : F} (h : y⁻¹ * x * y = x ^ 2) :
    ∀ k : ℕ, (y ^ k)⁻¹ * x * y ^ k = x ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := conj_pow_eq h k
    calc (y ^ (k + 1))⁻¹ * x * y ^ (k + 1)
        = (y ^ k * y)⁻¹ * x * (y ^ k * y) := by rw [pow_succ]
      _ = y⁻¹ * ((y ^ k)⁻¹ * x * y ^ k) * y := by simp [mul_assoc]
      _ = y⁻¹ * (x ^ (2 ^ k)) * y := by rw [ih]
      _ = (y⁻¹ * x * y) ^ (2 ^ k) := (inv_conj_pow y x (2 ^ k)).symm
      _ = (x ^ 2) ^ (2 ^ k) := by rw [h]
      _ = x ^ (2 ^ (k + 1)) := by rw [← pow_mul, pow_succ']

private lemma higman_finite_trivial {F : Type*} [Group F] [Finite F]
    (x : Fin 4 → F) (hx : ∀ i : Fin 4, (x (i + 1))⁻¹ * x i * x (i + 1) = x i ^ 2) :
    x 0 = 1 := by
  let n : Fin 4 → ℕ := fun i => orderOf (x i)
  have hn_pos : ∀ i : Fin 4, 0 < n i := fun i => orderOf_pos (x i)
  have hdvd : ∀ i : Fin 4, n i ∣ 2 ^ n (i + 1) - 1 := by
    intro i
    have hpow := conj_pow_eq (hx i) (n (i + 1))
    rw [pow_orderOf_eq_one, inv_one, one_mul, mul_one] at hpow
    have h1 : 1 ≤ 2 ^ n (i + 1) := Nat.one_le_two_pow
    have hpow' : x i ^ (2 ^ n (i + 1) - 1) * x i = 1 * x i := by
      rw [← pow_succ, Nat.sub_add_cancel h1, one_mul, ← hpow]
    have hpow1 : x i ^ (2 ^ n (i + 1) - 1) = 1 := mul_right_cancel hpow'
    exact orderOf_dvd_of_pow_eq_one hpow1
  have hall1 : ∀ i : Fin 4, n i = 1 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨i₀, hi₀⟩
    let P : ℕ := n 0 * n 1 * n 2 * n 3
    have hni_dvd_P : ∀ i : Fin 4, n i ∣ P := by
      intro i
      fin_cases i
      · exact ⟨n 1 * n 2 * n 3, by dsimp [P]; ring⟩
      · exact ⟨n 0 * n 2 * n 3, by dsimp [P]; ring⟩
      · exact ⟨n 0 * n 1 * n 3, by dsimp [P]; ring⟩
      · exact ⟨n 0 * n 1 * n 2, by dsimp [P]; ring⟩
    have hP_ne1 : P ≠ 1 := by
      intro hP1
      have h1 : n i₀ ∣ 1 := hP1 ▸ hni_dvd_P i₀
      exact hi₀ (Nat.dvd_one.mp h1)
    let p : ℕ := P.minFac
    have hp_prime : p.Prime := Nat.minFac_prime hP_ne1
    have hp_dvd_P : p ∣ P := Nat.minFac_dvd P
    have hex_i : ∃ i : Fin 4, p ∣ n i := by
      dsimp [P] at hp_dvd_P
      rcases hp_prime.dvd_mul.mp hp_dvd_P with h012 | h3
      · rcases hp_prime.dvd_mul.mp h012 with h01 | h2
        · rcases hp_prime.dvd_mul.mp h01 with h0 | h1
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      · exact ⟨3, h3⟩
    rcases hex_i with ⟨i, hp_dvd_ni⟩
    have hp_dvd_pow : p ∣ 2 ^ n (i + 1) - 1 := dvd_trans hp_dvd_ni (hdvd i)
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      have h2dvd : 2 ∣ 2 ^ n (i + 1) - 1 := hp2 ▸ hp_dvd_pow
      have hpos : 0 < n (i + 1) := hn_pos (i + 1)
      have heven : 2 ∣ 2 ^ n (i + 1) := dvd_pow_self 2 (Nat.ne_of_gt hpos)
      have h1 : 2 ∣ 1 := by
        have hsub : 2 ^ n (i + 1) - (2 ^ n (i + 1) - 1) = 1 := by
          have : 1 ≤ 2 ^ n (i + 1) := Nat.one_le_two_pow
          omega
        rw [← hsub]
        exact Nat.dvd_sub heven h2dvd
      omega
    have : Fact p.Prime := ⟨hp_prime⟩
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2dvd
      have hge : 2 ≤ p := hp_prime.two_le
      exact hp_ne2 (by omega)
    have h2_pow : (2 : ZMod p) ^ n (i + 1) = 1 := by
      have hcast : ((2 ^ n (i + 1) - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_pow
      have h1 : 1 ≤ 2 ^ n (i + 1) := Nat.one_le_two_pow
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hcast
      exact hcast
    let d : ℕ := orderOf (2 : ZMod p)
    have hd_dvd_ni1 : d ∣ n (i + 1) := orderOf_dvd_of_pow_eq_one h2_pow
    have hd_ne1 : d ≠ 1 := by
      intro hd1
      have h21 : (2 : ZMod p) = 1 := by
        have := pow_orderOf_eq_one (2 : ZMod p)
        simpa [d, hd1] using this
      have h10 : ((1 : ℕ) : ZMod p) = 0 := by
        have : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h21
        simpa [show (2 : ZMod p) - 1 = 1 by ring] using this
      have : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp h10
      exact hp_prime.not_dvd_one this
    have hd_dvd_pm1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2_ne0)
    let q : ℕ := d.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hd_ne1
    have hq_dvd_d : q ∣ d := Nat.minFac_dvd d
    have hq_dvd_P : q ∣ P := dvd_trans (dvd_trans hq_dvd_d hd_dvd_ni1) (hni_dvd_P (i + 1))
    have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_P
    have hq_le_pm1 : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp_prime.one_lt) (dvd_trans hq_dvd_d hd_dvd_pm1)
    have hp_gt1 : 1 < p := hp_prime.one_lt
    omega
  exact orderOf_eq_one_iff.mp (hall1 0)

end FiniteQuotient

/-! ### Part 2: Van der Waerden's amalgamated free product `A *_C B` -/

section Amalg

open scoped Classical

variable {A B C : Type*} [Group A] [Group B] [Group C]

/-- Right-coset decomposition `a = i c * r` for an injective homomorphism `i : C →* A`. -/
structure CosetDecomp (i : C →* A) where
  ρ : A → A
  π : A → C
  mul_eq : ∀ a, i (π a) * ρ a = a
  ρ_mul_left : ∀ c a, ρ (i c * a) = ρ a
  π_mul_left : ∀ c a, π (i c * a) = c * π a
  ρ_eq_one_iff : ∀ a, ρ a = 1 ↔ a ∈ Set.range i
  ρ_idem : ∀ a, ρ (ρ a) = ρ a
  π_ρ : ∀ a, π (ρ a) = 1

private noncomputable def mkCosetDecomp (i : C →* A) (hi : Function.Injective i) :
    CosetDecomp i := by
  let s : Setoid A :=
    { r := fun a b => ∃ c : C, i c * a = b
      iseqv :=
        { refl := fun a => ⟨1, by simp⟩
          symm := fun ⟨c, hc⟩ => ⟨c⁻¹, by rw [← hc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
          trans := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₂ * c₁, by rw [map_mul, mul_assoc, h₁, h₂]⟩ } }
  let q : A → Quotient s := Quotient.mk s
  have hq_eq : ∀ a b, q a = q b ↔ ∃ c : C, i c * a = b := fun a b => Quotient.eq'
  let repQ : Quotient s → A := fun x => if x = q 1 then 1 else x.out
  let ρ : A → A := fun a => repQ (q a)
  have hq_ρ : ∀ a, q (ρ a) = q a := by
    intro a
    dsimp [ρ, repQ]
    split_ifs with h
    · exact h.symm
    · exact Quotient.out_eq (q a)
  have hρ_eq_one : ∀ a, ρ a = 1 ↔ a ∈ Set.range i := by
    intro a
    constructor
    · intro h
      have h1 : q a = q 1 := (hq_ρ a).symm.trans (by rw [h])
      rcases (hq_eq a 1).mp h1 with ⟨c, hc⟩
      refine ⟨c⁻¹, ?_⟩
      calc i c⁻¹ = i c⁻¹ * 1 := (mul_one _).symm
        _ = i c⁻¹ * (i c * a) := by rw [hc]
        _ = a := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    · rintro ⟨c, rfl⟩
      have h1 : q (i c) = q 1 := (hq_eq (i c) 1).mpr ⟨c⁻¹, by rw [← map_mul, inv_mul_cancel, map_one]⟩
      simp [ρ, repQ, h1]
  have hρ_mul : ∀ c a, ρ (i c * a) = ρ a := by
    intro c a
    have h1 : q (i c * a) = q a := (hq_eq (i c * a) a).mpr ⟨c⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
    simp [ρ, h1]
  have hex : ∀ a, ∃ c : C, i c * ρ a = a := fun a => (hq_eq (ρ a) a).mp (hq_ρ a)
  let π : A → C := fun a => (hex a).choose
  have hmul : ∀ a, i (π a) * ρ a = a := fun a => (hex a).choose_spec
  have hπ_uniq : ∀ a c, i c * ρ a = a → π a = c := by
    intro a c hc
    apply hi
    exact mul_right_cancel ((hmul a).trans hc.symm)
  refine
    { ρ := ρ
      π := π
      mul_eq := hmul
      ρ_mul_left := hρ_mul
      π_mul_left := fun c a => by
        apply hπ_uniq (i c * a) (c * π a)
        rw [hρ_mul, map_mul, mul_assoc, hmul]
      ρ_eq_one_iff := hρ_eq_one
      ρ_idem := fun a => by simp [ρ, hq_ρ a]
      π_ρ := fun a => by
        apply hπ_uniq (ρ a) 1
        simp [ρ, hq_ρ a] }

private lemma CosetDecomp.π_one {i : C →* A} (d : CosetDecomp i) : d.π 1 = 1 := by
  have h1 : d.ρ (1 : A) = 1 := (d.ρ_eq_one_iff 1).mpr ⟨1, map_one i⟩
  have := d.π_ρ 1
  rwa [h1] at this

private lemma CosetDecomp.π_apply_i {i : C →* A} (d : CosetDecomp i) (c : C) :
    d.π (i c) = c := by
  simpa [d.π_one] using d.π_mul_left c 1

private lemma CosetDecomp.ρ_apply_i {i : C →* A} (d : CosetDecomp i) (c : C) :
    d.ρ (i c) = 1 :=
  (d.ρ_eq_one_iff (i c)).mpr ⟨c, rfl⟩

private def IsAlt {α β : Type*} : List (Sum α β) → Prop
  | [] => True
  | [_] => True
  | Sum.inl _ :: Sum.inr b :: t => IsAlt (Sum.inr b :: t)
  | Sum.inr _ :: Sum.inl a :: t => IsAlt (Sum.inl a :: t)
  | Sum.inl _ :: Sum.inl _ :: _ => False
  | Sum.inr _ :: Sum.inr _ :: _ => False

private lemma isAlt_tail {α β : Type*} {x : Sum α β} {t : List (Sum α β)}
    (h : IsAlt (x :: t)) : IsAlt t := by
  cases x <;> cases t with
  | nil => trivial
  | cons y t' => cases y <;> simp [IsAlt] at h ⊢ <;> exact h

private lemma isAlt_replace_inl {α β : Type*} {r r' : α} {t : List (Sum α β)}
    (h : IsAlt (Sum.inl r :: t)) : IsAlt (Sum.inl r' :: t) := by
  cases t with
  | nil => trivial
  | cons y t' => cases y <;> simp [IsAlt] at h ⊢ <;> exact h

private lemma isAlt_replace_inr {α β : Type*} {r r' : β} {t : List (Sum α β)}
    (h : IsAlt (Sum.inr r :: t)) : IsAlt (Sum.inr r' :: t) := by
  cases t with
  | nil => trivial
  | cons y t' => cases y <;> simp [IsAlt] at h ⊢ <;> exact h

private structure AmalgState (iA : C →* A) (iB : C →* B)
    (dA : CosetDecomp iA) (dB : CosetDecomp iB) where
  head : C
  tail : List (Sum { a : A // dA.ρ a = a ∧ a ≠ 1 } { b : B // dB.ρ b = b ∧ b ≠ 1 })
  alt : IsAlt tail

private lemma amalgState_ext {iA : C →* A} {iB : C →* B}
    {dA : CosetDecomp iA} {dB : CosetDecomp iB}
    {s₁ s₂ : AmalgState iA iB dA dB}
    (h₁ : s₁.head = s₂.head) (h₂ : s₁.tail = s₂.tail) : s₁ = s₂ := by
  cases s₁; cases s₂; simp only at h₁ h₂; subst h₁; subst h₂; rfl

private noncomputable def actAFn {iA : C →* A} {iB : C →* B}
    (dA : CosetDecomp iA) (dB : CosetDecomp iB) (a : A) :
    AmalgState iA iB dA dB → AmalgState iA iB dA dB
  | ⟨c, [], _⟩ =>
    let x := a * iA c
    if h1 : dA.ρ x = 1 then ⟨dA.π x, [], trivial⟩
    else ⟨dA.π x, [Sum.inl ⟨dA.ρ x, dA.ρ_idem x, h1⟩], trivial⟩
  | ⟨c, Sum.inl r :: t, hL⟩ =>
    let x := a * iA c * r.1
    if h1 : dA.ρ x = 1 then ⟨dA.π x, t, isAlt_tail hL⟩
    else ⟨dA.π x, Sum.inl ⟨dA.ρ x, dA.ρ_idem x, h1⟩ :: t, isAlt_replace_inl hL⟩
  | ⟨c, Sum.inr r :: t, hL⟩ =>
    let x := a * iA c
    if h1 : dA.ρ x = 1 then ⟨dA.π x, Sum.inr r :: t, hL⟩
    else ⟨dA.π x, Sum.inl ⟨dA.ρ x, dA.ρ_idem x, h1⟩ :: Sum.inr r :: t, hL⟩

private noncomputable def actBFn {iA : C →* A} {iB : C →* B}
    (dA : CosetDecomp iA) (dB : CosetDecomp iB) (b : B) :
    AmalgState iA iB dA dB → AmalgState iA iB dA dB
  | ⟨c, [], _⟩ =>
    let x := b * iB c
    if h1 : dB.ρ x = 1 then ⟨dB.π x, [], trivial⟩
    else ⟨dB.π x, [Sum.inr ⟨dB.ρ x, dB.ρ_idem x, h1⟩], trivial⟩
  | ⟨c, Sum.inr r :: t, hL⟩ =>
    let x := b * iB c * r.1
    if h1 : dB.ρ x = 1 then ⟨dB.π x, t, isAlt_tail hL⟩
    else ⟨dB.π x, Sum.inr ⟨dB.ρ x, dB.ρ_idem x, h1⟩ :: t, isAlt_replace_inr hL⟩
  | ⟨c, Sum.inl r :: t, hL⟩ =>
    let x := b * iB c
    if h1 : dB.ρ x = 1 then ⟨dB.π x, Sum.inl r :: t, hL⟩
    else ⟨dB.π x, Sum.inr ⟨dB.ρ x, dB.ρ_idem x, h1⟩ :: Sum.inl r :: t, hL⟩

private lemma actAFn_one {iA : C →* A} {iB : C →* B}
    (dA : CosetDecomp iA) (dB : CosetDecomp iB) (s : AmalgState iA iB dA dB) :
    actAFn dA dB 1 s = s := by
  rcases s with ⟨c, L, hL⟩
  cases L with
  | nil =>
    apply amalgState_ext <;> simp [actAFn, dA.ρ_apply_i, dA.π_apply_i]
  | cons y t =>
    cases y with
    | inl r =>
      have hρ : dA.ρ (iA c * r.1) = r.1 := by rw [dA.ρ_mul_left, r.2.1]
      have hπ : dA.π (iA c * r.1) = c := by rw [dA.π_mul_left, ← r.2.1, dA.π_ρ, mul_one]
      apply amalgState_ext <;> simp [actAFn, hρ, r.2.2, hπ]
    | inr r =>
      apply amalgState_ext <;> simp [actAFn, dA.ρ_apply_i, dA.π_apply_i]

private lemma actBFn_one {iA : C →* A} {iB : C →* B}
    (dA : CosetDecomp iA) (dB : CosetDecomp iB) (s : AmalgState iA iB dA dB) :
    actBFn dA dB 1 s = s := by
  rcases s with ⟨c, L, hL⟩
  cases L with
  | nil =>
    apply amalgState_ext <;> simp [actBFn, dB.ρ_apply_i, dB.π_apply_i]
  | cons y t =>
    cases y with
    | inr r =>
      have hρ : dB.ρ (iB c * r.1) = r.1 := by rw [dB.ρ_mul_left, r.2.1]
      have hπ : dB.π (iB c * r.1) = c := by rw [dB.π_mul_left, ← r.2.1, dB.π_ρ, mul_one]
      apply amalgState_ext <;> simp [actBFn, hρ, r.2.2, hπ]
    | inl r =>
      apply amalgState_ext <;> simp [actBFn, dB.ρ_apply_i, dB.π_apply_i]

private lemma actAFn_mul {iA : C →* A} {iB : C →* B}
    (dA : CosetDecomp iA) (dB : CosetDecomp iB) (a₁ a₂ : A) (s : AmalgState iA iB dA dB) :
    actAFn dA dB (a₁ * a₂) s = actAFn dA dB a₁ (actAFn dA dB a₂ s) := by
  rcases s with ⟨c, L, hL⟩
  cases L with
  | nil =>
    let x₂ := a₂ * iA c
    have hx : a₁ * iA (dA.π x₂) * dA.ρ x₂ = a₁ * a₂ * iA c := by
      rw [mul_assoc, dA.mul_eq]; simp [x₂, mul_assoc]
    dsimp only [actAFn]
    by_cases h₂ : dA.ρ x₂ = 1
    · have hx1 : a₁ * iA (dA.π x₂) = a₁ * a₂ * iA c := by simpa [h₂] using hx
      simp only [x₂] at h₂ hx1 ⊢
      rw [dif_pos h₂]
      dsimp only [actAFn]
      simp only [hx1]
    · simp only [x₂] at h₂ hx ⊢
      rw [dif_neg h₂]
      dsimp only [actAFn]
      simp only [hx]
  | cons y t =>
    cases y with
    | inl r =>
      let x₂ := a₂ * iA c * r.1
      have hx : a₁ * iA (dA.π x₂) * dA.ρ x₂ = a₁ * a₂ * iA c * r.1 := by
        rw [mul_assoc, dA.mul_eq]; simp [x₂, mul_assoc]
      dsimp only [actAFn]
      by_cases h₂ : dA.ρ x₂ = 1
      · have hx1 : a₁ * iA (dA.π x₂) = a₁ * a₂ * iA c * r.1 := by simpa [h₂] using hx
        simp only [x₂] at h₂ hx1 ⊢
        rw [dif_pos h₂]
        cases t with
        | nil =>
          dsimp only [actAFn]
          simp only [hx1]
        | cons z t' =>
          cases z with
          | inl _ => exact False.elim (by simpa [IsAlt] using hL)
          | inr r' =>
            dsimp only [actAFn]
            simp only [hx1]
      · simp only [x₂] at h₂ hx ⊢
        rw [dif_neg h₂]
        dsimp only [actAFn]
        simp only [hx]
    | inr r =>
      let x₂ := a₂ * iA c
      have hx : a₁ * iA (dA.π x₂) * dA.ρ x₂ = a₁ * a₂ * iA c := by
        rw [mul_assoc, dA.mul_eq]; simp [x₂, mul_assoc]
      dsimp only [actAFn]
      by_cases h₂ : dA.ρ x₂ = 1
      · have hx1 : a₁ * iA (dA.π x₂) = a₁ * a₂ * iA c := by simpa [h₂] using hx
        simp only [x₂] at h₂ hx1 ⊢
        rw [dif_pos h₂]
        dsimp only [actAFn]
        simp only [hx1]
      · simp only [x₂] at h₂ hx ⊢
        rw [dif_neg h₂]
        dsimp only [actAFn]
        simp only [hx]

private lemma actBFn_mul {iA : C →* A} {iB : C →* B}
    (dA : CosetDecomp iA) (dB : CosetDecomp iB) (b₁ b₂ : B) (s : AmalgState iA iB dA dB) :
    actBFn dA dB (b₁ * b₂) s = actBFn dA dB b₁ (actBFn dA dB b₂ s) := by
  rcases s with ⟨c, L, hL⟩
  cases L with
  | nil =>
    let x₂ := b₂ * iB c
    have hx : b₁ * iB (dB.π x₂) * dB.ρ x₂ = b₁ * b₂ * iB c := by
      rw [mul_assoc, dB.mul_eq]; simp [x₂, mul_assoc]
    dsimp only [actBFn]
    by_cases h₂ : dB.ρ x₂ = 1
    · have hx1 : b₁ * iB (dB.π x₂) = b₁ * b₂ * iB c := by simpa [h₂] using hx
      simp only [x₂] at h₂ hx1 ⊢
      rw [dif_pos h₂]
      dsimp only [actBFn]
      simp only [hx1]
    · simp only [x₂] at h₂ hx ⊢
      rw [dif_neg h₂]
      dsimp only [actBFn]
      simp only [hx]
  | cons y t =>
    cases y with
    | inr r =>
      let x₂ := b₂ * iB c * r.1
      have hx : b₁ * iB (dB.π x₂) * dB.ρ x₂ = b₁ * b₂ * iB c * r.1 := by
        rw [mul_assoc, dB.mul_eq]; simp [x₂, mul_assoc]
      dsimp only [actBFn]
      by_cases h₂ : dB.ρ x₂ = 1
      · have hx1 : b₁ * iB (dB.π x₂) = b₁ * b₂ * iB c * r.1 := by simpa [h₂] using hx
        simp only [x₂] at h₂ hx1 ⊢
        rw [dif_pos h₂]
        cases t with
        | nil =>
          dsimp only [actBFn]
          simp only [hx1]
        | cons z t' =>
          cases z with
          | inr _ => exact False.elim (by simpa [IsAlt] using hL)
          | inl r' =>
            dsimp only [actBFn]
            simp only [hx1]
      · simp only [x₂] at h₂ hx ⊢
        rw [dif_neg h₂]
        dsimp only [actBFn]
        simp only [hx]
    | inl r =>
      let x₂ := b₂ * iB c
      have hx : b₁ * iB (dB.π x₂) * dB.ρ x₂ = b₁ * b₂ * iB c := by
        rw [mul_assoc, dB.mul_eq]; simp [x₂, mul_assoc]
      dsimp only [actBFn]
      by_cases h₂ : dB.ρ x₂ = 1
      · have hx1 : b₁ * iB (dB.π x₂) = b₁ * b₂ * iB c := by simpa [h₂] using hx
        simp only [x₂] at h₂ hx1 ⊢
        rw [dif_pos h₂]
        dsimp only [actBFn]
        simp only [hx1]
      · simp only [x₂] at h₂ hx ⊢
        rw [dif_neg h₂]
        dsimp only [actBFn]
        simp only [hx]

private noncomputable def jA {iA : C →* A} {iB : C →* B}
    (dA : CosetDecomp iA) (dB : CosetDecomp iB) : A →* Equiv.Perm (AmalgState iA iB dA dB) where
  toFun a :=
    { toFun := actAFn dA dB a
      invFun := actAFn dA dB a⁻¹
      left_inv := fun s => by rw [← actAFn_mul, inv_mul_cancel, actAFn_one]
      right_inv := fun s => by rw [← actAFn_mul, mul_inv_cancel, actAFn_one] }
  map_one' := by ext s : 1; exact actAFn_one dA dB s
  map_mul' a₁ a₂ := by ext s : 1; exact actAFn_mul dA dB a₁ a₂ s

private noncomputable def jB {iA : C →* A} {iB : C →* B}
    (dA : CosetDecomp iA) (dB : CosetDecomp iB) : B →* Equiv.Perm (AmalgState iA iB dA dB) where
  toFun b :=
    { toFun := actBFn dA dB b
      invFun := actBFn dA dB b⁻¹
      left_inv := fun s => by rw [← actBFn_mul, inv_mul_cancel, actBFn_one]
      right_inv := fun s => by rw [← actBFn_mul, mul_inv_cancel, actBFn_one] }
  map_one' := by ext s : 1; exact actBFn_one dA dB s
  map_mul' b₁ b₂ := by ext s : 1; exact actBFn_mul dA dB b₁ b₂ s

private lemma jA_eq_jB_on_C {iA : C →* A} {iB : C →* B}
    (dA : CosetDecomp iA) (dB : CosetDecomp iB) (c₀ : C) :
    jA dA dB (iA c₀) = jB dA dB (iB c₀) := by
  ext s : 1
  change actAFn dA dB (iA c₀) s = actBFn dA dB (iB c₀) s
  have hA_on : actAFn dA dB (iA c₀) s = ⟨c₀ * s.head, s.tail, s.alt⟩ := by
    rcases s with ⟨c, L, hL⟩
    cases L with
    | nil =>
      apply amalgState_ext <;> simp [actAFn, ← map_mul, dA.ρ_apply_i, dA.π_apply_i]
    | cons y t =>
      cases y with
      | inl r =>
        have hρ : dA.ρ (iA c₀ * iA c * r.1) = r.1 := by
          rw [← map_mul, dA.ρ_mul_left, r.2.1]
        have hπ : dA.π (iA c₀ * iA c * r.1) = c₀ * c := by
          rw [← map_mul, dA.π_mul_left, ← r.2.1, dA.π_ρ, mul_one]
        apply amalgState_ext <;> simp [actAFn, hρ, r.2.2, hπ]
      | inr r =>
        apply amalgState_ext <;> simp [actAFn, ← map_mul, dA.ρ_apply_i, dA.π_apply_i]
  have hB_on : actBFn dA dB (iB c₀) s = ⟨c₀ * s.head, s.tail, s.alt⟩ := by
    rcases s with ⟨c, L, hL⟩
    cases L with
    | nil =>
      apply amalgState_ext <;> simp [actBFn, ← map_mul, dB.ρ_apply_i, dB.π_apply_i]
    | cons y t =>
      cases y with
      | inr r =>
        have hρ : dB.ρ (iB c₀ * iB c * r.1) = r.1 := by
          rw [← map_mul, dB.ρ_mul_left, r.2.1]
        have hπ : dB.π (iB c₀ * iB c * r.1) = c₀ * c := by
          rw [← map_mul, dB.π_mul_left, ← r.2.1, dB.π_ρ, mul_one]
        apply amalgState_ext <;> simp [actBFn, hρ, r.2.2, hπ]
      | inl r =>
        apply amalgState_ext <;> simp [actBFn, ← map_mul, dB.ρ_apply_i, dB.π_apply_i]
  rw [hA_on, hB_on]

private lemma jA_injective {iA : C →* A} {iB : C →* B}
    (dA : CosetDecomp iA) (dB : CosetDecomp iB) :
    Function.Injective (jA dA dB) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  have hs := congrArg (fun σ : Equiv.Perm (AmalgState iA iB dA dB) => σ ⟨1, [], trivial⟩) ha
  change actAFn dA dB a ⟨1, [], trivial⟩ = ⟨1, [], trivial⟩ at hs
  dsimp only [actAFn] at hs
  simp only [map_one, mul_one] at hs
  by_cases hρ : dA.ρ a = 1
  · rw [dif_pos hρ] at hs
    have hπ : dA.π a = 1 := congrArg AmalgState.head hs
    have hmul := dA.mul_eq a
    rw [hπ, hρ, map_one, mul_one] at hmul
    exact hmul.symm
  · rw [dif_neg hρ] at hs
    have htail := congrArg AmalgState.tail hs
    simp at htail

private lemma actAFn_push {iA : C →* A} {iB : C →* B}
    (dA : CosetDecomp iA) (dB : CosetDecomp iB)
    {a : A} (ha : a ∉ Set.range iA) (s : AmalgState iA iB dA dB)
    (hs : ∀ r t, s.tail ≠ Sum.inl r :: t) :
    ∃ r, (actAFn dA dB a s).tail = Sum.inl r :: s.tail := by
  have hρ_ne : dA.ρ (a * iA s.head) ≠ 1 := by
    intro h1
    rcases (dA.ρ_eq_one_iff _).mp h1 with ⟨c, hc⟩
    apply ha
    refine ⟨c * s.head⁻¹, ?_⟩
    calc iA (c * s.head⁻¹) = iA c * (iA s.head)⁻¹ := by rw [map_mul, map_inv]
      _ = (a * iA s.head) * (iA s.head)⁻¹ := by rw [hc]
      _ = a := by rw [mul_assoc, mul_inv_cancel, mul_one]
  rcases s with ⟨c, L, hL⟩
  cases L with
  | nil =>
    refine ⟨⟨dA.ρ (a * iA c), dA.ρ_idem _, hρ_ne⟩, ?_⟩
    simp [actAFn, hρ_ne]
  | cons y t =>
    cases y with
    | inl r => exact absurd rfl (hs r t)
    | inr r =>
      refine ⟨⟨dA.ρ (a * iA c), dA.ρ_idem _, hρ_ne⟩, ?_⟩
      simp [actAFn, hρ_ne]

private lemma actBFn_push {iA : C →* A} {iB : C →* B}
    (dA : CosetDecomp iA) (dB : CosetDecomp iB)
    {b : B} (hb : b ∉ Set.range iB) (s : AmalgState iA iB dA dB)
    (hs : ∀ r t, s.tail ≠ Sum.inr r :: t) :
    ∃ r, (actBFn dA dB b s).tail = Sum.inr r :: s.tail := by
  have hρ_ne : dB.ρ (b * iB s.head) ≠ 1 := by
    intro h1
    rcases (dB.ρ_eq_one_iff _).mp h1 with ⟨c, hc⟩
    apply hb
    refine ⟨c * s.head⁻¹, ?_⟩
    calc iB (c * s.head⁻¹) = iB c * (iB s.head)⁻¹ := by rw [map_mul, map_inv]
      _ = (b * iB s.head) * (iB s.head)⁻¹ := by rw [hc]
      _ = b := by rw [mul_assoc, mul_inv_cancel, mul_one]
  rcases s with ⟨c, L, hL⟩
  cases L with
  | nil =>
    refine ⟨⟨dB.ρ (b * iB c), dB.ρ_idem _, hρ_ne⟩, ?_⟩
    simp [actBFn, hρ_ne]
  | cons y t =>
    cases y with
    | inr r => exact absurd rfl (hs r t)
    | inl r =>
      refine ⟨⟨dB.ρ (b * iB c), dB.ρ_idem _, hρ_ne⟩, ?_⟩
      simp [actBFn, hρ_ne]

end Amalg

/-! ### Part 3: Concrete Baumslag-Solitar group `BS(1, 2) ≤ Equiv.Perm ℚ` and Higman's `H₄` -/

section HigmanConstruction

private def xBS : Equiv.Perm ℚ := Equiv.addRight (1 : ℚ)

private def yBS : Equiv.Perm ℚ := Equiv.mulRight₀ (1 / 2 : ℚ) (by norm_num)

private lemma xBS_apply (q : ℚ) : xBS q = q + 1 := rfl
private lemma xBS_inv_apply (q : ℚ) : xBS⁻¹ q = q - 1 := by
  change q + (-1 : ℚ) = q - 1
  ring
private lemma yBS_apply (q : ℚ) : yBS q = q * (1 / 2) := rfl
private lemma yBS_inv_apply (q : ℚ) : yBS⁻¹ q = q * 2 := by
  change q * (1 / 2 : ℚ)⁻¹ = q * 2
  ring

private lemma xBS_zpow_apply (k : ℤ) (q : ℚ) : (xBS ^ k) q = q + k := by
  induction k using Int.induction_on generalizing q with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, xBS_apply]
    push_cast; ring
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, xBS_inv_apply]
    push_cast; ring

private lemma yBS_zpow_apply (k : ℤ) (q : ℚ) : (yBS ^ k) q = q * (1 / 2 : ℚ) ^ k := by
  induction k using Int.induction_on generalizing q with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, yBS_apply,
      zpow_add_one₀ (by norm_num : (1 / 2 : ℚ) ≠ 0)]
    ring
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, yBS_inv_apply,
      zpow_sub_one₀ (by norm_num : (1 / 2 : ℚ) ≠ 0)]
    ring

private lemma bs_rel : yBS⁻¹ * xBS * yBS = xBS ^ (2 : ℕ) := by
  ext q
  simp only [Equiv.Perm.mul_apply, sq, yBS_inv_apply, xBS_apply, yBS_apply]
  ring

private def zpowHom {M : Type*} [Group M] (g : M) : Multiplicative ℤ →* M :=
  { toFun := fun k => g ^ (Multiplicative.toAdd k)
    map_one' := by simp
    map_mul' := fun a b => by simp [zpow_add] }

private lemma zpowHom_xBS_inj : Function.Injective (zpowHom xBS) := by
  rw [injective_iff_map_eq_one]
  intro k hk
  have h0 := congrArg (fun σ : Equiv.Perm ℚ => σ 0) hk
  simp only [zpowHom, MonoidHom.coe_mk, OneHom.coe_mk, xBS_zpow_apply, zero_add,
    Equiv.Perm.one_apply, Int.cast_eq_zero] at h0
  exact Multiplicative.toAdd.injective (by simpa using h0)

private lemma zpowHom_yBS_inj : Function.Injective (zpowHom yBS) := by
  rw [injective_iff_map_eq_one]
  intro k hk
  have h1 := congrArg (fun σ : Equiv.Perm ℚ => σ 1) hk
  simp only [zpowHom, MonoidHom.coe_mk, OneHom.coe_mk, yBS_zpow_apply, one_mul,
    Equiv.Perm.one_apply] at h1
  have hk0 : Multiplicative.toAdd k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpos : (0 : ℤ) < -Multiplicative.toAdd k := neg_pos.mpr hlt
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos)
      have hm0 : 0 < m := by omega
      have hgt1 : (1 : ℚ) < (2 : ℚ) ^ m := by
        have : (1 : ℚ) ^ m < (2 : ℚ) ^ m := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
        simpa using this
      have heq : (1 / 2 : ℚ) ^ Multiplicative.toAdd k = (2 : ℚ) ^ m := by
        have hk_eq : Multiplicative.toAdd k = -(m : ℤ) := by omega
        rw [hk_eq, zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
      linarith
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hgt)
      have hm0 : 0 < m := by omega
      rw [hm, zpow_natCast] at h1
      have hlt1 : (1 / 2 : ℚ) ^ m < 1 := by
        have : (1 / 2 : ℚ) ^ m < (1 : ℚ) ^ m := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
        simpa using this
      linarith
  exact Multiplicative.toAdd.injective (by simpa using hk0)

private lemma xBS_pow_notMem_range_yBS {m : ℤ} (hm : m ≠ 0) :
    xBS ^ m ∉ Set.range (zpowHom yBS) := by
  rintro ⟨k, hk⟩
  have h0 := congrArg (fun σ : Equiv.Perm ℚ => σ 0) hk
  simp only [zpowHom, MonoidHom.coe_mk, OneHom.coe_mk, yBS_zpow_apply, zero_mul,
    xBS_zpow_apply, zero_add] at h0
  exact hm (by exact_mod_cast h0.symm)

private lemma yBS_pow_notMem_range_xBS {m : ℤ} (hm : m ≠ 0) :
    yBS ^ m ∉ Set.range (zpowHom xBS) := by
  rintro ⟨k, hk⟩
  have h0 := congrArg (fun σ : Equiv.Perm ℚ => σ 0) hk
  simp only [zpowHom, MonoidHom.coe_mk, OneHom.coe_mk, yBS_zpow_apply, zero_mul,
    xBS_zpow_apply, zero_add] at h0
  have hk0 : Multiplicative.toAdd k = 0 := by exact_mod_cast h0
  have hy1 : yBS ^ m = 1 := by
    rw [← hk]
    simp [zpowHom, hk0]
  have hm0 : m = 0 := by
    have := zpowHom_yBS_inj (show zpowHom yBS (Multiplicative.ofAdd m) = zpowHom yBS 1 by
      simpa [zpowHom] using hy1)
    exact Multiplicative.ofAdd.injective (by simpa using this)
  exact hm hm0

/-! Run-length grouping of reduced words in `FreeGroup Bool`. -/

private def groupRuns : List (Bool × Bool) → List (Bool × Bool × ℕ+)
  | [] => []
  | (x, s) :: rest =>
    match groupRuns rest with
    | (y, t, n) :: tail =>
      if x = y ∧ s = t then (y, t, n + 1) :: tail
      else (x, s, 1) :: (y, t, n) :: tail
    | [] => [(x, s, 1)]

private def IsAltRuns : List (Bool × Bool × ℕ+) → Prop
  | [] => True
  | [_] => True
  | (x, _, _) :: (y, t, n) :: rest => x ≠ y ∧ IsAltRuns ((y, t, n) :: rest)

private lemma groupRuns_head_eq (x s : Bool) (rest : List (Bool × Bool)) :
    ∃ (n : ℕ+) (tail : List (Bool × Bool × ℕ+)),
      groupRuns ((x, s) :: rest) = (x, s, n) :: tail := by
  dsimp [groupRuns]
  cases h : groupRuns rest with
  | nil => exact ⟨1, [], rfl⟩
  | cons p tail =>
    rcases p with ⟨y, t, n⟩
    by_cases hxy : x = y ∧ s = t
    · rcases hxy with ⟨rfl, rfl⟩
      exact ⟨n + 1, tail, by simp⟩
    · exact ⟨1, (y, t, n) :: tail, by simp [hxy]⟩

private lemma groupRuns_isAlt {L : List (Bool × Bool)} (hred : FreeGroup.IsReduced L) :
    IsAltRuns (groupRuns L) := by
  induction L with
  | nil => trivial
  | cons p rest ih =>
    rcases p with ⟨x, s⟩
    cases rest with
    | nil => trivial
    | cons p₂ rest' =>
      rcases p₂ with ⟨y, t⟩
      have hpair : x = y → s = t := by
        rw [FreeGroup.IsReduced] at hred
        cases hred with
        | cons_cons h1 _ =>
          intro hxy
          exact h1 hxy
      have hred_rest : FreeGroup.IsReduced ((y, t) :: rest') := by
        rw [FreeGroup.IsReduced] at hred
        cases hred with
        | cons_cons _ h2 => exact h2
      have ih_rest := ih hred_rest
      obtain ⟨n, tail, hgr⟩ := groupRuns_head_eq y t rest'
      rw [hgr] at ih_rest
      change IsAltRuns (match groupRuns ((y, t) :: rest') with
        | (y', t', n') :: tl =>
          if x = y' ∧ s = t' then (y', t', n' + 1) :: tl
          else (x, s, 1) :: (y', t', n') :: tl
        | [] => [(x, s, 1)])
      rw [hgr]
      by_cases hxy : x = y ∧ s = t
      · rcases hxy with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]
        cases tail with
        | nil => trivial
        | cons z tail' =>
          rcases z with ⟨z₁, z₂, z₃⟩
          exact ih_rest
      · simp only [hxy, ↓reduceIte]
        have hne : x ≠ y := fun heq => hxy ⟨heq, hpair heq⟩
        exact ⟨hne, ih_rest⟩

private def evalRuns {M : Type*} [Group M] (g₀ g₁ : M) : List (Bool × Bool × ℕ+) → M
  | [] => 1
  | (x, s, n) :: rest =>
    (if x then g₁ else g₀) ^ (if s then (n : ℤ) else -(n : ℤ)) * evalRuns g₀ g₁ rest

private lemma evalRuns_groupRuns {M : Type*} [Group M] (g₀ g₁ : M) (L : List (Bool × Bool)) :
    evalRuns g₀ g₁ (groupRuns L) =
      FreeGroup.lift (fun b : Bool => if b then g₁ else g₀) (FreeGroup.mk L) := by
  induction L with
  | nil =>
    change 1 = FreeGroup.lift _ (1 : FreeGroup Bool)
    simp
  | cons p rest ih =>
    rcases p with ⟨x, s⟩
    have hmk : FreeGroup.mk ((x, s) :: rest) = FreeGroup.mk [(x, s)] * FreeGroup.mk rest := rfl
    rw [hmk, map_mul, ← ih]
    have hstep : FreeGroup.lift (fun b : Bool => if b then g₁ else g₀) (FreeGroup.mk [(x, s)]) =
        (if x then g₁ else g₀) ^ (if s then (1 : ℤ) else -1) := by
      cases s
      · have h1 : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := rfl
        rw [h1, map_inv, FreeGroup.lift_apply_of]
        cases x <;> simp
      · have h1 : FreeGroup.mk [(x, true)] = FreeGroup.of x := rfl
        rw [h1, FreeGroup.lift_apply_of]
        cases x <;> simp
    rw [hstep]
    dsimp [groupRuns]
    cases h : groupRuns rest with
    | nil => simp [evalRuns]
    | cons q tail =>
      rcases q with ⟨y, t, n⟩
      by_cases hxy : x = y ∧ s = t
      · rcases hxy with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, evalRuns, ← mul_assoc, ← zpow_add]
        congr 2
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte, PNat.add_coe, PNat.one_coe,
            Nat.cast_add, Nat.cast_one]
          ring
        · simp only [↓reduceIte, PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one]
          ring
      · simp [hxy, evalRuns]

private lemma exists_higman4_group :
    ∃ (Γ : Type) (_ : Group Γ) (g : Fin 4 → Γ),
      (∀ i : Fin 4, (g (i + 1))⁻¹ * g i * g (i + 1) = g i ^ 2) ∧ g 0 ≠ 1 := by
  let dA₁ := mkCosetDecomp (zpowHom yBS) zpowHom_yBS_inj
  let dB₁ := mkCosetDecomp (zpowHom xBS) zpowHom_xBS_inj
  let K := Equiv.Perm (AmalgState (zpowHom yBS) (zpowHom xBS) dA₁ dB₁)
  let jA₁ : Equiv.Perm ℚ →* K := jA dA₁ dB₁
  let jB₁ : Equiv.Perm ℚ →* K := jB dA₁ dB₁
  let k₀ : K := jA₁ xBS
  let k₁ : K := jA₁ yBS
  let k₂ : K := jB₁ yBS
  have hk₁_eq : jB₁ xBS = k₁ := by
    have h := jA_eq_jB_on_C dA₁ dB₁ (Multiplicative.ofAdd (1 : ℤ))
    have h1 : zpowHom yBS (Multiplicative.ofAdd (1 : ℤ)) = yBS := by simp [zpowHom]
    have h2 : zpowHom xBS (Multiplicative.ofAdd (1 : ℤ)) = xBS := by simp [zpowHom]
    rw [h1, h2] at h
    exact h.symm
  have hrel01 : k₁⁻¹ * k₀ * k₁ = k₀ ^ 2 := by
    dsimp only [k₀, k₁]
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, bs_rel]
  have hrel12 : k₂⁻¹ * k₁ * k₂ = k₁ ^ 2 := by
    rw [← hk₁_eq]
    dsimp only [k₂]
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, bs_rel]
  let iF : FreeGroup Bool →* K := FreeGroup.lift (fun b : Bool => if b then k₂ else k₀)
  have hiF_inj : Function.Injective iF := by
    rw [injective_iff_map_eq_one]
    intro w hw
    have hred : FreeGroup.IsReduced w.toWord := FreeGroup.isReduced_toWord
    have halt : IsAltRuns (groupRuns w.toWord) := groupRuns_isAlt hred
    have heval : evalRuns k₀ k₂ (groupRuns w.toWord) = 1 := by
      rw [evalRuns_groupRuns, FreeGroup.mk_toWord]
      exact hw
    have hnonempty : ∀ (R : List (Bool × Bool × ℕ+)), IsAltRuns R →
        match R with
        | [] => True
        | (x, _, _) :: _ =>
          if x then ∃ r t, (evalRuns k₀ k₂ R ⟨1, [], trivial⟩).tail = Sum.inr r :: t
          else ∃ r t, (evalRuns k₀ k₂ R ⟨1, [], trivial⟩).tail = Sum.inl r :: t := by
      intro R
      induction R with
      | nil => intro _; trivial
      | cons p rest ih =>
        rcases p with ⟨x, s, n⟩
        intro hR
        let e : ℤ := if s then (n : ℤ) else -(n : ℤ)
        have he0 : e ≠ 0 := by
          dsimp [e]
          have hn : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
          cases s <;> simp [hn]
        cases rest with
        | nil =>
          cases x
          · simp only [Bool.false_eq_true, ↓reduceIte, evalRuns, mul_one]
            have hpow : k₀ ^ e = jA₁ (xBS ^ e) := (map_zpow jA₁ xBS e).symm
            change ∃ r t, ((k₀ ^ e) ⟨1, [], trivial⟩).tail = Sum.inl r :: t
            rw [hpow]
            obtain ⟨r, hr⟩ := actAFn_push dA₁ dB₁ (xBS_pow_notMem_range_yBS he0)
              ⟨1, [], trivial⟩ (by intro _ _ h; cases h)
            exact ⟨r, [], hr⟩
          · simp only [↓reduceIte, evalRuns, mul_one]
            have hpow : k₂ ^ e = jB₁ (yBS ^ e) := (map_zpow jB₁ yBS e).symm
            change ∃ r t, ((k₂ ^ e) ⟨1, [], trivial⟩).tail = Sum.inr r :: t
            rw [hpow]
            obtain ⟨r, hr⟩ := actBFn_push dA₁ dB₁ (yBS_pow_notMem_range_xBS he0)
              ⟨1, [], trivial⟩ (by intro _ _ h; cases h)
            exact ⟨r, [], hr⟩
        | cons q rest' =>
          rcases q with ⟨y, t, m⟩
          rcases hR with ⟨hxy, hR_rest⟩
          have ih_rest := ih hR_rest
          cases x <;> cases y
          · exact absurd rfl hxy
          · simp only [↓reduceIte] at ih_rest
            rcases ih_rest with ⟨r', t', hr'⟩
            change ∃ r t₁, ((k₀ ^ e * evalRuns k₀ k₂ ((true, t, m) :: rest')) ⟨1, [], trivial⟩).tail =
              Sum.inl r :: t₁
            rw [Equiv.Perm.mul_apply]
            have hpow : k₀ ^ e = jA₁ (xBS ^ e) := (map_zpow jA₁ xBS e).symm
            rw [hpow]
            obtain ⟨r, hr⟩ := actAFn_push dA₁ dB₁ (xBS_pow_notMem_range_yBS he0)
              (evalRuns k₀ k₂ ((true, t, m) :: rest') ⟨1, [], trivial⟩)
              (by intro _ _ h; rw [hr'] at h; cases h)
            exact ⟨r, _, hr⟩
          · simp only [Bool.false_eq_true, ↓reduceIte] at ih_rest
            rcases ih_rest with ⟨r', t', hr'⟩
            change ∃ r t₁, ((k₂ ^ e * evalRuns k₀ k₂ ((false, t, m) :: rest')) ⟨1, [], trivial⟩).tail =
              Sum.inr r :: t₁
            rw [Equiv.Perm.mul_apply]
            have hpow : k₂ ^ e = jB₁ (yBS ^ e) := (map_zpow jB₁ yBS e).symm
            rw [hpow]
            obtain ⟨r, hr⟩ := actBFn_push dA₁ dB₁ (yBS_pow_notMem_range_xBS he0)
              (evalRuns k₀ k₂ ((false, t, m) :: rest') ⟨1, [], trivial⟩)
              (by intro _ _ h; rw [hr'] at h; cases h)
            exact ⟨r, _, hr⟩
          · exact absurd rfl hxy
    have hnil : groupRuns w.toWord = [] := by
      cases hgr : groupRuns w.toWord with
      | nil => rfl
      | cons p rest =>
        rcases p with ⟨x, s, n⟩
        have hstep := hnonempty ((x, s, n) :: rest) (hgr ▸ halt)
        dsimp only at hstep
        cases x
        · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
          rw [← hgr, heval] at hstep
          rcases hstep with ⟨r, t, h⟩
          dsimp only [K] at h
          rw [Equiv.Perm.one_apply] at h
          cases h
        · simp only [↓reduceIte] at hstep
          rw [← hgr, heval] at hstep
          rcases hstep with ⟨r, t, h⟩
          dsimp only [K] at h
          rw [Equiv.Perm.one_apply] at h
          cases h
    have hw_nil : w.toWord = [] := by
      cases hwL : w.toWord with
      | nil => rfl
      | cons p rest =>
        rcases p with ⟨x, s⟩
        obtain ⟨n, tail, hgr⟩ := groupRuns_head_eq x s rest
        rw [hwL, hgr] at hnil
        cases hnil
    exact FreeGroup.toWord_eq_nil_iff.mp hw_nil
  let swapFG : FreeGroup Bool ≃* FreeGroup Bool :=
    { toFun := FreeGroup.lift (fun b => FreeGroup.of (!b))
      invFun := FreeGroup.lift (fun b => FreeGroup.of (!b))
      left_inv := fun w => by
        have h : (FreeGroup.lift (fun b => FreeGroup.of (!b))).comp
            (FreeGroup.lift (fun b => FreeGroup.of (!b))) = MonoidHom.id _ := by
          ext b; simp
        exact congrArg (fun f : FreeGroup Bool →* FreeGroup Bool => f w) h
      right_inv := fun w => by
        have h : (FreeGroup.lift (fun b => FreeGroup.of (!b))).comp
            (FreeGroup.lift (fun b => FreeGroup.of (!b))) = MonoidHom.id _ := by
          ext b; simp
        exact congrArg (fun f : FreeGroup Bool →* FreeGroup Bool => f w) h
      map_mul' := map_mul _ }
  let iF' : FreeGroup Bool →* K := iF.comp swapFG.toMonoidHom
  have hiF'_inj : Function.Injective iF' := hiF_inj.comp swapFG.injective
  let dA₂ := mkCosetDecomp iF hiF_inj
  let dB₂ := mkCosetDecomp iF' hiF'_inj
  let Γ := Equiv.Perm (AmalgState iF iF' dA₂ dB₂)
  let jA₂ : K →* Γ := jA dA₂ dB₂
  let jB₂ : K →* Γ := jB dA₂ dB₂
  let g : Fin 4 → Γ := ![jA₂ k₀, jA₂ k₁, jA₂ k₂, jB₂ k₁]
  have hg0_eq : jB₂ k₂ = jA₂ k₀ := by
    have h := jA_eq_jB_on_C dA₂ dB₂ (FreeGroup.of false)
    have h1 : iF (FreeGroup.of false) = k₀ := by simp [iF]
    have h2 : iF' (FreeGroup.of false) = k₂ := by simp [iF', iF, swapFG]
    rw [h1, h2] at h
    exact h.symm
  have hg2_eq : jB₂ k₀ = jA₂ k₂ := by
    have h := jA_eq_jB_on_C dA₂ dB₂ (FreeGroup.of true)
    have h1 : iF (FreeGroup.of true) = k₂ := by simp [iF]
    have h2 : iF' (FreeGroup.of true) = k₀ := by simp [iF', iF, swapFG]
    rw [h1, h2] at h
    exact h.symm
  have hg_rels : ∀ i : Fin 4, (g (i + 1))⁻¹ * g i * g (i + 1) = g i ^ 2 := by
    intro i
    fin_cases i
    · change (jA₂ k₁)⁻¹ * jA₂ k₀ * jA₂ k₁ = jA₂ k₀ ^ 2
      rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hrel01]
    · change (jA₂ k₂)⁻¹ * jA₂ k₁ * jA₂ k₂ = jA₂ k₁ ^ 2
      rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hrel12]
    · change (jB₂ k₁)⁻¹ * jA₂ k₂ * jB₂ k₁ = jA₂ k₂ ^ 2
      rw [← hg2_eq, ← map_inv, ← map_mul, ← map_mul, ← map_pow, hrel01]
    · change (jA₂ k₀)⁻¹ * jB₂ k₁ * jA₂ k₀ = jB₂ k₁ ^ 2
      rw [← hg0_eq, ← map_inv, ← map_mul, ← map_mul, ← map_pow, hrel12]
  have hk₀_ne1 : k₀ ≠ 1 := by
    intro h1
    have hx1 : xBS = 1 := jA_injective dA₁ dB₁ (by simpa [k₀] using h1)
    have h0 := congrArg (fun σ : Equiv.Perm ℚ => σ 0) hx1
    norm_num [xBS_apply] at h0
  have hg0_ne1 : g 0 ≠ 1 := by
    intro h1
    exact hk₀_ne1 (jA_injective dA₂ dB₂ (by simpa [g] using h1))
  exact ⟨Γ, inferInstance, g, hg_rels, hg0_ne1⟩

/-- The universal 4-generator Higman group `H₄`, equipped with its order-4 cyclic shift. -/
private def relsH4 : Set (FreeGroup (Fin 4)) :=
  Set.range fun i : Fin 4 =>
    (FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1) * (FreeGroup.of i ^ 2)⁻¹

private abbrev H4 := PresentedGroup relsH4

private lemma presentedGroup_hom_ext {α M : Type*} [Group M] {r : Set (FreeGroup α)}
    {f g : PresentedGroup r →* M}
    (h : ∀ x : α, f (PresentedGroup.of x) = g (PresentedGroup.of x)) : f = g := by
  ext x
  exact h x

private lemma gen_a_ne_one : PresentedGroup.of (rels := rels) Gen.a ≠ 1 := by
  obtain ⟨Γ, _, g, hg_rels, hg0_ne1⟩ := exists_higman4_group
  have hH4_to_Γ_rels : ∀ r ∈ relsH4, FreeGroup.lift g r = 1 := by
    rintro r ⟨i, rfl⟩
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
    rw [hg_rels i, mul_inv_cancel]
  let toΓ : H4 →* Γ := PresentedGroup.toGroup hH4_to_Γ_rels
  have hH4_0_ne1 : PresentedGroup.of (rels := relsH4) (0 : Fin 4) ≠ 1 := by
    intro h0
    apply hg0_ne1
    have := congrArg toΓ h0
    simpa [toΓ] using this
  have hshift_rels : ∀ r ∈ relsH4,
      FreeGroup.lift (fun i : Fin 4 => PresentedGroup.of (rels := relsH4) (i + 1)) r = 1 := by
    rintro r ⟨i, rfl⟩
    have hrel : (FreeGroup.of (i + 1 + 1))⁻¹ * FreeGroup.of (i + 1) * FreeGroup.of (i + 1 + 1) *
        (FreeGroup.of (i + 1) ^ 2)⁻¹ ∈ relsH4 := ⟨i + 1, rfl⟩
    have hq : PresentedGroup.mk (rels := relsH4)
        ((FreeGroup.of (i + 1 + 1))⁻¹ * FreeGroup.of (i + 1) * FreeGroup.of (i + 1 + 1) *
        (FreeGroup.of (i + 1) ^ 2)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hrel)
    simpa [PresentedGroup.of] using hq
  have hshift_inv_rels : ∀ r ∈ relsH4,
      FreeGroup.lift (fun i : Fin 4 => PresentedGroup.of (rels := relsH4) (i - 1)) r = 1 := by
    rintro r ⟨i, rfl⟩
    have hrel : (FreeGroup.of ((i - 1) + 1))⁻¹ * FreeGroup.of (i - 1) * FreeGroup.of ((i - 1) + 1) *
        (FreeGroup.of (i - 1) ^ 2)⁻¹ ∈ relsH4 := ⟨i - 1, rfl⟩
    have hq : PresentedGroup.mk (rels := relsH4)
        ((FreeGroup.of ((i - 1) + 1))⁻¹ * FreeGroup.of (i - 1) * FreeGroup.of ((i - 1) + 1) *
        (FreeGroup.of (i - 1) ^ 2)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hrel)
    have hsimp : (i + 1 : Fin 4) - 1 = (i - 1) + 1 := by fin_cases i <;> decide
    simpa [PresentedGroup.of, hsimp] using hq
  let σHom : H4 →* H4 := PresentedGroup.toGroup hshift_rels
  let τHom : H4 →* H4 := PresentedGroup.toGroup hshift_inv_rels
  have hστ : σHom.comp τHom = MonoidHom.id H4 := by
    apply presentedGroup_hom_ext
    intro i
    simp [σHom, τHom]
  have hτσ : τHom.comp σHom = MonoidHom.id H4 := by
    apply presentedGroup_hom_ext
    intro i
    simp [σHom, τHom]
  let σ : MulAut H4 :=
    { toFun := σHom
      invFun := τHom
      left_inv := fun x => congrArg (fun f : H4 →* H4 => f x) hτσ
      right_inv := fun x => congrArg (fun f : H4 →* H4 => f x) hστ
      map_mul' := map_mul σHom }
  have hσ4 : σ ^ 4 = 1 := by
    ext x
    have hpow4 : σHom.comp (σHom.comp (σHom.comp σHom)) = MonoidHom.id H4 := by
      apply presentedGroup_hom_ext
      intro i
      have hi : i + 1 + 1 + 1 + 1 = i := by fin_cases i <;> decide
      simp [σHom, hi]
    have hx := congrArg (fun f : H4 →* H4 => f x) hpow4
    simpa [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, MulAut.mul_apply, σ] using hx
  let φAct : Multiplicative (ZMod 4) →* MulAut H4 :=
    { toFun := fun k => (σ⁻¹) ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun a b => by
        have hσi4 : (σ⁻¹) ^ 4 = 1 := by rw [inv_pow, hσ4, inv_one]
        change (σ⁻¹) ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          (σ⁻¹) ^ (Multiplicative.toAdd a).val * (σ⁻¹) ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add]
        have hmod : ∀ m : ℕ, (σ⁻¹) ^ (m % 4) = (σ⁻¹) ^ m := by
          intro m
          conv_rhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, hσi4, one_pow, one_mul]
        exact hmod _ }
  let T : H4 ⋊[φAct] Multiplicative (ZMod 4) := ⟨1, Multiplicative.ofAdd (1 : ZMod 4)⟩
  let A : H4 ⋊[φAct] Multiplicative (ZMod 4) := ⟨PresentedGroup.of (rels := relsH4) 0, 1⟩
  have hT4 : T ^ 4 = 1 := by
    have hpow : T ^ 4 = T * T * T * T := by
      change T ^ (3 + 1) = _
      rw [pow_succ, pow_succ, pow_succ, pow_one]
    rw [hpow]
    apply SemidirectProduct.ext
    · simp only [T, SemidirectProduct.mul_def, one_mul, map_one, SemidirectProduct.one_left]
    · simp only [T, SemidirectProduct.mul_def, SemidirectProduct.one_right]
      change Multiplicative.ofAdd ((1 : ZMod 4) + 1 + 1 + 1) = Multiplicative.ofAdd 0
      rfl
  have hconj : T⁻¹ * A * T = ⟨PresentedGroup.of (rels := relsH4) 1, 1⟩ := by
    have hTinv : T⁻¹ = ⟨1, Multiplicative.ofAdd (3 : ZMod 4)⟩ := by
      apply inv_eq_of_mul_eq_one_right
      apply SemidirectProduct.ext
      · simp only [T, SemidirectProduct.mul_def, one_mul, map_one, SemidirectProduct.one_left]
      · simp only [T, SemidirectProduct.mul_def, SemidirectProduct.one_right]
        change Multiplicative.ofAdd ((1 : ZMod 4) + 3) = Multiplicative.ofAdd 0
        rfl
    rw [hTinv]
    apply SemidirectProduct.ext
    · simp only [A, T, SemidirectProduct.mul_def, one_mul, map_one, mul_one]
      have h3 : φAct (Multiplicative.ofAdd (3 : ZMod 4)) = σ := by
        change (σ⁻¹) ^ (3 : ZMod 4).val = σ
        have hval : (3 : ZMod 4).val = 3 := by decide
        rw [hval]
        apply mul_right_cancel (b := σ⁻¹)
        rw [← pow_succ, inv_pow, hσ4, inv_one, mul_inv_cancel]
      rw [h3]
      change σHom (PresentedGroup.of 0) = PresentedGroup.of 1
      simp [σHom]
    · simp only [A, T, SemidirectProduct.mul_def]
      change Multiplicative.ofAdd ((3 : ZMod 4) + 0 + 1) = Multiplicative.ofAdd 0
      rfl
  have hG_rels : ∀ r ∈ rels,
      FreeGroup.lift (fun g : Gen => match g with | Gen.t => T | Gen.a => A) r = 1 := by
    intro r hr
    rcases hr with rfl | rfl
    · simpa using hT4
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      rw [hconj]
      have hrel0 : (PresentedGroup.of (rels := relsH4) 1)⁻¹ *
          PresentedGroup.of (rels := relsH4) 0 *
          PresentedGroup.of (rels := relsH4) 1 =
          PresentedGroup.of (rels := relsH4) 0 ^ 2 := by
        have hmem : (FreeGroup.of ((0 : Fin 4) + 1))⁻¹ * FreeGroup.of 0 *
            FreeGroup.of ((0 : Fin 4) + 1) * (FreeGroup.of 0 ^ 2)⁻¹ ∈ relsH4 := ⟨0, rfl⟩
        have hq : PresentedGroup.mk (rels := relsH4)
            ((FreeGroup.of ((0 : Fin 4) + 1))⁻¹ * FreeGroup.of 0 *
            FreeGroup.of ((0 : Fin 4) + 1) * (FreeGroup.of 0 ^ 2)⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
        have hq' : (PresentedGroup.of (rels := relsH4) 1)⁻¹ *
            PresentedGroup.of (rels := relsH4) 0 *
            PresentedGroup.of (rels := relsH4) 1 *
            (PresentedGroup.of (rels := relsH4) 0 ^ 2)⁻¹ = 1 := by
          simpa [PresentedGroup.of] using hq
        exact mul_inv_eq_one.mp hq'
      apply SemidirectProduct.ext
      · simp only [A, SemidirectProduct.mul_def, SemidirectProduct.inv_left,
          SemidirectProduct.inv_right, inv_one, map_one, MulAut.one_apply, mul_one,
          sq, hrel0, mul_inv_cancel]
      · simp only [A, sq, SemidirectProduct.mul_def, SemidirectProduct.inv_right,
          inv_one, mul_one, one_mul, SemidirectProduct.one_right]
  let toE : G →* H4 ⋊[φAct] Multiplicative (ZMod 4) := PresentedGroup.toGroup hG_rels
  intro ha1
  have hA1 : A = 1 := by
    have := congrArg toE ha1
    simpa [toE] using this
  exact hH4_0_ne1 (congrArg SemidirectProduct.left hA1)

end HigmanConstruction

end OMA.P456123

open OMA.S_mo_456123 OMA.P456123 in
theorem OMA.solution : type_of% @OMA.S_mo_456123.main := by
  intro hrf
  have : Group.ResiduallyFinite G := hrf
  obtain ⟨H, hH_notMem⟩ :=
    Group.exists_finiteIndexNormalSubgroup_notMem (PresentedGroup.of (rels := rels) Gen.a) gen_a_ne_one
  let F := G ⧸ H.toSubgroup
  have : Finite F := Subgroup.finite_quotient_of_finiteIndex
  let π : G →* F := QuotientGroup.mk' H.toSubgroup
  let tF : F := π (PresentedGroup.of Gen.t)
  let aF : F := π (PresentedGroup.of Gen.a)
  have ht4 : tF ^ 4 = 1 := by
    have hrel : PresentedGroup.mk (rels := rels) (FreeGroup.of Gen.t ^ 4) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl rfl))
    have h : (PresentedGroup.of (rels := rels) Gen.t) ^ 4 = 1 := by
      simpa [PresentedGroup.of] using hrel
    simp only [tF, ← map_pow, h, map_one]
  have hrelG : (tF⁻¹ * aF * tF)⁻¹ * aF * (tF⁻¹ * aF * tF) = aF ^ 2 := by
    have hrel : PresentedGroup.mk (rels := rels)
        (((FreeGroup.of Gen.t)⁻¹ * FreeGroup.of Gen.a * FreeGroup.of Gen.t)⁻¹
          * FreeGroup.of Gen.a
          * ((FreeGroup.of Gen.t)⁻¹ * FreeGroup.of Gen.a * FreeGroup.of Gen.t)
          * ((FreeGroup.of Gen.a) ^ 2)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr rfl))
    have h1 : (((PresentedGroup.of (rels := rels) Gen.t)⁻¹ * PresentedGroup.of Gen.a *
          PresentedGroup.of Gen.t)⁻¹ * PresentedGroup.of Gen.a *
          ((PresentedGroup.of Gen.t)⁻¹ * PresentedGroup.of Gen.a * PresentedGroup.of Gen.t) *
          ((PresentedGroup.of Gen.a) ^ 2)⁻¹) = 1 := by
      simpa [PresentedGroup.of] using hrel
    have h2 := congrArg π h1
    simp only [map_mul, map_inv, map_pow, map_one] at h2
    exact mul_inv_eq_one.mp h2
  let x : Fin 4 → F := fun i => (tF ^ i.val)⁻¹ * aF * tF ^ i.val
  have hx_conj : ∀ i : Fin 4, (x (i + 1))⁻¹ * x i * x (i + 1) = x i ^ 2 := by
    intro i
    have hstep : x (i + 1) = tF⁻¹ * x i * tF := by
      fin_cases i
      · change (tF ^ 1)⁻¹ * aF * tF ^ 1 = tF⁻¹ * ((tF ^ 0)⁻¹ * aF * tF ^ 0) * tF
        simp
      · change (tF ^ 2)⁻¹ * aF * tF ^ 2 = tF⁻¹ * ((tF ^ 1)⁻¹ * aF * tF ^ 1) * tF
        simp [pow_succ, mul_assoc]
      · change (tF ^ 3)⁻¹ * aF * tF ^ 3 = tF⁻¹ * ((tF ^ 2)⁻¹ * aF * tF ^ 2) * tF
        simp [pow_succ, mul_assoc]
      · change (tF ^ 0)⁻¹ * aF * tF ^ 0 = tF⁻¹ * ((tF ^ 3)⁻¹ * aF * tF ^ 3) * tF
        have ht3 : tF ^ 3 * tF = 1 := by simpa [pow_succ] using ht4
        have ht3' : tF⁻¹ * (tF ^ 3)⁻¹ = 1 := by
          rw [← mul_inv_rev, ht3, inv_one]
        calc (tF ^ 0)⁻¹ * aF * tF ^ 0 = 1 * aF * 1 := by simp
          _ = (tF⁻¹ * (tF ^ 3)⁻¹) * aF * (tF ^ 3 * tF) := by rw [ht3, ht3']
          _ = tF⁻¹ * ((tF ^ 3)⁻¹ * aF * tF ^ 3) * tF := by simp [mul_assoc]
    rw [hstep]
    have hconj_eq : ∀ k : ℕ,
        ((tF ^ k)⁻¹ * (tF⁻¹ * aF * tF) * tF ^ k)⁻¹ * ((tF ^ k)⁻¹ * aF * tF ^ k) *
          ((tF ^ k)⁻¹ * (tF⁻¹ * aF * tF) * tF ^ k) =
        ((tF ^ k)⁻¹ * aF * tF ^ k) ^ 2 := by
      intro k
      calc ((tF ^ k)⁻¹ * (tF⁻¹ * aF * tF) * tF ^ k)⁻¹ * ((tF ^ k)⁻¹ * aF * tF ^ k) *
              ((tF ^ k)⁻¹ * (tF⁻¹ * aF * tF) * tF ^ k)
          = (tF ^ k)⁻¹ * ((tF⁻¹ * aF * tF)⁻¹ * aF * (tF⁻¹ * aF * tF)) * tF ^ k := by
            simp [mul_assoc]
        _ = (tF ^ k)⁻¹ * (aF ^ 2) * tF ^ k := by rw [hrelG]
        _ = ((tF ^ k)⁻¹ * aF * tF ^ k) ^ 2 := (inv_conj_pow (tF ^ k) aF 2).symm
    have hcomm : tF⁻¹ * ((tF ^ i.val)⁻¹ * aF * tF ^ i.val) * tF =
        (tF ^ i.val)⁻¹ * (tF⁻¹ * aF * tF) * tF ^ i.val := by
      have hc1 : tF⁻¹ * (tF ^ i.val)⁻¹ = (tF ^ i.val)⁻¹ * tF⁻¹ := by
        rw [← inv_pow, ← pow_succ', ← pow_succ]
      have hc2 : tF ^ i.val * tF = tF * tF ^ i.val := by
        rw [← pow_succ, ← pow_succ']
      calc tF⁻¹ * ((tF ^ i.val)⁻¹ * aF * tF ^ i.val) * tF
          = (tF⁻¹ * (tF ^ i.val)⁻¹) * aF * (tF ^ i.val * tF) := by simp [mul_assoc]
        _ = ((tF ^ i.val)⁻¹ * tF⁻¹) * aF * (tF * tF ^ i.val) := by rw [hc1, hc2]
        _ = (tF ^ i.val)⁻¹ * (tF⁻¹ * aF * tF) * tF ^ i.val := by simp [mul_assoc]
    dsimp only [x]
    rw [hcomm]
    exact hconj_eq i.val
  have haF1 : aF = 1 := by
    have h0 := higman_finite_trivial x hx_conj
    simpa [x] using h0
  have hmem : PresentedGroup.of (rels := rels) Gen.a ∈ H := by
    change PresentedGroup.of (rels := rels) Gen.a ∈ H.toSubgroup
    exact (QuotientGroup.eq_one_iff _).mp haF1
  exact hH_notMem hmem
