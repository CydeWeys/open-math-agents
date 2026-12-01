import OMAStatements.S_mo_383616

namespace Disproof_mo_383616

open OMA.S_mo_383616

noncomputable def transPerm (t : ℝ) : Equiv.Perm ℝ where
  toFun x := x + t
  invFun x := x - t
  left_inv x := by ring
  right_inv x := by ring

noncomputable def reflPerm (a : ℝ) : Equiv.Perm ℝ where
  toFun x := a - x
  invFun x := a - x
  left_inv x := by ring
  right_inv x := by ring

@[simp]
lemma transPerm_apply (t x : ℝ) : transPerm t x = x + t := rfl

@[simp]
lemma reflPerm_apply (a x : ℝ) : reflPerm a x = a - x := rfl

lemma transPerm_zero : transPerm 0 = 1 := by
  ext x
  simp

lemma transPerm_mul_transPerm (s t : ℝ) : transPerm s * transPerm t = transPerm (s + t) := by
  ext x
  simp
  ring

lemma reflPerm_mul_reflPerm (a b : ℝ) : reflPerm a * reflPerm b = transPerm (a - b) := by
  ext x
  simp
  ring

lemma transPerm_mul_reflPerm (t a : ℝ) : transPerm t * reflPerm a = reflPerm (a + t) := by
  ext x
  simp
  ring

lemma reflPerm_mul_transPerm (a t : ℝ) : reflPerm a * transPerm t = reflPerm (a - t) := by
  ext x
  simp
  ring

lemma transPerm_inv (t : ℝ) : (transPerm t)⁻¹ = transPerm (-t) := by
  ext x
  simp [Equiv.Perm.inv_def, transPerm]
  ring

lemma reflPerm_inv (a : ℝ) : (reflPerm a)⁻¹ = reflPerm a := by
  ext x
  simp [Equiv.Perm.inv_def, reflPerm]

lemma transPerm_pow_apply (d : ℝ) (n : ℕ) (x : ℝ) :
    (transPerm d ^ n) x = x + (n : ℝ) * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, transPerm_apply]
    push_cast
    ring

lemma isPlaneReflection_reflPerm (a : ℝ) : IsPlaneReflection ℝ (reflPerm a) := by
  refine ⟨1, a / 2, by simp, fun x => ?_⟩
  simp only [reflPerm_apply, RCLike.inner_apply, conj_trivial, mul_one, smul_eq_mul]
  ring

lemma mem_closure_refl_classification {w : Equiv.Perm ℝ}
    (hw : w ∈ Subgroup.closure (Set.range reflPerm)) :
    ∃ t : ℝ, w = transPerm t ∨ w = reflPerm t := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩
    exact ⟨a, Or.inr rfl⟩
  | one =>
    exact ⟨0, Or.inl transPerm_zero.symm⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨s, rfl | rfl⟩ <;> rcases ihy with ⟨t, rfl | rfl⟩
    · exact ⟨s + t, Or.inl (transPerm_mul_transPerm s t)⟩
    · exact ⟨t + s, Or.inr (transPerm_mul_reflPerm s t)⟩
    · exact ⟨s - t, Or.inr (reflPerm_mul_transPerm s t)⟩
    · exact ⟨s - t, Or.inl (reflPerm_mul_reflPerm s t)⟩
  | inv x _ ihx =>
    rcases ihx with ⟨t, rfl | rfl⟩
    · exact ⟨-t, Or.inl (transPerm_inv t)⟩
    · exact ⟨t, Or.inr (reflPerm_inv t)⟩

lemma transPerm_mem_closure (t : ℝ) :
    transPerm t ∈ Subgroup.closure (Set.range reflPerm) := by
  have h1 : reflPerm t ∈ Subgroup.closure (Set.range reflPerm) :=
    Subgroup.subset_closure ⟨t, rfl⟩
  have h0 : reflPerm 0 ∈ Subgroup.closure (Set.range reflPerm) :=
    Subgroup.subset_closure ⟨0, rfl⟩
  have hmul : reflPerm t * reflPerm 0 = transPerm t := by
    rw [reflPerm_mul_reflPerm, sub_zero]
  rw [← hmul]
  exact Subgroup.mul_mem _ h1 h0

lemma reflPerm_mem_closure (a : ℝ) :
    reflPerm a ∈ Subgroup.closure (Set.range reflPerm) :=
  Subgroup.subset_closure ⟨a, rfl⟩

lemma eq_reflPerm_of_sq_eq_one_of_ne_one
    {g : Subgroup.closure (Set.range reflPerm)} (hsq : g ^ 2 = 1) (hne : g ≠ 1) :
    ∃ a : ℝ, (g : Equiv.Perm ℝ) = reflPerm a := by
  rcases mem_closure_refl_classification g.2 with ⟨t, ht | ht⟩
  · exfalso
    have h2 : ((g ^ 2 : Subgroup.closure (Set.range reflPerm)) : Equiv.Perm ℝ) 0 = (1 : Equiv.Perm ℝ) 0 := by
      rw [hsq, Subgroup.coe_one]
    have hpow : ((g ^ 2 : Subgroup.closure (Set.range reflPerm)) : Equiv.Perm ℝ) = (g : Equiv.Perm ℝ) ^ 2 := by
      simp
    rw [hpow, ht, transPerm_pow_apply] at h2
    simp only [Nat.cast_ofNat, zero_add, Equiv.Perm.coe_one, id_eq] at h2
    have ht0 : t = 0 := by linarith
    subst ht0
    apply hne
    ext x
    rw [ht, transPerm_zero]
    rfl
  · exact ⟨t, ht⟩

lemma pow_eq_zero_of_involutions_ne
    {g₁ g₂ : Subgroup.closure (Set.range reflPerm)}
    (h1sq : g₁ ^ 2 = 1) (h1ne : g₁ ≠ 1)
    (h2sq : g₂ ^ 2 = 1) (h2ne : g₂ ≠ 1)
    (hne : g₁ ≠ g₂) {n : ℕ} (hpow : (g₁ * g₂) ^ n = 1) : n = 0 := by
  rcases eq_reflPerm_of_sq_eq_one_of_ne_one h1sq h1ne with ⟨a, ha⟩
  rcases eq_reflPerm_of_sq_eq_one_of_ne_one h2sq h2ne with ⟨b, hb⟩
  have hab : a ≠ b := by
    intro h
    apply hne
    ext x
    rw [ha, hb, h]
  have hval : (((g₁ * g₂) ^ n : Subgroup.closure (Set.range reflPerm)) : Equiv.Perm ℝ) 0 =
      (1 : Equiv.Perm ℝ) 0 := by
    rw [hpow, Subgroup.coe_one]
  have hcoe : (((g₁ * g₂) ^ n : Subgroup.closure (Set.range reflPerm)) : Equiv.Perm ℝ) =
      transPerm (a - b) ^ n := by
    simp [ha, hb, reflPerm_mul_reflPerm]
  rw [hcoe, transPerm_pow_apply] at hval
  simp only [zero_add, Equiv.Perm.coe_one, id_eq, mul_eq_zero] at hval
  rcases hval with hn | hsub
  · exact Nat.cast_eq_zero.mp hn
  · exact absurd (sub_eq_zero.mp hsub) hab

abbrev Klein4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

lemma klein4_mul_self (x : Klein4) : x * x = 1 := by
  revert x
  decide

lemma simple_ne_one {B : Type*} {M : CoxeterMatrix B} {W : Type*} [Group W]
    (cs : CoxeterSystem M W) (i : B) : cs.simple i ≠ 1 := by
  intro h
  have hlen := cs.length_simple i
  rw [h, cs.length_one] at hlen
  exact zero_ne_one hlen

lemma exists_two_distinct_simple {B : Type*} {M : CoxeterMatrix B}
    (cs : CoxeterSystem M (Subgroup.closure (Set.range reflPerm))) :
    ∃ i₀ i₁ : B, cs.simple i₀ ≠ cs.simple i₁ := by
  by_contra! hall
  let w0 : Subgroup.closure (Set.range reflPerm) := ⟨reflPerm 0, reflPerm_mem_closure 0⟩
  let w1 : Subgroup.closure (Set.range reflPerm) := ⟨reflPerm 1, reflPerm_mem_closure 1⟩
  have hw0_ne1 : w0 ≠ 1 := by
    intro h
    have hval := congrArg (fun x : Subgroup.closure (Set.range reflPerm) => (x : Equiv.Perm ℝ) 1) h
    simp [w0] at hval
    linarith
  have hw1_ne1 : w1 ≠ 1 := by
    intro h
    have hval := congrArg (fun x : Subgroup.closure (Set.range reflPerm) => (x : Equiv.Perm ℝ) 0) h
    simp [w1] at hval
  have hw0_ne_w1 : w0 ≠ w1 := by
    intro h
    have hval := congrArg (fun x : Subgroup.closure (Set.range reflPerm) => (x : Equiv.Perm ℝ) 0) h
    simp [w0, w1] at hval
  by_cases hB : Nonempty B
  · rcases hB with ⟨i₀⟩
    have hmem : ∀ w : Subgroup.closure (Set.range reflPerm), w = 1 ∨ w = cs.simple i₀ := by
      intro w
      refine cs.simple_induction (p := fun z => z = 1 ∨ z = cs.simple i₀) w ?_ (Or.inl rfl) ?_
      · intro i
        exact Or.inr (hall i i₀)
      · intro u v hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact Or.inl (mul_one 1)
        · exact Or.inr (one_mul _)
        · exact Or.inr (mul_one _)
        · exact Or.inl (cs.simple_mul_simple_self i₀)
    rcases hmem w0 with h | h
    · exact hw0_ne1 h
    · rcases hmem w1 with h' | h'
      · exact hw1_ne1 h'
      · exact hw0_ne_w1 (h.trans h'.symm)
  · have hmem : ∀ w : Subgroup.closure (Set.range reflPerm), w = 1 := by
      intro w
      refine cs.simple_induction (p := fun z => z = 1) w (fun i => False.elim (hB ⟨i⟩)) rfl
        (fun u v hu hv => by rw [hu, hv, mul_one])
    exact hw0_ne1 (hmem w0)

end Disproof_mo_383616

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383616.main) := by
  classical
  intro hmain
  let S : Set (Equiv.Perm ℝ) := Set.range Disproof_mo_383616.reflPerm
  have hS : ∀ r ∈ S, OMA.S_mo_383616.IsPlaneReflection ℝ r := by
    rintro r ⟨a, rfl⟩
    exact Disproof_mo_383616.isPlaneReflection_reflPerm a
  have hcox : IsCoxeterGroup (Subgroup.closure S) := hmain ℝ S hS
  rcases @IsCoxeterGroup.nonempty_system (Subgroup.closure S) _ hcox with ⟨B, M, ⟨cs⟩⟩
  rcases Disproof_mo_383616.exists_two_distinct_simple cs with ⟨i₀, i₁, hi01⟩
  let a0 : Disproof_mo_383616.Klein4 := (Multiplicative.ofAdd 1, 1)
  let a1 : Disproof_mo_383616.Klein4 := (1, Multiplicative.ofAdd 1)
  let f : B → Disproof_mo_383616.Klein4 := fun k =>
    if cs.simple k = cs.simple i₀ then a0
    else if cs.simple k = cs.simple i₁ then a1
    else 1
  have hf : M.IsLiftable f := by
    intro a b
    by_cases hab : cs.simple a = cs.simple b
    · have hfab : f b = f a := by simp [f, hab]
      rw [hfab, Disproof_mo_383616.klein4_mul_self, one_pow]
    · have hM0 : M a b = 0 := Disproof_mo_383616.pow_eq_zero_of_involutions_ne
        (cs.simple_sq a) (Disproof_mo_383616.simple_ne_one cs a)
        (cs.simple_sq b) (Disproof_mo_383616.simple_ne_one cs b)
        hab (cs.simple_mul_simple_pow a b)
      rw [hM0, pow_zero]
  let φ := cs.lift ⟨f, hf⟩
  have htrans : ∀ t : ℝ, φ ⟨Disproof_mo_383616.transPerm t, Disproof_mo_383616.transPerm_mem_closure t⟩ = 1 := by
    intro t
    have hsplit : (⟨Disproof_mo_383616.transPerm t, Disproof_mo_383616.transPerm_mem_closure t⟩ :
        Subgroup.closure S) =
        ⟨Disproof_mo_383616.transPerm (t / 2), Disproof_mo_383616.transPerm_mem_closure (t / 2)⟩ *
        ⟨Disproof_mo_383616.transPerm (t / 2), Disproof_mo_383616.transPerm_mem_closure (t / 2)⟩ := by
      ext x
      simp [Disproof_mo_383616.transPerm_mul_transPerm]
    rw [hsplit, map_mul, Disproof_mo_383616.klein4_mul_self]
  let r0 : Subgroup.closure S := ⟨Disproof_mo_383616.reflPerm 0, Disproof_mo_383616.reflPerm_mem_closure 0⟩
  have himage : ∀ w : Subgroup.closure S, φ w = 1 ∨ φ w = φ r0 := by
    intro w
    rcases Disproof_mo_383616.mem_closure_refl_classification w.2 with ⟨t, ht | ht⟩
    · left
      have hw : w = ⟨Disproof_mo_383616.transPerm t, Disproof_mo_383616.transPerm_mem_closure t⟩ := by
        ext x
        rw [ht]
      rw [hw, htrans t]
    · right
      have hw : w = ⟨Disproof_mo_383616.transPerm t, Disproof_mo_383616.transPerm_mem_closure t⟩ * r0 := by
        ext x
        simp [r0, ht, Disproof_mo_383616.transPerm_mul_reflPerm]
      rw [hw, map_mul, htrans t, one_mul]
  have hφ0 : φ (cs.simple i₀) = a0 := by
    rw [cs.lift_apply_simple hf i₀]
    simp [f]
  have hφ1 : φ (cs.simple i₁) = a1 := by
    rw [cs.lift_apply_simple hf i₁]
    simp [f, hi01.symm]
  have ha0_ne1 : a0 ≠ 1 := by decide
  have ha1_ne1 : a1 ≠ 1 := by decide
  have ha0_ne_a1 : a0 ≠ a1 := by decide
  have hr0_0 : φ r0 = a0 := by
    rcases himage (cs.simple i₀) with h | h
    · exact absurd (hφ0.symm.trans h) ha0_ne1
    · exact h.symm.trans hφ0
  have hr0_1 : φ r0 = a1 := by
    rcases himage (cs.simple i₁) with h | h
    · exact absurd (hφ1.symm.trans h) ha1_ne1
    · exact h.symm.trans hφ1
  exact ha0_ne_a1 (hr0_0.symm.trans hr0_1)
