import OMAStatements.S_mo_499111

open OMA.S_mo_499111
open scoped commutatorElement

private abbrev K := RatFunc (ZMod 2)
private abbrev V := ℤ →₀ K

private noncomputable def t : K := RatFunc.X

private lemma algebraMap_t : algebraMap (Polynomial (ZMod 2)) K Polynomial.X = t := rfl

private lemma t_ne_zero : t ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap (Polynomial (ZMod 2)) K) :=
    RatFunc.algebraMap_injective (ZMod 2)
  have hx : (Polynomial.X : Polynomial (ZMod 2)) = 0 := by
    apply hinj
    rw [RatFunc.algebraMap_X, map_zero]
    exact h
  exact Polynomial.X_ne_zero hx

private lemma t_sub_one_ne_zero : t - 1 ≠ 0 := by
  intro h
  have hinj : Function.Injective (algebraMap (Polynomial (ZMod 2)) K) :=
    RatFunc.algebraMap_injective (ZMod 2)
  have hx : (Polynomial.X - 1 : Polynomial (ZMod 2)) = 0 := by
    apply hinj
    rw [map_sub, RatFunc.algebraMap_X, map_one, map_zero]
    exact h
  exact Polynomial.X_sub_C_ne_zero 1 hx

private lemma t_pow_ne_one {m : ℕ} (hm : 0 < m) : t ^ m ≠ 1 := by
  intro h
  have hinj : Function.Injective (algebraMap (Polynomial (ZMod 2)) K) :=
    RatFunc.algebraMap_injective (ZMod 2)
  have hx : (Polynomial.X : Polynomial (ZMod 2)) ^ m = 1 := by
    apply hinj
    rw [map_pow, RatFunc.algebraMap_X, map_one]
    exact h
  have hdeg := congrArg Polynomial.natDegree hx
  simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at hdeg
  omega

private noncomputable def scaleLin (c : ℤ → K) (hc : ∀ k, c k ≠ 0) : V ≃ₗ[ℤ] V where
  toFun v :=
    ⟨v.support, fun k => c k * v k, fun k => by
      simp [Finsupp.mem_support_iff, hc k]⟩
  invFun v :=
    ⟨v.support, fun k => (c k)⁻¹ * v k, fun k => by
      simp [Finsupp.mem_support_iff, hc k]⟩
  left_inv v := by
    ext k
    change (c k)⁻¹ * (c k * v k) = v k
    rw [← mul_assoc, inv_mul_cancel₀ (hc k), one_mul]
  right_inv v := by
    ext k
    change c k * ((c k)⁻¹ * v k) = v k
    rw [← mul_assoc, mul_inv_cancel₀ (hc k), one_mul]
  map_add' v w := by
    ext k
    change c k * (v k + w k) = c k * v k + c k * w k
    ring
  map_smul' n v := by
    ext k
    change c k * (n • v k) = n • (c k * v k)
    simp [zsmul_eq_mul, mul_left_comm]

private lemma scaleLin_apply (c : ℤ → K) (hc : ∀ k, c k ≠ 0) (v : V) (k : ℤ) :
    scaleLin c hc v k = c k * v k := rfl

private lemma scaleLin_symm_apply (c : ℤ → K) (hc : ∀ k, c k ≠ 0) (v : V) (k : ℤ) :
    (scaleLin c hc).symm v k = (c k)⁻¹ * v k := rfl

private noncomputable def shiftY : V ≃ₗ[ℤ] V where
  toFun v :=
    ⟨v.support.map (Equiv.addRight (1 : ℤ)).toEmbedding, fun k => v (k - 1), fun k => by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight,
        Finsupp.mem_support_iff, ne_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        simpa using hj
      · intro hk
        exact ⟨k - 1, hk, by ring⟩⟩
  invFun v :=
    ⟨v.support.map (Equiv.addRight (-1 : ℤ)).toEmbedding, fun k => v (k + 1), fun k => by
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight,
        Finsupp.mem_support_iff, ne_eq]
      constructor
      · rintro ⟨j, hj, rfl⟩
        simpa using hj
      · intro hk
        exact ⟨k + 1, hk, by ring⟩⟩
  left_inv v := by
    ext k
    change v (k + 1 - 1) = v k
    simp
  right_inv v := by
    ext k
    change v (k - 1 + 1) = v k
    simp
  map_add' v w := by
    ext k
    rfl
  map_smul' n v := by
    ext k
    rfl

private lemma shiftY_apply (v : V) (k : ℤ) : shiftY v k = v (k - 1) := rfl
private lemma shiftY_symm_apply (v : V) (k : ℤ) : shiftY.symm v k = v (k + 1) := rfl

private noncomputable def cX (k : ℤ) : K := (t - 1)⁻¹ * t ^ k

private lemma cX_ne_zero (k : ℤ) : cX k ≠ 0 := by
  dsimp [cX]
  exact mul_ne_zero (inv_ne_zero t_sub_one_ne_zero) (zpow_ne_zero k t_ne_zero)

private noncomputable def opX : V ≃ₗ[ℤ] V := scaleLin cX cX_ne_zero
private noncomputable def opY : V ≃ₗ[ℤ] V := shiftY
private noncomputable def opZ : V ≃ₗ[ℤ] V := scaleLin (fun _ => t) (fun _ => t_ne_zero)

private lemma comm_opX_opY : opX * opY * opX⁻¹ * opY⁻¹ = opZ := by
  ext v k
  change opX (opY (opX.symm (opY.symm v))) k = opZ v k
  dsimp only [opX, opY, opZ]
  rw [scaleLin_apply, shiftY_apply, scaleLin_symm_apply, shiftY_symm_apply, scaleLin_apply]
  have hk : k - 1 + 1 = k := by ring
  rw [hk]
  have hratio : cX k * (cX (k - 1))⁻¹ = t := by
    dsimp [cX]
    rw [mul_inv, inv_inv, zpow_sub₀ t_ne_zero]
    have ht : t ^ (1 : ℤ) = t := zpow_one t
    rw [ht]
    field_simp [t_sub_one_ne_zero, t_ne_zero]
  calc cX k * ((cX (k - 1))⁻¹ * v k) = (cX k * (cX (k - 1))⁻¹) * v k := by ring
    _ = t * v k := by rw [hratio]

private lemma opZ_comm_opX : opZ * opX = opX * opZ := by
  ext v k
  change opZ (opX v) k = opX (opZ v) k
  simp only [opZ, opX, scaleLin_apply]
  ring

private lemma opZ_comm_opY : opZ * opY = opY * opZ := by
  ext v k
  change opZ (opY v) k = opY (opZ v) k
  simp only [opZ, opY, scaleLin_apply, shiftY_apply]

private noncomputable def genFun : Fin 2 → (V ≃ₗ[ℤ] V)
  | 0 => opX
  | 1 => opY

private lemma rels_ok : ∀ r ∈ rels, FreeGroup.lift genFun r = 1 := by
  intro r hr
  simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · simp only [gx, gy, map_commutatorElement, FreeGroup.lift_apply_of, genFun]
    rw [commutatorElement_def, commutatorElement_def, comm_opX_opY, opZ_comm_opX]
    group
  · simp only [gx, gy, map_commutatorElement, FreeGroup.lift_apply_of, genFun]
    rw [commutatorElement_def, commutatorElement_def, comm_opX_opY, opZ_comm_opY]
    group

private noncomputable def ρV : H →* (V ≃ₗ[ℤ] V) :=
  PresentedGroup.toGroup rels_ok

private lemma ρV_z : ρV z = opZ := by
  simp only [ρV, z, map_commutatorElement, PresentedGroup.toGroup.of, genFun]
  exact comm_opX_opY

private lemma z_comm (h : H) : z * h = h * z := by
  have hzx : z * PresentedGroup.of 0 = PresentedGroup.of 0 * z := by
    have hrel : ⁅⁅gx, gy⁆, gx⁆ ∈ rels := by simp [rels]
    have h1 := PresentedGroup.one_of_mem hrel
    simp only [gx, gy, map_commutatorElement] at h1
    change ⁅z, PresentedGroup.of 0⁆ = 1 at h1
    rw [commutatorElement_def] at h1
    calc z * PresentedGroup.of 0 =
          (z * PresentedGroup.of 0 * z⁻¹ * (PresentedGroup.of 0)⁻¹) * (PresentedGroup.of 0 * z) := by
          group
      _ = 1 * (PresentedGroup.of 0 * z) := by rw [h1]
      _ = PresentedGroup.of 0 * z := one_mul _
  have hzy : z * PresentedGroup.of 1 = PresentedGroup.of 1 * z := by
    have hrel : ⁅⁅gx, gy⁆, gy⁆ ∈ rels := by simp [rels]
    have h1 := PresentedGroup.one_of_mem hrel
    simp only [gx, gy, map_commutatorElement] at h1
    change ⁅z, PresentedGroup.of 1⁆ = 1 at h1
    rw [commutatorElement_def] at h1
    calc z * PresentedGroup.of 1 =
          (z * PresentedGroup.of 1 * z⁻¹ * (PresentedGroup.of 1)⁻¹) * (PresentedGroup.of 1 * z) := by
          group
      _ = 1 * (PresentedGroup.of 1 * z) := by rw [h1]
      _ = PresentedGroup.of 1 * z := one_mul _
  have hmem : h ∈ Subgroup.centralizer ({z} : Set H) := by
    refine PresentedGroup.generated_by rels _ ?_ h
    intro j
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    fin_cases j
    · exact hzx
    · exact hzy
  rw [Subgroup.mem_centralizer_iff] at hmem
  exact hmem z (Set.mem_singleton z)

theorem OMA.solution : type_of% @OMA.S_mo_499111.main := by
  let a₀ : V := Finsupp.single 0 1
  let A : AddSubgroup V := AddSubgroup.closure (Set.range fun h : H => ρV h a₀)
  have hA_inv : ∀ (h : H) {b : V}, b ∈ A → ρV h b ∈ A := by
    intro h b hb
    induction hb using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact AddSubgroup.subset_closure ⟨h * g, by simp [map_mul]⟩
    | zero =>
      simp only [map_zero]
      exact A.zero_mem
    | add x y _ _ hx hy =>
      simp only [map_add]
      exact A.add_mem hx hy
    | neg x _ hx =>
      simp only [map_neg]
      exact A.neg_mem hx
  let ρ : H →* (A ≃ₗ[ℤ] A) :=
    { toFun := fun h =>
        { toFun := fun b => ⟨ρV h b.1, hA_inv h b.2⟩
          invFun := fun b => ⟨ρV h⁻¹ b.1, hA_inv h⁻¹ b.2⟩
          left_inv := fun b => by ext; simp [← LinearEquiv.mul_apply]
          right_inv := fun b => by ext; simp
          map_add' := fun x y => by ext; simp
          map_smul' := fun n x => by ext; simp }
      map_one' := by ext b; simp
      map_mul' := fun g h => by ext b; simp }
  refine ⟨A, inferInstance, ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨2, by norm_num, ?_⟩
    ext1
    change (2 : ℕ) • b.1 = 0
    ext k
    simp only [Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_zero, Pi.zero_apply]
    have h2 : (2 : ℕ) • (b.1 k) = b.1 k + b.1 k := two_nsmul _
    rw [h2]
    exact CharTwo.add_self_eq_zero (b.1 k)
  · have ha₀ : a₀ ∈ A := AddSubgroup.subset_closure ⟨1, by simp⟩
    let C : AddSubgroup A := AddSubgroup.closure (Set.range fun h : H => ρ h ⟨a₀, ha₀⟩)
    have hAC : A ≤ C.map A.subtype := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨h, rfl⟩
      exact ⟨ρ h ⟨a₀, ha₀⟩, AddSubgroup.subset_closure ⟨h, rfl⟩, rfl⟩
    refine ⟨⟨a₀, ha₀⟩, ?_⟩
    change C = ⊤
    rw [eq_top_iff]
    rintro ⟨b, hb⟩ _
    obtain ⟨⟨c, hcA⟩, hcC, hcb⟩ := hAC hb
    change c = b at hcb
    subst hcb
    exact hcC
  · intro hfg
    have hchar2 : ∀ b : V, b + b = 0 := fun b => by
      ext k
      exact CharTwo.add_self_eq_zero (b k)
    have hfin : Finite A := by
      classical
      rw [AddGroup.fg_iff_addSubgroup_fg] at hfg
      obtain ⟨S, hS⟩ := hfg
      have hsub : ∀ b ∈ A, ∃ c : S → Bool, b = ∑ x : S, if c x then x.1 else 0 := by
        intro b hb
        have hbS : b ∈ AddSubgroup.closure (S : Set V) := hS.symm ▸ hb
        clear hS hb
        induction hbS using AddSubgroup.closure_induction with
        | mem x hx =>
          refine ⟨fun y => decide (y = ⟨x, hx⟩), ?_⟩
          rw [Finset.sum_eq_single ⟨x, hx⟩]
          · simp
          · intro y _ hy
            simp [hy]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        | zero =>
          refine ⟨fun _ => false, ?_⟩
          simp
        | add x y _ _ hx hy =>
          obtain ⟨c1, rfl⟩ := hx
          obtain ⟨c2, rfl⟩ := hy
          refine ⟨fun z => xor (c1 z) (c2 z), ?_⟩
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          cases h1 : c1 z <;> cases h2 : c2 z <;> simp [h1, h2, hchar2]
        | neg x _ hx =>
          obtain ⟨c1, rfl⟩ := hx
          refine ⟨c1, ?_⟩
          rw [neg_eq_iff_add_eq_zero, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun z _ => ?_
          cases h1 : c1 z <;> simp [hchar2]
      have hset_fin : (A : Set V).Finite := by
        refine (Set.finite_range (fun c : S → Bool => ∑ x : S, if c x then x.1 else 0)).subset ?_
        intro b hb
        obtain ⟨c, rfl⟩ := hsub b hb
        exact ⟨c, rfl⟩
      exact hset_fin.to_subtype
    have hmem_y : ∀ k : ℕ, Finsupp.single (k : ℤ) (1 : K) ∈ A := by
      intro k
      have hyk : (ρV ((PresentedGroup.of 1 : H) ^ k)) a₀ = Finsupp.single (k : ℤ) (1 : K) := by
        induction k with
        | zero => simp [a₀]
        | succ k ih =>
          rw [pow_succ', map_mul, LinearEquiv.mul_apply, ih]
          have h1 : ρV (PresentedGroup.of 1 : H) = opY := by
            simp [ρV, genFun]
          rw [h1]
          ext m
          change opY (Finsupp.single (k : ℤ) (1 : K)) m = Finsupp.single ((k + 1 : ℕ) : ℤ) (1 : K) m
          dsimp only [opY]
          rw [shiftY_apply]
          simp only [Finsupp.single_apply, Nat.cast_add, Nat.cast_one]
          by_cases hm : (k : ℤ) = m - 1
          · have hm' : (k : ℤ) + 1 = m := by linarith
            simp [hm]
          · have hm' : (k : ℤ) + 1 ≠ m := by omega
            simp [hm, hm']
      rw [← hyk]
      exact AddSubgroup.subset_closure ⟨(PresentedGroup.of 1 : H) ^ k, rfl⟩
    let inj : ℕ → A := fun k => ⟨Finsupp.single (k : ℤ) (1 : K), hmem_y k⟩
    have hinj : Function.Injective inj := by
      intro i j hij
      have := congrArg (fun x : A => x.1 (i : ℤ)) hij
      simp only [inj, Finsupp.single_apply, if_true] at this
      by_contra hne
      have hne' : (j : ℤ) ≠ (i : ℤ) := fun h => hne (by exact_mod_cast h.symm)
      rw [if_neg hne'] at this
      exact one_ne_zero this
    exact not_finite_iff_infinite.mpr (Infinite.of_injective inj hinj) hfin
  · rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨m, hm_pos, hm_eq⟩
    have ha₀ : a₀ ∈ A := AddSubgroup.subset_closure ⟨1, by simp⟩
    have happly : ((ρ z ^ m) ⟨a₀, ha₀⟩).1 0 = (⟨a₀, ha₀⟩ : A).1 0 := by
      rw [hm_eq]
      rfl
    have hpow : ∀ r : ℕ, ((ρ z ^ r) ⟨a₀, ha₀⟩).1 = (opZ ^ r) a₀ := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', LinearEquiv.mul_apply, pow_succ', LinearEquiv.mul_apply]
        change ρV z ((ρ z ^ r) ⟨a₀, ha₀⟩).1 = opZ ((opZ ^ r) a₀)
        rw [ih, ρV_z]
    have hopZ : ∀ r : ℕ, (opZ ^ r) a₀ 0 = t ^ r := by
      intro r
      induction r with
      | zero => simp [a₀]
      | succ r ih =>
        rw [pow_succ', LinearEquiv.mul_apply]
        change scaleLin (fun _ => t) (fun _ => t_ne_zero) ((opZ ^ r) a₀) 0 = t ^ (r + 1)
        rw [scaleLin_apply, ih, pow_succ']
    rw [hpow m, hopZ m] at happly
    simp only [a₀, Finsupp.single_apply, if_true] at happly
    exact t_pow_ne_one hm_pos happly
  · have ha₀ : a₀ ∈ A := AddSubgroup.subset_closure ⟨1, by simp⟩
    let B : AddSubgroup A := AddSubgroup.closure (Set.range fun b : A => ρ z b - b)
    have hx_mem : (ρV (PresentedGroup.of 0 : H)) a₀ ∈ A :=
      AddSubgroup.subset_closure ⟨PresentedGroup.of 0, rfl⟩
    have ha₀_in_B : ⟨a₀, ha₀⟩ ∈ B := by
      let bx : A := ⟨ρV (PresentedGroup.of 0 : H) a₀, hx_mem⟩
      have hdiff : ρ z bx - bx = ⟨a₀, ha₀⟩ := by
        ext1
        change ρV z (ρV (PresentedGroup.of 0 : H) a₀) - ρV (PresentedGroup.of 0 : H) a₀ = a₀
        have hrx : ρV (PresentedGroup.of 0 : H) = opX := by simp [ρV, genFun]
        rw [ρV_z, hrx]
        ext k
        simp only [Finsupp.coe_sub, Pi.sub_apply, opZ, opX, scaleLin_apply, a₀,
          Finsupp.single_apply]
        by_cases hk : (0 : ℤ) = k
        · subst hk
          simp only [if_true, cX, zpow_zero, mul_one]
          rw [← sub_one_mul, mul_inv_cancel₀ t_sub_one_ne_zero]
        · simp [hk]
      rw [← hdiff]
      exact AddSubgroup.subset_closure ⟨bx, rfl⟩
    have hB_inv : ∀ (h : H) {b : A}, b ∈ B → ρ h b ∈ B := by
      intro h b hb
      induction hb using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨c, rfl⟩ := hy
        have hcomm : ρ h (ρ z c - c) = ρ z (ρ h c) - ρ h c := by
          rw [map_sub, ← LinearEquiv.mul_apply, ← map_mul, ← z_comm h, map_mul,
            LinearEquiv.mul_apply]
        rw [hcomm]
        exact AddSubgroup.subset_closure ⟨ρ h c, rfl⟩
      | zero =>
        rw [map_zero]
        exact B.zero_mem
      | add x y _ _ hx hy =>
        rw [map_add]
        exact B.add_mem hx hy
      | neg x _ hx =>
        rw [map_neg]
        exact B.neg_mem hx
    have hA_le : A ≤ B.map A.subtype := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨h, rfl⟩
      exact ⟨ρ h ⟨a₀, ha₀⟩, hB_inv h ha₀_in_B, rfl⟩
    have hB_top : B = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨b, hb⟩ _
      obtain ⟨⟨c, hcA⟩, hcB, hcb⟩ := hA_le hb
      change c = b at hcb
      subst hcb
      exact hcB
    change B.index ≠ 0
    rw [hB_top, AddSubgroup.index_top]
    norm_num
