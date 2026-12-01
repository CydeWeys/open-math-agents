import OMAStatements.S_mo_212368

open IsLocalRing

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212368.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (ResidueField ℤ_[2]) :=
    Finite.of_equiv _ PadicInt.residueField.toEquiv.symm
  have hpow_eq : ∀ k : ℕ,
      maximalIdeal ℤ_[2] ^ k = RingHom.ker (PadicInt.toZModPow (p := 2) k) := by
    intro k
    rw [PadicInt.ker_toZModPow, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
  have hquot_fin : ∀ k : ℕ, Finite (ℤ_[2] ⧸ maximalIdeal ℤ_[2] ^ k) := by
    intro k
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by norm_num)⟩
    have e : (ℤ_[2] ⧸ maximalIdeal ℤ_[2] ^ k) ≃+* ZMod (2 ^ k) :=
      (Ideal.quotEquivOfEq (hpow_eq k)).trans
        (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZModPow k)))
    exact Finite.of_equiv _ e.toEquiv.symm
  let M := OMA.S_mo_212368.TypeModule ℤ_[2] [4, 2]
  have : Finite M := by
    dsimp [M, OMA.S_mo_212368.TypeModule]
    exact Pi.finite
  let N : Submodule ℤ_[2] M := LinearMap.ker (LinearMap.lsmul ℤ_[2] M (4 : ℤ_[2]))
  have hmem_pow : ∀ (k : ℕ) (a : ℤ_[2]),
      a ∈ maximalIdeal ℤ_[2] ^ k ↔ (2 : ℤ_[2]) ^ k ∣ a := by
    intro k a
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_cast
  have htwo_ne : (2 : ℤ_[2]) ≠ 0 := by norm_num
  have hfour_dvd : ∀ a : ℤ_[2],
      (4 : ℤ_[2]) * a ∈ maximalIdeal ℤ_[2] ^ 4 ↔ (2 : ℤ_[2]) ^ 2 ∣ a := by
    intro a
    rw [hmem_pow]
    have h4 : (4 : ℤ_[2]) = (2 : ℤ_[2]) ^ 2 := by norm_num
    have h16 : (2 : ℤ_[2]) ^ 4 = (2 : ℤ_[2]) ^ 2 * (2 : ℤ_[2]) ^ 2 := by ring
    rw [h4, h16, mul_dvd_mul_iff_left (pow_ne_zero 2 htwo_ne)]
  have h4_mem2 : ∀ a : ℤ_[2], (4 : ℤ_[2]) * a ∈ maximalIdeal ℤ_[2] ^ 2 := by
    intro a
    rw [hmem_pow]
    exact ⟨a, by ring⟩
  have h4_mem1 : ∀ a : ℤ_[2], (4 : ℤ_[2]) * a ∈ maximalIdeal ℤ_[2] ^ 1 := by
    intro a
    rw [hmem_pow, pow_one]
    exact ⟨2 * a, by ring⟩
  have hmk_smul_eq_zero : ∀ (I : Ideal ℤ_[2]) (r a : ℤ_[2]),
      (r • Ideal.Quotient.mk I a = 0) ↔ (r * a ∈ I) := by
    intro I r a
    change (r • Submodule.Quotient.mk a : ℤ_[2] ⧸ (I : Submodule ℤ_[2] ℤ_[2])) = 0 ↔ r * a ∈ I
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    rfl
  have hM_type : OMA.S_mo_212368.HasType ℤ_[2] M ([2, 1].map (2 * ·)) :=
    ⟨LinearEquiv.refl ℤ_[2] M⟩
  -- Equivalence N ≃ₗ[ℤ_[2]] TypeModule ℤ_[2] [2, 2]
  have hN_type : OMA.S_mo_212368.HasType ℤ_[2] N ([1, 1].map (2 * ·)) := by
    let mul4 : ℤ_[2] →ₗ[ℤ_[2]] ℤ_[2] ⧸ (maximalIdeal ℤ_[2] ^ 4 : Submodule ℤ_[2] ℤ_[2]) :=
      (maximalIdeal ℤ_[2] ^ 4 : Submodule ℤ_[2] ℤ_[2]).mkQ.comp (LinearMap.lsmul ℤ_[2] ℤ_[2] 4)
    have hker4 : (maximalIdeal ℤ_[2] ^ 2 : Submodule ℤ_[2] ℤ_[2]) ≤ LinearMap.ker mul4 := by
      intro a ha
      rw [LinearMap.mem_ker]
      change Submodule.Quotient.mk ((4 : ℤ_[2]) * a) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change (4 : ℤ_[2]) * a ∈ maximalIdeal ℤ_[2] ^ 4
      rw [hfour_dvd]
      exact (hmem_pow 2 a).mp ha
    let f0 : (ℤ_[2] ⧸ maximalIdeal ℤ_[2] ^ 2) →ₗ[ℤ_[2]] (ℤ_[2] ⧸ maximalIdeal ℤ_[2] ^ 4) :=
      Submodule.liftQ (maximalIdeal ℤ_[2] ^ 2 : Submodule ℤ_[2] ℤ_[2]) mul4 hker4
    let f : OMA.S_mo_212368.TypeModule ℤ_[2] [2, 2] →ₗ[ℤ_[2]] M :=
      { toFun := fun y i =>
          match i with
          | ⟨0, _⟩ => f0 (y 0)
          | ⟨1, _⟩ => y 1
        map_add' := fun y1 y2 => by
          ext i
          fin_cases i
          · exact map_add f0 (y1 0) (y2 0)
          · rfl
        map_smul' := fun c y => by
          ext i
          fin_cases i
          · exact map_smul f0 c (y 0)
          · rfl }
    have hf_mem : ∀ y, f y ∈ N := by
      intro y
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply]
      ext i
      fin_cases i
      · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y 0)
        change (4 : ℤ_[2]) • f0 (y 0) = 0
        rw [← ha]
        change (4 : ℤ_[2]) • Ideal.Quotient.mk (maximalIdeal ℤ_[2] ^ 4) ((4 : ℤ_[2]) * a) = 0
        rw [hmk_smul_eq_zero, hfour_dvd]
        exact (hmem_pow 2 ((4 : ℤ_[2]) * a)).mp (h4_mem2 a)
      · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y 1)
        change (4 : ℤ_[2]) • y 1 = 0
        rw [← hb, hmk_smul_eq_zero]
        exact h4_mem2 b
    let fN : OMA.S_mo_212368.TypeModule ℤ_[2] [2, 2] →ₗ[ℤ_[2]] N :=
      LinearMap.codRestrict N f hf_mem
    have hfN_inj : Function.Injective fN := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      have hy0 : f y = 0 := congrArg Subtype.val hy
      ext i
      fin_cases i <;> dsimp
      · have h0 : f y 0 = 0 := congrFun hy0 0
        change f0 (y 0) = 0 at h0
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y 0)
        rw [← ha] at h0 ⊢
        change f0 (Submodule.Quotient.mk a) = 0 at h0
        change Submodule.Quotient.mk ((4 : ℤ_[2]) * a) = 0 at h0
        rw [Submodule.Quotient.mk_eq_zero] at h0
        change (4 : ℤ_[2]) * a ∈ maximalIdeal ℤ_[2] ^ 4 at h0
        rw [hfour_dvd] at h0
        change Submodule.Quotient.mk a = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact (hmem_pow 2 a).mpr h0
      · exact congrFun hy0 1
    have hfN_surj : Function.Surjective fN := by
      rintro ⟨x, hx⟩
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hx
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x 0)
      have hx0 : ((4 : ℤ_[2]) • x) 0 = 0 := congrFun hx 0
      change (4 : ℤ_[2]) • x 0 = 0 at hx0
      rw [← ha, hmk_smul_eq_zero] at hx0
      change (4 : ℤ_[2]) * a ∈ maximalIdeal ℤ_[2] ^ 4 at hx0
      rw [hfour_dvd] at hx0
      rcases hx0 with ⟨a', ha'⟩
      have ha4 : a = (4 : ℤ_[2]) * a' := by
        rw [ha']
        ring
      let y : OMA.S_mo_212368.TypeModule ℤ_[2] [2, 2] := fun i =>
        match i with
        | ⟨0, _⟩ => Ideal.Quotient.mk (maximalIdeal ℤ_[2] ^ 2) a'
        | ⟨1, _⟩ => x 1
      refine ⟨y, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · change f0 (Ideal.Quotient.mk (maximalIdeal ℤ_[2] ^ 2) a') = x 0
        rw [← ha]
        change Submodule.Quotient.mk ((4 : ℤ_[2]) * a') = Submodule.Quotient.mk a
        rw [ha4]
      · rfl
    exact ⟨(LinearEquiv.ofBijective fN ⟨hfN_inj, hfN_surj⟩).symm⟩
  -- Equivalence M ⧸ N ≃ₗ[ℤ_[2]] TypeModule ℤ_[2] [2]
  have hMN_type : OMA.S_mo_212368.HasType ℤ_[2] (M ⧸ N) ([1].map (2 * ·)) := by
    have hle : (maximalIdeal ℤ_[2] ^ 4 : Submodule ℤ_[2] ℤ_[2]) ≤
        (maximalIdeal ℤ_[2] ^ 2 : Submodule ℤ_[2] ℤ_[2]) :=
      Ideal.pow_le_pow_right (by norm_num)
    let g0 : (ℤ_[2] ⧸ maximalIdeal ℤ_[2] ^ 4) →ₗ[ℤ_[2]] (ℤ_[2] ⧸ maximalIdeal ℤ_[2] ^ 2) :=
      Submodule.factor hle
    let g : M →ₗ[ℤ_[2]] OMA.S_mo_212368.TypeModule ℤ_[2] [2] :=
      { toFun := fun x i =>
          match i with
          | ⟨0, _⟩ => g0 (x 0)
        map_add' := fun x1 x2 => by
          ext i
          fin_cases i
          exact map_add g0 (x1 0) (x2 0)
        map_smul' := fun c x => by
          ext i
          fin_cases i
          exact map_smul g0 c (x 0) }
    have hg_surj : Function.Surjective g := by
      intro z
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (z 0)
      let x : M := fun i =>
        match i with
        | ⟨0, _⟩ => Ideal.Quotient.mk (maximalIdeal ℤ_[2] ^ 4) a
        | ⟨1, _⟩ => 0
      refine ⟨x, ?_⟩
      ext i
      fin_cases i
      dsimp
      rw [← ha]
      rfl
    have hg_ker : LinearMap.ker g = N := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.lsmul_apply]
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x 0)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (x 1)
      constructor
      · intro hx
        have h0 : g x 0 = 0 := congrFun hx 0
        change g0 (x 0) = 0 at h0
        rw [← ha] at h0
        change Submodule.Quotient.mk a = 0 at h0
        rw [Submodule.Quotient.mk_eq_zero] at h0
        change a ∈ maximalIdeal ℤ_[2] ^ 2 at h0
        rw [hmem_pow] at h0
        ext i
        fin_cases i
        · change (4 : ℤ_[2]) • x 0 = 0
          rw [← ha, hmk_smul_eq_zero]
          change (4 : ℤ_[2]) * a ∈ maximalIdeal ℤ_[2] ^ 4
          rw [hfour_dvd]
          exact h0
        · change (4 : ℤ_[2]) • x 1 = 0
          rw [← hb, hmk_smul_eq_zero]
          exact h4_mem2 b
      · intro hx
        have hx0 : ((4 : ℤ_[2]) • x) 0 = 0 := congrFun hx 0
        change (4 : ℤ_[2]) • x 0 = 0 at hx0
        rw [← ha, hmk_smul_eq_zero] at hx0
        change (4 : ℤ_[2]) * a ∈ maximalIdeal ℤ_[2] ^ 4 at hx0
        rw [hfour_dvd] at hx0
        ext i
        fin_cases i
        change g0 (x 0) = 0
        rw [← ha]
        change Submodule.Quotient.mk a = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact (hmem_pow 2 a).mpr hx0
    exact ⟨(Submodule.quotEquivOfEq _ _ hg_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective g hg_surj)⟩
  have hpart21 : OMA.S_mo_212368.IsPartition [2, 1] := by
    refine ⟨?_, ?_⟩ <;> decide
  have hpart11 : OMA.S_mo_212368.IsPartition [1, 1] := by
    refine ⟨?_, ?_⟩ <;> decide
  have hpart1 : OMA.S_mo_212368.IsPartition [1] := by
    refine ⟨?_, ?_⟩ <;> decide
  obtain ⟨L, hL, _, hLN⟩ := hmain ℤ_[2] M N [2, 1] [1, 1] [1] 2
    hpart21 hpart11 hpart1 (by norm_num) hM_type hN_type hMN_type
  obtain ⟨eL⟩ := hL
  have h4_L : ∀ y : OMA.S_mo_212368.TypeModule ℤ_[2] [2, 1], (4 : ℤ_[2]) • y = 0 := by
    intro y
    ext i
    fin_cases i
    · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y 0)
      change (4 : ℤ_[2]) • y 0 = 0
      rw [← ha, hmk_smul_eq_zero]
      exact h4_mem2 a
    · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y 1)
      change (4 : ℤ_[2]) • y 1 = 0
      rw [← hb, hmk_smul_eq_zero]
      exact h4_mem1 b
  have hLN_le : L ≤ N := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply]
    have h0 : eL ((4 : ℤ_[2]) • ⟨x, hx⟩) = 0 := by
      rw [map_smul, h4_L]
    have h1 : (4 : ℤ_[2]) • (⟨x, hx⟩ : L) = 0 := eL.injective (by simpa using h0)
    exact congrArg Subtype.val h1
  have hcomap : N.comap L.subtype = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact hLN_le x.2
  have hsub : Subsingleton (L ⧸ N.comap L.subtype) :=
    Submodule.Quotient.subsingleton_iff.mpr (by rw [hcomap])
  obtain ⟨eLN⟩ := hLN
  have hsub1 : Subsingleton (OMA.S_mo_212368.TypeModule ℤ_[2] [1]) :=
    eLN.symm.toEquiv.subsingleton
  have heq : (0 : OMA.S_mo_212368.TypeModule ℤ_[2] [1]) = fun _ => 1 :=
    Subsingleton.elim _ _
  have h01 : (0 : ℤ_[2] ⧸ maximalIdeal ℤ_[2] ^ 1) = 1 :=
    congrFun heq 0
  have hone : (1 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] ^ 1 := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (1 : ℤ_[2] ⧸ maximalIdeal ℤ_[2] ^ 1) = 0
    exact h01.symm
  rw [pow_one] at hone
  exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).ne_top
    ((IsLocalRing.maximalIdeal ℤ_[2]).eq_top_iff_one.mpr hone)
