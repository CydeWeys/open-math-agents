import OMAStatements.S_mo_365086

private def σ_of {m : ℕ} (q : Fin m → alternatingGroup (Fin 5)) :
    Equiv.Perm (Fin m × Fin 5) where
  toFun p := (p.1, (q p.1 : Equiv.Perm (Fin 5)) p.2)
  invFun p := (p.1, ((q p.1)⁻¹ : Equiv.Perm (Fin 5)) p.2)
  left_inv p := by simp
  right_inv p := by simp

private lemma σ_of_one {m : ℕ} : σ_of (1 : Fin m → alternatingGroup (Fin 5)) = 1 := by
  ext p <;> rfl

private lemma σ_of_mul {m : ℕ} (q₁ q₂ : Fin m → alternatingGroup (Fin 5)) :
    σ_of (q₁ * q₂) = σ_of q₁ * σ_of q₂ := by
  ext p
  · rfl
  · simp [σ_of]

private def permAut {I : Type} (σ : Equiv.Perm I) : OMA.S_mo_365086.Aut I where
  toFun v i := v (σ⁻¹ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v i := v (σ i)
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp

private def diagAut {I : Type} (z : I → ℂˣ) : OMA.S_mo_365086.Aut I where
  toFun v i := (z i : ℂ) * v i
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' c _ := by ext i; simp [mul_left_comm]
  invFun v i := ((z i)⁻¹ : ℂˣ) * v i
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp

private lemma permAut_one {I : Type} : permAut (1 : Equiv.Perm I) = 1 := by
  ext v i; rfl

private lemma permAut_mul {I : Type} (σ₁ σ₂ : Equiv.Perm I) :
    permAut (σ₁ * σ₂) = permAut σ₁ * permAut σ₂ := by
  ext v i
  simp [permAut, mul_inv_rev]

private lemma diagAut_one {I : Type} : diagAut (1 : I → ℂˣ) = 1 := by
  ext v i; simp [diagAut]

private lemma diagAut_mul {I : Type} (z₁ z₂ : I → ℂˣ) :
    diagAut (z₁ * z₂) = diagAut z₁ * diagAut z₂ := by
  ext v i; simp [diagAut, mul_assoc]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365086.main) := by
  intro hmain
  obtain ⟨c, hc⟩ := hmain 0
  let m := c + 1
  let I := Fin m × Fin 5
  let Q := Fin m → alternatingGroup (Fin 5)
  let φ : Q →* MulAut (I → ℂˣ) :=
    { toFun := fun q =>
        { toFun := fun z i => z ((σ_of q)⁻¹ i)
          invFun := fun z i => z (σ_of q i)
          left_inv := fun z => by ext i; simp
          right_inv := fun z => by ext i; simp
          map_mul' := fun _ _ => rfl }
      map_one' := by
        apply MulEquiv.ext
        intro z
        funext i
        rw [σ_of_one]
        rfl
      map_mul' := fun q₁ q₂ => by
        apply MulEquiv.ext
        intro z
        funext i
        rw [σ_of_mul]
        rfl }
  let G := (I → ℂˣ) ⋊[φ] Q
  let fn : (I → ℂˣ) →* OMA.S_mo_365086.Aut I :=
    { toFun := diagAut
      map_one' := diagAut_one
      map_mul' := diagAut_mul }
  let fg : Q →* OMA.S_mo_365086.Aut I :=
    { toFun := fun q => permAut (σ_of q)
      map_one' := by
        change permAut (σ_of 1) = 1
        rw [σ_of_one, permAut_one]
      map_mul' := fun q₁ q₂ => by
        change permAut (σ_of (q₁ * q₂)) = permAut (σ_of q₁) * permAut (σ_of q₂)
        rw [σ_of_mul, permAut_mul] }
  have hcomp : ∀ q : Q, fn.comp (φ q).toMonoidHom =
      (MulAut.conj (fg q)).toMonoidHom.comp fn := by
    intro q
    ext z v i
    change diagAut (fun i => z ((σ_of q)⁻¹ i)) v i =
      (fg q * diagAut z * (fg q)⁻¹) v i
    have hinv : (fg q)⁻¹ = permAut (σ_of q)⁻¹ := by
      rw [← map_inv]
      change permAut (σ_of q⁻¹) = permAut (σ_of q)⁻¹
      congr 1
    have hmul : (fg q * diagAut z * (fg q)⁻¹) v i =
        (z ((σ_of q)⁻¹ i) : ℂ) * v i := by
      change (permAut (σ_of q)) (diagAut z ((fg q)⁻¹ v)) i = _
      rw [hinv]
      simp [permAut, diagAut]
    rw [hmul]
    rfl
  let r : G →* OMA.S_mo_365086.Aut I := SemidirectProduct.lift fn fg hcomp
  let t : (I → ℂˣ) →* G := SemidirectProduct.inl
  let p : G →* Q := SemidirectProduct.rightHom
  have hr_inj : Function.Injective r := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨z, q⟩ hg
    rw [MonoidHom.mem_ker] at hg
    have heval : ∀ (v : I → ℂ) (i : I),
        (z i : ℂ) * v ((σ_of q)⁻¹ i) = v i := by
      intro v i
      have h := congr_fun (DFunLike.ext_iff.mp hg v) i
      simpa [r, SemidirectProduct.lift, fn, fg, diagAut, permAut] using h
    have hq1 : q = 1 := by
      funext idx
      apply Subtype.ext
      apply Equiv.Perm.ext
      intro j
      let k : I := (idx, j)
      have h := heval (Pi.single k (1 : ℂ) : I → ℂ) (σ_of q k)
      change (z (σ_of q k) : ℂ) * (Pi.single k (1 : ℂ) : I → ℂ) ((σ_of q).symm (σ_of q k)) =
        (Pi.single k (1 : ℂ) : I → ℂ) (σ_of q k) at h
      simp only [Equiv.symm_apply_apply, Pi.single_eq_same, mul_one] at h
      have hne : (z (σ_of q k) : ℂ) ≠ 0 := Units.ne_zero _
      have hsing : (Pi.single k (1 : ℂ) : I → ℂ) (σ_of q k) ≠ 0 := h ▸ hne
      have heq : σ_of q k = k := by
        by_contra hneq
        exact hsing (Pi.single_eq_of_ne hneq _)
      have h2 := congr_arg Prod.snd heq
      simp only [σ_of, k] at h2
      exact h2
    have hz1 : z = 1 := by
      funext k
      have h := heval (fun _ => 1) k
      simp only [mul_one, Units.val_eq_one] at h
      exact h
    rw [Subgroup.mem_bot]
    exact SemidirectProduct.ext hz1 hq1
  have ht_inj : Function.Injective t := SemidirectProduct.inl_injective
  have hp_surj : Function.Surjective p := SemidirectProduct.rightHom_surjective
  have hrange_ker : t.range = p.ker := SemidirectProduct.range_inl_eq_ker_rightHom
  have hw : ∃ w : I → I → ℤ, ∀ (z : I → ℂˣ) (v : I → ℂ) (i : I),
      r (t z) v i = (∏ j : I, ((z j ^ w i j : ℂˣ) : ℂ)) * v i := by
    refine ⟨fun i j => if i = j then 1 else 0, fun z v i => ?_⟩
    have hlhs : r (t z) v i = (z i : ℂ) * v i := by
      change (SemidirectProduct.lift fn fg hcomp (SemidirectProduct.inl z)) v i = _
      rw [SemidirectProduct.lift_inl]
      rfl
    have hprod : (∏ j : I, ((z j ^ (if i = j then (1 : ℤ) else 0) : ℂˣ) : ℂ)) = z i := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hlhs, hprod]
  obtain ⟨A, hAnorm, hAcomm, hAidx, _⟩ :=
    hc I I rfl G Q r t p hr_inj ht_inj hp_surj hrange_ker hw
  have hA_bot : A = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    rw [Subgroup.mem_bot]
    funext idx
    let proj : Q →* alternatingGroup (Fin 5) :=
      { toFun := fun q => q idx
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hproj_surj : Function.Surjective proj := fun x =>
      ⟨Function.update 1 idx x, by simp [proj]⟩
    have hmap_norm : (A.map proj).Normal := Subgroup.Normal.map hAnorm proj hproj_surj
    have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by simp : 5 ≤ Nat.card (Fin 5))
    rcases hsimple.eq_bot_or_eq_top_of_normal (A.map proj) hmap_norm with hbot | htop
    · have ha_mem : a idx ∈ A.map proj := ⟨a, ha, rfl⟩
      rw [hbot, Subgroup.mem_bot] at ha_mem
      exact ha_mem
    · exfalso
      let x₀ : alternatingGroup (Fin 5) := ⟨Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
      let y₀ : alternatingGroup (Fin 5) := ⟨Equiv.swap 0 1 * Equiv.swap 2 3,
        Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
      have hx₀ : x₀ ∈ A.map proj := htop ▸ Subgroup.mem_top x₀
      have hy₀ : y₀ ∈ A.map proj := htop ▸ Subgroup.mem_top y₀
      rcases hx₀ with ⟨ax, hax, hax_eq⟩
      rcases hy₀ with ⟨ay, hay, hay_eq⟩
      have hcomm : proj (ax * ay) = proj (ay * ax) := congr_arg proj (hAcomm ax hax ay hay)
      rw [map_mul, map_mul, hax_eq, hay_eq] at hcomm
      have hne : x₀ * y₀ ≠ y₀ * x₀ := by
        intro heq
        have h0 := congr_arg (fun p : alternatingGroup (Fin 5) => (p : Equiv.Perm (Fin 5)) 0) heq
        revert h0
        decide
      exact hne hcomm
  rw [hA_bot, Subgroup.index_bot] at hAidx
  have hcard5 : 2 ≤ Nat.card (alternatingGroup (Fin 5)) := by
    have hx₀ : (⟨Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩ : alternatingGroup (Fin 5)) ≠ 1 := by
      intro heq
      have h0 := congr_arg (fun p : alternatingGroup (Fin 5) => (p : Equiv.Perm (Fin 5)) 0) heq
      revert h0
      decide
    have : Nontrivial (alternatingGroup (Fin 5)) := ⟨⟨_, 1, hx₀⟩⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hcardQ : Nat.card Q = (Nat.card (alternatingGroup (Fin 5))) ^ m := by
    simp [Q]
  have hpow : c < 2 ^ m := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2))
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpow2 : 2 ^ m ≤ Nat.card Q := by
    rw [hcardQ]
    exact Nat.pow_le_pow_left hcard5 m
  omega
