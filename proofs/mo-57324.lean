import OMAStatements.S_mo_57324

universe u

private lemma hasValue_eq_of_mem_H {F : Type u} [Field F]
    {n d : OMA.S_mo_57324.VarPoly F} {H : Subgroup OMA.S_mo_57324.G}
    (hd0 : d ≠ 0) (hfix : ∀ g : OMA.S_mo_57324.G, g ∈ H ↔ OMA.S_mo_57324.fixesFraction n d g)
    {h : OMA.S_mo_57324.G} (hh : h ∈ H)
    {x₁ x₂ : OMA.S_mo_57324.I → AlgebraicClosure F} (hx : ∀ j, x₂ (h j) = x₁ j)
    {z₁ z₂ : AlgebraicClosure F}
    (hv1 : OMA.S_mo_57324.hasValue n d x₁ z₁) (hv2 : OMA.S_mo_57324.hasValue n d x₂ z₂) :
    z₁ = z₂ := by
  rcases hv1 with ⟨p₁, q₁, hnq1, hq1_ne, hp1⟩
  rcases hv2 with ⟨p₂, q₂, hnq2, hq2_ne, hp2⟩
  have hff : MvPolynomial.rename (fun i => h i) n * d =
      n * MvPolynomial.rename (fun i => h i) d := (hfix h).mp hh
  let σ := MvPolynomial.rename (R := F) (fun i => h i)
  have hσ_eq : σ n * σ q₁ = σ p₁ * σ d := by
    simpa [σ, map_mul] using congr_arg σ hnq1
  have hd_σd : d * σ d ≠ 0 := by
    refine mul_ne_zero hd0 ?_
    intro hzero
    apply hd0
    have hinv := congr_arg (MvPolynomial.rename (R := F) (fun i => h.symm i)) hzero
    dsimp [σ] at hinv
    rw [MvPolynomial.rename_rename] at hinv
    have hid : ((fun i => h.symm i) ∘ fun i => h i) = id := by
      ext x; simp
    rw [hid, MvPolynomial.rename_id] at hinv
    exact hinv
  have hpoly : σ p₁ * q₂ = p₂ * σ q₁ := by
    apply mul_right_cancel₀ hd_σd
    calc (σ p₁ * q₂) * (d * σ d)
        = (σ p₁ * σ d) * (q₂ * d) := by ring
      _ = (σ n * σ q₁) * (q₂ * d) := by rw [hσ_eq]
      _ = (σ n * d) * (σ q₁ * q₂) := by ring
      _ = (n * σ d) * (σ q₁ * q₂) := by rw [hff]
      _ = (n * q₂) * (σ q₁ * σ d) := by ring
      _ = (p₂ * d) * (σ q₁ * σ d) := by rw [hnq2]
      _ = (p₂ * σ q₁) * (d * σ d) := by ring
  let ev₁ := MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x₁
  let ev₂ := MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x₂
  have hev_σ : ∀ f : OMA.S_mo_57324.VarPoly F, ev₂ (σ f) = ev₁ f := by
    intro f
    change MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x₂
        (MvPolynomial.rename (fun i => h i) f) =
      MvPolynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x₁ f
    rw [MvPolynomial.eval₂_rename]
    congr 1
    ext j
    exact hx j
  have hev_eq := congr_arg ev₂ hpoly
  simp only [map_mul, hev_σ] at hev_eq
  rw [hp1, hp2] at hev_eq
  have hq12 : ev₁ q₁ * ev₂ q₂ ≠ 0 := mul_ne_zero hq1_ne hq2_ne
  apply mul_right_cancel₀ hq12
  calc z₁ * (ev₁ q₁ * ev₂ q₂) = z₁ * ev₁ q₁ * ev₂ q₂ := by ring
    _ = z₂ * ev₂ q₂ * ev₁ q₁ := hev_eq
    _ = z₂ * (ev₁ q₁ * ev₂ q₂) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_57324.main := by
  rintro ⟨F, hF, n, d, H, r, T, hd0, hfix, _, hH_trans, _, _, hT⟩
  let ι := algebraMap F (AlgebraicClosure F)
  let P : Polynomial F := Polynomial.X ^ 5 * (Polynomial.X - Polynomial.C 1)
  have hP_deg : P.natDegree = 6 := by
    dsimp [P]
    have hX1 : (Polynomial.X - Polynomial.C (1 : F)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C 1
    have hX5 : (Polynomial.X ^ 5 : Polynomial F).natDegree = 5 :=
      Polynomial.natDegree_X_pow 5
    rw [Polynomial.natDegree_mul (pow_ne_zero 5 Polynomial.X_ne_zero)
      (Polynomial.X_sub_C_ne_zero (1 : F)), hX5, hX1]
  have hP_lead : P.leadingCoeff = 1 := by
    dsimp [P]
    have hmon : (Polynomial.X ^ 5 * (Polynomial.X - Polynomial.C 1) : Polynomial F).Monic :=
      (Polynomial.monic_X_pow 5).mul (Polynomial.monic_X_sub_C 1)
    exact hmon.leadingCoeff
  let a : OMA.S_mo_57324.I → AlgebraicClosure F := fun j => if j = 0 then 1 else 0
  have ha_roots : P.map ι = OMA.S_mo_57324.rootPoly (ι P.leadingCoeff) a := by
    rw [hP_lead, map_one, OMA.S_mo_57324.rootPoly, Polynomial.C_1, one_mul]
    have hprod : (∏ i : OMA.S_mo_57324.I, (Polynomial.X - Polynomial.C (a i))) =
        (Polynomial.X - 1) * Polynomial.X ^ 5 := by
      rw [Fin.prod_univ_six]
      simp [a]
      ring
    rw [hprod]
    dsimp [P]
    simp
    ring
  obtain ⟨hTP_deg, hTTP, hTP_roots⟩ := hT P hP_deg
  obtain ⟨b, hb_val, hb_roots⟩ := hTP_roots a ha_roots
  have hb_const : ∀ i : OMA.S_mo_57324.I, b i = b 0 := by
    intro i
    let k0 : OMA.S_mo_57324.I := (r 0)⁻¹ 0
    let ki : OMA.S_mo_57324.I := (r i)⁻¹ 0
    obtain ⟨h, hh⟩ := hH_trans k0 ki
    refine (hasValue_eq_of_mem_H hd0 hfix h.2 ?_ (hb_val 0) (hb_val i)).symm
    intro j
    dsimp [a]
    have hiff : r i ((h : OMA.S_mo_57324.G) j) = 0 ↔ r 0 j = 0 := by
      constructor <;> intro hj
      · have hj1 : (h : OMA.S_mo_57324.G) j = ki := by
          dsimp [ki]; rw [← hj]; exact ((r i).symm_apply_apply ((h : OMA.S_mo_57324.G) j)).symm
        have hj2 : j = k0 := (h : OMA.S_mo_57324.G).injective (hj1.trans hh.symm)
        rw [hj2]; exact (r 0).apply_symm_apply 0
      · have hj1 : j = k0 := by
          calc j = (r 0)⁻¹ ((r 0) j) := ((r 0).symm_apply_apply j).symm
            _ = k0 := by rw [hj]
        have hj2 : (h : OMA.S_mo_57324.G) j = ki := by rw [hj1, hh]
        rw [hj2]; exact (r i).apply_symm_apply 0
    by_cases h0 : r 0 j = 0
    · have h1 : r i ((h : OMA.S_mo_57324.G) j) = 0 := hiff.mpr h0
      simp [h0, h1]
    · have h1 : r i ((h : OMA.S_mo_57324.G) j) ≠ 0 := fun hc => h0 (hiff.mp hc)
      simp [h0, h1]
  obtain ⟨_, _, hTTP_roots⟩ := hT (T P) hTP_deg
  obtain ⟨c, hc_val, hc_roots⟩ := hTTP_roots b hb_roots
  rw [hTTP] at hc_roots
  have hc_const : ∀ i : OMA.S_mo_57324.I, c i = c 0 := by
    intro i
    refine (hasValue_eq_of_mem_H hd0 hfix (H.one_mem) ?_ (hc_val 0) (hc_val i)).symm
    intro j
    simp [hb_const]
  have hP_pow : P.map ι = (Polynomial.X - Polynomial.C (c 0)) ^ 6 := by
    rw [hc_roots, hP_lead, map_one, OMA.S_mo_57324.rootPoly, Polynomial.C_1, one_mul]
    simp only [hc_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hev0 := congr_arg (Polynomial.eval 0) hP_pow
  have hP0 : (P.map ι).eval 0 = 0 := by
    dsimp [P]
    simp
  rw [hP0] at hev0
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, zero_sub] at hev0
  have hc0 : c 0 = 0 := neg_eq_zero.mp (eq_zero_of_pow_eq_zero hev0.symm)
  have hev1 := congr_arg (Polynomial.eval 1) hP_pow
  have hP1 : (P.map ι).eval 1 = 0 := by
    dsimp [P]
    simp
  rw [hP1, hc0] at hev1
  simp only [Polynomial.eval_pow, Polynomial.eval_X, map_zero, sub_zero, one_pow] at hev1
  exact zero_ne_one hev1
