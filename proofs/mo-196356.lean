import OMAStatements.S_mo_196356

open MeasureTheory OMA.S_mo_196356

private lemma young_conj (ψ : ℝ → ℝ) (x y : ℝ) (hy : conj ψ y ≠ ⊤) :
    x * y ≤ ψ x + (conj ψ y).toReal := by
  have hbot : conj ψ y ≠ ⊥ := by
    have h0 : ((0 * y - ψ 0 : ℝ) : EReal) ≤ conj ψ y :=
      le_iSup (fun t : ℝ => ((t * y - ψ t : ℝ) : EReal)) 0
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h0
  have hle : ((x * y - ψ x : ℝ) : EReal) ≤ ((conj ψ y).toReal : EReal) := by
    rw [EReal.coe_toReal hy hbot]
    exact le_iSup (fun t : ℝ => ((t * y - ψ t : ℝ) : EReal)) x
  rw [EReal.coe_le_coe_iff] at hle
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_196356.main := by
  intro Ω _ μ _ ψ _ _ _ X Y _ _ hXne hYne
  set SX := {c : ℝ | Admissible μ (fun x => (ψ x : EReal)) X c}
  set SY := {c : ℝ | Admissible μ (conj ψ) Y c}
  have hX_nonneg : 0 ≤ orliczNorm μ (fun x => (ψ x : EReal)) X :=
    Real.sInf_nonneg fun _ hc => hc.1.le
  have hY_nonneg : 0 ≤ orliczNorm μ (conj ψ) Y :=
    Real.sInf_nonneg fun _ hc => hc.1.le
  by_cases hInt : Integrable (fun ω => X ω * Y ω) μ
  · have hbound : ∀ c ∈ SX, ∀ d ∈ SY, ∫ ω, X ω * Y ω ∂μ ≤ 2 * c * d := by
      intro c hc d hd
      rcases hc with ⟨hc_pos, _, hc_int, hc_le⟩
      rcases hd with ⟨hd_pos, hd_ne_top, hd_int, hd_le⟩
      have hInt_scaled : Integrable (fun ω => (X ω / c) * (Y ω / d)) μ := by
        have h_eq : (fun ω => (X ω / c) * (Y ω / d)) = fun ω => (c * d)⁻¹ * (X ω * Y ω) := by
          ext ω; ring
        rw [h_eq]
        exact hInt.const_mul _
      have hc_int' : Integrable (fun ω => ψ (X ω / c)) μ := by
        simpa [EReal.toReal_coe] using hc_int
      have hc_le' : ∫ ω, ψ (X ω / c) ∂μ ≤ 1 := by
        simpa [EReal.toReal_coe] using hc_le
      have h_ae : ∀ᵐ ω ∂μ, (X ω / c) * (Y ω / d) ≤ ψ (X ω / c) + (conj ψ (Y ω / d)).toReal := by
        filter_upwards [hd_ne_top] with ω hω
        exact young_conj ψ (X ω / c) (Y ω / d) hω
      have h_int_le :
          ∫ ω, (X ω / c) * (Y ω / d) ∂μ ≤ ∫ ω, ψ (X ω / c) + (conj ψ (Y ω / d)).toReal ∂μ :=
        integral_mono_ae hInt_scaled (hc_int'.add hd_int) h_ae
      have h_lhs :
          ∫ ω, (X ω / c) * (Y ω / d) ∂μ = (c * d)⁻¹ * ∫ ω, X ω * Y ω ∂μ := by
        have h_eq : (fun ω => (X ω / c) * (Y ω / d)) = fun ω => (c * d)⁻¹ * (X ω * Y ω) := by
          ext ω; ring
        rw [h_eq, integral_const_mul]
      have h_rhs :
          ∫ ω, ψ (X ω / c) + (conj ψ (Y ω / d)).toReal ∂μ ≤ 2 := by
        rw [integral_add hc_int' hd_int]
        linarith
      have hcd_pos : 0 < c * d := mul_pos hc_pos hd_pos
      have h_mul : (c * d)⁻¹ * ∫ ω, X ω * Y ω ∂μ ≤ 2 := h_lhs ▸ h_int_le.trans h_rhs
      calc
        ∫ ω, X ω * Y ω ∂μ = (c * d) * ((c * d)⁻¹ * ∫ ω, X ω * Y ω ∂μ) := by
          field_simp [hcd_pos.ne']
        _ ≤ (c * d) * 2 := mul_le_mul_of_nonneg_left h_mul hcd_pos.le
        _ = 2 * c * d := by ring
    have hbound_X : ∀ d ∈ SY, ∫ ω, X ω * Y ω ∂μ ≤ 2 * orliczNorm μ (fun x => (ψ x : EReal)) X * d := by
      intro d hd
      have hd_pos : 0 < d := hd.1
      have hle : (∫ ω, X ω * Y ω ∂μ) / (2 * d) ≤ orliczNorm μ (fun x => (ψ x : EReal)) X := by
        apply le_csInf hXne
        intro c hc
        rw [div_le_iff₀ (by positivity)]
        linarith [hbound c hc d hd]
      rw [div_le_iff₀ (by positivity)] at hle
      linarith
    rcases eq_or_lt_of_le hX_nonneg with hX0 | hX_pos
    · obtain ⟨d, hd⟩ := hYne
      have h0 := hbound_X d hd
      rw [← hX0] at h0 ⊢
      simpa using h0
    · have hle : (∫ ω, X ω * Y ω ∂μ) / (2 * orliczNorm μ (fun x => (ψ x : EReal)) X) ≤
          orliczNorm μ (conj ψ) Y := by
        apply le_csInf hYne
        intro d hd
        rw [div_le_iff₀ (by positivity)]
        linarith [hbound_X d hd]
      rw [div_le_iff₀ (by positivity)] at hle
      linarith
  · rw [integral_undef hInt]
    positivity
