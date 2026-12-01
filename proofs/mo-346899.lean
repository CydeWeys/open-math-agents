import OMAStatements.S_mo_346899

/-!
# Lie subalgebra as the intersection of the subalgebra and the Lie subalgebra

Source: https://mathoverflow.net/questions/346899
-/

namespace OMA.P_mo_346899

local instance (A : Type*) [Ring A] : LieRing A := LieRing.ofAssociativeRing

section PBW

variable {k : Type*} {L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
variable {I : Type*} [LinearOrder I] (b : Module.Basis I k L)

private def monDeg (μ : I →₀ ℕ) : ℕ := μ.sum (fun _ c => c)

private lemma monDeg_zero : monDeg (0 : I →₀ ℕ) = 0 := by
  simp [monDeg]

private lemma monDeg_single_add (α : I) (μ : I →₀ ℕ) :
    monDeg (Finsupp.single α 1 + μ) = monDeg μ + 1 := by
  classical
  simp only [monDeg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  omega

private lemma monDeg_sub_single {β : I} {μ : I →₀ ℕ} (hβ : β ∈ μ.support) :
    monDeg (μ - Finsupp.single β 1) + 1 = monDeg μ := by
  classical
  have h1 : 1 ≤ μ β := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hβ))
  have heq : Finsupp.single β 1 + (μ - Finsupp.single β 1) = μ := by
    ext γ
    by_cases hγ : γ = β
    · subst hγ; simp [h1]
    · simp [hγ]
  conv_rhs => rw [← heq]
  rw [monDeg_single_add]

private lemma eq_zero_of_monDeg_eq_zero {μ : I →₀ ℕ} (h : monDeg μ = 0) : μ = 0 := by
  classical
  ext α
  by_contra hne
  have hmem : α ∈ μ.support := Finsupp.mem_support_iff.mpr hne
  have hpos : 0 < monDeg μ := by
    rw [← monDeg_sub_single hmem]
    omega
  omega

private abbrev Poly (k I : Type*) [Field k] := (I →₀ ℕ) →₀ k

private noncomputable def mulX (k : Type*) [Field k] (α : I) : Poly k I →ₗ[k] Poly k I :=
  Finsupp.lmapDomain k k (fun μ => Finsupp.single α 1 + μ)

private lemma mulX_single (α : I) (μ : I →₀ ℕ) (c : k) :
    mulX k α (Finsupp.single μ c) = Finsupp.single (Finsupp.single α 1 + μ) c := by
  simp [mulX, Finsupp.lmapDomain_apply]

private def inDegLE (d : ℕ) (p : Poly k I) : Prop :=
  ∀ μ ∈ p.support, monDeg μ ≤ d

private lemma inDegLE_zero (d : ℕ) : inDegLE (k := k) (I := I) d 0 := by
  intro μ hμ; simp at hμ

private lemma inDegLE_add {d : ℕ} {p q : Poly k I} (hp : inDegLE d p) (hq : inDegLE d q) :
    inDegLE d (p + q) := by
  classical
  intro μ hμ
  rcases Finset.mem_union.mp (Finsupp.support_add hμ) with h | h
  · exact hp μ h
  · exact hq μ h

private lemma inDegLE_smul {d : ℕ} (c : k) {p : Poly k I} (hp : inDegLE d p) :
    inDegLE d (c • p) := by
  intro μ hμ
  exact hp μ (Finsupp.support_smul hμ)

private lemma inDegLE_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {p : Poly k I} (hp : inDegLE d₁ p) :
    inDegLE d₂ p :=
  fun μ hμ => (hp μ hμ).trans h

private lemma inDegLE_single {d : ℕ} {μ : I →₀ ℕ} (c : k) (h : monDeg μ ≤ d) :
    inDegLE d (Finsupp.single μ c) := by
  intro ν hν
  obtain rfl : ν = μ := Finset.mem_singleton.mp (Finsupp.support_single_subset hν)
  exact h

private noncomputable def rhoFrom (act : I → (I →₀ ℕ) → Poly k I) :
    L →ₗ[k] Poly k I →ₗ[k] Poly k I :=
  b.constr k (fun α => Finsupp.linearCombination k (act α))

private lemma rhoFrom_basis (act : I → (I →₀ ℕ) → Poly k I) (α : I) (μ : I →₀ ℕ) :
    rhoFrom b act (b α) (Finsupp.single μ 1) = act α μ := by
  simp [rhoFrom]

private lemma inDegLE_rhoFrom {act : I → (I →₀ ℕ) → Poly k I} {d e : ℕ} (hed : e ≤ d)
    (hact : ∀ α μ, monDeg μ ≤ d → inDegLE (monDeg μ + 1) (act α μ))
    (v : L) {p : Poly k I} (hp : inDegLE e p) :
    inDegLE (e + 1) (rhoFrom b act v p) := by
  classical
  have hlin : ∀ α, inDegLE (e + 1) (Finsupp.linearCombination k (act α) p) := by
    intro α
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_induction _ _ (fun _ _ => inDegLE_add) (inDegLE_zero _) ?_
    intro μ hμ
    refine inDegLE_smul _ (inDegLE_mono ?_ (hact α μ ((hp μ hμ).trans hed)))
    exact Nat.succ_le_succ (hp μ hμ)
  rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_induction _ _ (fun _ _ => inDegLE_add) (inDegLE_zero _) ?_
  intro α _
  refine inDegLE_smul _ ?_
  simpa [rhoFrom] using hlin α

private lemma rhoFrom_congr {act₁ act₂ : I → (I →₀ ℕ) → Poly k I} {d : ℕ}
    (h : ∀ α μ, monDeg μ ≤ d → act₁ α μ = act₂ α μ)
    (v : L) {p : Poly k I} (hp : inDegLE d p) :
    rhoFrom b act₁ v p = rhoFrom b act₂ v p := by
  classical
  have hlin : ∀ α, Finsupp.linearCombination k (act₁ α) p =
      Finsupp.linearCombination k (act₂ α) p := by
    intro α
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [h α μ (hp μ hμ)]
  rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [rhoFrom, hlin α]

private structure PBWStep (k : Type*) {L I : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder I] (b : Module.Basis I k L) (d : ℕ) where
  act : I → (I →₀ ℕ) → Poly k I
  case_zero : ∀ α, act α 0 = Finsupp.single (Finsupp.single α 1) 1
  case_le : ∀ α μ, μ ≠ 0 → monDeg μ ≤ d → (∀ β ∈ μ.support, α ≤ β) →
    act α μ = Finsupp.single (Finsupp.single α 1 + μ) 1
  case_gt : ∀ α μ (hμ : μ ≠ 0), monDeg μ ≤ d →
    let β := μ.support.min' (Finsupp.support_nonempty_iff.mpr hμ)
    β < α →
    let ν := μ - Finsupp.single β 1
    act α μ = mulX k β (Finsupp.single (Finsupp.single α 1 + ν) 1) +
      rhoFrom b act (b β) (act α ν - Finsupp.single (Finsupp.single α 1 + ν) 1) +
      rhoFrom b act ⁅b α, b β⁆ (Finsupp.single ν 1)
  lead : ∀ α μ, monDeg μ ≤ d →
    inDegLE (monDeg μ) (act α μ - Finsupp.single (Finsupp.single α 1 + μ) 1)

private lemma lead_deg {d : ℕ} (S : PBWStep k b d) (α : I) (μ : I →₀ ℕ) (hμ : monDeg μ ≤ d) :
    inDegLE (monDeg μ + 1) (S.act α μ) := by
  have h1 := S.lead α μ hμ
  have h2 := inDegLE_single (k := k) (I := I) (μ := Finsupp.single α 1 + μ) (1 : k)
    (by rw [monDeg_single_add])
  have heq : S.act α μ =
      (S.act α μ - Finsupp.single (Finsupp.single α 1 + μ) 1) +
        Finsupp.single (Finsupp.single α 1 + μ) 1 := (sub_add_cancel _ _).symm
  rw [heq]
  exact inDegLE_add (inDegLE_mono (Nat.le_succ _) h1) h2

private noncomputable def pbwStepZero : PBWStep k b 0 where
  act α _ := Finsupp.single (Finsupp.single α 1) 1
  case_zero α := rfl
  case_le α μ hμ hd _ := by
    exfalso; exact hμ (eq_zero_of_monDeg_eq_zero (Nat.le_zero.mp hd))
  case_gt α μ hμ hd := by
    exfalso; exact hμ (eq_zero_of_monDeg_eq_zero (Nat.le_zero.mp hd))
  lead α μ hd := by
    obtain rfl := eq_zero_of_monDeg_eq_zero (Nat.le_zero.mp hd)
    simp [inDegLE_zero]

private noncomputable def pbwActSucc (d : ℕ) (S : PBWStep k b d) (α : I) (μ : I →₀ ℕ) : Poly k I :=
  if hd : monDeg μ ≤ d then S.act α μ
  else if hμ : μ ≠ 0 then
    let β := μ.support.min' (Finsupp.support_nonempty_iff.mpr hμ)
    if β < α then
      let ν := μ - Finsupp.single β 1
      mulX k β (Finsupp.single (Finsupp.single α 1 + ν) 1) +
        rhoFrom b S.act (b β) (S.act α ν - Finsupp.single (Finsupp.single α 1 + ν) 1) +
        rhoFrom b S.act ⁅b α, b β⁆ (Finsupp.single ν 1)
    else Finsupp.single (Finsupp.single α 1 + μ) 1
  else Finsupp.single (Finsupp.single α 1) 1

private lemma pbwActSucc_agree (d : ℕ) (S : PBWStep k b d) (α : I) (μ : I →₀ ℕ)
    (h : monDeg μ ≤ d) : pbwActSucc b d S α μ = S.act α μ :=
  dif_pos h

private lemma pbwActSucc_lead (d : ℕ) (S : PBWStep k b d) (α : I) (μ : I →₀ ℕ)
    (hμ : monDeg μ ≤ d + 1) :
    inDegLE (monDeg μ) (pbwActSucc b d S α μ - Finsupp.single (Finsupp.single α 1 + μ) 1) := by
  classical
  by_cases hd : monDeg μ ≤ d
  · rw [pbwActSucc_agree b d S α μ hd]; exact S.lead α μ hd
  · have hne : μ ≠ 0 := by
      intro hz; subst hz; exact hd (by rw [monDeg_zero]; omega)
    have hdeg : monDeg μ = d + 1 := by omega
    simp only [pbwActSucc, dif_neg hd, dif_pos hne]
    split_ifs with hlt
    · set β := μ.support.min' (Finsupp.support_nonempty_iff.mpr hne)
      set ν := μ - Finsupp.single β 1
      have hβmem : β ∈ μ.support := Finset.min'_mem _ _
      have hνdeg : monDeg ν = d := by
        have h := monDeg_sub_single hβmem
        change monDeg ν + 1 = monDeg μ at h
        omega
      have hmul : mulX k β (Finsupp.single (Finsupp.single α 1 + ν) 1) =
          Finsupp.single (Finsupp.single α 1 + μ) 1 := by
        rw [mulX_single]
        congr 1
        have h1 : 1 ≤ μ β := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hβmem))
        ext γ
        by_cases hγ : γ = β
        · subst hγ; simp [ν]; omega
        · simp [ν, hγ]
      rw [hmul, add_assoc, add_sub_cancel_left]
      refine inDegLE_add ?_ ?_
      · have hw := S.lead α ν (le_of_eq hνdeg)
        have hres := inDegLE_rhoFrom b (le_of_eq hνdeg) (lead_deg b S) (b β) hw
        rwa [hνdeg, ← hdeg] at hres
      · have hνin : inDegLE d (Finsupp.single ν (1 : k)) := inDegLE_single 1 (le_of_eq hνdeg)
        have hres := inDegLE_rhoFrom b (le_refl d) (lead_deg b S) ⁅b α, b β⁆ hνin
        rwa [← hdeg] at hres
    · simp [inDegLE_zero]

private lemma pbwActSucc_case_zero (d : ℕ) (S : PBWStep k b d) (α : I) :
    pbwActSucc b d S α 0 = Finsupp.single (Finsupp.single α 1) 1 := by
  rw [pbwActSucc_agree b d S α 0 (by rw [monDeg_zero]; omega)]
  exact S.case_zero α

private lemma pbwActSucc_case_le (d : ℕ) (S : PBWStep k b d) (α : I) (μ : I →₀ ℕ)
    (hμ : μ ≠ 0) (hdeg : monDeg μ ≤ d + 1) (hle : ∀ β ∈ μ.support, α ≤ β) :
    pbwActSucc b d S α μ = Finsupp.single (Finsupp.single α 1 + μ) 1 := by
  by_cases hd : monDeg μ ≤ d
  · rw [pbwActSucc_agree b d S α μ hd]; exact S.case_le α μ hμ hd hle
  · simp only [pbwActSucc, dif_neg hd, dif_pos hμ]
    have hnotlt : ¬ (μ.support.min' (Finsupp.support_nonempty_iff.mpr hμ) < α) :=
      not_lt.mpr (hle _ (Finset.min'_mem _ _))
    rw [if_neg hnotlt]

private lemma pbwActSucc_case_gt (d : ℕ) (S : PBWStep k b d) (α : I) (μ : I →₀ ℕ)
    (hμ : μ ≠ 0) (hdeg : monDeg μ ≤ d + 1) :
    let β := μ.support.min' (Finsupp.support_nonempty_iff.mpr hμ)
    β < α →
    let ν := μ - Finsupp.single β 1
    pbwActSucc b d S α μ = mulX k β (Finsupp.single (Finsupp.single α 1 + ν) 1) +
      rhoFrom b (pbwActSucc b d S) (b β)
        (pbwActSucc b d S α ν - Finsupp.single (Finsupp.single α 1 + ν) 1) +
      rhoFrom b (pbwActSucc b d S) ⁅b α, b β⁆ (Finsupp.single ν 1) := by
  intro β hlt
  dsimp only
  have hβmem : μ.support.min' (Finsupp.support_nonempty_iff.mpr hμ) ∈ μ.support :=
    Finset.min'_mem _ _
  have hνdeg : monDeg (μ - Finsupp.single (μ.support.min'
      (Finsupp.support_nonempty_iff.mpr hμ)) 1) ≤ d := by
    have h := monDeg_sub_single hβmem
    omega
  have h1 : rhoFrom b S.act (b β)
        (S.act α (μ - Finsupp.single β 1) -
          Finsupp.single (Finsupp.single α 1 + (μ - Finsupp.single β 1)) 1) =
      rhoFrom b (pbwActSucc b d S) (b β)
        (pbwActSucc b d S α (μ - Finsupp.single β 1) -
          Finsupp.single (Finsupp.single α 1 + (μ - Finsupp.single β 1)) 1) := by
    rw [pbwActSucc_agree b d S α _ hνdeg]
    exact (rhoFrom_congr b (pbwActSucc_agree b d S) _
      (inDegLE_mono hνdeg (S.lead α _ hνdeg))).symm
  have h2 : rhoFrom b S.act ⁅b α, b β⁆ (Finsupp.single (μ - Finsupp.single β 1) 1) =
      rhoFrom b (pbwActSucc b d S) ⁅b α, b β⁆ (Finsupp.single (μ - Finsupp.single β 1) 1) :=
    (rhoFrom_congr b (pbwActSucc_agree b d S) _ (inDegLE_single 1 hνdeg)).symm
  by_cases hd : monDeg μ ≤ d
  · have hS := S.case_gt α μ hμ hd hlt
    dsimp only at hS
    rw [pbwActSucc_agree b d S α μ hd, hS, h1, h2]
  · conv_lhs => rw [pbwActSucc, dif_neg hd, dif_pos hμ, if_pos hlt]
    change mulX k β (Finsupp.single (Finsupp.single α 1 + (μ - Finsupp.single β 1)) 1) +
        rhoFrom b S.act (b β)
          (S.act α (μ - Finsupp.single β 1) -
            Finsupp.single (Finsupp.single α 1 + (μ - Finsupp.single β 1)) 1) +
        rhoFrom b S.act ⁅b α, b β⁆ (Finsupp.single (μ - Finsupp.single β 1) 1) = _
    rw [h1, h2]

private noncomputable def pbwStepSucc (d : ℕ) (S : PBWStep k b d) : PBWStep k b (d + 1) where
  act := pbwActSucc b d S
  case_zero := pbwActSucc_case_zero b d S
  case_le := pbwActSucc_case_le b d S
  case_gt := pbwActSucc_case_gt b d S
  lead := pbwActSucc_lead b d S

private noncomputable def pbwStepSeq : ∀ d : ℕ, PBWStep k b d
  | 0 => pbwStepZero b
  | d + 1 => pbwStepSucc b d (pbwStepSeq d)

private lemma pbwStepSeq_agree (d e : ℕ) (hde : d ≤ e) (α : I) (μ : I →₀ ℕ) (hμ : monDeg μ ≤ d) :
    (pbwStepSeq b e).act α μ = (pbwStepSeq b d).act α μ := by
  induction e with
  | zero =>
      obtain rfl := Nat.le_zero.mp hde
      rfl
  | succ e ih =>
      rcases Nat.lt_or_eq_of_le hde with hlt | rfl
      · have hle : d ≤ e := Nat.lt_succ_iff.mp hlt
        have he : monDeg μ ≤ e := hμ.trans hle
        change pbwActSucc b e (pbwStepSeq b e) α μ = (pbwStepSeq b d).act α μ
        rw [pbwActSucc_agree b e (pbwStepSeq b e) α μ he, ih hle]
      · rfl

private noncomputable def pbwAct (α : I) (μ : I →₀ ℕ) : Poly k I :=
  (pbwStepSeq b (monDeg μ)).act α μ

private noncomputable def pbwRho : L →ₗ[k] Poly k I →ₗ[k] Poly k I :=
  rhoFrom b (pbwAct b)

private lemma pbwAct_eq_step {d : ℕ} {α : I} {μ : I →₀ ℕ} (hμ : monDeg μ ≤ d) :
    pbwAct b α μ = (pbwStepSeq b d).act α μ :=
  (pbwStepSeq_agree b (monDeg μ) d hμ α μ (le_refl _)).symm

private lemma pbwRho_basis (α : I) (μ : I →₀ ℕ) :
    pbwRho b (b α) (Finsupp.single μ 1) = pbwAct b α μ :=
  rhoFrom_basis b (pbwAct b) α μ

private lemma pbwAct_zero (α : I) :
    pbwAct b α 0 = Finsupp.single (Finsupp.single α 1) 1 :=
  (pbwStepSeq b 0).case_zero α

private lemma pbwAct_le {α : I} {μ : I →₀ ℕ} (hμ : μ ≠ 0) (hle : ∀ β ∈ μ.support, α ≤ β) :
    pbwAct b α μ = Finsupp.single (Finsupp.single α 1 + μ) 1 :=
  (pbwStepSeq b (monDeg μ)).case_le α μ hμ (le_refl _) hle

private lemma pbwAct_gt {α : I} {μ : I →₀ ℕ} (hμ : μ ≠ 0)
    (hlt : μ.support.min' (Finsupp.support_nonempty_iff.mpr hμ) < α) :
    let β := μ.support.min' (Finsupp.support_nonempty_iff.mpr hμ)
    let ν := μ - Finsupp.single β 1
    pbwAct b α μ = pbwRho b (b β) (pbwAct b α ν) +
      pbwRho b ⁅b α, b β⁆ (Finsupp.single ν 1) := by
  intro β ν
  set d := monDeg μ
  have hβmem : β ∈ μ.support := Finset.min'_mem _ _
  have hνdeg : monDeg ν ≤ d := by
    have h := monDeg_sub_single hβmem
    change monDeg ν + 1 = monDeg μ at h
    omega
  have hstep := (pbwStepSeq b d).case_gt α μ hμ (le_refl d) hlt
  change (pbwStepSeq b d).act α μ = _
  rw [hstep]
  have hlead_ν : inDegLE d ((pbwStepSeq b d).act α ν - Finsupp.single (Finsupp.single α 1 + ν) 1) :=
    inDegLE_mono hνdeg ((pbwStepSeq b d).lead α ν hνdeg)
  have hcongr1 : rhoFrom b (pbwStepSeq b d).act (b β)
        ((pbwStepSeq b d).act α ν - Finsupp.single (Finsupp.single α 1 + ν) 1) =
      pbwRho b (b β) (pbwAct b α ν - Finsupp.single (Finsupp.single α 1 + ν) 1) := by
    rw [pbwAct_eq_step b hνdeg]
    exact rhoFrom_congr b (fun γ τ hτ => (pbwAct_eq_step b hτ).symm) (b β) hlead_ν
  have hcongr2 : rhoFrom b (pbwStepSeq b d).act ⁅b α, b β⁆ (Finsupp.single ν 1) =
      pbwRho b ⁅b α, b β⁆ (Finsupp.single ν 1) :=
    rhoFrom_congr b (fun γ τ hτ => (pbwAct_eq_step b hτ).symm) ⁅b α, b β⁆
      (inDegLE_single 1 hνdeg)
  rw [hcongr1, hcongr2]
  have hle_αβ : ∀ γ ∈ (Finsupp.single α 1 + ν).support, β ≤ γ := by
    classical
    intro γ hγ
    rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h1 | h2
    · obtain rfl : γ = α := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
      exact le_of_lt hlt
    · exact Finset.min'_le _ _ (Finsupp.support_tsub h2)
  have hne_αν : Finsupp.single α 1 + ν ≠ 0 := by
    intro h0
    have := congrArg (fun f : I →₀ ℕ => f α) h0
    simp at this
  have hmulβ : mulX k β (Finsupp.single (Finsupp.single α 1 + ν) 1) =
      pbwRho b (b β) (Finsupp.single (Finsupp.single α 1 + ν) 1) := by
    rw [mulX_single, pbwRho_basis, pbwAct_le b hne_αν hle_αβ]
  rw [hmulβ, add_assoc]
  conv_lhs =>
    rw [← add_assoc (pbwRho b (b β) (Finsupp.single (Finsupp.single α 1 + ν) 1))]
    rw [← map_add (pbwRho b (b β)), add_sub_cancel]

private lemma pbwAct_lead (α : I) (μ : I →₀ ℕ) :
    inDegLE (monDeg μ) (pbwAct b α μ - Finsupp.single (Finsupp.single α 1 + μ) 1) :=
  (pbwStepSeq b (monDeg μ)).lead α μ (le_refl _)

private lemma pbwRho_comm_of_single {d : ℕ}
    (hsingle : ∀ μ : I →₀ ℕ, monDeg μ ≤ d →
      ∀ α γ : I, pbwRho b (b α) (pbwRho b (b γ) (Finsupp.single μ 1)) -
        pbwRho b (b γ) (pbwRho b (b α) (Finsupp.single μ 1)) =
        pbwRho b ⁅b α, b γ⁆ (Finsupp.single μ 1))
    {p : Poly k I} (hp : inDegLE d p) (α γ : I) :
    pbwRho b (b α) (pbwRho b (b γ) p) - pbwRho b (b γ) (pbwRho b (b α) p) =
      pbwRho b ⁅b α, b γ⁆ p := by
  classical
  rw [← p.sum_single, Finsupp.sum]
  simp only [map_sum, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hsm : Finsupp.single μ (p μ) = p μ • Finsupp.single μ (1 : k) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsm]
  simp only [map_smul, LinearMap.smul_apply, ← smul_sub]
  rw [hsingle μ (hp μ hμ) α γ]

private lemma pbwRho_comm_basis_of_comm {p : Poly k I}
    (h : ∀ α γ, pbwRho b (b α) (pbwRho b (b γ) p) - pbwRho b (b γ) (pbwRho b (b α) p) =
      pbwRho b ⁅b α, b γ⁆ p)
    (u v : L) :
    pbwRho b u (pbwRho b v p) - pbwRho b v (pbwRho b u p) = pbwRho b ⁅u, v⁆ p := by
  classical
  have hl : ∀ (u' : L) (γ : I),
      pbwRho b u' (pbwRho b (b γ) p) - pbwRho b (b γ) (pbwRho b u' p) =
        pbwRho b ⁅u', b γ⁆ p := by
    intro u' γ
    rw [← b.linearCombination_repr u', Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_lie]
    simp only [smul_lie, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← smul_sub, h α γ]
  rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, lie_sum]
  simp only [lie_smul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← smul_sub, hl u γ]

private lemma pbwRho_step_any {μ : I →₀ ℕ} (hμ : μ ≠ 0) :
    let β := μ.support.min' (Finsupp.support_nonempty_iff.mpr hμ)
    let ν := μ - Finsupp.single β 1
    ∀ u : L, pbwRho b u (Finsupp.single μ 1) =
      pbwRho b (b β) (pbwRho b u (Finsupp.single ν 1)) +
        pbwRho b ⁅u, b β⁆ (Finsupp.single ν 1) := by
  classical
  intro β ν
  have hbasis : ∀ δ : I, pbwRho b (b δ) (Finsupp.single μ 1) =
      pbwRho b (b β) (pbwRho b (b δ) (Finsupp.single ν 1)) +
        pbwRho b ⁅b δ, b β⁆ (Finsupp.single ν 1) := by
    intro δ
    have hβmem : β ∈ μ.support := Finset.min'_mem _ _
    have hμeq : Finsupp.single β 1 + ν = μ := by
      have h1 : 1 ≤ μ β := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hβmem))
      ext γ
      by_cases hγ : γ = β
      · subst hγ; simp [ν, h1]
      · simp [ν, hγ]
    rcases lt_trichotomy δ β with hlt | rfl | hgt
    · have hleμ : ∀ γ ∈ μ.support, δ ≤ γ := fun γ hγ =>
        le_of_lt (lt_of_lt_of_le hlt (Finset.min'_le _ _ hγ))
      have hleν : ∀ γ ∈ ν.support, δ ≤ γ := fun γ hγ =>
        hleμ γ (Finsupp.support_tsub hγ)
      have hδ1 : Finsupp.single δ 1 + ν ≠ 0 := by
        intro h0
        have := congrArg (fun f : I →₀ ℕ => f δ) h0
        simp at this
      have hmin : (Finsupp.single δ 1 + ν).support.min'
          (Finsupp.support_nonempty_iff.mpr hδ1) = δ := by
        refine le_antisymm ?_ ?_
        · exact Finset.min'_le _ _ (by simp)
        · refine Finset.le_min' _ _ _ fun γ hγ => ?_
          rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h1 | h2
          · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
            exact le_refl _
          · exact hleν γ h2
      have hgt' := pbwAct_gt b hδ1 (by rw [hmin]; exact hlt)
      rw [hmin] at hgt'
      dsimp only at hgt'
      have hνback : Finsupp.single δ 1 + ν - Finsupp.single δ 1 = ν := by
        ext γ; simp
      rw [hνback] at hgt'
      have hlhs : pbwRho b (b δ) (Finsupp.single μ 1) =
          Finsupp.single (Finsupp.single δ 1 + μ) 1 := by
        rw [pbwRho_basis, pbwAct_le b hμ hleμ]
      have hνact : pbwRho b (b δ) (Finsupp.single ν 1) =
          Finsupp.single (Finsupp.single δ 1 + ν) 1 := by
        rw [pbwRho_basis]
        by_cases hν0 : ν = 0
        · simp [hν0, pbwAct_zero]
        · exact pbwAct_le b hν0 hleν
      rw [hlhs, hνact, pbwRho_basis, hgt']
      have heq_supp : Finsupp.single δ 1 + μ = Finsupp.single δ 1 + (Finsupp.single β 1 + ν) := by
        rw [← hμeq]
      rw [heq_supp, ← lie_skew (b β) (b δ), map_neg, LinearMap.neg_apply, neg_add_cancel_right]
      by_cases hν0 : ν = 0
      · rw [hν0, pbwAct_zero, pbwRho_basis, pbwAct_le b (by
          intro h0; have := congrArg (fun f : I →₀ ℕ => f β) h0; simp at this)
          (fun γ hγ => by
            obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)
            exact le_of_lt hlt), add_zero]
      · have hleνβ : ∀ γ ∈ ν.support, β ≤ γ := fun γ hγ =>
          Finset.min'_le _ _ (Finsupp.support_tsub hγ)
        have hβν : Finsupp.single β 1 + ν ≠ 0 := by
          intro h0; have := congrArg (fun f : I →₀ ℕ => f β) h0; simp at this
        have hle_βν_δ : ∀ γ ∈ (Finsupp.single β 1 + ν).support, δ ≤ γ := fun γ hγ => by
          rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h1 | h2
          · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
            exact le_of_lt hlt
          · exact hleν γ h2
        rw [pbwAct_le b hν0 hleνβ, pbwRho_basis, pbwAct_le b hβν hle_βν_δ]
    · rw [lie_self, map_zero, LinearMap.zero_apply, add_zero]
      have hleμ : ∀ γ ∈ μ.support, β ≤ γ := fun γ hγ => Finset.min'_le _ _ hγ
      have hleν : ∀ γ ∈ ν.support, β ≤ γ := fun γ hγ => hleμ γ (Finsupp.support_tsub hγ)
      rw [pbwRho_basis, pbwAct_le b hμ hleμ, pbwRho_basis]
      by_cases hν0 : ν = 0
      · rw [hν0, pbwAct_zero, pbwRho_basis, pbwAct_le b (by
          intro h0; have := congrArg (fun f : I →₀ ℕ => f β) h0; simp at this)
          (fun γ hγ => by
            obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)
            exact le_refl _)]
        congr 1; rw [← hμeq, hν0, add_zero]
      · rw [pbwAct_le b hν0 hleν, pbwRho_basis, pbwAct_le b (by
          intro h0; have := congrArg (fun f : I →₀ ℕ => f β) h0; simp at this)
          (fun γ hγ => by
            rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h1 | h2
            · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
              exact le_refl _
            · exact hleν γ h2)]
        congr 1; rw [← hμeq]
    · rw [pbwRho_basis, pbwAct_gt b hμ hgt, pbwRho_basis]
  intro u
  rw [← b.linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_lie]
  simp only [smul_lie, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [← smul_add, hbasis δ]

private lemma poly_comb {G : Type*} [AddCommGroup G]
    {P₁ P₂ A₁ A₂ B₁ B₂ R₁ R₂ R₃ : G}
    (hP : P₁ - P₂ = R₁) (hA : A₁ - A₂ = R₂) (hB : B₁ - B₂ = R₃) :
    (P₁ + A₁ + B₁) - (P₂ + B₂ + A₂) = R₁ + (R₂ + R₃) := by
  rw [← hP, ← hA, ← hB]
  abel

private lemma sub_eq_neg_swap {G : Type*} [AddCommGroup G] (x y : G) : x - y = -(y - x) := by abel

private lemma pbwRho_jacobi_ind :
    ∀ d : ℕ, ∀ p : Poly k I, inDegLE d p →
      ∀ α γ : I, pbwRho b (b α) (pbwRho b (b γ) p) - pbwRho b (b γ) (pbwRho b (b α) p) =
        pbwRho b ⁅b α, b γ⁆ p := by
  classical
  intro d
  induction d with
  | zero =>
      intro p hp
      refine pbwRho_comm_of_single b (fun μ hμ α γ => ?_) hp
      obtain rfl := eq_zero_of_monDeg_eq_zero (Nat.le_zero.mp hμ)
      have hgt_case : ∀ a c : I, c < a →
          pbwRho b (b a) (pbwRho b (b c) (Finsupp.single 0 1)) -
            pbwRho b (b c) (pbwRho b (b a) (Finsupp.single 0 1)) =
            pbwRho b ⁅b a, b c⁆ (Finsupp.single 0 1) := by
        intro a c hca
        have hc1 : Finsupp.single c (1 : ℕ) ≠ (0 : I →₀ ℕ) := by
          intro h0; have := congrArg (fun f : I →₀ ℕ => f c) h0; simp at this
        have hmin : (Finsupp.single c (1 : ℕ)).support.min'
            (Finsupp.support_nonempty_iff.mpr hc1) = c := by
          refine le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr (by simp))) ?_
          refine Finset.le_min' _ _ _ fun δ hδ => ?_
          obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hδ)
          exact le_refl _
        have hgt' := pbwAct_gt b hc1 (by rw [hmin]; exact hca)
        rw [hmin] at hgt'
        dsimp only at hgt'
        have hsub0 : (Finsupp.single c (1 : ℕ) - Finsupp.single c (1 : ℕ) : I →₀ ℕ) = 0 :=
          tsub_self _
        rw [hsub0] at hgt'
        rw [pbwRho_basis, pbwAct_zero, pbwRho_basis, hgt', pbwRho_basis, pbwAct_zero,
          add_sub_cancel_left]
      rcases lt_trichotomy α γ with hlt | rfl | hgt
      · have h := hgt_case γ α hlt
        rw [sub_eq_neg_swap, h, ← LinearMap.neg_apply, ← map_neg (pbwRho b), lie_skew]
      · simp
      · exact hgt_case α γ hgt
  | succ d ih =>
      intro p hp
      refine pbwRho_comm_of_single b (fun μ hμ α γ => ?_) hp
      by_cases hd : monDeg μ ≤ d
      · exact ih (Finsupp.single μ 1) (inDegLE_single 1 hd) α γ
      · have hne : μ ≠ 0 := by
          intro hz; subst hz; exact hd (by rw [monDeg_zero]; omega)
        have hgt_case : ∀ a c : I, c < a →
            pbwRho b (b a) (pbwRho b (b c) (Finsupp.single μ 1)) -
              pbwRho b (b c) (pbwRho b (b a) (Finsupp.single μ 1)) =
              pbwRho b ⁅b a, b c⁆ (Finsupp.single μ 1) := by
          intro a c hca
          set β := μ.support.min' (Finsupp.support_nonempty_iff.mpr hne)
          set ν := μ - Finsupp.single β 1
          have hβmem : β ∈ μ.support := Finset.min'_mem _ _
          have hνdeg : monDeg ν ≤ d := by
            have h := monDeg_sub_single hβmem
            change monDeg ν + 1 = monDeg μ at h
            omega
          by_cases hcβ : c ≤ β
          · have hleμ : ∀ δ ∈ μ.support, c ≤ δ := fun δ hδ =>
              hcβ.trans (Finset.min'_le _ _ hδ)
            have hcμ : Finsupp.single c 1 + μ ≠ 0 := by
              intro h0; have := congrArg (fun f : I →₀ ℕ => f c) h0; simp at this
            have hmin : (Finsupp.single c 1 + μ).support.min'
                (Finsupp.support_nonempty_iff.mpr hcμ) = c := by
              refine le_antisymm (Finset.min'_le _ _ (by simp)) ?_
              refine Finset.le_min' _ _ _ fun δ hδ => ?_
              rcases Finset.mem_union.mp (Finsupp.support_add hδ) with h1 | h2
              · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
                exact le_refl _
              · exact hleμ δ h2
            have hgt' := pbwAct_gt b hcμ (by rw [hmin]; exact hca)
            rw [hmin] at hgt'
            dsimp only at hgt'
            have hsub : Finsupp.single c 1 + μ - Finsupp.single c 1 = μ := by ext δ; simp
            rw [hsub] at hgt'
            rw [pbwRho_basis, pbwAct_le b hne hleμ, pbwRho_basis, hgt', pbwRho_basis,
              add_sub_cancel_left]
          · have hβc : β < c := not_le.mp hcβ
            have hβa : β < a := hβc.trans hca
            have hswap_act : ∀ x t : I, β < x → β < t →
                pbwRho b (b x) (pbwRho b (b β) (pbwAct b t ν)) -
                  pbwRho b (b β) (pbwRho b (b x) (pbwAct b t ν)) =
                  pbwRho b ⁅b x, b β⁆ (pbwAct b t ν) := by
              intro x t hβx hβt
              set w := pbwAct b t ν - Finsupp.single (Finsupp.single t 1 + ν) 1
              have hw_deg : inDegLE d w := inDegLE_mono hνdeg (pbwAct_lead b t ν)
              have hw_comm := ih w hw_deg x β
              have hsplit : pbwAct b t ν = Finsupp.single (Finsupp.single t 1 + ν) 1 + w :=
                (add_sub_cancel _ _).symm
              have htν : Finsupp.single t 1 + ν ≠ 0 := by
                intro h0; have := congrArg (fun f : I →₀ ℕ => f t) h0; simp at this
              have hle_tν : ∀ δ ∈ (Finsupp.single t 1 + ν).support, β ≤ δ := by
                intro δ hδ
                rcases Finset.mem_union.mp (Finsupp.support_add hδ) with h1 | h2
                · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
                  exact le_of_lt hβt
                · exact Finset.min'_le _ _ (Finsupp.support_tsub h2)
              have hβtν : Finsupp.single β 1 + (Finsupp.single t 1 + ν) ≠ 0 := by
                intro h0; have := congrArg (fun f : I →₀ ℕ => f β) h0; simp at this
              have hmin_β : (Finsupp.single β 1 + (Finsupp.single t 1 + ν)).support.min'
                  (Finsupp.support_nonempty_iff.mpr hβtν) = β := by
                refine le_antisymm (Finset.min'_le _ _ (Finsupp.mem_support_iff.mpr (by simp))) ?_
                refine Finset.le_min' _ _ _ fun δ hδ => ?_
                rcases Finset.mem_union.mp (Finsupp.support_add hδ) with h1 | h2
                · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
                  exact le_refl _
                · exact hle_tν δ h2
              have hgt_x := pbwAct_gt b hβtν (by rw [hmin_β]; exact hβx)
              rw [hmin_β] at hgt_x
              dsimp only at hgt_x
              have hsub_β : Finsupp.single β 1 + (Finsupp.single t 1 + ν) - Finsupp.single β 1 =
                  Finsupp.single t 1 + ν := by ext δ; simp
              rw [hsub_β] at hgt_x
              have hlead_comm :
                  pbwRho b (b x) (pbwRho b (b β) (Finsupp.single (Finsupp.single t 1 + ν) 1)) -
                    pbwRho b (b β) (pbwRho b (b x) (Finsupp.single (Finsupp.single t 1 + ν) 1)) =
                    pbwRho b ⁅b x, b β⁆ (Finsupp.single (Finsupp.single t 1 + ν) 1) := by
                rw [pbwRho_basis, pbwAct_le b htν hle_tν, pbwRho_basis, hgt_x, pbwRho_basis,
                  add_sub_cancel_left]
              rw [hsplit]
              simp only [map_add, LinearMap.add_apply]
              have hrw : ∀ A B C D E F : Poly k I,
                  (A + B) - (C + D) = E + F ↔
                    (A - C) + (B - D) = E + F := by
                intro A B C D E F; abel_nf
              rw [hrw, hlead_comm, hw_comm]
            have hih_ν : ∀ u v : L,
                pbwRho b u (pbwRho b v (Finsupp.single ν 1)) -
                  pbwRho b v (pbwRho b u (Finsupp.single ν 1)) =
                  pbwRho b ⁅u, v⁆ (Finsupp.single ν 1) :=
              pbwRho_comm_basis_of_comm b (ih (Finsupp.single ν 1) (inDegLE_single 1 hνdeg))
            have hcμ := pbwAct_gt b hne hβc
            have haμ := pbwAct_gt b hne hβa
            have hrhs := pbwRho_step_any b hne ⁅b a, b c⁆
            rw [pbwRho_basis, pbwRho_basis, hcμ, haμ, hrhs]
            simp only [map_add]
            have h1 := hswap_act a c hβa hβc
            have h2 := hswap_act c a hβc hβa
            have h1' : pbwRho b (b a) (pbwRho b (b β) (pbwAct b c ν)) =
                pbwRho b (b β) (pbwRho b (b a) (pbwAct b c ν)) +
                  pbwRho b ⁅b a, b β⁆ (pbwAct b c ν) := by rw [← h1]; abel
            have h2' : pbwRho b (b c) (pbwRho b (b β) (pbwAct b a ν)) =
                pbwRho b (b β) (pbwRho b (b c) (pbwAct b a ν)) +
                  pbwRho b ⁅b c, b β⁆ (pbwAct b a ν) := by rw [← h2]; abel
            rw [h1', h2']
            have hJ_ac : pbwRho b (b a) (pbwAct b c ν) - pbwRho b (b c) (pbwAct b a ν) =
                pbwRho b ⁅b a, b c⁆ (Finsupp.single ν 1) := by
              rw [← pbwRho_basis b c ν, ← pbwRho_basis b a ν]
              exact hih_ν (b a) (b c)
            have hJ_aβ_c : pbwRho b ⁅b a, b β⁆ (pbwAct b c ν) -
                pbwRho b (b c) (pbwRho b ⁅b a, b β⁆ (Finsupp.single ν 1)) =
                pbwRho b ⁅⁅b a, b β⁆, b c⁆ (Finsupp.single ν 1) := by
              rw [← pbwRho_basis b c ν]
              exact hih_ν ⁅b a, b β⁆ (b c)
            have hJ_cβ_a : pbwRho b (b a) (pbwRho b ⁅b c, b β⁆ (Finsupp.single ν 1)) -
                pbwRho b ⁅b c, b β⁆ (pbwAct b a ν) =
                pbwRho b ⁅b a, ⁅b c, b β⁆⁆ (Finsupp.single ν 1) := by
              rw [← pbwRho_basis b a ν]
              exact hih_ν (b a) ⁅b c, b β⁆
            have hjac : ⁅⁅b a, b c⁆, b β⁆ = ⁅⁅b a, b β⁆, b c⁆ + ⁅b a, ⁅b c, b β⁆⁆ := by
              have h0' := lie_jacobi (b a) (b c) (b β)
              have ha1 : ⁅b c, ⁅b β, b a⁆⁆ = ⁅⁅b a, b β⁆, b c⁆ := by
                rw [← lie_skew ⁅b a, b β⁆ (b c), ← lie_skew (b a) (b β), lie_neg, neg_neg]
              have ha2 : ⁅b β, ⁅b a, b c⁆⁆ = -⁅⁅b a, b c⁆, b β⁆ :=
                (lie_skew (b β) ⁅b a, b c⁆).symm
              rw [ha1, ha2, add_neg_eq_zero] at h0'
              rw [← h0', add_comm]
            have hP : pbwRho b (b β) (pbwRho b (b a) (pbwAct b c ν)) -
                pbwRho b (b β) (pbwRho b (b c) (pbwAct b a ν)) =
                pbwRho b (b β) (pbwRho b ⁅b a, b c⁆ (Finsupp.single ν 1)) := by
              rw [← map_sub, hJ_ac]
            refine (poly_comb hP hJ_aβ_c hJ_cβ_a).trans ?_
            congr 1
            rw [← LinearMap.add_apply, ← map_add, ← hjac]
        rcases lt_trichotomy α γ with hlt | rfl | hgt
        · have h := hgt_case γ α hlt
          rw [sub_eq_neg_swap, h, ← LinearMap.neg_apply, ← map_neg (pbwRho b), lie_skew]
        · simp
        · exact hgt_case α γ hgt

private lemma pbwRho_jacobi (u v : L) (p : Poly k I) :
    pbwRho b u (pbwRho b v p) - pbwRho b v (pbwRho b u p) = pbwRho b ⁅u, v⁆ p := by
  classical
  set d := p.support.sup monDeg
  have hp : inDegLE d p := fun μ hμ => Finset.le_sup (f := monDeg) hμ
  exact pbwRho_comm_basis_of_comm b (pbwRho_jacobi_ind b d p hp) u v

private noncomputable def pbwLieHom : L →ₗ⁅k⁆ Module.End k (Poly k I) :=
  { pbwRho b with
    map_lie' := fun {u v} => by
      apply LinearMap.ext
      intro p
      exact (pbwRho_jacobi b u v p).symm }

private noncomputable def listToFinsupp : List I → I →₀ ℕ
  | [] => 0
  | α :: l => Finsupp.single α 1 + listToFinsupp l

private lemma listToFinsupp_inj {l₁ l₂ : List I}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (heq : listToFinsupp l₁ = listToFinsupp l₂) : l₁ = l₂ := by
  classical
  have hcount : ∀ l : List I, ∀ x : I, listToFinsupp l x = l.count x := by
    intro l x
    induction l with
    | nil => simp [listToFinsupp]
    | cons a t ih =>
        simp [listToFinsupp, List.count_cons, ih]
        by_cases hax : a = x <;> simp [hax, add_comm]
  have hperm : l₁.Perm l₂ := by
    rw [List.perm_iff_count]
    intro x
    rw [← hcount l₁ x, ← hcount l₂ x, heq]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) h₁ h₂

private lemma pbw_lift_sorted_prod (l : List I) (hl : l.Pairwise (· ≤ ·)) :
    (UniversalEnvelopingAlgebra.lift k (pbwLieHom b)
      (l.map (UniversalEnvelopingAlgebra.ι k ∘ b)).prod) (Finsupp.single 0 1) =
      Finsupp.single (listToFinsupp l) 1 := by
  induction l with
  | nil => simp [listToFinsupp]
  | cons α l ih =>
      have hl' := hl.of_cons
      have hprod : ((α :: l).map (UniversalEnvelopingAlgebra.ι k ∘ b)).prod =
          UniversalEnvelopingAlgebra.ι k (b α) *
            (l.map (UniversalEnvelopingAlgebra.ι k ∘ b)).prod := by
        simp [List.prod_cons]
      rw [hprod, map_mul, Module.End.mul_apply, ih hl', UniversalEnvelopingAlgebra.lift_ι_apply]
      change pbwRho b (b α) (Finsupp.single (listToFinsupp l) 1) =
        Finsupp.single (Finsupp.single α 1 + listToFinsupp l) 1
      rw [pbwRho_basis]
      by_cases hl0 : listToFinsupp l = 0
      · rw [hl0, pbwAct_zero, add_zero]
      · have hle : ∀ β ∈ (listToFinsupp l).support, α ≤ β := by
          intro β hβ
          have hmem : β ∈ l := by
            clear hl hprod ih hl0
            induction l with
            | nil => simp [listToFinsupp] at hβ
            | cons a t iht =>
                simp only [listToFinsupp] at hβ
                rcases Finset.mem_union.mp (Finsupp.support_add hβ) with h1 | h2
                · obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
                  simp
                · exact List.mem_cons_of_mem _ (iht hl'.of_cons h2)
          exact List.rel_of_pairwise_cons hl hmem
        exact pbwAct_le b hl0 hle

private lemma pbw_linearIndependent :
    LinearIndependent k
      (fun l : { l : List I // l.Pairwise (· ≤ ·) } =>
        (l.1.map (UniversalEnvelopingAlgebra.ι k ∘ b)).prod) := by
  let eval1 : Module.End k (Poly k I) →ₗ[k] Poly k I :=
    { toFun := fun f => f (Finsupp.single 0 1)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  let Φ : UniversalEnvelopingAlgebra k L →ₗ[k] Poly k I :=
    eval1.comp (UniversalEnvelopingAlgebra.lift k (pbwLieHom b)).toLinearMap
  have hlin : LinearIndependent k
      (fun l : { l : List I // l.Pairwise (· ≤ ·) } =>
        Φ (l.1.map (UniversalEnvelopingAlgebra.ι k ∘ b)).prod) := by
    have hcomp : (fun l : { l : List I // l.Pairwise (· ≤ ·) } =>
        Φ (l.1.map (UniversalEnvelopingAlgebra.ι k ∘ b)).prod) =
        (fun l : { l : List I // l.Pairwise (· ≤ ·) } =>
          (Finsupp.basisSingleOne : Module.Basis (I →₀ ℕ) k (Poly k I)) (listToFinsupp l.1)) := by
      ext l μ
      change (UniversalEnvelopingAlgebra.lift k (pbwLieHom b)
        (l.1.map (UniversalEnvelopingAlgebra.ι k ∘ b)).prod) (Finsupp.single 0 1) μ = _
      rw [pbw_lift_sorted_prod b l.1 l.2]
      simp [Finsupp.basisSingleOne]
    rw [hcomp]
    refine (Finsupp.basisSingleOne : Module.Basis (I →₀ ℕ) k (Poly k I)).linearIndependent.comp
      (fun l : { l : List I // l.Pairwise (· ≤ ·) } => listToFinsupp l.1) ?_
    intro l₁ l₂ heq
    exact Subtype.ext (listToFinsupp_inj l₁.2 l₂.2 heq)
  exact LinearIndependent.of_comp Φ hlin

end PBW

section MainProof

private def invCount {α : Type*} [LinearOrder α] : List α → ℕ
  | [] => 0
  | a :: t => t.countP (fun b => decide (b < a)) + invCount t

private lemma invCount_swap_lt {α : Type*} [LinearOrder α] (x y : α) (hyx : y < x) (t : List α) :
    invCount (y :: x :: t) < invCount (x :: y :: t) := by
  simp only [invCount, List.countP_cons]
  have h1 : decide (x < y) = false := decide_eq_false (not_lt.mpr (le_of_lt hyx))
  have h2 : decide (y < x) = true := decide_eq_true hyx
  simp only [h1, h2, Bool.false_eq_true, if_false, if_true, add_zero]
  omega

private lemma invCount_append_lt {α : Type*} [LinearOrder α] (p u₁ u₂ : List α)
    (hperm : u₁.Perm u₂) (hlt : invCount u₁ < invCount u₂) :
    invCount (p ++ u₁) < invCount (p ++ u₂) := by
  induction p with
  | nil => exact hlt
  | cons a p ih =>
      simp only [List.cons_append, invCount]
      have hcp : (p ++ u₁).countP (fun b => decide (b < a)) =
          (p ++ u₂).countP (fun b => decide (b < a)) :=
        ((List.Perm.refl p).append hperm).countP_eq _
      omega

private lemma exists_adjacent_inversion {α : Type*} [LinearOrder α] :
    ∀ l : List α, ¬ l.Pairwise (· ≤ ·) →
      ∃ p q : List α, ∃ x y : α, y < x ∧ l = p ++ [x, y] ++ q := by
  intro l
  induction l with
  | nil => intro h; exfalso; exact h List.Pairwise.nil
  | cons a t ih =>
      intro hnot
      by_cases ht : t.Pairwise (· ≤ ·)
      · cases t with
        | nil => exfalso; exact hnot (List.pairwise_singleton _ _)
        | cons b r =>
            by_cases hab : a ≤ b
            · exfalso
              apply hnot
              refine List.pairwise_cons.mpr ⟨?_, ht⟩
              intro c hc
              rcases List.mem_cons.mp hc with rfl | hcr
              · exact hab
              · exact hab.trans (List.rel_of_pairwise_cons ht hcr)
            · exact ⟨[], r, a, b, not_le.mp hab, rfl⟩
      · obtain ⟨p, q, x, y, hyx, rfl⟩ := ih ht
        exact ⟨a :: p, q, x, y, hyx, rfl⟩

private inductive SumIdx (I₁ I₂ : Type*)
  | inl : I₁ → SumIdx I₁ I₂
  | inr : I₂ → SumIdx I₁ I₂

private def sumEquiv {I₁ I₂ : Type*} : I₁ ⊕ I₂ ≃ SumIdx I₁ I₂ where
  toFun
    | .inl a => .inl a
    | .inr b => .inr b
  invFun
    | .inl a => .inl a
    | .inr b => .inr b
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private def sumOrder {I₁ I₂ : Type*} [LinearOrder I₁] [LinearOrder I₂] :
    SumIdx I₁ I₂ → SumIdx I₁ I₂ → Prop
  | .inl a, .inl b => a ≤ b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => a ≤ b

private noncomputable def sumLinearOrder {I₁ I₂ : Type*} [LinearOrder I₁] [LinearOrder I₂] :
    LinearOrder (SumIdx I₁ I₂) where
  le := sumOrder
  lt x y := sumOrder x y ∧ ¬ sumOrder y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := by cases x <;> simp [sumOrder]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [sumOrder]
    · exact le_trans hxy hyz
    · exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp_all [sumOrder]
    · exact le_antisymm hxy hyx
    · exact le_antisymm hxy hyx
  le_total x y := by
    cases x <;> cases y <;> simp [sumOrder]
    · exact le_total _ _
    · exact le_total _ _
  toDecidableLE := Classical.decRel sumOrder

private lemma solution_aux (k X : Type) [Field k] (Y : Set (FreeAlgebra k X))
    (hY : Y ⊆ (LieSubalgebra.lieSpan k (FreeAlgebra k X) (Set.range (FreeAlgebra.ι k)) :
      Set (FreeAlgebra k X))) :
    (Algebra.adjoin k Y : Set (FreeAlgebra k X)) ∩
      (LieSubalgebra.lieSpan k (FreeAlgebra k X) (Set.range (FreeAlgebra.ι k)) :
        Set (FreeAlgebra k X)) =
    (LieSubalgebra.lieSpan k (FreeAlgebra k X) Y : Set (FreeAlgebra k X)) := by
  classical
  let L_X := LieSubalgebra.lieSpan k (FreeAlgebra k X) (Set.range (FreeAlgebra.ι k))
  let L_Y := LieSubalgebra.lieSpan k (FreeAlgebra k X) Y
  have hL_Y_le_X : L_Y ≤ L_X := LieSubalgebra.lieSpan_le.mpr hY
  have hL_Y_le_adj : (L_Y : Set (FreeAlgebra k X)) ⊆ (Algebra.adjoin k Y : Set (FreeAlgebra k X)) := by
    let S_adj : LieSubalgebra k (FreeAlgebra k X) :=
      { toSubmodule := (Algebra.adjoin k Y).toSubmodule
        lie_mem' := fun {a b} ha hb => by
          change a * b - b * a ∈ Algebra.adjoin k Y
          exact sub_mem (mul_mem ha hb) (mul_mem hb ha) }
    change (L_Y : Set (FreeAlgebra k X)) ⊆ (S_adj : Set (FreeAlgebra k X))
    exact LieSubalgebra.lieSpan_le.mpr (fun y hy => Algebra.subset_adjoin hy)
  refine Set.Subset.antisymm ?_ (Set.subset_inter hL_Y_le_adj fun z hz => hL_Y_le_X hz)
  -- Setup FreeLieAlgebra basis adapted to S₁ = L_Y.comap j
  let e : UniversalEnvelopingAlgebra k (FreeLieAlgebra k X) ≃ₐ[k] FreeAlgebra k X :=
    FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X
  let j : FreeLieAlgebra k X →ₗ⁅k⁆ FreeAlgebra k X :=
    (e.toAlgHom.toLieHom).comp (UniversalEnvelopingAlgebra.ι k)
  have hj_of : ∀ x : X, j (FreeLieAlgebra.of k x) = FreeAlgebra.ι k x := by
    intro x
    simp [j, e]
  have hj_range : L_X ≤ j.range := by
    refine LieSubalgebra.lieSpan_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨FreeLieAlgebra.of k x, hj_of x⟩
  let S₁ : LieSubalgebra k (FreeLieAlgebra k X) := L_Y.comap j
  let M₁ : Submodule k (FreeLieAlgebra k X) := S₁.toSubmodule
  obtain ⟨S₂, hcompl⟩ := Submodule.exists_isCompl M₁
  let b₁ := Module.Free.chooseBasis k M₁
  let b₂ := Module.Free.chooseBasis k S₂
  let b := ((b₁.prod b₂).map (M₁.prodEquivOfIsCompl S₂ hcompl)).reindex sumEquiv
  letI : LinearOrder (Module.Free.ChooseBasisIndex k M₁) :=
    linearOrderOfSTO (WellOrderingRel : _ → _ → Prop)
  letI : LinearOrder (Module.Free.ChooseBasisIndex k S₂) :=
    linearOrderOfSTO (WellOrderingRel : _ → _ → Prop)
  letI : LinearOrder (SumIdx (Module.Free.ChooseBasisIndex k M₁)
      (Module.Free.ChooseBasisIndex k S₂)) :=
    sumLinearOrder
  -- Span W₁ of ordered monomials in S₁
  let pbwGen : { l : List (SumIdx (Module.Free.ChooseBasisIndex k M₁)
        (Module.Free.ChooseBasisIndex k S₂)) //
      l.Pairwise (· ≤ ·) } → FreeAlgebra k X :=
    fun l => (l.1.map (j ∘ b)).prod
  let T₁ : Set { l : List (SumIdx (Module.Free.ChooseBasisIndex k M₁)
        (Module.Free.ChooseBasisIndex k S₂)) //
      l.Pairwise (· ≤ ·) } :=
    { l | ∃ l₁ : List (Module.Free.ChooseBasisIndex k M₁), l.1 = l₁.map SumIdx.inl }
  let gen₁ : List (Module.Free.ChooseBasisIndex k M₁) → FreeAlgebra k X :=
    fun l => (l.map (fun i => j (b (SumIdx.inl i)))).prod
  let W₁ : Submodule k (FreeAlgebra k X) := Submodule.span k (pbwGen '' T₁)
  have hgen₁_sorted : ∀ l₁ : List (Module.Free.ChooseBasisIndex k M₁),
      l₁.Pairwise (· ≤ ·) → gen₁ l₁ ∈ W₁ := by
    intro l₁ hl₁
    let inl' : Module.Free.ChooseBasisIndex k M₁ →
        SumIdx (Module.Free.ChooseBasisIndex k M₁) (Module.Free.ChooseBasisIndex k S₂) :=
      SumIdx.inl
    have hp' : (l₁.map inl').Pairwise (· ≤ ·) :=
      List.pairwise_map.mpr (hl₁.imp fun {a b} (h : a ≤ b) => by
        change OMA.P_mo_346899.sumOrder (SumIdx.inl a) (SumIdx.inl b)
        exact h)
    refine Submodule.subset_span ⟨⟨l₁.map inl', hp'⟩, ⟨l₁, rfl⟩, ?_⟩
    simp [pbwGen, gen₁, inl', List.map_map, Function.comp_def]
  have hgen₁_mem : ∀ (n m : ℕ) (l : List (Module.Free.ChooseBasisIndex k M₁)),
      l.length ≤ n → OMA.P_mo_346899.invCount l ≤ m → gen₁ l ∈ W₁ := by
    intro n
    induction n with
    | zero =>
        intro m l hl _
        obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)
        exact hgen₁_sorted [] List.Pairwise.nil
    | succ n ihn =>
        intro m
        induction m with
        | zero =>
            intro l hl hm
            by_cases hp : l.Pairwise (· ≤ ·)
            · exact hgen₁_sorted l hp
            · obtain ⟨p, q, x, y, hyx, rfl⟩ := OMA.P_mo_346899.exists_adjacent_inversion l hp
              have hlt := OMA.P_mo_346899.invCount_append_lt p ([y, x] ++ q) ([x, y] ++ q)
                (by simp only [List.cons_append, List.nil_append]; exact List.Perm.swap x y q)
                (OMA.P_mo_346899.invCount_swap_lt x y hyx q)
              have h1 : (p ++ [x, y] ++ q) = p ++ ([x, y] ++ q) := by simp [List.append_assoc]
              rw [h1] at hm
              omega
        | succ m ihm =>
            intro l hl hm
            by_cases hp : l.Pairwise (· ≤ ·)
            · exact hgen₁_sorted l hp
            · obtain ⟨p, q, x, y, hyx, rfl⟩ := OMA.P_mo_346899.exists_adjacent_inversion l hp
              have hswap_inv : OMA.P_mo_346899.invCount (p ++ [y, x] ++ q) ≤ m := by
                have hlt := OMA.P_mo_346899.invCount_append_lt p ([y, x] ++ q) ([x, y] ++ q)
                  (by simp only [List.cons_append, List.nil_append]; exact List.Perm.swap x y q)
                  (OMA.P_mo_346899.invCount_swap_lt x y hyx q)
                have h1 : (p ++ [x, y] ++ q) = p ++ ([x, y] ++ q) := by simp [List.append_assoc]
                have h2 : (p ++ [y, x] ++ q) = p ++ ([y, x] ++ q) := by simp [List.append_assoc]
                rw [h1] at hm
                rw [h2]
                omega
              have hlen_swap : (p ++ [y, x] ++ q).length ≤ n + 1 := by
                simpa using hl
              have hmem1 : gen₁ (p ++ [y, x] ++ q) ∈ W₁ := ihm _ hlen_swap hswap_inv
              have hlie_mem : ⁅b (SumIdx.inl x), b (SumIdx.inl y)⁆ ∈ S₁ := by
                have hx : b (SumIdx.inl x) ∈ S₁ := by
                  simp [b, b₁, sumEquiv, Submodule.coe_prodEquivOfIsCompl']
                have hy : b (SumIdx.inl y) ∈ S₁ := by
                  simp [b, b₁, sumEquiv, Submodule.coe_prodEquivOfIsCompl']
                exact LieSubalgebra.lie_mem _ hx hy
              let s_lie : M₁ := ⟨⁅b (SumIdx.inl x), b (SumIdx.inl y)⁆, hlie_mem⟩
              have hrepr : ⁅b (SumIdx.inl x), b (SumIdx.inl y)⁆ =
                  (b₁.repr s_lie).sum fun i c => c • b (SumIdx.inl i) := by
                have hs := b₁.linearCombination_repr s_lie
                rw [Finsupp.linearCombination_apply] at hs
                have hs' := congrArg Subtype.val hs
                simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finsupp.sum] at hs'
                refine hs'.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
                congr 1
                simp [b, b₁, sumEquiv, Submodule.coe_prodEquivOfIsCompl']
              have hcomm : gen₁ (p ++ [x, y] ++ q) =
                  gen₁ (p ++ [y, x] ++ q) +
                    (b₁.repr s_lie).sum fun i c => c • gen₁ (p ++ [i] ++ q) := by
                simp only [gen₁, List.map_append, List.prod_append, List.map_cons, List.map_nil,
                  List.prod_cons, List.prod_nil, mul_one]
                have hbr : j (b (SumIdx.inl x)) * j (b (SumIdx.inl y)) =
                    j (b (SumIdx.inl y)) * j (b (SumIdx.inl x)) +
                      j ⁅b (SumIdx.inl x), b (SumIdx.inl y)⁆ := by
                  rw [LieHom.map_lie]
                  change j (b (SumIdx.inl x)) * j (b (SumIdx.inl y)) =
                    j (b (SumIdx.inl y)) * j (b (SumIdx.inl x)) +
                      (j (b (SumIdx.inl x)) * j (b (SumIdx.inl y)) -
                        j (b (SumIdx.inl y)) * j (b (SumIdx.inl x)))
                  abel
                rw [hbr, hrepr]
                simp only [Finsupp.sum, map_sum, map_smul, mul_add, add_mul, Finset.sum_mul,
                  Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
              rw [hcomm]
              refine add_mem hmem1 ?_
              rw [Finsupp.sum]
              refine sum_mem fun i _ => Submodule.smul_mem W₁ _ (ihn (OMA.P_mo_346899.invCount (p ++ [i] ++ q))
                (p ++ [i] ++ q) (by simp only [List.length_append, List.length_cons,
                  List.length_nil] at hl ⊢; omega) (le_refl _))
  have hgen₁_all : ∀ l, gen₁ l ∈ W₁ := fun l => hgen₁_mem l.length _ l (le_refl _) (le_refl _)
  have hW₁_one : (1 : FreeAlgebra k X) ∈ W₁ := hgen₁_all []
  have hW₁_mul : ∀ a ∈ W₁, ∀ c ∈ W₁, a * c ∈ W₁ := by
    intro a ha c hc
    induction ha using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨l₁p, ⟨l₁, hl₁eq⟩, rfl⟩ := hx
        induction hc using Submodule.span_induction with
        | mem y hy =>
            obtain ⟨l₂p, ⟨l₂, hl₂eq⟩, rfl⟩ := hy
            have heq1 : pbwGen l₁p = gen₁ l₁ := by
              simp [pbwGen, gen₁, hl₁eq, List.map_map, Function.comp_def]
            have heq2 : pbwGen l₂p = gen₁ l₂ := by
              simp [pbwGen, gen₁, hl₂eq, List.map_map, Function.comp_def]
            rw [heq1, heq2, show gen₁ l₁ * gen₁ l₂ = gen₁ (l₁ ++ l₂) by
              simp [gen₁, List.map_append, List.prod_append]]
            exact hgen₁_all (l₁ ++ l₂)
        | zero => simp
        | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact add_mem ih1 ih2
        | smul r _ _ ih => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem W₁ r ih
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact add_mem ih1 ih2
    | smul r _ _ ih => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem W₁ r ih
  let W₁_subalg : Subalgebra k (FreeAlgebra k X) :=
    { carrier := W₁
      one_mem' := hW₁_one
      mul_mem' := fun ha hc => hW₁_mul _ ha _ hc
      add_mem' := fun ha hb => W₁.add_mem ha hb
      zero_mem' := W₁.zero_mem
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact W₁.smul_mem r hW₁_one }
  have hY_in_W₁ : Y ⊆ W₁_subalg := by
    intro y hy
    obtain ⟨u, huL⟩ := hj_range (hY hy)
    have huL' : j u = y := huL
    have huS₁ : u ∈ S₁ := by
      change j u ∈ L_Y
      rw [huL']
      exact LieSubalgebra.subset_lieSpan hy
    let s : M₁ := ⟨u, huS₁⟩
    have hrepr : u = (b₁.repr s).sum fun i c => c • b (SumIdx.inl i) := by
      have hs := b₁.linearCombination_repr s
      rw [Finsupp.linearCombination_apply] at hs
      have hs' := congrArg Subtype.val hs
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finsupp.sum] at hs'
      refine hs'.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      congr 1
      simp [b, b₁, sumEquiv, Submodule.coe_prodEquivOfIsCompl']
    change y ∈ W₁
    rw [← huL', hrepr, Finsupp.sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem W₁ _ ?_
    change j (b (SumIdx.inl i)) ∈ W₁
    have h1 : j (b (SumIdx.inl i)) = gen₁ [i] := by simp [gen₁]
    rw [h1]
    exact hgen₁_all [i]
  have hadj_le_W₁ : Algebra.adjoin k Y ≤ W₁_subalg := Algebra.adjoin_le hY_in_W₁
  -- Now take z ∈ Algebra.adjoin k Y ∩ L_X
  intro z ⟨hzA, hzL⟩
  have hzW₁ : z ∈ W₁ := hadj_le_W₁ hzA
  obtain ⟨u, hu⟩ := hj_range hzL
  have hu' : j u = z := hu
  rw [← hu'] at hzW₁ ⊢
  have hli_alg : LinearIndependent k pbwGen := by
    have hpbw := pbw_linearIndependent b
    have hcomp := hpbw.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    have heq : (⇑e.toLinearMap ∘ fun l : { l : List (SumIdx (Module.Free.ChooseBasisIndex k M₁)
          (Module.Free.ChooseBasisIndex k S₂)) // l.Pairwise (· ≤ ·) } =>
        (l.1.map (UniversalEnvelopingAlgebra.ι k ∘ b)).prod) = pbwGen := by
      funext l
      change e (l.1.map (UniversalEnvelopingAlgebra.ι k ∘ b)).prod = (l.1.map (j ∘ b)).prod
      rw [map_list_prod]
      simp [j, List.map_map, Function.comp_def]
    rw [← heq]
    exact hcomp
  let T₂ : Set { l : List (SumIdx (Module.Free.ChooseBasisIndex k M₁)
        (Module.Free.ChooseBasisIndex k S₂)) //
      l.Pairwise (· ≤ ·) } :=
    { l | ∃ i, l.1 = [i] }
  have hju_span2 : j u ∈ Submodule.span k (pbwGen '' T₂) := by
    have hu_repr : j u = (b.repr u).sum fun i r => r • pbwGen ⟨[i], List.pairwise_singleton _ _⟩ := by
      conv_lhs => rw [← b.linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [pbwGen]
    rw [hu_repr, Finsupp.sum]
    refine sum_mem fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨[i], List.pairwise_singleton _ _⟩, ⟨i, rfl⟩, rfl⟩)
  obtain ⟨c₁, hc₁supp, hc₁eq⟩ :=
    (Finsupp.mem_span_image_iff_linearCombination k).mp hzW₁
  obtain ⟨c₂, hc₂supp, hc₂eq⟩ :=
    (Finsupp.mem_span_image_iff_linearCombination k).mp hju_span2
  have hsub_zero : Finsupp.linearCombination k pbwGen (c₁ - c₂) = 0 := by
    rw [map_sub, hc₁eq, hc₂eq, sub_self]
  have hc_eq : c₁ = c₂ := sub_eq_zero.mp (linearIndependent_iff.mp hli_alg _ hsub_zero)
  rw [← hc₂eq]
  change (Finsupp.linearCombination k pbwGen c₂) ∈ L_Y.toSubmodule
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine sum_mem fun l hl => Submodule.smul_mem L_Y.toSubmodule _ ?_
  have hl1 : l ∈ T₁ := by rw [← hc_eq] at hl; exact hc₁supp (Finset.mem_coe.mpr hl)
  have hl2 : l ∈ T₂ := hc₂supp (Finset.mem_coe.mpr hl)
  obtain ⟨l₁, hl₁eq⟩ := hl1
  obtain ⟨i, hl₂eq⟩ := hl2
  rw [hl₂eq] at hl₁eq
  cases l₁ with
  | nil => simp at hl₁eq
  | cons i₁ t =>
      cases t with
      | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hl₁eq
          have hmem : j (b (SumIdx.inl i₁)) ∈ L_Y.toSubmodule := by
            have hbS₁ : b (SumIdx.inl i₁) ∈ S₁ := by
              simp [b, b₁, sumEquiv, Submodule.coe_prodEquivOfIsCompl']
            exact hbS₁
          have heq : pbwGen l = j (b (SumIdx.inl i₁)) := by
            simp [pbwGen, hl₂eq, ← hl₁eq]
          rw [heq]
          exact hmem
      | cons _ _ => simp at hl₁eq

end MainProof

end OMA.P_mo_346899

theorem OMA.solution : type_of% @OMA.S_mo_346899.main := by
  intro k X _ Y hY
  exact OMA.P_mo_346899.solution_aux k X Y hY
