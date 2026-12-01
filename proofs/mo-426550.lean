import OMAStatements.S_mo_426550

open Topology

namespace KleinDisproof

def sign (m : ℤ) : ℤ := if Even m then 1 else -1

lemma sign_zero : sign 0 = 1 := by simp [sign]

lemma sign_neg (m : ℤ) : sign (-m) = sign m := by simp [sign]

lemma sign_sq (m : ℤ) : sign m * sign m = 1 := by
  unfold sign
  split_ifs <;> ring

lemma sign_add (m n : ℤ) : sign (m + n) = sign m * sign n := by
  unfold sign
  simp only [Int.even_add]
  by_cases hm : Even m <;> by_cases hn : Even n <;> simp [hm, hn]

lemma sign_coe_sq (m : ℤ) : (sign m : ℝ) * (sign m : ℝ) = 1 := by
  exact_mod_cast sign_sq m

lemma sign_coe_complex_sq (m : ℤ) : (sign m : ℂ) * (sign m : ℂ) = 1 := by
  exact_mod_cast sign_sq m

structure KleinGroup where
  fst : ℤ
  snd : ℤ
  deriving DecidableEq

lemma KleinGroup.ext {a b : KleinGroup} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; simp_all

instance : Group KleinGroup where
  mul a b := ⟨a.fst + b.fst, sign a.fst * b.snd + a.snd⟩
  one := ⟨0, 0⟩
  inv a := ⟨-a.fst, -(sign a.fst * a.snd)⟩
  mul_assoc a b c := by
    apply KleinGroup.ext
    · change (a.fst + b.fst) + c.fst = a.fst + (b.fst + c.fst); ring
    · change sign (a.fst + b.fst) * c.snd + (sign a.fst * b.snd + a.snd) =
        sign a.fst * (sign b.fst * c.snd + b.snd) + a.snd
      rw [sign_add]; ring
  one_mul a := by
    apply KleinGroup.ext
    · change 0 + a.fst = a.fst; ring
    · change sign 0 * a.snd + 0 = a.snd
      rw [sign_zero]; ring
  mul_one a := by
    apply KleinGroup.ext
    · change a.fst + 0 = a.fst; ring
    · change sign a.fst * 0 + a.snd = a.snd; ring
  inv_mul_cancel a := by
    apply KleinGroup.ext
    · change -a.fst + a.fst = 0; ring
    · change sign (-a.fst) * a.snd + -(sign a.fst * a.snd) = 0
      rw [sign_neg]; ring

lemma kleinGroup_noncomm :
    (⟨1, 0⟩ : KleinGroup) * ⟨0, 1⟩ ≠ ⟨0, 1⟩ * ⟨1, 0⟩ := by
  decide

instance : MulAction KleinGroup (ℝ × ℝ) where
  smul g p := (p.1 + (g.fst : ℝ), (sign g.fst : ℝ) * p.2 + (g.snd : ℝ))
  one_smul p := by
    change (p.1 + ((0 : ℤ) : ℝ), (sign 0 : ℝ) * p.2 + ((0 : ℤ) : ℝ)) = p
    rw [sign_zero]
    ext <;> simp
  mul_smul g h p := by
    change (p.1 + ((g.fst + h.fst : ℤ) : ℝ),
        (sign (g.fst + h.fst) : ℝ) * p.2 + ((sign g.fst * h.snd + g.snd : ℤ) : ℝ)) =
      ((p.1 + (h.fst : ℝ)) + (g.fst : ℝ),
        (sign g.fst : ℝ) * ((sign h.fst : ℝ) * p.2 + (h.snd : ℝ)) + (g.snd : ℝ))
    ext
    · push_cast; ring
    · rw [sign_add]; push_cast; ring

noncomputable def kleinMap (p : ℝ × ℝ) : UnitAddCircle × ℝ × ℂ :=
  ((p.1 : UnitAddCircle), Real.cos (2 * Real.pi * p.2),
    (Real.sin (2 * Real.pi * p.2) : ℂ) * Complex.exp (Real.pi * p.1 * Complex.I))

lemma continuous_kleinMap : Continuous kleinMap := by
  unfold kleinMap
  fun_prop

lemma cos_two_pi_add_int (y : ℝ) (n : ℤ) :
    Real.cos (2 * Real.pi * (y + (n : ℝ))) = Real.cos (2 * Real.pi * y) := by
  rw [mul_add, mul_comm (2 * Real.pi) (n : ℝ), Real.cos_add_int_mul_two_pi]

lemma sin_two_pi_add_int (y : ℝ) (n : ℤ) :
    Real.sin (2 * Real.pi * (y + (n : ℝ))) = Real.sin (2 * Real.pi * y) := by
  rw [mul_add, mul_comm (2 * Real.pi) (n : ℝ), Real.sin_add_int_mul_two_pi]

lemma cos_two_pi_sign (m : ℤ) (y : ℝ) :
    Real.cos (2 * Real.pi * ((sign m : ℝ) * y)) = Real.cos (2 * Real.pi * y) := by
  unfold sign
  split_ifs <;> simp [Real.cos_neg]

lemma sin_two_pi_sign (m : ℤ) (y : ℝ) :
    Real.sin (2 * Real.pi * ((sign m : ℝ) * y)) = (sign m : ℝ) * Real.sin (2 * Real.pi * y) := by
  unfold sign
  split_ifs <;> simp [Real.sin_neg]

lemma cexp_int_pi_I (m : ℤ) :
    Complex.exp (Real.pi * (m : ℂ) * Complex.I) = (sign m : ℂ) := by
  have h1 : Real.pi * (m : ℂ) * Complex.I = (m : ℂ) * (Real.pi * Complex.I) := by ring
  rw [h1, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  unfold sign
  rcases Int.even_or_odd m with hm | hm
  · simp [hm, hm.neg_one_zpow]
  · simp [Int.not_even_iff_odd.2 hm, hm.neg_one_zpow]

lemma addCircle_add_int (x : ℝ) (m : ℤ) :
    ((x + (m : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [QuotientAddGroup.mk_add, add_eq_left, QuotientAddGroup.eq_zero_iff]
  exact ⟨m, by simp⟩

lemma kleinMap_smul (g : KleinGroup) (p : ℝ × ℝ) : kleinMap (g • p) = kleinMap p := by
  change kleinMap (p.1 + (g.fst : ℝ), (sign g.fst : ℝ) * p.2 + (g.snd : ℝ)) = kleinMap p
  unfold kleinMap
  dsimp only
  refine Prod.ext (addCircle_add_int p.1 g.fst) (Prod.ext ?_ ?_)
  · rw [cos_two_pi_add_int, cos_two_pi_sign]
  · rw [sin_two_pi_add_int, sin_two_pi_sign]
    have hexp : Complex.exp (Real.pi * ↑(p.1 + (g.fst : ℝ)) * Complex.I) =
        Complex.exp (Real.pi * p.1 * Complex.I) * (sign g.fst : ℂ) := by
      have hadd : (Real.pi * ↑(p.1 + (g.fst : ℝ)) * Complex.I : ℂ) =
          Real.pi * p.1 * Complex.I + Real.pi * (g.fst : ℂ) * Complex.I := by
        rw [Complex.ofReal_add, Complex.ofReal_intCast]; ring
      rw [hadd, Complex.exp_add, cexp_int_pi_I]
    rw [hexp, Complex.ofReal_mul, Complex.ofReal_intCast]
    calc ((sign g.fst : ℂ) * (Real.sin (2 * Real.pi * p.2) : ℂ)) *
          (Complex.exp (Real.pi * p.1 * Complex.I) * (sign g.fst : ℂ))
      _ = ((sign g.fst : ℂ) * (sign g.fst : ℂ)) *
            ((Real.sin (2 * Real.pi * p.2) : ℂ) * Complex.exp (Real.pi * p.1 * Complex.I)) := by
          ring
      _ = (Real.sin (2 * Real.pi * p.2) : ℂ) * Complex.exp (Real.pi * p.1 * Complex.I) := by
          rw [sign_coe_complex_sq, one_mul]

lemma kleinMap_eq_iff (p₁ p₂ : ℝ × ℝ) :
    kleinMap p₁ = kleinMap p₂ ↔ p₁ ∈ MulAction.orbit KleinGroup p₂ := by
  constructor
  · intro h
    have h1 : (p₁.1 : UnitAddCircle) = (p₂.1 : UnitAddCircle) := congr_arg Prod.fst h
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h1
    rcases h1 with ⟨m, hm⟩
    have hp1 : p₁.1 = p₂.1 + (-m : ℤ) := by
      have hm' : (m : ℝ) = -p₁.1 + p₂.1 := by simpa [zsmul_eq_mul] using hm
      push_cast; linarith
    set m' : ℤ := -m
    have hcos : Real.cos (2 * Real.pi * p₁.2) = Real.cos (2 * Real.pi * p₂.2) :=
      congr_arg (Prod.fst ∘ Prod.snd) h
    have hsinC : (Real.sin (2 * Real.pi * p₁.2) : ℂ) * Complex.exp (Real.pi * p₁.1 * Complex.I) =
        (Real.sin (2 * Real.pi * p₂.2) : ℂ) * Complex.exp (Real.pi * p₂.1 * Complex.I) :=
      congr_arg (Prod.snd ∘ Prod.snd) h
    have hexp : Complex.exp (Real.pi * p₁.1 * Complex.I) =
        Complex.exp (Real.pi * p₂.1 * Complex.I) * (sign m' : ℂ) := by
      have hadd : (Real.pi * (p₁.1 : ℂ) * Complex.I) =
          Real.pi * p₂.1 * Complex.I + Real.pi * (m' : ℂ) * Complex.I := by
        rw [hp1]; push_cast; ring
      rw [hadd, Complex.exp_add, cexp_int_pi_I]
    rw [hexp] at hsinC
    have hsinC' : (Real.sin (2 * Real.pi * p₁.2) : ℂ) * (sign m' : ℂ) =
        (Real.sin (2 * Real.pi * p₂.2) : ℂ) := by
      have hmul : ((Real.sin (2 * Real.pi * p₁.2) : ℂ) * (sign m' : ℂ)) *
          Complex.exp (Real.pi * p₂.1 * Complex.I) =
          (Real.sin (2 * Real.pi * p₂.2) : ℂ) * Complex.exp (Real.pi * p₂.1 * Complex.I) := by
        calc ((Real.sin (2 * Real.pi * p₁.2) : ℂ) * (sign m' : ℂ)) *
              Complex.exp (Real.pi * p₂.1 * Complex.I)
          _ = (Real.sin (2 * Real.pi * p₁.2) : ℂ) *
                (Complex.exp (Real.pi * p₂.1 * Complex.I) * (sign m' : ℂ)) := by ring
          _ = (Real.sin (2 * Real.pi * p₂.2) : ℂ) * Complex.exp (Real.pi * p₂.1 * Complex.I) := hsinC
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) hmul
    have hsin : (sign m' : ℝ) * Real.sin (2 * Real.pi * p₁.2) = Real.sin (2 * Real.pi * p₂.2) := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul, Complex.ofReal_intCast, mul_comm]
      exact hsinC'
    have heuler : Complex.exp (2 * Real.pi * ((sign m' : ℝ) * p₁.2) * Complex.I) =
        Complex.exp (2 * Real.pi * p₂.2 * Complex.I) := by
      have harg1 : (2 * Real.pi * ((sign m' : ℝ) * p₁.2) * Complex.I : ℂ) =
          ↑(2 * Real.pi * ((sign m' : ℝ) * p₁.2)) * Complex.I := by push_cast; ring
      have harg2 : (2 * Real.pi * p₂.2 * Complex.I : ℂ) = ↑(2 * Real.pi * p₂.2) * Complex.I := by
        push_cast; ring
      rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I]
      have hc : Real.cos (2 * Real.pi * ((sign m' : ℝ) * p₁.2)) = Real.cos (2 * Real.pi * p₂.2) := by
        rw [cos_two_pi_sign, hcos]
      have hs : Real.sin (2 * Real.pi * ((sign m' : ℝ) * p₁.2)) = Real.sin (2 * Real.pi * p₂.2) := by
        rw [sin_two_pi_sign, hsin]
      simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [hc, hs]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heuler
    have hk' : (sign m' : ℝ) * p₁.2 = p₂.2 + (k : ℝ) := by
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hC : ((sign m' : ℂ) * (p₁.2 : ℂ)) * (2 * Real.pi * Complex.I) =
          ((p₂.2 : ℂ) + (k : ℂ)) * (2 * Real.pi * Complex.I) := by
        push_cast
        linear_combination hk
      exact_mod_cast mul_right_cancel₀ h2piI hC
    have hp2 : p₁.2 = (sign m' : ℝ) * p₂.2 + ((sign m' * k : ℤ) : ℝ) := by
      calc p₁.2 = ((sign m' : ℝ) * (sign m' : ℝ)) * p₁.2 := by rw [sign_coe_sq, one_mul]
        _ = (sign m' : ℝ) * ((sign m' : ℝ) * p₁.2) := by ring
        _ = (sign m' : ℝ) * (p₂.2 + (k : ℝ)) := by rw [hk']
        _ = (sign m' : ℝ) * p₂.2 + ((sign m' * k : ℤ) : ℝ) := by rw [Int.cast_mul]; ring
    refine ⟨⟨m', sign m' * k⟩, ?_⟩
    ext
    · exact hp1.symm
    · exact hp2.symm
  · rintro ⟨g, rfl⟩
    exact kleinMap_smul g p₂

abbrev KleinBottle := Set.range kleinMap

noncomputable def kleinProj (p : ℝ × ℝ) : KleinBottle := ⟨kleinMap p, p, rfl⟩

lemma continuous_kleinProj : Continuous kleinProj :=
  continuous_kleinMap.subtype_mk _

lemma kleinProj_surjective : Function.Surjective kleinProj := by
  rintro ⟨_, p, rfl⟩
  exact ⟨p, rfl⟩

lemma kleinProj_eq_iff (p₁ p₂ : ℝ × ℝ) :
    kleinProj p₁ = kleinProj p₂ ↔ p₁ ∈ MulAction.orbit KleinGroup p₂ := by
  simp [kleinProj, Subtype.ext_iff, kleinMap_eq_iff]

lemma exists_mem_unitSquare_orbit (p : ℝ × ℝ) :
    ∃ q ∈ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1), p ∈ MulAction.orbit KleinGroup q := by
  let m : ℤ := ⌊p.1⌋
  let x' : ℝ := Int.fract p.1
  let y_mid : ℝ := (sign (-m) : ℝ) * p.2
  let n : ℤ := ⌊y_mid⌋
  let y' : ℝ := Int.fract y_mid
  refine ⟨(x', y'), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, ⟨m, (sign m) * n⟩, ?_⟩
  change (x' + (m : ℝ), (sign m : ℝ) * y' + ((sign m * n : ℤ) : ℝ)) = p
  ext
  · dsimp [x', m]
    linarith [Int.fract_add_floor p.1]
  · have hy'' : y' + (n : ℝ) = (sign m : ℝ) * p.2 := by
      dsimp [y', n, y_mid]
      rw [sign_neg]
      linarith [Int.fract_add_floor ((sign m : ℝ) * p.2)]
    dsimp
    calc (sign m : ℝ) * y' + ((sign m * n : ℤ) : ℝ)
      _ = (sign m : ℝ) * (y' + (n : ℝ)) := by push_cast; ring
      _ = (sign m : ℝ) * ((sign m : ℝ) * p.2) := by rw [hy'']
      _ = ((sign m : ℝ) * (sign m : ℝ)) * p.2 := by ring
      _ = p.2 := by rw [sign_coe_sq, one_mul]

lemma isQuotientCoveringMap_kleinProj : IsQuotientCoveringMap kleinProj KleinGroup := by
  let S := MulAction.orbitRel KleinGroup (ℝ × ℝ)
  let Q := Quotient S
  let mk : ℝ × ℝ → Q := Quotient.mk S
  have hQ_range : (Set.univ : Set Q) = mk '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext z
    simp only [Set.mem_univ, Set.mem_image, true_iff]
    obtain ⟨p, rfl⟩ := Quotient.exists_rep z
    obtain ⟨q, hq, g, hgp⟩ := exists_mem_unitSquare_orbit p
    refine ⟨q, hq, Quotient.sound ⟨g⁻¹, ?_⟩⟩
    rw [← hgp]
    exact inv_smul_smul g q
  have hQ_compact : CompactSpace Q := by
    rw [← isCompact_univ_iff, hQ_range]
    exact (isCompact_Icc.prod isCompact_Icc).image continuous_quot_mk
  let ψFun : Q → KleinBottle := Quotient.lift kleinProj (fun _ _ ⟨g, hg⟩ => by
    rw [kleinProj_eq_iff]; exact ⟨g, hg⟩)
  have hψ_cont : Continuous ψFun := continuous_kleinProj.quotient_lift _
  have hψ_bij : Function.Bijective ψFun := by
    constructor
    · intro a b hab
      obtain ⟨p, rfl⟩ := Quotient.exists_rep a
      obtain ⟨q, rfl⟩ := Quotient.exists_rep b
      exact Quotient.sound ((kleinProj_eq_iff p q).mp hab)
    · intro x
      obtain ⟨p, rfl⟩ := kleinProj_surjective x
      exact ⟨mk p, rfl⟩
  let ψ : Q ≃ₜ KleinBottle := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψFun hψ_bij) hψ_cont
  have hcomp : kleinProj = ψ ∘ mk := funext fun _ => rfl
  have hqm : IsQuotientMap kleinProj := hcomp ▸ ψ.isQuotientMap.comp isQuotientMap_quotient_mk'
  refine
    { toIsQuotientMap := hqm
      continuous_const_smul := fun g => by
        change Continuous (fun p : ℝ × ℝ => (p.1 + (g.fst : ℝ), (sign g.fst : ℝ) * p.2 + (g.snd : ℝ)))
        fun_prop
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => kleinProj_eq_iff e₁ e₂
      disjoint := fun e => by
        refine ⟨Set.Ioo (e.1 - 1 / 3) (e.1 + 1 / 3) ×ˢ Set.Ioo (e.2 - 1 / 3) (e.2 + 1 / 3),
          (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
          fun g hg => ?_⟩
        rcases hg with ⟨u₂, ⟨u₁, hu₁, rfl⟩, hu₂⟩
        have h1 : |(g.fst : ℝ)| < 2 / 3 := by
          have ha := hu₁.1
          have hb := hu₂.1
          change e.1 - 1 / 3 < u₁.1 + (g.fst : ℝ) ∧ u₁.1 + (g.fst : ℝ) < e.1 + 1 / 3 at hb
          rw [abs_lt]
          constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
        have hg1 : g.fst = 0 := by
          have hb := abs_lt.mp (by linarith : |(g.fst : ℝ)| < 1)
          have hb1 : (-1 : ℤ) < g.fst := by exact_mod_cast hb.1
          have hb2 : g.fst < (1 : ℤ) := by exact_mod_cast hb.2
          omega
        have h2 : |(g.snd : ℝ)| < 2 / 3 := by
          have ha := hu₁.2
          have hb := hu₂.2
          change e.2 - 1 / 3 < (sign g.fst : ℝ) * u₁.2 + (g.snd : ℝ) ∧
            (sign g.fst : ℝ) * u₁.2 + (g.snd : ℝ) < e.2 + 1 / 3 at hb
          rw [hg1, sign_zero, Int.cast_one, one_mul] at hb
          rw [abs_lt]
          constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
        have hg2 : g.snd = 0 := by
          have hb := abs_lt.mp (by linarith : |(g.snd : ℝ)| < 1)
          have hb1 : (-1 : ℤ) < g.snd := by exact_mod_cast hb.1
          have hb2 : g.snd < (1 : ℤ) := by exact_mod_cast hb.2
          omega
        exact KleinGroup.ext hg1 hg2 }

lemma compactSpace_kleinBottle : CompactSpace KleinBottle := by
  rw [← isCompact_univ_iff]
  have huniv : (Set.univ : Set KleinBottle) = kleinProj '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_univ, Set.mem_image, true_iff]
    obtain ⟨p, rfl⟩ := kleinProj_surjective x
    obtain ⟨q, hq, g, hgp⟩ := exists_mem_unitSquare_orbit p
    refine ⟨q, hq, ?_⟩
    rw [kleinProj_eq_iff]
    refine ⟨g⁻¹, ?_⟩
    rw [← hgp]
    exact inv_smul_smul g q
  rw [huniv]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_kleinProj

lemma connectedSpace_kleinBottle : ConnectedSpace KleinBottle := by
  have huniv : (Set.univ : Set KleinBottle) = Set.range kleinProj := by
    ext x; simp [kleinProj_surjective x]
  exact
    { isPreconnected_univ := huniv ▸ (isConnected_range continuous_kleinProj).isPreconnected
      toNonempty := ⟨kleinProj (0, 0)⟩ }

def qKlein (x : KleinBottle) : UnitAddCircle := x.1.1

lemma continuous_qKlein : Continuous qKlein :=
  continuous_fst.comp continuous_subtype_val

lemma surjective_qKlein : Function.Surjective qKlein := by
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact ⟨kleinProj (x, 0), rfl⟩

lemma isOpenMap_qKlein : IsOpenMap qKlein := by
  intro U hU
  have hcov : IsQuotientMap ((↑) : ℝ → UnitAddCircle) :=
    (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toIsQuotientMap
  rw [← hcov.isOpen_preimage]
  have hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' (qKlein '' U) = Prod.fst '' (kleinProj ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨w, hwU, hw⟩
      obtain ⟨⟨x', y'⟩, rfl⟩ := kleinProj_surjective w
      have hxx' : (x' : UnitAddCircle) = (x : UnitAddCircle) := hw
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hxx'
      rcases hxx' with ⟨m, hm⟩
      have hx : x = x' + (m : ℤ) := by
        have hm' : (m : ℝ) = -x' + x := by simpa [zsmul_eq_mul] using hm
        linarith
      have heq : kleinProj (x, (sign m : ℝ) * y') = kleinProj (x', y') := by
        rw [kleinProj_eq_iff]
        refine ⟨⟨m, 0⟩, ?_⟩
        change (x' + (m : ℝ), (sign m : ℝ) * y' + ((0 : ℤ) : ℝ)) = (x, (sign m : ℝ) * y')
        ext <;> dsimp
        · linarith [hx]
        · simp
      exact ⟨(x, (sign m : ℝ) * y'), heq.symm ▸ hwU, rfl⟩
    · rintro ⟨⟨x', y'⟩, hmem, rfl⟩
      exact ⟨kleinProj (x', y'), hmem, rfl⟩
  rw [hpre]
  exact isOpenMap_fst _ (hU.preimage continuous_kleinProj)

lemma isClosedMap_qKlein : IsClosedMap qKlein := by
  have : CompactSpace KleinBottle := compactSpace_kleinBottle
  exact continuous_qKlein.isClosedMap

lemma fiber_homeomorph_unitAddCircle (z : UnitAddCircle) :
    Nonempty (↥(qKlein ⁻¹' {z}) ≃ₜ UnitAddCircle) := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z
  let f : ℝ → ↥(qKlein ⁻¹' {(x₀ : UnitAddCircle)}) :=
    fun y => ⟨kleinProj (x₀, y), rfl⟩
  have hf_cont : Continuous f :=
    (continuous_kleinProj.comp (Continuous.prodMk_right x₀)).subtype_mk _
  have hf_eq : ∀ y₁ y₂ : ℝ, f y₁ = f y₂ ↔ (y₁ : UnitAddCircle) = (y₂ : UnitAddCircle) := by
    intro y₁ y₂
    rw [Subtype.ext_iff, kleinProj_eq_iff]
    constructor
    · rintro ⟨g, hg⟩
      have h1 : x₀ + (g.fst : ℝ) = x₀ := congr_arg Prod.fst hg
      have hg1 : g.fst = 0 := by
        have : (g.fst : ℝ) = 0 := by linarith
        exact_mod_cast this
      have h2 : (sign g.fst : ℝ) * y₂ + (g.snd : ℝ) = y₁ := congr_arg Prod.snd hg
      rw [hg1, sign_zero, Int.cast_one, one_mul] at h2
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      exact ⟨-g.snd, by simp [zsmul_eq_mul]; linarith⟩
    · intro h
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
      rcases h with ⟨n, hn⟩
      refine ⟨⟨0, -n⟩, ?_⟩
      change (x₀ + ((0 : ℤ) : ℝ), (sign 0 : ℝ) * y₂ + ((-n : ℤ) : ℝ)) = (x₀, y₁)
      rw [sign_zero]
      simp [zsmul_eq_mul] at hn
      ext <;> dsimp <;> push_cast <;> linarith
  let gFun : UnitAddCircle → ↥(qKlein ⁻¹' {(x₀ : UnitAddCircle)}) :=
    Quotient.lift f (fun _ _ h => (hf_eq _ _).mpr (Quotient.sound h))
  have hg_cont : Continuous gFun := hf_cont.quotient_lift _
  have hg_bij : Function.Bijective gFun := by
    constructor
    · intro a b hab
      obtain ⟨y₁, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨y₂, rfl⟩ := QuotientAddGroup.mk_surjective b
      exact (hf_eq y₁ y₂).mp hab
    · rintro ⟨w, hw⟩
      obtain ⟨⟨x, y⟩, rfl⟩ := kleinProj_surjective w
      have hxx0 : (x : UnitAddCircle) = (x₀ : UnitAddCircle) := hw
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hxx0
      rcases hxx0 with ⟨m, hm⟩
      have hx : x₀ = x + (m : ℝ) := by
        have hm' : (m : ℝ) = -x + x₀ := by simpa [zsmul_eq_mul] using hm
        linarith
      refine ⟨((sign m : ℝ) * y : UnitAddCircle), Subtype.ext ?_⟩
      change kleinProj (x₀, (sign m : ℝ) * y) = kleinProj (x, y)
      rw [kleinProj_eq_iff]
      refine ⟨⟨m, 0⟩, ?_⟩
      change (x + (m : ℝ), (sign m : ℝ) * y + ((0 : ℤ) : ℝ)) = (x₀, (sign m : ℝ) * y)
      ext <;> dsimp
      · linarith
      · simp
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective gFun hg_bij) hg_cont).symm⟩

lemma interior_closure_fiber_empty (z : UnitAddCircle) :
    interior (closure (qKlein ⁻¹' {z})) = ∅ := by
  rw [(isClosed_singleton.preimage continuous_qKlein).closure_eq]
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  have hU_open : IsOpen (qKlein '' interior (qKlein ⁻¹' {z})) :=
    isOpenMap_qKlein _ isOpen_interior
  have hU_sub : qKlein '' interior (qKlein ⁻¹' {z}) ⊆ {z} := by
    rintro y ⟨w, hw, hy⟩
    subst hy
    exact Set.mem_preimage.mp (interior_subset hw)
  have hz_mem : z ∈ qKlein '' interior (qKlein ⁻¹' {z}) :=
    ⟨p, hp, Set.mem_preimage.mp (interior_subset hp)⟩
  have hU_eq : qKlein '' interior (qKlein ⁻¹' {z}) = {z} :=
    Set.Subset.antisymm hU_sub (Set.singleton_subset_iff.mpr hz_mem)
  have hz_open : IsOpen ({z} : Set UnitAddCircle) := hU_eq ▸ hU_open
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hpre_open : IsOpen (((↑) : ℝ → UnitAddCircle) ⁻¹' {(x₀ : UnitAddCircle)}) :=
    hz_open.preimage continuous_quot_mk
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre_open x₀ rfl
  have hx_mem : x₀ + min (ε / 2) (1 / 2) ∈ Metric.ball x₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hm1 : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    have hm2 : min (ε / 2) (1 / 2) < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    rw [abs_of_pos (by linarith)]
    linarith
  have hmk := hball hx_mem
  rw [Set.mem_preimage, Set.mem_singleton_iff, QuotientAddGroup.eq,
    AddSubgroup.mem_zmultiples_iff] at hmk
  rcases hmk with ⟨k, hk⟩
  have hk_eq : (-k : ℝ) = min (ε / 2) (1 / 2) := by
    simp [zsmul_eq_mul] at hk
    linarith
  have hk_gt : (0 : ℝ) < ((-k : ℤ) : ℝ) := by
    push_cast; rw [hk_eq]; exact lt_min (by linarith) (by norm_num)
  have hk_lt : ((-k : ℤ) : ℝ) < 1 := by
    push_cast; rw [hk_eq]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hk1 : 0 < -k := by exact_mod_cast hk_gt
  have hk2 : -k < 1 := by exact_mod_cast hk_lt
  omega

lemma fundamentalGroup_unitAddCircle_comm (z : UnitAddCircle) (a b : FundamentalGroup UnitAddCircle z) :
    a * b = b * a := by
  let e0 := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupEquiv ⟨(0 : ℝ), rfl⟩
  let eqZ := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z (0 : UnitAddCircle)
  let Φ := e0.trans (MulEquiv.refl _)
  have hcomm0 : ∀ u v : FundamentalGroup UnitAddCircle (0 : UnitAddCircle), u * v = v * u := by
    intro u v
    apply e0.injective
    rw [map_mul, map_mul]
    exact mul_comm _ _
  apply eqZ.injective
  rw [map_mul, map_mul]
  exact hcomm0 _ _

lemma fundamentalGroup_torus_comm (z : UnitAddCircle × UnitAddCircle)
    (a b : FundamentalGroup (UnitAddCircle × UnitAddCircle) z) : a * b = b * a := by
  have hleft : Path.Homotopic.projLeft (a * b) = Path.Homotopic.projLeft (b * a) := by
    change (FundamentalGroup.map ContinuousMap.fst z) (a * b) =
      (FundamentalGroup.map ContinuousMap.fst z) (b * a)
    rw [map_mul, map_mul]
    exact fundamentalGroup_unitAddCircle_comm z.1 _ _
  have hright : Path.Homotopic.projRight (a * b) = Path.Homotopic.projRight (b * a) := by
    change (FundamentalGroup.map ContinuousMap.snd z) (a * b) =
      (FundamentalGroup.map ContinuousMap.snd z) (b * a)
    rw [map_mul, map_mul]
    exact fundamentalGroup_unitAddCircle_comm z.2 _ _
  calc a * b
    _ = Path.Homotopic.prod (Path.Homotopic.projLeft (a * b)) (Path.Homotopic.projRight (a * b)) :=
        (Path.Homotopic.prod_projLeft_projRight _).symm
    _ = Path.Homotopic.prod (Path.Homotopic.projLeft (b * a)) (Path.Homotopic.projRight (b * a)) := by
        rw [hleft, hright]
    _ = b * a := Path.Homotopic.prod_projLeft_projRight _

lemma fundamentalGroup_map_homeomorph_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : X ≃ₜ Y) (x : X) :
    Function.Injective (FundamentalGroup.map (⟨φ, φ.continuous⟩ : C(X, Y)) x) := by
  intro a b hab
  let φc : C(X, Y) := ⟨φ, φ.continuous⟩
  let φsc : C(Y, X) := ⟨φ.symm, φ.symm.continuous⟩
  have hcomp : ∀ u : FundamentalGroup X x,
      FundamentalGroup.mapOfEq φsc (show φsc (φc x) = x from φ.left_inv x)
        (FundamentalGroup.map φc x u) = u := by
    intro u
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.map_apply]
    induction u using Quotient.ind with
    | _ p =>
      have hp : ((p.map φc.continuous).map φsc.continuous).cast
          (show x = φsc (φc x) from (φ.left_inv x).symm)
          (show x = φsc (φc x) from (φ.left_inv x).symm) = p := by
        ext t; simp [φc, φsc]
      exact congrArg Path.Homotopic.Quotient.mk hp
  have h := congr_arg (FundamentalGroup.mapOfEq φsc (show φsc (φc x) = x from φ.left_inv x)) hab
  rwa [hcomp, hcomp] at h

end KleinDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426550.main) := by
  intro hmain
  have : CompactSpace KleinDisproof.KleinBottle := KleinDisproof.compactSpace_kleinBottle
  have : ConnectedSpace KleinDisproof.KleinBottle := KleinDisproof.connectedSpace_kleinBottle
  obtain ⟨φ⟩ := hmain KleinDisproof.KleinBottle KleinDisproof.qKlein
    KleinDisproof.continuous_qKlein KleinDisproof.surjective_qKlein
    KleinDisproof.isOpenMap_qKlein KleinDisproof.isClosedMap_qKlein
    KleinDisproof.fiber_homeomorph_unitAddCircle KleinDisproof.interior_closure_fiber_empty
  let x₀ : KleinDisproof.KleinBottle := KleinDisproof.kleinProj (0, 0)
  let eqK := KleinDisproof.isQuotientCoveringMap_kleinProj.fundamentalGroupEquiv ⟨(0, 0), rfl⟩
  have hKcomm : ∀ u v : FundamentalGroup KleinDisproof.KleinBottle x₀, u * v = v * u := by
    intro u v
    apply KleinDisproof.fundamentalGroup_map_homeomorph_injective φ x₀
    rw [map_mul, map_mul]
    exact KleinDisproof.fundamentalGroup_torus_comm (φ x₀) _ _
  have hGcomm : ∀ a b : KleinDisproof.KleinGroup, a * b = b * a := by
    intro a b
    have h1 := congr_arg eqK (hKcomm (eqK.symm (MulOpposite.op a)) (eqK.symm (MulOpposite.op b)))
    rw [map_mul, map_mul, eqK.apply_symm_apply, eqK.apply_symm_apply] at h1
    have h2 := congr_arg MulOpposite.unop h1
    simpa [MulOpposite.unop_mul] using h2.symm
  exact KleinDisproof.kleinGroup_noncomm (hGcomm ⟨1, 0⟩ ⟨0, 1⟩)
