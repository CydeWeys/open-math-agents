import OMAStatements.S_mo_296656

open OMA.S_mo_296656
open scoped BoundedContinuousFunction

universe u

private structure XType : Type u where
  toULift : ULift.{u, 0} ℝ

private def mkX (r : ℝ) : XType.{u} := ⟨ULift.up r⟩
private def valX (x : XType.{u}) : ℝ := x.toULift.down

private lemma valX_mkX (r : ℝ) : valX (mkX.{u} r) = r := rfl

private lemma XType_ext {x y : XType.{u}} (h : valX x = valX y) : x = y := by
  rcases x with ⟨⟨x⟩⟩
  rcases y with ⟨⟨y⟩⟩
  exact congrArg (fun r => XType.mk (ULift.up r)) h

private def myOpen (W : Set XType.{u}) : Prop :=
  mkX 0 ∈ W →
    ∃ ε > (0 : ℝ), ∃ C : Set ℝ, C.Countable ∧
      ∀ x : ℝ, |x| < ε → x ∉ C → mkX x ∈ W

private def myTop : TopologicalSpace XType.{u} where
  IsOpen := myOpen
  isOpen_univ := fun _ => ⟨1, zero_lt_one, ∅, Set.countable_empty, fun _ _ _ => Set.mem_univ _⟩
  isOpen_inter s t hs ht := by
    intro h0
    rcases hs h0.1 with ⟨ε1, hε1, C1, hC1, hsub1⟩
    rcases ht h0.2 with ⟨ε2, hε2, C2, hC2, hsub2⟩
    refine ⟨min ε1 ε2, lt_min hε1 hε2, C1 ∪ C2, hC1.union hC2, fun x hx hnot => ?_⟩
    rw [lt_min_iff] at hx
    rw [Set.mem_union, not_or] at hnot
    exact ⟨hsub1 x hx.1 hnot.1, hsub2 x hx.2 hnot.2⟩
  isOpen_sUnion S hS := by
    intro h0
    rcases Set.mem_sUnion.mp h0 with ⟨W, hWS, hW0⟩
    rcases hS W hWS hW0 with ⟨ε, hε, C, hC, hsub⟩
    exact ⟨ε, hε, C, hC, fun x hx hnot => Set.mem_sUnion.mpr ⟨W, hWS, hsub x hx hnot⟩⟩

private lemma myTop_isOpen_iff (W : Set XType.{u}) :
    @IsOpen XType.{u} myTop W ↔ myOpen W := Iff.rfl

private lemma singleton_isOpen_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    @IsOpen XType.{u} myTop {mkX x} := by
  rw [myTop_isOpen_iff]
  intro h0
  exfalso
  apply hx
  exact congrArg valX (Set.mem_singleton_iff.mp h0).symm

private lemma compl_singleton_isOpen {x : ℝ} :
    @IsOpen XType.{u} myTop ({mkX x}ᶜ) := by
  rw [myTop_isOpen_iff]
  intro _
  refine ⟨1, zero_lt_one, {x}, Set.countable_singleton x, fun y _ hy => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  intro heq
  exact hy (congrArg valX heq)

private lemma my_continuous_piecewise {A : Set XType.{u}} (hA : @IsOpen XType.{u} myTop A)
    (hAc : @IsOpen XType.{u} myTop Aᶜ) {β : Type*} [TopologicalSpace β] (b0 b1 : β) :
    @Continuous XType.{u} β myTop _ (fun y => by classical exact if y ∈ A then b0 else b1) := by
  classical
  rw [continuous_def]
  intro s _
  by_cases h0 : b0 ∈ s <;> by_cases h1 : b1 ∈ s
  · have heq : (fun y => if y ∈ A then b0 else b1) ⁻¹' s = Set.univ := by
      ext y; by_cases hy : y ∈ A <;> simp [hy, h0, h1]
    rw [heq]; exact @isOpen_univ XType.{u} myTop
  · have heq : (fun y => if y ∈ A then b0 else b1) ⁻¹' s = A := by
      ext y; by_cases hy : y ∈ A <;> simp [hy, h0, h1]
    rw [heq]; exact hA
  · have heq : (fun y => if y ∈ A then b0 else b1) ⁻¹' s = Aᶜ := by
      ext y; by_cases hy : y ∈ A <;> simp [hy, h0, h1]
    rw [heq]; exact hAc
  · have heq : (fun y => if y ∈ A then b0 else b1) ⁻¹' s = ∅ := by
      ext y; by_cases hy : y ∈ A <;> simp [hy, h0, h1]
    rw [heq]; exact @isOpen_empty XType.{u} myTop

private lemma uncountable_Ioo {a b : ℝ} (hab : a < b) : ¬ (Set.Ioo a b).Countable := by
  intro hc
  have h1 : Cardinal.mk ↑(Set.Ioo a b) ≤ Cardinal.aleph0 :=
    Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [Cardinal.mk_Ioo_real hab] at h1
  exact not_le_of_gt Cardinal.aleph0_lt_continuum h1

private lemma exists_mem_Ioo_not_mem {a b : ℝ} (hab : a < b) {C : Set ℝ} (hC : C.Countable) :
    ∃ x ∈ Set.Ioo a b, x ∉ C := by
  by_contra h
  push Not at h
  exact uncountable_Ioo hab (hC.mono fun x hx => h x hx)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296656.main) := by
  intro hmain
  let instTop : TopologicalSpace XType := myTop
  letI := instTop
  have hT0 : T0Space XType := by
    refine ⟨fun x y hxy => ?_⟩
    by_contra hne
    have hcases : valX x ≠ 0 ∨ valX y ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hne (XType_ext (hboth.1.trans hboth.2.symm))
    rcases hcases with hx0 | hy0
    · have hx_open : IsOpen {x} := by
        simpa [mkX, valX] using singleton_isOpen_of_ne_zero hx0
      have hmem : y ∈ {x} := (hxy.mem_open_iff hx_open).mp (Set.mem_singleton x)
      exact hne (Set.mem_singleton_iff.mp hmem).symm
    · have hy_open : IsOpen {y} := by
        simpa [mkX, valX] using singleton_isOpen_of_ne_zero hy0
      have hmem : x ∈ {y} := (hxy.mem_open_iff hy_open).mpr (Set.mem_singleton y)
      exact hne (Set.mem_singleton_iff.mp hmem)
  have hCR : CompletelyRegularSpace XType := by
    refine ⟨fun x K hK hxK => ?_⟩
    by_cases hx0 : x = mkX 0
    · have hUc : IsOpen Kᶜ := hK.isOpen_compl
      have hK_open : IsOpen K := by
        rw [myTop_isOpen_iff]
        intro h0
        exfalso
        rw [← hx0] at h0
        exact hxK h0
      classical
      refine ⟨_, my_continuous_piecewise hUc (by simpa using hK_open) (0 : unitInterval) 1, ?_, ?_⟩
      · simp [hxK]
      · intro y hy
        simp [hy]
    · have hxv : valX x ≠ 0 := fun h => hx0 (XType_ext h)
      have hx_open : IsOpen {x} := by
        simpa [mkX, valX] using singleton_isOpen_of_ne_zero hxv
      have hxc_open : IsOpen ({x}ᶜ) := by
        simpa [mkX, valX] using compl_singleton_isOpen (x := valX x)
      classical
      refine ⟨_, my_continuous_piecewise hx_open hxc_open (0 : unitInterval) 1, ?_, ?_⟩
      · simp
      · intro y hy
        have hyx : y ≠ x := fun h => hxK (h ▸ hy)
        simp [hyx]
  have instT35 : T35Space XType := T35Space.mk
  have hBD : BDiscrete XType := by
    intro A hA
    have hA_down : (valX '' A).Countable := hA.image valX
    have hA_closed : IsClosed A := by
      rw [← isOpen_compl_iff, myTop_isOpen_iff]
      intro _
      refine ⟨1, zero_lt_one, valX '' A, hA_down, fun x _ hx => ?_⟩
      simp only [Set.mem_compl_iff]
      intro hxA
      exact hx ⟨mkX x, hxA, rfl⟩
    refine ⟨hA_closed, fun g => ?_⟩
    classical
    let fallback : ℝ := if h0 : mkX 0 ∈ A then g ⟨mkX 0, h0⟩ else 0
    let Gfun : XType → ℝ := fun y => if hy : y ∈ A then g ⟨y, hy⟩ else fallback
    have hU_open : IsOpen (Aᶜ ∪ {mkX 0}) := by
      rw [myTop_isOpen_iff]
      intro _
      refine ⟨1, zero_lt_one, valX '' A, hA_down, fun x _ hx => ?_⟩
      left
      intro hxA
      exact hx ⟨mkX x, hxA, rfl⟩
    have hG_cont : Continuous Gfun := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy0 : y = mkX 0
      · subst hy0
        have hconst : ∀ z ∈ Aᶜ ∪ {mkX 0}, Gfun (mkX 0) = Gfun z := by
          intro z hz
          rcases hz with hz | hz
          · have h1 : Gfun z = fallback := dif_neg hz
            rw [h1]
            by_cases h0 : mkX 0 ∈ A
            · simp [Gfun, fallback, h0]
            · simp [Gfun, fallback, h0]
          · rw [Set.mem_singleton_iff.mp hz]
        exact continuousAt_const.congr
          (Filter.eventually_of_mem (hU_open.mem_nhds (Or.inr rfl)) hconst)
      · have hyv : valX y ≠ 0 := fun h => hy0 (XType_ext h)
        have hy_open : IsOpen {y} := by
          simpa [mkX, valX] using singleton_isOpen_of_ne_zero hyv
        exact continuousAt_const.congr
          (Filter.eventually_of_mem (hy_open.mem_nhds rfl) fun z hz => by
            rw [Set.mem_singleton_iff.mp hz])
    have hG_bdd : ∃ C : ℝ, ∀ z1 z2 : XType, dist (Gfun z1) (Gfun z2) ≤ C := by
      by_cases hAne : A.Nonempty
      · rcases hAne with ⟨a0, ha0⟩
        obtain ⟨C0, hC0⟩ := g.map_bounded'
        let M : ℝ := max C0 (dist (0 : ℝ) (g ⟨a0, ha0⟩))
        have hdist : ∀ z : XType, dist (Gfun z) (g ⟨a0, ha0⟩) ≤ M := by
          intro z
          by_cases hz : z ∈ A
          · refine le_trans ?_ (le_max_left _ _)
            simpa [Gfun, hz] using hC0 ⟨z, hz⟩ ⟨a0, ha0⟩
          · by_cases h0 : mkX 0 ∈ A
            · refine le_trans ?_ (le_max_left _ _)
              simpa [Gfun, hz, fallback, h0] using hC0 ⟨mkX 0, h0⟩ ⟨a0, ha0⟩
            · refine le_trans ?_ (le_max_right C0 _)
              simp [Gfun, hz, fallback, h0]
        refine ⟨2 * M, fun z1 z2 => ?_⟩
        calc dist (Gfun z1) (Gfun z2)
            ≤ dist (Gfun z1) (g ⟨a0, ha0⟩) + dist (g ⟨a0, ha0⟩) (Gfun z2) := dist_triangle _ _ _
          _ = dist (Gfun z1) (g ⟨a0, ha0⟩) + dist (Gfun z2) (g ⟨a0, ha0⟩) := by
              rw [dist_comm (g ⟨a0, ha0⟩)]
          _ ≤ M + M := add_le_add (hdist z1) (hdist z2)
          _ = 2 * M := by ring
      · rw [Set.not_nonempty_iff_eq_empty] at hAne
        refine ⟨0, fun z1 z2 => ?_⟩
        have h0 : ∀ z : XType, Gfun z = 0 := fun z => by
          have hz : z ∉ A := by rw [hAne]; exact Set.notMem_empty z
          have h0A : mkX 0 ∉ A := by rw [hAne]; exact Set.notMem_empty _
          simp [Gfun, hz, fallback, h0A]
        rw [h0 z1, h0 z2, dist_self]
    obtain ⟨C, hC⟩ := hG_bdd
    refine ⟨⟨⟨Gfun, hG_cont⟩, C, hC⟩, fun a => ?_⟩
    simp [Gfun, a.2]
  have hDown_cont : Continuous valX := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy0 : y = mkX 0
    · subst hy0
      rw [continuousAt_def]
      intro s hs
      rw [valX_mkX, Metric.mem_nhds_iff] at hs
      rcases hs with ⟨ε, hε, hball⟩
      rw [mem_nhds_iff]
      refine ⟨{z : XType | |valX z| < ε}, ?_, ?_, ?_⟩
      · intro z hz
        exact hball (by simpa [Metric.mem_ball, Real.dist_eq] using hz)
      · rw [myTop_isOpen_iff]
        intro _
        exact ⟨ε, hε, ∅, Set.countable_empty, fun x hx _ => hx⟩
      · simp [valX_mkX, hε]
    · have hyv : valX y ≠ 0 := fun h => hy0 (XType_ext h)
      have hy_open : IsOpen {y} := by
        simpa [mkX, valX] using singleton_isOpen_of_ne_zero hyv
      exact continuousAt_const.congr
        (Filter.eventually_of_mem (hy_open.mem_nhds rfl) fun z hz => by
          rw [Set.mem_singleton_iff.mp hz])
  have hCIW : HasCountableInjectiveWeight XType := by
    refine ⟨fun y _ => valX y, continuous_pi fun _ => hDown_cont, fun x y hxy => ?_⟩
    exact XType_ext (congrFun hxy 0)
  have h_disc := @hmain XType instTop instT35 hBD hCIW
  let f : C(XType, ℝ) := ⟨fun y => max 0 (valX y), continuous_const.max hDown_cont⟩
  have h_open_cl := h_disc f
  let S : Set XType := {y : XType | f y ≠ 0}
  have hS_iff : ∀ y : XType, y ∈ S ↔ 0 < valX y := by
    intro y
    change max 0 (valX y) ≠ 0 ↔ 0 < valX y
    constructor
    · intro hne
      by_contra hle
      push Not at hle
      exact hne (max_eq_left hle)
    · intro hpos
      exact ne_of_gt (lt_max_of_lt_right hpos)
  have h0_cl : mkX 0 ∈ closure S := by
    rw [mem_closure_iff]
    intro W hW hW0
    rw [myTop_isOpen_iff] at hW
    rcases hW hW0 with ⟨ε, hε, C, hC, hsub⟩
    obtain ⟨x, hx_Ioo, hx_notC⟩ := exists_mem_Ioo_not_mem hε hC
    refine ⟨mkX x, hsub x ?_ hx_notC, (hS_iff _).mpr hx_Ioo.1⟩
    rw [abs_of_pos hx_Ioo.1]
    exact hx_Ioo.2
  rw [myTop_isOpen_iff] at h_open_cl
  rcases h_open_cl h0_cl with ⟨ε, hε, C, hC, hsub⟩
  obtain ⟨y, hy_Ioo, hy_notC⟩ := exists_mem_Ioo_not_mem (neg_lt_zero.mpr hε) hC
  have hy_cl : mkX y ∈ closure S := by
    refine hsub y ?_ hy_notC
    rw [abs_of_neg hy_Ioo.2]
    linarith [hy_Ioo.1]
  have hy_ne0 : y ≠ 0 := ne_of_lt hy_Ioo.2
  have hy_open : IsOpen {mkX y} := singleton_isOpen_of_ne_zero hy_ne0
  rw [mem_closure_iff] at hy_cl
  rcases hy_cl {mkX y} hy_open rfl with ⟨z, hz_mem, hz_S⟩
  rw [Set.mem_singleton_iff] at hz_mem
  rw [hz_mem, hS_iff, valX_mkX] at hz_S
  linarith [hy_Ioo.2]
