import OMAStatements.S_mo_278909

open OMA.S_mo_278909

section Helpers

private lemma baer_idempotent {S : Type*} [Ring S] {N : Type*} [AddCommGroup N] [Module S N]
    (hN : IsBaer S N) (U : Submodule S N) :
    ∃ e : Module.End S N, e * e = e ∧ U ≤ LinearMap.ker e ∧
      ∀ M₁ M₂ : Submodule S N, IsCompl M₁ M₂ → U ≤ M₁ → LinearMap.ker e ≤ M₁ := by
  obtain ⟨V, hcomp⟩ := hN U
  have h1 : (1 : Module.End S N) ∈ annihilator U ⊔ V := by
    rw [hcomp.sup_eq_top]
    trivial
  obtain ⟨e, he, p, hp, hep⟩ := Submodule.mem_sup.mp h1
  have hp_eq : p = 1 - e := eq_sub_of_add_eq' hep
  have h_ann_mul : ∀ g ∈ annihilator U, g * p = 0 := by
    intro g hg
    have hmem1 : g * p ∈ annihilator U := by
      rw [hp_eq, mul_sub, mul_one]
      exact (annihilator U).sub_mem hg ((annihilator U).smul_mem g he)
    have hmem2 : g * p ∈ V := V.smul_mem g hp
    have hbot : g * p ∈ annihilator U ⊓ V := ⟨hmem1, hmem2⟩
    rw [hcomp.inf_eq_bot] at hbot
    exact hbot
  have hee : e * e = e := by
    have h0 := h_ann_mul e he
    rw [hp_eq, mul_sub, mul_one, sub_eq_zero] at h0
    exact h0.symm
  refine ⟨e, hee, ?_, ?_⟩
  · intro x hx
    exact he x hx
  · intro M₁ M₂ hc hUM₁ x hx
    let q : Module.End S N := M₂.subtype.comp (Submodule.projectionOnto M₂ M₁ hc.symm)
    have hq_ann : q ∈ annihilator U := by
      intro y hy
      have hy0 : Submodule.projectionOnto M₂ M₁ hc.symm y = 0 := by
        rw [← LinearMap.mem_ker, Submodule.ker_projectionOnto hc.symm]
        exact hUM₁ hy
      simp [q, hy0]
    have hq_eq : q = q * e := by
      have h0 := h_ann_mul q hq_ann
      rw [hp_eq, mul_sub, mul_one, sub_eq_zero] at h0
      exact h0
    have hqx : q x = 0 := by
      calc q x = (q * e) x := by rw [← hq_eq]
        _ = q (e x) := rfl
        _ = q 0 := by rw [LinearMap.mem_ker.mp hx]
        _ = 0 := map_zero q
    have hproj : Submodule.projectionOnto M₂ M₁ hc.symm x = 0 := by
      apply Subtype.ext
      simpa [q] using hqx
    rw [← Submodule.ker_projectionOnto hc.symm]
    exact LinearMap.mem_ker.mpr hproj

private lemma isCompl_ker_range_of_idem {S : Type*} [Ring S] {N : Type*} [AddCommGroup N] [Module S N]
    {e : Module.End S N} (hee : e * e = e) :
    IsCompl (LinearMap.ker e) (LinearMap.range e) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨hx, y, rfl⟩
      have heey : e (e y) = e y := LinearMap.congr_fun hee y
      rw [hx] at heey
      exact heey.symm
    · rintro rfl
      exact ⟨map_zero e, 0, map_zero e⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : x = (x - e x) + e x := (sub_add_cancel x (e x)).symm
    rw [hx]
    refine Submodule.add_mem_sup ?_ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact (LinearMap.congr_fun hee x).symm

private lemma isCompl_ker_range_of_retraction {S : Type*} [Ring S] {N K : Type*}
    [AddCommGroup N] [Module S N] [AddCommGroup K] [Module S K]
    (i : K →ₗ[S] N) (r : N →ₗ[S] K) (hri : r.comp i = LinearMap.id) :
    IsCompl (LinearMap.ker r) (LinearMap.range i) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨hx, y, rfl⟩
      have hy : r (i y) = y := LinearMap.congr_fun hri y
      rw [hx] at hy
      rw [← hy, map_zero]
    · rintro rfl
      exact ⟨map_zero r, 0, map_zero i⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : x = (x - i (r x)) + i (r x) := (sub_add_cancel x (i (r x))).symm
    rw [hx]
    refine Submodule.add_mem_sup ?_ ⟨r x, rfl⟩
    rw [LinearMap.mem_ker, map_sub]
    have hri' : r (i (r x)) = r x := by simpa using LinearMap.congr_fun hri (r x)
    rw [hri', sub_self]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_278909.main := by
  intro R _ N K _ _ _ _ hN _ ⟨i₁, r₁, hr₁⟩ ⟨i₂, r₂, hr₂⟩
  have hr₁' : ∀ x, r₁ (i₁ x) = x := fun x => by simpa using LinearMap.congr_fun hr₁ x
  have hr₂' : ∀ x, r₂ (i₂ x) = x := fun x => by simpa using LinearMap.congr_fun hr₂ x
  let f : Module.End (MulOpposite R) N := i₂.comp i₁
  let r : Module.End (MulOpposite R) N := r₁.comp r₂
  have hrf' : ∀ x, r (f x) = x := fun x => by
    change r₁ (r₂ (i₂ (i₁ x))) = x
    rw [hr₂', hr₁']
  let A₀ : Submodule (MulOpposite R) N := LinearMap.ker r₂
  have hA₀ : IsCompl A₀ (LinearMap.range i₂) := isCompl_ker_range_of_retraction i₂ r₂ hr₂
  let W : Submodule (MulOpposite R) N := ⨆ n : ℕ, Submodule.map (f ^ n) A₀
  have hfW_eq : Submodule.map f W = ⨆ n : ℕ, Submodule.map (f ^ (n + 1)) A₀ := by
    simp only [W, Submodule.map_iSup]
    refine iSup_congr fun n => ?_
    rw [← Submodule.map_comp, pow_succ']
    rfl
  have hW_eq : W = A₀ ⊔ Submodule.map f W := by
    apply le_antisymm
    · refine iSup_le fun n => ?_
      cases n with
      | zero =>
        intro x hx
        rcases hx with ⟨y, hy, rfl⟩
        exact Submodule.mem_sup_left (by simpa using hy)
      | succ n =>
        refine le_trans ?_ le_sup_right
        rw [hfW_eq]
        exact le_iSup (fun k => Submodule.map (f ^ (k + 1)) A₀) n
    · refine sup_le ?_ ?_
      · intro x hx
        exact Submodule.mem_iSup_of_mem 0 ⟨x, hx, by simp⟩
      · rw [hfW_eq]
        exact iSup_le fun n => le_iSup (fun k => Submodule.map (f ^ k) A₀) (n + 1)
  obtain ⟨e, hee, hWD, hDmin⟩ := baer_idempotent hN W
  let D : Submodule (MulOpposite R) N := LinearMap.ker e
  let E : Submodule (MulOpposite R) N := LinearMap.range e
  have hDE : IsCompl D E := isCompl_ker_range_of_idem hee
  obtain ⟨e', he'e', hfWD', hD'min⟩ := baer_idempotent hN (Submodule.map f W)
  let D' : Submodule (MulOpposite R) N := LinearMap.ker e'
  let E' : Submodule (MulOpposite R) N := LinearMap.range e'
  have hD'E' : IsCompl D' E' := isCompl_ker_range_of_idem he'e'
  let p : Module.End (MulOpposite R) N := 1 - e
  have hpp : p * p = p := by
    calc p * p = (1 - e) * (1 - e) := rfl
      _ = 1 - e - e + e * e := by noncomm_ring
      _ = 1 - e := by rw [hee]; abel
  have hp_mem_D : ∀ x, p x ∈ D := by
    intro x
    rw [LinearMap.mem_ker]
    change (e * (1 - e)) x = 0
    have he1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, hee, sub_self]
    rw [he1, LinearMap.zero_apply]
  have hp_eq_D : ∀ x ∈ D, p x = x := by
    intro x hx
    change x - e x = x
    rw [LinearMap.mem_ker.mp hx, sub_zero]
  have hp_eq_E : ∀ x ∈ E, p x = 0 := by
    rintro _ ⟨y, rfl⟩
    change e y - e (e y) = 0
    have heey : e (e y) = e y := LinearMap.congr_fun hee y
    rw [heey, sub_self]
  have hD'_eq : D' = Submodule.map f D := by
    apply le_antisymm
    · let πD : Module.End (MulOpposite R) N := f.comp (p.comp r)
      have hπD_idem : πD * πD = πD := by
        ext x
        change f (p (r (f (p (r x))))) = f (p (r x))
        rw [hrf' (p (r x))]
        have hpp' : p (p (r x)) = p (r x) := LinearMap.congr_fun hpp (r x)
        rw [hpp']
      have hπD_range : LinearMap.range πD = Submodule.map f D := by
        apply le_antisymm
        · rintro _ ⟨x, rfl⟩
          exact ⟨p (r x), hp_mem_D (r x), rfl⟩
        · rintro _ ⟨d, hd, rfl⟩
          refine ⟨f d, ?_⟩
          change f (p (r (f d))) = f d
          rw [hrf' d, hp_eq_D d hd]
      have hcomp_fD : IsCompl (Submodule.map f D) (LinearMap.ker πD) := by
        rw [← hπD_range]
        exact (isCompl_ker_range_of_idem hπD_idem).symm
      exact hD'min (Submodule.map f D) (LinearMap.ker πD) hcomp_fD (Submodule.map_mono hWD)
    · have hrf : r.comp f = LinearMap.id := by ext x; exact hrf' x
      have hfr : IsCompl (LinearMap.range f) (LinearMap.ker r) :=
        (isCompl_ker_range_of_retraction f r hrf).symm
      have hfW_range : Submodule.map f W ≤ LinearMap.range f := by
        rintro _ ⟨w, _, rfl⟩
        exact ⟨w, rfl⟩
      have hD'_range : D' ≤ LinearMap.range f :=
        hD'min (LinearMap.range f) (LinearMap.ker r) hfr hfW_range
      have hcomap_comp : IsCompl (Submodule.comap f D')
          (Submodule.comap f (LinearMap.range f ⊓ E')) := by
        rw [isCompl_iff]
        constructor
        · rw [disjoint_iff]
          ext x
          simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot]
          constructor
          · rintro ⟨hxD', _, hxE'⟩
            have hbot : f x ∈ D' ⊓ E' := ⟨hxD', hxE'⟩
            rw [hD'E'.inf_eq_bot, Submodule.mem_bot] at hbot
            have hx0 := congrArg r hbot
            simpa [hrf' x] using hx0
          · rintro rfl
            simp
        · rw [codisjoint_iff, eq_top_iff]
          intro x _
          have hfx_top : f x ∈ D' ⊔ E' := by rw [hD'E'.sup_eq_top]; trivial
          obtain ⟨d', hd', y', hy', hsum⟩ := Submodule.mem_sup.mp hfx_top
          have hd'_range : d' ∈ LinearMap.range f := hD'_range hd'
          obtain ⟨a, rfl⟩ := hd'_range
          have hy'_range : y' ∈ LinearMap.range f := by
            have hy_eq : y' = f x - f a := eq_sub_of_add_eq' hsum
            rw [hy_eq]
            exact ⟨x - a, map_sub f x a⟩
          obtain ⟨b, hb⟩ := hy'_range
          have hfab : f (a + b) = f x := by rw [map_add, hb, hsum]
          have hab : a + b = x := by
            have := congrArg r hfab
            simpa [hrf'] using this
          rw [← hab]
          refine Submodule.add_mem_sup ?_ ?_
          · exact hd'
          · exact ⟨⟨b, rfl⟩, hb ▸ hy'⟩
      have hW_comap : W ≤ Submodule.comap f D' := fun w hw => hfWD' ⟨w, hw, rfl⟩
      have hD_comap : D ≤ Submodule.comap f D' :=
        hDmin (Submodule.comap f D') (Submodule.comap f (LinearMap.range f ⊓ E')) hcomap_comp hW_comap
      rintro _ ⟨d, hd, rfl⟩
      exact hD_comap hd
  have hD'_le_D : D' ≤ D :=
    hD'min D E hDE (le_trans (le_sup_right.trans hW_eq.symm.le) hWD)
  have hD_eq : D = A₀ ⊔ D' := by
    apply le_antisymm
    · have hD'_range_i2 : D' ≤ LinearMap.range i₂ := by
        rw [hD'_eq]
        rintro _ ⟨d, _, rfl⟩
        exact ⟨i₁ d, rfl⟩
      have hcomp_sum : IsCompl (A₀ ⊔ D') (LinearMap.range i₂ ⊓ E') := by
        rw [isCompl_iff]
        constructor
        · rw [disjoint_iff]
          ext x
          simp only [Submodule.mem_inf, Submodule.mem_bot]
          constructor
          · rintro ⟨hxAD', hx_i2, hxE'⟩
            obtain ⟨a, ha, d', hd', rfl⟩ := Submodule.mem_sup.mp hxAD'
            have ha_i2 : a ∈ LinearMap.range i₂ := by
              have ha_eq : a = (a + d') - d' := (add_sub_cancel_right a d').symm
              rw [ha_eq]
              exact (LinearMap.range i₂).sub_mem hx_i2 (hD'_range_i2 hd')
            have ha0 : a = 0 := by
              have hbot : a ∈ A₀ ⊓ LinearMap.range i₂ := ⟨ha, ha_i2⟩
              rw [hA₀.inf_eq_bot] at hbot
              exact hbot
            have hd'0 : a + d' = 0 := by
              rw [ha0, zero_add] at hxE' ⊢
              have hbot : d' ∈ D' ⊓ E' := ⟨hd', hxE'⟩
              rw [hD'E'.inf_eq_bot] at hbot
              exact hbot
            exact hd'0
          · rintro rfl
            exact ⟨Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _⟩
        · rw [codisjoint_iff, eq_top_iff]
          intro x _
          have hx_top : x ∈ A₀ ⊔ LinearMap.range i₂ := by rw [hA₀.sup_eq_top]; trivial
          obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp hx_top
          have hy_top : y ∈ D' ⊔ E' := by rw [hD'E'.sup_eq_top]; trivial
          obtain ⟨d', hd', z, hz, hy_sum⟩ := Submodule.mem_sup.mp hy_top
          have hz_i2 : z ∈ LinearMap.range i₂ := by
            have hz_eq : z = y - d' := eq_sub_of_add_eq' hy_sum
            rw [hz_eq]
            exact (LinearMap.range i₂).sub_mem hy (hD'_range_i2 hd')
          rw [← hy_sum, ← add_assoc]
          exact Submodule.add_mem_sup (Submodule.add_mem_sup ha hd') ⟨hz_i2, hz⟩
      have hW_sub : W ≤ A₀ ⊔ D' :=
        hW_eq.le.trans (sup_le le_sup_left (le_trans hfWD' le_sup_right))
      exact hDmin (A₀ ⊔ D') (LinearMap.range i₂ ⊓ E') hcomp_sum hW_sub
    · exact sup_le (le_trans (le_sup_left.trans hW_eq.symm.le) hWD) hD'_le_D
  let Φ : N →ₗ[MulOpposite R] K := i₁.comp p + r₂.comp e
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have hix : i₂ (Φ x) = 0 := by rw [hx, map_zero]
      have hix' : f (p x) + i₂ (r₂ (e x)) = 0 := by
        simpa [Φ, f, map_add] using hix
      have h_ker : e x - i₂ (r₂ (e x)) ∈ A₀ := by
        rw [LinearMap.mem_ker, map_sub, hr₂' (r₂ (e x)), sub_self]
      have h_fp_D : f (p x) ∈ D := by
        apply hD'_le_D
        rw [hD'_eq]
        exact ⟨p x, hp_mem_D x, rfl⟩
      have h_ex_D : e x ∈ D := by
        have heq : e x = (e x - i₂ (r₂ (e x))) - f (p x) := by
          have : i₂ (r₂ (e x)) = - f (p x) := eq_neg_of_add_eq_zero_right hix'
          rw [this, sub_neg_eq_add, add_sub_cancel_right]
        rw [heq]
        exact D.sub_mem (hD_eq ▸ Submodule.mem_sup_left h_ker) h_fp_D
      have hex0 : e x = 0 := by
        have hbot : e x ∈ D ⊓ E := ⟨h_ex_D, ⟨x, rfl⟩⟩
        rw [hDE.inf_eq_bot, Submodule.mem_bot] at hbot
        exact hbot
      have hpx0 : p x = 0 := by
        have hfp0 : f (p x) = 0 := by simpa [hex0] using hix'
        have := congrArg r hfp0
        simpa [hrf' (p x)] using this
      calc x = p x + e x := (sub_add_cancel x (e x)).symm
        _ = 0 := by rw [hpx0, hex0, add_zero]
    · intro k
      have hk_top : i₂ k ∈ D ⊔ E := by rw [hDE.sup_eq_top]; trivial
      obtain ⟨d, hd, z, hz, hsum1⟩ := Submodule.mem_sup.mp hk_top
      rw [hD_eq] at hd
      obtain ⟨a, ha, d', hd', rfl⟩ := Submodule.mem_sup.mp hd
      rw [hD'_eq] at hd'
      obtain ⟨d₀, hd₀, rfl⟩ := hd'
      refine ⟨d₀ + z, ?_⟩
      have hpx : p (d₀ + z) = d₀ := by
        rw [map_add, hp_eq_D d₀ hd₀, hp_eq_E z hz, add_zero]
      have hex : e (d₀ + z) = z := by
        have hdz : d₀ + z - p (d₀ + z) = e (d₀ + z) := by
          change d₀ + z - (d₀ + z - e (d₀ + z)) = e (d₀ + z)
          abel
        rw [← hdz, hpx, add_sub_cancel_left]
      have hΦx : Φ (d₀ + z) = i₁ d₀ + r₂ z := by
        simp [Φ, hpx, hex]
      have hr2_ik : r₂ (i₂ k) = k := hr₂' k
      have hr2_a : r₂ a = 0 := LinearMap.mem_ker.mp ha
      have hr2_fd0 : r₂ (f d₀) = i₁ d₀ := hr₂' (i₁ d₀)
      calc Φ (d₀ + z) = i₁ d₀ + r₂ z := hΦx
        _ = r₂ a + r₂ (f d₀) + r₂ z := by rw [hr2_a, zero_add, hr2_fd0]
        _ = r₂ (a + f d₀ + z) := by simp only [map_add]
        _ = r₂ (i₂ k) := by rw [hsum1]
        _ = k := hr2_ik
  exact ⟨LinearEquiv.ofBijective Φ hΦ_bij⟩
