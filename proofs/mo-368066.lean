import OMAStatements.S_mo_368066

namespace MO368066

open scoped BigOperators
open Metric Filter Topology

private lemma ultra_retract {M : Type*} [MetricSpace M] [IsUltrametricDist M]
    (A : Set M) (hA_closed : IsClosed A) (hA_ne : A.Nonempty) :
    ∃ r : M → A, Continuous r ∧ ∀ a : A, r a.1 = a := by
  classical
  let δ : M → ℝ := fun x => infDist x A
  let B : M → Set M := fun x => ball x (δ x)
  have hδ_pos : ∀ {x}, x ∉ A → 0 < δ x := fun {x} hx => by
    have hnot : x ∉ closure A := by rw [hA_closed.closure_eq]; exact hx
    exact (infDist_pos_iff_notMem_closure hA_ne).mp hnot
  have hB_eq : ∀ {x y}, x ∉ A → y ∈ B x → y ∉ A ∧ δ y = δ x ∧ B y = B x := by
    intro x y hx hy
    have hxy : dist x y < δ x := mem_ball'.mp hy
    have hy_not : y ∉ A := notMem_of_dist_lt_infDist hxy
    have hdist_eq : ∀ a ∈ A, dist y a = dist x a := by
      intro a ha
      have hlt : dist x y < dist x a := lt_of_lt_of_le hxy (infDist_le_dist_of_mem ha)
      rw [dist_comm x y] at hlt
      have hmax := IsUltrametricDist.dist_eq_max_of_dist_ne_dist y x a (ne_of_lt hlt)
      rwa [max_eq_right hlt.le] at hmax
    have hδ_eq : δ y = δ x := le_antisymm
      ((le_infDist hA_ne).mpr fun a ha => (hdist_eq a ha) ▸ infDist_le_dist_of_mem ha)
      ((le_infDist hA_ne).mpr fun a ha => (hdist_eq a ha).symm ▸ infDist_le_dist_of_mem ha)
    have hBall_eq : B y = B x := by
      dsimp [B]
      rw [hδ_eq]
      exact (IsUltrametricDist.ball_eq_of_mem (mem_ball'.mpr hxy)).symm
    exact ⟨hy_not, hδ_eq, hBall_eq⟩
  have hpick_ball : ∀ S : Set M, (∃ x ∉ A, B x = S) →
      ∃ (x₀ : M) (a₀ : A), x₀ ∉ A ∧ B x₀ = S ∧ dist x₀ a₀.1 < 2 * δ x₀ := by
    rintro S ⟨x, hx, rfl⟩
    have hlt : δ x < 2 * δ x := by linarith [hδ_pos hx]
    obtain ⟨a, haA, hxa⟩ := (infDist_lt_iff hA_ne).mp hlt
    exact ⟨x, ⟨a, haA⟩, hx, rfl, hxa⟩
  let pickA : Set M → A := fun S =>
    if h : ∃ x ∉ A, B x = S then (hpick_ball S h).choose_spec.choose else ⟨hA_ne.some, hA_ne.some_mem⟩
  let r : M → A := fun x => if hx : x ∈ A then ⟨x, hx⟩ else pickA (B x)
  refine ⟨r, continuous_iff_continuousAt.mpr fun x => ?_, fun a => by simp [r, a.2]⟩
  by_cases hxA : x ∈ A
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 3, by positivity, fun {y} hy => ?_⟩
    rw [Subtype.dist_eq, show (r x).1 = x by simp [r, hxA]]
    by_cases hyA : y ∈ A
    · rw [show (r y).1 = y by simp [r, hyA]]
      exact hy.trans (by linarith)
    · have hex : ∃ z ∉ A, B z = B y := ⟨y, hyA, rfl⟩
      let x₀ := (hpick_ball (B y) hex).choose
      let a₀ := (hpick_ball (B y) hex).choose_spec.choose
      have hspec := (hpick_ball (B y) hex).choose_spec.choose_spec
      have hy_eq : r y = a₀ := by simp [r, hyA, pickA, hex, a₀]
      rw [hy_eq]
      have hy_in_Bx0 : y ∈ B x₀ := by
        rw [hspec.2.1]
        exact mem_ball_self (hδ_pos hyA)
      have hxy0 : dist x₀ y < δ x₀ := mem_ball'.mp hy_in_Bx0
      have hδ_le : δ x₀ ≤ dist x₀ x := infDist_le_dist_of_mem hxA
      have hδy_le : δ y ≤ dist y x := infDist_le_dist_of_mem hxA
      have hδ_eq : δ y = δ x₀ := by
        have := (hB_eq hspec.1 hy_in_Bx0).2.1
        exact this
      have hδx0_lt : δ x₀ < ε / 3 := by
        rw [← hδ_eq]
        exact hδy_le.trans_lt hy
      have hx0_x : dist x₀ x ≤ max (dist x₀ y) (dist y x) := dist_triangle_max x₀ y x
      have hx0_x_lt : dist x₀ x < ε / 3 := by
        refine hx0_x.trans_lt (max_lt ?_ hy)
        exact hxy0.trans hδx0_lt
      have ha0_x0 : dist a₀.1 x₀ < 2 * ε / 3 := by
        rw [dist_comm]
        exact hspec.2.2.trans (by linarith)
      have ha0_x : dist a₀.1 x ≤ max (dist a₀.1 x₀) (dist x₀ x) := dist_triangle_max a₀.1 x₀ x
      exact ha0_x.trans_lt (max_lt (ha0_x0.trans (by linarith)) (hx0_x_lt.trans (by linarith)))
  · have hopen : B x ∈ nhds x := isOpen_ball.mem_nhds (mem_ball_self (hδ_pos hxA))
    have hconst : ∀ y ∈ B x, r y = r x := by
      intro y hy
      obtain ⟨hy_not, _, hBy⟩ := hB_eq hxA hy
      simp [r, hxA, hy_not, hBy]
    exact ContinuousAt.congr_of_eventuallyEq continuousAt_const
      (Filter.eventually_of_mem hopen hconst)

private lemma norm_sum_le_max {Ω : Type*} [NormedField Ω]
    (hultra : ∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {ι : Type*} (s : Finset ι) (u : ι → Ω) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ i ∈ s, ‖u i‖ ≤ C) :
    ‖∑ i ∈ s, u i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (hultra _ _).trans (max_le (hu a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))

private lemma ultra_summable {Ω : Type*} [NormedField Ω] [CompleteSpace Ω]
    (hultra : ∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {u : ℤ → Ω} (hu : ∀ ε : ℝ, 0 < ε → {i : ℤ | ε ≤ ‖u i‖}.Finite) :
    Summable u := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hfin : {i : ℤ | ε / 2 ≤ ‖u i‖}.Finite := hu (ε / 2) (by positivity)
  refine ⟨hfin.toFinset, fun t ht => ?_⟩
  have hle : ‖∑ i ∈ t, u i‖ ≤ ε / 2 := by
    refine norm_sum_le_max hultra t u (by positivity) fun i hi => ?_
    have hnotin : i ∉ hfin.toFinset := Finset.disjoint_left.mp ht hi
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hnotin
    exact hnotin.le
  linarith

private lemma hahn_bddBelow {F : Type*} [Field F] (f : LaurentSeries F) :
    ∃ N : ℤ, ∀ i : ℤ, f.coeff i ≠ 0 → N ≤ i := by
  by_cases h : f.support.Nonempty
  · refine ⟨f.isPWO_support.isWF.min h, fun i hi => ?_⟩
    exact not_lt.mp (f.isPWO_support.isWF.not_lt_min h hi)
  · rw [Set.not_nonempty_iff_eq_empty] at h
    refine ⟨0, fun i hi => False.elim ?_⟩
    have : i ∈ f.support := hi
    rw [h] at this
    exact this

private lemma ultra_norm_tsum_le {Ω : Type*} [NormedField Ω]
    (hultra : ∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {u : ℤ → Ω} (hu_sum : Summable u) {C : ℝ} (hC : 0 ≤ C) (hu : ∀ i : ℤ, ‖u i‖ ≤ C) :
    ‖∑' i : ℤ, u i‖ ≤ C := by
  have hhas : Tendsto (fun s : Finset ℤ => ∑ i ∈ s, u i) atTop (nhds (∑' i : ℤ, u i)) :=
    hu_sum.hasSum
  have hnorm : Tendsto (fun s : Finset ℤ => ‖∑ i ∈ s, u i‖) atTop (nhds ‖∑' i : ℤ, u i‖) :=
    (continuous_norm.tendsto _).comp hhas
  exact le_of_tendsto hnorm (Eventually.of_forall fun s => norm_sum_le_max hultra s u hC fun i _ => hu i)

theorem main_proof : ∀ (F Ω : Type*) [Field F] [Fintype F] [NormedField Ω] [CompleteSpace Ω],
    ∀ j : AlgebraicClosure (LaurentSeries F) →+* Ω, DenseRange j →
    (∀ a b : Ω, ‖a + b‖ ≤ max ‖a‖ ‖b‖) →
    let e := j.comp (algebraMap (LaurentSeries F) (AlgebraicClosure (LaurentSeries F)))
    (∀ (f : LaurentSeries F) (m : ℤ), ‖e f‖ < (2 : ℝ) ^ (-m) ↔
      ∀ i : ℤ, i ≤ m → f.coeff i = 0) →
    ∃ c : Ω × {y : Ω // 1 < ‖y‖} → Ω, Continuous c ∧
      ∀ f g : LaurentSeries F, ∀ hg : 1 < ‖e g‖,
        c (e f, ⟨e g, hg⟩) =
          ∑' i : ℤ, e (algebraMap F (LaurentSeries F) (f.coeff i)) * (e g) ^ (-i) := by
  intro F Ω _ _ _ _ j _ hultra e he_norm
  classical
  have : IsUltrametricDist Ω := ⟨fun x y z => by
    simpa [dist_eq_norm, sub_add_sub_cancel] using hultra (x - y) (y - z)⟩
  have hconst_le : ∀ a : F, ‖e (algebraMap F (LaurentSeries F) a)‖ ≤ 1 := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    · have hu : IsUnit a := Ne.isUnit ha
      let u : Fˣ := hu.unit
      have hcard : 0 < Fintype.card Fˣ := Fintype.card_pos
      have hpow1 : u ^ Fintype.card Fˣ = 1 := pow_card_eq_one
      have hpow_a : a ^ Fintype.card Fˣ = 1 := by
        have h1 : (u : F) = a := hu.unit_spec
        rw [← h1, ← Units.val_pow_eq_pow_val, hpow1, Units.val_one]
      have hpow_e : (e (algebraMap F (LaurentSeries F) a)) ^ Fintype.card Fˣ = 1 := by
        rw [← map_pow, ← map_pow, hpow_a, map_one, map_one]
      have hnorm_pow : ‖e (algebraMap F (LaurentSeries F) a)‖ ^ Fintype.card Fˣ = 1 := by
        rw [← norm_pow, hpow_e, norm_one]
      by_contra! hgt
      have h1 : 1 < ‖e (algebraMap F (LaurentSeries F) a)‖ ^ Fintype.card Fˣ :=
        one_lt_pow₀ hgt hcard.ne'
      linarith
  have he_inj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext i
    have hlt : ∀ m : ℤ, ‖e f‖ < (2 : ℝ) ^ (-m) := fun m => by
      rw [hf, norm_zero]
      positivity
    exact (he_norm f i).mp (hlt i) i le_rfl
  have hg_ge_two : ∀ g : LaurentSeries F, 1 < ‖e g‖ → 2 ≤ ‖e g‖ := by
    intro g hg
    by_contra! hlt
    have hlt' : ‖e g‖ < (2 : ℝ) ^ (-(-1 : ℤ)) := by simpa using hlt
    have hneg : ∀ i : ℤ, i ≤ -1 → g.coeff i = 0 := (he_norm g (-1)).mp hlt'
    let g0 : LaurentSeries F := algebraMap F (LaurentSeries F) (g.coeff 0)
    let g' : LaurentSeries F := g - g0
    have hg0_coeff : ∀ i : ℤ, g0.coeff i = if i = 0 then g.coeff 0 else 0 := by
      intro i
      have h1 : g0 = HahnSeries.C (g.coeff 0) := by
        dsimp [g0]
        rw [HahnSeries.algebraMap_apply']
        have hC : algebraMap F (PowerSeries F) (g.coeff 0) = PowerSeries.C (g.coeff 0) := rfl
        rw [hC, HahnSeries.ofPowerSeries_C]
      rw [h1, HahnSeries.C_apply]
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    have hg'_coeff : ∀ i : ℤ, i ≤ 0 → g'.coeff i = 0 := by
      intro i hi
      simp only [g', HahnSeries.coeff_sub, hg0_coeff]
      rcases eq_or_lt_of_le hi with rfl | hlt0
      · simp
      · rw [if_neg hlt0.ne, hneg i (Int.le_sub_one_of_lt hlt0), sub_zero]
    have hg'_norm : ‖e g'‖ < (2 : ℝ) ^ (-(0 : ℤ)) := (he_norm g' 0).mpr hg'_coeff
    have hg'_lt1 : ‖e g'‖ < 1 := by simpa using hg'_norm
    have hg0_le1 : ‖e g0‖ ≤ 1 := hconst_le (g.coeff 0)
    have hdecomp : e g = e g0 + e g' := by
      rw [← map_add]
      congr 1
      simp [g']
    have hle1 : ‖e g‖ ≤ 1 := by
      rw [hdecomp]
      exact (hultra _ _).trans (max_le hg0_le1 hg'_lt1.le)
    linarith
  have hA_closed : IsClosed (Set.range e) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u x hu_mem hx_lim
    choose seq hseq using hu_mem
    have hu_eq : (fun n => e (seq n)) = u := funext hseq
    rw [← hu_eq] at hx_lim
    have hcauchy : CauchySeq (fun n => e (seq n)) := hx_lim.cauchySeq
    have hcoeff_stab : ∀ i : ℤ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, (seq m).coeff i = (seq n).coeff i := by
      intro i
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy ((2 : ℝ) ^ (-i)) (by positivity)
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdist : ‖e (seq m - seq n)‖ < (2 : ℝ) ^ (-i) := by
        rw [map_sub, ← dist_eq_norm]
        exact hN m hm n hn
      have hzero := (he_norm (seq m - seq n) i).mp hdist i le_rfl
      rw [HahnSeries.coeff_sub, sub_eq_zero] at hzero
      exact hzero
    choose N_stab hN_stab using hcoeff_stab
    let c_lim : ℤ → F := fun i => (seq (N_stab i)).coeff i
    have hc_eq : ∀ i : ℤ, ∀ n ≥ N_stab i, (seq n).coeff i = c_lim i := fun i n hn =>
      hN_stab i n hn (N_stab i) le_rfl
    obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff.mp hcauchy 1 zero_lt_one
    obtain ⟨M, hM⟩ := exists_nat_gt ‖e (seq n₀)‖
    have hM_lt : ∀ n ≥ n₀, ‖e (seq n)‖ < (2 : ℝ) ^ (-(-(M : ℤ))) := by
      intro n hn
      have hdiff : ‖e (seq n) - e (seq n₀)‖ < 1 := by
        rw [← dist_eq_norm]
        exact hn₀ n hn n₀ le_rfl
      have hbound : ‖e (seq n)‖ ≤ max ‖e (seq n) - e (seq n₀)‖ ‖e (seq n₀)‖ := by
        have := hultra (e (seq n) - e (seq n₀)) (e (seq n₀))
        simpa [sub_add_cancel] using this
      have h2M : (M : ℝ) < (2 : ℝ) ^ (M : ℤ) := by
        have : (M : ℝ) < 2 ^ M := by
          clear * -
          induction M with
          | zero => norm_num
          | succ m ih =>
            push_cast
            have hm : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
            linarith [show (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m by ring]
        simpa using this
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (M : ℤ) := one_le_zpow₀ (by norm_num) (Int.natCast_nonneg M)
      have hmax : max ‖e (seq n) - e (seq n₀)‖ ‖e (seq n₀)‖ < (2 : ℝ) ^ (-(-(M : ℤ))) := by
        rw [neg_neg]
        exact max_lt (lt_of_lt_of_le hdiff h1_le) (hM.trans h2M)
      exact hbound.trans_lt hmax
    have hc_zero : ∀ i : ℤ, i ≤ -(M : ℤ) → c_lim i = 0 := by
      intro i hi
      let n := max n₀ (N_stab i)
      rw [← hc_eq i n (le_max_right _ _)]
      exact (he_norm (seq n) (-(M : ℤ))).mp (hM_lt n (le_max_left _ _)) i hi
    have hsupp : BddBelow (Function.support c_lim) :=
      ⟨-(M : ℤ) + 1, fun i hi => not_lt.mp fun hlt => hi (hc_zero i (by linarith))⟩
    let f : LaurentSeries F := HahnSeries.ofSuppBddBelow c_lim hsupp
    have hf_lim : Tendsto (fun n => e (seq n)) atTop (nhds (e f)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      have h2K : (2 : ℝ) ^ (-(K : ℤ)) < ε := by
        have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK.le
        have hlt : 1 / ε < (2 : ℝ) ^ K := by
          have : (K : ℝ) < 2 ^ K := by
            clear * -
            induction K with
            | zero => norm_num
            | succ m ih =>
              push_cast
              have hm : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
              linarith [show (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m by ring]
          exact hK.trans this
        have h1 : (2 : ℝ) ^ (-(K : ℤ)) = ((2 : ℝ) ^ K)⁻¹ := by simp [zpow_neg]
        rw [h1, inv_lt_comm₀ (by positivity) hε]
        simpa [one_div] using hlt
      let N := max n₀ ((Finset.Icc (-(M : ℤ)) (K : ℤ)).sup N_stab)
      refine ⟨N, fun n hn => ?_⟩
      have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
      have hcoeff_match : ∀ i : ℤ, i ≤ (K : ℤ) → (seq n - f).coeff i = 0 := by
        intro i hi
        rw [HahnSeries.coeff_sub, sub_eq_zero]
        change (seq n).coeff i = c_lim i
        by_cases hltM : i ≤ -(M : ℤ)
        · rw [hc_zero i hltM]
          exact (he_norm (seq n) (-(M : ℤ))).mp (hM_lt n hn0) i hltM
        · push Not at hltM
          have hi_mem : i ∈ Finset.Icc (-(M : ℤ)) (K : ℤ) := Finset.mem_Icc.mpr ⟨hltM.le, hi⟩
          have hNi : N_stab i ≤ n :=
            (Finset.le_sup hi_mem).trans ((le_max_right _ _).trans hn)
          exact hc_eq i n hNi
      have hnorm_lt : ‖e (seq n - f)‖ < (2 : ℝ) ^ (-(K : ℤ)) :=
        (he_norm (seq n - f) (K : ℤ)).mpr hcoeff_match
      rw [dist_eq_norm, ← map_sub]
      exact hnorm_lt.trans h2K
    have hx_eq : x = e f := tendsto_nhds_unique hx_lim hf_lim
    exact ⟨f, hx_eq.symm⟩
  let Ω₁ := {y : Ω // 1 < ‖y‖}
  let A : Set Ω := Set.range e
  let A₁ : Set Ω₁ := {y : Ω₁ | y.1 ∈ A}
  have hA_ne : A.Nonempty := ⟨e 0, 0, rfl⟩
  have hg_witness : 1 < ‖e (HahnSeries.single (-1 : ℤ) (1 : F))‖ := by
    by_contra! hle
    have hlt : ‖e (HahnSeries.single (-1 : ℤ) (1 : F))‖ < (2 : ℝ) ^ (-(-1 : ℤ)) := by
      have : (2 : ℝ) ^ (-(-1 : ℤ)) = 2 := by norm_num
      linarith
    have hz := (he_norm (HahnSeries.single (-1 : ℤ) (1 : F)) (-1)).mp hlt (-1) le_rfl
    simp at hz
  have hA₁_ne : A₁.Nonempty := ⟨⟨e (HahnSeries.single (-1 : ℤ) (1 : F)), hg_witness⟩, ⟨_, rfl⟩⟩
  have hA₁_closed : IsClosed A₁ := hA_closed.preimage continuous_subtype_val
  obtain ⟨r₁, hr₁_cont, hr₁_id⟩ := ultra_retract A hA_closed hA_ne
  obtain ⟨r₂, hr₂_cont, hr₂_id⟩ := ultra_retract A₁ hA₁_closed hA₁_ne
  let invA : A → LaurentSeries F := fun x => Classical.choose x.2
  have hinvA : ∀ x : A, e (invA x) = x.1 := fun x => Classical.choose_spec x.2
  have hinvA_e : ∀ f : LaurentSeries F, invA ⟨e f, ⟨f, rfl⟩⟩ = f := fun f =>
    he_inj (hinvA ⟨e f, ⟨f, rfl⟩⟩)
  let term : LaurentSeries F → Ω → ℤ → Ω := fun f z i =>
    e (algebraMap F (LaurentSeries F) (f.coeff i)) * z ^ (-i)
  have hterm_summable : ∀ (f : LaurentSeries F) (z : Ω), 1 < ‖z‖ → Summable (term f z) := by
    intro f z hz
    apply ultra_summable hultra
    intro ε hε
    obtain ⟨N, hN⟩ := hahn_bddBelow f
    have hz_pow : Tendsto (fun k : ℕ => ‖z‖ ^ (- (k : ℤ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => (‖z‖⁻¹) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hz)
      simpa [zpow_neg, zpow_natCast, inv_pow] using h1
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hz_pow ε hε
    have hfin : (Finset.Icc N (K : ℤ) : Set ℤ).Finite := Finset.finite_toSet _
    refine hfin.subset fun i hi => ?_
    rw [Set.mem_ofPred_eq] at hi
    rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra hnot
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hltN | hgtK
    · have hfc0 : f.coeff i = 0 := by
        by_contra hc
        exact absurd (hN i hc) (not_le_of_gt hltN)
      simp only [term, hfc0, map_zero, zero_mul, norm_zero] at hi
      linarith
    · have hi0 : 0 ≤ i := le_trans (Int.natCast_nonneg K) hgtK.le
      lift i to ℕ using hi0 with m
      have hmK : K ≤ m := by exact_mod_cast hgtK.le
      have hzm : ‖z‖ ^ (-(m : ℤ)) < ε := by
        simpa [Real.dist_eq, abs_of_nonneg (zpow_nonneg (norm_nonneg z) _)] using hK m hmK
      have hnorm_term : ‖term f z (m : ℤ)‖ ≤ ‖z‖ ^ (-(m : ℤ)) := by
        simp only [term, norm_mul, norm_zpow]
        calc ‖e (algebraMap F (LaurentSeries F) (f.coeff (m : ℤ)))‖ * ‖z‖ ^ (-(m : ℤ))
            ≤ 1 * ‖z‖ ^ (-(m : ℤ)) :=
              mul_le_mul_of_nonneg_right (hconst_le _) (zpow_nonneg (norm_nonneg z) _)
          _ = ‖z‖ ^ (-(m : ℤ)) := one_mul _
      linarith [hnorm_term.trans_lt hzm]
  let c₀ : A × A₁ → Ω := fun p => ∑' i : ℤ, term (invA p.1) p.2.1.1 i
  have hc₀_cont : Continuous c₀ := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, y₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    let f₀ := invA x₀
    let g₀ := invA ⟨y₀.1.1, y₀.2⟩
    have hf₀ : e f₀ = x₀.1 := hinvA x₀
    have hg₀ : e g₀ = y₀.1.1 := hinvA ⟨y₀.1.1, y₀.2⟩
    have hg₀_ge2 : 2 ≤ ‖y₀.1.1‖ := by
      rw [← hg₀]
      exact hg_ge_two g₀ (hg₀.symm ▸ y₀.1.2)
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    have h2M : (2 : ℝ) ^ (-(M : ℤ)) ≤ ε / 2 := by
      have hlt : 2 / ε < (2 : ℝ) ^ M := by
        have : (M : ℝ) < 2 ^ M := by
          clear * -
          induction M with
          | zero => norm_num
          | succ k ih =>
            push_cast
            have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
            linarith [show (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k by ring]
        exact hM.trans this
      have h1 : (2 : ℝ) ^ (-(M : ℤ)) = ((2 : ℝ) ^ M)⁻¹ := by simp [zpow_neg]
      rw [h1]
      have hpos : (0 : ℝ) < 2 ^ M := by positivity
      rw [inv_le_comm₀ hpos (by positivity)]
      linarith [show (2 : ℝ) / ε = (ε / 2)⁻¹ by field_simp]
    obtain ⟨N, hN⟩ := hahn_bddBelow f₀
    let S := Finset.Icc N (M : ℤ)
    have hcont_z : ∀ i ∈ S, ContinuousAt (fun z : Ω => term f₀ z i) y₀.1.1 := by
      intro i _
      have hy0_ne : y₀.1.1 ≠ 0 := by
        intro h0
        have := y₀.1.2
        rw [h0, norm_zero] at this
        linarith
      exact continuousAt_const.mul (continuousAt_zpow₀ _ _ (Or.inl hy0_ne))
    have hδ₂ : ∃ δ₂ > 0, ∀ z : Ω, dist z y₀.1.1 < δ₂ →
        ∀ i ∈ S, ‖term f₀ z i - term f₀ y₀.1.1 i‖ ≤ ε / 2 := by
      have : ∀ i : ℤ, ∃ δi > 0, i ∈ S → ∀ z : Ω, dist z y₀.1.1 < δi →
          ‖term f₀ z i - term f₀ y₀.1.1 i‖ < ε / 2 := by
        intro i
        by_cases hi : i ∈ S
        · obtain ⟨δi, hδi_pos, hδi⟩ :=
            Metric.continuousAt_iff.mp (hcont_z i hi) (ε / 2) (by positivity)
          refine ⟨δi, hδi_pos, fun _ z hz => ?_⟩
          simpa only [dist_eq_norm] using hδi hz
        · exact ⟨1, zero_lt_one, fun hi' => False.elim (hi hi')⟩
      choose δi hδi_pos hδi using this
      by_cases hS : S.Nonempty
      · let δ₂ := S.inf' hS δi
        have hδ₂_pos : 0 < δ₂ := (Finset.lt_inf'_iff hS).mpr fun i _ => hδi_pos i
        refine ⟨δ₂, hδ₂_pos, fun z hz i hi => ?_⟩
        exact (hδi i hi z (hz.trans_le (Finset.inf'_le δi hi))).le
      · exact ⟨1, zero_lt_one, fun _ _ i hi => False.elim (hS ⟨i, hi⟩)⟩
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hδ₂
    let δ := min ((2 : ℝ) ^ (-(M : ℤ))) δ₂
    have hδ_pos : 0 < δ := lt_min (by positivity) hδ₂_pos
    refine ⟨δ, hδ_pos, fun {p} hp => ?_⟩
    rcases p with ⟨x, y⟩
    have hx_dist : dist x.1 x₀.1 < (2 : ℝ) ^ (-(M : ℤ)) := by
      rw [← Subtype.dist_eq]
      exact (le_max_left _ _ |>.trans_lt hp).trans_le (min_le_left _ _)
    have hy_dist : dist y.1.1 y₀.1.1 < δ₂ := by
      rw [← Subtype.dist_eq, ← Subtype.dist_eq]
      exact (le_max_right _ _ |>.trans_lt hp).trans_le (min_le_right _ _)
    let f := invA x
    let g := invA ⟨y.1.1, y.2⟩
    have hf : e f = x.1 := hinvA x
    have hg : e g = y.1.1 := hinvA ⟨y.1.1, y.2⟩
    have hy_ge2 : 2 ≤ ‖y.1.1‖ := by
      rw [← hg]
      exact hg_ge_two g (hg.symm ▸ y.1.2)
    have hf_diff : ∀ i : ℤ, i ≤ (M : ℤ) → f.coeff i = f₀.coeff i := by
      have hnorm : ‖e (f - f₀)‖ < (2 : ℝ) ^ (-(M : ℤ)) := by
        rw [map_sub, hf, hf₀, ← dist_eq_norm]
        exact hx_dist
      intro i hi
      have h0 := (he_norm (f - f₀) (M : ℤ)).mp hnorm i hi
      rw [HahnSeries.coeff_sub, sub_eq_zero] at h0
      exact h0
    have hpart1 : ‖c₀ (x, y) - c₀ (x₀, y)‖ ≤ ε / 2 := by
      dsimp [c₀]
      have hs1 := hterm_summable f y.1.1 y.1.2
      have hs2 := hterm_summable f₀ y.1.1 y.1.2
      rw [← hs1.tsum_sub hs2]
      refine ultra_norm_tsum_le hultra (hs1.sub hs2) (by positivity) fun i => ?_
      by_cases hi : i ≤ (M : ℤ)
      · simp [term, hf_diff i hi]
        positivity
      · push Not at hi
        have hi0 : 0 ≤ i := le_trans (Int.natCast_nonneg M) hi.le
        have h1 : ‖term f y.1.1 i‖ ≤ ε / 2 := by
          simp only [term, norm_mul, norm_zpow]
          have hy_le : ‖y.1.1‖ ^ (-i) ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
            rw [zpow_neg, zpow_neg]
            refine inv_anti₀ (by positivity) ?_
            have h2i : (2 : ℝ) ^ (M : ℤ) ≤ (2 : ℝ) ^ i :=
              zpow_le_zpow_right₀ (by norm_num) hi.le
            have hyi : (2 : ℝ) ^ i ≤ ‖y.1.1‖ ^ i := by
              lift i to ℕ using hi0 with m
              simpa [zpow_natCast] using pow_le_pow_left₀ (by norm_num) hy_ge2 m
            exact h2i.trans hyi
          calc ‖e (algebraMap F (LaurentSeries F) (f.coeff i))‖ * ‖y.1.1‖ ^ (-i)
              ≤ 1 * (2 : ℝ) ^ (-(M : ℤ)) :=
                mul_le_mul (hconst_le _) hy_le (zpow_nonneg (norm_nonneg _) _) zero_le_one
            _ ≤ ε / 2 := by linarith
        have h2 : ‖term f₀ y.1.1 i‖ ≤ ε / 2 := by
          simp only [term, norm_mul, norm_zpow]
          have hy_le : ‖y.1.1‖ ^ (-i) ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
            rw [zpow_neg, zpow_neg]
            refine inv_anti₀ (by positivity) ?_
            have h2i : (2 : ℝ) ^ (M : ℤ) ≤ (2 : ℝ) ^ i :=
              zpow_le_zpow_right₀ (by norm_num) hi.le
            have hyi : (2 : ℝ) ^ i ≤ ‖y.1.1‖ ^ i := by
              lift i to ℕ using hi0 with m
              simpa [zpow_natCast] using pow_le_pow_left₀ (by norm_num) hy_ge2 m
            exact h2i.trans hyi
          calc ‖e (algebraMap F (LaurentSeries F) (f₀.coeff i))‖ * ‖y.1.1‖ ^ (-i)
              ≤ 1 * (2 : ℝ) ^ (-(M : ℤ)) :=
                mul_le_mul (hconst_le _) hy_le (zpow_nonneg (norm_nonneg _) _) zero_le_one
            _ ≤ ε / 2 := by linarith
        rw [sub_eq_add_neg]
        exact (hultra (term f y.1.1 i) (-term f₀ y.1.1 i)).trans (by simpa using max_le h1 h2)
    have hpart2 : ‖c₀ (x₀, y) - c₀ (x₀, y₀)‖ ≤ ε / 2 := by
      dsimp [c₀]
      have hs1 := hterm_summable f₀ y.1.1 y.1.2
      have hs2 := hterm_summable f₀ y₀.1.1 y₀.1.2
      rw [← hs1.tsum_sub hs2]
      refine ultra_norm_tsum_le hultra (hs1.sub hs2) (by positivity) fun i => ?_
      by_cases hiS : i ∈ S
      · exact hδ₂ y.1.1 hy_dist i hiS
      · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hiS
        rcases hiS with hltN | hgtM
        · have hfc0 : f₀.coeff i = 0 := by
            by_contra hc
            exact absurd (hN i hc) (not_le_of_gt hltN)
          simp [term, hfc0, (by positivity : (0 : ℝ) ≤ ε / 2)]
        · have hi0 : 0 ≤ i := le_trans (Int.natCast_nonneg M) hgtM.le
          have h1 : ‖term f₀ y.1.1 i‖ ≤ ε / 2 := by
            simp only [term, norm_mul, norm_zpow]
            have hy_le : ‖y.1.1‖ ^ (-i) ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
              rw [zpow_neg, zpow_neg]
              refine inv_anti₀ (by positivity) ?_
              have h2i : (2 : ℝ) ^ (M : ℤ) ≤ (2 : ℝ) ^ i :=
                zpow_le_zpow_right₀ (by norm_num) hgtM.le
              have hyi : (2 : ℝ) ^ i ≤ ‖y.1.1‖ ^ i := by
                lift i to ℕ using hi0 with m
                simpa [zpow_natCast] using pow_le_pow_left₀ (by norm_num) hy_ge2 m
              exact h2i.trans hyi
            calc ‖e (algebraMap F (LaurentSeries F) (f₀.coeff i))‖ * ‖y.1.1‖ ^ (-i)
                ≤ 1 * (2 : ℝ) ^ (-(M : ℤ)) :=
                  mul_le_mul (hconst_le _) hy_le (zpow_nonneg (norm_nonneg _) _) zero_le_one
              _ ≤ ε / 2 := by linarith
          have h2 : ‖term f₀ y₀.1.1 i‖ ≤ ε / 2 := by
            simp only [term, norm_mul, norm_zpow]
            have hy_le : ‖y₀.1.1‖ ^ (-i) ≤ (2 : ℝ) ^ (-(M : ℤ)) := by
              rw [zpow_neg, zpow_neg]
              refine inv_anti₀ (by positivity) ?_
              have h2i : (2 : ℝ) ^ (M : ℤ) ≤ (2 : ℝ) ^ i :=
                zpow_le_zpow_right₀ (by norm_num) hgtM.le
              have hyi : (2 : ℝ) ^ i ≤ ‖y₀.1.1‖ ^ i := by
                lift i to ℕ using hi0 with m
                simpa [zpow_natCast] using pow_le_pow_left₀ (by norm_num) hg₀_ge2 m
              exact h2i.trans hyi
            calc ‖e (algebraMap F (LaurentSeries F) (f₀.coeff i))‖ * ‖y₀.1.1‖ ^ (-i)
                ≤ 1 * (2 : ℝ) ^ (-(M : ℤ)) :=
                  mul_le_mul (hconst_le _) hy_le (zpow_nonneg (norm_nonneg _) _) zero_le_one
              _ ≤ ε / 2 := by linarith
          rw [sub_eq_add_neg]
          exact (hultra (term f₀ y.1.1 i) (-term f₀ y₀.1.1 i)).trans (by simpa using max_le h1 h2)
    rw [dist_eq_norm]
    have hsplit : c₀ (x, y) - c₀ (x₀, y₀) = (c₀ (x, y) - c₀ (x₀, y)) + (c₀ (x₀, y) - c₀ (x₀, y₀)) := by
      ring
    rw [hsplit]
    exact ((hultra _ _).trans (max_le hpart1 hpart2)).trans_lt (by linarith)
  refine ⟨fun p => c₀ (r₁ p.1, r₂ p.2), ?_, ?_⟩
  · exact hc₀_cont.comp ((hr₁_cont.comp continuous_fst).prodMk (hr₂_cont.comp continuous_snd))
  · intro f g hg
    have hr1 : r₁ (e f) = ⟨e f, ⟨f, rfl⟩⟩ := hr₁_id ⟨e f, ⟨f, rfl⟩⟩
    have hr2 : r₂ ⟨e g, hg⟩ = ⟨⟨e g, hg⟩, ⟨g, rfl⟩⟩ := hr₂_id ⟨⟨e g, hg⟩, ⟨g, rfl⟩⟩
    dsimp only
    rw [hr1, hr2]
    simp only [c₀, hinvA_e, term]

end MO368066

theorem OMA.solution : type_of% @OMA.S_mo_368066.main :=
  MO368066.main_proof
