import OMAStatements.S_arxiv_2111_09037

namespace OMA.P_arxiv_2111_09037

open OMA.S_arxiv_2111_09037
open scoped ENNReal Polynomial Matrix DirectSum

private lemma walks_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (e f : G.Dart), walks G k e f = ((transition G) ^ k) e f
  | 0, e, f => by
      simp [walks, Matrix.one_apply]
  | k + 1, e, f => by
      rw [walks, pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [walks_eq_pow G k e g, transition]
      split_ifs <;> simp

private lemma walks_cast_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (e f : G.Dart) :
    (walks G k e f : ℂ) = (((transition G).map (Nat.castRingHom ℂ)) ^ k) e f := by
  rw [walks_eq_pow G k e f, ← RingHom.mapMatrix_apply, ← map_pow]
  rfl

private lemma walks_le_walks_option {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph (Option V))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hadj : ∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v) :
    ∀ (k : ℕ) (e f : G.Dart),
      walks G k e f ≤ walks H k
        ⟨(some e.fst, some e.snd), (hadj _ _).mpr e.adj⟩
        ⟨(some f.fst, some f.snd), (hadj _ _).mpr f.adj⟩
  | 0, e, f => by
      simp only [walks]
      split_ifs with h1 h2
      · rfl
      · exfalso; apply h2; subst h1; rfl
      · exact Nat.zero_le _
      · rfl
  | k + 1, e, f => by
      simp only [walks]
      let emb : G.Dart → H.Dart := fun g =>
        ⟨(some g.fst, some g.snd), (hadj _ _).mpr g.adj⟩
      have hemb : Function.Injective emb := by
        intro g₁ g₂ h
        have h1 : some g₁.fst = some g₂.fst := congrArg (fun d : H.Dart => d.fst) h
        have h2 : some g₁.snd = some g₂.snd := congrArg (fun d : H.Dart => d.snd) h
        exact SimpleGraph.Dart.ext _ _ (Prod.ext (Option.some.inj h1) (Option.some.inj h2))
      calc (∑ g : G.Dart, if g.snd = f.fst ∧ g.fst ≠ f.snd then walks G k e g else 0)
          ≤ ∑ g : G.Dart,
              (if (emb g).snd = (emb f).fst ∧ (emb g).fst ≠ (emb f).snd
                then walks H k (emb e) (emb g) else 0) := by
            refine Finset.sum_le_sum fun g _ => ?_
            split_ifs with h1 h2
            · exact walks_le_walks_option G H hadj k e g
            · exfalso
              exact h2 ⟨congrArg some h1.1, fun hs => h1.2 (Option.some.inj hs)⟩
            · exact Nat.zero_le _
            · rfl
        _ = ∑ g' ∈ Finset.univ.image emb,
              (if g'.snd = (emb f).fst ∧ g'.fst ≠ (emb f).snd
                then walks H k (emb e) g' else 0) := by
            symm
            exact Finset.sum_image fun a _ b _ hab => hemb hab
        _ ≤ ∑ g' : H.Dart,
              (if g'.snd = (emb f).fst ∧ g'.fst ≠ (emb f).snd
                then walks H k (emb e) g' else 0) := by
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

section Part2

open scoped Matrix.Norms.Operator

private lemma perron_mono_and_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph (Option V))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hadj : ∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v) :
    perron G ≤ perron H ∧ ∀ k : ℕ, 0 < k →
      perron H ≤ (↑(Finset.univ.sup (fun e : H.Dart => ∑ f : H.Dart, walks H k e f)) :
        ℝ≥0∞) ^ (1 / (k : ℝ)) := by
  let TG : Matrix G.Dart G.Dart ℂ := (transition G).map (Nat.castRingHom ℂ)
  let TH : Matrix H.Dart H.Dart ℂ := (transition H).map (Nat.castRingHom ℂ)
  have hnorm_G : ∀ k : ℕ, ‖TG ^ k‖₊ =
      (Finset.univ.sup fun e : G.Dart => ∑ f : G.Dart, (walks G k e f : NNReal)) := by
    intro k
    rw [Matrix.linfty_opNNNorm_def]
    refine congrArg (Finset.univ.sup) (funext fun e => ?_)
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← walks_cast_eq_pow G k e f]
    simp
  have hnorm_H : ∀ k : ℕ, ‖TH ^ k‖₊ =
      (Finset.univ.sup fun e : H.Dart => ∑ f : H.Dart, (walks H k e f : NNReal)) := by
    intro k
    rw [Matrix.linfty_opNNNorm_def]
    refine congrArg (Finset.univ.sup) (funext fun e => ?_)
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← walks_cast_eq_pow H k e f]
    simp
  have hnorm_le : ∀ k : ℕ, ‖TG ^ k‖₊ ≤ ‖TH ^ k‖₊ := by
    intro k
    rw [hnorm_G k, hnorm_H k]
    refine Finset.sup_le fun e _ => ?_
    let emb : G.Dart → H.Dart := fun g =>
      ⟨(some g.fst, some g.snd), (hadj _ _).mpr g.adj⟩
    have hemb : Function.Injective emb := by
      intro g₁ g₂ h
      exact SimpleGraph.Dart.ext _ _
        (Prod.ext (Option.some.inj (congrArg (fun d : H.Dart => d.fst) h))
          (Option.some.inj (congrArg (fun d : H.Dart => d.snd) h)))
    have hsum : (∑ f : G.Dart, (walks G k e f : NNReal)) ≤
        ∑ f' : H.Dart, (walks H k (emb e) f' : NNReal) := by
      calc (∑ f : G.Dart, (walks G k e f : NNReal))
          ≤ ∑ f : G.Dart, (walks H k (emb e) (emb f) : NNReal) := by
            refine Finset.sum_le_sum fun f _ => ?_
            exact_mod_cast walks_le_walks_option G H hadj k e f
        _ = ∑ f' ∈ Finset.univ.image emb, (walks H k (emb e) f' : NNReal) := by
            symm; exact Finset.sum_image fun a _ b _ hab => hemb hab
        _ ≤ ∑ f' : H.Dart, (walks H k (emb e) f' : NNReal) := by
            exact Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
    exact hsum.trans (Finset.le_sup
      (f := fun e' : H.Dart => ∑ f' : H.Dart, (walks H k e' f' : NNReal))
      (Finset.mem_univ (emb e)))
  constructor
  · change spectralRadius ℂ TG ≤ spectralRadius ℂ TH
    have hTG := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius TG
    have hTH := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius TH
    refine le_of_tendsto_of_tendsto hTG hTH (Filter.Eventually.of_forall fun k => ?_)
    exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr (hnorm_le k)) (by positivity)
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    change spectralRadius ℂ TH ≤ _
    have h1 : (‖(1 : Matrix H.Dart H.Dart ℂ)‖₊ : ℝ≥0∞) ^ (1 / (m + 1 : ℝ)) ≤ 1 := by
      have hle1 : (‖(1 : Matrix H.Dart H.Dart ℂ)‖₊ : ℝ≥0∞) ≤ 1 := by
        rw [Matrix.linfty_opNNNorm_def, ENNReal.coe_le_one_iff]
        refine Finset.sup_le fun i _ => ?_
        simp [Matrix.one_apply, apply_ite nnnorm]
      exact (ENNReal.rpow_le_rpow hle1 (by positivity)).trans_eq (ENNReal.one_rpow _)
    have hbd := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ TH m
    have hbd' : spectralRadius ℂ TH ≤ (‖TH ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / (m + 1 : ℝ)) := by
      calc spectralRadius ℂ TH
          ≤ (‖TH ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / (m + 1 : ℝ)) *
              (‖(1 : Matrix H.Dart H.Dart ℂ)‖₊ : ℝ≥0∞) ^ (1 / (m + 1 : ℝ)) := hbd
        _ ≤ (‖TH ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / (m + 1 : ℝ)) * 1 := by
            gcongr
        _ = (‖TH ^ (m + 1)‖₊ : ℝ≥0∞) ^ (1 / (m + 1 : ℝ)) := mul_one _
    refine hbd'.trans ?_
    rw [hnorm_H (m + 1)]
    have hsup : (Finset.univ.sup fun e : H.Dart => ∑ f : H.Dart, (walks H (m + 1) e f : NNReal)) =
        ((Finset.univ.sup fun e : H.Dart => ∑ f : H.Dart, walks H (m + 1) e f : ℕ) : NNReal) := by
      rw [Finset.apply_sup_eq_sup_comp (Nat.cast : ℕ → NNReal)
        (fun a b => Nat.cast_max a b) (by simp)]
      simp only [Function.comp_def, Nat.cast_sum]
    rw [hsup, ENNReal.coe_natCast]
    push_cast
    rfl

end Part2

private lemma rank_openCounts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (openCounts G).rank = (minpoly ℂ ((transition G).map (Nat.castRingHom ℂ))).natDegree := by
  let m := G.Dart
  let N := Fintype.card m
  let T : Matrix m m ℂ := (transition G).map (Nat.castRingHom ℂ)
  let p : ℂ[X] := minpoly ℂ T
  let d : ℕ := p.natDegree
  have hp_dvd : p ∣ T.charpoly := minpoly.dvd ℂ T (Matrix.aeval_self_charpoly T)
  have hd_le : d ≤ N := by
    have hdeg := Polynomial.natDegree_le_of_dvd hp_dvd T.charpoly_monic.ne_zero
    simpa [d, p, Matrix.charpoly_natDegree_eq_dim] using hdeg
  let v : ℕ → (m × m → ℂ) := fun k ef => (T ^ k) ef.1 ef.2
  have hcol : ∀ k : Fin N, (openCounts G).col k = v k.val := by
    intro k
    ext ⟨e, f⟩
    simp [openCounts, Matrix.col_apply, v, walks_cast_eq_pow]
    rfl
  have hspan_eq : Submodule.span ℂ (Set.range (openCounts G).col) =
      Submodule.span ℂ (Set.range (fun k : Fin d => v k.val)) := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      rw [hcol k]
      by_cases hd0 : d = 0
      · have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero
          (minpoly.monic (Algebra.IsIntegral.isIntegral T)) hd0
        have hT0 : Polynomial.aeval T ((Polynomial.X : ℂ[X]) ^ k.val) = 0 := by
          have hmin0 : Polynomial.aeval T p = 0 := minpoly.aeval ℂ T
          rw [hp1, map_one] at hmin0
          have h10 : (1 : Matrix m m ℂ) = 0 := hmin0
          calc Polynomial.aeval T ((Polynomial.X : ℂ[X]) ^ k.val)
              = 1 * Polynomial.aeval T ((Polynomial.X : ℂ[X]) ^ k.val) := (one_mul _).symm
            _ = 0 := by rw [h10, zero_mul]
        have hv0 : v k.val = 0 := by
          ext ⟨e, f⟩
          have : T ^ k.val = 0 := by simpa using hT0
          simp [v, this]
        rw [hv0]
        exact Submodule.zero_mem _
      · have hp_ne : p ≠ 0 := (minpoly.monic (Algebra.IsIntegral.isIntegral T)).ne_zero
        let q : ℂ[X] := Polynomial.X ^ k.val %ₘ p
        have hq_deg : q.natDegree < d := by
          have hlt : q.degree < p.degree := Polynomial.degree_modByMonic_lt (Polynomial.X ^ k.val)
            (minpoly.monic (Algebra.IsIntegral.isIntegral T))
          by_cases hq0 : q = 0
          · simp [hq0, Nat.pos_of_ne_zero hd0]
          · exact Polynomial.natDegree_lt_natDegree hq0 hlt
        have hq_aeval : Polynomial.aeval T q = T ^ k.val := by
          have hmod := Polynomial.aeval_modByMonic_eq_self_of_root (R := ℂ) (x := T)
            (p := Polynomial.X ^ k.val) (q := p) (minpoly.aeval ℂ T)
          simpa [q] using hmod
        have hq_sum : q = ∑ i ∈ Finset.range d, Polynomial.C (q.coeff i) * Polynomial.X ^ i :=
          Polynomial.as_sum_range_C_mul_X_pow' q hq_deg
        have hv_sum : v k.val = ∑ i : Fin d, q.coeff i.val • v i.val := by
          have hT_sum : T ^ k.val = ∑ i : Fin d, q.coeff i.val • T ^ i.val := by
            conv_lhs => rw [← hq_aeval, hq_sum]
            rw [map_sum]
            simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
              Algebra.smul_def, Finset.sum_range]
          ext ⟨e, f⟩
          simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hT_sum,
            Matrix.sum_apply, Matrix.smul_apply]
        rw [hv_sum]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      have hiN : i.val < N := i.isLt.trans_le hd_le
      change v i.val ∈ _
      rw [← hcol ⟨i.val, hiN⟩]
      exact Submodule.subset_span ⟨⟨i.val, hiN⟩, rfl⟩
  have hli : LinearIndependent ℂ (fun k : Fin d => v k.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let q : ℂ[X] := ∑ j : Fin d, Polynomial.C (c j) * Polynomial.X ^ j.val
    have hq_aeval : Polynomial.aeval T q = 0 := by
      ext e f
      have hef := congrFun hc (e, f)
      simp only [q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        ← Algebra.smul_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
      simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hef
    by_contra hci
    have hq_ne : q ≠ 0 := by
      intro hq0
      have hcoeff : q.coeff i.val = 0 := by rw [hq0, Polynomial.coeff_zero]
      have hcoeff' : q.coeff i.val = c i := by
        simp [q, Fin.val_inj]
      exact hci (hcoeff'.symm.trans hcoeff)
    have hdvd : p ∣ q := minpoly.dvd ℂ T hq_aeval
    have hnat_le : d ≤ q.natDegree := Polynomial.natDegree_le_of_dvd hdvd hq_ne
    have hq_deg : q.natDegree < d := by
      by_cases hd0 : d = 0
      · have hi : i.val < d := i.isLt
        omega
      · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (Nat.pos_of_ne_zero hd0)).mpr fun j _ => ?_
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt j.isLt
    exact (Nat.not_le_of_lt hq_deg) hnat_le
  rw [Matrix.rank_eq_finrank_span_cols, hspan_eq, finrank_span_eq_card hli, Fintype.card_fin]

private lemma trace_restrict_pow_of_maxGenEigenspace {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (f : Module.End ℂ M) (μ : ℂ) (k : ℕ)
    (hmaps_k : ∀ x ∈ f.maxGenEigenspace μ, (f ^ k) x ∈ f.maxGenEigenspace μ) :
    LinearMap.trace ℂ (f.maxGenEigenspace μ) ((f ^ k).restrict hmaps_k) =
      (Module.finrank ℂ (f.maxGenEigenspace μ) : ℂ) * μ ^ k := by
  let V := f.maxGenEigenspace μ
  have hmaps : ∀ x ∈ V, f x ∈ V := fun _ hx =>
    Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hx
  let g : Module.End ℂ V := f.restrict hmaps
  have hpow_res : ∀ t : ℕ, ∀ (ht : ∀ x ∈ V, (f ^ t) x ∈ V),
      (f ^ t).restrict ht = g ^ t := by
    intro t
    induction t with
    | zero =>
        intro _
        ext x
        rfl
    | succ t ih =>
        intro ht
        have ht' : ∀ x ∈ V, (f ^ t) x ∈ V := fun _ hx =>
          Module.End.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).pow_right t) μ hx
        ext x
        simp only [pow_succ, LinearMap.restrict_apply, Module.End.mul_apply]
        have hx := congrArg (fun φ : Module.End ℂ V => (φ (g x)).1) (ih ht')
        simpa [g] using hx
  have hres : (f ^ k).restrict hmaps_k = g ^ k := hpow_res k hmaps_k
  rw [hres]
  have hnil : IsNilpotent (g - μ • (1 : Module.End ℂ V)) := by
    have heq : g - μ • (1 : Module.End ℂ V) =
        (f - algebraMap ℂ (Module.End ℂ M) μ).restrict
          (Module.End.mapsTo_maxGenEigenspace_of_comm (Algebra.mul_sub_algebraMap_commutes f μ) μ) :=
      LinearMap.ext fun x => Subtype.ext (by simp [g, Algebra.algebraMap_eq_smul_one])
    rw [heq]
    exact Module.End.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f μ
  have hpow_nil : IsNilpotent (g ^ k - μ ^ k • (1 : Module.End ℂ V)) := by
    have hcomm : Commute g (μ • (1 : Module.End ℂ V)) := by
      simp [Commute, SemiconjBy]
    have hfac : g ^ k - μ ^ k • (1 : Module.End ℂ V) =
        (g - μ • 1) * (∑ i ∈ Finset.range k, g ^ i * (μ • 1) ^ (k - 1 - i)) := by
      rw [show (μ ^ k • (1 : Module.End ℂ V)) = (μ • 1) ^ k by
        rw [smul_pow, one_pow]]
      exact (hcomm.mul_geom_sum₂ k).symm
    rw [hfac]
    have hcomm2 : Commute (g - μ • (1 : Module.End ℂ V))
        (∑ i ∈ Finset.range k, g ^ i * (μ • 1) ^ (k - 1 - i)) := by
      refine Commute.sum_right _ _ _ fun i _ => ?_
      refine Commute.mul_right ?_ ?_
      · exact ((Commute.refl g).sub_left hcomm.symm).pow_right i
      · exact (hcomm.sub_left (Commute.refl (μ • (1 : Module.End ℂ V)))).pow_right _
    exact hcomm2.isNilpotent_mul_right hnil
  have htr0 : LinearMap.trace ℂ V (g ^ k - μ ^ k • (1 : Module.End ℂ V)) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hpow_nil).eq_zero
  rw [map_sub, map_smul, sub_eq_zero] at htr0
  rw [htr0, LinearMap.trace_one, smul_eq_mul, mul_comm]

private lemma trace_pow_eq_sum_maxGenEigenspace {m : Type*} [Fintype m] [DecidableEq m]
    (T : Matrix m m ℂ) (k : ℕ) :
    Matrix.trace (T ^ k) =
      ∑ μ ∈ T.charpoly.roots.toFinset,
        (Module.finrank ℂ (Module.End.maxGenEigenspace (T.toLin' : Module.End ℂ (m → ℂ)) μ) : ℂ) *
          μ ^ k := by
  let f : Module.End ℂ (m → ℂ) := Matrix.toLinAlgEquiv' T
  let S := T.charpoly.roots.toFinset
  have htr_f : Matrix.trace (T ^ k) = LinearMap.trace ℂ (m → ℂ) (f ^ k) := by
    have hpow : (f ^ k : Module.End ℂ (m → ℂ)) = (T ^ k).toLin' := by
      change (Matrix.toLinAlgEquiv' T ^ k : Module.End ℂ (m → ℂ)) = Matrix.toLinAlgEquiv' (T ^ k)
      rw [← map_pow]
    rw [hpow, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ m) ((T ^ k).toLin')]
    congr 1
    ext i j
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      Matrix.toLin'_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  rw [htr_f]
  have hbot : ∀ μ ∉ S, f.maxGenEigenspace μ = ⊥ := by
    intro μ hμ
    by_contra hne
    have heig : f.HasEigenvalue μ := by
      obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hex : ∃ k : ℕ, ((f - μ • (1 : Module.End ℂ (m → ℂ))) ^ k) x = 0 :=
        (Module.End.mem_maxGenEigenspace f μ x).mp hx_mem
      classical
      have hk0_ne : Nat.find hex ≠ 0 := by
        intro h0
        have hspec := Nat.find_spec hex
        rw [h0, pow_zero, Module.End.one_apply] at hspec
        exact hx_ne hspec
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hk0_ne
      let y := ((f - μ • (1 : Module.End ℂ (m → ℂ))) ^ t) x
      have hy_ne : y ≠ 0 := Nat.find_min hex (by rw [ht]; exact Nat.lt_succ_self t)
      have hy_eig : y ∈ f.eigenspace μ := by
        rw [Module.End.mem_eigenspace_iff]
        have hspec := Nat.find_spec hex
        rw [ht, pow_succ', Module.End.mul_apply] at hspec
        exact sub_eq_zero.mp (by simpa [y] using hspec)
      rw [Module.End.hasEigenvalue_iff]
      intro hbot'
      rw [hbot'] at hy_eig
      exact hy_ne hy_eig
    have hf_char : f.charpoly = T.charpoly := Matrix.charpoly_toLin' T
    have hroot : T.charpoly.IsRoot μ := by
      rw [← hf_char]
      exact (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mp heig
    have hmem : μ ∈ S :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots T.charpoly_monic.ne_zero).mpr hroot)
    exact hμ hmem
  have hsup : ⨆ μ : S, f.maxGenEigenspace μ.1 = ⊤ := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine le_antisymm (iSup_le fun μ => le_iSup f.maxGenEigenspace μ.1) (iSup_le fun μ => ?_)
    by_cases hμ : μ ∈ S
    · exact le_iSup (fun ν : S => f.maxGenEigenspace ν.1) ⟨μ, hμ⟩
    · simp [hbot μ hμ]
  have hindep : iSupIndep (fun μ : S => f.maxGenEigenspace μ.1) :=
    (Module.End.independent_maxGenEigenspace f).comp Subtype.coe_injective
  have hint : DirectSum.IsInternal (fun μ : S => f.maxGenEigenspace μ.1) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep hsup
  let bμ0 := fun μ : S => Module.Free.chooseBasis ℂ (f.maxGenEigenspace μ.1)
  let bμ := fun μ : S =>
    (bμ0 μ).reindex (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (bμ0 μ)).symm)
  let b := hint.collectedBasis bμ
  rw [LinearMap.trace_eq_matrix_trace ℂ b (f ^ k), Matrix.trace, Fintype.sum_sigma]
  change _ = ∑ μ ∈ S, (Module.finrank ℂ (f.maxGenEigenspace μ) : ℂ) * μ ^ k
  rw [← S.sum_coe_sort (fun μ => (Module.finrank ℂ (f.maxGenEigenspace μ) : ℂ) * μ ^ k)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hmaps : ∀ x ∈ f.maxGenEigenspace μ.1, (f ^ k) x ∈ f.maxGenEigenspace μ.1 := fun _ hx =>
    Module.End.mapsTo_maxGenEigenspace_of_comm ((Commute.refl f).pow_right k) μ.1 hx
  rw [← trace_restrict_pow_of_maxGenEigenspace f μ.1 k hmaps]
  rw [LinearMap.trace_eq_matrix_trace ℂ (bμ μ) _]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b]
  rw [hint.collectedBasis_coe, hint.collectedBasis_repr_of_mem _ (hmaps _ (bμ μ i).2)]
  rfl

private lemma rank_closedCounts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (closedCounts G).rank =
      ((transition G).map (Nat.castRingHom ℂ)).charpoly.roots.toFinset.card := by
  let m := G.Dart
  let N := Fintype.card m
  let T : Matrix m m ℂ := (transition G).map (Nat.castRingHom ℂ)
  let f : Module.End ℂ (m → ℂ) := Matrix.toLinAlgEquiv' T
  let S := T.charpoly.roots.toFinset
  let r := S.card
  let e : Fin r ≃ S := S.equivFin.symm
  let Vmat : Matrix (Fin r) (Fin N) ℂ := fun a j => (e a).1 ^ j.val
  let mult : Fin r → ℂ := fun a => (Module.finrank ℂ (f.maxGenEigenspace (e a).1) : ℂ)
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal mult
  have hcc : closedCounts G = Vmatᵀ * D * Vmat := by
    ext i j
    simp only [closedCounts]
    rw [show (∑ e_1 : m, (walks G (i.val + j.val) e_1 e_1 : ℂ)) =
        Matrix.trace (T ^ (i.val + j.val)) by
      simpa [Matrix.trace, T] using
        Finset.sum_congr rfl fun x _ => walks_cast_eq_pow G (i.val + j.val) x x]
    rw [trace_pow_eq_sum_maxGenEigenspace T (i.val + j.val)]
    change (∑ μ ∈ S, (Module.finrank ℂ (f.maxGenEigenspace μ) : ℂ) * μ ^ (i.val + j.val)) = _
    rw [← S.sum_coe_sort (fun μ =>
      (Module.finrank ℂ (f.maxGenEigenspace μ) : ℂ) * μ ^ (i.val + j.val))]
    rw [← Fintype.sum_equiv e
      (fun a : Fin r =>
        (∑ x : Fin r, (e x).1 ^ i.val * (if x = a then mult x else 0)) * (e a).1 ^ j.val)
      (fun μ : S => (Module.finrank ℂ (f.maxGenEigenspace μ.1) : ℂ) *
        μ.1 ^ (i.val + j.val))
      (fun a => by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mult,
          pow_add]
        ring)]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    simp only [D, Matrix.diagonal_apply, Vmat]
  have hne_eig : ∀ a : Fin r, f.maxGenEigenspace (e a).1 ≠ ⊥ := by
    intro a
    have hmem : (e a).1 ∈ T.charpoly.roots := Multiset.mem_toFinset.mp (e a).2
    have hroot : T.charpoly.IsRoot (e a).1 :=
      (Polynomial.mem_roots T.charpoly_monic.ne_zero).mp hmem
    have hf_char : f.charpoly = T.charpoly := Matrix.charpoly_toLin' T
    rw [← hf_char] at hroot
    have heig : f.HasEigenvalue (e a).1 :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly f (e a).1).mpr hroot
    have hne : f.eigenspace (e a).1 ≠ ⊥ := by
      simpa [Module.End.hasEigenvalue_iff] using heig
    intro hbot
    have hle : f.eigenspace (e a).1 ≤ f.maxGenEigenspace (e a).1 :=
      (f.genEigenspace (e a).1).mono (le_top : (1 : ℕ∞) ≤ ⊤)
    rw [hbot] at hle
    exact hne (le_bot_iff.mp hle)
  have hmult_pos : ∀ a : Fin r, 0 < Module.finrank ℂ (f.maxGenEigenspace (e a).1) := fun a =>
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (hne_eig a))
  have hr_le_N : r ≤ N := by
    have hindep : iSupIndep (fun a : Fin r => f.maxGenEigenspace (e a).1) :=
      (Module.End.independent_maxGenEigenspace f).comp
        (Subtype.coe_injective.comp e.injective)
    have hle := hindep.subtype_ne_bot_le_finrank
    have hcard : Fintype.card {a : Fin r // f.maxGenEigenspace (e a).1 ≠ ⊥} = r := by
      simpa using Fintype.card_congr (Equiv.subtypeUnivEquiv hne_eig)
    rw [hcard, Module.finrank_pi] at hle
    exact hle
  refine le_antisymm ?_ ?_
  · change (closedCounts G).rank ≤ r
    rw [hcc]
    simpa [r] using (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height Vmat)
  · let ι : Fin r → Fin N := Fin.castLE hr_le_N
    have hsub : (closedCounts G).submatrix ι ι =
        (Matrix.vandermonde (fun a => (e a).1))ᵀ * D * (Matrix.vandermonde (fun a => (e a).1)) := by
      rw [hcc]
      ext a b
      simp_rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.vandermonde_apply]
      simp [Vmat, ι]
    have hVdet : (Matrix.vandermonde (fun a => (e a).1)).det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb => ?_
      have hab : a ≠ b := (Finset.mem_Ioi.mp hb).ne
      exact sub_ne_zero.mpr (fun h => hab (e.injective (Subtype.ext h.symm)))
    have hDdet : D.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
      exact Nat.cast_ne_zero.mpr (hmult_pos a).ne'
    have hsub_rank : ((closedCounts G).submatrix ι ι).rank = r := by
      rw [hsub]
      have hVdetT : (Matrix.vandermonde (fun a => (e a).1))ᵀ.det ≠ 0 := by
        simpa [Matrix.det_transpose] using hVdet
      rw [Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hVdet,
        Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hVdetT,
        Matrix.rank_of_det_ne_zero hDdet, Fintype.card_fin]
    calc r = ((closedCounts G).submatrix ι ι).rank := hsub_rank.symm
      _ ≤ (closedCounts G).rank := Matrix.rank_submatrix_le _ ι ι

private lemma iSup_eigenspace_iff_minpoly_deg_eq {m : Type*} [Fintype m] [DecidableEq m]
    (T : Matrix m m ℂ) :
    (⨆ z : ℂ, Module.End.eigenspace T.toLin' z = ⊤) ↔
      (minpoly ℂ T).natDegree = T.charpoly.roots.toFinset.card := by
  let f : Module.End ℂ (m → ℂ) := Matrix.toLinAlgEquiv' T
  let S := T.charpoly.roots.toFinset
  have hmin : minpoly ℂ f = minpoly ℂ T :=
    minpoly.algEquiv_eq (Matrix.toLinAlgEquiv' (n := m) (R := ℂ)) T
  rw [← hmin]
  let q : ℂ[X] := ∏ μ ∈ S, (Polynomial.X - Polynomial.C μ)
  have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hq_deg : q.natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp
  have hq_dvd : q ∣ minpoly ℂ f := by
    refine Finset.prod_dvd_of_coprime ?_ fun μ hμ => ?_
    · intro x hx y hy hxy
      exact (Polynomial.pairwise_coprime_X_sub_C Function.injective_id) hxy
    · rw [Polynomial.dvd_iff_isRoot]
      have hf_char : f.charpoly = T.charpoly := Matrix.charpoly_toLin' T
      have hroot : f.charpoly.IsRoot μ := by
        rw [hf_char]
        exact (Polynomial.mem_roots T.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hμ)
      have heig : f.HasEigenvalue μ :=
        (Module.End.hasEigenvalue_iff_isRoot_charpoly f μ).mpr hroot
      exact (Module.End.hasEigenvalue_iff_isRoot.mp heig)
  have hS_bot : ∀ z ∉ S, f.eigenspace z = ⊥ := by
    intro z hz
    by_contra hne
    have heig : f.HasEigenvalue z := by
      simpa [Module.End.hasEigenvalue_iff] using hne
    have hf_char : f.charpoly = T.charpoly := Matrix.charpoly_toLin' T
    have hroot : T.charpoly.IsRoot z := by
      rw [← hf_char]
      exact (Module.End.hasEigenvalue_iff_isRoot_charpoly f z).mp heig
    exact hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots T.charpoly_monic.ne_zero).mpr hroot))
  constructor
  · intro htop
    have haeval_q : Polynomial.aeval f q = 0 := by
      rw [← LinearMap.ker_eq_top, eq_top_iff, ← htop]
      refine iSup_le fun z => ?_
      intro x hx
      change x ∈ f.eigenspace z at hx
      by_cases hz : z ∈ S
      · obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun μ => Polynomial.X - Polynomial.C μ) hz
        rw [LinearMap.mem_ker]
        dsimp only [q]
        rw [hr, mul_comm, map_mul, Module.End.mul_apply, map_sub,
          Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
        simp [Module.End.mem_eigenspace_iff.mp hx]
      · rw [hS_bot z hz] at hx
        simp at hx
        simp [hx]
    have hdvd : minpoly ℂ f ∣ q := minpoly.dvd ℂ f haeval_q
    have hle1 : (minpoly ℂ f).natDegree ≤ S.card := by
      rw [← hq_deg]
      exact Polynomial.natDegree_le_of_dvd hdvd hq_monic.ne_zero
    have hle2 : S.card ≤ (minpoly ℂ f).natDegree := by
      rw [← hq_deg]
      exact Polynomial.natDegree_le_of_dvd hq_dvd
        (minpoly.monic (Algebra.IsIntegral.isIntegral f)).ne_zero
    exact le_antisymm hle1 hle2
  · intro hdeg
    have hmin_eq : minpoly ℂ f = q := by
      exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hq_monic
        (minpoly.monic (Algebra.IsIntegral.isIntegral f)) hq_dvd
        (by rw [hq_deg, hdeg])
    have haeval_q : Polynomial.aeval f q = 0 := by
      rw [← hmin_eq]
      exact minpoly.aeval ℂ f
    have hker_le : ∀ U : Finset ℂ,
        LinearMap.ker (Polynomial.aeval f (∏ μ ∈ U, (Polynomial.X - Polynomial.C μ))) ≤
          ⨆ μ ∈ U, f.eigenspace μ := by
      intro U
      classical
      induction U using Finset.induction_on with
      | empty =>
          intro x hx
          simp only [Finset.prod_empty, map_one, LinearMap.mem_ker, Module.End.one_apply] at hx
          simp [hx]
      | @insert a U ha ih =>
          rw [Finset.prod_insert ha]
          intro x hx
          let P := ∏ μ ∈ U, (Polynomial.X - Polynomial.C μ)
          have hcop : IsCoprime (Polynomial.X - Polynomial.C a) P := by
            refine IsCoprime.prod_right fun μ hμ => ?_
            have hne : a ≠ μ := fun h => ha (h ▸ hμ)
            exact (Polynomial.pairwise_coprime_X_sub_C Function.injective_id) hne
          obtain ⟨u, v, huv⟩ := hcop
          have hx' : (Polynomial.aeval f (Polynomial.X - Polynomial.C a))
              ((Polynomial.aeval f P) x) = 0 := by
            rw [← Module.End.mul_apply, ← map_mul]
            exact LinearMap.mem_ker.mp hx
          have hx1 : (Polynomial.aeval f v) ((Polynomial.aeval f P) x) ∈ f.eigenspace a := by
            rw [Module.End.mem_eigenspace_iff]
            have hcomm : (Polynomial.aeval f (Polynomial.X - Polynomial.C a)) *
                (Polynomial.aeval f v) =
                (Polynomial.aeval f v) * (Polynomial.aeval f (Polynomial.X - Polynomial.C a)) := by
              rw [← map_mul, ← map_mul, mul_comm]
            have h0 : (Polynomial.aeval f (Polynomial.X - Polynomial.C a))
                ((Polynomial.aeval f v) ((Polynomial.aeval f P) x)) = 0 := by
              rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply, hx', map_zero]
            simpa [sub_eq_zero] using h0
          have hx2 : (Polynomial.aeval f u)
              ((Polynomial.aeval f (Polynomial.X - Polynomial.C a)) x) ∈
              ⨆ μ ∈ U, f.eigenspace μ := by
            refine ih ?_
            rw [LinearMap.mem_ker]
            have hcomm : (Polynomial.aeval f P) * (Polynomial.aeval f u) =
                (Polynomial.aeval f u) * (Polynomial.aeval f P) := by
              rw [← map_mul, ← map_mul, mul_comm]
            rw [← Module.End.mul_apply, hcomm, Module.End.mul_apply]
            have hcomm2 : (Polynomial.aeval f P) *
                (Polynomial.aeval f (Polynomial.X - Polynomial.C a)) =
                (Polynomial.aeval f (Polynomial.X - Polynomial.C a)) * (Polynomial.aeval f P) := by
              rw [← map_mul, ← map_mul, mul_comm]
            have hx'' : (Polynomial.aeval f P)
                ((Polynomial.aeval f (Polynomial.X - Polynomial.C a)) x) = 0 := by
              rw [← Module.End.mul_apply, hcomm2, Module.End.mul_apply, hx']
            rw [hx'', map_zero]
          have hsum : x = (Polynomial.aeval f u)
              ((Polynomial.aeval f (Polynomial.X - Polynomial.C a)) x) +
              (Polynomial.aeval f v) ((Polynomial.aeval f P) x) := by
            have h1 : Polynomial.aeval f (u * (Polynomial.X - Polynomial.C a) + v * P) = 1 := by
              rw [huv, map_one]
            have h1x := congrArg (fun φ : Module.End ℂ (m → ℂ) => φ x) h1
            simpa [map_add, map_mul, Module.End.mul_apply, Module.End.one_apply] using h1x.symm
          rw [hsum]
          have hle_a : f.eigenspace a ≤ ⨆ μ ∈ insert a U, f.eigenspace μ :=
            le_biSup f.eigenspace (Finset.mem_insert_self a U)
          have hle_U : (⨆ μ ∈ U, f.eigenspace μ) ≤ ⨆ μ ∈ insert a U, f.eigenspace μ :=
            iSup₂_le fun μ hμ => le_biSup f.eigenspace (Finset.mem_insert_of_mem hμ)
          exact Submodule.add_mem _ (hle_U hx2) (hle_a hx1)
    have htop1 : (⨆ μ ∈ S, f.eigenspace μ) = ⊤ := by
      rw [eq_top_iff]
      have hker0 : LinearMap.ker (Polynomial.aeval f q) = ⊤ := by
        rw [haeval_q, LinearMap.ker_zero]
      rw [← hker0]
      exact hker_le S
    rw [eq_top_iff, ← htop1]
    exact iSup₂_le fun μ _ => le_iSup f.eigenspace μ

theorem main_aux : type_of% @OMA.S_arxiv_2111_09037.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ G _
    rw [rank_openCounts G, rank_closedCounts G]
    exact iSup_eigenspace_iff_minpoly_deg_eq ((transition G).map (Nat.castRingHom ℂ))
  · intro V _ _ G H _ _ hadj
    exact perron_mono_and_bound G H hadj

end OMA.P_arxiv_2111_09037

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_09037.main :=
  OMA.P_arxiv_2111_09037.main_aux
