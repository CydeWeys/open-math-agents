import OMAStatements.S_mo_143577

namespace OMA.P_mo_143577

noncomputable section

structure DiscRat : Type where
  val : ℚ
  deriving DecidableEq

instance : TopologicalSpace DiscRat := ⊥
instance : DiscreteTopology DiscRat := ⟨rfl⟩
instance : T2Space DiscRat := inferInstance
instance : LocallyCompactSpace DiscRat := inferInstance

structure MyG : Type where
  r : ℝ
  q : DiscRat
  k : ℤ

private lemma myG_ext {a b : MyG} (hr : a.r = b.r) (hq : a.q.val = b.q.val) (hk : a.k = b.k) :
    a = b := by
  rcases a with ⟨ar, ⟨aq⟩, ak⟩
  rcases b with ⟨br, ⟨bq⟩, bk⟩
  dsimp at hr hq hk
  subst hr; subst hq; subst hk
  rfl

private def toProd (g : MyG) : ℝ × DiscRat × ℤ := (g.r, g.q, g.k)
private def ofProd (p : ℝ × DiscRat × ℤ) : MyG := ⟨p.1, p.2.1, p.2.2⟩

instance : TopologicalSpace MyG := TopologicalSpace.induced toProd inferInstance

private def toProdHomeo : MyG ≃ₜ ℝ × DiscRat × ℤ where
  toFun := toProd
  invFun := ofProd
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨r, q, k⟩; rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

private lemma myG_t2 : T2Space MyG := toProdHomeo.isEmbedding.t2Space
private lemma myG_lc : LocallyCompactSpace MyG :=
  toProdHomeo.isClosedEmbedding.locallyCompactSpace

private lemma myG_not_discrete : ¬ DiscreteTopology MyG := by
  intro hdisc
  let ι : ℝ → MyG := fun r => ⟨r, ⟨0⟩, 0⟩
  have hι : Continuous ι := by
    rw [continuous_induced_rng]
    exact Continuous.prodMk continuous_id (Continuous.prodMk continuous_const continuous_const)
  have hopen : IsOpen ({(0 : ℝ)} : Set ℝ) := by
    have hpre : ι ⁻¹' ({⟨0, ⟨0⟩, 0⟩} : Set MyG) = {(0 : ℝ)} := by
      ext r
      constructor
      · intro hr
        have := congrArg MyG.r hr
        simpa [ι] using this
      · intro hr
        simp only [Set.mem_singleton_iff] at hr
        simp [ι, hr]
    rw [← hpre]
    exact (isOpen_discrete _).preimage hι
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 rfl
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have := hball hmem
  simp only [Set.mem_singleton_iff] at this
  linarith

private def myOne : MyG := ⟨0, ⟨0⟩, 0⟩
private def myMul (a b : MyG) : MyG :=
  ⟨a.r + (2 : ℝ) ^ a.k * b.r, ⟨a.q.val + (2 : ℚ) ^ a.k * b.q.val⟩, a.k + b.k⟩
private def myInv (a : MyG) : MyG :=
  ⟨-((2 : ℝ) ^ (-a.k) * a.r), ⟨-((2 : ℚ) ^ (-a.k) * a.q.val)⟩, -a.k⟩

instance : Group MyG where
  one := myOne
  mul := myMul
  inv := myInv
  mul_assoc a b c := by
    change myMul (myMul a b) c = myMul a (myMul b c)
    apply myG_ext <;> dsimp [myMul] <;>
      (try simp only [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]) <;> ring
  one_mul a := by
    change myMul myOne a = a
    apply myG_ext <;> dsimp [myOne, myMul] <;> simp
  mul_one a := by
    change myMul a myOne = a
    apply myG_ext <;> dsimp [myOne, myMul] <;> simp
  inv_mul_cancel a := by
    change myMul (myInv a) a = myOne
    apply myG_ext <;> dsimp [myOne, myMul, myInv] <;> ring

private lemma myG_one : (1 : MyG) = myOne := rfl
private lemma myG_mul (a b : MyG) : a * b = myMul a b := rfl
private lemma myG_inv (a : MyG) : a⁻¹ = myInv a := rfl

private lemma myG_topGroup : IsTopologicalGroup MyG := by
  have hr : Continuous (fun g : MyG => g.r) := continuous_fst.comp toProdHomeo.continuous
  have hq : Continuous (fun g : MyG => g.q) :=
    continuous_fst.comp (continuous_snd.comp toProdHomeo.continuous)
  have hk : Continuous (fun g : MyG => g.k) :=
    continuous_snd.comp (continuous_snd.comp toProdHomeo.continuous)
  have hmul : Continuous (fun p : MyG × MyG => p.1 * p.2) := by
    rw [continuous_induced_rng]
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · have hk1 : Continuous (fun p : MyG × MyG => p.1.k) := hk.comp continuous_fst
      have hpow : Continuous (fun p : MyG × MyG => (2 : ℝ) ^ p.1.k) :=
        (continuous_of_discreteTopology (f := fun z : ℤ => (2 : ℝ) ^ z)).comp hk1
      exact (hr.comp continuous_fst).add (hpow.mul (hr.comp continuous_snd))
    · have hdisc : Continuous (fun p : MyG × MyG => (p.1.q, p.1.k, p.2.q)) :=
        (hq.comp continuous_fst).prodMk ((hk.comp continuous_fst).prodMk (hq.comp continuous_snd))
      exact (continuous_of_discreteTopology
        (f := fun t : DiscRat × ℤ × DiscRat => (⟨t.1.val + (2 : ℚ) ^ t.2.1 * t.2.2.val⟩ : DiscRat))).comp hdisc
    · have hdisc : Continuous (fun p : MyG × MyG => (p.1.k, p.2.k)) :=
        (hk.comp continuous_fst).prodMk (hk.comp continuous_snd)
      exact (continuous_of_discreteTopology (f := fun t : ℤ × ℤ => t.1 + t.2)).comp hdisc
  have hinv : Continuous (fun g : MyG => g⁻¹) := by
    rw [continuous_induced_rng]
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · have hpow : Continuous (fun g : MyG => (2 : ℝ) ^ (-g.k)) :=
        (continuous_of_discreteTopology (f := fun z : ℤ => (2 : ℝ) ^ (-z))).comp hk
      exact (hpow.mul hr).neg
    · have hdisc : Continuous (fun g : MyG => (g.q, g.k)) := hq.prodMk hk
      exact (continuous_of_discreteTopology
        (f := fun t : DiscRat × ℤ => (⟨-((2 : ℚ) ^ (-t.2) * t.1.val)⟩ : DiscRat))).comp hdisc
    · exact (continuous_of_discreteTopology (f := fun z : ℤ => -z)).comp hk
  exact { toContinuousMul := ⟨hmul⟩, toContinuousInv := ⟨hinv⟩ }

private def H : Subgroup MyG where
  carrier := {g : MyG | g.r = 0 ∧ ∃ m : ℤ, g.q.val = m ∧ g.k = 0}
  one_mem' := ⟨rfl, 0, rfl, rfl⟩
  mul_mem' := by
    rintro a b ⟨har, ma, hma, hak⟩ ⟨hbr, mb, hmb, hbk⟩
    refine ⟨?_, ma + mb, ?_, ?_⟩
    · show a.r + (2 : ℝ) ^ a.k * b.r = 0
      simp [har, hbr]
    · show a.q.val + (2 : ℚ) ^ a.k * b.q.val = ((ma + mb : ℤ) : ℚ)
      simp [hak, hma, hmb]
    · show a.k + b.k = 0
      simp [hak, hbk]
  inv_mem' := by
    rintro a ⟨har, ma, hma, hak⟩
    refine ⟨?_, -ma, ?_, ?_⟩
    · show -((2 : ℝ) ^ (-a.k) * a.r) = 0
      simp [har]
    · show -((2 : ℚ) ^ (-a.k) * a.q.val) = ((-ma : ℤ) : ℚ)
      simp [hak, hma]
    · show -a.k = 0
      simp [hak]

private lemma H_closed : IsClosed (H : Set MyG) := by
  have hr : Continuous (fun g : MyG => g.r) := continuous_fst.comp toProdHomeo.continuous
  have hq : Continuous (fun g : MyG => g.q) :=
    continuous_fst.comp (continuous_snd.comp toProdHomeo.continuous)
  have hk : Continuous (fun g : MyG => g.k) :=
    continuous_snd.comp (continuous_snd.comp toProdHomeo.continuous)
  have hset : (H : Set MyG) =
      (fun g : MyG => g.r) ⁻¹' {0} ∩
      ((fun g : MyG => g.q) ⁻¹' {q : DiscRat | ∃ m : ℤ, q.val = m} ∩
      (fun g : MyG => g.k) ⁻¹' {0}) := by
    ext g
    simp [H]
  rw [hset]
  exact (isClosed_singleton.preimage hr).inter
    ((isClosed_discrete _).preimage hq |>.inter ((isClosed_discrete _).preimage hk))

private lemma H_discrete : DiscreteTopology H := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro ⟨x, hx⟩
  have hq : Continuous (fun g : MyG => g.q) :=
    continuous_fst.comp (continuous_snd.comp toProdHomeo.continuous)
  have hk : Continuous (fun g : MyG => g.k) :=
    continuous_snd.comp (continuous_snd.comp toProdHomeo.continuous)
  let proj : H → DiscRat × ℤ := fun y => (y.1.q, y.1.k)
  have hproj : Continuous proj :=
    (hq.comp continuous_subtype_val).prodMk (hk.comp continuous_subtype_val)
  have hpre : proj ⁻¹' {(x.q, x.k)} = {⟨x, hx⟩} := by
    ext ⟨y, hy⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Subtype.mk.injEq, proj]
    constructor
    · rintro ⟨hqeq, hkeq⟩
      exact myG_ext (by rw [hy.1, hx.1]) (congrArg DiscRat.val hqeq) hkeq
    · intro heq
      subst heq
      exact ⟨rfl, rfl⟩
  rw [← hpre]
  exact (isOpen_discrete _).preimage hproj

private lemma H_infinite : Infinite H := by
  refine Infinite.of_injective
    (fun m : ℤ => (⟨⟨0, ⟨m⟩, 0⟩, rfl, m, rfl, rfl⟩ : H)) ?_
  intro m1 m2 h
  have hq := congrArg (fun x : H => x.1.q.val) h
  dsimp at hq
  exact Int.cast_injective hq

private lemma conj_int (x : MyG) (m : ℤ) :
    x * ⟨0, ⟨m⟩, 0⟩ * x⁻¹ = ⟨0, ⟨(2 : ℚ) ^ x.k * m⟩, 0⟩ := by
  apply myG_ext <;> simp only [myG_mul, myG_inv, myMul, myInv]
  · simp only [mul_zero, add_zero]
    rw [zpow_neg, mul_neg, mul_inv_cancel_left₀ (zpow_ne_zero _ (by norm_num))]
    ring
  · rw [zpow_neg]
    have h2 : (2 : ℚ) ^ x.k ≠ 0 := zpow_ne_zero _ (by norm_num)
    field_simp [h2]
    ring
  · ring

private lemma H_commensurated (x : MyG) :
    (H.map (MulAut.conj x).toMonoidHom).relIndex H ≠ 0 := by
  let K := H.map (MulAut.conj x).toMonoidHom
  suffices hfin : Finite (H ⧸ K.subgroupOf H) by exact Nat.card_ne_zero.mpr ⟨inferInstance, hfin⟩
  by_cases hk : x.k < 0
  · have hsub : H ≤ K := by
      intro g hg
      rcases hg with ⟨hgr, m, hmg, hgk⟩
      let e : ℤ := -x.k
      have he : 0 ≤ e := by omega
      let m' : ℤ := (2 : ℤ) ^ e.toNat * m
      have hm' : (⟨0, ⟨m'⟩, 0⟩ : MyG) ∈ H := ⟨rfl, m', rfl, rfl⟩
      refine ⟨⟨0, ⟨m'⟩, 0⟩, hm', ?_⟩
      change x * ⟨0, ⟨m'⟩, 0⟩ * x⁻¹ = g
      rw [conj_int]
      apply myG_ext <;> dsimp
      · exact hgr.symm
      · rw [hmg]
        have heq : (x.k : ℤ) = -(e.toNat : ℤ) := by omega
        rw [heq, zpow_neg, zpow_natCast]
        push_cast [m']
        have h2 : ((2 : ℚ) ^ e.toNat) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [h2]
      · exact hgk.symm
    have htop : K.subgroupOf H = ⊤ := by
      rw [eq_top_iff]
      intro g _
      exact hsub g.2
    rw [htop]
    infer_instance
  · let d : ℕ := 2 ^ x.k.toNat
    have hd_pos : 0 < d := by positivity
    let f : Fin d → H ⧸ K.subgroupOf H := fun i =>
      QuotientGroup.mk ⟨⟨0, ⟨i.1⟩, 0⟩, rfl, i.1, rfl, rfl⟩
    refine Finite.of_surjective f ?_
    intro q_elt
    induction q_elt using Quotient.inductionOn with
    | h xg =>
    rcases xg with ⟨g, hgr, m, hmg, hgk⟩
    let q : ℤ := m / (d : ℤ)
    let r' : ℤ := m % (d : ℤ)
    have hr0 : 0 ≤ r' := Int.emod_nonneg m (by positivity)
    have hrlt : r' < d := Int.emod_lt_of_pos m (by positivity)
    let i : Fin d := ⟨r'.toNat, by omega⟩
    refine ⟨i, ?_⟩
    change f i = QuotientGroup.mk ⟨g, hgr, m, hmg, hgk⟩
    dsimp [f]
    rw [QuotientGroup.eq]
    rw [Subgroup.mem_subgroupOf]
    let h' : MyG := ⟨0, ⟨q⟩, 0⟩
    have hh' : h' ∈ H := ⟨rfl, q, rfl, rfl⟩
    refine ⟨h', hh', ?_⟩
    change x * ⟨0, ⟨q⟩, 0⟩ * x⁻¹ = (⟨0, ⟨i.1⟩, 0⟩ : MyG)⁻¹ * g
    rw [conj_int]
    apply myG_ext <;> simp only [myG_mul, myG_inv, myMul, myInv]
    · simp [hgr]
    · have hk_eq : x.k = (x.k.toNat : ℤ) := by omega
      have hdiv : (d : ℤ) * q + r' = m := Int.mul_ediv_add_emod m (d : ℤ)
      have hr_eq : (r'.toNat : ℤ) = r' := Int.toNat_of_nonneg hr0
      rw [hk_eq, zpow_natCast, neg_zero, zpow_zero, one_mul, one_mul, hmg]
      have hdivQ : (2 : ℚ) ^ x.k.toNat * (q : ℚ) + (r'.toNat : ℚ) = (m : ℚ) := by
        dsimp [d] at hdiv
        rw [← hr_eq] at hdiv
        exact_mod_cast hdiv
      push_cast [i]
      rw [← hdivQ]
      ring
    · simp [hgk]

private lemma H_not_commensurable_normal (N : Subgroup MyG) (hN : N.Normal) :
    ¬ H.Commensurable N := by
  rintro ⟨hHN, hNH⟩
  have hfinNH : Finite (H ⧸ N.subgroupOf H) := (Nat.card_ne_zero.mp hNH).2
  let seqH : ℕ → H ⧸ N.subgroupOf H := fun n =>
    QuotientGroup.mk ⟨⟨0, ⟨n⟩, 0⟩, rfl, n, rfl, rfl⟩
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite seqH
  wlog hab_lt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (by omega)
  have hmemN : (⟨0, ⟨((b - a : ℕ) : ℤ)⟩, 0⟩ : MyG) ∈ N := by
    dsimp [seqH] at heq
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at heq
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at heq
    have hcalc : (⟨0, ⟨(a : ℚ)⟩, 0⟩ : MyG)⁻¹ * ⟨0, ⟨(b : ℚ)⟩, 0⟩ =
        ⟨0, ⟨((b - a : ℕ) : ℤ)⟩, 0⟩ := by
      apply myG_ext
      · simp [myG_mul, myG_inv, myMul, myInv]
      · simp [myG_mul, myG_inv, myMul, myInv, Nat.cast_sub hab_lt.le]
        ring
      · simp [myG_mul, myG_inv, myMul, myInv]
    rw [hcalc] at heq
    exact heq
  let d : ℕ := b - a
  have hd_pos : 0 < d := by omega
  have hpowN : ∀ t : ℕ, (⟨0, ⟨(d : ℚ) / 2 ^ t⟩, 0⟩ : MyG) ∈ N := by
    intro t
    have hconj := hN.conj_mem _ hmemN ⟨0, ⟨0⟩, -(t : ℤ)⟩
    have hcalc := conj_int ⟨0, ⟨0⟩, -(t : ℤ)⟩ (d : ℤ)
    have hpow : (⟨0, ⟨(2 : ℚ) ^ (-(t : ℤ)) * (d : ℤ)⟩, 0⟩ : MyG) =
        ⟨0, ⟨(d : ℚ) / 2 ^ t⟩, 0⟩ := by
      apply myG_ext
      · rfl
      · dsimp
        rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]
        push_cast
        rfl
      · rfl
    rw [hcalc, hpow] at hconj
    exact hconj
  have hfinHN : Finite (N ⧸ H.subgroupOf N) := (Nat.card_ne_zero.mp hHN).2
  let seqN : ℕ → N ⧸ H.subgroupOf N := fun t =>
    QuotientGroup.mk ⟨⟨0, ⟨(d : ℚ) / 2 ^ (t + d)⟩, 0⟩, hpowN (t + d)⟩
  obtain ⟨t1, t2, htne, hteq⟩ := Finite.exists_ne_map_eq_of_infinite seqN
  wlog ht_lt : t1 < t2 generalizing t1 t2
  · exact this t2 t1 htne.symm hteq.symm (by omega)
  dsimp [seqN] at hteq
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hteq
  rcases hteq with ⟨_, m, hm, _⟩
  have hq : -((d : ℚ) / 2 ^ (t1 + d)) + (d : ℚ) / 2 ^ (t2 + d) = (m : ℚ) := by
    change -((2 : ℚ) ^ (-(0 : ℤ)) * ((d : ℚ) / 2 ^ (t1 + d))) +
      (2 : ℚ) ^ (-(0 : ℤ)) * ((d : ℚ) / 2 ^ (t2 + d)) = (m : ℚ) at hm
    simpa using hm
  have hmul : (d : ℚ) - (d : ℚ) * 2 ^ (t2 - t1) = (m : ℚ) * 2 ^ (t2 + d) := by
    have hpow_split : (2 : ℚ) ^ (t2 + d) = 2 ^ (t1 + d) * 2 ^ (t2 - t1) := by
      rw [← pow_add, show t1 + d + (t2 - t1) = t2 + d by omega]
    have hpos1 : (2 : ℚ) ^ (t1 + d) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpos2 : (2 : ℚ) ^ (t2 + d) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hscaled := congrArg (· * (2 : ℚ) ^ (t2 + d)) hq
    have h1 : (d : ℚ) / 2 ^ (t1 + d) * (2 : ℚ) ^ (t2 + d) = (d : ℚ) * 2 ^ (t2 - t1) := by
      rw [hpow_split]
      field_simp [hpos1]
    have h2 : (d : ℚ) / 2 ^ (t2 + d) * (2 : ℚ) ^ (t2 + d) = (d : ℚ) :=
      div_mul_cancel₀ _ hpos2
    rw [add_mul, neg_mul, h1, h2] at hscaled
    linarith
  have hZ : (d : ℤ) * (1 - (2 : ℤ) ^ (t2 - t1)) = m * (2 : ℤ) ^ (t2 + d) := by
    exact_mod_cast (by linarith : (d : ℚ) * (1 - 2 ^ (t2 - t1)) = m * 2 ^ (t2 + d))
  have hdvdZ : (2 : ℤ) ^ (t2 + d) ∣ (d : ℤ) * ((2 : ℤ) ^ (t2 - t1) - 1) := by
    refine ⟨-m, ?_⟩
    linarith
  have hdvdN : 2 ^ (t2 + d) ∣ d * (2 ^ (t2 - t1) - 1) := by
    have h1 : 1 ≤ 2 ^ (t2 - t1) := Nat.one_le_pow _ _ (by norm_num)
    rw [← Int.natCast_dvd_natCast]
    push_cast [h1]
    exact hdvdZ
  have hcop : Nat.Coprime (2 ^ (t2 + d)) (2 ^ (t2 - t1) - 1) := by
    apply Nat.Coprime.pow_left
    have hpos_pow : 1 ≤ 2 ^ (t2 - t1) := Nat.one_le_pow _ _ (by norm_num)
    have htwo : 2 ∣ 2 ^ (t2 - t1) := dvd_pow_self 2 (by omega)
    rcases htwo with ⟨u, hu⟩
    have hu_pos : 1 ≤ u := by omega
    rw [hu]
    have hodd : ¬ 2 ∣ (2 * u - 1) := by omega
    exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hodd
  have hdvd_d : 2 ^ (t2 + d) ∣ d := hcop.dvd_of_dvd_mul_right hdvdN
  have hle : 2 ^ (t2 + d) ≤ d := Nat.le_of_dvd hd_pos hdvd_d
  have hlt1 : d < 2 ^ d := Nat.lt_two_pow_self
  have hlt2 : 2 ^ d ≤ 2 ^ (t2 + d) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma H_not_in_discrete_factor : ¬ OMA.S_mo_143577.InDiscreteFactor H := by
  rintro ⟨A, B, _, _, _, _, _, _, hdiscA, _, _, e, he, _, heH⟩
  have hγ : Continuous (fun r : ℝ => (e ⟨r, ⟨0⟩, 0⟩).1) := by
    refine continuous_fst.comp (he.comp ?_)
    rw [continuous_induced_rng]
    exact Continuous.prodMk continuous_id (Continuous.prodMk continuous_const continuous_const)
  have hconst : ∀ r : ℝ, (e ⟨r, ⟨0⟩, 0⟩).1 = 1 := by
    have hclopen : IsClopen {r : ℝ | (e ⟨r, ⟨0⟩, 0⟩).1 = 1} :=
      ⟨isClosed_singleton.preimage hγ, (isOpen_discrete ({1} : Set A)).preimage hγ⟩
    have h0_mem : (0 : ℝ) ∈ {r : ℝ | (e ⟨r, ⟨0⟩, 0⟩).1 = 1} := by
      show (e ⟨0, ⟨0⟩, 0⟩).1 = 1
      have h1 : (⟨0, ⟨0⟩, 0⟩ : MyG) = (1 : MyG) := rfl
      rw [h1, map_one, Prod.fst_one]
    rcases isClopen_iff.mp hclopen with hempty | huniv
    · exfalso
      rw [hempty] at h0_mem
      exact h0_mem
    · intro r
      have hr : r ∈ {r : ℝ | (e ⟨r, ⟨0⟩, 0⟩).1 = 1} := by rw [huniv]; trivial
      exact hr
  let g : MyG := ⟨0, ⟨0⟩, 1⟩
  let d : MyG := e.symm ((e g).1, 1)
  let k : MyG := e.symm (1, (e g).2)
  have hdk : d * k = g := by
    dsimp [d, k]
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, e.symm_apply_apply]
  have hd_comm : ∀ x : MyG, (e x).1 = 1 → d * x = x * d := by
    intro x hx
    apply e.injective
    simp only [map_mul, d, e.apply_symm_apply]
    ext <;> simp [hx]
  have hd_comm_1 : d * ⟨1, ⟨0⟩, 0⟩ = ⟨1, ⟨0⟩, 0⟩ * d :=
    hd_comm ⟨1, ⟨0⟩, 0⟩ (hconst 1)
  have hdk_zero : d.k = 0 := by
    have hr := congrArg MyG.r hd_comm_1
    change d.r + (2 : ℝ) ^ d.k * 1 = 1 + (2 : ℝ) ^ (0 : ℤ) * d.r at hr
    have hpow : (2 : ℝ) ^ d.k = 1 := by
      rw [zpow_zero, one_mul, mul_one] at hr
      linarith
    have : (2 : ℝ) ^ d.k = (2 : ℝ) ^ (0 : ℤ) := by simpa using hpow
    exact StrictMono.injective (fun a b hab => by exact zpow_lt_zpow_right₀ (by norm_num) hab) this
  have hkk_one : k.k = 1 := by
    have hk_eq := congrArg MyG.k hdk
    change d.k + k.k = 1 at hk_eq
    omega
  have hk_comm_H : ∀ h ∈ H, h * k = k * h := by
    intro h hh
    apply e.injective
    simp only [map_mul, k, e.apply_symm_apply]
    have hh2 := heH h hh
    ext <;> simp [hh2]
  have h_mem : (⟨0, ⟨1⟩, 0⟩ : MyG) ∈ H := ⟨rfl, 1, rfl, rfl⟩
  have hq := congrArg (fun x => x.q.val) (hk_comm_H ⟨0, ⟨1⟩, 0⟩ h_mem)
  change (1 : ℚ) + (2 : ℚ) ^ (0 : ℤ) * k.q.val = k.q.val + (2 : ℚ) ^ k.k * 1 at hq
  rw [hkk_one] at hq
  norm_num at hq
  linarith

theorem main_proof :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsTopologicalGroup G ∧ T2Space G ∧ LocallyCompactSpace G ∧ ¬ DiscreteTopology G ∧
      ∃ H : Subgroup G, IsClosed (H : Set G) ∧ DiscreteTopology H ∧ Infinite H ∧
        (∀ x : G, (H.map (MulAut.conj x).toMonoidHom).relIndex H ≠ 0) ∧
        (∀ N : Subgroup G, N.Normal → ¬ H.Commensurable N) ∧
        ¬ OMA.S_mo_143577.InDiscreteFactor H :=
  ⟨MyG, inferInstance, inferInstance,
    myG_topGroup, myG_t2, myG_lc, myG_not_discrete,
    H, H_closed, H_discrete, H_infinite,
    H_commensurated, H_not_commensurable_normal, H_not_in_discrete_factor⟩

end

end OMA.P_mo_143577

theorem OMA.solution : type_of% @OMA.S_mo_143577.main :=
  OMA.P_mo_143577.main_proof
