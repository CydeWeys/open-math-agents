import OMAStatements.S_mo_233317

namespace OMA.S_mo_233317.Proof

def inY (p : ℝ × ℝ) : Prop :=
  p = (0, 0) ∨ (p.2 = 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1) ∨
    (∃ n : ℕ, 0 < n ∧ p.1 = (n : ℝ)⁻¹ ∧ 0 ≤ p.2 ∧ p.2 ≤ 1)

abbrev Y := {p : ℝ × ℝ // inY p}

def y0 : Y := ⟨(0, 0), Or.inl rfl⟩
def y1 : Y := ⟨(1, 1), Or.inr (Or.inl ⟨rfl, zero_le_one, le_rfl⟩)⟩

lemma y0_in_U : y0.1.2 < 1 / 2 := by norm_num [y0]

def U : Set Y := {p : Y | p.1.2 < 1 / 2}
def V : Set Y := {p : Y | p.1 ≠ (0, 0)}

lemma isOpen_U : IsOpen U :=
  isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const

lemma isOpen_V : IsOpen V :=
  (isClosed_singleton (x := ((0 : ℝ), (0 : ℝ)))).isOpen_compl.preimage continuous_subtype_val

lemma U_union_V : U ∪ V = Set.univ := by
  ext p
  simp only [Set.mem_union, Set.mem_univ, iff_true, U, V, Set.mem_ofPred_eq]
  by_cases h : p.1 = (0, 0)
  · left; rw [h]; norm_num
  · right; exact h

lemma split_open_lt_gt {N : Set Y} (hN_conn : IsPreconnected N) (hN_sub : N ⊆ U)
    (hy0 : y0 ∈ N) {p : Y} (hp : p ∈ N) (n : ℕ) (hn : 0 < n) (hp_x : p.1.1 = (n : ℝ)⁻¹) :
    False := by
  let c : ℝ := 2 / (2 * (n : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  have hc_lt : c < (n : ℝ)⁻¹ := by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_lt_iff₀ (by positivity), inv_eq_one_div, div_mul_eq_mul_div, lt_div_iff₀ hnR]
    linarith
  have hc_ne : ∀ k : ℕ, 0 < k → (k : ℝ)⁻¹ ≠ c := by
    intro k hk heq
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 : (k : ℝ)⁻¹ = 2 / (2 * (n : ℝ) + 1) := heq
    rw [inv_eq_one_div, div_eq_div_iff hkR.ne' (by positivity)] at h1
    have hnat : 2 * k = 2 * n + 1 := by
      exact_mod_cast (by push_cast; linarith : ((2 * k : ℕ) : ℝ) = ((2 * n + 1 : ℕ) : ℝ))
    omega
  let A : Set Y := {q : Y | q.1.1 < c}
  let B : Set Y := {q : Y | c < q.1.1}
  have hA : IsOpen A := isOpen_lt (continuous_fst.comp continuous_subtype_val) continuous_const
  have hB : IsOpen B := isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
  have hsub : N ⊆ A ∪ B := by
    intro q hqN
    have hqU : q.1.2 < 1 / 2 := hN_sub hqN
    rcases q.2 with hq0 | ⟨hqy, _⟩ | ⟨k, hk, hqx, _⟩
    · left; change q.1.1 < c; rw [hq0]; exact hc_pos
    · exfalso; linarith
    · rcases lt_trichotomy (k : ℝ)⁻¹ c with hlt | heq | hgt
      · left; change q.1.1 < c; rw [hqx]; exact hlt
      · exact absurd heq (hc_ne k hk)
      · right; change c < q.1.1; rw [hqx]; exact hgt
  have hdisj : N ∩ (A ∩ B) = ∅ := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and, A, B,
      Set.mem_ofPred_eq]
    intro _ h1 h2
    linarith
  rcases (isPreconnected_iff_subset_of_disjoint.mp hN_conn) A B hA hB hsub hdisj with hNA | hNB
  · have hpA : p.1.1 < c := hNA hp
    rw [hp_x] at hpA
    linarith
  · have hy0B : c < y0.1.1 := hNB hy0
    change c < (0 : ℝ) at hy0B
    linarith

lemma not_locallyConnectedSpace_Y : ¬ LocallyConnectedSpace Y := by
  intro hlc
  rw [locallyConnectedSpace_iff_connected_subsets] at hlc
  obtain ⟨N, hN_nhd, hN_conn, hN_sub⟩ := hlc y0 U (isOpen_U.mem_nhds y0_in_U)
  rw [mem_nhds_iff] at hN_nhd
  obtain ⟨W, hWN, hWopen, hy0W⟩ := hN_nhd
  have hW_sub : ∃ r > 0, ∀ q : Y, dist q.1 y0.1 < r → q ∈ W := by
    have hW' := isOpen_induced_iff.mp hWopen
    obtain ⟨O, hOopen, hOW⟩ := hW'
    have hy0O : y0.1 ∈ O := by rw [← hOW] at hy0W; exact hy0W
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOopen y0.1 hy0O
    refine ⟨r, hr, fun q hdist => ?_⟩
    rw [← hOW]
    exact hball hdist
  obtain ⟨r, hr, hball⟩ := hW_sub
  obtain ⟨n, hn_lt⟩ := exists_nat_one_div_lt hr
  have hn_pos : 0 < n + 1 := Nat.succ_pos n
  let pn : Y := ⟨(((n + 1 : ℕ) : ℝ)⁻¹, 0),
    Or.inr (Or.inr ⟨n + 1, hn_pos, rfl, le_rfl, zero_le_one⟩)⟩
  have hdist : dist pn.1 y0.1 < r := by
    rw [Prod.dist_eq, y0]
    simp only [pn, sub_zero, Real.dist_eq]
    have hnonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    rw [abs_of_nonneg hnonneg, abs_zero, max_eq_left hnonneg]
    simpa [one_div] using hn_lt
  have hpn_N : pn ∈ N := hWN (hball pn hdist)
  have hy0_N : y0 ∈ N := hWN hy0W
  exact split_open_lt_gt hN_conn hN_sub hy0_N hpn_N (n + 1) hn_pos rfl

lemma preconnected_Y : PreconnectedSpace Y := by
  rw [preconnectedSpace_iff_univ]
  let Y0 : Set Y := {p : Y | p.1 ≠ (0, 0)}
  have hy1_Y0 : y1 ∈ Y0 := by simp [Y0, y1]
  have hjoin_top : ∀ (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1),
      JoinedIn Y0 y1 ⟨(x, 1), Or.inr (Or.inl ⟨rfl, hx0, hx1⟩)⟩ := by
    intro x hx0 hx1
    let γ : Path y1 ⟨(x, 1), Or.inr (Or.inl ⟨rfl, hx0, hx1⟩)⟩ :=
      { toFun := fun t => ⟨((1 - (t : ℝ)) * 1 + (t : ℝ) * x, 1), by
          refine Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)
          · have ht0 : 0 ≤ (t : ℝ) := t.2.1
            have ht1 : (t : ℝ) ≤ 1 := t.2.2
            nlinarith
          · have ht0 : 0 ≤ (t : ℝ) := t.2.1
            have ht1 : (t : ℝ) ≤ 1 := t.2.2
            nlinarith⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _
          exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        source' := by ext <;> simp [y1]
        target' := by ext <;> simp }
    refine ⟨γ, fun t => ?_⟩
    simp only [Y0, Set.mem_ofPred_eq, γ]
    intro h
    have := congrArg Prod.snd h
    norm_num at this
  have hpath_Y0 : IsPathConnected Y0 := by
    refine ⟨y1, hy1_Y0, fun p hp => ?_⟩
    rcases p.2 with hp0 | ⟨hpy, hpx0, hpx1⟩ | ⟨n, hn, hpx, hpy0, hpy1⟩
    · exact absurd hp0 hp
    · have hp_eq : p = ⟨(p.1.1, 1), Or.inr (Or.inl ⟨rfl, hpx0, hpx1⟩)⟩ := by
        ext <;> simp [hpy]
      rw [hp_eq]
      exact hjoin_top p.1.1 hpx0 hpx1
    · have hn1 : (n : ℝ)⁻¹ ≤ 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact inv_le_one_of_one_le₀ this
      have hn0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
      let top_n : Y := ⟨((n : ℝ)⁻¹, 1), Or.inr (Or.inl ⟨rfl, hn0, hn1⟩)⟩
      have hj1 : JoinedIn Y0 y1 top_n := hjoin_top (n : ℝ)⁻¹ hn0 hn1
      let γ2 : Path top_n p :=
        { toFun := fun t => ⟨((n : ℝ)⁻¹, (1 - (t : ℝ)) * 1 + (t : ℝ) * p.1.2), by
            refine Or.inr (Or.inr ⟨n, hn, rfl, ?_, ?_⟩)
            · have ht0 : 0 ≤ (t : ℝ) := t.2.1
              have ht1 : (t : ℝ) ≤ 1 := t.2.2
              nlinarith
            · have ht0 : 0 ≤ (t : ℝ) := t.2.1
              have ht1 : (t : ℝ) ≤ 1 := t.2.2
              nlinarith⟩
          continuous_toFun := by
            refine Continuous.subtype_mk (Continuous.prodMk continuous_const ?_) _
            exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)
          source' := by ext <;> simp [top_n]
          target' := by ext <;> simp [hpx] }
      have hj2 : JoinedIn Y0 top_n p := by
        refine ⟨γ2, fun t => ?_⟩
        simp only [Y0, Set.mem_ofPred_eq, γ2]
        intro h
        have hfst := congrArg Prod.fst h
        dsimp at hfst
        have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
        linarith
      exact hj1.trans hj2
  have hY0_conn : IsPreconnected Y0 := hpath_Y0.isConnected.isPreconnected
  have hy0_clos : y0 ∈ closure Y0 := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    let pn : Y := ⟨(((n + 1 : ℕ) : ℝ)⁻¹, 0),
      Or.inr (Or.inr ⟨n + 1, Nat.succ_pos n, rfl, le_rfl, zero_le_one⟩)⟩
    refine ⟨pn, ?_, ?_⟩
    · simp only [Y0, Set.mem_ofPred_eq, pn]
      intro h
      have hfst := congrArg Prod.fst h
      dsimp at hfst
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    · change dist y0.1 pn.1 < ε
      rw [Prod.dist_eq, y0]
      simp only [pn, zero_sub, Real.dist_eq, neg_zero, abs_zero]
      have hnonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      rw [abs_neg, abs_of_nonneg hnonneg, max_eq_left hnonneg]
      simpa [one_div] using hn
  have huniv : closure Y0 = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro p
    by_cases hp : p = y0
    · rw [hp]; exact hy0_clos
    · have hpY0 : p ∈ Y0 := by simp only [Y0, Set.mem_ofPred_eq]; exact fun h => hp (Subtype.ext h)
      exact subset_closure hpY0
  rw [← huniv]
  exact hY0_conn.closure

lemma solve :
    ∃ (Y : Type) (t : TopologicalSpace Y), letI := t
      ¬ LocallyConnectedSpace Y ∧ ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
        ∃ (a : ConnectedComponents U → Bool) (b : ConnectedComponents V → Bool),
          (∀ (y : Y) (hu : y ∈ U) (hv : y ∈ V),
            a (.mk ⟨y, hu⟩) = b (.mk ⟨y, hv⟩)) ∧
          ¬ ∃ h : ConnectedComponents Y → Bool,
            (∀ u : U, h (.mk u.val) = a (.mk u)) ∧
            (∀ v : V, h (.mk v.val) = b (.mk v)) := by
  classical
  refine ⟨Y, inferInstance, not_locallyConnectedSpace_Y, U, V, isOpen_U, isOpen_V, U_union_V, ?_⟩
  let u0 : U := ⟨y0, y0_in_U⟩
  let a : ConnectedComponents U → Bool := fun c => if c = ConnectedComponents.mk u0 then true else false
  let b : ConnectedComponents V → Bool := fun _ => false
  refine ⟨a, b, ?_, ?_⟩
  · intro y hyU hyV
    have hne : ConnectedComponents.mk ⟨y, hyU⟩ ≠ ConnectedComponents.mk u0 := by
      intro heq
      rw [ConnectedComponents.coe_eq_coe] at heq
      have hy_in : (⟨y, hyU⟩ : U) ∈ connectedComponent u0 := by
        rw [← heq]
        exact mem_connectedComponent
      let N : Set Y := Subtype.val '' (connectedComponent u0)
      have hN_conn : IsPreconnected N :=
        (isPreconnected_connectedComponent (x := u0)).image Subtype.val continuous_subtype_val.continuousOn
      have hN_sub : N ⊆ U := by
        rintro q ⟨⟨q', hq'U⟩, _, rfl⟩
        exact hq'U
      have hy0_N : y0 ∈ N := ⟨u0, mem_connectedComponent, rfl⟩
      have hy_N : y ∈ N := ⟨⟨y, hyU⟩, hy_in, rfl⟩
      rcases y.2 with hy0' | ⟨hyy, _⟩ | ⟨n, hn, hyx, _⟩
      · exact hyV hy0'
      · have hyU' : y.1.2 < 1 / 2 := hyU
        linarith
      · exact split_open_lt_gt hN_conn hN_sub hy0_N hy_N n hn hyx
    simp [a, b, hne]
  · rintro ⟨h, ha, hb⟩
    have hy1V : y1 ∈ V := by
      simp only [V, Set.mem_ofPred_eq, y1]
      intro h0
      have := congrArg Prod.snd h0
      norm_num at this
    have hconn : ConnectedComponents.mk y0 = ConnectedComponents.mk y1 := by
      have := preconnected_Y
      exact Subsingleton.elim _ _
    have htrue : h (ConnectedComponents.mk y0) = true := by
      have h1 := ha u0
      simpa [a, u0] using h1
    have hfalse : h (ConnectedComponents.mk y1) = false := by
      have h2 := hb ⟨y1, hy1V⟩
      simpa [b] using h2
    rw [hconn] at htrue
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

end OMA.S_mo_233317.Proof

theorem OMA.solution : type_of% @OMA.S_mo_233317.main :=
  OMA.S_mo_233317.Proof.solve
