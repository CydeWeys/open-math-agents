import OMAStatements.S_mo_125636

namespace OMA.S_mo_125636_Proof

open OMA.S_mo_125636 Filter Topology

section VectorLattice

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {C : Set V}

private lemma coneLE_refl (hC : IsCone C) (x : V) : ConeLE C x x := by
  simpa [ConeLE] using hC.2.1

private lemma coneLE_trans (hC : IsCone C) {x y z : V}
    (hxy : ConeLE C x y) (hyz : ConeLE C y z) : ConeLE C x z := by
  have h : z - x = (z - y) + (y - x) := by abel
  rw [ConeLE, h]
  exact hC.2.2.2.2 _ hyz _ hxy

private lemma coneLE_antisymm (hC : IsCone C) {x y : V}
    (hxy : ConeLE C x y) (hyx : ConeLE C y x) : x = y := by
  have hneg : -(y - x) ∈ C := by simpa [ConeLE] using hyx
  have hzero : y - x = 0 := hC.2.2.2.1 (y - x) hxy hneg
  exact (sub_eq_zero.mp hzero).symm

omit [NormedSpace ℝ V] in
private lemma coneLE_add_right_iff (x y z : V) :
    ConeLE C (x + z) (y + z) ↔ ConeLE C x y := by
  simp [ConeLE]

omit [NormedSpace ℝ V] in
private lemma coneLE_add_left_iff (x y z : V) :
    ConeLE C (z + x) (z + y) ↔ ConeLE C x y := by
  simp [ConeLE]

private lemma coneLE_add (hC : IsCone C) {a b c d : V}
    (hab : ConeLE C a b) (hcd : ConeLE C c d) : ConeLE C (a + c) (b + d) := by
  have h : (b + d) - (a + c) = (b - a) + (d - c) := by abel
  rw [ConeLE, h]
  exact hC.2.2.2.2 _ hab _ hcd

omit [NormedSpace ℝ V] in
private lemma coneLE_neg_iff (x y : V) :
    ConeLE C (-x) (-y) ↔ ConeLE C y x := by
  have h : -y - -x = x - y := by abel
  simp [ConeLE, h]

private lemma coneLE_smul (hC : IsCone C) {a : ℝ} (ha : 0 ≤ a) {x y : V}
    (hxy : ConeLE C x y) : ConeLE C (a • x) (a • y) := by
  rw [ConeLE, ← smul_sub]
  exact hC.2.2.1 a ha _ hxy

private lemma coneLE_smul_iff (hC : IsCone C) {a : ℝ} (ha : 0 < a) (x y : V) :
    ConeLE C (a • x) (a • y) ↔ ConeLE C x y := by
  constructor
  · intro h
    have h' := coneLE_smul hC (inv_nonneg.mpr ha.le) h
    simpa [inv_smul_smul₀ ha.ne'] using h'
  · exact coneLE_smul hC ha.le

omit [NormedSpace ℝ V] in
private lemma coneLE_zero_iff (x : V) : ConeLE C 0 x ↔ x ∈ C := by
  simp [ConeLE]

private lemma coneLE_smul_le_smul (hC : IsCone C) {x : V} (hx : ConeLE C 0 x)
    {a b : ℝ} (hab : a ≤ b) : ConeLE C (a • x) (b • x) := by
  rw [ConeLE, ← sub_smul]
  exact hC.2.2.1 (b - a) (sub_nonneg.mpr hab) x ((coneLE_zero_iff x).mp hx)

private lemma coneLE_smul_mono_cancel (hC : IsCone C) {x : V} (hx : ConeLE C 0 x)
    (hx0 : x ≠ 0) {a b : ℝ} (h : ConeLE C (a • x) (b • x)) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have h1 : (b - a) • x ∈ C := by simpa [ConeLE, sub_smul] using h
  have h2 : (a - b) • x ∈ C := hC.2.2.1 (a - b) (sub_pos.mpr hlt).le x ((coneLE_zero_iff x).mp hx)
  have hneg : -((a - b) • x) ∈ C := by
    have heq : -((a - b) • x) = (b - a) • x := by rw [← neg_smul, neg_sub]
    rw [heq]; exact h1
  have hzero : (a - b) • x = 0 := hC.2.2.2.1 _ h2 hneg
  rcases smul_eq_zero.mp hzero with hab | hxz
  · linarith
  · exact hx0 hxz

/-- Archimedean property from closedness of `C`: if `x ≤ ε • y` for all `ε > 0`, then `x ≤ 0`. -/
private lemma coneLE_archimedean (hC : IsCone C) {x y : V}
    (h : ∀ ε : ℝ, 0 < ε → ConeLE C x (ε • y)) : ConeLE C x 0 := by
  have hcont : Continuous (fun t : ℝ => t • y - x) :=
    (continuous_id.smul continuous_const).sub continuous_const
  have hclosed : IsClosed ((fun t : ℝ => t • y - x) ⁻¹' C) := hC.1.preimage hcont
  have hsub : Set.Ioi (0 : ℝ) ⊆ (fun t : ℝ => t • y - x) ⁻¹' C := fun ε hε => h ε hε
  have hmem : (0 : ℝ) ∈ (fun t : ℝ => t • y - x) ⁻¹' C :=
    hclosed.closure_subset_iff.mpr hsub (by simp [closure_Ioi])
  simpa [ConeLE] using hmem

/-- Upper bound for `{t : ℝ | t • a ≤ v}` when `0 < a`. -/
private lemma bddAbove_smul_le (hC : IsCone C) {a : V} (ha : ConeLE C 0 a) (ha0 : a ≠ 0) (v : V) :
    BddAbove {t : ℝ | ConeLE C (t • a) v} := by
  by_contra hnb
  rw [not_bddAbove_iff] at hnb
  have harch : ∀ ε : ℝ, 0 < ε → ConeLE C a (ε • v) := by
    intro ε hε
    obtain ⟨t, ht, hlt⟩ := hnb ε⁻¹
    have htpos : 0 < t := lt_trans (inv_pos.mpr hε) hlt
    have h1 : ConeLE C (ε⁻¹ • a) (t • a) := coneLE_smul_le_smul hC ha hlt.le
    have h2 : ConeLE C (ε⁻¹ • a) v := coneLE_trans hC h1 ht
    have h3 := coneLE_smul hC hε.le h2
    simpa [smul_smul, mul_inv_cancel₀ hε.ne'] using h3
  have ha_le0 : ConeLE C a 0 := coneLE_archimedean hC harch
  exact ha0 (coneLE_antisymm hC ha_le0 ha)

/-- Binary supremum hypothesis (the genuine mathematical definition of minihedral). -/
private def BinarySup (C : Set V) : Prop :=
  ∀ x y : V, ∃ u : V, IsSupCone C ({x, y} : Set V) u

private noncomputable def cSup (hB : BinarySup C) (x y : V) : V :=
  Classical.choose (hB x y)

omit [NormedSpace ℝ V] in
private lemma cSup_spec (hB : BinarySup C) (x y : V) :
    IsSupCone C ({x, y} : Set V) (cSup hB x y) :=
  Classical.choose_spec (hB x y)

omit [NormedSpace ℝ V] in
private lemma le_cSup_left (hB : BinarySup C) (x y : V) : ConeLE C x (cSup hB x y) :=
  (cSup_spec hB x y).1 x (by simp)

omit [NormedSpace ℝ V] in
private lemma le_cSup_right (hB : BinarySup C) (x y : V) : ConeLE C y (cSup hB x y) :=
  (cSup_spec hB x y).1 y (by simp)

omit [NormedSpace ℝ V] in
private lemma cSup_le (hB : BinarySup C) {x y w : V}
    (hx : ConeLE C x w) (hy : ConeLE C y w) : ConeLE C (cSup hB x y) w := by
  apply (cSup_spec hB x y).2 w
  rintro z (rfl | rfl)
  · exact hx
  · exact hy

private lemma cSup_le_iff (hC : IsCone C) (hB : BinarySup C) (x y w : V) :
    ConeLE C (cSup hB x y) w ↔ ConeLE C x w ∧ ConeLE C y w :=
  ⟨fun h => ⟨coneLE_trans hC (le_cSup_left hB x y) h, coneLE_trans hC (le_cSup_right hB x y) h⟩,
   fun ⟨hx, hy⟩ => cSup_le hB hx hy⟩

private lemma cSup_comm (hC : IsCone C) (hB : BinarySup C) (x y : V) :
    cSup hB x y = cSup hB y x :=
  coneLE_antisymm hC
    (cSup_le hB (le_cSup_right hB y x) (le_cSup_left hB y x))
    (cSup_le hB (le_cSup_right hB x y) (le_cSup_left hB x y))

private lemma cSup_self (hC : IsCone C) (hB : BinarySup C) (x : V) :
    cSup hB x x = x :=
  coneLE_antisymm hC (cSup_le hB (coneLE_refl hC x) (coneLE_refl hC x)) (le_cSup_left hB x x)

private lemma cSup_eq_left (hC : IsCone C) (hB : BinarySup C) {x y : V} (h : ConeLE C y x) :
    cSup hB x y = x :=
  coneLE_antisymm hC (cSup_le hB (coneLE_refl hC x) h) (le_cSup_left hB x y)

private lemma cSup_add_right (hC : IsCone C) (hB : BinarySup C) (x y z : V) :
    cSup hB (x + z) (y + z) = cSup hB x y + z := by
  apply coneLE_antisymm hC
  · apply cSup_le hB
    · exact (coneLE_add_right_iff _ _ _).mpr (le_cSup_left hB x y)
    · exact (coneLE_add_right_iff _ _ _).mpr (le_cSup_right hB x y)
  · have h1 : ConeLE C (cSup hB x y) (cSup hB (x + z) (y + z) - z) := by
      apply cSup_le hB
      · have := le_cSup_left hB (x + z) (y + z)
        have h' : cSup hB (x + z) (y + z) - z - x = cSup hB (x + z) (y + z) - (x + z) := by abel
        simpa [ConeLE, h'] using this
      · have := le_cSup_right hB (x + z) (y + z)
        have h' : cSup hB (x + z) (y + z) - z - y = cSup hB (x + z) (y + z) - (y + z) := by abel
        simpa [ConeLE, h'] using this
    have h' : cSup hB (x + z) (y + z) - (cSup hB x y + z) =
        cSup hB (x + z) (y + z) - z - cSup hB x y := by abel
    simpa [ConeLE, h'] using h1

private lemma cSup_smul (hC : IsCone C) (hB : BinarySup C) {a : ℝ} (ha : 0 ≤ a) (x y : V) :
    cSup hB (a • x) (a • y) = a • cSup hB x y := by
  rcases ha.eq_or_lt with rfl | hpos
  · simp [cSup_self hC hB]
  · apply coneLE_antisymm hC
    · exact cSup_le hB (coneLE_smul hC hpos.le (le_cSup_left hB x y))
        (coneLE_smul hC hpos.le (le_cSup_right hB x y))
    · have h1 : ConeLE C (cSup hB x y) (a⁻¹ • cSup hB (a • x) (a • y)) := by
        apply cSup_le hB
        · have := coneLE_smul hC (inv_pos.mpr hpos).le (le_cSup_left hB (a • x) (a • y))
          simpa [inv_smul_smul₀ hpos.ne'] using this
        · have := coneLE_smul hC (inv_pos.mpr hpos).le (le_cSup_right hB (a • x) (a • y))
          simpa [inv_smul_smul₀ hpos.ne'] using this
      have := coneLE_smul hC hpos.le h1
      simpa [smul_inv_smul₀ hpos.ne'] using this

private noncomputable def cInf (hB : BinarySup C) (x y : V) : V :=
  -cSup hB (-x) (-y)

omit [NormedSpace ℝ V] in
private lemma cInf_le_left (hB : BinarySup C) (x y : V) : ConeLE C (cInf hB x y) x := by
  have h := le_cSup_left hB (-x) (-y)
  have heq : x - -cSup hB (-x) (-y) = cSup hB (-x) (-y) - -x := by abel
  simpa [cInf, ConeLE, heq] using h

omit [NormedSpace ℝ V] in
private lemma cInf_le_right (hB : BinarySup C) (x y : V) : ConeLE C (cInf hB x y) y := by
  have h := le_cSup_right hB (-x) (-y)
  have heq : y - -cSup hB (-x) (-y) = cSup hB (-x) (-y) - -y := by abel
  simpa [cInf, ConeLE, heq] using h

omit [NormedSpace ℝ V] in
private lemma le_cInf (hB : BinarySup C) {w x y : V}
    (hx : ConeLE C w x) (hy : ConeLE C w y) : ConeLE C w (cInf hB x y) := by
  have h : ConeLE C (cSup hB (-x) (-y)) (-w) :=
    cSup_le hB ((coneLE_neg_iff x w).mpr hx) ((coneLE_neg_iff y w).mpr hy)
  have heq : -cSup hB (-x) (-y) - w = -w - cSup hB (-x) (-y) := by abel
  simpa [cInf, ConeLE, heq] using h

private lemma le_cInf_iff (hC : IsCone C) (hB : BinarySup C) (w x y : V) :
    ConeLE C w (cInf hB x y) ↔ ConeLE C w x ∧ ConeLE C w y :=
  ⟨fun h => ⟨coneLE_trans hC h (cInf_le_left hB x y), coneLE_trans hC h (cInf_le_right hB x y)⟩,
   fun ⟨hx, hy⟩ => le_cInf hB hx hy⟩

private lemma cInf_comm (hC : IsCone C) (hB : BinarySup C) (x y : V) :
    cInf hB x y = cInf hB y x := by
  simp [cInf, cSup_comm hC hB]

private lemma cInf_mono (hC : IsCone C) (hB : BinarySup C) {a b c d : V}
    (hab : ConeLE C a b) (hcd : ConeLE C c d) : ConeLE C (cInf hB a c) (cInf hB b d) :=
  le_cInf hB (coneLE_trans hC (cInf_le_left hB a c) hab)
    (coneLE_trans hC (cInf_le_right hB a c) hcd)

private lemma cInf_add_right (hC : IsCone C) (hB : BinarySup C) (x y z : V) :
    cInf hB (x + z) (y + z) = cInf hB x y + z := by
  unfold cInf
  have h1 : -(x + z) = -x + (-z) := by abel
  have h2 : -(y + z) = -y + (-z) := by abel
  rw [h1, h2, cSup_add_right hC hB]
  abel

private lemma cInf_smul (hC : IsCone C) (hB : BinarySup C) {a : ℝ} (ha : 0 ≤ a) (x y : V) :
    cInf hB (a • x) (a • y) = a • cInf hB x y := by
  unfold cInf
  rw [← smul_neg, ← smul_neg, cSup_smul hC hB ha, smul_neg]

private lemma cSup_add_cInf (hC : IsCone C) (hB : BinarySup C) (x y : V) :
    cSup hB x y + cInf hB x y = x + y := by
  have h := cSup_add_right hC hB (-x) (-y) (x + y)
  have hx : -x + (x + y) = y := by abel
  have hy : -y + (x + y) = x := by abel
  rw [hx, hy, cSup_comm hC hB y x] at h
  unfold cInf
  have h' : cSup hB x y - cSup hB (-x) (-y) = x + y := by
    rw [h]
    abel
  simpa [sub_eq_add_neg] using h'

/-- Disjoint additivity: for `a, b, c ≥ 0`, `(a + b) ⊓ c ≤ (a ⊓ c) + (b ⊓ c)`. -/
private lemma cInf_add_le (hC : IsCone C) (hB : BinarySup C) {a b c : V}
    (ha : ConeLE C 0 a) (hb : ConeLE C 0 b) (hc : ConeLE C 0 c) :
    ConeLE C (cInf hB (a + b) c) (cInf hB a c + cInf hB b c) := by
  set u := cInf hB (a + b) c
  have hu1 : ConeLE C u (a + b) := cInf_le_left hB (a + b) c
  have hu2 : ConeLE C u c := cInf_le_right hB (a + b) c
  have hu3 : ConeLE C u (c + b) := by
    have hcb : ConeLE C c (c + b) := by simpa [ConeLE] using (coneLE_zero_iff b).mp hb
    exact coneLE_trans hC hu2 hcb
  have hu_le : ConeLE C u (cInf hB a c + b) := by
    rw [← cInf_add_right hC hB a c b]
    exact le_cInf hB hu1 hu3
  have hdiff_b : ConeLE C (u - cInf hB a c) b := by
    have heq : b - (u - cInf hB a c) = (cInf hB a c + b) - u := by abel
    simpa [ConeLE, heq] using hu_le
  have hac0 : ConeLE C 0 (cInf hB a c) := le_cInf hB ha hc
  have hdiff_c : ConeLE C (u - cInf hB a c) c := by
    have heq : c - (u - cInf hB a c) = (c - u) + (cInf hB a c - 0) := by abel
    rw [ConeLE, heq]
    exact hC.2.2.2.2 _ hu2 _ hac0
  have hdiff : ConeLE C (u - cInf hB a c) (cInf hB b c) := le_cInf hB hdiff_b hdiff_c
  have heq : (cInf hB a c + cInf hB b c) - u = cInf hB b c - (u - cInf hB a c) := by abel
  simpa [ConeLE, heq] using hdiff

private lemma cInf_add_eq_zero (hC : IsCone C) (hB : BinarySup C) {a b c : V}
    (ha : ConeLE C 0 a) (hb : ConeLE C 0 b) (hc : ConeLE C 0 c)
    (hac : cInf hB a c = 0) (hbc : cInf hB b c = 0) :
    cInf hB (a + b) c = 0 := by
  apply coneLE_antisymm hC
  · have h := cInf_add_le hC hB ha hb hc
    simpa [hac, hbc] using h
  · exact le_cInf hB (by simpa using coneLE_add hC ha hb) hc

private lemma cInf_smul_eq_zero (hC : IsCone C) (hB : BinarySup C) {a b : V}
    (ha : ConeLE C 0 a) (hb : ConeLE C 0 b) (hab : cInf hB a b = 0) {t : ℝ} (ht : 0 ≤ t) :
    cInf hB (t • a) b = 0 := by
  set k : ℝ := t + 1
  have hk : 0 ≤ k := by linarith
  apply coneLE_antisymm hC
  · have hta : ConeLE C (t • a) (k • a) := coneLE_smul_le_smul hC ha (by linarith)
    have hkb : ConeLE C b (k • b) := by
      have := coneLE_smul_le_smul hC hb (a := (1 : ℝ)) (b := k) (by linarith)
      simpa using this
    have h1 := cInf_mono hC hB hta hkb
    rw [cInf_smul hC hB hk, hab, smul_zero] at h1
    exact h1
  · exact le_cInf hB (by simpa using coneLE_smul hC ht ha) hb

private noncomputable def posPart (hB : BinarySup C) (x : V) : V := cSup hB x 0
private noncomputable def negPart (hB : BinarySup C) (x : V) : V := cSup hB (-x) 0
private noncomputable def absV (hB : BinarySup C) (x : V) : V := cSup hB x (-x)

omit [NormedSpace ℝ V] in
private lemma zero_le_posPart (hB : BinarySup C) (x : V) : ConeLE C 0 (posPart hB x) :=
  le_cSup_right hB x 0

omit [NormedSpace ℝ V] in
private lemma zero_le_negPart (hB : BinarySup C) (x : V) : ConeLE C 0 (negPart hB x) :=
  le_cSup_right hB (-x) 0

private lemma eq_posPart_sub_negPart (hC : IsCone C) (hB : BinarySup C) (x : V) :
    x = posPart hB x - negPart hB x := by
  have h := cSup_add_cInf hC hB x 0
  simp only [add_zero] at h
  unfold posPart negPart
  unfold cInf at h
  rw [neg_zero] at h
  calc x = cSup hB x 0 + -cSup hB (-x) 0 := h.symm
    _ = cSup hB x 0 - cSup hB (-x) 0 := by abel

private lemma posPart_inf_negPart (hC : IsCone C) (hB : BinarySup C) (x : V) :
    cInf hB (posPart hB x) (negPart hB x) = 0 := by
  have hx := eq_posPart_sub_negPart hC hB x
  have hneg : negPart hB x = -x + posPart hB x :=
    calc negPart hB x = -(posPart hB x - negPart hB x) + posPart hB x := by abel
      _ = -x + posPart hB x := by rw [← hx]
  have hpos : posPart hB x = 0 + posPart hB x := (zero_add _).symm
  calc cInf hB (posPart hB x) (negPart hB x)
      = cInf hB (0 + posPart hB x) (-x + posPart hB x) := by rw [← hpos, ← hneg]
    _ = cInf hB 0 (-x) + posPart hB x := cInf_add_right hC hB 0 (-x) (posPart hB x)
    _ = -cSup hB (-0) (- -x) + posPart hB x := rfl
    _ = -cSup hB x 0 + posPart hB x := by rw [neg_zero, neg_neg, cSup_comm hC hB 0 x]
    _ = 0 := by unfold posPart; abel

omit [NormedSpace ℝ V] in
private lemma le_absV (hB : BinarySup C) (x : V) : ConeLE C x (absV hB x) :=
  le_cSup_left hB x (-x)

omit [NormedSpace ℝ V] in
private lemma neg_le_absV (hB : BinarySup C) (x : V) : ConeLE C (-x) (absV hB x) :=
  le_cSup_right hB x (-x)

private lemma zero_le_absV (hC : IsCone C) (hB : BinarySup C) (x : V) : ConeLE C 0 (absV hB x) := by
  have h2 := coneLE_add hC (le_absV hB x) (neg_le_absV hB x)
  have h0 : x + -x = 0 := add_neg_cancel x
  have ha : absV hB x + absV hB x = (2 : ℝ) • absV hB x := (two_smul ℝ _).symm
  rw [h0, ha] at h2
  have hhalf := coneLE_smul hC (by norm_num : (0 : ℝ) ≤ 1 / 2) h2
  simpa [smul_smul] using hhalf

private lemma absV_eq_self (hC : IsCone C) (hB : BinarySup C) {x : V} (hx : ConeLE C 0 x) :
    absV hB x = x := by
  have hnx : ConeLE C (-x) x := by
    have h2 := coneLE_add hC hx hx
    simpa [ConeLE] using h2
  exact cSup_eq_left hC hB hnx

private lemma absV_zero (hC : IsCone C) (hB : BinarySup C) : absV hB 0 = 0 :=
  absV_eq_self hC hB (coneLE_refl hC 0)

private lemma absV_add_le (hC : IsCone C) (hB : BinarySup C) (x y : V) :
    ConeLE C (absV hB (x + y)) (absV hB x + absV hB y) := by
  apply cSup_le hB
  · exact coneLE_add hC (le_absV hB x) (le_absV hB y)
  · rw [neg_add]
    exact coneLE_add hC (neg_le_absV hB x) (neg_le_absV hB y)

private lemma absV_smul (hC : IsCone C) (hB : BinarySup C) (a : ℝ) (x : V) :
    absV hB (a • x) = |a| • absV hB x := by
  unfold absV
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha, ← smul_neg, cSup_smul hC hB ha]
  · push Not at ha
    rw [abs_of_neg ha]
    have h1 : a • x = (-a) • (-x) := by simp
    have h2 : -(a • x) = (-a) • x := by simp
    calc cSup hB (a • x) (-(a • x))
        = cSup hB ((-a) • (-x)) ((-a) • x) := congrArg₂ (cSup hB) h1 h2
      _ = cSup hB ((-a) • x) ((-a) • (-x)) := cSup_comm hC hB _ _
      _ = (-a) • cSup hB x (-x) := cSup_smul hC hB (neg_pos.mpr ha).le x (-x)

private lemma absV_cSup_le (hC : IsCone C) (hB : BinarySup C) (x y : V) :
    ConeLE C (absV hB (cSup hB x y)) (absV hB x + absV hB y) := by
  have hx0 := zero_le_absV hC hB x
  have hy0 := zero_le_absV hC hB y
  apply cSup_le hB
  · apply cSup_le hB
    · have h : ConeLE C (absV hB x) (absV hB x + absV hB y) := by
        simpa [ConeLE] using (coneLE_zero_iff _).mp hy0
      exact coneLE_trans hC (le_absV hB x) h
    · have h : ConeLE C (absV hB y) (absV hB x + absV hB y) := by
        have heq : (absV hB x + absV hB y) - absV hB y = absV hB x := by abel
        simpa [ConeLE, heq] using (coneLE_zero_iff _).mp hx0
      exact coneLE_trans hC (le_absV hB y) h
  · have hneg : ConeLE C (-cSup hB x y) (-x) :=
      (coneLE_neg_iff _ _).mpr (le_cSup_left hB x y)
    have h : ConeLE C (absV hB x) (absV hB x + absV hB y) := by
      simpa [ConeLE] using (coneLE_zero_iff _).mp hy0
    exact coneLE_trans hC hneg (coneLE_trans hC (neg_le_absV hB x) h)

/-- A Riesz subspace of `V`: a real submodule closed under binary suprema. -/
private def IsRieszSub (hB : BinarySup C) (W : Submodule ℝ V) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, cSup hB x y ∈ W

private lemma posPart_mem_of_riesz {hB : BinarySup C} {W : Submodule ℝ V}
    (hW : IsRieszSub hB W) {x : V} (hx : x ∈ W) : posPart hB x ∈ W :=
  hW x hx 0 W.zero_mem

private lemma negPart_mem_of_riesz {hB : BinarySup C} {W : Submodule ℝ V}
    (hW : IsRieszSub hB W) {x : V} (hx : x ∈ W) : negPart hB x ∈ W :=
  hW (-x) (W.neg_mem hx) 0 W.zero_mem

private lemma cInf_mem_of_riesz {hB : BinarySup C} {W : Submodule ℝ V}
    (hW : IsRieszSub hB W) {x y : V} (hx : x ∈ W) (hy : y ∈ W) : cInf hB x y ∈ W :=
  W.neg_mem (hW (-x) (W.neg_mem hx) (-y) (W.neg_mem hy))

/-- Disjoint complement of `a ≥ 0` inside a Riesz subspace `W`. -/
private noncomputable def disjComp (hC : IsCone C) (hB : BinarySup C)
    (W : Submodule ℝ V) (a : V) (ha : ConeLE C 0 a) : Submodule ℝ V where
  carrier := {v : V | v ∈ W ∧ cInf hB (absV hB v) a = 0}
  zero_mem' := by
    refine ⟨W.zero_mem, ?_⟩
    rw [absV_zero hC hB]
    exact coneLE_antisymm hC (cInf_le_left hB 0 a) (le_cInf hB (coneLE_refl hC 0) ha)
  add_mem' := by
    rintro x y ⟨hxW, hxa⟩ ⟨hyW, hya⟩
    refine ⟨W.add_mem hxW hyW, ?_⟩
    apply coneLE_antisymm hC
    · have h1 := cInf_mono hC hB (absV_add_le hC hB x y) (coneLE_refl hC a)
      have h2 := cInf_add_eq_zero hC hB (zero_le_absV hC hB x) (zero_le_absV hC hB y) ha hxa hya
      simpa [h2] using h1
    · exact le_cInf hB (zero_le_absV hC hB (x + y)) ha
  smul_mem' := by
    rintro c x ⟨hxW, hxa⟩
    refine ⟨W.smul_mem c hxW, ?_⟩
    rw [absV_smul hC hB c x]
    exact cInf_smul_eq_zero hC hB (zero_le_absV hC hB x) ha hxa (abs_nonneg c)

private lemma disjComp_le (hC : IsCone C) (hB : BinarySup C)
    (W : Submodule ℝ V) (a : V) (ha : ConeLE C 0 a) :
    disjComp hC hB W a ha ≤ W :=
  fun _ hv => hv.1

private lemma finiteDimensional_span_singleton_aux (x : V) :
    FiniteDimensional ℝ (Submodule.span ℝ ({x} : Set V)) := by
  let f : ℝ →ₗ[ℝ] Submodule.span ℝ ({x} : Set V) :=
    { toFun := fun t => ⟨t • x, Submodule.smul_mem _ t (Submodule.subset_span rfl)⟩
      map_add' := fun a b => Subtype.ext (add_smul a b x)
      map_smul' := fun a b => Subtype.ext (smul_assoc a b x) }
  refine Module.Finite.of_surjective f (fun ⟨v, hv⟩ => ?_)
  rw [Submodule.mem_span_singleton] at hv
  obtain ⟨t, rfl⟩ := hv
  exact ⟨t, rfl⟩

private lemma disjComp_isRiesz (hC : IsCone C) (hB : BinarySup C)
    {W : Submodule ℝ V} (hW : IsRieszSub hB W) (a : V) (ha : ConeLE C 0 a) :
    IsRieszSub hB (disjComp hC hB W a ha) := by
  rintro x ⟨hxW, hxa⟩ y ⟨hyW, hya⟩
  refine ⟨hW x hxW y hyW, ?_⟩
  apply coneLE_antisymm hC
  · have h1 := cInf_mono hC hB (absV_cSup_le hC hB x y) (coneLE_refl hC a)
    have h2 := cInf_add_eq_zero hC hB (zero_le_absV hC hB x) (zero_le_absV hC hB y) ha hxa hya
    simpa [h2] using h1
  · exact le_cInf hB (zero_le_absV hC hB (cSup hB x y)) ha

/-- Principal ideal generated by `a ≥ 0` inside a Riesz subspace `A`. -/
private noncomputable def prinIdeal (hC : IsCone C) (hB : BinarySup C)
    (A : Submodule ℝ V) (a : V) (_ha : ConeLE C 0 a) : Submodule ℝ V where
  carrier := {v : V | v ∈ A ∧ ∃ M : ℝ, 0 ≤ M ∧ ConeLE C (absV hB v) (M • a)}
  zero_mem' := ⟨A.zero_mem, 0, le_rfl, by simp [absV_zero hC hB, coneLE_refl hC]⟩
  add_mem' := by
    rintro x y ⟨hxA, Mx, hMx, hxle⟩ ⟨hyA, My, hMy, hyle⟩
    refine ⟨A.add_mem hxA hyA, Mx + My, add_nonneg hMx hMy, ?_⟩
    rw [add_smul]
    exact coneLE_trans hC (absV_add_le hC hB x y) (coneLE_add hC hxle hyle)
  smul_mem' := by
    rintro c x ⟨hxA, M, hM, hxle⟩
    refine ⟨A.smul_mem c hxA, |c| * M, mul_nonneg (abs_nonneg c) hM, ?_⟩
    rw [absV_smul hC hB c x, mul_smul]
    exact coneLE_smul hC (abs_nonneg c) hxle

private lemma prinIdeal_le (hC : IsCone C) (hB : BinarySup C)
    (A : Submodule ℝ V) (a : V) (ha : ConeLE C 0 a) :
    prinIdeal hC hB A a ha ≤ A :=
  fun _ hv => hv.1

private lemma prinIdeal_isRiesz (hC : IsCone C) (hB : BinarySup C)
    {A : Submodule ℝ V} (hA : IsRieszSub hB A) (a : V) (ha : ConeLE C 0 a) :
    IsRieszSub hB (prinIdeal hC hB A a ha) := by
  rintro x ⟨hxA, Mx, hMx, hxle⟩ y ⟨hyA, My, hMy, hyle⟩
  refine ⟨hA x hxA y hyA, Mx + My, add_nonneg hMx hMy, ?_⟩
  rw [add_smul]
  exact coneLE_trans hC (absV_cSup_le hC hB x y) (coneLE_add hC hxle hyle)

/-- Any Riesz subspace with two non-collinear elements contains two nonzero disjoint positive elements. -/
private lemma exists_disjoint_pos_of_not_collinear (hC : IsCone C) (hB : BinarySup C)
    {W : Submodule ℝ V} (hW : IsRieszSub hB W)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (hx0 : x ≠ 0) (hnc : ∀ t : ℝ, y ≠ t • x) :
    ∃ y₁ y₂ : V, y₁ ∈ W ∧ y₂ ∈ W ∧ ConeLE C 0 y₁ ∧ ConeLE C 0 y₂ ∧
      y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ cInf hB y₁ y₂ = 0 := by
  -- First extract two positive elements u, v ∈ W with u ≠ 0 and v not a scalar multiple of u.
  have hpos_pair : ∃ u v : V, u ∈ W ∧ v ∈ W ∧ ConeLE C 0 u ∧ ConeLE C 0 v ∧
      u ≠ 0 ∧ ∀ t : ℝ, v ≠ t • u := by
    have hx_split := eq_posPart_sub_negPart hC hB x
    have hy_split := eq_posPart_sub_negPart hC hB y
    have hpxW := posPart_mem_of_riesz hW hx
    have hnxW := negPart_mem_of_riesz hW hx
    have hpyW := posPart_mem_of_riesz hW hy
    have hnyW := negPart_mem_of_riesz hW hy
    -- Pick a nonzero positive part of x.
    have hu_ex : ∃ u : V, u ∈ W ∧ ConeLE C 0 u ∧ u ≠ 0 ∧
        (u = posPart hB x ∨ u = negPart hB x) := by
      by_cases h : posPart hB x = 0
      · refine ⟨negPart hB x, hnxW, zero_le_negPart hB x, ?_, Or.inr rfl⟩
        intro h2
        apply hx0
        rw [hx_split, h, h2, sub_self]
      · exact ⟨posPart hB x, hpxW, zero_le_posPart hB x, h, Or.inl rfl⟩
    obtain ⟨u, huW, hu0le, hu0, _⟩ := hu_ex
    by_contra hno
    push Not at hno
    obtain ⟨a₁, ha₁⟩ := hno u (posPart hB x) huW hpxW hu0le (zero_le_posPart hB x) hu0
    obtain ⟨a₂, ha₂⟩ := hno u (negPart hB x) huW hnxW hu0le (zero_le_negPart hB x) hu0
    obtain ⟨b₁, hb₁⟩ := hno u (posPart hB y) huW hpyW hu0le (zero_le_posPart hB y) hu0
    obtain ⟨b₂, hb₂⟩ := hno u (negPart hB y) huW hnyW hu0le (zero_le_negPart hB y) hu0
    have hx_eq : x = (a₁ - a₂) • u := by rw [hx_split, ha₁, ha₂, sub_smul]
    have hy_eq : y = (b₁ - b₂) • u := by rw [hy_split, hb₁, hb₂, sub_smul]
    have ha_ne : a₁ - a₂ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hx_eq
      exact hx0 hx_eq
    apply hnc ((b₁ - b₂) / (a₁ - a₂))
    rw [hx_eq, smul_smul, div_mul_cancel₀ _ ha_ne, hy_eq]
  obtain ⟨u, v, huW, hvW, hu0le, hv0le, hu0, huv_nc⟩ := hpos_pair
  set p := u + v
  have hpW : p ∈ W := W.add_mem huW hvW
  have hp0le : ConeLE C 0 p := by simpa using coneLE_add hC hu0le hv0le
  have hp0 : p ≠ 0 := by
    intro h0
    have hle : ConeLE C u 0 := by
      have : 0 - u = v - p := by simp [p]
      rw [ConeLE, this, h0, sub_zero]
      exact (coneLE_zero_iff v).mp hv0le
    exact hu0 (coneLE_antisymm hC hle hu0le)
  have hvp_le : ConeLE C v p := by
    have : p - v = u := by simp [p]
    rw [ConeLE, this]
    exact (coneLE_zero_iff u).mp hu0le
  have hvp_nc : ∀ t : ℝ, v ≠ t • p := by
    intro t ht
    by_cases ht1 : t = 1
    · rw [ht1, one_smul] at ht
      have : u = 0 := by
        have h' : u + v = v := ht.symm
        simpa using congrArg (· - v) h'
      exact hu0 this
    · have h1 : (1 - t) • v = t • u := by
        have h' : v = t • u + t • v := by simpa [p, smul_add] using ht
        calc (1 - t) • v = v - t • v := by rw [sub_smul, one_smul]
          _ = (t • u + t • v) - t • v := by rw [← h']
          _ = t • u := by abel
      apply huv_nc (t / (1 - t))
      have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
      calc v = (1 - t)⁻¹ • ((1 - t) • v) := (inv_smul_smul₀ hne v).symm
        _ = (1 - t)⁻¹ • (t • u) := by rw [h1]
        _ = (t / (1 - t)) • u := by rw [smul_smul, div_eq_inv_mul]
  -- Let t₀ = sSup {t | t • p ≤ v}.
  set S : Set ℝ := {t : ℝ | ConeLE C (t • p) v}
  have hS_ne : S.Nonempty := ⟨0, show ConeLE C ((0 : ℝ) • p) v by simpa using hv0le⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1, fun t ht => ?_⟩
    have htp : ConeLE C (t • p) ((1 : ℝ) • p) := by
      simpa using coneLE_trans hC ht hvp_le
    exact coneLE_smul_mono_cancel hC hp0le hp0 htp
  set t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := by
    have hcont : Continuous (fun t : ℝ => v - t • p) :=
      continuous_const.sub (continuous_id.smul continuous_const)
    have hclosed : IsClosed S := hC.1.preimage hcont
    exact hclosed.csSup_mem hS_ne hS_bdd
  set w := v - t₀ • p
  have hwW : w ∈ W := W.sub_mem hvW (W.smul_mem t₀ hpW)
  have hw0le : ConeLE C 0 w := (coneLE_zero_iff w).mpr ht₀_mem
  have hw0 : w ≠ 0 := fun h => hvp_nc t₀ (sub_eq_zero.mp h)
  -- There exists ε > 0 with ¬(w ≤ ε • p).
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ¬ConeLE C w (ε • p) := by
    by_contra hall
    push Not at hall
    have hw_le0 : ConeLE C w 0 := coneLE_archimedean hC hall
    exact hw0 (coneLE_antisymm hC hw_le0 hw0le)
  obtain ⟨ε, hεpos, hnot_w_le⟩ := hε_ex
  have hnot_εp_le : ¬ConeLE C (ε • p) w := by
    intro hle
    have hmem : t₀ + ε ∈ S := by
      show v - (t₀ + ε) • p ∈ C
      have heq : v - (t₀ + ε) • p = w - ε • p := by simp [w, add_smul]; abel
      rw [heq]
      exact hle
    have hle_sup : t₀ + ε ≤ t₀ := le_csSup hS_bdd hmem
    linarith
  set d := w - ε • p
  have hdW : d ∈ W := W.sub_mem hwW (W.smul_mem ε hpW)
  refine ⟨posPart hB d, negPart hB d, posPart_mem_of_riesz hW hdW, negPart_mem_of_riesz hW hdW,
    zero_le_posPart hB d, zero_le_negPart hB d, ?_, ?_, posPart_inf_negPart hC hB d⟩
  · intro hpz
    apply hnot_w_le
    have hd_le0 : ConeLE C d 0 := by
      rw [← hpz]
      exact le_cSup_left hB d 0
    have heq : ε • p - w = 0 - d := by simp [d]
    simpa [ConeLE, heq] using hd_le0
  · intro hnz
    apply hnot_εp_le
    have hnd_le0 : ConeLE C (-d) 0 := by
      rw [← hnz]
      exact le_cSup_left hB (-d) 0
    have heq : w - ε • p = 0 - -d := by simp [d]
    simpa [ConeLE, heq] using hnd_le0

/-- Every infinite-dimensional Riesz subspace contains a nonzero positive element whose disjoint
complement inside it is still infinite-dimensional. -/
private lemma exists_splitting_pos (hC : IsCone C) (hB : BinarySup C)
    {W : Submodule ℝ V} (hW : IsRieszSub hB W) (hinf : ¬FiniteDimensional ℝ W) :
    ∃ (a : V) (ha : ConeLE C 0 a), a ∈ W ∧ a ≠ 0 ∧
      ¬FiniteDimensional ℝ (disjComp hC hB W a ha) := by
  -- Extract two non-collinear elements of W.
  have h2 : ∃ x y : V, x ∈ W ∧ y ∈ W ∧ x ≠ 0 ∧ ∀ t : ℝ, y ≠ t • x := by
    have hne : ∃ x : V, x ∈ W ∧ x ≠ 0 := by
      by_contra h0
      push Not at h0
      have hbot : W = ⊥ := by
        ext v
        exact ⟨fun hv => by simp [h0 v hv], fun hv => by simp at hv; rw [hv]; exact W.zero_mem⟩
      rw [hbot] at hinf
      exact hinf inferInstance
    obtain ⟨x, hxW, hx0⟩ := hne
    by_contra hcol
    push Not at hcol
    have hle : W ≤ Submodule.span ℝ {x} := by
      intro y hyW
      obtain ⟨t, rfl⟩ := hcol x y hxW hyW hx0
      exact Submodule.smul_mem _ t (Submodule.subset_span rfl)
    have : FiniteDimensional ℝ (Submodule.span ℝ ({x} : Set V)) :=
      finiteDimensional_span_singleton_aux x
    have : FiniteDimensional ℝ W :=
      Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
    exact hinf inferInstance
  obtain ⟨x, y, hxW, hyW, hx0, hnc⟩ := h2
  obtain ⟨y₁, y₂, hy₁W, hy₂W, hy₁0le, hy₂0le, hy₁0, hy₂0, hinf12⟩ :=
    exists_disjoint_pos_of_not_collinear hC hB hW hxW hyW hx0 hnc
  by_cases hD1 : FiniteDimensional ℝ (disjComp hC hB W y₁ hy₁0le)
  · -- Case 2: A = disjComp W y₁ is finite-dimensional and contains y₂ ≠ 0.
    set A := disjComp hC hB W y₁ hy₁0le
    have hA_riesz : IsRieszSub hB A := disjComp_isRiesz hC hB hW y₁ hy₁0le
    have hy₂A : y₂ ∈ A := ⟨hy₂W, by rw [absV_eq_self hC hB hy₂0le, cInf_comm hC hB, hinf12]⟩
    classical
    -- Minimize finrank of prinIdeal A a over nonzero positive a ∈ A.
    have hex_dim : ∃ d : ℕ, ∃ (a : V) (ha : ConeLE C 0 a), a ∈ A ∧ a ≠ 0 ∧
        Module.finrank ℝ (prinIdeal hC hB A a ha) = d :=
      ⟨Module.finrank ℝ (prinIdeal hC hB A y₂ hy₂0le), y₂, hy₂0le, hy₂A, hy₂0, rfl⟩
    let d₀ := Nat.find hex_dim
    obtain ⟨a, ha0le, haA, ha0, ha_dim⟩ := Nat.find_spec hex_dim
    have haW : a ∈ W := haA.1
    -- Show a is an atom of W: any b ∈ W with 0 ≤ b ≤ a is a scalar multiple of a.
    have hatom : ∀ b : V, b ∈ W → ConeLE C 0 b → ConeLE C b a → ∃ t : ℝ, b = t • a := by
      intro b hbW hb0le hba
      have hbA : b ∈ A := by
        refine ⟨hbW, ?_⟩
        rw [absV_eq_self hC hB hb0le]
        apply coneLE_antisymm hC
        · have h1 := cInf_mono hC hB hba (coneLE_refl hC y₁)
          rw [← absV_eq_self hC hB ha0le] at h1
          simpa [haA.2] using h1
        · exact le_cInf hB hb0le hy₁0le
      have haI : a ∈ prinIdeal hC hB A a ha0le :=
        ⟨haA, 1, zero_le_one, by rw [absV_eq_self hC hB ha0le, one_smul]; exact coneLE_refl hC a⟩
      have hbI : b ∈ prinIdeal hC hB A a ha0le :=
        ⟨hbA, 1, zero_le_one, by rw [absV_eq_self hC hB hb0le, one_smul]; exact hba⟩
      by_contra hnb
      push Not at hnb
      set I := prinIdeal hC hB A a ha0le
      have hI_riesz : IsRieszSub hB I := prinIdeal_isRiesz hC hB hA_riesz a ha0le
      obtain ⟨z₁, z₂, hz₁I, hz₂I, hz₁0le, hz₂0le, hz₁0, hz₂0, hz12⟩ :=
        exists_disjoint_pos_of_not_collinear hC hB hI_riesz haI hbI ha0 hnb
      set I₁ := prinIdeal hC hB A z₁ hz₁0le
      have hI₁_le : I₁ ≤ I := by
        rintro v ⟨hvA, K, hK, hvle⟩
        obtain ⟨_, M, hM, hz₁le⟩ := hz₁I
        rw [absV_eq_self hC hB hz₁0le] at hz₁le
        refine ⟨hvA, K * M, mul_nonneg hK hM, ?_⟩
        rw [mul_smul]
        exact coneLE_trans hC hvle (coneLE_smul hC hK hz₁le)
      have hz₂_not_in : z₂ ∉ I₁ := by
        rintro ⟨_, K, hK, hle⟩
        rw [absV_eq_self hC hB hz₂0le] at hle
        have hzero : cInf hB z₂ (K • z₁) = 0 := by
          rw [cInf_comm hC hB]
          exact cInf_smul_eq_zero hC hB hz₁0le hz₂0le hz12 hK
        have hz₂_le0 : ConeLE C z₂ 0 := by
          rw [← hzero]
          exact le_cInf hB (coneLE_refl hC z₂) hle
        exact hz₂0 (coneLE_antisymm hC hz₂_le0 hz₂0le)
      have hI₁_lt : I₁ < I := lt_of_le_of_ne hI₁_le (fun heq => hz₂_not_in (heq.symm ▸ hz₂I))
      have : FiniteDimensional ℝ I :=
        Module.Finite.of_injective (Submodule.inclusion (prinIdeal_le hC hB A a ha0le))
          (Submodule.inclusion_injective _)
      have hlt_dim : Module.finrank ℝ I₁ < Module.finrank ℝ I := by
        -- Compare as submodules of I via comap I.subtype.
        have hsub_ne : I₁.comap I.subtype ≠ ⊤ := by
          intro htop
          have hmem : (⟨z₂, hz₂I⟩ : I) ∈ I₁.comap I.subtype := by rw [htop]; trivial
          exact hz₂_not_in hmem
        have h1 : Module.finrank ℝ (I₁.comap I.subtype) < Module.finrank ℝ I :=
          Submodule.finrank_lt hsub_ne
        let f : (I₁.comap I.subtype) →ₗ[ℝ] I₁ :=
          { toFun := fun v => ⟨v.1.1, v.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have heq_rank : Module.finrank ℝ (I₁.comap I.subtype) = Module.finrank ℝ I₁ := by
          refine LinearEquiv.finrank_eq
            (LinearEquiv.ofBijective f
              ⟨fun u v h => by
                apply Subtype.ext; apply Subtype.ext
                exact congrArg (fun x : I₁ => (x : V)) h,
               fun v => ⟨⟨⟨v.1, hI₁_le v.2⟩, v.2⟩, rfl⟩⟩)
        omega
      have hmin := Nat.find_min hex_dim (m := Module.finrank ℝ I₁) (by rw [← ha_dim]; exact hlt_dim)
      exact hmin ⟨z₁, hz₁0le, hz₁I.1, hz₁0, rfl⟩
    -- Now show W ≤ span {a} ⊔ disjComp W a, hence disjComp W a is infinite-dimensional.
    refine ⟨a, ha0le, haW, ha0, ?_⟩
    intro hDa_fin
    have hpos_decomp : ∀ v : V, v ∈ W → ConeLE C 0 v →
        ∃ t : ℝ, v - t • a ∈ disjComp hC hB W a ha0le := by
      intro v hvW hv0le
      set S : Set ℝ := {t : ℝ | ConeLE C (t • a) v}
      have hS_ne : S.Nonempty := ⟨0, show ConeLE C ((0 : ℝ) • a) v by simpa using hv0le⟩
      have hS_bdd : BddAbove S := bddAbove_smul_le hC ha0le ha0 v
      set t₀ := sSup S
      have ht₀_mem : t₀ ∈ S := by
        have hcont : Continuous (fun t : ℝ => v - t • a) :=
          continuous_const.sub (continuous_id.smul continuous_const)
        exact (hC.1.preimage hcont).csSup_mem hS_ne hS_bdd
      set w := v - t₀ • a
      have hwW : w ∈ W := W.sub_mem hvW (W.smul_mem t₀ haW)
      have hw0le : ConeLE C 0 w := (coneLE_zero_iff w).mpr ht₀_mem
      have hwa_mem : cInf hB w a ∈ W := cInf_mem_of_riesz hW hwW haW
      have hwa_0le : ConeLE C 0 (cInf hB w a) := le_cInf hB hw0le ha0le
      have hwa_lea : ConeLE C (cInf hB w a) a := cInf_le_right hB w a
      obtain ⟨ε, hε⟩ := hatom (cInf hB w a) hwa_mem hwa_0le hwa_lea
      have hε_nonneg : 0 ≤ ε := by
        have h : ConeLE C ((0 : ℝ) • a) (ε • a) := by simpa [← hε] using hwa_0le
        exact coneLE_smul_mono_cancel hC ha0le ha0 h
      have hε_le0 : ε ≤ 0 := by
        have hε_lew : ConeLE C (ε • a) w := by rw [← hε]; exact cInf_le_left hB w a
        have hmem : t₀ + ε ∈ S := by
          show v - (t₀ + ε) • a ∈ C
          have heq : v - (t₀ + ε) • a = w - ε • a := by simp [w, add_smul]; abel
          rw [heq]; exact hε_lew
        have hle_sup := le_csSup hS_bdd hmem
        linarith
      have hε0 : ε = 0 := le_antisymm hε_le0 hε_nonneg
      refine ⟨t₀, hwW, ?_⟩
      rw [absV_eq_self hC hB hw0le, hε, hε0, zero_smul]
    have hW_le : W ≤ Submodule.span ℝ ({a} : Set V) ⊔ disjComp hC hB W a ha0le := by
      intro v hvW
      obtain ⟨t₁, ht₁⟩ := hpos_decomp (posPart hB v) (posPart_mem_of_riesz hW hvW) (zero_le_posPart hB v)
      obtain ⟨t₂, ht₂⟩ := hpos_decomp (negPart hB v) (negPart_mem_of_riesz hW hvW) (zero_le_negPart hB v)
      have hsub : v - (t₁ - t₂) • a ∈ disjComp hC hB W a ha0le := by
        have heq : v - (t₁ - t₂) • a = (posPart hB v - t₁ • a) - (negPart hB v - t₂ • a) := by
          conv_lhs => rw [eq_posPart_sub_negPart hC hB v]
          rw [sub_smul]
          abel
        rw [heq]
        exact (disjComp hC hB W a ha0le).sub_mem ht₁ ht₂
      have hv_eq : v = (t₁ - t₂) • a + (v - (t₁ - t₂) • a) := by abel
      rw [hv_eq]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ (t₁ - t₂) (Submodule.subset_span rfl)) hsub
    have : FiniteDimensional ℝ (Submodule.span ℝ ({a} : Set V)) :=
      finiteDimensional_span_singleton_aux a
    have : FiniteDimensional ℝ (disjComp hC hB W a ha0le) := hDa_fin
    have : FiniteDimensional ℝ ↥(Submodule.span ℝ ({a} : Set V) ⊔ disjComp hC hB W a ha0le) :=
      Submodule.finiteDimensional_sup _ _
    have : FiniteDimensional ℝ W :=
      Module.Finite.of_injective (Submodule.inclusion hW_le) (Submodule.inclusion_injective hW_le)
    exact hinf inferInstance
  · exact ⟨y₁, hy₁0le, hy₁W, hy₁0, hD1⟩

/-- Every infinite-dimensional Riesz subspace yields an infinite sequence of pairwise disjoint
nonzero positive elements. -/
private lemma exists_pairwise_disjoint_seq (hC : IsCone C) (hB : BinarySup C)
    (hinf : ¬FiniteDimensional ℝ V) :
    ∃ a : ℕ → V, (∀ n, ConeLE C 0 (a n)) ∧ (∀ n, a n ≠ 0) ∧
      (∀ i j, i ≠ j → cInf hB (a i) (a j) = 0) := by
  -- State structure for recursion: an infinite-dimensional Riesz subspace.
  let State := {W : Submodule ℝ V // IsRieszSub hB W ∧ ¬FiniteDimensional ℝ W}
  have htop_inf : ¬FiniteDimensional ℝ (⊤ : Submodule ℝ V) := by
    intro hfin
    exact hinf (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := V)))
  let init : State := ⟨⊤, fun _ _ _ _ => trivial, htop_inf⟩
  let step : State → State × V := fun s =>
    let hex := exists_splitting_pos hC hB s.2.1 s.2.2
    let a := Classical.choose hex
    let hspec := Classical.choose_spec hex
    let ha := Classical.choose hspec
    let hrest := Classical.choose_spec hspec
    (⟨disjComp hC hB s.1 a ha,
      disjComp_isRiesz hC hB s.2.1 a ha,
      hrest.2.2⟩, a)
  let states : ℕ → State := Nat.rec init (fun _ s => (step s).1)
  let a : ℕ → V := fun n => (step (states n)).2
  have ha_nonneg : ∀ n, ConeLE C 0 (a n) := fun n =>
    Classical.choose (Classical.choose_spec (exists_splitting_pos hC hB (states n).2.1 (states n).2.2))
  have ha_mem : ∀ n, a n ∈ (states n).1 := fun n =>
    (Classical.choose_spec (Classical.choose_spec (exists_splitting_pos hC hB (states n).2.1 (states n).2.2))).1
  have ha_ne : ∀ n, a n ≠ 0 := fun n =>
    (Classical.choose_spec (Classical.choose_spec (exists_splitting_pos hC hB (states n).2.1 (states n).2.2))).2.1
  have hstate_succ : ∀ n, (states (n + 1)).1 = disjComp hC hB (states n).1 (a n) (ha_nonneg n) :=
    fun _ => rfl
  have hstate_anti : ∀ i j, i ≤ j → (states j).1 ≤ (states i).1 := by
    intro i j hij
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih =>
      exact le_trans (by rw [hstate_succ m]; exact disjComp_le hC hB _ _ _) ih
  refine ⟨a, ha_nonneg, ha_ne, ?_⟩
  have hlt : ∀ i j, i < j → cInf hB (a i) (a j) = 0 := by
    intro i j hij
    have hj_mem : a j ∈ (states (i + 1)).1 := hstate_anti (i + 1) j hij (ha_mem j)
    rw [hstate_succ i] at hj_mem
    have hdisj := hj_mem.2
    rw [absV_eq_self hC hB (ha_nonneg j), cInf_comm hC hB] at hdisj
    exact hdisj
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · rw [cInf_comm hC hB]; exact hlt j i h

/-- Scaling a nonzero positive element against an interior order unit `e` with `closedBall e r ⊆ C`. -/
private lemma exists_normalized_pos (hC : IsCone C) {e : V} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall e r ⊆ C) {x : V} (hx : ConeLE C 0 x) (hx0 : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ConeLE C (t • x) e ∧ r ≤ ‖t • x‖ := by
  have hle_of_norm : ∀ y : V, ‖y‖ ≤ r → ConeLE C y e := by
    intro y hy
    have hmem : e - y ∈ Metric.closedBall e r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa using hy
    exact hball hmem
  set S : Set ℝ := {s : ℝ | 0 ≤ s ∧ ConeLE C x (s • e)}
  have hS_ne : S.Nonempty := by
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    refine ⟨‖x‖ / r, div_nonneg hxn.le hr.le, ?_⟩
    have hy : ‖(r / ‖x‖) • x‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hxn.le), div_mul_cancel₀ _ hxn.ne']
    have h1 := hle_of_norm _ hy
    have h2 := coneLE_smul hC (div_nonneg hxn.le hr.le) h1
    have hmul : (‖x‖ / r) * (r / ‖x‖) = 1 := by field_simp
    simpa [smul_smul, hmul] using h2
  have hS_bdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
  set μ := sInf S
  have hμ_mem : μ ∈ S := by
    have hcont : Continuous (fun s : ℝ => s • e - x) :=
      (continuous_id.smul continuous_const).sub continuous_const
    have hclosed : IsClosed S := isClosed_Ici.inter (hC.1.preimage hcont)
    exact hclosed.csInf_mem hS_ne hS_bdd
  have hμ_pos : 0 < μ := by
    rcases hμ_mem.1.eq_or_lt with h0 | hpos
    · exfalso
      have hle0 : ConeLE C x 0 := by simpa [← h0] using hμ_mem.2
      exact hx0 (coneLE_antisymm hC hle0 hx)
    · exact hpos
  refine ⟨μ⁻¹, inv_pos.mpr hμ_pos, ?_, ?_⟩
  · have h := coneLE_smul hC (inv_pos.mpr hμ_pos).le hμ_mem.2
    simpa [inv_smul_smul₀ hμ_pos.ne'] using h
  · by_contra hlt
    push Not at hlt
    set y := μ⁻¹ • x
    have hy0 : y ≠ 0 := smul_ne_zero (inv_ne_zero hμ_pos.ne') hx0
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    set lam := ‖y‖ / r
    have hlam_pos : 0 < lam := div_pos hyn hr
    have hlam_lt : lam < 1 := (div_lt_one hr).mpr hlt
    have hnorm : ‖lam⁻¹ • y‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hlam_pos).le]
      simp [lam, inv_div, div_mul_cancel₀ _ hyn.ne']
    have h1 := hle_of_norm _ hnorm
    have h2 := coneLE_smul hC hlam_pos.le h1
    rw [smul_inv_smul₀ hlam_pos.ne'] at h2
    have h3 := coneLE_smul hC hμ_pos.le h2
    have hμy : μ • y = x := smul_inv_smul₀ hμ_pos.ne' x
    rw [hμy, smul_smul] at h3
    have hmem : μ * lam ∈ S := ⟨mul_nonneg hμ_pos.le hlam_pos.le, h3⟩
    have hle := csInf_le hS_bdd hmem
    have hlt' : μ * lam < μ := mul_lt_of_lt_one_right hμ_pos hlam_lt
    linarith

/-- Sum of finitely many pairwise disjoint positive elements bounded by `e` is still bounded by `e`. -/
private lemma sum_disjoint_le (hC : IsCone C) (hB : BinarySup C) {b : ℕ → V} {e : V}
    (hb0 : ∀ n, ConeLE C 0 (b n))
    (hbe : ∀ n, ConeLE C (b n) e)
    (hdisj : ∀ i j, i ≠ j → cInf hB (b i) (b j) = 0)
    (he0 : ConeLE C 0 e) :
    ∀ N : ℕ, ConeLE C 0 (∑ i ∈ Finset.range N, b i) ∧
      ConeLE C (∑ i ∈ Finset.range N, b i) e := by
  have hsum_disj : ∀ (N k : ℕ), N ≤ k →
      ConeLE C 0 (∑ i ∈ Finset.range N, b i) ∧
      cInf hB (∑ i ∈ Finset.range N, b i) (b k) = 0 := by
    intro N k hNk
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      refine ⟨coneLE_refl hC 0, coneLE_antisymm hC (cInf_le_left hB 0 (b k))
        (le_cInf hB (coneLE_refl hC 0) (hb0 k))⟩
    | succ m ih =>
      obtain ⟨hm0, hmd⟩ := ih (Nat.le_of_succ_le hNk)
      rw [Finset.sum_range_succ]
      refine ⟨by simpa using coneLE_add hC hm0 (hb0 m), ?_⟩
      exact cInf_add_eq_zero hC hB hm0 (hb0 m) (hb0 k) hmd (hdisj m k (Nat.ne_of_lt hNk))
  intro N
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨coneLE_refl hC 0, he0⟩
  | succ m ih =>
    rw [Finset.sum_range_succ]
    obtain ⟨hm0, hmd⟩ := hsum_disj m m le_rfl
    refine ⟨by simpa using coneLE_add hC hm0 (hb0 m), ?_⟩
    have hsum_eq : (∑ i ∈ Finset.range m, b i) + b m =
        cSup hB (∑ i ∈ Finset.range m, b i) (b m) := by
      have h := cSup_add_cInf hC hB (∑ i ∈ Finset.range m, b i) (b m)
      rw [hmd, add_zero] at h
      exact h.symm
    rw [hsum_eq]
    exact cSup_le hB ih.2 (hbe m)

/-- The genuine mathematical theorem (using ONLY binary suprema, never `∅`). -/
private theorem not_regular_of_solid_binarySup
    (hinf : ¬FiniteDimensional ℝ V) (hC : IsCone C) (hS : Solid C) (hB : BinarySup C) :
    ¬Regular C := by
  intro hReg
  obtain ⟨e, he_int⟩ := hS
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp isOpen_interior e he_int
  set r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hball : Metric.closedBall e r ⊆ C := fun y hy =>
    interior_subset (hball₀ (lt_of_le_of_lt hy (half_lt_self hr₀)))
  have he0 : ConeLE C 0 e := (coneLE_zero_iff e).mpr (hball (Metric.mem_closedBall_self hr.le))
  obtain ⟨a, ha0, hane, hadisj⟩ := exists_pairwise_disjoint_seq hC hB hinf
  have hscale : ∀ n, ∃ t : ℝ, 0 < t ∧ ConeLE C (t • a n) e ∧ r ≤ ‖t • a n‖ :=
    fun n => exists_normalized_pos hC hr hball (ha0 n) (hane n)
  let t : ℕ → ℝ := fun n => Classical.choose (hscale n)
  have ht_pos : ∀ n, 0 < t n := fun n => (Classical.choose_spec (hscale n)).1
  have ht_le : ∀ n, ConeLE C (t n • a n) e := fun n => (Classical.choose_spec (hscale n)).2.1
  have ht_norm : ∀ n, r ≤ ‖t n • a n‖ := fun n => (Classical.choose_spec (hscale n)).2.2
  let b : ℕ → V := fun n => t n • a n
  have hb0 : ∀ n, ConeLE C 0 (b n) := fun n => by
    simpa using coneLE_smul hC (ht_pos n).le (ha0 n)
  have hbdisj : ∀ i j, i ≠ j → cInf hB (b i) (b j) = 0 := by
    intro i j hij
    have h1 := cInf_smul_eq_zero hC hB (ha0 i) (ha0 j) (hadisj i j hij) (ht_pos i).le
    rw [cInf_comm hC hB]
    exact cInf_smul_eq_zero hC hB (ha0 j) (hb0 i) (by rw [cInf_comm hC hB]; exact h1) (ht_pos j).le
  let s : ℕ → V := fun N => ∑ i ∈ Finset.range N, b i
  have hs_mono : ∀ N, ConeLE C (s N) (s (N + 1)) := by
    intro N
    show s (N + 1) - s N ∈ C
    have heq : s (N + 1) - s N = b N := by simp [s, Finset.sum_range_succ]
    rw [heq]
    exact (coneLE_zero_iff (b N)).mp (hb0 N)
  have hs_bdd : ∀ N, ConeLE C (s N) e := fun N =>
    (sum_disjoint_le hC hB hb0 ht_le hbdisj he0 N).2
  obtain ⟨L, hL⟩ := hReg s e hs_mono hs_bdd
  have hshift : Tendsto (fun N => s (N + 1)) atTop (nhds L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hdiff : Tendsto b atTop (nhds 0) := by
    have h := hshift.sub hL
    rw [sub_self] at h
    refine h.congr (fun N => ?_)
    simp [s, Finset.sum_range_succ]
  have hnorm0 : Tendsto (fun N => ‖b N‖) atTop (nhds 0) := by
    simpa using hdiff.norm
  have hle0 : r ≤ 0 := ge_of_tendsto hnorm0 (Eventually.of_forall ht_norm)
  linarith

end VectorLattice

end OMA.S_mo_125636_Proof

theorem OMA.solution : type_of% @OMA.S_mo_125636.main := by
  intro V _ _ _ hinf C hC hS hM
  classical
  have hB : OMA.S_mo_125636_Proof.BinarySup C := fun x y => by
    obtain ⟨u, hu⟩ := hM {x, y}
    exact ⟨u, by simpa using hu⟩
  exact OMA.S_mo_125636_Proof.not_regular_of_solid_binarySup hinf hC hS hB
