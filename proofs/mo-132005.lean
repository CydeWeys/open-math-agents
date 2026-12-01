import OMAStatements.S_mo_132005

namespace OMA.D_mo_132005

abbrev K : Type := FractionRing (Polynomial (ZMod 2))

lemma K_infinite : Infinite K := by
  have hpoly : Infinite (Polynomial (ZMod 2)) := by
    refine Infinite.of_injective (fun n : ℕ => (Polynomial.X : Polynomial (ZMod 2)) ^ n) ?_
    intro m n h
    have hd := congr_arg Polynomial.natDegree h
    simpa [Polynomial.natDegree_X_pow] using hd
  exact Infinite.of_injective (algebraMap (Polynomial (ZMod 2)) K)
    (IsFractionRing.injective (Polynomial (ZMod 2)) K)

lemma two_eq_zero_K : (2 : K) = 0 := by
  have h2p : (2 : Polynomial (ZMod 2)) = 0 := by
    change ((2 : ℕ) : Polynomial (ZMod 2)) = 0
    rw [← Polynomial.C_eq_natCast]
    have : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [this, Polynomial.C_0]
  calc
    (2 : K) = algebraMap (Polynomial (ZMod 2)) K 2 := by rw [map_ofNat]
    _ = algebraMap (Polynomial (ZMod 2)) K 0 := by rw [h2p]
    _ = 0 := map_zero _

structure S : Type where
  val : Finset (Fin 3) → K

lemma S.ext {f g : S} (h : ∀ W, f.val W = g.val W) : f = g := by
  cases f; cases g; congr 1; exact funext h

noncomputable instance : Zero S := ⟨⟨0⟩⟩
noncomputable instance : One S := ⟨⟨fun W => if W = ∅ then 1 else 0⟩⟩
noncomputable instance : Add S := ⟨fun f g => ⟨f.val + g.val⟩⟩
noncomputable instance : Neg S := ⟨fun f => ⟨-f.val⟩⟩
noncomputable instance : Sub S := ⟨fun f g => ⟨f.val - g.val⟩⟩
noncomputable instance : Mul S := ⟨fun f g => ⟨fun W => ∑ U ∈ W.powerset, f.val U * g.val (W \ U)⟩⟩
noncomputable instance : SMul K S := ⟨fun c f => ⟨fun W => c * f.val W⟩⟩

@[simp] lemma S.val_zero (W : Finset (Fin 3)) : (0 : S).val W = 0 := rfl
@[simp] lemma S.val_one (W : Finset (Fin 3)) : (1 : S).val W = if W = ∅ then 1 else 0 := rfl
@[simp] lemma S.val_add (f g : S) (W : Finset (Fin 3)) : (f + g).val W = f.val W + g.val W := rfl
@[simp] lemma S.val_neg (f : S) (W : Finset (Fin 3)) : (-f).val W = -f.val W := rfl
@[simp] lemma S.val_sub (f g : S) (W : Finset (Fin 3)) : (f - g).val W = f.val W - g.val W := rfl
@[simp] lemma S.val_mul (f g : S) (W : Finset (Fin 3)) :
    (f * g).val W = ∑ U ∈ W.powerset, f.val U * g.val (W \ U) := rfl
@[simp] lemma S.val_smul (c : K) (f : S) (W : Finset (Fin 3)) : (c • f).val W = c * f.val W := rfl

noncomputable instance : AddCommGroup S where
  add_assoc a b c := S.ext fun _ => add_assoc _ _ _
  zero_add a := S.ext fun _ => zero_add _
  add_zero a := S.ext fun _ => add_zero _
  add_comm a b := S.ext fun _ => add_comm _ _
  neg_add_cancel a := S.ext fun _ => neg_add_cancel _
  sub_eq_add_neg a b := S.ext fun _ => sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma S.mul_comm' (f g : S) : f * g = g * f := by
  apply S.ext; intro W
  simp only [S.val_mul]
  refine Finset.sum_bij (fun U _ => W \ U) ?_ ?_ ?_ ?_
  · intro U hU
    rw [Finset.mem_powerset] at hU ⊢
    exact Finset.sdiff_subset
  · intro U₁ hU₁ U₂ hU₂ heq
    rw [Finset.mem_powerset] at hU₁ hU₂
    have h1 := congr_arg (W \ ·) heq
    rw [Finset.sdiff_sdiff_eq_self hU₁, Finset.sdiff_sdiff_eq_self hU₂] at h1
    exact h1
  · intro V hV
    rw [Finset.mem_powerset] at hV
    exact ⟨W \ V, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self hV⟩
  · intro U hU
    rw [Finset.mem_powerset] at hU
    rw [Finset.sdiff_sdiff_eq_self hU, mul_comm]

lemma S.left_distrib' (f g h : S) : f * (g + h) = f * g + f * h := by
  apply S.ext; intro W
  simp only [S.val_mul, S.val_add, mul_add, Finset.sum_add_distrib]

lemma S.right_distrib' (f g h : S) : (f + g) * h = f * h + g * h := by
  rw [S.mul_comm', S.left_distrib', S.mul_comm' h f, S.mul_comm' h g]

lemma S.zero_mul' (f : S) : 0 * f = 0 := by
  apply S.ext; intro W; simp

lemma S.mul_zero' (f : S) : f * 0 = 0 := by
  apply S.ext; intro W; simp

lemma S.one_mul' (f : S) : 1 * f = f := by
  apply S.ext; intro W
  simp only [S.val_mul, S.val_one, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_powerset, Finset.empty_subset, ↓reduceIte, Finset.sdiff_empty]

lemma S.mul_one' (f : S) : f * 1 = f := by
  rw [S.mul_comm', S.one_mul']

noncomputable def e (U : Finset (Fin 3)) : S := ⟨fun W => if W = U then 1 else 0⟩

@[simp]
lemma e_val (U W : Finset (Fin 3)) : (e U).val W = if W = U then 1 else 0 := rfl

lemma S.eq_sum_e (f : S) : f = ∑ U : Finset (Fin 3), f.val U • e U := by
  have hsum : ∀ (s : Finset (Finset (Fin 3))) (g : Finset (Fin 3) → S) (W : Finset (Fin 3)),
      (∑ U ∈ s, g U).val W = ∑ U ∈ s, (g U).val W := by
    intro s g W
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, S.val_add, ih, Finset.sum_insert ha]
  apply S.ext; intro W
  rw [hsum]
  simp only [S.val_smul, e_val, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

lemma e_mul_e (U V : Finset (Fin 3)) : e U * e V = if Disjoint U V then e (U ∪ V) else 0 := by
  apply S.ext; intro W
  simp only [S.val_mul, e_val]
  by_cases hd : Disjoint U V
  · simp only [hd, ↓reduceIte, e_val]
    by_cases hW : W = U ∪ V
    · subst hW
      have heq : (∑ A ∈ (U ∪ V).powerset, (if A = U then (1 : K) else 0) *
          (if (U ∪ V) \ A = V then 1 else 0)) = 1 := by
        have h1 : ∀ A ∈ (U ∪ V).powerset,
            (if A = U then (1 : K) else 0) * (if (U ∪ V) \ A = V then 1 else 0) =
              if A = U then 1 else 0 := by
          intro A _
          by_cases hAU : A = U
          · subst hAU
            simp [Finset.union_sdiff_cancel_left hd]
          · simp [hAU]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
        rw [if_pos (Finset.mem_powerset.mpr Finset.subset_union_left)]
      simpa using heq
    · simp only [hW, ↓reduceIte]
      refine Finset.sum_eq_zero fun A hA => ?_
      rw [Finset.mem_powerset] at hA
      by_cases hAU : A = U
      · subst hAU
        have hne : W \ A ≠ V := by
          intro hWV
          apply hW
          rw [← hWV, Finset.union_sdiff_of_subset hA]
        simp [hne]
      · simp [hAU]
  · simp only [hd, ↓reduceIte, S.val_zero]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hAU : A = U
    · subst hAU
      have hne : W \ A ≠ V := by
        intro hWV
        apply hd
        rw [← hWV]
        exact Finset.disjoint_left.mpr fun x hx hxs => (Finset.mem_sdiff.mp hxs).2 hx
      simp [hne]
    · simp [hAU]

lemma S.mul_assoc' (f g h : S) : (f * g) * h = f * (g * h) := by
  have hsum_mul_left : ∀ (s : Finset (Finset (Fin 3))) (a : Finset (Fin 3) → S) (b : S),
      (∑ x ∈ s, a x) * b = ∑ x ∈ s, a x * b := by
    intro s a b
    classical
    induction s using Finset.induction_on with
    | empty => exact S.zero_mul' b
    | insert x s hx ih => rw [Finset.sum_insert hx, S.right_distrib', Finset.sum_insert hx, ih]
  have hsum_mul_right : ∀ (s : Finset (Finset (Fin 3))) (a : S) (b : Finset (Fin 3) → S),
      a * (∑ x ∈ s, b x) = ∑ x ∈ s, a * b x := by
    intro s a b
    classical
    induction s using Finset.induction_on with
    | empty => exact S.mul_zero' a
    | insert x s hx ih => rw [Finset.sum_insert hx, S.left_distrib', Finset.sum_insert hx, ih]
  have hsmul_mul : ∀ (c : K) (a b : S), (c • a) * b = c • (a * b) := by
    intro c a b; apply S.ext; intro W
    simp only [S.val_mul, S.val_smul, mul_assoc, Finset.mul_sum]
  have hmul_smul : ∀ (c : K) (a b : S), a * (c • b) = c • (a * b) := by
    intro c a b; rw [S.mul_comm', hsmul_mul, S.mul_comm']
  have hbasis : ∀ U V T : Finset (Fin 3), (e U * e V) * e T = e U * (e V * e T) := by
    intro U V T
    simp only [e_mul_e]
    by_cases h1 : Disjoint U V <;> by_cases h2 : Disjoint V T
    · simp only [h1, h2, ↓reduceIte, e_mul_e]
      by_cases h12 : Disjoint (U ∪ V) T
      · have h12' : Disjoint U (V ∪ T) := by
          rw [Finset.disjoint_union_left] at h12
          exact Finset.disjoint_union_right.mpr ⟨h1, h12.1⟩
        simp [h12, h12', Finset.union_assoc]
      · have h12' : ¬ Disjoint U (V ∪ T) := by
          intro hU
          rw [Finset.disjoint_union_right] at hU
          apply h12
          exact Finset.disjoint_union_left.mpr ⟨hU.2, h2⟩
        simp [h12, h12']
    · have h12 : ¬ Disjoint (U ∪ V) T := by
        intro hUV
        rw [Finset.disjoint_union_left] at hUV
        exact h2 hUV.2
      rw [if_pos h1, if_neg h2, S.mul_zero', e_mul_e, if_neg h12]
    · have h12' : ¬ Disjoint U (V ∪ T) := by
        intro hU
        rw [Finset.disjoint_union_right] at hU
        exact h1 hU.1
      rw [if_neg h1, if_pos h2, S.zero_mul', e_mul_e, if_neg h12']
    · rw [if_neg h1, if_neg h2, S.zero_mul', S.mul_zero']
  rw [S.eq_sum_e f, S.eq_sum_e g, S.eq_sum_e h]
  simp only [hsum_mul_left, hsum_mul_right, hsmul_mul, hmul_smul]
  refine Finset.sum_congr rfl fun U _ => ?_
  refine Finset.sum_congr rfl fun V _ => ?_
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [hbasis U V T]

noncomputable instance : CommRing S where
  mul := (· * ·)
  mul_assoc := S.mul_assoc'
  one := 1
  one_mul := S.one_mul'
  mul_one := S.mul_one'
  zero_mul := S.zero_mul'
  mul_zero := S.mul_zero'
  left_distrib := S.left_distrib'
  right_distrib := S.right_distrib'
  mul_comm := S.mul_comm'
  npow := npowRec

noncomputable instance : Module K S where
  one_smul _ := S.ext fun _ => one_mul _
  mul_smul _ _ _ := S.ext fun _ => mul_assoc _ _ _
  smul_zero _ := S.ext fun _ => mul_zero _
  smul_add _ _ _ := S.ext fun _ => left_distrib _ _ _
  add_smul _ _ _ := S.ext fun _ => right_distrib _ _ _
  zero_smul _ := S.ext fun _ => zero_mul _

noncomputable instance : Algebra K S where
  algebraMap :=
    { toFun := fun c => ⟨fun W => if W = ∅ then c else 0⟩
      map_one' := rfl
      map_mul' := fun a b => by
        apply S.ext; intro W
        by_cases hW : W = ∅
        · subst hW; simp
        · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, hW, ↓reduceIte, S.val_mul]
          symm
          refine Finset.sum_eq_zero fun U hU => ?_
          rw [Finset.mem_powerset] at hU
          by_cases hU0 : U = ∅
          · subst hU0; simp [Finset.sdiff_empty, hW]
          · simp [hU0]
      map_zero' := by
        apply S.ext; intro W
        change (if W = ∅ then (0 : K) else 0) = (0 : S).val W
        simp
      map_add' := fun a b => by
        apply S.ext; intro W
        change (if W = ∅ then a + b else 0) =
          (if W = ∅ then a else 0) + (if W = ∅ then b else 0)
        split_ifs <;> simp }
  commutes' _ _ := S.mul_comm' _ _
  smul_def' c f := by
    apply S.ext; intro W
    simp only [S.val_smul, S.val_mul, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_powerset]

lemma S.val_sum {ι : Type*} (s : Finset ι) (f : ι → S) (W : Finset (Fin 3)) :
    (∑ i ∈ s, f i).val W = ∑ i ∈ s, (f i).val W := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma S.sq_eq_zero_of_card_eq_one {s : S} (hs : ∀ W, s.val W ≠ 0 → W.card = 1) :
    s * s = 0 := by
  apply S.ext; intro W
  simp only [S.val_mul, S.val_zero]
  by_cases hW : W.card = 2
  · rw [Finset.card_eq_two] at hW
    rcases hW with ⟨i, j, hij, rfl⟩
    have hpow : ({i, j} : Finset (Fin 3)).powerset = {∅, {i}, {j}, {i, j}} := by
      ext U
      simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hU
        by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
        · right; right; right
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx; exact Finset.mem_insert.mp (hU hx) |>.imp id (fun h => Finset.mem_singleton.mp h)
          · rintro (rfl | rfl) <;> assumption
        · right; left
          ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => by rcases Finset.mem_insert.mp (hU hx) with rfl | h; rfl; exfalso; exact hj (Finset.mem_singleton.mp h ▸ hx), fun hx => hx ▸ hi⟩
        · right; right; left
          ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => by rcases Finset.mem_insert.mp (hU hx) with rfl | h; exfalso; exact hi hx; exact Finset.mem_singleton.mp h, fun hx => hx ▸ hj⟩
        · left
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; rcases Finset.mem_insert.mp (hU hx) with rfl | h
          · exact hi hx
          · exact hj (Finset.mem_singleton.mp h ▸ hx)
      · rintro (rfl | rfl | rfl | rfl)
        · exact Finset.empty_subset _
        · simp
        · simp
        · exact Finset.Subset.rfl
    rw [hpow]
    have h01 : (∅ : Finset (Fin 3)) ∉ ({ {i}, {j}, {i, j} } : Finset (Finset (Fin 3))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h)
      · exact (Finset.notMem_empty i) (by rw [h]; simp)
      · exact (Finset.notMem_empty j) (by rw [h]; simp)
      · exact (Finset.notMem_empty i) (by rw [h]; simp)
    have h12 : ({i} : Finset (Fin 3)) ∉ ({ {j}, {i, j} } : Finset (Finset (Fin 3))) := by
      simp [Finset.ext_iff, hij, hij.symm]
    have h23 : ({j} : Finset (Fin 3)) ∉ ({ {i, j} } : Finset (Finset (Fin 3))) := by
      simp [Finset.ext_iff, hij]
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
    have hs0 : s.val ∅ = 0 := by
      by_contra h
      have := hs ∅ h
      simp at this
    have hs2 : s.val {i, j} = 0 := by
      by_contra h
      have := hs {i, j} h
      rw [Finset.card_pair hij] at this
      omega
    have hd1 : ({i, j} : Finset (Fin 3)) \ {i} = {j} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hne⟩
        · exact absurd rfl hne
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hij.symm⟩
    have hd2 : ({i, j} : Finset (Fin 3)) \ {j} = {i} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hne⟩
        · rfl
        · exact absurd rfl hne
      · rintro rfl; exact ⟨Or.inl rfl, hij⟩
    rw [hs0, hs2, hd1, hd2]
    simp only [zero_mul, zero_add, add_zero]
    calc
      s.val {i} * s.val {j} + s.val {j} * s.val {i} = 2 * (s.val {i} * s.val {j}) := by ring
      _ = 0 := by rw [two_eq_zero_K, zero_mul]
  · refine Finset.sum_eq_zero fun U hU => ?_
    rw [Finset.mem_powerset] at hU
    by_cases hU1 : U.card = 1
    · by_cases hV1 : (W \ U).card = 1
      · exfalso; apply hW
        have := Finset.card_sdiff_add_card_eq_card hU
        omega
      · have hV0 : s.val (W \ U) = 0 := by
          by_contra h; exact hV1 (hs _ h)
        simp [hV0]
    · have hU0 : s.val U = 0 := by
        by_contra h; exact hU1 (hs _ h)
      simp [hU0]

abbrev R : Type := Polynomial S

def 𝒜 (n : ℕ) : Submodule K R where
  carrier := {p : R | ∀ j : ℕ, ∀ W : Finset (Fin 3), (p.coeff j).val W ≠ 0 → W.card + j = n}
  add_mem' {p q} hp hq j W hne := by
    rw [Polynomial.coeff_add, S.val_add] at hne
    by_cases hp0 : (p.coeff j).val W = 0
    · rw [hp0, zero_add] at hne; exact hq j W hne
    · exact hp j W hp0
  zero_mem' j W h := by simp at h
  smul_mem' c p hp j W hne := by
    rw [Polynomial.coeff_smul, S.val_smul] at hne
    have hp0 : (p.coeff j).val W ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
    exact hp j W hp0

lemma mem_𝒜_iff (n : ℕ) (p : R) :
    p ∈ 𝒜 n ↔ ∀ j : ℕ, ∀ W : Finset (Fin 3), (p.coeff j).val W ≠ 0 → W.card + j = n :=
  Iff.rfl

lemma one_mem_𝒜 : (1 : R) ∈ 𝒜 0 := by
  intro j W hne
  rw [Polynomial.coeff_one] at hne
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, S.val_one] at hne
    by_cases hW : W = ∅
    · subst hW; simp
    · simp [hW] at hne
  · simp [hj] at hne

lemma mul_mem_𝒜 {m n : ℕ} {p q : R} (hp : p ∈ 𝒜 m) (hq : q ∈ 𝒜 n) : p * q ∈ 𝒜 (m + n) := by
  intro j W hne
  rw [Polynomial.coeff_mul, S.val_sum] at hne
  obtain ⟨⟨j₁, j₂⟩, hj₁₂, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hj_sum : j₁ + j₂ = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hj₁₂
  rw [S.val_mul] at hterm
  obtain ⟨U, hUW, hUterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm
  rw [Finset.mem_powerset] at hUW
  have hp0 : (p.coeff j₁).val U ≠ 0 := fun h => hUterm (by rw [h, zero_mul])
  have hq0 : (q.coeff j₂).val (W \ U) ≠ 0 := fun h => hUterm (by rw [h, mul_zero])
  have hm := hp j₁ U hp0
  have hn := hq j₂ (W \ U) hq0
  have hcard := Finset.card_sdiff_add_card_eq_card hUW
  omega

noncomputable def proj𝒜 (n : ℕ) (p : R) : 𝒜 n :=
  ⟨∑ j ∈ Finset.range (p.natDegree + 1),
      Polynomial.monomial j ⟨fun W => if W.card + j = n then (p.coeff j).val W else 0⟩,
    by
      intro j W hne
      rw [Polynomial.finsetSum_coeff, S.val_sum] at hne
      obtain ⟨k, hk, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Polynomial.coeff_monomial] at hterm
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte] at hterm
        by_cases hdeg : W.card + k = n
        · exact hdeg
        · simp [hdeg] at hterm
      · simp [hkj] at hterm⟩

lemma proj𝒜_coeff (n : ℕ) (p : R) (j : ℕ) (W : Finset (Fin 3)) :
    ((proj𝒜 n p : R).coeff j).val W =
      if j ≤ p.natDegree ∧ W.card + j = n then (p.coeff j).val W else 0 := by
  simp only [proj𝒜, Polynomial.finsetSum_coeff, S.val_sum, Polynomial.coeff_monomial]
  have h1 : ∀ k ∈ Finset.range (p.natDegree + 1),
      (if k = j then (⟨fun W => if W.card + k = n then (p.coeff k).val W else 0⟩ : S) else 0).val W =
        if k = j ∧ W.card + j = n then (p.coeff j).val W else 0 := by
    intro k _
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  rw [Finset.sum_congr rfl h1]
  by_cases hj : j ≤ p.natDegree
  · have hjr : j ∈ Finset.range (p.natDegree + 1) := Finset.mem_range.mpr (by omega)
    by_cases hdeg : W.card + j = n
    · simp only [hj, hdeg, and_self, ↓reduceIte, and_true]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd hjr h
    · simp [hj, hdeg]
  · simp only [hj, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hne : k ≠ j := by omega
    simp [hne]

lemma proj𝒜_of_mem {n : ℕ} {p : R} (hp : p ∈ 𝒜 n) : (proj𝒜 n p : R) = p := by
  ext j
  apply S.ext; intro W
  rw [proj𝒜_coeff]
  by_cases h : j ≤ p.natDegree ∧ W.card + j = n
  · simp [h]
  · simp only [h, ↓reduceIte]
    symm
    by_contra hne
    have hdeg := hp j W hne
    have hj : j ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (fun h0 => hne (by rw [h0, S.val_zero]))
    exact h ⟨hj, hdeg⟩

lemma proj𝒜_coeff_eq (n : ℕ) (p : R) (j : ℕ) (W : Finset (Fin 3)) :
    ((proj𝒜 n p : R).coeff j).val W = if W.card + j = n then (p.coeff j).val W else 0 := by
  rw [proj𝒜_coeff]
  by_cases hj : j ≤ p.natDegree
  · simp [hj]
  · simp only [hj, false_and, ↓reduceIte]
    by_cases hdeg : W.card + j = n
    · simp only [hdeg, ↓reduceIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), S.val_zero]
    · simp [hdeg]

noncomputable def decomposeR : R →+ DirectSum ℕ (fun n => 𝒜 n) where
  toFun p := ∑ n ∈ Finset.range (p.natDegree + 4), DirectSum.of (fun n => 𝒜 n) n (proj𝒜 n p)
  map_zero' := by
    simp only [Polynomial.natDegree_zero, zero_add]
    refine Finset.sum_eq_zero fun n _ => ?_
    have hz : proj𝒜 n (0 : R) = 0 := by
      apply Subtype.ext; ext j; apply S.ext; intro W
      rw [proj𝒜_coeff, Polynomial.coeff_zero, S.val_zero]
      split_ifs <;> rfl
    rw [hz, map_zero]
  map_add' p q := by
    have hsum_add : ∀ (r : R) (M : ℕ), r.natDegree + 4 ≤ M →
        (∑ n ∈ Finset.range M, DirectSum.of (fun n => 𝒜 n) n (proj𝒜 n r)) =
          ∑ n ∈ Finset.range (r.natDegree + 4), DirectSum.of (fun n => 𝒜 n) n (proj𝒜 n r) := by
      intro r M hM
      have hsub : Finset.range (r.natDegree + 4) ⊆ Finset.range M :=
        fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) hM)
      rw [← Finset.sum_sdiff hsub]
      have h0 : (∑ n ∈ Finset.range M \ Finset.range (r.natDegree + 4),
          DirectSum.of (fun n => 𝒜 n) n (proj𝒜 n r)) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hn
        have hpn : proj𝒜 n r = 0 := by
          apply Subtype.ext; ext j; apply S.ext; intro W
          rw [proj𝒜_coeff, ZeroMemClass.coe_zero, Polynomial.coeff_zero, S.val_zero]
          split_ifs with h
          · exfalso
            have hWc : W.card ≤ 3 := by
              simpa using Finset.card_le_univ W
            omega
          · rfl
        rw [hpn, map_zero]
      rw [h0, zero_add]
    set M := max (p + q).natDegree (max p.natDegree q.natDegree) + 4
    have hpM : p.natDegree + 4 ≤ M := by omega
    have hqM : q.natDegree + 4 ≤ M := by omega
    have hpqM : (p + q).natDegree + 4 ≤ M := by omega
    rw [← hsum_add (p + q) M hpqM, ← hsum_add p M hpM, ← hsum_add q M hqM,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hadd : proj𝒜 n (p + q) = proj𝒜 n p + proj𝒜 n q := by
      apply Subtype.ext; ext j; apply S.ext; intro W
      change ((proj𝒜 n (p + q) : R).coeff j).val W =
        (((proj𝒜 n p : R) + (proj𝒜 n q : R)).coeff j).val W
      rw [Polynomial.coeff_add, S.val_add, proj𝒜_coeff_eq, proj𝒜_coeff_eq, proj𝒜_coeff_eq,
        Polynomial.coeff_add, S.val_add]
      split_ifs <;> simp
    rw [hadd, map_add]

noncomputable instance : GradedAlgebra 𝒜 where
  one_mem := one_mem_𝒜
  mul_mem _ _ _ _ hp hq := mul_mem_𝒜 hp hq
  decompose' := decomposeR
  left_inv p := by
    dsimp only [decomposeR, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    ext j
    apply S.ext; intro W
    rw [Polynomial.finsetSum_coeff, S.val_sum]
    simp only [proj𝒜_coeff]
    by_cases hj : j ≤ p.natDegree
    · have hlt : W.card + j < p.natDegree + 4 := by
        have hWc : W.card ≤ 3 := by simpa using Finset.card_le_univ W
        omega
      rw [Finset.sum_eq_single (W.card + j)]
      · simp [hj]
      · intro n _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hlt) h
    · have hp0 : (p.coeff j).val W = 0 := by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), S.val_zero]
      rw [hp0]
      refine Finset.sum_eq_zero fun n _ => ?_
      simp [hj]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of m x =>
      rcases x with ⟨p, hp⟩
      dsimp only [decomposeR, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [DirectSum.coeAddMonoidHom_of]
      change (∑ n ∈ Finset.range (p.natDegree + 4), DirectSum.of (fun n => 𝒜 n) n (proj𝒜 n p)) =
        DirectSum.of (fun n => 𝒜 n) m ⟨p, hp⟩
      by_cases hp0 : p = 0
      · subst hp0
        have hx0 : (⟨0, hp⟩ : 𝒜 m) = 0 := rfl
        rw [hx0, map_zero]
        refine Finset.sum_eq_zero fun n _ => ?_
        have hpn : proj𝒜 n (0 : R) = 0 := by
          apply Subtype.ext; ext j; apply S.ext; intro W
          rw [proj𝒜_coeff, Polynomial.coeff_zero, S.val_zero]
          split_ifs <;> rfl
        rw [hpn, map_zero]
      · have hmlt : m < p.natDegree + 4 := by
          have hcoeff : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
          have hW : ∃ W : Finset (Fin 3), (p.coeff p.natDegree).val W ≠ 0 := by
            by_contra h
            push Not at h
            exact hcoeff (S.ext h)
          rcases hW with ⟨W, hW⟩
          have hm := hp p.natDegree W hW
          have hWc : W.card ≤ 3 := by simpa using Finset.card_le_univ W
          omega
        rw [Finset.sum_eq_single m]
        · congr 1
          apply Subtype.ext
          exact proj𝒜_of_mem hp
        · intro n _ hnm
          have hpn : proj𝒜 n p = 0 := by
            apply Subtype.ext; ext j; apply S.ext; intro W
            rw [proj𝒜_coeff, ZeroMemClass.coe_zero, Polynomial.coeff_zero, S.val_zero]
            split_ifs with h
            · by_contra hne
              exact hnm (by rw [← h.2, hp j W hne])
            · rfl
          rw [hpn, map_zero]
        · intro hm; exact absurd (Finset.mem_range.mpr hmlt) hm
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy]

lemma card_eq_one_fin3 (W : Finset (Fin 3)) :
    W.card = 1 ↔ W = {0} ∨ W = {1} ∨ W = {2} := by
  revert W; decide

lemma card_eq_two_fin3 (W : Finset (Fin 3)) :
    W.card = 2 ↔ W = {0, 1} ∨ W = {0, 2} ∨ W = {1, 2} := by
  revert W; decide

lemma card_eq_zero_fin3 (W : Finset (Fin 3)) : W.card = 0 ↔ W = ∅ := Finset.card_eq_zero

lemma 𝒜_zero_eq : 𝒜 0 = LinearMap.range (Algebra.linearMap K R) := by
  ext p
  constructor
  · intro hp
    refine ⟨(p.coeff 0).val ∅, ?_⟩
    change algebraMap K R ((p.coeff 0).val ∅) = p
    ext j
    apply S.ext; intro W
    have halg : (algebraMap K R ((p.coeff 0).val ∅) : R) =
        Polynomial.C (algebraMap K S ((p.coeff 0).val ∅)) := rfl
    rw [halg, Polynomial.coeff_C]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte]
      change (if W = ∅ then (p.coeff 0).val ∅ else 0) = (p.coeff 0).val W
      by_cases hW : W = ∅
      · subst hW; simp
      · simp only [hW, ↓reduceIte]
        symm
        by_contra hne
        have := hp 0 W hne
        simp [hW] at this
    · simp only [hj, ↓reduceIte, S.val_zero]
      symm
      by_contra hne
      have := hp j W hne
      omega
  · rintro ⟨c, rfl⟩ j W hne
    change ((Polynomial.C (algebraMap K S c)).coeff j).val W ≠ 0 at hne
    rw [Polynomial.coeff_C] at hne
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte] at hne
      change (if W = ∅ then c else 0) ≠ 0 at hne
      by_cases hW : W = ∅
      · subst hW; simp
      · simp [hW] at hne
    · simp [hj] at hne

lemma X_mem_𝒜1 : Polynomial.X ∈ 𝒜 1 := by
  intro j W hne
  rw [Polynomial.coeff_X] at hne
  by_cases hj : j = 1
  · subst hj
    simp only [↓reduceIte, S.val_one] at hne
    by_cases hW : W = ∅
    · subst hW; simp
    · simp [hW] at hne
  · simp [Ne.symm hj] at hne

lemma C_e_mem_𝒜1 (i : Fin 3) : Polynomial.C (e {i}) ∈ 𝒜 1 := by
  intro j W hne
  rw [Polynomial.coeff_C] at hne
  by_cases hj : j = 0
  · subst hj
    simp only [↓reduceIte, e_val] at hne
    by_cases hW : W = {i}
    · subst hW; simp
    · simp [hW] at hne
  · simp [hj] at hne

lemma C_e_mem_𝒜2 (i j : Fin 3) (hij : i ≠ j) : Polynomial.C (e {i, j}) ∈ 𝒜 2 := by
  intro k W hne
  rw [Polynomial.coeff_C] at hne
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, e_val] at hne
    by_cases hW : W = {i, j}
    · subst hW; simp [Finset.card_pair hij]
    · simp [hW] at hne
  · simp [hk] at hne

lemma X_mul_C_e_mem_𝒜2 (i : Fin 3) : Polynomial.C (e {i}) * Polynomial.X ∈ 𝒜 2 :=
  mul_mem_𝒜 (C_e_mem_𝒜1 i) X_mem_𝒜1

lemma X_sq_mem_𝒜2 : (Polynomial.X : R) ^ 2 ∈ 𝒜 2 := by
  rw [pow_two]
  exact mul_mem_𝒜 X_mem_𝒜1 X_mem_𝒜1

lemma mem_𝒜1_decomp {x : R} (hx : x ∈ 𝒜 1) :
    x = Polynomial.C (x.coeff 0) + ((x.coeff 1).val ∅) • Polynomial.X := by
  ext j
  apply S.ext; intro W
  rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_smul, Polynomial.coeff_X]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [hj0, ↓reduceIte, zero_add, S.val_smul, S.val_one, mul_ite, mul_one, mul_zero]
      by_cases hW : W = ∅
      · subst hW; simp
      · simp only [hW, ↓reduceIte]
        by_contra hne
        have := hx 1 W hne
        simp [hW] at this
    · simp only [hj0, ↓reduceIte, S.val_add, S.val_smul, S.val_zero]
      rw [if_neg (Ne.symm hj1)]
      simp only [S.val_zero, mul_zero, add_zero]
      by_contra hne
      have := hx j W hne
      omega

lemma C_smul_eq (c : K) (s : S) : Polynomial.C (c • s) = c • Polynomial.C s := by
  ext j; apply S.ext; intro W
  simp [Polynomial.coeff_C]

lemma C_mul_X_coeff (s : S) (j : ℕ) :
    (Polynomial.C s * Polynomial.X).coeff j = if j = 1 then s else 0 := by
  cases j with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_mul_X]
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : k + 1 ≠ 1 := by omega
      simp [Polynomial.coeff_C, hk, hk1]

lemma X_sq_coeff (j : ℕ) :
    ((Polynomial.X : R) ^ 2).coeff j = if j = 2 then 1 else 0 := by
  rw [Polynomial.coeff_X_pow]

lemma fin3_ne_01 : ({0} : Finset (Fin 3)) ≠ {1} := by decide
lemma fin3_ne_02 : ({0} : Finset (Fin 3)) ≠ {2} := by decide
lemma fin3_ne_12 : ({1} : Finset (Fin 3)) ≠ {2} := by decide
lemma fin3_ne_01_02 : ({0, 1} : Finset (Fin 3)) ≠ {0, 2} := by decide
lemma fin3_ne_01_12 : ({0, 1} : Finset (Fin 3)) ≠ {1, 2} := by decide
lemma fin3_ne_02_12 : ({0, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide

noncomputable def equiv𝒜1 : 𝒜 1 ≃ₗ[K] (Fin 4 → K) where
  toFun p := ![(p.1.coeff 0).val {0}, (p.1.coeff 0).val {1}, (p.1.coeff 0).val {2},
    (p.1.coeff 1).val ∅]
  map_add' p q := by
    ext i; fin_cases i <;> simp
  map_smul' c p := by
    ext i; fin_cases i <;> simp
  invFun v :=
    ⟨v 0 • Polynomial.C (e {0}) + v 1 • Polynomial.C (e {1}) +
      v 2 • Polynomial.C (e {2}) + v 3 • Polynomial.X,
      by
        refine add_mem (add_mem (add_mem
          (Submodule.smul_mem (𝒜 1) (v 0) (C_e_mem_𝒜1 0))
          (Submodule.smul_mem (𝒜 1) (v 1) (C_e_mem_𝒜1 1)))
          (Submodule.smul_mem (𝒜 1) (v 2) (C_e_mem_𝒜1 2)))
          (Submodule.smul_mem (𝒜 1) (v 3) X_mem_𝒜1)⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩
    apply Subtype.ext
    ext j
    apply S.ext; intro W
    dsimp only
    simp only [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_C, Polynomial.coeff_X]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, S.val_add, S.val_smul, e_val, S.val_zero, mul_zero, add_zero]
      by_cases hW : W.card = 1
      · rcases (card_eq_one_fin3 W).mp hW with rfl | rfl | rfl <;>
          simp [fin3_ne_01, fin3_ne_01.symm, fin3_ne_02, fin3_ne_02.symm, fin3_ne_12, fin3_ne_12.symm]
      · have hp0 : (p.coeff 0).val W = 0 := by
          by_contra hne; exact hW (by simpa using hp 0 W hne)
        have h0 : W ≠ {0} := fun h => hW (by rw [h]; simp)
        have h1 : W ≠ {1} := fun h => hW (by rw [h]; simp)
        have h2 : W ≠ {2} := fun h => hW (by rw [h]; simp)
        simp [hp0, h0, h1, h2]
    · by_cases hj1 : j = 1
      · subst hj1
        simp only [hj0, ↓reduceIte, S.val_add, S.val_smul, S.val_one, S.val_zero,
          mul_zero, zero_add]
        by_cases hW : W = ∅
        · subst hW; simp
        · simp only [hW, ↓reduceIte, mul_zero]
          symm; by_contra hne
          have := hp 1 W hne
          simp [hW] at this
      · simp only [hj0, Ne.symm hj1, ↓reduceIte, S.val_add, S.val_smul, S.val_zero,
          mul_zero, add_zero]
        symm; by_contra hne
        have := hp j W hne
        omega
  right_inv v := by
    ext i
    fin_cases i <;>
      simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_smul, S.val_smul,
        fin3_ne_01, fin3_ne_01.symm, fin3_ne_02, fin3_ne_02.symm, fin3_ne_12, fin3_ne_12.symm]

noncomputable def equiv𝒜2 : 𝒜 2 ≃ₗ[K] (Fin 7 → K) where
  toFun p := ![(p.1.coeff 0).val {0, 1}, (p.1.coeff 0).val {0, 2}, (p.1.coeff 0).val {1, 2},
    (p.1.coeff 1).val {0}, (p.1.coeff 1).val {1}, (p.1.coeff 1).val {2}, (p.1.coeff 2).val ∅]
  map_add' p q := by
    ext i; fin_cases i <;> simp
  map_smul' c p := by
    ext i; fin_cases i <;> simp
  invFun v :=
    ⟨v 0 • Polynomial.C (e {0, 1}) + v 1 • Polynomial.C (e {0, 2}) +
      v 2 • Polynomial.C (e {1, 2}) + v 3 • (Polynomial.C (e {0}) * Polynomial.X) +
      v 4 • (Polynomial.C (e {1}) * Polynomial.X) + v 5 • (Polynomial.C (e {2}) * Polynomial.X) +
      v 6 • Polynomial.X ^ 2,
      by
        refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
          (Submodule.smul_mem (𝒜 2) (v 0) (C_e_mem_𝒜2 0 1 (by decide)))
          (Submodule.smul_mem (𝒜 2) (v 1) (C_e_mem_𝒜2 0 2 (by decide))))
          (Submodule.smul_mem (𝒜 2) (v 2) (C_e_mem_𝒜2 1 2 (by decide))))
          (Submodule.smul_mem (𝒜 2) (v 3) (X_mul_C_e_mem_𝒜2 0)))
          (Submodule.smul_mem (𝒜 2) (v 4) (X_mul_C_e_mem_𝒜2 1)))
          (Submodule.smul_mem (𝒜 2) (v 5) (X_mul_C_e_mem_𝒜2 2)))
          (Submodule.smul_mem (𝒜 2) (v 6) X_sq_mem_𝒜2)⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩
    apply Subtype.ext
    ext j
    apply S.ext; intro W
    dsimp only
    simp only [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_C,
      C_mul_X_coeff, X_sq_coeff]
    by_cases hj0 : j = 0
    · subst hj0
      simp only [↓reduceIte, S.val_add, S.val_smul, e_val, mul_zero, add_zero, S.val_zero]
      by_cases hW : W.card = 2
      · rcases (card_eq_two_fin3 W).mp hW with rfl | rfl | rfl <;>
          simp [fin3_ne_01_02, fin3_ne_01_02.symm, fin3_ne_01_12, fin3_ne_01_12.symm,
            fin3_ne_02_12, fin3_ne_02_12.symm]
      · have hp0 : (p.coeff 0).val W = 0 := by
          by_contra hne; exact hW (by simpa using hp 0 W hne)
        have h01 : W ≠ {0, 1} := fun h => hW (by rw [h]; decide)
        have h02 : W ≠ {0, 2} := fun h => hW (by rw [h]; decide)
        have h12 : W ≠ {1, 2} := fun h => hW (by rw [h]; decide)
        simp [hp0, h01, h02, h12]
    · by_cases hj1 : j = 1
      · subst hj1
        simp only [hj0, ↓reduceIte, S.val_add, S.val_smul, e_val, zero_add, add_zero, S.val_zero,
          mul_zero]
        by_cases hW : W.card = 1
        · rcases (card_eq_one_fin3 W).mp hW with rfl | rfl | rfl <;>
            simp [fin3_ne_01, fin3_ne_01.symm, fin3_ne_02, fin3_ne_02.symm, fin3_ne_12, fin3_ne_12.symm]
        · have hp1 : (p.coeff 1).val W = 0 := by
            by_contra hne; have := hp 1 W hne; omega
          have h0 : W ≠ {0} := fun h => hW (by rw [h]; simp)
          have h1 : W ≠ {1} := fun h => hW (by rw [h]; simp)
          have h2 : W ≠ {2} := fun h => hW (by rw [h]; simp)
          simp [hp1, h0, h1, h2]
      · by_cases hj2 : j = 2
        · subst hj2
          simp only [hj0, hj1, ↓reduceIte, S.val_add, S.val_smul, S.val_one, S.val_zero,
            zero_add, mul_zero, add_zero]
          by_cases hW : W = ∅
          · subst hW; simp
          · simp only [hW, ↓reduceIte, mul_zero]
            symm; by_contra hne
            have := hp 2 W hne
            simp [hW] at this
        · simp only [hj0, hj1, hj2, ↓reduceIte, S.val_add, S.val_smul, S.val_zero,
            mul_zero, add_zero]
          symm; by_contra hne
          have := hp j W hne
          omega
  right_inv v := by
    ext i
    fin_cases i <;>
      simp [Polynomial.coeff_C, C_mul_X_coeff, X_sq_coeff, Polynomial.coeff_smul, S.val_smul,
        fin3_ne_01, fin3_ne_01.symm, fin3_ne_02, fin3_ne_02.symm, fin3_ne_12, fin3_ne_12.symm,
        fin3_ne_01_02, fin3_ne_01_02.symm, fin3_ne_01_12, fin3_ne_01_12.symm,
        fin3_ne_02_12, fin3_ne_02_12.symm]

lemma finite_𝒜1 : Module.Finite K (𝒜 1) := Module.Finite.equiv equiv𝒜1.symm

lemma finrank_𝒜1 : Module.finrank K (𝒜 1) = 4 := by
  rw [LinearEquiv.finrank_eq equiv𝒜1, Module.finrank_fin_fun]

lemma finrank_𝒜2 : Module.finrank K (𝒜 2) = 7 := by
  rw [LinearEquiv.finrank_eq equiv𝒜2, Module.finrank_fin_fun]

lemma adjoin_𝒜1_eq_top : Algebra.adjoin K (𝒜 1 : Set R) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have hX : Polynomial.X ∈ Algebra.adjoin K (𝒜 1 : Set R) :=
    Algebra.subset_adjoin X_mem_𝒜1
  have he_mem : ∀ W : Finset (Fin 3), Polynomial.C (e W) ∈ Algebra.adjoin K (𝒜 1 : Set R) := by
    intro W
    induction W using Finset.induction_on with
    | empty =>
      have h1 : (e ∅ : S) = 1 := by apply S.ext; intro W; simp
      rw [h1, Polynomial.C_1]
      exact Subalgebra.one_mem _
    | insert i W hi ih =>
      have hdisj : Disjoint ({i} : Finset (Fin 3)) W := Finset.disjoint_singleton_left.mpr hi
      have heq : e (insert i W) = e {i} * e W := by
        rw [e_mul_e, if_pos hdisj, Finset.insert_eq]
      rw [heq, Polynomial.C_mul]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (C_e_mem_𝒜1 i)) ih
  rw [Polynomial.as_sum_range_C_mul_X_pow p]
  refine Subalgebra.sum_mem _ fun j _ => ?_
  rw [S.eq_sum_e (p.coeff j), map_sum, Finset.sum_mul]
  refine Subalgebra.sum_mem _ fun W _ => ?_
  rw [C_smul_eq, smul_mul_assoc]
  exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (he_mem W) (Subalgebra.pow_mem _ hX j)) _

lemma X_mem_nzd : (Polynomial.X : R) ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · ext j
    have h := congr_arg (fun r : R => r.coeff (j + 1)) hq
    simpa [mul_comm, Polynomial.coeff_mul_X] using h
  · ext j
    have h := congr_arg (fun r : R => r.coeff (j + 1)) hq
    simpa [Polynomial.coeff_mul_X] using h

end OMA.D_mo_132005

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132005.main) := by
  intro hmain
  let V : Submodule OMA.D_mo_132005.K OMA.D_mo_132005.R :=
    Submodule.span OMA.D_mo_132005.K {(Polynomial.X ^ 2 : OMA.D_mo_132005.R)}
  have hV_le : V ≤ OMA.D_mo_132005.𝒜 2 := by
    rw [Submodule.span_le]
    rintro _ rfl
    exact OMA.D_mo_132005.X_sq_mem_𝒜2
  let equivV : V ≃ₗ[OMA.D_mo_132005.K] OMA.D_mo_132005.K :=
    { toFun := fun v => (v.1.coeff 2).val ∅
      map_add' := fun u v => by simp
      map_smul' := fun c u => by simp
      invFun := fun c =>
        ⟨c • (Polynomial.X ^ 2 : OMA.D_mo_132005.R),
          Submodule.smul_mem V c (Submodule.subset_span (Set.mem_singleton _))⟩
      left_inv := fun ⟨p, hp⟩ => by
        rw [Submodule.mem_span_singleton] at hp
        rcases hp with ⟨c, rfl⟩
        apply Subtype.ext
        simp [OMA.D_mo_132005.X_sq_coeff]
      right_inv := fun c => by simp [OMA.D_mo_132005.X_sq_coeff] }
  have hV_dim : Module.finrank OMA.D_mo_132005.K V ≤ 1 := by
    rw [LinearEquiv.finrank_eq equivV, Module.finrank_self]
  have hdim : Module.finrank OMA.D_mo_132005.K V +
      Module.finrank OMA.D_mo_132005.K (OMA.D_mo_132005.𝒜 (2 - 1)) <
      Module.finrank OMA.D_mo_132005.K (OMA.D_mo_132005.𝒜 2) := by
    change Module.finrank OMA.D_mo_132005.K V +
        Module.finrank OMA.D_mo_132005.K (OMA.D_mo_132005.𝒜 1) <
        Module.finrank OMA.D_mo_132005.K (OMA.D_mo_132005.𝒜 2)
    rw [OMA.D_mo_132005.finrank_𝒜1, OMA.D_mo_132005.finrank_𝒜2]
    omega
  have : Infinite OMA.D_mo_132005.K := OMA.D_mo_132005.K_infinite
  obtain ⟨x, hx_mem, hx_nzd, havoid⟩ :=
    hmain OMA.D_mo_132005.K OMA.D_mo_132005.R OMA.D_mo_132005.𝒜
      OMA.D_mo_132005.𝒜_zero_eq OMA.D_mo_132005.finite_𝒜1 OMA.D_mo_132005.adjoin_𝒜1_eq_top
      ⟨Polynomial.X, OMA.D_mo_132005.X_mem_𝒜1, OMA.D_mo_132005.X_mem_nzd⟩
      2 le_rfl V hV_le hdim
  set s := x.coeff 0
  set c := (x.coeff 1).val ∅
  have hx_eq : x = Polynomial.C s + c • Polynomial.X := OMA.D_mo_132005.mem_𝒜1_decomp hx_mem
  have hs_card : ∀ W : Finset (Fin 3), s.val W ≠ 0 → W.card = 1 := by
    intro W hW
    simpa using hx_mem 0 W hW
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul, add_zero] at hx_eq
    let q : OMA.D_mo_132005.R := Polynomial.C (OMA.D_mo_132005.e Finset.univ)
    have hqx : q * x = 0 := by
      rw [hx_eq, ← Polynomial.C_mul, ← Polynomial.C_0]
      congr 1
      apply OMA.D_mo_132005.S.ext; intro W
      simp only [OMA.D_mo_132005.S.val_mul, OMA.D_mo_132005.e_val, OMA.D_mo_132005.S.val_zero]
      refine Finset.sum_eq_zero fun U hU => ?_
      rw [Finset.mem_powerset] at hU
      by_cases hUu : U = Finset.univ
      · subst hUu
        have hWu : W = Finset.univ := eq_top_iff.mpr hU
        subst hWu
        have hs0 : s.val ∅ = 0 := by
          by_contra h
          have := hs_card ∅ h
          simp at this
        simp [Finset.sdiff_self, hs0]
      · simp [hUu]
    have hq0 : q = 0 := (mem_nonZeroDivisors_iff.mp hx_nzd).1 q (by rw [mul_comm, hqx])
    have hq1 : ((q.coeff 0).val Finset.univ) = 1 := by
      simp [q]
    rw [hq0, Polynomial.coeff_zero, OMA.D_mo_132005.S.val_zero] at hq1
    exact one_ne_zero hq1.symm
  have hx_sq : x * x = (c ^ 2) • (Polynomial.X : OMA.D_mo_132005.R) ^ 2 := by
    have hsq_s : s * s = 0 := OMA.D_mo_132005.S.sq_eq_zero_of_card_eq_one hs_card
    have h2R : (2 : OMA.D_mo_132005.R) = 0 := by
      rw [← map_ofNat (algebraMap OMA.D_mo_132005.K OMA.D_mo_132005.R) 2,
        OMA.D_mo_132005.two_eq_zero_K, map_zero]
    calc
      x * x = (Polynomial.C s + c • Polynomial.X) * (Polynomial.C s + c • Polynomial.X) := by
        rw [hx_eq]
      _ = Polynomial.C (s * s) + 2 * (c • (Polynomial.C s * Polynomial.X)) +
          (c ^ 2) • Polynomial.X ^ 2 := by
        calc
          (Polynomial.C s + c • Polynomial.X) * (Polynomial.C s + c • Polynomial.X)
              = Polynomial.C s * Polynomial.C s +
                (Polynomial.C s * (c • Polynomial.X) + (c • Polynomial.X) * Polynomial.C s) +
                (c • Polynomial.X) * (c • Polynomial.X) := by ring
          _ = Polynomial.C (s * s) +
                ((c • (Polynomial.C s * Polynomial.X)) + (c • (Polynomial.C s * Polynomial.X))) +
                (c ^ 2) • Polynomial.X ^ 2 := by
              rw [← Polynomial.C_mul, mul_smul_comm, smul_mul_assoc,
                mul_comm Polynomial.X (Polynomial.C s), smul_mul_assoc, mul_smul_comm,
                smul_smul]
              simp only [← pow_two]
          _ = Polynomial.C (s * s) + 2 * (c • (Polynomial.C s * Polynomial.X)) +
              (c ^ 2) • Polynomial.X ^ 2 := by
              rw [two_mul]
      _ = (c ^ 2) • Polynomial.X ^ 2 := by
        rw [hsq_s, Polynomial.C_0, h2R, zero_mul, add_zero, zero_add]
  let r : OMA.D_mo_132005.R := (c ^ 2)⁻¹ • x
  have hr_mem : r ∈ OMA.D_mo_132005.𝒜 (2 - 1) := (OMA.D_mo_132005.𝒜 1).smul_mem _ hx_mem
  have hxr : x * r = Polynomial.X ^ 2 := by
    change x * ((c ^ 2)⁻¹ • x) = Polynomial.X ^ 2
    rw [mul_smul_comm, hx_sq, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hc_ne), one_smul]
  have hxr_V : x * r ∈ V := by
    rw [hxr]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hzero := havoid r hr_mem hxr_V
  rw [hxr] at hzero
  have hcoeff := congr_arg (fun p : OMA.D_mo_132005.R => (p.coeff 2).val ∅) hzero
  simp at hcoeff
