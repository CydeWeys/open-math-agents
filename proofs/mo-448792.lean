import OMAStatements.S_mo_448792

open OMA.S_mo_448792

private lemma mul9_comm (x y : GF9) : mul9 x y = mul9 y x := by revert x y; decide
private lemma mul9_assoc (x y z : GF9) : mul9 (mul9 x y) z = mul9 x (mul9 y z) := by
  revert x y z; decide
private lemma mul9_add (x y z : GF9) : mul9 x (y + z) = mul9 x y + mul9 x z := by
  revert x y z; decide
private lemma add_mul9 (x y z : GF9) : mul9 (x + y) z = mul9 x z + mul9 y z := by
  revert x y z; decide
private lemma mul9_sub (x y z : GF9) : mul9 x (y - z) = mul9 x y - mul9 x z := by
  revert x y z; decide
private lemma sub_mul9 (x y z : GF9) : mul9 (x - y) z = mul9 x z - mul9 y z := by
  revert x y z; decide
private lemma mul9_one (x : GF9) : mul9 x (1, 0) = x := by revert x; decide
private lemma one_mul9 (x : GF9) : mul9 (1, 0) x = x := by revert x; decide
private lemma mul9_zero (x : GF9) : mul9 x 0 = 0 := by revert x; decide
private lemma zero_mul9 (x : GF9) : mul9 0 x = 0 := by revert x; decide
private lemma mul9_inv9 (x : GF9) (hx : x ≠ 0) : mul9 x (inv9 x) = (1, 0) := by revert x; decide
private lemma inv9_mul9 (x : GF9) (hx : x ≠ 0) : mul9 (inv9 x) x = (1, 0) := by revert x; decide
private lemma mul9_eq_zero (x y : GF9) : mul9 x y = 0 → x = 0 ∨ y = 0 := by revert x y; decide
private lemma inv9_eq_zero (x : GF9) : inv9 x = 0 ↔ x = 0 := by revert x; decide
private lemma div9_mul9 (u v w : GF9) (hv : v ≠ 0) (hw : w ≠ 0) :
    mul9 (mul9 u w) (inv9 (mul9 v w)) = mul9 u (inv9 v) := by
  revert u v w; decide
private lemma div9_mul9_left (u v w : GF9) (hv : v ≠ 0) (hw : w ≠ 0) :
    mul9 (mul9 u (inv9 w)) (inv9 (mul9 v (inv9 w))) = mul9 u (inv9 v) := by
  revert u v w; decide

private lemma mob_comp (a b c d e f g h : GF9)
    (_had : mul9 a d - mul9 b c ≠ 0) (heh : mul9 e h - mul9 f g ≠ 0) (p : Option GF9) :
    mob a b c d (mob e f g h p) =
      mob (mul9 a e + mul9 b g) (mul9 a f + mul9 b h)
          (mul9 c e + mul9 d g) (mul9 c f + mul9 d h) p := by
  have hdet_aux :
      ∀ (x y : GF9),
        mul9 c (mul9 e x + mul9 f y) + mul9 d (mul9 g x + mul9 h y) =
          mul9 (mul9 c e + mul9 d g) x + mul9 (mul9 c f + mul9 d h) y := by
    intro x y
    rw [mul9_add, mul9_add, add_mul9, add_mul9, mul9_assoc, mul9_assoc, mul9_assoc, mul9_assoc]
    abel
  have hnum_aux :
      ∀ (x y : GF9),
        mul9 a (mul9 e x + mul9 f y) + mul9 b (mul9 g x + mul9 h y) =
          mul9 (mul9 a e + mul9 b g) x + mul9 (mul9 a f + mul9 b h) y := by
    intro x y
    rw [mul9_add, mul9_add, add_mul9, add_mul9, mul9_assoc, mul9_assoc, mul9_assoc, mul9_assoc]
    abel
  cases p with
  | none =>
    simp only [mob]
    by_cases hg : g = 0
    · have he : e ≠ 0 := by
        intro he0
        apply heh
        simp [hg, he0, zero_mul9, mul9_zero]
      have hh : h ≠ 0 := by
        intro hh0
        apply heh
        simp [hg, hh0, mul9_zero]
      simp only [hg, ↓reduceIte, mul9_zero, add_zero]
      by_cases hc : c = 0
      · simp [hc, zero_mul9]
      · have hce : mul9 c e ≠ 0 := by
          intro h0
          rcases mul9_eq_zero _ _ h0 with hc0 | he0
          · exact hc hc0
          · exact he he0
        simp only [hc, ↓reduceIte, hce]
        congr 1
        exact (div9_mul9 a c e hc he).symm
    · simp only [hg, ↓reduceIte]
      have hden_eq :
          mul9 (mul9 c (mul9 e (inv9 g)) + d) g = mul9 c e + mul9 d g := by
        rw [add_mul9, mul9_assoc, mul9_assoc, inv9_mul9 g hg, mul9_one]
      have hden_iff : mul9 c (mul9 e (inv9 g)) + d = 0 ↔ mul9 c e + mul9 d g = 0 := by
        constructor
        · intro h0; rw [← hden_eq, h0, zero_mul9]
        · intro h0
          rw [h0] at hden_eq
          rcases mul9_eq_zero _ _ hden_eq with h1 | h2
          · exact h1
          · exact absurd h2 hg
      by_cases hden : mul9 c e + mul9 d g = 0
      · have h1 : mul9 c (mul9 e (inv9 g)) + d = 0 := hden_iff.mpr hden
        simp [hden, h1]
      · have h1 : mul9 c (mul9 e (inv9 g)) + d ≠ 0 := fun h0 => hden (hden_iff.mp h0)
        simp only [hden, h1, ↓reduceIte]
        congr 1
        have hnum_eq :
            mul9 (mul9 a (mul9 e (inv9 g)) + b) g = mul9 a e + mul9 b g := by
          rw [add_mul9, mul9_assoc, mul9_assoc, inv9_mul9 g hg, mul9_one]
        rw [← hnum_eq, ← hden_eq]
        exact (div9_mul9 _ _ g h1 hg).symm
  | some z =>
    simp only [mob]
    by_cases hgz : mul9 g z + h = 0
    · have hez : mul9 e z + f ≠ 0 := by
        intro hez0
        have h_eq :
            mul9 g (mul9 e z + f) - mul9 e (mul9 g z + h) = -(mul9 e h - mul9 f g) := by
          ext <;> (simp [mul9]; ring)
        rw [hez0, hgz, mul9_zero, mul9_zero, sub_zero] at h_eq
        apply heh
        have : mul9 e h - mul9 f g = -(-(mul9 e h - mul9 f g)) := by abel
        rw [this, ← h_eq, neg_zero]
      have hden_rhs :
          mul9 (mul9 c e + mul9 d g) z + (mul9 c f + mul9 d h) =
            mul9 c (mul9 e z + f) := by
        rw [← add_zero (mul9 c (mul9 e z + f)), ← mul9_zero d, ← hgz]
        ext <;> (simp [mul9]; ring)
      have hnum_rhs :
          mul9 (mul9 a e + mul9 b g) z + (mul9 a f + mul9 b h) =
            mul9 a (mul9 e z + f) := by
        rw [← add_zero (mul9 a (mul9 e z + f)), ← mul9_zero b, ← hgz]
        ext <;> (simp [mul9]; ring)
      simp only [hgz, ↓reduceIte, hden_rhs, hnum_rhs]
      by_cases hc : c = 0
      · simp [hc, zero_mul9]
      · have hce : mul9 c (mul9 e z + f) ≠ 0 := by
          intro h0
          rcases mul9_eq_zero _ _ h0 with hc0 | hez0
          · exact hc hc0
          · exact hez hez0
        simp only [hc, ↓reduceIte, hce]
        congr 1
        exact (div9_mul9 a c (mul9 e z + f) hc hez).symm
    · simp only [hgz, ↓reduceIte]
      have hden_eq :
          mul9 (mul9 c (mul9 (mul9 e z + f) (inv9 (mul9 g z + h))) + d) (mul9 g z + h) =
            mul9 (mul9 c e + mul9 d g) z + (mul9 c f + mul9 d h) := by
        rw [add_mul9, mul9_assoc, mul9_assoc, inv9_mul9 _ hgz, mul9_one]
        ext <;> (simp [mul9]; ring)
      have hden_iff :
          mul9 c (mul9 (mul9 e z + f) (inv9 (mul9 g z + h))) + d = 0 ↔
            mul9 (mul9 c e + mul9 d g) z + (mul9 c f + mul9 d h) = 0 := by
        constructor
        · intro h0; rw [← hden_eq, h0, zero_mul9]
        · intro h0
          rw [h0] at hden_eq
          rcases mul9_eq_zero _ _ hden_eq with h1 | h2
          · exact h1
          · exact absurd h2 hgz
      by_cases hden : mul9 (mul9 c e + mul9 d g) z + (mul9 c f + mul9 d h) = 0
      · have h1 := hden_iff.mpr hden
        simp [hden, h1]
      · have h1 : mul9 c (mul9 (mul9 e z + f) (inv9 (mul9 g z + h))) + d ≠ 0 :=
          fun h0 => hden (hden_iff.mp h0)
        simp only [hden, h1, ↓reduceIte]
        congr 1
        have hnum_eq :
            mul9 (mul9 a (mul9 (mul9 e z + f) (inv9 (mul9 g z + h))) + b) (mul9 g z + h) =
              mul9 (mul9 a e + mul9 b g) z + (mul9 a f + mul9 b h) := by
          rw [add_mul9, mul9_assoc, mul9_assoc, inv9_mul9 _ hgz, mul9_one]
          ext <;> (simp [mul9]; ring)
        rw [← hnum_eq, ← hden_eq]
        exact (div9_mul9 _ _ (mul9 g z + h) h1 hgz).symm

private lemma det_mul (a b c d e f g h : GF9) :
    mul9 (mul9 a e + mul9 b g) (mul9 c f + mul9 d h) -
        mul9 (mul9 a f + mul9 b h) (mul9 c e + mul9 d g) =
      mul9 (mul9 a d - mul9 b c) (mul9 e h - mul9 f g) := by
  ext <;> (simp [mul9]; ring)

private lemma mob_three_fixed (A B C D : GF9) (hdet : mul9 A D - mul9 B C ≠ 0)
    (x y z : Option GF9) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : mob A B C D x = x) (hy : mob A B C D y = y) (hz : mob A B C D z = z)
    (w : Option GF9) : mob A B C D w = w := by
  have hquad : ∀ s : GF9, mob A B C D (some s) = some s →
      mul9 C (mul9 s s) + mul9 (D - A) s - B = 0 := by
    intro s hs
    simp only [mob] at hs
    by_cases hden : mul9 C s + D = 0
    · simp [hden] at hs
    · simp only [hden, ↓reduceIte, Option.some.injEq] at hs
      have hmul : mul9 (mul9 (mul9 A s + B) (inv9 (mul9 C s + D))) (mul9 C s + D) =
          mul9 s (mul9 C s + D) := by rw [hs]
      rw [mul9_assoc, inv9_mul9 _ hden, mul9_one] at hmul
      have h_id :
          mul9 C (mul9 s s) + mul9 (D - A) s - B =
            mul9 s (mul9 C s + D) - (mul9 A s + B) := by
        ext <;> (simp [mul9]; ring)
      rw [h_id, hmul, sub_self]
  have hdiff : ∀ u v : GF9,
      (mul9 C (mul9 u u) + mul9 (D - A) u - B) - (mul9 C (mul9 v v) + mul9 (D - A) v - B) =
        mul9 (u - v) (mul9 C (u + v) + (D - A)) := by
    intro u v
    ext <;> (simp [mul9]; ring)
  by_cases hC : C = 0
  · have hA : A ≠ 0 := by
      intro hA0; apply hdet; simp [hC, hA0, zero_mul9, mul9_zero]
    have hD : D ≠ 0 := by
      intro hD0; apply hdet; simp [hC, hD0, mul9_zero]
    have h_two_some : ∃ u v : GF9, u ≠ v ∧ mob A B C D (some u) = some u ∧ mob A B C D (some v) = some v := by
      cases x with
      | none =>
        cases y with
        | none => exact absurd rfl hxy
        | some u =>
          cases z with
          | none => exact absurd rfl hxz
          | some v => exact ⟨u, v, fun h => hyz (congrArg some h), hy, hz⟩
      | some u =>
        cases y with
        | none =>
          cases z with
          | none => exact absurd rfl hyz
          | some v => exact ⟨u, v, fun h => hxz (congrArg some h), hx, hz⟩
        | some v => exact ⟨u, v, fun h => hxy (congrArg some h), hx, hy⟩
    rcases h_two_some with ⟨u, v, huv, hu, hv⟩
    have hQu := hquad u hu
    have hQv := hquad v hv
    have hd := hdiff u v
    rw [hQu, hQv, sub_self, hC, zero_mul9, zero_add] at hd
    rcases mul9_eq_zero _ _ hd.symm with h0 | hDA
    · exact absurd (sub_eq_zero.mp h0) huv
    · have hAD : A = D := (sub_eq_zero.mp hDA).symm
      have hB : B = 0 := by
        rw [hC, hDA, zero_mul9, zero_mul9, zero_add, zero_sub, neg_eq_zero] at hQu
        exact hQu
      cases w with
      | none => simp [mob, hC]
      | some s =>
        simp only [mob, hC, hB, hAD, zero_mul9, zero_add, add_zero, hD, ↓reduceIte]
        congr 1
        rw [mul9_comm D s, mul9_assoc, mul9_inv9 D hD, mul9_one]
  · have hnone : mob A B C D none ≠ none := by
      simp [mob, hC]
    cases x with
    | none => exact absurd hx hnone
    | some u =>
      cases y with
      | none => exact absurd hy hnone
      | some v =>
        cases z with
        | none => exact absurd hz hnone
        | some t =>
          have huv : u ≠ v := fun h => hxy (congrArg some h)
          have hvt : v ≠ t := fun h => hyz (congrArg some h)
          have hut : u ≠ t := fun h => hxz (congrArg some h)
          have hQu := hquad u hx
          have hQv := hquad v hy
          have hQt := hquad t hz
          have h1 := hdiff u v
          rw [hQu, hQv, sub_self] at h1
          have h2 := hdiff u t
          rw [hQu, hQt, sub_self] at h2
          rcases mul9_eq_zero _ _ h1.symm with h0 | huv'
          · exact absurd (sub_eq_zero.mp h0) huv
          · rcases mul9_eq_zero _ _ h2.symm with h0 | hut'
            · exact absurd (sub_eq_zero.mp h0) hut
            · have hsub : (mul9 C (u + v) + (D - A)) - (mul9 C (u + t) + (D - A)) = 0 := by
                rw [huv', hut', sub_self]
              have hCvt : mul9 C (v - t) = 0 := by
                rw [mul9_sub, mul9_add, mul9_add] at *
                rw [← hsub]
                abel
              rcases mul9_eq_zero _ _ hCvt with hC0 | hvt0
              · exact absurd hC0 hC
              · exact absurd (sub_eq_zero.mp hvt0) hvt

private lemma period_three_fixed (g : Option GF9 → Option GF9) (p : Option GF9)
    (hp : period g p = 1 ∨ period g p = 3) : g^[3] p = p := by
  dsimp [period] at hp
  cases hf : ((List.range 10).map (· + 1)).find? (fun n => decide (g^[n] p = p)) with
  | none => simp [hf] at hp
  | some k =>
    have hk : g^[k] p = p :=
      of_decide_eq_true (List.find?_some (p := fun n => decide (g^[n] p = p)) hf)
    rw [hf, Option.getD_some] at hp
    rcases hp with rfl | rfl
    · change g (g (g p)) = p
      simp only [Function.iterate_one] at hk
      rw [hk, hk, hk]
    · exact hk

private lemma period_six_not_three (g : Option GF9 → Option GF9) (p : Option GF9)
    (hp : period g p = 6) : g^[3] p ≠ p := by
  have hlist : (List.range 10).map (· + 1) = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
  dsimp [period] at hp
  rw [hlist] at hp
  intro h3
  have h3' : g (g (g p)) = p := h3
  by_cases h1 : g p = p
  · simp [List.find?_cons, h1] at hp
  · by_cases h2 : g (g p) = p
    · simp [List.find?_cons, h1, h2] at hp
    · simp [List.find?_cons, h1, h2, h3'] at hp

theorem OMA.solution : type_of% @OMA.S_mo_448792.main := by
  have hf0_type : HasType136 f0 := by
    rw [HasType136, List.perm_iff_count]
    have hmem : ∀ n ∈ points.map (period f0), n = 1 ∨ n = 3 ∨ n = 6 := by decide
    have hc1 : (points.map (period f0)).count 1 = 1 := by decide
    have hc3 : (points.map (period f0)).count 3 = 3 := by decide
    have hc6 : (points.map (period f0)).count 6 = 6 := by decide
    intro n
    by_cases h1 : n = 1
    · subst h1; rw [hc1]; decide
    · by_cases h3 : n = 3
      · subst h3; rw [hc3]; decide
      · by_cases h6 : n = 6
        · subst h6; rw [hc6]; decide
        · have hl : (points.map (period f0)).count n = 0 :=
            List.count_eq_zero.mpr (fun hm => by rcases hmem n hm with rfl | rfl | rfl <;> contradiction)
          have hr : ([1, 3, 3, 3, 6, 6, 6, 6, 6, 6] : List ℕ).count n = 0 :=
            List.count_eq_zero.mpr (by simp [h1, h3, h6])
          rw [hl, hr]
  refine ⟨hf0_type, fun a b c d hdet htype => ?_⟩
  let a2 := mul9 a a + mul9 b c
  let b2 := mul9 a b + mul9 b d
  let c2 := mul9 c a + mul9 d c
  let d2 := mul9 c b + mul9 d d
  have hdet2 : mul9 a2 d2 - mul9 b2 c2 ≠ 0 := by
    rw [det_mul]
    intro h0
    rcases mul9_eq_zero _ _ h0 with h | h <;> exact hdet h
  let A := mul9 a a2 + mul9 b c2
  let B := mul9 a b2 + mul9 b d2
  let C := mul9 c a2 + mul9 d c2
  let D := mul9 c b2 + mul9 d d2
  have hdet3 : mul9 A D - mul9 B C ≠ 0 := by
    rw [det_mul]
    intro h0
    rcases mul9_eq_zero _ _ h0 with h | h
    · exact hdet h
    · exact hdet2 h
  have hcube : ∀ p, (mob a b c d)^[3] p = mob A B C D p := by
    intro p
    change mob a b c d (mob a b c d (mob a b c d p)) = mob A B C D p
    rw [mob_comp a b c d a b c d hdet hdet p,
        mob_comp a b c d a2 b2 c2 d2 hdet hdet2 p]
  have hperm : (points.map (period (mob a b c d))).Perm [1, 3, 3, 3, 6, 6, 6, 6, 6, 6] := htype
  have h6_mem : 6 ∈ points.map (period (mob a b c d)) :=
    hperm.mem_iff.mpr (by decide)
  rcases List.mem_map.mp h6_mem with ⟨q, _, hq6⟩
  have hq_ne : mob A B C D q ≠ q := by
    rw [← hcube q]
    exact period_six_not_three (mob a b c d) q hq6
  let l := points.filter (fun p => decide (period (mob a b c d) p = 1 ∨ period (mob a b c d) p = 3))
  have hl_len : l.length = 4 := by
    have hmap :
        (points.filter (fun p => decide (period (mob a b c d) p = 1 ∨ period (mob a b c d) p = 3))).length =
          ((points.map (period (mob a b c d))).filter (fun n => decide (n = 1 ∨ n = 3))).length := by
      rw [List.filter_map]
      simp [Function.comp_def]
    rw [hmap, (hperm.filter _).length_eq]
    decide
  have hl_nodup : l.Nodup := List.Nodup.filter _ (by decide : points.Nodup)
  have hx_mem : l[0] ∈ l := List.getElem_mem (by omega)
  have hy_mem : l[1] ∈ l := List.getElem_mem (by omega)
  have hz_mem : l[2] ∈ l := List.getElem_mem (by omega)
  have hxy : l[0] ≠ l[1] := hl_nodup.getElem_inj_iff.not.mpr (by omega)
  have hyz : l[1] ≠ l[2] := hl_nodup.getElem_inj_iff.not.mpr (by omega)
  have hxz : l[0] ≠ l[2] := hl_nodup.getElem_inj_iff.not.mpr (by omega)
  have hfixed : ∀ p ∈ l, mob A B C D p = p := by
    intro p hp
    rw [← hcube p]
    apply period_three_fixed
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  exact hq_ne (mob_three_fixed A B C D hdet3 l[0] l[1] l[2] hxy hyz hxz
    (hfixed _ hx_mem) (hfixed _ hy_mem) (hfixed _ hz_mem) q)
