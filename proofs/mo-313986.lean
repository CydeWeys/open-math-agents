import OMAStatements.S_mo_313986

open scoped Classical MatrixGroups commutatorElement

namespace Mo313986Proof

open OMA.S_mo_313986

abbrev G : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def mkSL (a b c d : ZMod 3) (h : a * d - b * c = 1) : G :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

def negOne : G := mkSL 2 0 0 2 (by decide)
def iMat : G := mkSL 0 2 1 0 (by decide)
def jMat : G := mkSL 1 1 1 2 (by decide)
def kMat : G := iMat * jMat
def uMat : G := mkSL 1 1 0 1 (by decide)
def vMat : G := mkSL 1 0 1 1 (by decide)

def genStep (S : Finset G) : Finset G :=
  S ∪ S.image (uMat * ·) ∪ S.image (vMat * ·)

def allElems : Finset G := Nat.iterate genStep 5 {1}

lemma allElems_card : allElems.card = 24 := by decide

lemma card_G : Fintype.card G = 24 := by decide

lemma natCard_G : Nat.card G = 24 := by
  rw [Nat.card_eq_fintype_card, card_G]

lemma allElems_eq_univ : allElems = Finset.univ :=
  Finset.eq_univ_of_card allElems (by rw [allElems_card, card_G])

lemma mem_allElems (g : G) : g ∈ allElems := by
  rw [allElems_eq_univ]
  exact Finset.mem_univ g

abbrev Raw := Fin 3 × Fin 3 × Fin 3 × Fin 3

def toRaw (g : G) : Raw := (g 0 0, g 0 1, g 1 0, g 1 1)

lemma toRaw_injective : Function.Injective toRaw := by
  intro a b hab
  have h00 : a 0 0 = b 0 0 := congr_arg Prod.fst hab
  have h01 : a 0 1 = b 0 1 := congr_arg (fun p => p.2.1) hab
  have h10 : a 1 0 = b 1 0 := congr_arg (fun p => p.2.2.1) hab
  have h11 : a 1 1 = b 1 1 := congr_arg (fun p => p.2.2.2) hab
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

def rawMul (x y : Raw) : Raw :=
  (x.1 * y.1 + x.2.1 * y.2.2.1,
   x.1 * y.2.1 + x.2.1 * y.2.2.2,
   x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1,
   x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

def rawInv (x : Raw) : Raw := (x.2.2.2, -x.2.1, -x.2.2.1, x.1)

lemma toRaw_mul (x y : G) : toRaw (x * y) = rawMul (toRaw x) (toRaw y) := by
  have h00 : (x * y) 0 0 = x 0 0 * y 0 0 + x 0 1 * y 1 0 := by
    change (x.1 * y.1) 0 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : (x * y) 0 1 = x 0 0 * y 0 1 + x 0 1 * y 1 1 := by
    change (x.1 * y.1) 0 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h10 : (x * y) 1 0 = x 1 0 * y 0 0 + x 1 1 * y 1 0 := by
    change (x.1 * y.1) 1 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h11 : (x * y) 1 1 = x 1 0 * y 0 1 + x 1 1 * y 1 1 := by
    change (x.1 * y.1) 1 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [toRaw, rawMul, h00, h01, h10, h11]
  rfl

def invM (g : G) : G :=
  mkSL (g 1 1) (-g 0 1) (-g 1 0) (g 0 0) (by
    have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact g.2
    linear_combination h)

lemma inv_eq_invM (g : G) : g⁻¹ = invM g := by
  refine inv_eq_of_mul_eq_one_left ?_
  ext i j
  change ((invM g).1 * g.1) i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j
  have h : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.2
  fin_cases i <;> fin_cases j <;> simp [invM, mkSL, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

lemma toRaw_inv (g : G) : toRaw g⁻¹ = rawInv (toRaw g) := by
  rw [inv_eq_invM]
  rfl

def rawQ8 : List Raw :=
  [(1,0,0,1), (2,0,0,2), (0,2,1,0), (0,1,2,0),
   (1,1,1,2), (2,2,2,1), (2,1,1,1), (1,2,2,2)]

def rawList : List Raw :=
  [(0, 1, 2, 0), (0, 1, 2, 1), (0, 1, 2, 2), (0, 2, 1, 0), (0, 2, 1, 1), (0, 2, 1, 2),
   (1, 0, 0, 1), (1, 0, 1, 1), (1, 0, 2, 1), (1, 1, 0, 1), (1, 1, 1, 2), (1, 1, 2, 0),
   (1, 2, 0, 1), (1, 2, 1, 0), (1, 2, 2, 2), (2, 0, 0, 2), (2, 0, 1, 2), (2, 0, 2, 2),
   (2, 1, 0, 2), (2, 1, 1, 1), (2, 1, 2, 0), (2, 2, 0, 2), (2, 2, 1, 0), (2, 2, 2, 1)]

lemma rawList_nodup : rawList.Nodup := by decide
lemma rawList_length : rawList.length = 24 := by decide

lemma toRaw_mem_rawList (g : G) : toRaw g ∈ rawList := by
  have hdet : (g 0 0 : Fin 3) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.2
  exact (by decide : ∀ a b c d : Fin 3, a * d - b * c = 1 → (a, b, c, d) ∈ rawList)
    (g 0 0) (g 0 1) (g 1 0) (g 1 1) hdet

lemma image_toRaw_univ : Finset.univ.image toRaw = rawList.toFinset := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨g, _, rfl⟩
    exact List.mem_toFinset.mpr (toRaw_mem_rawList g)
  · rw [Finset.card_image_of_injective _ toRaw_injective, Finset.card_univ, card_G,
      List.toFinset_card_of_nodup rawList_nodup, rawList_length]

def Q8set : Finset G :=
  {1, negOne, iMat, negOne * iMat, jMat, negOne * jMat, kMat, negOne * kMat}

lemma Q8_one_mem : (1 : G) ∈ Q8set := by decide
lemma Q8_mul_mem : ∀ a ∈ Q8set, ∀ b ∈ Q8set, a * b ∈ Q8set := by decide
lemma Q8_inv_mem : ∀ a ∈ Q8set, a⁻¹ ∈ Q8set := by decide

def Q8 : Subgroup G where
  carrier := (Q8set : Set G)
  one_mem' := Q8_one_mem
  mul_mem' ha hb := Q8_mul_mem _ ha _ hb
  inv_mem' ha := Q8_inv_mem _ ha

lemma mem_Q8set_iff_raw (g : G) : g ∈ Q8set ↔ toRaw g ∈ rawQ8 := by
  constructor
  · intro hg
    simp only [Q8set, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hr
    have hsub : ∀ r ∈ rawQ8, ∃ x ∈ Q8set, toRaw x = r := by decide
    obtain ⟨x, hx, hxr⟩ := hsub (toRaw g) hr
    rwa [← toRaw_injective hxr]

lemma Q8_card : Nat.card Q8 = 8 := by
  have h1 : Nat.card Q8 = Nat.card Q8set := rfl
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

def Zset : Finset G := {1, negOne}

def Zsub : Subgroup G where
  carrier := (Zset : Set G)
  one_mem' := by decide
  mul_mem' ha hb := (by decide : ∀ a ∈ Zset, ∀ b ∈ Zset, a * b ∈ Zset) _ ha _ hb
  inv_mem' ha := (by decide : ∀ a ∈ Zset, a⁻¹ ∈ Zset) _ ha

lemma comm_raw_mem_rawQ8 : ∀ g ∈ rawList, ∀ h ∈ rawList,
    rawMul (rawMul (rawMul g h) (rawInv g)) (rawInv h) ∈ rawQ8 := by
  intro g hg
  simp only [rawList, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma G_solvable : Group.IsSolvable G := by
  have h1 : derivedSeries G 1 ≤ Q8 := by
    rw [derivedSeries_one]
    refine Subgroup.commutator_le.mpr fun g _ h _ => ?_
    change ⁅g, h⁆ ∈ Q8set
    rw [mem_Q8set_iff_raw, commutatorElement_def, toRaw_mul, toRaw_mul, toRaw_mul, toRaw_inv,
      toRaw_inv]
    exact comm_raw_mem_rawQ8 (toRaw g) (toRaw_mem_rawList g) (toRaw h) (toRaw_mem_rawList h)
  have h2 : derivedSeries G 2 ≤ Zsub := by
    rw [derivedSeries_succ]
    refine (Subgroup.commutator_mono h1 h1).trans ?_
    refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
    exact (by decide : ∀ a ∈ Q8set, ∀ b ∈ Q8set, ⁅a, b⁆ ∈ Zset) a ha b hb
  have h3 : derivedSeries G 3 = ⊥ := by
    rw [← le_bot_iff, derivedSeries_succ]
    refine (Subgroup.commutator_mono h2 h2).trans ?_
    refine Subgroup.commutator_le.mpr fun a ha b hb => ?_
    exact (by decide : ∀ a ∈ Zset, ∀ b ∈ Zset, ⁅a, b⁆ = 1) a ha b hb
  exact ⟨⟨3, h3⟩⟩

lemma derivedSeries_two_ne_bot : derivedSeries G 2 ≠ ⊥ := by
  let g1 : G := mkSL 0 1 2 1 (by decide)
  let h1 : G := mkSL 0 1 2 2 (by decide)
  let g2 : G := mkSL 0 1 2 0 (by decide)
  let h2 : G := mkSL 1 1 2 0 (by decide)
  have hi_eq : ⁅g1, h1⁆ = iMat := by decide
  have hj_eq : ⁅g2, h2⁆ = jMat := by decide
  have hij_eq : ⁅iMat, jMat⁆ = negOne := by decide
  have hneg_ne : negOne ≠ 1 := by decide
  have hi_mem : iMat ∈ derivedSeries G 1 := by
    rw [← hi_eq, derivedSeries_one]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g1) (Subgroup.mem_top h1)
  have hj_mem : jMat ∈ derivedSeries G 1 := by
    rw [← hj_eq, derivedSeries_one]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g2) (Subgroup.mem_top h2)
  have hneg_mem : negOne ∈ derivedSeries G 2 := by
    rw [← hij_eq, derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator hi_mem hj_mem
  intro hbot
  rw [hbot] at hneg_mem
  exact hneg_ne (Subgroup.mem_bot.mp hneg_mem)

-- Degree 1 in mcd G
lemma one_mem_mcd : (1 : ℂ) ∈ mcd G := by
  let χ : G → ℂ := fun _ => 1
  have hirr : IsIrrChar χ := by
    refine ⟨ℂ, inferInstance, inferInstance, inferInstance,
      Representation.trivial ℂ G ℂ, ?_, ?_⟩
    · have hbot_ne_top : (⊥ : Subrepresentation (Representation.trivial ℂ G ℂ)) ≠ ⊤ := by
        intro h
        have he : (1 : ℂ) ∈ (⊤ : Subrepresentation (Representation.trivial ℂ G ℂ)) := trivial
        rw [← h] at he
        change (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) at he
        have h10 : (1 : ℂ) = 0 := (Submodule.mem_bot ℂ).mp he
        exact one_ne_zero h10
      have : Nontrivial (Subrepresentation (Representation.trivial ℂ G ℂ)) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
      refine { eq_bot_or_eq_top := fun W => ?_ }
      by_cases hW : W = ⊥
      · exact Or.inl hW
      · right
        have hW_sub : W.toSubmodule ≠ ⊥ := fun h => hW (Subrepresentation.toSubmodule_injective h)
        obtain ⟨z, hz_mem, hz_ne⟩ := (Submodule.ne_bot_iff W.toSubmodule).mp hW_sub
        apply Subrepresentation.toSubmodule_injective
        ext w
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        change w ∈ W.toSubmodule
        have hw : w = (w * z⁻¹) • z := by simp [smul_eq_mul, hz_ne]
        rw [hw]
        exact W.toSubmodule.smul_mem _ hz_mem
    · ext g
      simp [Representation.character, Representation.trivial, χ]
  have hmon : IsMonomial χ := by
    refine ⟨⊤, 1, ?_⟩
    ext g
    have hcard_top : Nat.card (⊤ : Subgroup G) = 24 := by rw [Subgroup.card_top, natCard_G]
    rw [indChar, hcard_top, finsum_eq_sum_of_fintype]
    simp [χ, card_G]
  exact ⟨χ, hirr, hmon, rfl⟩

-- P^1(F_3) action for the 3-dimensional irreducible monomial character
def pts : Fin 4 → (Fin 2 → ZMod 3) :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, 2]]

def act (g : G) (a : Fin 4) : Fin 4 :=
  let v := Matrix.mulVec g.1 (pts a)
  if v 1 = 0 then 0
  else if v 0 = 0 then 1
  else if v 0 = v 1 then 2
  else 3

def rawAct (r : Raw) (a : Fin 4) : Fin 4 :=
  let px : Fin 3 := match a with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 1
  let py : Fin 3 := match a with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2
  let vx : Fin 3 := r.1 * px + r.2.1 * py
  let vy : Fin 3 := r.2.2.1 * px + r.2.2.2 * py
  if vy = 0 then 0 else if vx = 0 then 1 else if vx = vy then 2 else 3

lemma act_eq_rawAct (g : G) (a : Fin 4) : act g a = rawAct (toRaw g) a := by
  have hmv0 : (Matrix.mulVec g.1 (pts a)) 0 = g 0 0 * pts a 0 + g 0 1 * pts a 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmv1 : (Matrix.mulVec g.1 (pts a)) 1 = g 1 0 * pts a 0 + g 1 1 * pts a 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hall : ∀ (a0 a1 a2 a3 : ZMod 3) (k : Fin 4),
      (let vx := a0 * pts k 0 + a1 * pts k 1
       let vy := a2 * pts k 0 + a3 * pts k 1
       if vy = 0 then (0 : Fin 4) else if vx = 0 then 1 else if vx = vy then 2 else 3) =
      rawAct (a0, a1, a2, a3) k := by
    intro a0 a1
    fin_cases a0 <;> fin_cases a1 <;> decide
  dsimp only [act, toRaw]
  rw [hmv0, hmv1]
  exact hall (g 0 0) (g 0 1) (g 1 0) (g 1 1) a

lemma act_one (a : Fin 4) : act 1 a = a := by
  rw [act_eq_rawAct]
  have h1 : toRaw (1 : G) = (1, 0, 0, 1) := by
    ext <;> simp [toRaw] <;> rfl
  rw [h1]
  revert a
  decide

lemma rawAct_mul : ∀ g ∈ rawList, ∀ h ∈ rawList, ∀ a : Fin 4,
    rawAct (rawMul g h) a = rawAct g (rawAct h a) := by
  intro g hg
  simp only [rawList, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma act_mul (g h : G) (a : Fin 4) : act (g * h) a = act g (act h a) := by
  rw [act_eq_rawAct, toRaw_mul, act_eq_rawAct, act_eq_rawAct]
  exact rawAct_mul (toRaw g) (toRaw_mem_rawList g) (toRaw h) (toRaw_mem_rawList h) a

lemma act_inv_act (g : G) (a : Fin 4) : act g⁻¹ (act g a) = a := by
  rw [← act_mul g⁻¹ g a, inv_mul_cancel, act_one]

lemma act_act_inv (g : G) (a : Fin 4) : act g (act g⁻¹ a) = a := by
  rw [← act_mul g g⁻¹ a, mul_inv_cancel, act_one]

def sum4 : (Fin 4 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := v 0 + v 1 + v 2 + v 3
  map_add' u v := by simp; ring
  map_smul' c u := by simp; ring

def V3sub : Submodule ℂ (Fin 4 → ℂ) := LinearMap.ker sum4

abbrev V3 : Type := V3sub

lemma mem_V3_iff (v : Fin 4 → ℂ) : v ∈ V3sub ↔ v 0 + v 1 + v 2 + v 3 = 0 := Iff.rfl

def perm4 (g : G) (v : Fin 4 → ℂ) : Fin 4 → ℂ := fun a => v (act g⁻¹ a)

lemma perm4_mem_V3 (g : G) {v : Fin 4 → ℂ} (hv : v ∈ V3sub) : perm4 g v ∈ V3sub := by
  rw [mem_V3_iff] at hv ⊢
  have hbij : Function.Bijective (act g⁻¹) :=
    Function.bijective_iff_has_inverse.mpr ⟨act g, act_act_inv g, act_inv_act g⟩
  have hsum : ∑ a : Fin 4, v (act g⁻¹ a) = ∑ a : Fin 4, v a :=
    Fintype.sum_bijective (act g⁻¹) hbij _ _ fun _ => rfl
  simp_rw [Fin.sum_univ_four] at hsum
  exact hsum.trans hv

noncomputable def rho3 : Representation ℂ G V3 where
  toFun g :=
    { toFun := fun v => ⟨perm4 g v.1, perm4_mem_V3 g v.2⟩
      map_add' := fun u v => by ext a; rfl
      map_smul' := fun c v => by ext a; rfl }
  map_one' := by
    ext v a
    simp [perm4, act_one]
  map_mul' g h := by
    ext v a
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, perm4, mul_inv_rev]
    rw [act_mul h⁻¹ g⁻¹ a]

def eVec (k : Fin 3) (a : Fin 4) : ℤ :=
  match k, a with
  | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => -1 | 0, 3 => -1
  | 1, 0 => 1 | 1, 1 => -1 | 1, 2 => 1 | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => -1 | 2, 3 => 1

def eV3 (k : Fin 3) : V3 :=
  ⟨fun a => (eVec k a : ℂ), by
    fin_cases k <;> simp [mem_V3_iff, eVec]⟩

lemma rho3_irred : rho3.IsIrreducible := by
  unfold Representation.IsIrreducible
  have hbot_ne_top : (⊥ : Subrepresentation rho3) ≠ ⊤ := by
    intro h
    have he : eV3 0 ∈ (⊤ : Subrepresentation rho3) := trivial
    rw [← h] at he
    change eV3 0 ∈ (⊥ : Submodule ℂ V3) at he
    have h0 : eV3 0 = 0 := (Submodule.mem_bot ℂ).mp he
    have := congr_arg (fun v : V3 => v.1 0) h0
    simp [eV3, eVec] at this
  have : Nontrivial (Subrepresentation rho3) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  refine { eq_bot_or_eq_top := fun W => ?_ }
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    have hW_sub : W.toSubmodule ≠ ⊥ := fun h => hW (Subrepresentation.toSubmodule_injective h)
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff W.toSubmodule).mp hW_sub
    have hi_act : act iMat⁻¹ = ![1, 0, 3, 2] := by
      funext a; rw [act_eq_rawAct, toRaw_inv]; revert a; decide
    have hj_act : act jMat⁻¹ = ![2, 3, 0, 1] := by
      funext a; rw [act_eq_rawAct, toRaw_inv]; revert a; decide
    have hk_act : act kMat⁻¹ = ![3, 2, 1, 0] := by
      funext a; rw [act_eq_rawAct, toRaw_inv]; revert a; decide
    have hu_act : act uMat⁻¹ = ![0, 3, 1, 2] := by
      funext a; rw [act_eq_rawAct, toRaw_inv]; revert a; decide
    let c0 : ℂ := v.1 0 + v.1 1 - v.1 2 - v.1 3
    let c1 : ℂ := v.1 0 - v.1 1 + v.1 2 - v.1 3
    let c2 : ℂ := v.1 0 - v.1 1 - v.1 2 + v.1 3
    have hv_sum : v.1 0 + v.1 1 + v.1 2 + v.1 3 = 0 := v.2
    have hc0_mem : c0 • eV3 0 ∈ W.toSubmodule := by
      have hlin : c0 • eV3 0 = v + rho3 iMat v - rho3 jMat v - rho3 kMat v := by
        ext a
        fin_cases a <;> simp [c0, eV3, eVec, rho3, perm4, hi_act, hj_act, hk_act] <;> ring
      rw [hlin]
      exact W.toSubmodule.sub_mem (W.toSubmodule.sub_mem
        (W.toSubmodule.add_mem hv_mem (W.apply_mem_toSubmodule iMat hv_mem))
        (W.apply_mem_toSubmodule jMat hv_mem)) (W.apply_mem_toSubmodule kMat hv_mem)
    have hc1_mem : c1 • eV3 1 ∈ W.toSubmodule := by
      have hlin : c1 • eV3 1 = v - rho3 iMat v + rho3 jMat v - rho3 kMat v := by
        ext a
        fin_cases a <;> simp [c1, eV3, eVec, rho3, perm4, hi_act, hj_act, hk_act] <;> ring
      rw [hlin]
      exact W.toSubmodule.sub_mem (W.toSubmodule.add_mem
        (W.toSubmodule.sub_mem hv_mem (W.apply_mem_toSubmodule iMat hv_mem))
        (W.apply_mem_toSubmodule jMat hv_mem)) (W.apply_mem_toSubmodule kMat hv_mem)
    have hc2_mem : c2 • eV3 2 ∈ W.toSubmodule := by
      have hlin : c2 • eV3 2 = v - rho3 iMat v - rho3 jMat v + rho3 kMat v := by
        ext a
        fin_cases a <;> simp [c2, eV3, eVec, rho3, perm4, hi_act, hj_act, hk_act] <;> ring
      rw [hlin]
      exact W.toSubmodule.add_mem (W.toSubmodule.sub_mem
        (W.toSubmodule.sub_mem hv_mem (W.apply_mem_toSubmodule iMat hv_mem))
        (W.apply_mem_toSubmodule jMat hv_mem)) (W.apply_mem_toSubmodule kMat hv_mem)
    have hv4 : (4 : ℂ) • v = c0 • eV3 0 + c1 • eV3 1 + c2 • eV3 2 := by
      ext a
      fin_cases a <;> simp [c0, c1, c2, eV3, eVec] <;> linear_combination hv_sum
    have hne_zero : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rcases hcon with ⟨h0, h1, h2⟩
      rw [h0, h1, h2, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hv4
      have : v = 0 := (smul_eq_zero_iff_right (by norm_num : (4 : ℂ) ≠ 0)).mp hv4
      exact hv_ne this
    have hu0 : rho3 uMat (eV3 0) = eV3 1 := by
      ext a; fin_cases a <;> simp [eV3, eVec, rho3, perm4, hu_act]
    have hu1 : rho3 uMat (eV3 1) = eV3 2 := by
      ext a; fin_cases a <;> simp [eV3, eVec, rho3, perm4, hu_act]
    have hu2 : rho3 uMat (eV3 2) = eV3 0 := by
      ext a; fin_cases a <;> simp [eV3, eVec, rho3, perm4, hu_act]
    have he0_or : eV3 0 ∈ W.toSubmodule ∨ eV3 1 ∈ W.toSubmodule ∨ eV3 2 ∈ W.toSubmodule := by
      rcases hne_zero with h0 | h1 | h2
      · left; simpa [h0] using W.toSubmodule.smul_mem c0⁻¹ hc0_mem
      · right; left; simpa [h1] using W.toSubmodule.smul_mem c1⁻¹ hc1_mem
      · right; right; simpa [h2] using W.toSubmodule.smul_mem c2⁻¹ hc2_mem
    have he_all : eV3 0 ∈ W.toSubmodule ∧ eV3 1 ∈ W.toSubmodule ∧ eV3 2 ∈ W.toSubmodule := by
      rcases he0_or with h0 | h1 | h2
      · have h1 : eV3 1 ∈ W.toSubmodule := hu0 ▸ W.apply_mem_toSubmodule uMat h0
        have h2 : eV3 2 ∈ W.toSubmodule := hu1 ▸ W.apply_mem_toSubmodule uMat h1
        exact ⟨h0, h1, h2⟩
      · have h2 : eV3 2 ∈ W.toSubmodule := hu1 ▸ W.apply_mem_toSubmodule uMat h1
        have h0 : eV3 0 ∈ W.toSubmodule := hu2 ▸ W.apply_mem_toSubmodule uMat h2
        exact ⟨h0, h1, h2⟩
      · have h0 : eV3 0 ∈ W.toSubmodule := hu2 ▸ W.apply_mem_toSubmodule uMat h2
        have h1 : eV3 1 ∈ W.toSubmodule := hu0 ▸ W.apply_mem_toSubmodule uMat h0
        exact ⟨h0, h1, h2⟩
    apply Subrepresentation.toSubmodule_injective
    ext w
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    let d0 : ℂ := w.1 0 + w.1 1 - w.1 2 - w.1 3
    let d1 : ℂ := w.1 0 - w.1 1 + w.1 2 - w.1 3
    let d2 : ℂ := w.1 0 - w.1 1 - w.1 2 + w.1 3
    have hw4 : w = (1 / 4 : ℂ) • (d0 • eV3 0 + d1 • eV3 1 + d2 • eV3 2) := by
      ext a
      have hw_sum : w.1 0 + w.1 1 + w.1 2 + w.1 3 = 0 := w.2
      fin_cases a <;> simp [d0, d1, d2, eV3, eVec] <;> linear_combination hw_sum / 4
    change w ∈ W.toSubmodule
    rw [hw4]
    exact W.toSubmodule.smul_mem _ (W.toSubmodule.add_mem
      (W.toSubmodule.add_mem (W.toSubmodule.smul_mem _ he_all.1)
        (W.toSubmodule.smul_mem _ he_all.2.1))
      (W.toSubmodule.smul_mem _ he_all.2.2))

noncomputable def V3Equiv : V3 ≃ₗ[ℂ] (Fin 3 → ℂ) where
  toFun v k := match k with
    | 0 => (v.1 0 + v.1 1 - v.1 2 - v.1 3) / 4
    | 1 => (v.1 0 - v.1 1 + v.1 2 - v.1 3) / 4
    | 2 => (v.1 0 - v.1 1 - v.1 2 + v.1 3) / 4
  map_add' u v := by
    ext k; fin_cases k <;> simp <;> ring
  map_smul' c v := by
    ext k; fin_cases k <;> simp <;> ring
  invFun c := c 0 • eV3 0 + c 1 • eV3 1 + c 2 • eV3 2
  left_inv v := by
    ext a
    have hv_sum : v.1 0 + v.1 1 + v.1 2 + v.1 3 = 0 := v.2
    fin_cases a <;> simp [eV3, eVec] <;> linear_combination -hv_sum / 4
  right_inv c := by
    ext k
    fin_cases k <;> simp [eV3, eVec] <;> ring

noncomputable def basisV3 : Module.Basis (Fin 3) ℂ V3 := Module.Basis.ofEquivFun V3Equiv

lemma basisV3_apply (k : Fin 3) : basisV3 k = eV3 k := by
  rw [basisV3, Module.Basis.coe_ofEquivFun]
  ext a
  fin_cases k <;> simp [V3Equiv, eV3, eVec]

def traceInt (f : Fin 4 → Fin 4) : ℤ :=
  (eVec 0 (f 0) + eVec 0 (f 1) - eVec 0 (f 2) - eVec 0 (f 3)) +
  (eVec 1 (f 0) - eVec 1 (f 1) + eVec 1 (f 2) - eVec 1 (f 3)) +
  (eVec 2 (f 0) - eVec 2 (f 1) - eVec 2 (f 2) + eVec 2 (f 3))

lemma rho3_character_eq (g : G) :
    rho3.character g = (traceInt (act g⁻¹) : ℂ) / 4 := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ basisV3 (rho3 g)]
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, basisV3,
    Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun]
  have h0 : V3Equiv.symm (Pi.single 0 1) = eV3 0 := by
    ext a; simp [V3Equiv, eV3, eVec]
  have h1 : V3Equiv.symm (Pi.single 1 1) = eV3 1 := by
    ext a; simp [V3Equiv, eV3, eVec]
  have h2 : V3Equiv.symm (Pi.single 2 1) = eV3 2 := by
    ext a; simp [V3Equiv, eV3, eVec]
  have hrho : ∀ (k : Fin 3) (a : Fin 4), (rho3 g (eV3 k)).1 a = (eVec k (act g⁻¹ a) : ℂ) :=
    fun _ _ => rfl
  rw [h0, h1, h2]
  simp only [V3Equiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hrho, traceInt]
  push_cast
  ring

def psi1Val (g : G) : ℤ :=
  if g ∈ ({1, negOne, iMat, negOne * iMat} : Finset G) then 1 else -1

lemma psi1Val_mul : ∀ a ∈ Q8set, ∀ b ∈ Q8set, psi1Val (a * b) = psi1Val a * psi1Val b := by
  decide

noncomputable def psi1 : Q8 →* ℂˣ where
  toFun a := if psi1Val a.1 = 1 then 1 else -1
  map_one' := by
    have : psi1Val (1 : G) = 1 := by decide
    simp [this]
  map_mul' a b := by
    have hm := psi1Val_mul a.1 a.2 b.1 b.2
    have ha : psi1Val a.1 = 1 ∨ psi1Val a.1 = -1 := by
      dsimp [psi1Val]; split_ifs <;> simp
    have hb : psi1Val b.1 = 1 ∨ psi1Val b.1 = -1 := by
      dsimp [psi1Val]; split_ifs <;> simp
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [ha, hb, hm]

lemma indChar_Q8_psi1_eq (g : G) :
    indChar Q8 psi1 g =
      ((∑ x ∈ allElems, if x⁻¹ * g * x ∈ Q8set then psi1Val (x⁻¹ * g * x) else 0 : ℤ) : ℂ) / 8 := by
  rw [indChar, Q8_card, finsum_eq_sum_of_fintype, ← allElems_eq_univ]
  rw [div_eq_inv_mul]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x⁻¹ * g * x ∈ Q8set
  · have hx' : x⁻¹ * g * x ∈ Q8 := hx
    rw [dif_pos hx', if_pos hx]
    have hv : psi1Val (x⁻¹ * g * x) = 1 ∨ psi1Val (x⁻¹ * g * x) = -1 := by
      dsimp [psi1Val]; split_ifs <;> simp
    rcases hv with hv | hv <;> simp [psi1, hv]
  · have hx' : x⁻¹ * g * x ∉ Q8 := hx
    rw [dif_neg hx', if_neg hx]

def rawPsi1 (r : Raw) : ℤ :=
  if r ∈ [(1,0,0,1), (2,0,0,2), (0,2,1,0), (0,1,2,0)] then 1 else -1

lemma psi1Val_eq_raw (g : G) : psi1Val g = rawPsi1 (toRaw g) := by
  dsimp [psi1Val]
  split_ifs with h
  · have hsub : g = 1 ∨ g = negOne ∨ g = iMat ∨ g = negOne * iMat := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using h
    rcases hsub with rfl | rfl | rfl | rfl <;> decide
  · have hnot : toRaw g ∉ [(1,0,0,1), (2,0,0,2), (0,2,1,0), (0,1,2,0)] := by
      intro hm
      have h4 : ∀ r ∈ ([(1,0,0,1), (2,0,0,2), (0,2,1,0), (0,1,2,0)] : List Raw),
          ∃ x ∈ ({1, negOne, iMat, negOne * iMat} : Finset G), toRaw x = r := by decide
      obtain ⟨x, hx, hxr⟩ := h4 (toRaw g) hm
      exact h ((toRaw_injective hxr) ▸ hx)
    simp [rawPsi1, hnot]

lemma traceInt_eq_indSum_raw : ∀ g ∈ rawList,
    (rawList.map fun x =>
      if rawMul (rawMul (rawInv x) g) x ∈ rawQ8 then
        rawPsi1 (rawMul (rawMul (rawInv x) g) x)
      else 0).sum =
      2 * traceInt (rawAct (rawInv g)) := by
  intro g hg
  simp only [rawList, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma traceInt_eq_indSum (g : G) :
    (∑ x ∈ allElems, if x⁻¹ * g * x ∈ Q8set then psi1Val (x⁻¹ * g * x) else 0) =
      2 * traceInt (act g⁻¹) := by
  rw [allElems_eq_univ]
  have hterm : ∀ x : G,
      (if x⁻¹ * g * x ∈ Q8set then psi1Val (x⁻¹ * g * x) else 0) =
        (fun r : Raw => if rawMul (rawMul (rawInv r) (toRaw g)) r ∈ rawQ8 then
          rawPsi1 (rawMul (rawMul (rawInv r) (toRaw g)) r) else 0) (toRaw x) := by
    intro x
    have hconj : toRaw (x⁻¹ * g * x) = rawMul (rawMul (rawInv (toRaw x)) (toRaw g)) (toRaw x) := by
      rw [toRaw_mul, toRaw_mul, toRaw_inv]
    simp only [mem_Q8set_iff_raw, psi1Val_eq_raw, hconj]
  simp_rw [hterm]
  rw [← Finset.sum_image (f := fun r : Raw =>
      if rawMul (rawMul (rawInv r) (toRaw g)) r ∈ rawQ8 then
        rawPsi1 (rawMul (rawMul (rawInv r) (toRaw g)) r) else 0)
    (fun _ _ _ _ h => toRaw_injective h)]
  rw [image_toRaw_univ, List.sum_toFinset _ rawList_nodup]
  have hact : act g⁻¹ = rawAct (rawInv (toRaw g)) := by
    funext a
    rw [act_eq_rawAct, toRaw_inv]
  rw [hact]
  exact traceInt_eq_indSum_raw (toRaw g) (toRaw_mem_rawList g)

lemma three_mem_mcd : (3 : ℂ) ∈ mcd G := by
  refine ⟨rho3.character, ⟨V3, inferInstance, inferInstance, ?_, rho3, rho3_irred, rfl⟩, ?_, ?_⟩
  · exact Module.Basis.finiteDimensional_of_finite basisV3
  · refine ⟨Q8, psi1, ?_⟩
    ext g
    rw [rho3_character_eq, indChar_Q8_psi1_eq, traceInt_eq_indSum g]
    push_cast
    ring
  · have hact1 : act (1 : G)⁻¹ = id := funext fun a => by rw [inv_one, act_one]; rfl
    have h1 : traceInt (act (1 : G)⁻¹) = 12 := by
      rw [hact1]
      decide
    rw [rho3_character_eq, h1]
    norm_num

-- Upper bound: every element of mcd G is 1 or 3
lemma finrank_FDRep_hom_self {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) [hρ : ρ.IsIrreducible] :
    Module.finrank ℂ (FDRep.of ρ ⟶ FDRep.of ρ) = 1 := by
  let R : Rep ℂ G := (CategoryTheory.forget₂ (FDRep ℂ G) (Rep ℂ G)).obj (FDRep.of ρ)
  have hρeq : R.ρ = ρ := FDRep.forget₂_ρ (FDRep.of ρ)
  have : R.ρ.IsIrreducible := hρeq ▸ hρ
  have : FiniteDimensional ℂ R := (inferInstance : FiniteDimensional ℂ V)
  let e1 := (FDRep.forget₂HomLinearEquiv (FDRep.of ρ) (FDRep.of ρ)).symm
  let e2 : (R ⟶ R) ≃ₗ[ℂ] Representation.IntertwiningMap R.ρ R.ρ :=
    { toFun := fun f => f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => Rep.ofHom f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [(e1.trans e2).finrank_eq, Representation.IsIrreducible.finrank_intertwiningMap_self]

lemma char_norm_sq_sum {χ : G → ℂ} (hirr : IsIrrChar χ) (hinv : ∀ g, χ g⁻¹ = star (χ g)) :
    ∑ g : G, ‖χ g‖ ^ 2 = 24 := by
  obtain ⟨V, _, _, _, ρ, hρ, rfl⟩ := hirr
  have := hρ
  have := invertibleOfNonzero (by rw [natCard_G]; norm_num : (Nat.card G : ℂ) ≠ 0)
  have hsc := FDRep.scalar_product_char_eq_finrank_equivariant (FDRep.of ρ) (FDRep.of ρ)
  rw [finrank_FDRep_hom_self ρ, natCard_G] at hsc
  have hsum_c : ∑ g : G, (FDRep.of ρ).character g * (FDRep.of ρ).character g⁻¹ = 24 := by
    have hmul := congr_arg ((24 : ℂ) * ·) hsc
    simpa [mul_assoc] using hmul
  have hsum_eq : ∑ g : G, ρ.character g * star (ρ.character g) = 24 := by
    refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) hsum_c
    rw [← hinv g]
    rfl
  have hre : (∑ g : G, ρ.character g * star (ρ.character g)).re = 24 := by
    rw [hsum_eq]; norm_num
  rw [Complex.re_sum] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma units_norm_one_of_finite {H : Type} [Group H] [Finite H] (ψ : H →* ℂˣ) (h : H) :
    ‖(ψ h : ℂ)‖ = 1 := by
  have := Fintype.ofFinite H
  have hpow : (ψ h : ℂ) ^ Fintype.card H = 1 := by
    have hp : ψ h ^ Fintype.card H = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    rw [← Units.val_pow_eq_pow_val, hp, Units.val_one]
  have hnorm : ‖(ψ h : ℂ)‖ ^ Fintype.card H = 1 ^ Fintype.card H := by
    rw [← norm_pow, hpow, norm_one, one_pow]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one Fintype.card_ne_zero).mp hnorm

lemma indChar_inv (H : Subgroup G) (ψ : H →* ℂˣ) (g : G) :
    indChar H ψ g⁻¹ = star (indChar H ψ g) := by
  simp only [indChar, star_mul, Complex.star_def]
  rw [mul_comm ((starRingEnd ℂ) (∑ᶠ x : G, _))]
  have hreal : (starRingEnd ℂ) ((Nat.card H : ℂ)⁻¹) = (Nat.card H : ℂ)⁻¹ := by simp
  rw [hreal]
  congr 1
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have heq : (x⁻¹ * g⁻¹ * x ∈ H) ↔ (x⁻¹ * g * x ∈ H) := by
    have hinv_el : (x⁻¹ * g⁻¹ * x)⁻¹ = x⁻¹ * g * x := by group
    exact ⟨fun h => hinv_el ▸ H.inv_mem h, fun h => by
      have : (x⁻¹ * g * x)⁻¹ = x⁻¹ * g⁻¹ * x := by group
      exact this ▸ H.inv_mem h⟩
  by_cases hx : x⁻¹ * g * x ∈ H
  · have hx' : x⁻¹ * g⁻¹ * x ∈ H := heq.mpr hx
    rw [dif_pos hx', dif_pos hx]
    have hinv_el : (⟨x⁻¹ * g⁻¹ * x, hx'⟩ : H) = (⟨x⁻¹ * g * x, hx⟩ : H)⁻¹ := by
      ext1; simp; group
    rw [hinv_el, map_inv, Units.val_inv_eq_inv_val]
    let w : ℂ := (ψ ⟨x⁻¹ * g * x, hx⟩ : ℂ)
    have hn1 : ‖w‖ = 1 := units_norm_one_of_finite ψ _
    have hw_mul : w * star w = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn1]
      norm_num
    exact inv_eq_of_mul_eq_one_right hw_mul
  · have hx' : x⁻¹ * g⁻¹ * x ∉ H := fun h => hx (heq.mp h)
    rw [dif_neg hx', dif_neg hx, map_zero]

lemma negOne_mul_comm (x : G) : negOne * x = x * negOne := by
  ext i j
  change (negOne.1 * x.1) i j = (x.1 * negOne.1) i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, negOne, mkSL]
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma negOne_central (x : G) : x⁻¹ * negOne * x = negOne := by
  rw [mul_assoc, negOne_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

lemma order_two_unique (g : G) (hg : g ^ 2 = 1) : g = 1 ∨ g = negOne := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.2
  have hsq : g * g = 1 := by simpa [sq] using hg
  have h00 : g 0 0 * g 0 0 + g 0 1 * g 1 0 = 1 := by
    have := congr_arg (fun m : G => m 0 0) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : g 0 0 * g 0 1 + g 0 1 * g 1 1 = 0 := by
    have := congr_arg (fun m : G => m 0 1) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : g 1 0 * g 0 0 + g 1 1 * g 1 0 = 0 := by
    have := congr_arg (fun m : G => m 1 0) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : g 1 0 * g 0 1 + g 1 1 * g 1 1 = 1 := by
    have := congr_arg (fun m : G => m 1 1) hsq
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have hscalar : ∀ a b c d : ZMod 3,
      a * d - b * c = 1 → a * a + b * c = 1 → a * b + b * d = 0 →
      c * a + d * c = 0 → c * b + d * d = 1 →
      (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a = 2 ∧ b = 0 ∧ c = 0 ∧ d = 2) := by decide
  rcases hscalar (g 0 0) (g 0 1) (g 1 0) (g 1 1) hdet h00 h01 h10 h11 with
    ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [negOne, mkSL, ha, hb, hc, hd]

lemma no_subgroup_card_12 (H : Subgroup G) : Nat.card H ≠ 12 := by
  intro hcard
  have hindex : H.index = 2 := by
    have hm := Subgroup.card_mul_index H
    rw [hcard, natCard_G] at hm
    omega
  have : H.Normal := Subgroup.normal_of_index_eq_two hindex
  have hsq : ∀ g : G, g ^ 2 ∈ H := by
    intro g
    rw [← QuotientGroup.eq_one_iff]
    have hcard_q : Fintype.card (G ⧸ H) = 2 := by
      rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hindex
      exact hindex
    have hmk : (QuotientGroup.mk g : G ⧸ H) ^ Fintype.card (G ⧸ H) = 1 := pow_card_eq_one
    rw [hcard_q] at hmk
    simpa [QuotientGroup.mk_pow] using hmk
  have hu : uMat ∈ H := by
    have : (uMat⁻¹) ^ 2 = uMat := by decide
    rw [← this]
    exact hsq uMat⁻¹
  have hv : vMat ∈ H := by
    have : (vMat⁻¹) ^ 2 = vMat := by decide
    rw [← this]
    exact hsq vMat⁻¹
  have hgen : ∀ n : ℕ, ∀ g ∈ Nat.iterate genStep n {1}, g ∈ H := by
    intro n
    induction n with
    | zero =>
      intro g hg
      simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hg
      rw [hg]
      exact H.one_mem
    | succ n ih =>
      intro g hg
      simp only [Function.iterate_succ_apply', genStep, Finset.mem_union, Finset.mem_image] at hg
      rcases hg with (hg | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · exact ih g hg
      · exact H.mul_mem hu (ih x hx)
      · exact H.mul_mem hv (ih x hx)
  have htop : H = ⊤ := by
    rw [eq_top_iff]
    intro g _
    exact hgen 5 g (mem_allElems g)
  rw [htop, Subgroup.card_top, natCard_G] at hcard
  omega

lemma mcd_subset : mcd G ⊆ {1, 3} := by
  rintro z ⟨χ, hirr, hmon, rfl⟩
  obtain ⟨H, ψ, rfl⟩ := hmon
  have := Fintype.ofFinite H
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hH_dvd : Nat.card H ∣ 24 := by
    rw [← natCard_G]
    exact Subgroup.card_subgroup_dvd_card H
  have hchi1 : indChar H ψ 1 = (24 : ℂ) / (Nat.card H : ℂ) := by
    rw [indChar, finsum_eq_sum_of_fintype]
    have hsum : ∑ x : G, (if h : x⁻¹ * 1 * x ∈ H then (ψ ⟨x⁻¹ * 1 * x, h⟩ : ℂ) else 0) = 24 := by
      have hterm : ∀ x : G, (if h : x⁻¹ * 1 * x ∈ H then (ψ ⟨x⁻¹ * 1 * x, h⟩ : ℂ) else 0) = 1 := by
        intro x
        simp only [mul_one, inv_mul_cancel, dif_pos H.one_mem]
        have : (⟨1, H.one_mem⟩ : H) = 1 := rfl
        rw [this, map_one, Units.val_one]
      simp_rw [hterm]
      simp [card_G]
    rw [hsum, div_eq_inv_mul]
  let d : ℕ := 24 / Nat.card H
  have hd_mul : Nat.card H * d = 24 := Nat.mul_div_cancel' hH_dvd
  have hd_eq_c : (Nat.card H : ℂ)⁻¹ * 24 = (d : ℂ) := by
    rw [show (24 : ℂ) = ((Nat.card H * d : ℕ) : ℂ) by rw [hd_mul]; norm_num]
    push_cast
    have hne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hH_pos.ne'
    field_simp
  have hd_cast : indChar H ψ 1 = (d : ℂ) := by
    rw [hchi1, div_eq_inv_mul, hd_eq_c]
  rw [hd_cast]
  have hsum24 := char_norm_sq_sum hirr (indChar_inv H ψ)
  have hnorm1 : ‖indChar H ψ 1‖ = (d : ℝ) := by
    rw [hd_cast, Complex.norm_natCast]
  by_cases hneg : negOne ∈ H
  · have hchineg : indChar H ψ negOne = (d : ℂ) * (ψ ⟨negOne, hneg⟩ : ℂ) := by
      rw [indChar, finsum_eq_sum_of_fintype]
      have hsum : ∑ x : G,
          (if h : x⁻¹ * negOne * x ∈ H then (ψ ⟨x⁻¹ * negOne * x, h⟩ : ℂ) else 0) =
          (24 : ℂ) * (ψ ⟨negOne, hneg⟩ : ℂ) := by
        have hterm : ∀ x : G,
            (if h : x⁻¹ * negOne * x ∈ H then (ψ ⟨x⁻¹ * negOne * x, h⟩ : ℂ) else 0) =
              (ψ ⟨negOne, hneg⟩ : ℂ) := by
          intro x
          have hx : x⁻¹ * negOne * x ∈ H := by rw [negOne_central x]; exact hneg
          rw [dif_pos hx]
          congr 2
          ext1
          exact negOne_central x
        simp [hterm, card_G]
      rw [hsum, ← mul_assoc, hd_eq_c]
    have hnorm_neg : ‖indChar H ψ negOne‖ = (d : ℝ) := by
      rw [hchineg, norm_mul, Complex.norm_natCast, units_norm_one_of_finite ψ ⟨negOne, hneg⟩,
        mul_one]
    have hne_neg : (1 : G) ≠ negOne := by decide
    have hle_sum : ‖indChar H ψ 1‖ ^ 2 + ‖indChar H ψ negOne‖ ^ 2 ≤ ∑ g : G, ‖indChar H ψ g‖ ^ 2 := by
      have hsub : ({1, negOne} : Finset G) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun g _ _ => sq_nonneg ‖indChar H ψ g‖
      rwa [Finset.sum_pair hne_neg] at hsum_le
    rw [hsum24, hnorm1, hnorm_neg] at hle_sum
    have hd_sq_r : ((d ^ 2 : ℕ) : ℝ) ≤ (12 : ℕ) := by
      push_cast
      linarith
    have hd_sq : d ^ 2 ≤ 12 := Nat.cast_le.mp hd_sq_r
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd (by decide) hH_dvd) hH_pos
    have hd_ne2 : d ≠ 2 := by
      intro hd2
      rw [hd2] at hd_mul
      have h12 : Nat.card H = 12 := by omega
      exact no_subgroup_card_12 H h12
    have hd_le3 : d ≤ 3 := by
      by_contra hgt
      push Not at hgt
      have : 4 ≤ d := hgt
      have : 16 ≤ d ^ 2 := by nlinarith
      omega
    have hd13 : d = 1 ∨ d = 3 := by omega
    rcases hd13 with h1 | h3
    · rw [h1]; simp
    · rw [h3]; simp
  · have hodd : ¬ 2 ∣ Nat.card H := by
      intro h2
      have h2f : 2 ∣ Fintype.card H := by rwa [← Nat.card_eq_fintype_card]
      obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card (G := H) 2 h2f
      have ha2 : (a : G) ^ 2 = 1 := by
        have hpow : a ^ orderOf a = 1 := pow_orderOf_eq_one a
        rw [ha] at hpow
        exact_mod_cast hpow
      have ha_ne1 : (a : G) ≠ 1 := by
        intro h1
        have ha1 : a = 1 := Subtype.ext h1
        rw [ha1, orderOf_one] at ha
        omega
      rcases order_two_unique a.1 ha2 with h1 | hneg1
      · exact ha_ne1 h1
      · exact hneg (hneg1 ▸ a.2)
    have hle_sum : ‖indChar H ψ 1‖ ^ 2 ≤ ∑ g : G, ‖indChar H ψ g‖ ^ 2 :=
      Finset.single_le_sum (fun g _ => sq_nonneg ‖indChar H ψ g‖) (Finset.mem_univ 1)
    rw [hsum24, hnorm1] at hle_sum
    have hd_sq_r : ((d ^ 2 : ℕ) : ℝ) ≤ (24 : ℕ) := by
      push_cast
      linarith
    have hd_sq : d ^ 2 ≤ 24 := Nat.cast_le.mp hd_sq_r
    have hH_cases : Nat.card H = 1 ∨ Nat.card H = 3 :=
      (by decide : ∀ m ≤ 24, m ∣ 24 → ¬ 2 ∣ m → m = 1 ∨ m = 3)
        (Nat.card H) (Nat.le_of_dvd (by decide) hH_dvd) hH_dvd hodd
    rcases hH_cases with h1 | h3
    · have : d = 24 := by dsimp [d]; rw [h1]
      nlinarith
    · have : d = 8 := by dsimp [d]; rw [h3]
      nlinarith

lemma mcd_G_eq : mcd G = {1, 3} :=
  Set.Subset.antisymm mcd_subset fun z hz => by
    rcases hz with rfl | rfl
    · exact one_mem_mcd
    · exact three_mem_mcd

lemma mcd_G_ncard : (mcd G).ncard = 2 := by
  rw [mcd_G_eq, Set.ncard_pair (by norm_num : (1 : ℂ) ≠ 3)]

end Mo313986Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313986.main) := by
  intro h
  have hbot := h Mo313986Proof.G Mo313986Proof.G_solvable Mo313986Proof.mcd_G_ncard
  exact Mo313986Proof.derivedSeries_two_ne_bot hbot
