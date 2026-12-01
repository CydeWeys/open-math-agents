import OMAStatements.S_mo_199981

namespace OMA_mo_199981_Proof

open CongruenceSubgroup

private abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

private lemma mem_Gamma_iff (N : ℕ) (g : SL2) :
    g ∈ Gamma N ↔
      (g.1 0 0 : ZMod N) = 1 ∧ (g.1 0 1 : ZMod N) = 0 ∧
      (g.1 1 0 : ZMod N) = 0 ∧ (g.1 1 1 : ZMod N) = 1 := by
  dsimp only [Gamma]
  rw [MonoidHom.mem_ker, Matrix.SpecialLinearGroup.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.SpecialLinearGroup.coe_one, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
  tauto

private def matA : SL2 := ⟨!![1, 2; 0, 1], by decide⟩
private def matB : SL2 := ⟨!![1, 0; 2, 1], by decide⟩
private def matNegI : SL2 := ⟨!![-1, 0; 0, -1], by decide⟩

private lemma matA_mem : matA ∈ Gamma 2 := by
  rw [mem_Gamma_iff]; decide

private lemma matB_mem : matB ∈ Gamma 2 := by
  rw [mem_Gamma_iff]; decide

private lemma matNegI_mem : matNegI ∈ Gamma 2 := by
  rw [mem_Gamma_iff]; decide

private def gA : Gamma 2 := ⟨matA, matA_mem⟩
private def gB : Gamma 2 := ⟨matB, matB_mem⟩
private def gNegI : Gamma 2 := ⟨matNegI, matNegI_mem⟩

private lemma matA_pow (n : ℕ) : (matA ^ n).1 = !![1, 2 * (n : ℤ); 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> decide
  | succ n ih =>
    rw [pow_succ]
    change (matA ^ n).1 * matA.1 = _
    rw [ih]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [matA, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private lemma matB_pow (n : ℕ) : (matB ^ n).1 = !![1, 0; 2 * (n : ℤ), 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> decide
  | succ n ih =>
    rw [pow_succ]
    change (matB ^ n).1 * matB.1 = _
    rw [ih]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [matB, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private lemma matA_zpow (k : ℤ) : (matA ^ k).1 = !![1, 2 * k; 0, 1] := by
  cases k with
  | ofNat n => simpa using matA_pow n
  | negSucc n =>
    rw [zpow_negSucc]
    let invM : SL2 := ⟨!![1, 2 * Int.negSucc n; 0, 1], by simp [Matrix.det_fin_two]⟩
    have hmul : matA ^ (n + 1) * invM = 1 := by
      ext i j
      change ((matA ^ (n + 1)).1 * invM.1) i j = (1 : Matrix _ _ ℤ) i j
      rw [matA_pow]
      fin_cases i <;> fin_cases j <;>
        (simp [invM, Matrix.mul_apply, Fin.sum_univ_two, Int.negSucc_eq]; try ring)
    have heq : (matA ^ (n + 1))⁻¹ = invM := inv_eq_of_mul_eq_one_right hmul
    rw [heq]

private lemma matB_zpow (k : ℤ) : (matB ^ k).1 = !![1, 0; 2 * k, 1] := by
  cases k with
  | ofNat n => simpa using matB_pow n
  | negSucc n =>
    rw [zpow_negSucc]
    let invM : SL2 := ⟨!![1, 0; 2 * Int.negSucc n, 1], by simp [Matrix.det_fin_two]⟩
    have hmul : matB ^ (n + 1) * invM = 1 := by
      ext i j
      change ((matB ^ (n + 1)).1 * invM.1) i j = (1 : Matrix _ _ ℤ) i j
      rw [matB_pow]
      fin_cases i <;> fin_cases j <;>
        (simp [invM, Matrix.mul_apply, Fin.sum_univ_two, Int.negSucc_eq]; try ring)
    have heq : (matB ^ (n + 1))⁻¹ = invM := inv_eq_of_mul_eq_one_right hmul
    rw [heq]

private lemma gNegI_sq : gNegI * gNegI = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma gNegI_comm (x : Gamma 2) : gNegI * x = x * gNegI := by
  apply Subtype.ext
  ext i j
  change (matNegI.1 * x.1.1) i j = (x.1.1 * matNegI.1) i j
  fin_cases i <;> fin_cases j <;> simp [matNegI, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Part 1: Sanov's isomorphism `Multiplicative (ZMod 2) × FreeGroup Bool ≃* Gamma 2` -/

private def signMap : Multiplicative (ZMod 2) →* Gamma 2 where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else gNegI
  map_one' := by simp
  map_mul' x y := by
    change (if Multiplicative.toAdd x + Multiplicative.toAdd y = 0 then 1 else gNegI) =
      (if Multiplicative.toAdd x = 0 then 1 else gNegI) *
      (if Multiplicative.toAdd y = 0 then 1 else gNegI)
    generalize Multiplicative.toAdd x = a
    generalize Multiplicative.toAdd y = b
    have ha : a = 0 ∨ a = 1 := match a with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
    have hb : b = 0 ∨ b = 1 := match b with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h10, h11, gNegI_sq]

private def freeHom : FreeGroup Bool →* Gamma 2 :=
  FreeGroup.lift fun b => if b then gB else gA

private def sanovHom : Multiplicative (ZMod 2) × FreeGroup Bool →* Gamma 2 where
  toFun p := signMap p.1 * freeHom p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    have hcomm : freeHom p.2 * signMap q.1 = signMap q.1 * freeHom p.2 := by
      have hs : signMap q.1 = 1 ∨ signMap q.1 = gNegI := by
        change (if Multiplicative.toAdd q.1 = 0 then 1 else gNegI) = 1 ∨
          (if Multiplicative.toAdd q.1 = 0 then 1 else gNegI) = gNegI
        split_ifs
        · left; rfl
        · right; rfl
      rcases hs with h1 | h1 <;> rw [h1]
      · simp
      · exact (gNegI_comm _).symm
    calc signMap p.1 * signMap q.1 * (freeHom p.2 * freeHom q.2)
        = signMap p.1 * (signMap q.1 * freeHom p.2) * freeHom q.2 := by group
      _ = signMap p.1 * (freeHom p.2 * signMap q.1) * freeHom q.2 := by rw [hcomm]
      _ = signMap p.1 * freeHom p.2 * (signMap q.1 * freeHom q.2) := by group

private lemma gamma2_entries_parity (M : Gamma 2) :
    M.1.1 0 0 % 2 = 1 ∧ M.1.1 0 1 % 2 = 0 ∧ M.1.1 1 0 % 2 = 0 ∧ M.1.1 1 1 % 2 = 1 := by
  have h := (mem_Gamma_iff 2 M.1).1 M.2
  rcases h with ⟨h00, h01, h10, h11⟩
  have hmod : ∀ z : ℤ, ∀ r : ℕ, (z : ZMod 2) = (r : ZMod 2) → z % 2 = (r : ℤ) % 2 := by
    intro z r hz
    have h1 : (z : ZMod 2) = ((r : ℤ) : ZMod 2) := by simpa using hz
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub z (r : ℤ) 2).1 h1 |> fun hd => by
      rcases hd with ⟨k, hk⟩
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hmod (M.1.1 0 0) 1 (by simpa using h00)
  · simpa using hmod (M.1.1 0 1) 0 (by simpa using h01)
  · simpa using hmod (M.1.1 1 0) 0 (by simpa using h10)
  · simpa using hmod (M.1.1 1 1) 1 (by simpa using h11)

private lemma sanovHom_surjective : Function.Surjective sanovHom := by
  suffices h : ∀ (N : ℕ) (M : Gamma 2),
      (M.1.1 0 0).natAbs + (M.1.1 1 0).natAbs ≤ N → ∃ p, sanovHom p = M by
    intro M
    exact h _ M le_rfl
  intro N
  induction N with
  | zero =>
    intro M hN
    have hpar := gamma2_entries_parity M
    omega
  | succ N ih =>
    intro M hN
    set a := M.1.1 0 0
    set b := M.1.1 0 1
    set c := M.1.1 1 0
    set d := M.1.1 1 1
    have hpar := gamma2_entries_parity M
    have hdet : a * d - b * c = 1 := by
      have hd := M.1.2
      rwa [Matrix.det_fin_two] at hd
    by_cases hc0 : c = 0
    · have had : a * d = 1 := by rw [hc0, mul_zero, sub_zero] at hdet; exact hdet
      have ha_cases : (a = 1 ∧ d = 1) ∨ (a = -1 ∧ d = -1) := by
        have ha_dvd : a ∣ 1 := ⟨d, had.symm⟩
        rcases Int.isUnit_iff.1 (isUnit_of_dvd_one ha_dvd) with ha1 | ha1
        · left; exact ⟨ha1, by rw [ha1, one_mul] at had; exact had⟩
        · right; exact ⟨ha1, by rw [ha1] at had; linarith⟩
      rcases ha_cases with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
      · refine ⟨(1, (FreeGroup.of false) ^ (b / 2)), ?_⟩
        have hsan : sanovHom (1, (FreeGroup.of false) ^ (b / 2)) = gA ^ (b / 2) := by
          simp [sanovHom, freeHom]
        rw [hsan]
        apply Subtype.ext
        ext i j
        change (matA ^ (b / 2)).1 i j = M.1.1 i j
        rw [matA_zpow]
        have hb2 : 2 * (b / 2) = b := by omega
        fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha1, hd1, hc0, hb2]
      · refine ⟨(Multiplicative.ofAdd 1, (FreeGroup.of false) ^ (-(b / 2))), ?_⟩
        have hsan : sanovHom (Multiplicative.ofAdd 1, (FreeGroup.of false) ^ (-(b / 2))) =
            gNegI * gA ^ (-(b / 2)) := by
          simp [sanovHom, signMap, freeHom]
        rw [hsan]
        apply Subtype.ext
        ext i j
        change (matNegI.1 * (matA ^ (-(b / 2))).1) i j = M.1.1 i j
        rw [matA_zpow]
        have hb2 : 2 * (b / 2) = b := by omega
        fin_cases i <;> fin_cases j <;>
          (simp [matNegI, Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d, ha1, hd1, hc0]; try omega)
    · have hsign_comm : ∀ (s : Multiplicative (ZMod 2)) (x : Gamma 2), signMap s * x = x * signMap s := by
        intro s x
        have hs : signMap s = 1 ∨ signMap s = gNegI := by
          change (if Multiplicative.toAdd s = 0 then 1 else gNegI) = 1 ∨
            (if Multiplicative.toAdd s = 0 then 1 else gNegI) = gNegI
          split_ifs
          · left; rfl
          · right; rfl
        rcases hs with h1 | h1 <;> rw [h1]
        · simp
        · exact gNegI_comm x
      have hne_abs : a.natAbs ≠ c.natAbs := by omega
      by_cases hlt : a.natAbs < c.natAbs
      · let ε : ℤ := if (0 < a ↔ 0 < c) then -1 else 1
        have hdrop : (c + 2 * ε * a).natAbs < c.natAbs := by
          dsimp only [ε]
          split_ifs <;> omega
        let M' : Gamma 2 := gB ^ ε * M
        have hM'00 : M'.1.1 0 0 = a := by
          change ((matB ^ ε).1 * M.1.1) 0 0 = a
          rw [matB_zpow]; simp [Matrix.mul_apply, Fin.sum_univ_two, a]
        have hM'10 : M'.1.1 1 0 = c + 2 * ε * a := by
          change ((matB ^ ε).1 * M.1.1) 1 0 = c + 2 * ε * a
          rw [matB_zpow]; simp [Matrix.mul_apply, Fin.sum_univ_two, a, c]; ring
        have hle : (M'.1.1 0 0).natAbs + (M'.1.1 1 0).natAbs ≤ N := by
          rw [hM'00, hM'10]; omega
        obtain ⟨p, hp⟩ := ih M' hle
        refine ⟨(p.1, (FreeGroup.of true) ^ (-ε) * p.2), ?_⟩
        have hfree : freeHom ((FreeGroup.of true) ^ (-ε)) = gB ^ (-ε) := by
          simp [freeHom]
        calc sanovHom (p.1, (FreeGroup.of true) ^ (-ε) * p.2)
            = signMap p.1 * (gB ^ (-ε) * freeHom p.2) := by
              simp only [sanovHom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, hfree]
          _ = gB ^ (-ε) * (signMap p.1 * freeHom p.2) := by
              rw [← mul_assoc, hsign_comm p.1 _, mul_assoc]
          _ = gB ^ (-ε) * M' := by rw [← hp]; rfl
          _ = M := by simp [M']
      · have hlt2 : c.natAbs < a.natAbs := by omega
        let ε : ℤ := if (0 < a ↔ 0 < c) then -1 else 1
        have hdrop : (a + 2 * ε * c).natAbs < a.natAbs := by
          dsimp only [ε]
          split_ifs <;> omega
        let M' : Gamma 2 := gA ^ ε * M
        have hM'00 : M'.1.1 0 0 = a + 2 * ε * c := by
          change ((matA ^ ε).1 * M.1.1) 0 0 = a + 2 * ε * c
          rw [matA_zpow]; simp [Matrix.mul_apply, Fin.sum_univ_two, a, c]
        have hM'10 : M'.1.1 1 0 = c := by
          change ((matA ^ ε).1 * M.1.1) 1 0 = c
          rw [matA_zpow]; simp [Matrix.mul_apply, Fin.sum_univ_two, c]
        have hle : (M'.1.1 0 0).natAbs + (M'.1.1 1 0).natAbs ≤ N := by
          rw [hM'00, hM'10]; omega
        obtain ⟨p, hp⟩ := ih M' hle
        refine ⟨(p.1, (FreeGroup.of false) ^ (-ε) * p.2), ?_⟩
        have hfree : freeHom ((FreeGroup.of false) ^ (-ε)) = gA ^ (-ε) := by
          simp [freeHom]
        calc sanovHom (p.1, (FreeGroup.of false) ^ (-ε) * p.2)
            = signMap p.1 * (gA ^ (-ε) * freeHom p.2) := by
              simp only [sanovHom, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, hfree]
          _ = gA ^ (-ε) * (signMap p.1 * freeHom p.2) := by
              rw [← mul_assoc, hsign_comm p.1 _, mul_assoc]
          _ = gA ^ (-ε) * M' := by rw [← hp]; rfl
          _ = M := by simp [M']

/-! ### Part 2: Ping-pong proof of injectivity of `sanovHom` -/

private def addRun (b sgn : Bool) : List (Bool × Bool × ℕ) → List (Bool × Bool × ℕ)
  | [] => [(b, sgn, 0)]
  | (b', sgn', m) :: rest =>
    if b = b' ∧ sgn = sgn' then (b', sgn', m + 1) :: rest
    else (b, sgn, 0) :: (b', sgn', m) :: rest

private def toRuns : List (Bool × Bool) → List (Bool × Bool × ℕ)
  | [] => []
  | (b, sgn) :: t => addRun b sgn (toRuns t)

private def runExp (sgn : Bool) (m : ℕ) : ℤ :=
  if sgn then ((m : ℤ) + 1) else -((m : ℤ) + 1)

private def evalRun (r : Bool × Bool × ℕ) : Gamma 2 :=
  (if r.1 then gB else gA) ^ runExp r.2.1 r.2.2

private def evalRuns : List (Bool × Bool × ℕ) → Gamma 2
  | [] => 1
  | r :: rs => evalRun r * evalRuns rs

private def AltRuns : List (Bool × Bool × ℕ) → Prop
  | [] => True
  | [_] => True
  | r₁ :: r₂ :: rs => r₁.1 ≠ r₂.1 ∧ AltRuns (r₂ :: rs)

private lemma toRuns_head (b sgn : Bool) (t : List (Bool × Bool)) :
    ∃ m rest, toRuns ((b, sgn) :: t) = (b, sgn, m) :: rest := by
  simp only [toRuns]
  cases h : toRuns t with
  | nil => exact ⟨0, [], rfl⟩
  | cons hd tl =>
    rcases hd with ⟨b', sgn', m⟩
    dsimp only [addRun]
    split_ifs with hcond
    · rcases hcond with ⟨rfl, rfl⟩
      exact ⟨m + 1, tl, rfl⟩
    · exact ⟨0, (b', sgn', m) :: tl, rfl⟩

private lemma toRuns_alt : ∀ L : List (Bool × Bool), FreeGroup.IsReduced L → AltRuns (toRuns L)
  | [], _ => trivial
  | [(b, sgn)], _ => trivial
  | (b₁, s₁) :: (b₂, s₂) :: t, hred => by
    have hred_tail : FreeGroup.IsReduced ((b₂, s₂) :: t) := hred.tail
    have hih := toRuns_alt ((b₂, s₂) :: t) hred_tail
    have hnot : ¬ (b₁ = b₂ ∧ s₁ = !s₂) := by
      simpa [FreeGroup.IsReduced] using List.isChain_cons_cons.1 hred |>.1
    obtain ⟨m, rest, hhead⟩ := toRuns_head b₂ s₂ t
    rw [hhead] at hih
    change AltRuns (addRun b₁ s₁ (toRuns ((b₂, s₂) :: t)))
    rw [hhead]
    dsimp only [addRun]
    by_cases hb : b₁ = b₂
    · have hs : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp_all
      simp only [hb, hs, and_self, ↓reduceIte]
      cases rest with
      | nil => trivial
      | cons r₃ rs => exact hih
    · simp only [hb, false_and, ↓reduceIte]
      exact ⟨hb, hih⟩

private lemma evalRuns_toRuns : ∀ L : List (Bool × Bool),
    evalRuns (toRuns L) = freeHom (FreeGroup.mk L)
  | [] => by
    change 1 = freeHom 1
    simp
  | (b, sgn) :: t => by
    have ih := evalRuns_toRuns t
    have hmk : FreeGroup.mk ((b, sgn) :: t) = FreeGroup.mk [(b, sgn)] * FreeGroup.mk t := rfl
    rw [hmk, map_mul, ← ih]
    have hsingle : freeHom (FreeGroup.mk [(b, sgn)]) =
        (if b then gB else gA) ^ (if sgn then (1 : ℤ) else -1) := by
      cases sgn with
      | true =>
        change freeHom (FreeGroup.of b) = (if b then gB else gA) ^ (1 : ℤ)
        cases b <;> simp [freeHom]
      | false =>
        have hinv : FreeGroup.mk [(b, false)] = (FreeGroup.of b)⁻¹ := rfl
        rw [hinv, map_inv]
        cases b <;> simp [freeHom]
    rw [hsingle]
    simp only [toRuns]
    cases h : toRuns t with
    | nil =>
      simp only [addRun, evalRuns, evalRun, mul_one]
      cases sgn <;> simp [runExp]
    | cons hd tl =>
      rcases hd with ⟨b', sgn', m⟩
      dsimp only [addRun]
      by_cases hcond : b = b' ∧ sgn = sgn'
      · rcases hcond with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, evalRuns, evalRun, ← mul_assoc]
        congr 1
        rw [← zpow_add]
        congr 1
        cases sgn <;> (simp [runExp]; try ring)
      · simp only [hcond, ↓reduceIte, evalRuns, evalRun]
        cases sgn <;> simp [runExp]

private def actSL2 (M : SL2) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M.1 0 0 * v.1 + M.1 0 1 * v.2, M.1 1 0 * v.1 + M.1 1 1 * v.2)

private lemma actSL2_mul (M N : SL2) (v : ℤ × ℤ) :
    actSL2 (M * N) v = actSL2 M (actSL2 N v) := by
  ext <;> simp [actSL2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma actSL2_evalRun (r : Bool × Bool × ℕ) (v : ℤ × ℤ) :
    actSL2 (evalRun r).1 v =
      if r.1 then (v.1, 2 * runExp r.2.1 r.2.2 * v.1 + v.2)
      else (v.1 + 2 * runExp r.2.1 r.2.2 * v.2, v.2) := by
  rcases r with ⟨b, sgn, m⟩
  cases b with
  | false =>
    change actSL2 (matA ^ runExp sgn m) v = _
    simp [actSL2, matA_zpow]
  | true =>
    change actSL2 (matB ^ runExp sgn m) v = _
    simp [actSL2, matB_zpow]

private lemma runExp_ne_zero (sgn : Bool) (m : ℕ) : runExp sgn m ≠ 0 := by
  cases sgn <;> simp [runExp] <;> omega

private lemma pingpong_step_false (sgn : Bool) (m : ℕ) (v : ℤ × ℤ)
    (hv : v.1.natAbs < v.2.natAbs) :
    let w := actSL2 (evalRun (false, sgn, m)).1 v
    w.2.natAbs < w.1.natAbs ∧ max v.1.natAbs v.2.natAbs < max w.1.natAbs w.2.natAbs := by
  dsimp only
  rw [actSL2_evalRun]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hk : runExp sgn m ≠ 0 := runExp_ne_zero sgn m
  have hge : 1 ≤ (runExp sgn m).natAbs := by omega
  have h1 : (v.1 + 2 * runExp sgn m * v.2).natAbs > v.2.natAbs := by
    have h2 : 2 * v.2.natAbs ≤ (2 * runExp sgn m * v.2).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      have h2eq : (2 : ℤ).natAbs = 2 := rfl
      rw [h2eq]
      have hm1 : 2 ≤ 2 * (runExp sgn m).natAbs := by omega
      exact Nat.mul_le_mul_right v.2.natAbs hm1
    have htri : (2 * runExp sgn m * v.2).natAbs ≤
        (v.1 + 2 * runExp sgn m * v.2).natAbs + v.1.natAbs := by
      have h := Int.natAbs_add_le (v.1 + 2 * runExp sgn m * v.2) (-v.1)
      simpa using h
    omega
  constructor <;> omega

private lemma pingpong_step_true (sgn : Bool) (m : ℕ) (v : ℤ × ℤ)
    (hv : v.2.natAbs < v.1.natAbs) :
    let w := actSL2 (evalRun (true, sgn, m)).1 v
    w.1.natAbs < w.2.natAbs ∧ max v.1.natAbs v.2.natAbs < max w.1.natAbs w.2.natAbs := by
  dsimp only
  rw [actSL2_evalRun]
  simp only [↓reduceIte]
  have hk : runExp sgn m ≠ 0 := runExp_ne_zero sgn m
  have hge : 1 ≤ (runExp sgn m).natAbs := by omega
  have h1 : (2 * runExp sgn m * v.1 + v.2).natAbs > v.1.natAbs := by
    have h2 : 2 * v.1.natAbs ≤ (2 * runExp sgn m * v.1).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul]
      have h2eq : (2 : ℤ).natAbs = 2 := rfl
      rw [h2eq]
      have hm1 : 2 ≤ 2 * (runExp sgn m).natAbs := by omega
      exact Nat.mul_le_mul_right v.1.natAbs hm1
    have htri : (2 * runExp sgn m * v.1).natAbs ≤
        (2 * runExp sgn m * v.1 + v.2).natAbs + v.2.natAbs := by
      have h := Int.natAbs_add_le (2 * runExp sgn m * v.1 + v.2) (-v.2)
      simpa using h
    omega
  constructor <;> omega

private lemma pingpong_runs :
    ∀ (rs : List (Bool × Bool × ℕ)), rs ≠ [] → AltRuns rs →
      ∃ v : ℤ × ℤ, max v.1.natAbs v.2.natAbs = 1 ∧
        let w := actSL2 (evalRuns rs).1 v
        (if rs.head!.1 then w.1.natAbs < w.2.natAbs else w.2.natAbs < w.1.natAbs) ∧
        1 < max w.1.natAbs w.2.natAbs
  | [], hne, _ => absurd rfl hne
  | [(b, sgn, m)], _, _ => by
    cases b with
    | false =>
      refine ⟨(0, 1), by decide, ?_⟩
      simpa [evalRuns] using pingpong_step_false sgn m (0, 1) (by decide)
    | true =>
      refine ⟨(1, 0), by decide, ?_⟩
      simpa [evalRuns] using pingpong_step_true sgn m (1, 0) (by decide)
  | (b₁, s₁, m₁) :: (b₂, s₂, m₂) :: tl, _, halt => by
    obtain ⟨v, hv1, hw_dir, hw_gt⟩ :=
      pingpong_runs ((b₂, s₂, m₂) :: tl) (List.cons_ne_nil _ _) halt.2
    refine ⟨v, hv1, ?_⟩
    change (if b₁ then _ else _) ∧ _
    have hact : actSL2 (evalRuns ((b₁, s₁, m₁) :: (b₂, s₂, m₂) :: tl)).1 v =
        actSL2 (evalRun (b₁, s₁, m₁)).1 (actSL2 (evalRuns ((b₂, s₂, m₂) :: tl)).1 v) :=
      actSL2_mul _ _ v
    rw [hact]
    have hne : b₁ ≠ b₂ := halt.1
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · simp only [List.head!_cons, ↓reduceIte] at hw_dir
      have hstep := pingpong_step_false s₁ m₁ _ hw_dir
      exact ⟨hstep.1, hw_gt.trans hstep.2⟩
    · simp only [List.head!_cons, Bool.false_eq_true, ↓reduceIte] at hw_dir
      have hstep := pingpong_step_true s₁ m₁ _ hw_dir
      exact ⟨hstep.1, hw_gt.trans hstep.2⟩
    · exact absurd rfl hne

private lemma sanovHom_injective : Function.Injective sanovHom := by
  rw [injective_iff_map_eq_one]
  rintro ⟨s, w⟩ hsw
  have hw_eq : freeHom w = 1 ∨ freeHom w = gNegI := by
    have h1 : signMap s * freeHom w = 1 := hsw
    have hs : signMap s = 1 ∨ signMap s = gNegI := by
      change (if Multiplicative.toAdd s = 0 then 1 else gNegI) = 1 ∨
        (if Multiplicative.toAdd s = 0 then 1 else gNegI) = gNegI
      split_ifs
      · left; rfl
      · right; rfl
    rcases hs with hsign | hsign
    · left; rw [hsign, one_mul] at h1; exact h1
    · right
      rw [hsign] at h1
      have hmul := congrArg (gNegI * ·) h1
      simpa [← mul_assoc, gNegI_sq] using hmul
  have hw1 : w = 1 := by
    by_contra hne
    have hL_ne : FreeGroup.toWord w ≠ [] := by
      intro hnil
      apply hne
      rw [← FreeGroup.mk_toWord (x := w), hnil]
      rfl
    have hruns_ne : toRuns (FreeGroup.toWord w) ≠ [] := by
      cases hL : FreeGroup.toWord w with
      | nil => exact absurd hL hL_ne
      | cons hd tl =>
        obtain ⟨m, rest, hhead⟩ := toRuns_head hd.1 hd.2 tl
        rw [hhead]
        exact List.cons_ne_nil _ _
    have halt : AltRuns (toRuns (FreeGroup.toWord w)) :=
      toRuns_alt _ (FreeGroup.isReduced_toWord)
    obtain ⟨v, hv1, _, hgt⟩ := pingpong_runs _ hruns_ne halt
    have heval : evalRuns (toRuns (FreeGroup.toWord w)) = freeHom w := by
      rw [evalRuns_toRuns, FreeGroup.mk_toWord]
    rw [heval] at hgt
    rcases hw_eq with h1 | h1
    · rw [h1] at hgt
      have hact1 : actSL2 (1 : Gamma 2).1 v = v := by
        ext <;> simp [actSL2]
      rw [hact1, hv1] at hgt
      exact lt_irrefl 1 hgt
    · rw [h1] at hgt
      have hact2 : actSL2 gNegI.1 v = (-v.1, -v.2) := by
        ext <;> simp [actSL2, gNegI, matNegI]
      rw [hact2] at hgt
      simp only [Int.natAbs_neg, hv1] at hgt
      exact lt_irrefl 1 hgt
  have hs1 : s = 1 := by
    have hsw' : signMap s * freeHom w = 1 := hsw
    rw [hw1, map_one, mul_one] at hsw'
    change (if Multiplicative.toAdd s = 0 then 1 else gNegI) = 1 at hsw'
    by_contra hsne
    have hta : Multiplicative.toAdd s ≠ 0 := by
      intro h0
      exact hsne (by simpa using congrArg Multiplicative.ofAdd h0)
    simp only [hta, ↓reduceIte] at hsw'
    have h00 : (gNegI.1.1 0 0) = (1 : Gamma 2).1.1 0 0 := congrArg (fun x => x.1.1 0 0) hsw'
    norm_num [gNegI, matNegI] at h00
  exact Prod.ext hs1 hw1

private noncomputable def sanovEquiv : Multiplicative (ZMod 2) × FreeGroup Bool ≃* Gamma 2 :=
  MulEquiv.ofBijective sanovHom ⟨sanovHom_injective, sanovHom_surjective⟩

/-! ### Part 3: Counterexample at `n = 6` (`B ↦ B^3`) -/

private def twistFree : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun b => if b then (FreeGroup.of true) ^ 3 else FreeGroup.of false

private noncomputable def psi : Gamma 2 →* Gamma 2 :=
  sanovEquiv.toMonoidHom.comp
    ((MonoidHom.prodMap (MonoidHom.id (Multiplicative (ZMod 2))) twistFree).comp
      sanovEquiv.symm.toMonoidHom)

private lemma psi_gNegI : psi gNegI = gNegI := by
  have hpre : sanovEquiv.symm gNegI = (Multiplicative.ofAdd 1, 1) := by
    rw [MulEquiv.symm_apply_eq]
    symm
    change signMap (Multiplicative.ofAdd 1) * freeHom 1 = gNegI
    simp [signMap]
  change sanovEquiv ((MonoidHom.prodMap (MonoidHom.id _) twistFree) (sanovEquiv.symm gNegI)) = gNegI
  rw [hpre]
  change signMap (Multiplicative.ofAdd 1) * freeHom (twistFree 1) = gNegI
  simp [signMap]

private lemma psi_gA : psi gA = gA := by
  have hpre : sanovEquiv.symm gA = (1, FreeGroup.of false) := by
    rw [MulEquiv.symm_apply_eq]
    symm
    change signMap 1 * freeHom (FreeGroup.of false) = gA
    simp [freeHom]
  change sanovEquiv ((MonoidHom.prodMap (MonoidHom.id _) twistFree) (sanovEquiv.symm gA)) = gA
  rw [hpre]
  change signMap 1 * freeHom (twistFree (FreeGroup.of false)) = gA
  have ht : twistFree (FreeGroup.of false) = FreeGroup.of false := by simp [twistFree]
  rw [ht]
  simp [freeHom]

private lemma psi_gB : psi gB = gB ^ 3 := by
  have hpre : sanovEquiv.symm gB = (1, FreeGroup.of true) := by
    rw [MulEquiv.symm_apply_eq]
    symm
    change signMap 1 * freeHom (FreeGroup.of true) = gB
    simp [freeHom]
  change sanovEquiv ((MonoidHom.prodMap (MonoidHom.id _) twistFree) (sanovEquiv.symm gB)) = gB ^ 3
  rw [hpre]
  change signMap 1 * freeHom (twistFree (FreeGroup.of true)) = gB ^ 3
  have ht : twistFree (FreeGroup.of true) = (FreeGroup.of true) ^ 3 := by simp [twistFree]
  rw [ht]
  simp [freeHom]

private lemma gamma64_normal : ((Gamma (2 ^ 6)).subgroupOf (Gamma 2)).Normal := by
  constructor
  intro x hx g
  change g.1 * x.1 * g.1⁻¹ ∈ Gamma (2 ^ 6)
  change x.1 ∈ Gamma (2 ^ 6) at hx
  dsimp only [Gamma] at hx ⊢
  rw [MonoidHom.mem_ker] at hx ⊢
  rw [map_mul, map_mul, map_inv, hx, mul_one, mul_inv_cancel]

private lemma gB32_mem_gamma64 : gB ^ 32 ∈ (Gamma (2 ^ 6)).subgroupOf (Gamma 2) := by
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow]
  have h1 : (gB : SL2) = matB := rfl
  rw [h1, mem_Gamma_iff, matB_pow]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num⟩
  change (((2 * (32 : ℤ)) : ℤ) : ZMod 64) = 0
  decide

private lemma matA_inv_pow3 : (matA⁻¹ ^ 3).1 = !![1, -6; 0, 1] := by
  have h : matA⁻¹ ^ 3 = matA ^ (-3 : ℤ) := by group
  rw [h, matA_zpow]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

private lemma counterexample_n6 :
    ∃ (_inst : ((Gamma (2 ^ 6)).subgroupOf (Gamma 2)).Normal)
      (N : Subgroup (Gamma 2)) (_ : N.Normal),
      Nonempty ((Gamma 2) ⧸ N ≃* (Gamma 2) ⧸ (Gamma (2 ^ 6)).subgroupOf (Gamma 2)) ∧
      N ≠ (Gamma (2 ^ 6)).subgroupOf (Gamma 2) := by
  have : ((Gamma (2 ^ 6)).subgroupOf (Gamma 2)).Normal := gamma64_normal
  let K6 : Subgroup (Gamma 2) := (Gamma (2 ^ 6)).subgroupOf (Gamma 2)
  let phi : Gamma 2 →* (Gamma 2) ⧸ K6 := (QuotientGroup.mk' K6).comp psi
  have hphi_surj : Function.Surjective phi := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨⟨s, w⟩, rfl⟩ := sanovHom_surjective g
    change QuotientGroup.mk' K6 (signMap s * freeHom w) ∈ phi.range
    rw [map_mul]
    apply Subgroup.mul_mem
    · have hs : signMap s = 1 ∨ signMap s = gNegI := by
        change (if Multiplicative.toAdd s = 0 then 1 else gNegI) = 1 ∨
          (if Multiplicative.toAdd s = 0 then 1 else gNegI) = gNegI
        split_ifs
        · left; rfl
        · right; rfl
      rcases hs with h1 | h1
      · rw [h1]; exact ⟨1, by simp⟩
      · rw [h1]; exact ⟨gNegI, by simp [phi, psi_gNegI]⟩
    · refine FreeGroup.induction_on (C := fun u => QuotientGroup.mk' K6 (freeHom u) ∈ phi.range) w
        (⟨1, by simp⟩) (fun b => ?_) (fun b hb => ?_) (fun u v hu hv => ?_)
      · cases b with
        | false =>
          exact ⟨gA, by simp [phi, psi_gA, freeHom]⟩
        | true =>
          refine ⟨gB ^ 11, ?_⟩
          have hfb : freeHom (FreeGroup.of true) = gB := by simp [freeHom]
          have hphiB : phi (gB ^ 11) = QuotientGroup.mk' K6 (gB ^ 33) := by
            simp only [phi, MonoidHom.comp_apply, map_pow, psi_gB, ← pow_mul]
          rw [hphiB, hfb, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
          have h32 : (gB ^ 33)⁻¹ * gB = (gB ^ 32)⁻¹ := by group
          rw [h32]
          exact K6.inv_mem gB32_mem_gamma64
      · rw [map_inv, map_inv]
        exact phi.range.inv_mem hb
      · rw [map_mul, map_mul]
        exact phi.range.mul_mem hu hv
  let w : Gamma 2 := gB * gA * gB ^ 3 * gA * gB ^ 3 * gA * gB * gA⁻¹ ^ 3
  have hw_in_K6 : w ∈ K6 := by
    change matB * matA * matB ^ 3 * matA * matB ^ 3 * matA * matB * matA⁻¹ ^ 3 ∈ Gamma (2 ^ 6)
    rw [mem_Gamma_iff]
    have hcalc : (matB * matA * matB ^ 3 * matA * matB ^ 3 * matA * matB * matA⁻¹ ^ 3).1 =
        !![961, -5376; 2368, -13247] := by
      have h1 : (matB ^ 3).1 = !![1, 0; 6, 1] := by simpa using matB_pow 3
      ext i j
      change (matB.1 * matA.1 * (matB ^ 3).1 * matA.1 * (matB ^ 3).1 * matA.1 * matB.1 *
        (matA⁻¹ ^ 3).1) i j = _
      rw [h1, matA_inv_pow3]
      fin_cases i <;> fin_cases j <;> decide
    rw [hcalc]
    change ((961 : ℤ) : ZMod 64) = 1 ∧ ((-5376 : ℤ) : ZMod 64) = 0 ∧
      ((2368 : ℤ) : ZMod 64) = 0 ∧ ((-13247 : ℤ) : ZMod 64) = 1
    decide
  have hw_not_in_ker : w ∉ phi.ker := by
    intro hker
    rw [MonoidHom.mem_ker] at hker
    have hpsi_mem : psi w ∈ K6 := (QuotientGroup.eq_one_iff (psi w)).1 hker
    have hpsi_w : psi w =
        gB ^ 3 * gA * gB ^ 9 * gA * gB ^ 9 * gA * gB ^ 3 * gA⁻¹ ^ 3 := by
      simp only [w, map_mul, map_pow, map_inv, psi_gA, psi_gB, ← pow_mul]
    rw [hpsi_w] at hpsi_mem
    have hmem := (mem_Gamma_iff (2 ^ 6) _).1 hpsi_mem
    have h1 : (matB ^ 3).1 = !![1, 0; 6, 1] := by simpa using matB_pow 3
    have h9 : (matB ^ 9).1 = !![1, 0; 18, 1] := by simpa using matB_pow 9
    have h00 : (gB ^ 3 * gA * gB ^ 9 * gA * gB ^ 9 * gA * gB ^ 3 * gA⁻¹ ^ 3).1.1 0 0 = 18721 := by
      change ((matB ^ 3).1 * matA.1 * (matB ^ 9).1 * matA.1 * (matB ^ 9).1 * matA.1 *
        (matB ^ 3).1 * (matA⁻¹ ^ 3).1) 0 0 = 18721
      rw [h1, h9, matA_inv_pow3]
      decide
    have hbad : ((18721 : ℤ) : ZMod 64) = 1 := by
      have hleft : ((gB ^ 3 * gA * gB ^ 9 * gA * gB ^ 9 * gA * gB ^ 3 * gA⁻¹ ^ 3).1.1 0 0 :
          ZMod (2 ^ 6)) = 1 := hmem.1
      rw [h00] at hleft
      exact hleft
    revert hbad
    decide
  refine ⟨gamma64_normal, phi.ker, MonoidHom.normal_ker phi,
    ⟨QuotientGroup.quotientKerEquivOfSurjective phi hphi_surj⟩, ?_⟩
  intro heq
  exact hw_not_in_ker (heq ▸ hw_in_K6)

end OMA_mo_199981_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199981.main) := by
  intro h
  obtain ⟨inst, N, instN, hiso, hne⟩ := OMA_mo_199981_Proof.counterexample_n6
  exact hne (@h 6 (by decide) inst N instN hiso)
