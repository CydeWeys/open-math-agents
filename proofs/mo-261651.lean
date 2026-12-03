import OMAStatements.S_mo_261651

open CategoryTheory Limits HomotopicalAlgebra OMA.S_mo_261651

inductive P5 : Type
  | bot | y | x | z | top
  deriving DecidableEq

namespace P5

def toFin : P5 → Fin 5
  | bot => 0
  | y => 1
  | x => 2
  | z => 3
  | top => 4

def ofFin : Fin 5 → P5
  | 0 => bot | 1 => y | 2 => x | 3 => z | 4 => top

instance : Fintype P5 := Fintype.ofEquiv (Fin 5)
  { toFun := ofFin, invFun := toFin
    left_inv := fun i => by fin_cases i <;> rfl
    right_inv := fun a => by cases a <;> rfl }

def leBool : P5 → P5 → Bool
  | bot, _ => true
  | y, y => true
  | y, x => true
  | y, z => true
  | y, top => true
  | x, x => true
  | x, top => true
  | z, z => true
  | z, top => true
  | top, top => true
  | _, _ => false

def supOp : P5 → P5 → P5
  | bot, a => a
  | a, bot => a
  | top, _ => top
  | _, top => top
  | y, a => a
  | a, y => a
  | x, x => x
  | z, z => z
  | x, z => top
  | z, x => top

def infOp : P5 → P5 → P5
  | bot, _ => bot
  | _, bot => bot
  | top, a => a
  | a, top => a
  | y, _ => y
  | _, y => y
  | x, x => x
  | z, z => z
  | x, z => y
  | z, x => y

instance : Lattice P5 where
  le a b := leBool a b = true
  lt a b := leBool a b = true ∧ ¬ leBool b a = true
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  sup := supOp
  le_sup_left a b := by cases a <;> cases b <;> rfl
  le_sup_right a b := by cases a <;> cases b <;> rfl
  sup_le a b c := by cases a <;> cases b <;> cases c <;> decide
  inf := infOp
  inf_le_left a b := by cases a <;> cases b <;> rfl
  inf_le_right a b := by cases a <;> cases b <;> rfl
  le_inf a b c := by cases a <;> cases b <;> cases c <;> decide

instance : BoundedOrder P5 where
  top := top
  le_top a := by cases a <;> rfl
  bot := bot
  bot_le a := by cases a <;> rfl

instance (a b : P5) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (leBool a b = true))

def wB : P5 → P5 → Bool
  | bot, bot => true | bot, y => true | bot, x => true
  | y, y => true | y, x => true
  | x, x => true
  | z, z => true
  | top, top => true
  | _, _ => false

def wA : P5 → P5 → Bool
  | z, top => true
  | a, b => wB a b

lemma wA_2of3 (a b c : P5) (hab : a ≤ b) (hbc : b ≤ c) :
    (wA a b = true → wA b c = true → wA a c = true) ∧
    (wA a b = true → wA a c = true → wA b c = true) ∧
    (wA b c = true → wA a c = true → wA a b = true) := by
  revert hab hbc; cases a <;> cases b <;> cases c <;> decide

lemma wB_2of3 (a b c : P5) (hab : a ≤ b) (hbc : b ≤ c) :
    (wB a b = true → wB b c = true → wB a c = true) ∧
    (wB a b = true → wB a c = true → wB b c = true) ∧
    (wB b c = true → wB a c = true → wB a b = true) := by
  revert hab hbc; cases a <;> cases b <;> cases c <;> decide

lemma wA_fact2 (u v : P5) (huv : u ≤ v) : ∃ m : P5, u ≤ m ∧ m ≤ v ∧
    (∀ a b : P5, a ≤ b → wA a b = true → u ≤ a → m ≤ b → m ≤ a) ∧ wA m v = true := by
  cases u <;> cases v <;> first
    | exact absurd huv (by decide)
    | exact ⟨_, le_rfl, huv, by decide, by rfl⟩
    | exact ⟨P5.z, by decide, by decide, by decide, by rfl⟩
    | exact ⟨_, huv, le_rfl, by decide, by rfl⟩

lemma wB_fact2 (u v : P5) (huv : u ≤ v) : ∃ m : P5, u ≤ m ∧ m ≤ v ∧
    (∀ a b : P5, a ≤ b → wB a b = true → u ≤ a → m ≤ b → m ≤ a) ∧ wB m v = true := by
  cases u <;> cases v <;> first
    | exact absurd huv (by decide)
    | exact ⟨_, le_rfl, huv, by decide, by rfl⟩
    | exact ⟨_, huv, le_rfl, by decide, by rfl⟩

end P5

def PA := P5
def PB := P5

instance : Fintype PA := inferInstanceAs (Fintype P5)
instance : Fintype PB := inferInstanceAs (Fintype P5)
instance : DecidableEq PA := inferInstanceAs (DecidableEq P5)
instance : DecidableEq PB := inferInstanceAs (DecidableEq P5)
instance : Lattice PA := inferInstanceAs (Lattice P5)
instance : BoundedOrder PA := inferInstanceAs (BoundedOrder P5)
instance : Lattice PB := inferInstanceAs (Lattice P5)
instance : BoundedOrder PB := inferInstanceAs (BoundedOrder P5)
instance (a b : PA) : Decidable (a ≤ b) := inferInstanceAs (Decidable (P5.leBool a b = true))
instance (a b : PB) : Decidable (a ≤ b) := inferInstanceAs (Decidable (P5.leBool a b = true))

private lemma retract_eq {P : Type} [PartialOrder P] {a b c d : P}
    {f : a ⟶ b} {g : c ⟶ d} (h : RetractArrow f g) : a = c ∧ b = d :=
  ⟨le_antisymm (leOfHom h.i.left) (leOfHom h.r.left),
   le_antisymm (leOfHom h.i.right) (leOfHom h.r.right)⟩

private abbrev mkPosetModel (P : Type) [Lattice P] [BoundedOrder P]
    (W : P → P → Bool)
    (h_refl : ∀ a : P, W a a = true)
    (h_2of3 : ∀ a b c : P, a ≤ b → b ≤ c →
      ((W a b = true → W b c = true → W a c = true) ∧
       (W a b = true → W a c = true → W b c = true) ∧
       (W b c = true → W a c = true → W a b = true)))
    (h_fact2 : ∀ u v : P, u ≤ v → ∃ m : P, u ≤ m ∧ m ≤ v ∧
      (∀ a b : P, a ≤ b → W a b = true → u ≤ a → m ≤ b → m ≤ a) ∧ W m v = true) :
    ModelCategory P := by
  letI : CategoryWithFibrations P := ⟨⊤⟩
  letI : CategoryWithWeakEquivalences P := ⟨fun {a b} _ => W a b = true⟩
  letI : CategoryWithCofibrations P := ⟨(weakEquivalences P).llp⟩
  have hRetract : ∀ (M : MorphismProperty P), M.IsStableUnderRetracts := fun M => ⟨by
    intro a b c d f g h hg
    obtain ⟨rfl, rfl⟩ := retract_eq h
    simpa [Subsingleton.elim f g] using hg⟩
  have h2of3_mp : (weakEquivalences P).HasTwoOutOfThreeProperty :=
    { of_postcomp := fun {a b c} f g hg hfg => (h_2of3 a b c (leOfHom f) (leOfHom g)).2.2 hg hfg
      of_precomp := fun {a b c} f g hf hfg => (h_2of3 a b c (leOfHom f) (leOfHom g)).2.1 hf hfg
      comp_mem := fun {a b c} f g hf hg => (h_2of3 a b c (leOfHom f) (leOfHom g)).1 hf hg }
  have hllp : ∀ {a b c d : P} (i : a ⟶ b) (p : c ⟶ d),
      ((weakEquivalences P).llp i) → (weakEquivalences P p) → HasLiftingProperty i p :=
    fun i p hi hp => hi p hp
  have hllp_iff : ∀ {u v : P} (f : u ⟶ v), (weakEquivalences P).llp f ↔
      ∀ a b : P, a ≤ b → W a b = true → u ≤ a → v ≤ b → v ≤ a := by
    intro u v f
    constructor
    · intro hf a b hab hw hua hvb
      have hsq : CommSq (homOfLE hua) f (homOfLE hab) (homOfLE hvb) := ⟨Subsingleton.elim _ _⟩
      have : HasLiftingProperty f (homOfLE hab) := hf (homOfLE hab) hw
      exact leOfHom hsq.lift
    · intro h a b g hg
      refine ⟨fun {t} {r} hsq => ?_⟩
      exact ⟨⟨homOfLE (h a b (leOfHom g) hg (leOfHom t) (leOfHom r)),
        Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  have htriv_fib : trivialFibrations P = weakEquivalences P := by
    ext a b f
    exact ⟨fun hf => hf.2, fun hf => ⟨trivial, hf⟩⟩
  have hfac2 : MorphismProperty.HasFactorization (cofibrations P) (trivialFibrations P) := ⟨by
    intro u v f
    obtain ⟨m, hum, hmv, hllp_m, hw_m⟩ := h_fact2 u v (leOfHom f)
    refine ⟨{
      Z := m
      i := homOfLE hum
      p := homOfLE hmv
      fac := Subsingleton.elim _ _
      hi := (hllp_iff (homOfLE hum)).mpr hllp_m
      hp := by rw [htriv_fib]; exact hw_m }⟩⟩
  have hwfs2 : MorphismProperty.IsWeakFactorizationSystem (cofibrations P) (trivialFibrations P) := by
    refine @MorphismProperty.IsWeakFactorizationSystem.mk' P _ _ _ hfac2 (hRetract _) (hRetract _) ?_
    intro a b c d i p hi hp
    rw [htriv_fib] at hp
    exact hllp i p hi hp
  have htriv_cof : ∀ {u v : P} (f : u ⟶ v), trivialCofibrations P f → u = v := by
    intro u v f hf
    rcases hf with ⟨hi, hw⟩
    exact le_antisymm (leOfHom f) ((hllp_iff f).mp hi u v (leOfHom f) hw le_rfl le_rfl)
  have hfac1 : MorphismProperty.HasFactorization (trivialCofibrations P) (fibrations P) := ⟨by
    intro u v f
    exact ⟨{
      Z := u
      i := 𝟙 u
      p := f
      fac := Subsingleton.elim _ _
      hi := ⟨fun _ _ g _ => ⟨fun {t _} _ => ⟨⟨t, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩,
        h_refl u⟩
      hp := trivial }⟩⟩
  have hwfs1 : MorphismProperty.IsWeakFactorizationSystem (trivialCofibrations P) (fibrations P) := by
    refine @MorphismProperty.IsWeakFactorizationSystem.mk' P _ _ _ hfac1 (hRetract _) (hRetract _) ?_
    intro a b c d i p hi _
    have hab := htriv_cof i hi
    subst hab
    exact ⟨fun {t _} _ => ⟨⟨t, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
  exact @ModelCategory.mk' P _ _ _ _ _ _ h2of3_mp hwfs2 hwfs1

local instance instMCA : ModelCategory PA :=
  mkPosetModel PA P5.wA (fun a => by cases a <;> rfl) P5.wA_2of3 P5.wA_fact2

local instance instMCB : ModelCategory PB :=
  mkPosetModel PB P5.wB (fun a => by cases a <;> rfl) P5.wB_2of3 P5.wB_fact2

private lemma po_eq_sup {P : Type} [Lattice P] [BoundedOrder P]
    {a b c d : P} {f : b ⟶ a} {g : b ⟶ c} {inl : a ⟶ d} {inr : c ⟶ d}
    (h : IsPushout f g inl inr) : d = a ⊔ c := by
  have hd1 : a ⊔ c ≤ d := sup_le (leOfHom inl) (leOfHom inr)
  have hd2 : d ≤ a ⊔ c := by
    have hsq : IsPushout f g inl inr := h
    let desc := hsq.isColimit.desc (PushoutCocone.mk (homOfLE (le_sup_left : a ≤ a ⊔ c))
      (homOfLE (le_sup_right : c ≤ a ⊔ c)) (Subsingleton.elim _ _))
    exact leOfHom desc
  exact le_antisymm hd2 hd1

private lemma y_eq_bot (y' : P5) (hyw : P5.wB y' P5.y = true)
    (hllp : ∀ a b : P5, a ≤ b → P5.wB a b = true → P5.bot ≤ a → y' ≤ b → y' ≤ a) :
    y' = P5.bot := by
  cases y'
  · rfl
  · exfalso; have := hllp P5.bot P5.y (by decide) rfl (by decide) le_rfl; revert this; decide
  · exfalso; revert hyw; decide
  · exfalso; revert hyw; decide
  · exfalso; revert hyw; decide

private lemma x_eq_bot (x' : P5) (hxw : P5.wB x' P5.x = true)
    (hllp : ∀ a b : P5, a ≤ b → P5.wB a b = true → P5.bot ≤ a → x' ≤ b → x' ≤ a) :
    x' = P5.bot := by
  cases x'
  · rfl
  · exfalso; have := hllp P5.bot P5.y (by decide) rfl (by decide) le_rfl; revert this; decide
  · exfalso; have := hllp P5.bot P5.x (by decide) rfl (by decide) le_rfl; revert this; decide
  · exfalso; revert hxw; decide
  · exfalso; revert hxw; decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261651.main) := by
  intro hmain
  let L : PA ⥤ PB := { obj := fun x' => x', map := fun f => homOfLE (leOfHom f) }
  let R : PB ⥤ PA := { obj := fun x' => x', map := fun f => homOfLE (leOfHom f) }
  have hAdj : L ⊣ R := Adjunction.mkOfHomEquiv
    { homEquiv := fun x' y' => ⟨fun f => homOfLE (leOfHom f), fun g => homOfLE (leOfHom g),
        fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩ }
  have hQuillen : IsQuillenAdjunction L R := by
    refine ⟨⟨hAdj⟩, fun {X Y} f hf => ?_, fun {X Y} f hf hw => ?_⟩
    · rw [cofibration_iff] at hf ⊢
      intro a b g hg
      let aA : PA := a
      let bA : PA := b
      have hgA : weakEquivalences PA (homOfLE (leOfHom g) : aA ⟶ bA) := by
        change P5.wA a b = true
        change P5.wB a b = true at hg
        revert hg; cases a <;> cases b <;> decide
      have hl : HasLiftingProperty f (homOfLE (leOfHom g) : aA ⟶ bA) := hf _ hgA
      refine ⟨fun {t r} _ => ?_⟩
      have hsqA : CommSq (homOfLE (leOfHom t) : X ⟶ aA) f
          (homOfLE (leOfHom g) : aA ⟶ bA) (homOfLE (leOfHom r) : Y ⟶ bA) := ⟨Subsingleton.elim _ _⟩
      have : HasLiftingProperty f (homOfLE (leOfHom g) : aA ⟶ bA) := hl
      exact ⟨⟨homOfLE (leOfHom hsqA.lift), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    · rw [cofibration_iff] at hf
      rw [weakEquivalence_iff] at hw ⊢
      have hXY : X = Y := by
        have hsq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨Subsingleton.elim _ _⟩
        have : HasLiftingProperty f f := hf f hw
        exact le_antisymm (leOfHom f) (leOfHom hsq.lift)
      subst hXY; cases X <;> rfl
  have hLP : IsLeftProper PA := by
    intro a b c d f g inl inr hpo hg hf
    have hd := po_eq_sup hpo
    subst hd
    rw [cofibration_iff] at hg
    rw [weakEquivalence_iff] at hf ⊢
    have hllp : ∀ u v : P5, P5.leBool u v = true → P5.wA u v = true →
        P5.leBool b u = true → P5.leBool c v = true → P5.leBool c u = true := by
      intro u v huv hw hbu hcv
      let uA : PA := u
      let vA : PA := v
      have hsq : CommSq (homOfLE (show b ≤ uA from hbu)) g
          (homOfLE (show uA ≤ vA from huv)) (homOfLE (show c ≤ vA from hcv)) :=
        ⟨Subsingleton.elim _ _⟩
      have : HasLiftingProperty g (homOfLE (show uA ≤ vA from huv)) := hg _ hw
      exact leOfHom hsq.lift
    have hba : P5.leBool b a = true := leOfHom f
    have hbc : P5.leBool b c = true := leOfHom g
    have hf' : P5.wA b a = true := hf
    change P5.wA c (P5.supOp a c) = true
    clear f g inl inr hpo hg hf
    revert hba hbc hf' hllp
    cases a <;> cases b <;> cases c <;> decide
  let yA : PA := P5.y
  let xA : PA := P5.x
  let zA : PA := P5.z
  let f : yA ⟶ xA := homOfLE rfl
  let g : yA ⟶ zA := homOfLE rfl
  have hg_cof : Cofibration g := by
    rw [cofibration_iff]
    intro a b _ hp
    refine ⟨fun {t r} _ => ?_⟩
    have hle : zA ≤ a := by
      have ha : P5.leBool P5.y a = true := leOfHom t
      have hb : P5.leBool P5.z b = true := leOfHom r
      have hp' : P5.wA a b = true := hp
      change P5.leBool P5.z a = true
      revert ha hb hp'; cases a <;> cases b <;> decide
    exact ⟨⟨homOfLE hle, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  have hhp := hmain PA PB L R hQuillen hLP f g hg_cof
  rcases hhp with ⟨x', y', z', f', g', wx, wy, wz, hy', hf', hg', hwx, hwy, hwz, _, _, ⟨hiso⟩⟩
  have cof_PB_llp : ∀ {u v : PB} (h : u ⟶ v), Cofibration h →
      ∀ a b : P5, a ≤ b → P5.wB a b = true → (u : P5) ≤ a → (v : P5) ≤ b → (v : P5) ≤ a := by
    intro u v h hc a b hab hw hua hvb
    rw [cofibration_iff] at hc
    let aB : PB := a
    let bB : PB := b
    have hsq : CommSq (homOfLE (show u ≤ aB from hua)) h
        (homOfLE (show aB ≤ bB from hab)) (homOfLE (show v ≤ bB from hvb)) :=
      ⟨Subsingleton.elim _ _⟩
    have : HasLiftingProperty h (homOfLE (show aB ≤ bB from hab)) := hc _ hw
    exact leOfHom hsq.lift
  have hinit : (⊥_ PB : P5) = P5.bot := le_antisymm (leOfHom (initial.to (P5.bot : PB))) bot_le
  have hy_bot : (y' : P5) = P5.bot := by
    have hllp := cof_PB_llp (initial.to y') hy'
    rw [hinit] at hllp
    rw [weakEquivalence_iff] at hwy
    exact y_eq_bot y' hwy hllp
  have hz_z : (z' : P5) = P5.z := by
    rw [weakEquivalence_iff] at hwz
    have hzw : P5.wB z' P5.z = true := hwz
    cases z' <;> first | rfl | (exfalso; revert hzw; decide)
  have hx_bot : (x' : P5) = P5.bot := by
    have hllp := cof_PB_llp f' hf'
    rw [hy_bot] at hllp
    rw [weakEquivalence_iff] at hwx
    exact x_eq_bot x' hwx hllp
  have hpo1 : pushout (L.map f) (L.map g) = (P5.top : PB) :=
    po_eq_sup (IsPushout.of_hasPushout (L.map f) (L.map g))
  have hpo2 : pushout f' g' = (P5.z : PB) := by
    have h := po_eq_sup (IsPushout.of_hasPushout f' g')
    rw [h, show (x' ⊔ z' : PB) = (P5.bot ⊔ P5.z : PB) from congrArg₂ (· ⊔ ·) hx_bot hz_z]
    rfl
  rw [hpo1, hpo2] at hiso
  let invF : PB ⥤ Fin 2 :=
    { obj := fun u => match (u : P5) with | P5.top => (1 : Fin 2) | _ => (0 : Fin 2)
      map := fun {u v} h => homOfLE (by
        have huv : P5.leBool u v = true := leOfHom h
        revert huv; cases u <;> cases v <;> decide) }
  have hinv : (weakEquivalences PB).IsInvertedBy invF := by
    intro u v h hw
    have hw' : P5.wB u v = true := hw
    have heq : invF.obj u = invF.obj v := by
      revert hw'; cases u <;> cases v <;> decide
    exact ⟨⟨homOfLE heq.symm.le, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  let G := Localization.lift invF hinv (weakEquivalences PB).Q
  let natIso := Localization.fac invF hinv (weakEquivalences PB).Q
  have isoFin : (1 : Fin 2) ≅ (0 : Fin 2) :=
    (natIso.symm.app (P5.top : PB)) ≪≫ G.mapIso hiso ≪≫ (natIso.app (P5.z : PB))
  have h10 : (1 : Fin 2) ≤ (0 : Fin 2) := leOfHom isoFin.hom
  revert h10
  decide
