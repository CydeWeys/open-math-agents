import OMAStatements.S_mo_161692
import Mathlib.Logic.Basic

open OMA.S_mo_161692

private lemma RGraphHom.ext' {G H : RGraph} {f g : RGraphHom G H}
    (hv : f.toV = g.toV)
    (he : ∀ {x y : G.V} (e : G.E x y), HEq (f.toE e) (g.toE e)) : f = g := by
  cases f
  cases g
  simp only at hv
  subst hv
  congr
  funext x y e
  exact eq_of_heq (he e)

private lemma sigma_heq {α : Type} {P : α → α → Type} {a₁ a₂ b₁ b₂ : α}
    {x₁ : P a₁ b₁} {x₂ : P a₂ b₂}
    (h : (⟨a₁, b₁, x₁⟩ : Σ a b, P a b) = ⟨a₂, b₂, x₂⟩) : HEq x₁ x₂ := by
  cases h
  rfl

private lemma isIdEdge_map {G H : RGraph} (f : RGraphHom G H) {x y : G.V} {e : G.E x y}
    (h : IsIdEdge e) : IsIdEdge (f.toE e) := by
  rcases h with ⟨rfl, rfl⟩
  exact ⟨rfl, f.map_id x⟩

private lemma eqRec_heq' {α : Sort*} {P : α → Sort*} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  subst h
  rfl

private lemma eqRec_heq'' {α : Sort*} {a b : α} {P : ∀ x : α, a = x → Sort*}
    (h : a = b) (x : P a rfl) : HEq (@Eq.rec α a P x b h) x := by
  subst h
  rfl

private lemma freeCatMapPath_heq_cast {G H : RGraph} (f : RGraphHom G H)
    {x x' y y' : G.V} (hx : x = x') (hy : y = y')
    {p : IdFreePath G x y} {q : IdFreePath G x' y'} (hpq : HEq p q) :
    HEq (freeCatMapPath f p) (freeCatMapPath f q) := by
  subst hx
  subst hy
  cases eq_of_heq hpq
  rfl

private lemma freeCatMapPath_comp {G H K : RGraph} (g : RGraphHom H K) (f : RGraphHom G H) :
    ∀ {x y : G.V} (p : IdFreePath G x y),
      HEq (freeCatMapPath (RGraphHom.comp g f) p) (freeCatMapPath g (freeCatMapPath f p))
  | _, _, IdFreePath.nil _ => HEq.rfl
  | _, _, IdFreePath.cons e _ p => by
    have ih := freeCatMapPath_comp g f p
    simp only [freeCatMapPath]
    by_cases hf : IsIdEdge (f.toE e)
    · have hgf : IsIdEdge ((RGraphHom.comp g f).toE e) := isIdEdge_map g hf
      simp only [dif_pos hf, dif_pos hgf]
      have h1 : HEq ((Classical.choose hgf).symm ▸ freeCatMapPath (RGraphHom.comp g f) p)
          (freeCatMapPath (RGraphHom.comp g f) p) := eqRec_heq'' _ _
      have h2 : HEq (freeCatMapPath g ((Classical.choose hf).symm ▸ freeCatMapPath f p))
          (freeCatMapPath g (freeCatMapPath f p)) :=
        freeCatMapPath_heq_cast g (Classical.choose hf) rfl (eqRec_heq'' _ _)
      exact h1.trans (ih.trans h2.symm)
    · simp only [dif_neg hf]
      by_cases hg : IsIdEdge ((RGraphHom.comp g f).toE e)
      · have hg' : IsIdEdge (g.toE (f.toE e)) := hg
        simp only [dif_pos hg, dif_pos hg', freeCatMapPath]
        have h1 : HEq ((Classical.choose hg).symm ▸ freeCatMapPath (RGraphHom.comp g f) p)
            (freeCatMapPath (RGraphHom.comp g f) p) := eqRec_heq'' _ _
        have h2 : HEq ((Classical.choose hg').symm ▸ freeCatMapPath g (freeCatMapPath f p))
            (freeCatMapPath g (freeCatMapPath f p)) := eqRec_heq'' _ _
        exact h1.trans (ih.trans h2.symm)
      · have hg' : ¬ IsIdEdge (g.toE (f.toE e)) := hg
        simp only [dif_neg hg, dif_neg hg', freeCatMapPath]
        have hfx : freeCatMapPath (RGraphHom.comp g f) p =
            freeCatMapPath g (freeCatMapPath f p) := eq_of_heq ih
        change HEq (IdFreePath.cons ((RGraphHom.comp g f).toE e) hg (freeCatMapPath (RGraphHom.comp g f) p))
          (IdFreePath.cons (g.toE (f.toE e)) hg' (freeCatMapPath g (freeCatMapPath f p)))
        rw [hfx]
        rfl

private lemma freeCatMap_comp {G H K : RGraph} (g : RGraphHom H K) (f : RGraphHom G H) :
    freeCatMap (RGraphHom.comp g f) = RGraphHom.comp (freeCatMap g) (freeCatMap f) :=
  RGraphHom.ext' rfl fun e ↦ freeCatMapPath_comp g f e

private structure PbV {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) where
  b : B.V
  c : C.V
  eqV : f.toV b = g.toV c

private lemma PbV.ext' {B C D : RGraph} {f : RGraphHom B D} {g : RGraphHom C D}
    {x y : PbV f g} (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  simp only at hb hc
  subst hb
  subst hc
  rfl

private structure PbE {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D)
    (x y : PbV f g) where
  eb : B.E x.b y.b
  ec : C.E x.c y.c
  eqE : HEq (f.toE eb) (g.toE ec)

private def pbGraph {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) : RGraph where
  V := PbV f g
  E := PbE f g
  idEdge x :=
    { eb := B.idEdge x.b
      ec := C.idEdge x.c
      eqE := by
        rw [f.map_id x.b, g.map_id x.c]
        have h := x.eqV
        rw [h] }

private def pbFst {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) :
    RGraphHom (pbGraph f g) B where
  toV x := x.b
  toE e := e.eb
  map_id _ := rfl

private def pbSnd {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) :
    RGraphHom (pbGraph f g) C where
  toV x := x.c
  toE e := e.ec
  map_id _ := rfl

private lemma pb_comm {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) :
    RGraphHom.comp f (pbFst f g) = RGraphHom.comp g (pbSnd f g) := by
  refine RGraphHom.ext' (funext fun x ↦ x.eqV) fun e ↦ e.eqE

private lemma not_isIdEdge_of_fst {B C D : RGraph} {f : RGraphHom B D} {g : RGraphHom C D}
    {x y : PbV f g} {e : PbE f g x y} (h : ¬ IsIdEdge e.eb) :
    ¬ IsIdEdge (G := pbGraph f g) e :=
  fun hid ↦ h (isIdEdge_map (pbFst f g) hid)

private lemma not_isIdEdge_of_snd {B C D : RGraph} {f : RGraphHom B D} {g : RGraphHom C D}
    {x y : PbV f g} {e : PbE f g x y} (h : ¬ IsIdEdge e.ec) :
    ¬ IsIdEdge (G := pbGraph f g) e :=
  fun hid ↦ h (isIdEdge_map (pbSnd f g) hid)

private def pathLen {G : RGraph} : ∀ {x y : G.V}, IdFreePath G x y → Nat
  | _, _, IdFreePath.nil _ => Nat.zero
  | _, _, IdFreePath.cons _ _ p => Nat.succ (pathLen p)

private lemma nil_not_heq_cons {G : RGraph} {x₁ x₂ y z₂ : G.V}
    {e : G.E x₂ y} {he : ¬ IsIdEdge e} {p : IdFreePath G y z₂}
    (hx : x₁ = x₂) (hz : x₁ = z₂)
    (h : HEq (IdFreePath.nil x₁) (IdFreePath.cons e he p)) : False := by
  subst hx
  subst hz
  cases eq_of_heq h

private lemma cons_heq_cons {G : RGraph} {x₁ x₂ y₁ y₂ z₁ z₂ : G.V}
    {e₁ : G.E x₁ y₁} {he₁ : ¬ IsIdEdge e₁} {p₁ : IdFreePath G y₁ z₁}
    {e₂ : G.E x₂ y₂} {he₂ : ¬ IsIdEdge e₂} {p₂ : IdFreePath G y₂ z₂}
    (hx : x₁ = x₂) (hz : z₁ = z₂)
    (h : HEq (IdFreePath.cons e₁ he₁ p₁) (IdFreePath.cons e₂ he₂ p₂)) :
    y₁ = y₂ ∧ HEq e₁ e₂ ∧ HEq p₁ p₂ := by
  subst hx
  subst hz
  cases eq_of_heq h
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private lemma idEdge_heq {G : RGraph} {x y : G.V} {e : G.E x y} (h : IsIdEdge e) :
    HEq e (G.idEdge x) := by
  rcases h with ⟨rfl, rfl⟩
  rfl

private lemma idFreePath_lift_aux {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) :
    ∀ (n : Nat) (b₀ b₁ : B.V) (c₀ c₁ : C.V)
      (eq₀ : f.toV b₀ = g.toV c₀) (eq₁ : f.toV b₁ = g.toV c₁)
      (α : IdFreePath B b₀ b₁) (β : IdFreePath C c₀ c₁),
      Nat.le (Nat.add (pathLen α) (pathLen β)) n →
      HEq (freeCatMapPath f α) (freeCatMapPath g β) →
      ∃ γ : IdFreePath (pbGraph f g) ⟨b₀, c₀, eq₀⟩ ⟨b₁, c₁, eq₁⟩,
        freeCatMapPath (pbFst f g) γ = α ∧ freeCatMapPath (pbSnd f g) γ = β := by
  intro n
  induction n with
  | zero =>
    intro b₀ b₁ c₀ c₁ eq₀ eq₁ α β hlen _
    cases α with
    | nil _ =>
      cases β with
      | nil _ =>
        let a : PbV f g := ⟨b₀, c₀, eq₀⟩
        exact ⟨@IdFreePath.nil (pbGraph f g) a, rfl, rfl⟩
      | cons _ _ _ => cases hlen
    | cons _ _ p' =>
      exfalso
      change pathLen p' + 1 + pathLen β ≤ 0 at hlen
      rw [Nat.succ_add] at hlen
      exact Nat.not_succ_le_zero _ hlen
  | succ n ih =>
    intro b₀ b₁ c₀ c₁ eq₀ eq₁ α β hlen heq
    cases α with
    | nil _ =>
      cases β with
      | nil _ =>
        let a : PbV f g := ⟨b₀, c₀, eq₀⟩
        exact ⟨@IdFreePath.nil (pbGraph f g) a, rfl, rfl⟩
      | @cons _ yc _ ec hec β' =>
        by_cases hgc : IsIdEdge (g.toE ec)
        · have hy : g.toV c₀ = g.toV yc := Classical.choose hgc
          let a₀ : PbV f g := ⟨b₀, c₀, eq₀⟩
          let a' : PbV f g := ⟨b₀, yc, eq₀.trans hy⟩
          let ep : PbE f g a₀ a' :=
            { eb := B.idEdge b₀
              ec := ec
              eqE := by
                rw [f.map_id b₀]
                have h1 := (idEdge_heq hgc).symm
                have h2 : HEq (D.idEdge (f.toV b₀)) (D.idEdge (g.toV c₀)) := by
                  rw [eq₀]
                exact h2.trans h1 }
          have hep : ¬ IsIdEdge (G := pbGraph f g) ep := not_isIdEdge_of_snd hec
          have heq' : HEq (freeCatMapPath f (IdFreePath.nil b₀)) (freeCatMapPath g β') := by
            have hstep : HEq (freeCatMapPath g (IdFreePath.cons ec hec β')) (freeCatMapPath g β') := by
              simp only [freeCatMapPath, dif_pos hgc]
              exact eqRec_heq'' _ _
            exact heq.trans hstep
          have hlen' : Nat.le (Nat.add (pathLen (IdFreePath.nil b₀)) (pathLen β')) n :=
            Nat.le_of_succ_le_succ hlen
          obtain ⟨γ', h1, h2⟩ := ih b₀ b₀ yc c₁ (eq₀.trans hy) eq₁ (IdFreePath.nil b₀) β' hlen' heq'
          refine ⟨IdFreePath.cons ep hep γ', ?_, ?_⟩
          · have hid1 : IsIdEdge ((pbFst f g).toE ep) := ⟨rfl, rfl⟩
            simp only [freeCatMapPath, dif_pos hid1, h1]
            rfl
          · have hnot2 : ¬ IsIdEdge ((pbSnd f g).toE ep) := hec
            simp only [freeCatMapPath, dif_neg hnot2, h2]
            rfl
        · exfalso
          have hfg := heq
          simp only [freeCatMapPath, dif_neg hgc] at hfg
          exact nil_not_heq_cons eq₀ eq₁ hfg
    | @cons _ yb _ eb heb α' =>
      by_cases hfb : IsIdEdge (f.toE eb)
      · have hy : f.toV b₀ = f.toV yb := Classical.choose hfb
        let a₀ : PbV f g := ⟨b₀, c₀, eq₀⟩
        let a' : PbV f g := ⟨yb, c₀, hy.symm.trans eq₀⟩
        let ep : PbE f g a₀ a' :=
          { eb := eb
            ec := C.idEdge c₀
            eqE := by
              rw [g.map_id c₀]
              have h1 := idEdge_heq hfb
              have h2 : HEq (D.idEdge (f.toV b₀)) (D.idEdge (g.toV c₀)) := by
                rw [eq₀]
              exact h1.trans h2 }
        have hep : ¬ IsIdEdge (G := pbGraph f g) ep := not_isIdEdge_of_fst heb
        have heq' : HEq (freeCatMapPath f α') (freeCatMapPath g β) := by
          have hstep : HEq (freeCatMapPath f (IdFreePath.cons eb heb α')) (freeCatMapPath f α') := by
            simp only [freeCatMapPath, dif_pos hfb]
            exact eqRec_heq'' _ _
          exact hstep.symm.trans heq
        have hlen' : Nat.le (Nat.add (pathLen α') (pathLen β)) n := by
          change pathLen α' + 1 + pathLen β ≤ n + 1 at hlen
          rw [Nat.succ_add] at hlen
          exact Nat.le_of_succ_le_succ hlen
        obtain ⟨γ', h1, h2⟩ := ih yb b₁ c₀ c₁ (hy.symm.trans eq₀) eq₁ α' β hlen' heq'
        refine ⟨IdFreePath.cons ep hep γ', ?_, ?_⟩
        · have hnot1 : ¬ IsIdEdge ((pbFst f g).toE ep) := heb
          simp only [freeCatMapPath, dif_neg hnot1, h1]
          rfl
        · have hid2 : IsIdEdge ((pbSnd f g).toE ep) := ⟨rfl, rfl⟩
          simp only [freeCatMapPath, dif_pos hid2, h2]
          rfl
      · cases β with
        | nil _ =>
          exfalso
          have hfg := heq
          simp only [freeCatMapPath, dif_neg hfb] at hfg
          exact nil_not_heq_cons eq₀.symm eq₁.symm hfg.symm
        | @cons _ yc _ ec hec β' =>
          by_cases hgc : IsIdEdge (g.toE ec)
          · have hy : g.toV c₀ = g.toV yc := Classical.choose hgc
            let a₀ : PbV f g := ⟨b₀, c₀, eq₀⟩
            let a' : PbV f g := ⟨b₀, yc, eq₀.trans hy⟩
            let ep : PbE f g a₀ a' :=
              { eb := B.idEdge b₀
                ec := ec
                eqE := by
                  rw [f.map_id b₀]
                  have h1 := (idEdge_heq hgc).symm
                  have h2 : HEq (D.idEdge (f.toV b₀)) (D.idEdge (g.toV c₀)) := by
                    rw [eq₀]
                  exact h2.trans h1 }
            have hep : ¬ IsIdEdge (G := pbGraph f g) ep := not_isIdEdge_of_snd hec
            have heq' : HEq (freeCatMapPath f (IdFreePath.cons eb heb α')) (freeCatMapPath g β') := by
              have hstep : HEq (freeCatMapPath g (IdFreePath.cons ec hec β')) (freeCatMapPath g β') := by
                simp only [freeCatMapPath, dif_pos hgc]
                exact eqRec_heq'' _ _
              exact heq.trans hstep
            have hlen' : Nat.le (Nat.add (pathLen (IdFreePath.cons eb heb α')) (pathLen β')) n :=
              Nat.le_of_succ_le_succ hlen
            obtain ⟨γ', h1, h2⟩ := ih b₀ b₁ yc c₁ (eq₀.trans hy) eq₁ (IdFreePath.cons eb heb α') β' hlen' heq'
            refine ⟨IdFreePath.cons ep hep γ', ?_, ?_⟩
            · have hid1 : IsIdEdge ((pbFst f g).toE ep) := ⟨rfl, rfl⟩
              simp only [freeCatMapPath, dif_pos hid1, h1]
              rfl
            · have hnot2 : ¬ IsIdEdge ((pbSnd f g).toE ep) := hec
              simp only [freeCatMapPath, dif_neg hnot2, h2]
              rfl
          · have hfg := heq
            simp only [freeCatMapPath, dif_neg hfb, dif_neg hgc] at hfg
            obtain ⟨hy, hed, htail⟩ := cons_heq_cons eq₀ eq₁ hfg
            let a₀ : PbV f g := ⟨b₀, c₀, eq₀⟩
            let a' : PbV f g := ⟨yb, yc, hy⟩
            let ep : PbE f g a₀ a' :=
              { eb := eb
                ec := ec
                eqE := hed }
            have hep : ¬ IsIdEdge (G := pbGraph f g) ep := not_isIdEdge_of_fst heb
            have hlen' : Nat.le (Nat.add (pathLen α') (pathLen β')) n := by
              have h1 : Nat.succ (Nat.add (pathLen α') (pathLen β')) =
                  Nat.add (Nat.succ (pathLen α')) (pathLen β') := by
                change (pathLen α' + pathLen β') + 1 = (pathLen α' + 1) + pathLen β'
                exact (Nat.succ_add (pathLen α') (pathLen β')).symm
              have h2 : Nat.le (Nat.add (Nat.succ (pathLen α')) (pathLen β')) (Nat.succ n) :=
                Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) _) hlen
              rw [← h1] at h2
              exact Nat.le_of_succ_le_succ h2
            obtain ⟨γ', h1, h2⟩ := ih yb b₁ yc c₁ hy eq₁ α' β' hlen' htail
            refine ⟨IdFreePath.cons ep hep γ', ?_, ?_⟩
            · have hnot1 : ¬ IsIdEdge ((pbFst f g).toE ep) := heb
              simp only [freeCatMapPath, dif_neg hnot1, h1]
              rfl
            · have hnot2 : ¬ IsIdEdge ((pbSnd f g).toE ep) := hec
              simp only [freeCatMapPath, dif_neg hnot2, h2]
              rfl

theorem OMA.solution : type_of% @OMA.S_mo_161692.main := by
  intro A B C D p q f g hwp
  have hcomm : RGraphHom.comp (freeCatMap f) (freeCatMap p) =
      RGraphHom.comp (freeCatMap g) (freeCatMap q) := by
    rw [← freeCatMap_comp, ← freeCatMap_comp, hwp.1]
  refine ⟨hcomm, fun X u v huv ↦ ?_⟩
  have hV : ∀ x : X.V, f.toV (u.toV x) = g.toV (v.toV x) := fun x ↦ by
    have h := congrArg RGraphHom.toV huv
    exact congrFun h x
  let pbV : X.V → PbV f g := fun x ↦ ⟨u.toV x, v.toV x, hV x⟩
  have hE_heq : ∀ {x y : X.V} (e : X.E x y),
      HEq (freeCatMapPath f (u.toE e)) (freeCatMapPath g (v.toE e)) := fun {x y} e ↦ by
    have h := congrArg (fun (m : RGraphHom X (freeCat D)) ↦
      (⟨m.toV x, m.toV y, m.toE e⟩ : Σ a b : D.V, IdFreePath D a b)) huv
    exact sigma_heq h
  have h_lift : ∀ {x y : X.V} (e : X.E x y),
      ∃ γ : IdFreePath (pbGraph f g) (pbV x) (pbV y),
        freeCatMapPath (pbFst f g) γ = u.toE e ∧
        freeCatMapPath (pbSnd f g) γ = v.toE e := fun {x y} e ↦
    idFreePath_lift_aux f g (Nat.add (pathLen (u.toE e)) (pathLen (v.toE e)))
      (u.toV x) (u.toV y) (v.toV x) (v.toV y) (hV x) (hV y)
      (u.toE e) (v.toE e) (Nat.le_refl _) (hE_heq e)
  classical
  let hP : RGraphHom X (freeCat (pbGraph f g)) :=
    { toV := pbV
      toE := fun {x y} e ↦
        if he : IsIdEdge e then
          Eq.rec (motive := fun y' _ ↦ IdFreePath (pbGraph f g) (pbV x) (pbV y'))
            (@IdFreePath.nil (pbGraph f g) (pbV x)) (Classical.choose he)
        else
          (h_lift e).choose
      map_id := fun x ↦ by
        have hx : IsIdEdge (X.idEdge x) := ⟨rfl, rfl⟩
        change (if he : IsIdEdge (X.idEdge x) then
          Eq.rec (motive := fun y' _ ↦ IdFreePath (pbGraph f g) (pbV x) (pbV y'))
            (@IdFreePath.nil (pbGraph f g) (pbV x)) (Classical.choose he)
          else (h_lift (X.idEdge x)).choose) = @IdFreePath.nil (pbGraph f g) (pbV x)
        rw [dif_pos hx] }
  have hp1 : RGraphHom.comp (freeCatMap (pbFst f g)) hP = u := by
    refine RGraphHom.ext' rfl fun {x y} e ↦ ?_
    change HEq (freeCatMapPath (pbFst f g) (hP.toE e)) (u.toE e)
    by_cases he : IsIdEdge e
    · rcases he with ⟨rfl, rfl⟩
      rw [hP.map_id x, u.map_id x]
      rfl
    · have hEq : hP.toE e = (h_lift e).choose := dif_neg he
      rw [hEq]
      exact heq_of_eq (h_lift e).choose_spec.1
  have hp2 : RGraphHom.comp (freeCatMap (pbSnd f g)) hP = v := by
    refine RGraphHom.ext' rfl fun {x y} e ↦ ?_
    change HEq (freeCatMapPath (pbSnd f g) (hP.toE e)) (v.toE e)
    by_cases he : IsIdEdge e
    · rcases he with ⟨rfl, rfl⟩
      rw [hP.map_id x, v.map_id x]
      rfl
    · have hEq : hP.toE e = (h_lift e).choose := dif_neg he
      rw [hEq]
      exact heq_of_eq (h_lift e).choose_spec.2
  obtain ⟨s, hs1, hs2⟩ := hwp.2 (pbGraph f g) (pbFst f g) (pbSnd f g) (pb_comm f g)
  refine ⟨RGraphHom.comp (freeCatMap s) hP, ?_, ?_⟩
  · have hcomp : RGraphHom.comp (freeCatMap p) (RGraphHom.comp (freeCatMap s) hP) =
        RGraphHom.comp (freeCatMap (RGraphHom.comp p s)) hP := by
      rw [freeCatMap_comp]
      rfl
    rw [hcomp, hs1, hp1]
  · have hcomp : RGraphHom.comp (freeCatMap q) (RGraphHom.comp (freeCatMap s) hP) =
        RGraphHom.comp (freeCatMap (RGraphHom.comp q s)) hP := by
      rw [freeCatMap_comp]
      rfl
    rw [hcomp, hs2, hp2]
