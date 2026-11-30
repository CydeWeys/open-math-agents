import OMAStatements.S_mo_64383

namespace OMA.P_mo_64383

open OMA.S_mo_64383

private lemma build_path {V : Type*} (R : V → V → Prop) {T : Set V} {s : V}
    (hs : s ∈ T) (hstep : ∀ v ∈ T, ∃ w ∈ T, R v w) : HasPath R s T := by
  classical
  let f : ℕ → {v : V // v ∈ T} := Nat.rec ⟨s, hs⟩ fun _ prev =>
    ⟨Classical.choose (hstep prev.1 prev.2),
      (Classical.choose_spec (hstep prev.1 prev.2)).1⟩
  refine ⟨fun i => (f i).1, rfl, fun i => ?_, fun i => (f i).2⟩
  exact (Classical.choose_spec (hstep (f i).1 (f i).2)).2

private theorem main_proof : ∀ (V : Type*) (N : Set (Set V)),
    (∃ (s : V) (E : V → V → Prop),
      (∀ v, ∃ w, E v w) ∧ ∀ X, X ∈ N ↔ HasPath E s X) ↔
    (∀ X ∈ N, ∀ Y, X ⊆ Y → Y ∈ N) ∧
    ∃ (s : V) (c : Rejected N s → V),
      (∀ U, c U ∈ U.val) ∧ (∀ v, ∃ w, w ∉ forbidden c v) ∧
      ∀ X ∈ N, ∃ T : Set V, T ⊆ X ∧ s ∈ T ∧
        ∀ v ∈ T, ∃ w ∈ T, w ∉ forbidden c v := by
  intro V N
  constructor
  · rintro ⟨s, E, hE_ser, hN_iff⟩
    refine ⟨?_, s, ?_⟩
    · intro X hX Y hXY
      rw [hN_iff] at hX ⊢
      rcases hX with ⟨p, hp0, hpE, hpX⟩
      exact ⟨p, hp0, hpE, fun i => hXY (hpX i)⟩
    · have hno : ∀ U : Rejected N s, ∃ v ∈ U.val, ∀ w ∈ U.val, ¬ E v w := by
        intro U
        by_contra h
        push Not at h
        have hpath := build_path E U.2.1 h
        exact U.2.2 ((hN_iff U.val).mpr hpath)
      let c : Rejected N s → V := fun U => Classical.choose (hno U)
      have hc_mem : ∀ U, c U ∈ U.val := fun U => (Classical.choose_spec (hno U)).1
      have hc_no_edge : ∀ U w, w ∈ U.val → ¬ E (c U) w :=
        fun U w hw => (Classical.choose_spec (hno U)).2 w hw
      have hE_forb : ∀ v w, E v w → w ∉ forbidden c v := by
        intro v w hev hw
        rcases hw with ⟨U, rfl, hwU⟩
        exact hc_no_edge U w hwU hev
      refine ⟨c, hc_mem, ?_, ?_⟩
      · intro v
        obtain ⟨w, hev⟩ := hE_ser v
        exact ⟨w, hE_forb v w hev⟩
      · intro X hX
        obtain ⟨p, hp0, hpE, hpX⟩ := (hN_iff X).mp hX
        refine ⟨Set.range p, ?_, ⟨0, hp0⟩, ?_⟩
        · rintro _ ⟨i, rfl⟩
          exact hpX i
        · rintro _ ⟨i, rfl⟩
          exact ⟨p (i + 1), ⟨i + 1, rfl⟩, hE_forb (p i) (p (i + 1)) (hpE i)⟩
  · rintro ⟨hup, s, c, hc_mem, hc_ser, hc_N⟩
    let E : V → V → Prop := fun v w => w ∉ forbidden c v
    refine ⟨s, E, hc_ser, fun X => ⟨fun hX => ?_, fun hpath => ?_⟩⟩
    · obtain ⟨T, hTX, hsT, hstep⟩ := hc_N X hX
      obtain ⟨p, hp0, hpE, hpT⟩ := build_path E hsT hstep
      exact ⟨p, hp0, hpE, fun i => hTX (hpT i)⟩
    · obtain ⟨p, hp0, hpE, hpX⟩ := hpath
      by_contra hXn
      have hYn : Set.range p ∉ N := by
        intro hY
        apply hXn
        refine hup (Set.range p) hY X ?_
        rintro _ ⟨i, rfl⟩
        exact hpX i
      let U : Rejected N s := ⟨Set.range p, ⟨⟨0, hp0⟩, hYn⟩⟩
      obtain ⟨i, hi⟩ := hc_mem U
      have hforb : p (i + 1) ∈ forbidden c (p i) := ⟨U, hi.symm, ⟨i + 1, rfl⟩⟩
      exact hpE i hforb

end OMA.P_mo_64383

theorem OMA.solution : type_of% @OMA.S_mo_64383.main :=
  OMA.P_mo_64383.main_proof
