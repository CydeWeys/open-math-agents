import OMAStatements.S_mo_337136

/-!
# Proof of `OMA.S_mo_337136.main`

For `a : R`, `ann a ⊔ ann b = ⊤` is equivalent to `b ∈ torsionIdeal a`:
if `u * a = 0`, `v * b = 0`, `u + v = 1`, then `s = v` satisfies `s * a = a` and `s * b = 0`;
conversely, if `s * a = a` and `s * b = 0`, then `(1 - s) + s = 1` with `1 - s ∈ ann a` and
`s ∈ ann b`. Moreover `Ideal.span {a} ⊓ torsionIdeal a = ⊥`, from which both directions of the
characterization follow directly.
-/

namespace Proof337136

lemma span_inter_torsionIdeal_eq_bot {R : Type*} [CommRing R] (a : R) :
    Disjoint (Ideal.span {a}) (OMA.S_mo_337136.torsionIdeal a) := by
  rw [disjoint_iff, eq_bot_iff]
  intro r hr
  rw [Ideal.mem_inf, Ideal.mem_span_singleton] at hr
  rcases hr with ⟨⟨c, rfl⟩, s, hsa, hsr⟩
  rw [Ideal.mem_bot]
  calc
    a * c = (s * a) * c := by rw [hsa]
    _ = s * (a * c) := mul_assoc s a c
    _ = 0 := hsr

lemma ann_sup_eq_top_iff_mem_torsionIdeal {R : Type*} [CommRing R] (a b : R) :
    OMA.S_mo_337136.ann a ⊔ OMA.S_mo_337136.ann b = ⊤ ↔ b ∈ OMA.S_mo_337136.torsionIdeal a := by
  constructor
  · intro h
    have h1 : (1 : R) ∈ OMA.S_mo_337136.ann a ⊔ OMA.S_mo_337136.ann b := by
      rw [h]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at h1
    rcases h1 with ⟨u, hu, v, hv, huv⟩
    change u * a = 0 at hu
    change v * b = 0 at hv
    refine ⟨v, ?_, hv⟩
    calc
      v * a = (1 - u) * a := by rw [← huv, add_sub_cancel_left]
      _ = a - u * a := by rw [sub_mul, one_mul]
      _ = a := by rw [hu, sub_zero]
  · rintro ⟨s, hsa, hsb⟩
    rw [eq_top_iff]
    intro r _
    have hu : 1 - s ∈ OMA.S_mo_337136.ann a := by
      change (1 - s) * a = 0
      rw [sub_mul, one_mul, hsa, sub_self]
    have hv : s ∈ OMA.S_mo_337136.ann b := hsb
    have h1 : (1 : R) ∈ OMA.S_mo_337136.ann a ⊔ OMA.S_mo_337136.ann b :=
      Submodule.mem_sup.mpr ⟨1 - s, hu, s, hv, sub_add_cancel 1 s⟩
    simpa using Ideal.mul_mem_left _ r h1

lemma main_proof :
    ∀ (R : Type*) [CommRing R] (a : R),
      (∀ b : R, Disjoint (Ideal.span {a}) (Ideal.span {b}) →
        OMA.S_mo_337136.ann a ⊔ OMA.S_mo_337136.ann b = ⊤) ↔
      ∀ J : Ideal (R ⧸ OMA.S_mo_337136.torsionIdeal a), J ≠ ⊥ →
        ¬ Disjoint J (Ideal.span {Ideal.Quotient.mk (OMA.S_mo_337136.torsionIdeal a) a}) := by
  intro R _ a
  let I := OMA.S_mo_337136.torsionIdeal a
  let π := Ideal.Quotient.mk I
  constructor
  · intro h J hJ hdisj
    have hne : ∃ x ∈ J, x ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hJ
      rw [eq_bot_iff]
      intro x hx
      exact Ideal.mem_bot.mpr (hall x hx)
    rcases hne with ⟨x, hxJ, hx0⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hdisj_ab : Disjoint (Ideal.span {a}) (Ideal.span {b}) := by
      rw [disjoint_iff, eq_bot_iff]
      intro r hr
      rw [Ideal.mem_inf] at hr
      rcases hr with ⟨hra, hrb⟩
      have hπr_a : π r ∈ Ideal.span {π a} := by
        rw [Ideal.mem_span_singleton] at hra ⊢
        rcases hra with ⟨c, rfl⟩
        exact ⟨π c, by rw [map_mul]⟩
      have hπr_J : π r ∈ J := by
        rw [Ideal.mem_span_singleton] at hrb
        rcases hrb with ⟨d, rfl⟩
        rw [map_mul, mul_comm]
        exact J.mul_mem_left (π d) hxJ
      have hπr_zero : π r = 0 := by
        have hmem : π r ∈ J ⊓ Ideal.span {π a} := ⟨hπr_J, hπr_a⟩
        rw [hdisj.eq_bot, Ideal.mem_bot] at hmem
        exact hmem
      have hrI : r ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hπr_zero
      have hmem : r ∈ Ideal.span {a} ⊓ I := ⟨hra, hrI⟩
      rw [(span_inter_torsionIdeal_eq_bot a).eq_bot] at hmem
      exact hmem
    have htop := h b hdisj_ab
    have hbI : b ∈ I := (ann_sup_eq_top_iff_mem_torsionIdeal a b).mp htop
    exact hx0 ((Ideal.Quotient.eq_zero_iff_mem).mpr hbI)
  · intro h b hdisj_ab
    rw [ann_sup_eq_top_iff_mem_torsionIdeal]
    by_contra hbI
    have hπb0 : π b ≠ 0 := fun h0 => hbI ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have hJne : Ideal.span {π b} ≠ ⊥ := by
      intro hbot
      apply hπb0
      have : π b ∈ (⊥ : Ideal (R ⧸ I)) := hbot ▸ Ideal.subset_span (Set.mem_singleton (π b))
      exact Ideal.mem_bot.mp this
    have hnd := h (Ideal.span {π b}) hJne
    have hne : ∃ y ∈ Ideal.span {π b} ⊓ Ideal.span {π a}, y ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hnd
      rw [disjoint_iff, eq_bot_iff]
      intro y hy
      exact Ideal.mem_bot.mpr (hall y hy)
    rcases hne with ⟨y, ⟨hyb, hya⟩, hy0⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hyb hya
    rcases hyb with ⟨d', hd'⟩
    rcases hya with ⟨c', hc'⟩
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d'
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c'
    have hdiff : π (a * c - b * d) = 0 := by
      rw [map_sub, map_mul, map_mul, ← hc', ← hd', sub_self]
    have hdiffI : a * c - b * d ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hdiff
    rcases hdiffI with ⟨s, hsa, hsdiff⟩
    have h_eq : a * c = b * (s * d) := by
      have h1 : s * (a * c - b * d) = 0 := hsdiff
      rw [mul_sub, ← mul_assoc, hsa, mul_left_comm s b d] at h1
      exact sub_eq_zero.mp h1
    have hmem : a * c ∈ Ideal.span {a} ⊓ Ideal.span {b} := by
      refine ⟨Ideal.mem_span_singleton.mpr ⟨c, rfl⟩, Ideal.mem_span_singleton.mpr ⟨s * d, h_eq⟩⟩
    rw [hdisj_ab.eq_bot, Ideal.mem_bot] at hmem
    apply hy0
    rw [hc', ← map_mul, hmem, map_zero]

end Proof337136

theorem OMA.solution : type_of% @OMA.S_mo_337136.main :=
  Proof337136.main_proof
