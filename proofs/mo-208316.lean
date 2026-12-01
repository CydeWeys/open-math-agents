import OMAStatements.S_mo_208316

/-!
# Proof of mo-208316

Let `m = n - k`. When `k = 0`, `¬ 0 ∣ n` gives `n > 0`, so `a = (1, 0)` is nonzero and central.
When `k > 0`, we have `m > 0` and `¬ k ∣ m`. Representing `l` by `(X, Y)` via the trace pairing
`l(U, V) = tr(X * U) + tr(Y * V)`, the condition `∀ b, l([a, b]) = 0` holds whenever
`Y * A₁ = 0` and `X * A₁ - A₁ * X = A₂ * Y`.

* If `Y` is not surjective (`Fin m → ℂ` to `Fin k → ℂ`), choosing a nonzero linear functional
  vanishing on `range Y` yields a nonzero rank-one `A₂` with `A₂ * Y = 0`, and `a = (0, A₂)`.
* If `Y` is surjective, let `W = ker Y` (codimension `k`) and define the descending chain
  `V 0 = ⊤`, `V 1 = W`, `V (j + 2) = V (j + 1) ⊓ X⁻¹(V (j + 1))`.
  - If `V m ≠ ⊥`, then `V m` is a nonzero `X`-invariant subspace of `W`, so over `ℂ` it contains
    an eigenvector `v₀` of `X` with eigenvalue `λ`. Choosing a nonzero functional `φ` vanishing
    on `(X - λI)(W)` (of dimension `≤ m - k < m`) gives `A₁(z) = φ(z) • v₀`.
  - If `V m = ⊥`, the step drops `d j = dim(V j) - dim(V (j + 1))` are non-increasing with
    `d 0 = k` and sum `m`. Since `¬ k ∣ m`, at the least `s ≥ 1` with `d s < k` we have
    `V s ≠ ⊥`, `V s ⊔ X(V s) < V (s - 1)`, and `V (j - 1) = V j ⊔ X(V j)` for all `1 ≤ j < s`.
    Starting from a nonzero rank-one map `F_{s-1} : V (s - 1) → V s` vanishing on `V s ⊔ X(V s)`
    and lifting inductively via `F_{j-1}(v₁ + X v₂) = F_j(v₁) + X(F_j(v₂))` produces a nonzero
    `A₁ : E → W` commuting with `X` on `W`, which determines `A₂` via `Y * A₁ = 0` and
    `X * A₁ - A₁ * X = A₂ * Y`.
-/

namespace Mo208316Proof

open Matrix

private abbrev E (m : ℕ) := Fin m → ℂ

private lemma exists_nonzero_functional_vanishing {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Submodule ℂ V} (hS : S < ⊤) :
    ∃ φ : V →ₗ[ℂ] ℂ, φ ≠ 0 ∧ S ≤ LinearMap.ker φ := by
  have hne : ∃ v : V, v ∉ S := by
    by_contra hall
    push Not at hall
    exact hS.ne (eq_top_iff.mpr fun v _ => hall v)
  rcases hne with ⟨v, hv⟩
  let q : V ⧸ S := S.mkQ v
  have hq : q ≠ 0 := by
    intro h0
    exact hv ((Submodule.Quotient.mk_eq_zero S).mp h0)
  let L : Submodule ℂ (V ⧸ S) := Submodule.span ℂ {q}
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
  let e : ℂ ≃ₗ[ℂ] L := LinearEquiv.toSpanNonzeroSingleton ℂ (V ⧸ S) q hq
  let φ : V →ₗ[ℂ] ℂ :=
    (e.symm.toLinearMap.comp (Submodule.projectionOnto L C hC)).comp S.mkQ
  refine ⟨φ, ?_, ?_⟩
  · intro hφ0
    have hval : φ v = 1 := by
      have hqL : q ∈ L := Submodule.subset_span (Set.mem_singleton q)
      have hproj : Submodule.projectionOnto L C hC q = ⟨q, hqL⟩ :=
        Submodule.projectionOnto_apply_left hC ⟨q, hqL⟩
      have he1 : e 1 = ⟨q, hqL⟩ := by
        ext
        simp [e, LinearEquiv.toSpanNonzeroSingleton]
      show e.symm (Submodule.projectionOnto L C hC q) = 1
      rw [hproj, ← he1, LinearEquiv.symm_apply_apply]
    have : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = φ v := hval.symm
        _ = 0 := by rw [hφ0]; rfl
    exact one_ne_zero this
  · intro s hs
    show φ s = 0
    simp [φ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hs]

private lemma trace_repr {m k : ℕ}
    (l : (Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin k) ℂ) →ₗ[ℂ] ℂ) :
    ∃ (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin k) (Fin m) ℂ),
      ∀ U V, l (U, V) = (X * U).trace + (Y * V).trace := by
  let X : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun j i => l (Matrix.single i j 1, 0)
  let Y : Matrix (Fin k) (Fin m) ℂ := Matrix.of fun r j => l (0, Matrix.single j r 1)
  refine ⟨X, Y, fun U V => ?_⟩
  have hU : (U, (0 : Matrix (Fin m) (Fin k) ℂ)) =
      ∑ i : Fin m, ∑ j : Fin m, U i j • (Matrix.single i j (1 : ℂ), (0 : Matrix (Fin m) (Fin k) ℂ)) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      ext i j
      simp [Prod.fst_sum, Matrix.sum_apply, Matrix.single, ite_and]
    · rw [Prod.snd_sum]
      simp [Prod.snd_sum]
  have hV : ((0 : Matrix (Fin m) (Fin m) ℂ), V) =
      ∑ j : Fin m, ∑ r : Fin k, V j r • ((0 : Matrix (Fin m) (Fin m) ℂ), Matrix.single j r (1 : ℂ)) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      simp [Prod.fst_sum]
    · rw [Prod.snd_sum]
      ext j r
      simp [Prod.snd_sum, Matrix.sum_apply, Matrix.single, ite_and]
  have hlUV : l (U, V) = l (U, 0) + l (0, V) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  rw [hlUV]
  have hlU : l (U, 0) = (X * U).trace := by
    conv_lhs => rw [hU]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, X,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hlV : l (0, V) = (Y * V).trace := by
    conv_lhs => rw [hV]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply, Y,
      Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hlU, hlV]

private lemma radical_of_matrix_eqs {m k : ℕ}
    (l : (Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin k) ℂ) →ₗ[ℂ] ℂ)
    (X : Matrix (Fin m) (Fin m) ℂ) (Y : Matrix (Fin k) (Fin m) ℂ)
    (hl : ∀ U V, l (U, V) = (X * U).trace + (Y * V).trace)
    (A₁ : Matrix (Fin m) (Fin m) ℂ) (A₂ : Matrix (Fin m) (Fin k) ℂ)
    (h1 : Y * A₁ = 0) (h2 : X * A₁ - A₁ * X = A₂ * Y) :
    ∀ b : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin k) ℂ,
      l (A₁ * b.1 - b.1 * A₁, A₁ * b.2 - b.1 * A₂) = 0 := by
  intro ⟨B₁, B₂⟩
  rw [hl]
  have ht1 : (X * (A₁ * B₁ - B₁ * A₁)).trace = ((X * A₁ - A₁ * X) * B₁).trace := by
    rw [mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
    congr 1
    rw [Matrix.trace_mul_comm (X * B₁) A₁, ← Matrix.mul_assoc]
  have ht2 : (Y * (A₁ * B₂ - B₁ * A₂)).trace = ((Y * A₁) * B₂).trace - ((A₂ * Y) * B₁).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    rw [Matrix.trace_mul_comm (Y * B₁) A₂, ← Matrix.mul_assoc]
  rw [ht1, ht2, h1, h2]
  simp

private def chain {m : ℕ} (X : E m →ₗ[ℂ] E m) (W : Submodule ℂ (E m)) : ℕ → Submodule ℂ (E m)
  | 0 => ⊤
  | 1 => W
  | j + 2 => chain X W (j + 1) ⊓ (chain X W (j + 1)).comap X

private lemma chain_antitone_step {m : ℕ} (X : E m →ₗ[ℂ] E m) (W : Submodule ℂ (E m)) (j : ℕ) :
    chain X W (j + 1) ≤ chain X W j := by
  cases j with
  | zero => exact le_top
  | succ r => exact inf_le_left

private lemma chain_antitone {m : ℕ} (X : E m →ₗ[ℂ] E m) (W : Submodule ℂ (E m)) :
    Antitone (chain X W) :=
  antitone_nat_of_succ_le (chain_antitone_step X W)

private lemma chain_maps_to_prev {m : ℕ} (X : E m →ₗ[ℂ] E m) (W : Submodule ℂ (E m))
    (j : ℕ) {v : E m} (hv : v ∈ chain X W (j + 1)) : X v ∈ chain X W j := by
  cases j with
  | zero => trivial
  | succ r => exact hv.2

private lemma chain_mem_succ_iff {m : ℕ} (X : E m →ₗ[ℂ] E m) (W : Submodule ℂ (E m))
    {j : ℕ} (hj : 1 ≤ j) {v : E m} :
    v ∈ chain X W (j + 1) ↔ v ∈ chain X W j ∧ X v ∈ chain X W j := by
  cases j with
  | zero => omega
  | succ r => rfl

private lemma chain_stable_of_eq {m : ℕ} (X : E m →ₗ[ℂ] E m) (W : Submodule ℂ (E m))
    {j : ℕ} (hj : 1 ≤ j) (heq : chain X W (j + 1) = chain X W j) :
    ∀ t ≥ j, chain X W t = chain X W j := by
  intro t ht
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction r with
  | zero => simp
  | succ r ih =>
    have hge : 1 ≤ j + r := by omega
    rw [show j + (r + 1) = (j + r) + 1 by omega]
    ext v
    rw [chain_mem_succ_iff X W hge, ih (by omega)]
    have h1 : v ∈ chain X W (j + 1) ↔ v ∈ chain X W j := by rw [heq]
    rw [← h1, chain_mem_succ_iff X W hj]
    tauto

private lemma chain_stabilizes_at_m {m : ℕ} (X : E m →ₗ[ℂ] E m) (W : Submodule ℂ (E m))
    (_hm : 1 ≤ m) (hW_lt : Module.finrank ℂ W < m) :
    chain X W (m + 1) = chain X W m := by
  by_contra hne
  have hstrict : ∀ j, 1 ≤ j → j ≤ m →
      Module.finrank ℂ (chain X W (j + 1)) < Module.finrank ℂ (chain X W j) := by
    intro j hj1 hjm
    have hlt : chain X W (j + 1) < chain X W j := by
      refine lt_of_le_of_ne (chain_antitone_step X W j) ?_
      intro heq
      have hst := chain_stable_of_eq X W hj1 heq
      have hm1 := hst (m + 1) (by omega)
      have hm0 := hst m hjm
      exact hne (hm1.trans hm0.symm)
    exact Submodule.finrank_lt_finrank_of_lt hlt
  have hdesc : ∀ r ≤ m, Module.finrank ℂ (chain X W (1 + r)) + r ≤ Module.finrank ℂ W := by
    intro r hr
    induction r with
    | zero =>
      show Module.finrank ℂ W + 0 ≤ Module.finrank ℂ W
      omega
    | succ r ih =>
      have hih := ih (by omega)
      have hstep := hstrict (1 + r) (by omega) (by omega)
      rw [show 1 + (r + 1) = (1 + r) + 1 by omega]
      omega
  have hfinal := hdesc m le_rfl
  omega

private lemma chain_drop_step {m : ℕ} (X : E m →ₗ[ℂ] E m) (W : Submodule ℂ (E m)) (j : ℕ) :
    let Vj := chain X W (j + 1)
    let Vprev := chain X W j
    let Vnext := chain X W (j + 2)
    let q : Vj →ₗ[ℂ] (E m ⧸ Vj) := Vj.mkQ.comp (X.comp Vj.subtype)
    Module.finrank ℂ Vj - Module.finrank ℂ Vnext = Module.finrank ℂ (LinearMap.range q) ∧
    LinearMap.range q ≤ Vprev.map Vj.mkQ ∧
    Module.finrank ℂ (Vprev.map Vj.mkQ) = Module.finrank ℂ Vprev - Module.finrank ℂ Vj := by
  intro Vj Vprev Vnext q
  have hker_eq : LinearMap.ker q = Vnext.comap Vj.subtype := by
    ext ⟨v, hv⟩
    simp only [LinearMap.mem_ker, q, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change X v ∈ Vj ↔ v ∈ Vj ∧ X v ∈ Vj
    exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
  have hker_finrank : Module.finrank ℂ (LinearMap.ker q) = Module.finrank ℂ Vnext := by
    rw [hker_eq]
    have hle : Vnext ≤ Vj := chain_antitone_step X W (j + 1)
    have hmap : (Vnext.comap Vj.subtype).map Vj.subtype = Vnext := by
      ext v
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
      constructor
      · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
      · intro hv; exact ⟨⟨v, hle hv⟩, hv, rfl⟩
    calc Module.finrank ℂ (Vnext.comap Vj.subtype)
        = Module.finrank ℂ ((Vnext.comap Vj.subtype).map Vj.subtype) :=
          (Submodule.equivMapOfInjective Vj.subtype (Submodule.injective_subtype Vj) _).finrank_eq
      _ = Module.finrank ℂ Vnext := by rw [hmap]
  have hrn := LinearMap.finrank_range_add_finrank_ker q
  have hdrop : Module.finrank ℂ Vj - Module.finrank ℂ Vnext = Module.finrank ℂ (LinearMap.range q) := by
    omega
  have hrange_le : LinearMap.range q ≤ Vprev.map Vj.mkQ := by
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    exact ⟨X v, chain_maps_to_prev X W j hv, rfl⟩
  let rmap : Vprev →ₗ[ℂ] (E m ⧸ Vj) := Vj.mkQ.comp Vprev.subtype
  have hrmap_range : LinearMap.range rmap = Vprev.map Vj.mkQ := by
    ext z
    simp [rmap, Submodule.mem_map]
  have hrmap_ker : LinearMap.ker rmap = Vj.comap Vprev.subtype := by
    ext ⟨v, hv⟩
    simp [rmap, Submodule.Quotient.mk_eq_zero]
  have hrmap_ker_fr : Module.finrank ℂ (LinearMap.ker rmap) = Module.finrank ℂ Vj := by
    rw [hrmap_ker]
    have hle : Vj ≤ Vprev := chain_antitone_step X W j
    have hmap : (Vj.comap Vprev.subtype).map Vprev.subtype = Vj := by
      ext v
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
      constructor
      · rintro ⟨⟨x, _⟩, hx, rfl⟩; exact hx
      · intro hv; exact ⟨⟨v, hle hv⟩, hv, rfl⟩
    calc Module.finrank ℂ (Vj.comap Vprev.subtype)
        = Module.finrank ℂ ((Vj.comap Vprev.subtype).map Vprev.subtype) :=
          (Submodule.equivMapOfInjective Vprev.subtype (Submodule.injective_subtype Vprev) _).finrank_eq
      _ = Module.finrank ℂ Vj := by rw [hmap]
  have hrn2 := LinearMap.finrank_range_add_finrank_ker rmap
  rw [hrmap_range, hrmap_ker_fr] at hrn2
  exact ⟨hdrop, hrange_le, by omega⟩

private lemma chain_sup_lt_of_drop_lt {m : ℕ} (X : E m →ₗ[ℂ] E m) (W : Submodule ℂ (E m))
    (j : ℕ)
    (hlt : Module.finrank ℂ (chain X W (j + 1)) - Module.finrank ℂ (chain X W (j + 2)) <
           Module.finrank ℂ (chain X W j) - Module.finrank ℂ (chain X W (j + 1))) :
    chain X W (j + 1) ⊔ (chain X W (j + 1)).map X < chain X W j := by
  have hle_sup : chain X W (j + 1) ⊔ (chain X W (j + 1)).map X ≤ chain X W j := by
    refine sup_le (chain_antitone_step X W j) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact chain_maps_to_prev X W j hv
  refine lt_of_le_of_ne hle_sup ?_
  intro heq
  let Vj := chain X W (j + 1)
  let Vprev := chain X W j
  let q : Vj →ₗ[ℂ] (E m ⧸ Vj) := Vj.mkQ.comp (X.comp Vj.subtype)
  rcases chain_drop_step X W j with ⟨hdrop, _, hprev_fr⟩
  change Module.finrank ℂ Vj - Module.finrank ℂ (chain X W (j + 2)) =
    Module.finrank ℂ (LinearMap.range q) at hdrop
  change Module.finrank ℂ (Vprev.map Vj.mkQ) =
    Module.finrank ℂ Vprev - Module.finrank ℂ Vj at hprev_fr
  have hrange_eq : LinearMap.range q = Vprev.map Vj.mkQ := by
    apply le_antisymm
    · rintro _ ⟨⟨v, hv⟩, rfl⟩
      exact ⟨X v, chain_maps_to_prev X W j hv, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      change u ∈ chain X W j at hu
      rw [← heq] at hu
      rcases Submodule.mem_sup.mp hu with ⟨v₁, hv₁, _, ⟨v₂, hv₂, rfl⟩, rfl⟩
      refine ⟨⟨v₂, hv₂⟩, ?_⟩
      change Vj.mkQ (X v₂) = Vj.mkQ (v₁ + X v₂)
      simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Vj).mpr hv₁, zero_add]
  have hfr_eq : Module.finrank ℂ (LinearMap.range q) = Module.finrank ℂ (Vprev.map Vj.mkQ) := by
    rw [hrange_eq]
  change Module.finrank ℂ Vj - Module.finrank ℂ (chain X W (j + 2)) <
    Module.finrank ℂ Vprev - Module.finrank ℂ Vj at hlt
  omega

private lemma chain_sup_eq_of_drop_eq {m : ℕ} (X : E m →ₗ[ℂ] E m) (W : Submodule ℂ (E m))
    (j : ℕ)
    (heq_drop : Module.finrank ℂ (chain X W (j + 1)) - Module.finrank ℂ (chain X W (j + 2)) =
                Module.finrank ℂ (chain X W j) - Module.finrank ℂ (chain X W (j + 1))) :
    chain X W (j + 1) ⊔ (chain X W (j + 1)).map X = chain X W j := by
  let Vj := chain X W (j + 1)
  let Vprev := chain X W j
  let q : Vj →ₗ[ℂ] (E m ⧸ Vj) := Vj.mkQ.comp (X.comp Vj.subtype)
  rcases chain_drop_step X W j with ⟨hdrop, hrange_le, hprev_fr⟩
  change Module.finrank ℂ Vj - Module.finrank ℂ (chain X W (j + 2)) =
    Module.finrank ℂ (LinearMap.range q) at hdrop
  change LinearMap.range q ≤ Vprev.map Vj.mkQ at hrange_le
  change Module.finrank ℂ (Vprev.map Vj.mkQ) =
    Module.finrank ℂ Vprev - Module.finrank ℂ Vj at hprev_fr
  change Module.finrank ℂ Vj - Module.finrank ℂ (chain X W (j + 2)) =
    Module.finrank ℂ Vprev - Module.finrank ℂ Vj at heq_drop
  have hrange_eq : LinearMap.range q = Vprev.map Vj.mkQ :=
    Submodule.eq_of_le_of_finrank_eq hrange_le (by omega)
  apply le_antisymm
  · refine sup_le (chain_antitone_step X W j) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact chain_maps_to_prev X W j hv
  · intro u hu
    have hmem : Vj.mkQ u ∈ LinearMap.range q := by
      rw [hrange_eq]
      exact ⟨u, hu, rfl⟩
    rcases hmem with ⟨⟨v₂, hv₂⟩, hv₂_eq⟩
    have hsub : u - X v₂ ∈ Vj := by
      rw [← Submodule.Quotient.mk_eq_zero Vj]
      change Vj.mkQ (u - X v₂) = 0
      rw [map_sub, sub_eq_zero]
      exact hv₂_eq.symm
    have hdecomp : u = (u - X v₂) + X v₂ := by abel
    rw [hdecomp]
    exact Submodule.add_mem_sup hsub ⟨v₂, hv₂, rfl⟩

private lemma lift_step {m : ℕ} (X : E m →ₗ[ℂ] E m) (W : Submodule ℂ (E m))
    (j : ℕ)
    (hsup : chain X W (j + 1) ⊔ (chain X W (j + 1)).map X = chain X W j)
    (Fj : chain X W (j + 1) →ₗ[ℂ] E m)
    (hFj_im : ∀ v, Fj v ∈ chain X W (j + 2))
    (hFj_comm : ∀ (v : chain X W (j + 1)) (hv : v.1 ∈ chain X W (j + 2)),
      Fj ⟨X v.1, chain_maps_to_prev X W (j + 1) hv⟩ = X (Fj v)) :
    ∃ Fprev : chain X W j →ₗ[ℂ] E m,
      (∀ u, Fprev u ∈ chain X W (j + 1)) ∧
      (∀ (v : chain X W (j + 1)),
        Fprev ⟨v.1, chain_antitone_step X W j v.2⟩ = Fj v) ∧
      (∀ (u : chain X W j) (hu : u.1 ∈ chain X W (j + 1)),
        Fprev ⟨X u.1, chain_maps_to_prev X W j hu⟩ = X (Fprev u)) := by
  let Vj := chain X W (j + 1)
  let Vprev := chain X W j
  let α : (Vj × Vj) →ₗ[ℂ] Vprev :=
    { toFun := fun p => ⟨p.1.1 + X p.2.1,
        Vprev.add_mem (chain_antitone_step X W j p.1.2) (chain_maps_to_prev X W j p.2.2)⟩
      map_add' := fun p q => by ext; simp [map_add]; abel
      map_smul' := fun c p => by ext; simp [map_smul] }
  let β : (Vj × Vj) →ₗ[ℂ] E m :=
    { toFun := fun p => Fj p.1 + X (Fj p.2)
      map_add' := fun p q => by simp [map_add]; abel
      map_smul' := fun c p => by simp [map_smul] }
  have hα_surj : Function.Surjective α := by
    rintro ⟨u, hu⟩
    change u ∈ chain X W j at hu
    rw [← hsup] at hu
    rcases Submodule.mem_sup.mp hu with ⟨v₁, hv₁, _, ⟨v₂, hv₂, rfl⟩, rfl⟩
    exact ⟨(⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩), rfl⟩
  have hker : LinearMap.ker α ≤ LinearMap.ker β := by
    rintro ⟨v₁, v₂⟩ hmem
    have hsum : v₁.1 + X v₂.1 = 0 := congrArg Subtype.val hmem
    have hXv2 : X v₂.1 = -v₁.1 := eq_neg_of_add_eq_zero_right hsum
    have hXv2_mem : X v₂.1 ∈ Vj := by
      rw [hXv2]
      exact Vj.neg_mem v₁.2
    have hv2_next : v₂.1 ∈ chain X W (j + 2) := by
      rw [chain_mem_succ_iff X W (Nat.succ_pos j)]
      exact ⟨v₂.2, hXv2_mem⟩
    have hcomm := hFj_comm v₂ hv2_next
    have hv1_eq : v₁ = -⟨X v₂.1, hXv2_mem⟩ := by
      ext
      simp [hXv2]
    show Fj v₁ + X (Fj v₂) = 0
    rw [hv1_eq, map_neg, hcomm, neg_add_cancel]
  let Fprev : Vprev →ₗ[ℂ] E m :=
    ((LinearMap.ker α).liftQ β hker).comp (α.quotKerEquivOfSurjective hα_surj).symm.toLinearMap
  have hFprev_α : ∀ p : Vj × Vj, Fprev (α p) = β p := by
    intro p
    change ((LinearMap.ker α).liftQ β hker)
      ((α.quotKerEquivOfSurjective hα_surj).symm (α p)) = β p
    have hq : (α.quotKerEquivOfSurjective hα_surj) ((LinearMap.ker α).mkQ p) = α p := rfl
    rw [← hq, LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨Fprev, ?_, ?_, ?_⟩
  · intro u
    rcases hα_surj u with ⟨⟨v₁, v₂⟩, rfl⟩
    rw [hFprev_α]
    exact Vj.add_mem
      (chain_antitone_step X W (j + 1) (hFj_im v₁))
      (chain_maps_to_prev X W (j + 1) (hFj_im v₂))
  · intro v
    have harg : (⟨v.1, chain_antitone_step X W j v.2⟩ : Vprev) = α (v, 0) := by
      ext; simp [α]
    rw [harg, hFprev_α]
    simp [β]
  · intro u hu
    let v : Vj := ⟨u.1, hu⟩
    have harg1 : (⟨X u.1, chain_maps_to_prev X W j hu⟩ : Vprev) = α (0, v) := by
      ext; simp [α, v]
    have harg2 : u = α (v, 0) := by
      ext; simp [α, v]
    rw [harg1, hFprev_α]
    conv_rhs => rw [harg2, hFprev_α]
    simp [β]

private lemma exists_nonzero_intertwiner {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hndiv : ¬ k ∣ m)
    (X : E m →ₗ[ℂ] E m) (W : Submodule ℂ (E m)) (hW_fr : Module.finrank ℂ W + k = m) :
    ∃ F : E m →ₗ[ℂ] E m, F ≠ 0 ∧ (∀ z, F z ∈ W) ∧ ∀ w ∈ W, X (F w) = F (X w) := by
  have hW_lt : Module.finrank ℂ W < m := by omega
  have hstab : chain X W (m + 1) = chain X W m := chain_stabilizes_at_m X W hm hW_lt
  by_cases hVm : chain X W m ≠ ⊥
  · -- Subcase 4a: V_m is a nonzero X-invariant subspace of W
    have hVm_le_W : chain X W m ≤ W := chain_antitone X W hm
    have hVm_inv : ∀ v ∈ chain X W m, X v ∈ chain X W m := by
      intro v hv
      have hv' : v ∈ chain X W (m + 1) := hstab.symm ▸ hv
      exact (chain_mem_succ_iff X W hm).mp hv' |>.2
    let Xm : Module.End ℂ (chain X W m) :=
      { toFun := fun v => ⟨X v.1, hVm_inv v.1 v.2⟩
        map_add' := fun u v => Subtype.ext (map_add X u.1 v.1)
        map_smul' := fun c u => Subtype.ext (map_smul X c u.1) }
    have : Nontrivial (chain X W m) := Submodule.nontrivial_iff_ne_bot.mpr hVm
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue Xm
    obtain ⟨v0, hv0⟩ := hμ.exists_hasEigenvector
    have hv0_eq : X v0.1 = μ • v0.1 := congrArg Subtype.val hv0.apply_eq_smul
    have hv0_ne' : v0.1 ≠ 0 := fun h => hv0.2 (Subtype.ext h)
    let S : Submodule ℂ (E m) := W.map (X - μ • LinearMap.id)
    have hS_lt : S < ⊤ := by
      have hS_fr : Module.finrank ℂ S ≤ Module.finrank ℂ W := Submodule.finrank_map_le _ _
      have htop_fr : Module.finrank ℂ (⊤ : Submodule ℂ (E m)) = m := by
        rw [finrank_top, Module.finrank_fin_fun]
      refine lt_of_le_of_ne le_top ?_
      intro heq
      have : Module.finrank ℂ S = m := by rw [heq, htop_fr]
      omega
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := exists_nonzero_functional_vanishing hS_lt
    let F : E m →ₗ[ℂ] E m := φ.smulRight v0.1
    refine ⟨F, ?_, ?_, ?_⟩
    · intro hF0
      apply hφ_ne
      apply LinearMap.ext
      intro z
      have hz : φ z • v0.1 = 0 := by
        have := congrArg (fun g : E m →ₗ[ℂ] E m => g z) hF0
        simpa [F] using this
      exact (smul_eq_zero.mp hz).resolve_right hv0_ne'
    · intro z
      exact W.smul_mem (φ z) (hVm_le_W v0.2)
    · intro w hw
      have hdiff : φ (X w - μ • w) = 0 := by
        have hmem : X w - μ • w ∈ S := ⟨w, hw, by simp⟩
        exact hφ_ker hmem
      have hφX : φ (X w) = μ * φ w := by
        rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hdiff
        exact hdiff
      simp only [F, LinearMap.smulRight_apply, map_smul, hv0_eq, hφX, smul_smul, mul_comm]
  · -- Subcase 4b: V_m = ⊥
    push Not at hVm
    let d : ℕ → ℕ := fun j =>
      Module.finrank ℂ (chain X W j) - Module.finrank ℂ (chain X W (j + 1))
    have hd0 : d 0 = k := by
      have h0 : Module.finrank ℂ (chain X W 0) = m := by
        change Module.finrank ℂ (⊤ : Submodule ℂ (E m)) = m
        rw [finrank_top, Module.finrank_fin_fun]
      change Module.finrank ℂ (chain X W 0) - Module.finrank ℂ W = k
      omega
    have hd_anti : Antitone d := by
      refine antitone_nat_of_succ_le fun j => ?_
      rcases chain_drop_step X W j with ⟨hdrop, hrange_le, hprev_fr⟩
      have hle := Submodule.finrank_mono hrange_le
      change Module.finrank ℂ (chain X W (j + 1)) - Module.finrank ℂ (chain X W (j + 2)) ≤
             Module.finrank ℂ (chain X W j) - Module.finrank ℂ (chain X W (j + 1))
      omega
    have hdm : d m = 0 := by
      have hm1 : chain X W (m + 1) = ⊥ := hstab.trans hVm
      change Module.finrank ℂ (chain X W m) - Module.finrank ℂ (chain X W (m + 1)) = 0
      rw [hVm, hm1]
      simp
    have hex : ∃ j, d j < k := ⟨m, by omega⟩
    let s := Nat.find hex
    have hs_lt : d s < k := Nat.find_spec hex
    have hs_ge1 : 1 ≤ s := by
      by_contra hlt
      have hs0 : s = 0 := by omega
      rw [hs0] at hs_lt
      omega
    have hd_eq_k : ∀ j < s, d j = k := by
      intro j hj
      have hge : k ≤ d j := not_lt.mp (Nat.find_min hex hj)
      have hle : d j ≤ d 0 := hd_anti (Nat.zero_le j)
      omega
    have hsum_drop : ∀ r, Module.finrank ℂ (chain X W r) + ∑ j ∈ Finset.range r, d j = m := by
      intro r
      induction r with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty, add_zero]
        change Module.finrank ℂ (⊤ : Submodule ℂ (E m)) = m
        rw [finrank_top, Module.finrank_fin_fun]
      | succ r ih =>
        rw [Finset.sum_range_succ]
        have hle : Module.finrank ℂ (chain X W (r + 1)) ≤ Module.finrank ℂ (chain X W r) :=
          Submodule.finrank_mono (chain_antitone_step X W r)
        change Module.finrank ℂ (chain X W (r + 1)) +
            ((∑ j ∈ Finset.range r, d j) +
              (Module.finrank ℂ (chain X W r) - Module.finrank ℂ (chain X W (r + 1)))) = m
        omega
    have hVs_ne : chain X W s ≠ ⊥ := by
      intro hbot
      have hfr0 : Module.finrank ℂ (chain X W s) = 0 := by rw [hbot, finrank_bot]
      have hsum := hsum_drop s
      have hsk : ∑ j ∈ Finset.range s, d j = s * k := by
        calc ∑ j ∈ Finset.range s, d j
            = ∑ _j ∈ Finset.range s, k := Finset.sum_congr rfl fun j hj =>
                hd_eq_k j (Finset.mem_range.mp hj)
          _ = s * k := by simp
      rw [hfr0, hsk, zero_add] at hsum
      exact hndiv ⟨s, by linarith⟩
    obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVs_ne
    -- Base step at level s - 1
    let s1 := s - 1
    have hs_eq : s = s1 + 1 := by omega
    have hds_lt_ds1 : d (s1 + 1) < d s1 := by
      rw [← hs_eq, hd_eq_k s1 (by omega)]
      exact hs_lt
    have hsup_lt : chain X W (s1 + 1) ⊔ (chain X W (s1 + 1)).map X < chain X W s1 :=
      chain_sup_lt_of_drop_lt X W s1 hds_lt_ds1
    let Ssub : Submodule ℂ (chain X W s1) :=
      (chain X W (s1 + 1) ⊔ (chain X W (s1 + 1)).map X).comap (chain X W s1).subtype
    have hSsub_lt : Ssub < ⊤ := by
      refine lt_of_le_of_ne le_top ?_
      intro htop
      apply hsup_lt.ne
      apply le_antisymm hsup_lt.le
      intro u hu
      have : (⟨u, hu⟩ : chain X W s1) ∈ Ssub := by rw [htop]; trivial
      exact this
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := exists_nonzero_functional_vanishing hSsub_lt
    let Fbase : chain X W s1 →ₗ[ℂ] E m := φ.smulRight v0
    have hFbase_ne : Fbase ≠ 0 := by
      intro h0
      apply hφ_ne
      ext u
      have hu : φ u • v0 = 0 := by
        have := congrArg (fun g : chain X W s1 →ₗ[ℂ] E m => g u) h0
        simpa [Fbase] using this
      exact (smul_eq_zero.mp hu).resolve_right hv0_ne
    have hFbase_im : ∀ u, Fbase u ∈ chain X W (s1 + 1) := by
      intro u
      exact (chain X W (s1 + 1)).smul_mem (φ u) (hs_eq ▸ hv0_mem)
    have hFbase_comm : ∀ (u : chain X W s1) (hu : u.1 ∈ chain X W (s1 + 1)),
        Fbase ⟨X u.1, chain_maps_to_prev X W s1 hu⟩ = X (Fbase u) := by
      intro u hu
      have hφu : φ u = 0 := hφ_ker (Submodule.mem_sup_left hu)
      have hφXu : φ ⟨X u.1, chain_maps_to_prev X W s1 hu⟩ = 0 :=
        hφ_ker (Submodule.mem_sup_right ⟨u.1, hu, rfl⟩)
      simp [Fbase, hφu, hφXu]
    -- Induct downwards from s1 to 0
    have hdesc : ∀ r ≤ s1,
        ∃ Fr : chain X W (s1 - r) →ₗ[ℂ] E m,
          Fr ≠ 0 ∧
          (∀ u, Fr u ∈ chain X W (s1 - r + 1)) ∧
          (∀ (u : chain X W (s1 - r)) (hu : u.1 ∈ chain X W (s1 - r + 1)),
            Fr ⟨X u.1, chain_maps_to_prev X W (s1 - r) hu⟩ = X (Fr u)) := by
      intro r hr
      induction r with
      | zero =>
        exact ⟨Fbase, hFbase_ne, hFbase_im, hFbase_comm⟩
      | succ r ih =>
        rcases ih (by omega) with ⟨Fr, hFr_ne, hFr_im, hFr_comm⟩
        let j := s1 - (r + 1)
        have hj_succ : j + 1 = s1 - r := by omega
        have hdj : d (j + 1) = d j := by
          rw [hd_eq_k (j + 1) (by omega), hd_eq_k j (by omega)]
        have hsup_j : chain X W (j + 1) ⊔ (chain X W (j + 1)).map X = chain X W j :=
          chain_sup_eq_of_drop_eq X W j hdj
        let Fj : chain X W (j + 1) →ₗ[ℂ] E m :=
          Fr.comp (LinearEquiv.ofEq _ _ (congrArg (chain X W) hj_succ)).toLinearMap
        have hFj_im : ∀ v, Fj v ∈ chain X W (j + 2) := by
          intro v
          have := hFr_im ⟨v.1, hj_succ ▸ v.2⟩
          rwa [show s1 - r + 1 = j + 2 by omega] at this
        have hFj_comm : ∀ (v : chain X W (j + 1)) (hv : v.1 ∈ chain X W (j + 2)),
            Fj ⟨X v.1, chain_maps_to_prev X W (j + 1) hv⟩ = X (Fj v) := by
          intro v hv
          have hv' : v.1 ∈ chain X W (s1 - r + 1) := by
            rwa [show s1 - r + 1 = j + 2 by omega]
          exact hFr_comm ⟨v.1, hj_succ ▸ v.2⟩ hv'
        rcases lift_step X W j hsup_j Fj hFj_im hFj_comm with
          ⟨Fprev, hFprev_im, hFprev_ext, hFprev_comm⟩
        have hFprev_ne : Fprev ≠ 0 := by
          intro h0
          apply hFr_ne
          apply LinearMap.ext
          rintro ⟨x, hx⟩
          let v : chain X W (j + 1) := ⟨x, hj_succ.symm ▸ hx⟩
          have hv := hFprev_ext v
          rw [h0] at hv
          change Fr ⟨x, hx⟩ = 0
          have hFv : Fj v = Fr ⟨x, hx⟩ := rfl
          rw [← hFv]
          exact hv.symm
        exact ⟨Fprev, hFprev_ne, hFprev_im, hFprev_comm⟩
    rcases hdesc s1 le_rfl with ⟨F0, hF0_ne, hF0_im, hF0_comm⟩
    have h0eq : s1 - s1 = 0 := Nat.sub_self s1
    let F0' : chain X W 0 →ₗ[ℂ] E m :=
      F0.comp (LinearEquiv.ofEq _ _ (congrArg (chain X W) h0eq.symm)).toLinearMap
    let eTop : E m ≃ₗ[ℂ] chain X W 0 := (Submodule.topEquiv : (⊤ : Submodule ℂ (E m)) ≃ₗ[ℂ] E m).symm
    let F : E m →ₗ[ℂ] E m := F0'.comp eTop.toLinearMap
    have hF_eval : ∀ z : E m, F z = F0 ⟨z, h0eq.symm ▸ (trivial : z ∈ chain X W 0)⟩ :=
      fun _ => rfl
    refine ⟨F, ?_, ?_, ?_⟩
    · intro hF0_eq
      apply hF0_ne
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      have hx0 : F x = 0 := by rw [hF0_eq]; rfl
      rw [hF_eval] at hx0
      exact hx0
    · intro z
      rw [hF_eval]
      have hz := hF0_im ⟨z, h0eq.symm ▸ (trivial : z ∈ chain X W 0)⟩
      simpa [h0eq, chain] using hz
    · intro w hw
      rw [hF_eval, hF_eval]
      have hw1 : w ∈ chain X W (s1 - s1 + 1) := by simpa [h0eq, chain] using hw
      have hcomm := hF0_comm ⟨w, h0eq.symm ▸ (trivial : w ∈ chain X W 0)⟩ hw1
      exact hcomm.symm

private lemma solve_aux {m k : ℕ} (hndiv : ¬ k ∣ (m + k))
    (l : (Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin k) ℂ) →ₗ[ℂ] ℂ) :
    ∃ a : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin k) ℂ, a ≠ 0 ∧
      ∀ b : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin k) ℂ,
        l (a.1 * b.1 - b.1 * a.1, a.1 * b.2 - b.1 * a.2) = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    have hm_pos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      subst hm0
      exact hndiv (dvd_zero 0)
    refine ⟨(1, 0), ?_, ?_⟩
    · intro h0
      have h10 : (1 : Matrix (Fin m) (Fin m) ℂ) = 0 := congrArg Prod.fst h0
      have hEntry := congrFun (congrFun h10 ⟨0, hm_pos⟩) ⟨0, hm_pos⟩
      simp at hEntry
    · intro ⟨B₁, B₂⟩
      have hB2 : B₂ = 0 := by ext i j; exact Fin.elim0 j
      rw [hB2]
      simp only [one_mul, mul_one, Matrix.mul_zero, sub_self]
      exact map_zero l
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hm_pos : 0 < m := by
      by_contra h
      have hm0 : m = 0 := by omega
      subst hm0
      exact hndiv (by simp)
    have hndiv_m : ¬ k ∣ m := by
      intro hd
      exact hndiv (dvd_add hd (dvd_refl k))
    obtain ⟨X, Y, hl⟩ := trace_repr l
    let X_lin : E m →ₗ[ℂ] E m := Matrix.toLin' X
    let Y_lin : E m →ₗ[ℂ] (Fin k → ℂ) := Matrix.toLin' Y
    by_cases hsurj : Function.Surjective Y_lin
    · let W : Submodule ℂ (E m) := LinearMap.ker Y_lin
      have hrange : LinearMap.range Y_lin = ⊤ := LinearMap.range_eq_top.mpr hsurj
      have hW_fr : Module.finrank ℂ W + k = m := by
        have hrn := LinearMap.finrank_range_add_finrank_ker Y_lin
        rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
        change Module.finrank ℂ (LinearMap.ker Y_lin) + k = m
        omega
      obtain ⟨F, hF_ne, hF_im, hF_comm⟩ :=
        exists_nonzero_intertwiner hm_pos hk_pos hndiv_m X_lin W hW_fr
      let A₁ : Matrix (Fin m) (Fin m) ℂ := LinearMap.toMatrix' F
      have hA1_ne : A₁ ≠ 0 := by
        intro h0
        apply hF_ne
        have := congrArg Matrix.toLin' h0
        simpa [A₁] using this
      have hYA1 : Y * A₁ = 0 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, map_zero]
        simp only [A₁, Matrix.toLin'_toMatrix']
        apply LinearMap.ext
        intro z
        change Y_lin (F z) = 0
        exact LinearMap.mem_ker.mp (hF_im z)
      let M : E m →ₗ[ℂ] E m := X_lin.comp F - F.comp X_lin
      have hkerM : W ≤ LinearMap.ker M := by
        intro w hw
        show X_lin (F w) - F (X_lin w) = 0
        exact sub_eq_zero.mpr (hF_comm w hw)
      let G : (Fin k → ℂ) →ₗ[ℂ] E m :=
        (W.liftQ M hkerM).comp (Y_lin.quotKerEquivOfSurjective hsurj).symm.toLinearMap
      have hGY : G.comp Y_lin = M := by
        apply LinearMap.ext
        intro z
        change (W.liftQ M hkerM)
          ((Y_lin.quotKerEquivOfSurjective hsurj).symm (Y_lin z)) = M z
        have hq : (Y_lin.quotKerEquivOfSurjective hsurj) (W.mkQ z) = Y_lin z := rfl
        rw [← hq, LinearEquiv.symm_apply_apply]
        rfl
      let A₂ : Matrix (Fin m) (Fin k) ℂ := LinearMap.toMatrix' G
      have hXA1 : X * A₁ - A₁ * X = A₂ * Y := by
        apply Matrix.toLin'.injective
        rw [map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_mul]
        simp only [A₁, A₂, Matrix.toLin'_toMatrix']
        exact hGY.symm
      refine ⟨(A₁, A₂), ?_, radical_of_matrix_eqs l X Y hl A₁ A₂ hYA1 hXA1⟩
      intro h0
      exact hA1_ne (congrArg Prod.fst h0)
    · have hrange_lt : LinearMap.range Y_lin < ⊤ :=
        lt_of_le_of_ne le_top (fun htop => hsurj (LinearMap.range_eq_top.mp htop))
      obtain ⟨ψ, hψ_ne, hψ_ker⟩ := exists_nonzero_functional_vanishing hrange_lt
      let w : Fin k → ℂ := fun r => ψ (Pi.single r 1)
      have hw_ne : w ≠ 0 := by
        intro hw0
        apply hψ_ne
        apply LinearMap.ext
        intro v
        have hv : v = ∑ r : Fin k, v r • Pi.single r (1 : ℂ) := by
          ext r; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [map_smul, smul_eq_mul]
        have hr : ψ (Pi.single r 1) = 0 := congrFun hw0 r
        simp [hr]
      let i0 : Fin m := ⟨0, hm_pos⟩
      let A₂ : Matrix (Fin m) (Fin k) ℂ := Matrix.of fun i r => if i = i0 then w r else 0
      have hA2_ne : A₂ ≠ 0 := by
        intro h0
        apply hw_ne
        ext r
        have := congrFun (congrFun h0 i0) r
        simpa [A₂] using this
      have hA2Y : A₂ * Y = 0 := by
        ext i j
        simp only [Matrix.mul_apply, A₂, Matrix.of_apply, Matrix.zero_apply]
        by_cases hi : i = i0
        · simp only [hi, ↓reduceIte]
          have hcol : Y_lin (Pi.single j 1) = ∑ r : Fin k, Y r j • Pi.single r (1 : ℂ) := by
            ext r
            simp [Y_lin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
              Pi.single_apply]
          have h0 : ψ (Y_lin (Pi.single j 1)) = 0 := hψ_ker ⟨Pi.single j 1, rfl⟩
          rw [hcol, map_sum] at h0
          simpa [w, map_smul, smul_eq_mul, mul_comm] using h0
        · simp [hi]
      refine ⟨(0, A₂), ?_, radical_of_matrix_eqs l X Y hl 0 A₂ (by simp) (by simp [hA2Y])⟩
      intro h0
      exact hA2_ne (congrArg Prod.snd h0)

end Mo208316Proof

theorem OMA.solution : type_of% @OMA.S_mo_208316.main := by
  intro n k hkn hndiv
  dsimp only
  intro l
  have hndiv' : ¬ k ∣ (n - k + k) := by rwa [Nat.sub_add_cancel hkn]
  exact Mo208316Proof.solve_aux hndiv' l
