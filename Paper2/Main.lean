module

public import Paper2.Statement
public import Paper2.Markushevich
public import Paper2.MainTheorem
public import Paper2.Corollaries
public import Paper2.James
public import Paper2.SobczykBP

/-!
# The main theorems (Comparator targets)

The statements below match `Paper2Challenge.lean` verbatim. Each proof delegates to the development in
`Paper2.*`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace Paper2

private theorem jamesSet_eq_variationSet (x : ℕ → ℂ) :
    jamesSet x = jamesVariationSet x := by
  ext r
  constructor
  · rintro ⟨n, p, hp, rfl⟩
    let tail : ℕ := if h0 : 0 < 2 * n then p ⟨2 * n - 1, by omega⟩ else 0
    let q : ℕ → ℕ := fun k =>
      if hk : k < 2 * n then p ⟨k, hk⟩ else tail + (k - 2 * n) + 1
    have hq_mono : StrictMono q := fun a b hab => by
      by_cases ha : a < 2 * n
      · by_cases hb : b < 2 * n
        · simp only [q, dite_eq_left ha, dite_eq_left hb]
          exact hp (by show (a : ℕ) < b; exact hab)
        · simp only [q, dite_eq_left ha, dite_eq_right hb]
          have h0 : 0 < 2 * n := by omega
          have hle : p ⟨a, ha⟩ ≤ tail := by
            simp only [tail, dite_eq_left h0]
            exact hp.monotone (by show a ≤ 2 * n - 1; omega)
          omega
      · have hb : ¬ b < 2 * n := by omega
        simp only [q, dite_eq_right ha, dite_eq_right hb]
        omega
    refine ⟨n, q, hq_mono, ?_⟩
    unfold jamesVar jamesSqSum jamesVariationSq
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : 2 * i.1 < 2 * n := by omega
    have h2 : 2 * i.1 + 1 < 2 * n := by omega
    simp only [q, dite_eq_left h1, dite_eq_left h2]
  · rintro ⟨n, q, hq, rfl⟩
    let p : Fin (2 * n) → ℕ := fun j => q j.1
    have hp : StrictMono p := fun a b hab => hq hab
    refine ⟨n, p, hp, ?_⟩
    unfold jamesVar jamesSqSum jamesVariationSq
    congr 1
    rw [Finset.sum_range]

private theorem jamesNorm_eq_variationNorm (x : ℕ → ℂ) :
    jamesNorm x = jamesVariationNorm x := by
  unfold jamesNorm jamesVariationNorm
  rw [jamesSet_eq_variationSet]

/-! #### Theorem 1.1: Basis-Free Sandwich Factorization -/

/-- **Theorem 1.1 (`ℓ^p` case)**: for every `1 ≤ p < ∞` and every separable complex Banach space
`Y` (with no basis, FDD, or approximation property assumed), `SeqLp p × Y` satisfies
`HasHypercyclicExponential`. -/
theorem main_seqLp_prod (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] :
    HasHypercyclicExponential (SeqLp p × Y) :=
  hasHypercyclicExponential_seqLp_prod p hp Y

/-- **Theorem 1.1 (`c₀` case)**: for every separable complex Banach space `Y` (with no basis, FDD,
or approximation property assumed), `C0 × Y` satisfies `HasHypercyclicExponential`. -/
theorem main_c0_prod
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] :
    HasHypercyclicExponential (C0 × Y) :=
  hasHypercyclicExponential_c0_prod Y

/-- **Theorem 1.1 (complemented `ℓ^p` form)**: every separable complex Banach space `X` admitting a
bounded projection `P` onto a subspace linearly homeomorphic to `SeqLp p` (`1 ≤ p < ∞`) satisfies
`HasHypercyclicExponential X`. -/
theorem main_complemented_seqLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (P : X →L[ℂ] X) (hP : P.comp P = P)
    (eZ : LinearMap.range (P : X →ₗ[ℂ] X) ≃L[ℂ] SeqLp p) :
    HasHypercyclicExponential X :=
  hasHypercyclicExponential_of_complemented_seqLp p hp P hP eZ

/-- **Theorem 1.1 (complemented `c₀` form)**: every separable complex Banach space `X` admitting a
bounded projection `P` onto a subspace linearly homeomorphic to `C0` satisfies
`HasHypercyclicExponential X`. -/
theorem main_complemented_c0
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (P : X →L[ℂ] X) (hP : P.comp P = P)
    (eZ : LinearMap.range (P : X →ₗ[ℂ] X) ≃L[ℂ] C0) :
    HasHypercyclicExponential X :=
  hasHypercyclicExponential_of_complemented_c0 P hP eZ

/-! #### Lemma 2.3: Markushevich's Theorem (1943) -/

/-- **Markushevich's theorem (1943)**: every infinite-dimensional separable complex normed space
admits a normalized Markushevich basis `(y_k, f_k)` (biorthogonal, unit-norm, fundamental, and
total). -/
theorem markushevich_basis
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [TopologicalSpace.SeparableSpace Y] (hinf : ¬ FiniteDimensional ℂ Y) :
    ∃ (y : ℕ → Y) (f : ℕ → StrongDual ℂ Y),
      (∀ i j, f i (y j) = if i = j then 1 else 0) ∧
      (∀ i, ‖y i‖ = 1) ∧
      Dense (Submodule.span ℂ (Set.range y) : Set Y) ∧
      ∀ x : Y, (∀ i, f i x = 0) → x = 0 := by
  obtain ⟨B⟩ := exists_markushevichBasis (Y := Y) hinf
  exact ⟨B.y, B.f, B.biorth, B.norm_y, B.dense_span, B.total⟩

/-! #### Corollary 1.2: Sobczyk's Theorem Sweep -/

/-- **Sobczyk's theorem (1941)**: every isomorphic embedding `J : C0 →L[ℂ] X` (`c * ‖a‖ ≤ ‖J a‖`,
`c > 0`) into a separable complex normed space `X` admits a bounded left inverse `Q : X →L[ℂ] C0`
with `‖Q‖ ≤ 2 * c⁻¹`. -/
theorem sobczyk_theorem
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [TopologicalSpace.SeparableSpace X]
    (J : C0 →L[ℂ] X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖) :
    ∃ Q : X →L[ℂ] C0,
      (∀ a : C0, Q (J a) = a) ∧ ‖Q‖ ≤ 2 * c⁻¹ :=
  sobczyk_projection J hc hJ

/-- **Corollary 1.2 (embedding form)**: every separable complex Banach space `X` admitting an
isomorphic embedding `J : C0 →L[ℂ] X` (no complementation hypothesis) satisfies
`HasHypercyclicExponential X`. -/
theorem corollary_sobczyk_embedding
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (J : C0 →L[ℂ] X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖) :
    HasHypercyclicExponential X :=
  hasHypercyclicExponential_of_c0_embedding J hc hJ

/-- **Corollary 1.2 (subspace form)**: every separable complex Banach space `X` containing a
subspace linearly homeomorphic to `C0` (no complementation hypothesis) satisfies
`HasHypercyclicExponential X`. -/
theorem corollary_sobczyk_subspace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (Y : Submodule ℂ X) (e : Y ≃L[ℂ] C0) :
    HasHypercyclicExponential X :=
  hasHypercyclicExponential_of_c0_subspace Y e

/-! #### Corollary 1.3: Bessaga–Pełczyński Sweep -/

/-- **Bessaga–Pełczyński theorem (1958, Theorem 4)**: if `C0` embeds isomorphically into the dual
`StrongDual ℂ X` of a complex Banach space `X`, then `X` contains a complemented copy of
`SeqLp 1`. -/
theorem bessaga_pelczynski_theorem
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (J : C0 →L[ℂ] StrongDual ℂ X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖) :
    ∃ (P : X →L[ℂ] X),
      P.comp P = P ∧
      Nonempty (LinearMap.range (P : X →ₗ[ℂ] X) ≃L[ℂ] SeqLp 1) :=
  bessaga_pelczynski_projection J hc hJ

/-- **Corollary 1.3 (embedding form)**: every separable complex Banach space `X` whose dual
admits an isomorphic embedding of `C0` satisfies `HasHypercyclicExponential X`. -/
theorem corollary_bessaga_pelczynski_embedding
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (J : C0 →L[ℂ] StrongDual ℂ X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖) :
    HasHypercyclicExponential X :=
  hasHypercyclicExponential_of_c0_in_dual J hc hJ

/-- **Corollary 1.3 (subspace form)**: every separable complex Banach space `X` whose dual
contains a subspace linearly homeomorphic to `C0` satisfies `HasHypercyclicExponential X`. -/
theorem corollary_bessaga_pelczynski_subspace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (Y : Submodule ℂ (StrongDual ℂ X)) (e : Y ≃L[ℂ] C0) :
    HasHypercyclicExponential X :=
  hasHypercyclicExponential_of_c0_subspace_dual Y e

/-! #### Corollary 1.4: Complex James Space `J` -/

/-- **Corollary 1.4 (existence of complex James space `J`)**: there exists a separable complex
Banach space `J` isometrically realizing `{ x ∈ C₀(ℕ, ℂ) : BddAbove (jamesVariationSet x) }`
with the James norm `jamesVariationNorm` such that `HasHypercyclicExponential J` holds. -/
theorem corollary_james_space :
    ∃ (J : Type) (_ : NormedAddCommGroup J) (_ : NormedSpace ℂ J) (_ : CompleteSpace J)
      (_ : TopologicalSpace.SeparableSpace J) (e : J →ₗ[ℂ] C0),
      Function.Injective e ∧
      (∀ x : C0, x ∈ Set.range e ↔ BddAbove (jamesVariationSet x)) ∧
      (∀ u : J, ‖u‖ = jamesVariationNorm (e u)) ∧
      HasHypercyclicExponential J := by
  let eJ : JamesSpace →ₗ[ℂ] C0 :=
    { toFun := JamesSpace.toC0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨JamesSpace, inferInstance, inferInstance, inferInstance, inferInstance, eJ,
    JamesSpace.toC0_injective, fun x => ?_, fun u => ?_, hasHypercyclicExponential_jamesSpace⟩
  · constructor
    · rintro ⟨u, rfl⟩
      rw [← jamesSet_eq_variationSet]
      exact u.isJames
    · intro hx
      rw [← jamesSet_eq_variationSet] at hx
      exact ⟨⟨x, hx⟩, rfl⟩
  · rw [JamesSpace.norm_def, jamesNorm_eq_variationNorm]
    rfl

/-- **Corollary 1.4 (universal form)**: every complex normed space `J` isometrically realizing
`{ x ∈ C₀(ℕ, ℂ) : BddAbove (jamesVariationSet x) }` under `jamesVariationNorm` satisfies
`HasHypercyclicExponential J`. -/
theorem corollary_james_space_universal
    (J : Type*) [NormedAddCommGroup J] [NormedSpace ℂ J]
    (e : J →ₗ[ℂ] C0) (he_inj : Function.Injective e)
    (he_range : ∀ x : C0, x ∈ Set.range e ↔ BddAbove (jamesVariationSet x))
    (he_norm : ∀ u : J, ‖u‖ = jamesVariationNorm (e u)) :
    HasHypercyclicExponential J := by
  let φLin : J →ₗ[ℂ] JamesSpace :=
    { toFun := fun u => ⟨e u, by
        show BddAbove (jamesSet (e u))
        rw [jamesSet_eq_variationSet]
        exact (he_range (e u)).1 ⟨u, rfl⟩⟩
      map_add' := fun u v => JamesSpace.ext (map_add e u v)
      map_smul' := fun c u => JamesSpace.ext (map_smul e c u) }
  have hφ_inj : Function.Injective φLin := fun u v h => he_inj (congrArg JamesSpace.toC0 h)
  have hφ_surj : Function.Surjective φLin := fun y => by
    have hy : BddAbove (jamesVariationSet y.toC0) := by
      rw [← jamesSet_eq_variationSet]; exact y.isJames
    obtain ⟨u, hu⟩ := (he_range y.toC0).2 hy
    exact ⟨u, JamesSpace.ext hu⟩
  let φEqv : J ≃ₗ[ℂ] JamesSpace := LinearEquiv.ofBijective φLin ⟨hφ_inj, hφ_surj⟩
  let φIso : J ≃ₗᵢ[ℂ] JamesSpace :=
    { φEqv with
      norm_map' := fun u => by
        change ‖(⟨e u, _⟩ : JamesSpace)‖ = ‖u‖
        rw [JamesSpace.norm_def, jamesNorm_eq_variationNorm, he_norm u] }
  let φUnif : J ≃ᵤ JamesSpace :=
    { toEquiv := φIso.toEquiv
      uniformContinuous_toFun := φIso.isometry.uniformContinuous
      uniformContinuous_invFun := φIso.symm.isometry.uniformContinuous }
  have : CompleteSpace J := φUnif.completeSpace_iff.2 inferInstance
  exact hasHypercyclicExponential_of_equiv φIso.symm.toContinuousLinearEquiv
    hasHypercyclicExponential_jamesSpace

/-! #### Corollary 1.5: Natural-Number-Indexed `ℓ^p`- and `c₀`-Direct Sums -/

/-- **Corollary 1.5 (`ℓ^p`-direct sums)**: for `1 ≤ p < ∞` and any natural-number-indexed family
`E : ℕ → Type*` of nontrivial separable complex Banach spaces, `lp E p` satisfies
`HasHypercyclicExponential`. -/
theorem corollary_lp_direct_sum (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    [∀ n, CompleteSpace (E n)] [∀ n, TopologicalSpace.SeparableSpace (E n)]
    [∀ n, Nontrivial (E n)] :
    HasHypercyclicExponential (lp E p) :=
  hasHypercyclicExponential_lp_sum p hp E

/-- **Corollary 1.5 (`c₀`-direct sums)**: for any natural-number-indexed family `E : ℕ → Type*` of
nontrivial separable complex Banach spaces, the closed `c₀`-direct sum submodule
`{ x ∈ lp E ⊤ | ‖x n‖ → 0 }` exists and satisfies `HasHypercyclicExponential`. -/
theorem corollary_c0_direct_sum
    (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    [∀ n, CompleteSpace (E n)] [∀ n, TopologicalSpace.SeparableSpace (E n)]
    [∀ n, Nontrivial (E n)] :
    ∃ S : Submodule ℂ (lp E ⊤),
      IsClosed (S : Set (lp E ⊤)) ∧
      (S : Set (lp E ⊤)) = { x : lp E ⊤ | Tendsto (fun n => ‖x n‖) atTop (𝓝 0) } ∧
      HasHypercyclicExponential S :=
  ⟨c0SumSubmodule E, isClosed_c0SumSubmodule E, rfl, hasHypercyclicExponential_c0_sum E⟩

/-! #### Corollary 1.6(ii): Closed-Complement / Pathological-Summand Stability -/

/-- **Closed-complement form (`ℓ^p`)**: if `M` and `N` are closed complementary subspaces of a
separable complex Banach space `X` and `M ≃L[ℂ] SeqLp p` (`1 ≤ p < ∞`), then
`HasHypercyclicExponential X`. -/
theorem corollary_closed_compl_seqLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {M N : Submodule ℂ X} (hM : IsClosed (M : Set X)) (hN : IsClosed (N : Set X))
    (hMN : IsCompl M N) (eZ : M ≃L[ℂ] SeqLp p) :
    HasHypercyclicExponential X :=
  hasHypercyclicExponential_of_isCompl_seqLp p hp hM hN hMN eZ

/-- **Closed-complement form (`c₀`)**: if `M` and `N` are closed complementary subspaces of a
separable complex Banach space `X` and `M ≃L[ℂ] C0`, then `HasHypercyclicExponential X`. -/
theorem corollary_closed_compl_c0
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {M N : Submodule ℂ X} (hM : IsClosed (M : Set X)) (hN : IsClosed (N : Set X))
    (hMN : IsCompl M N) (eZ : M ≃L[ℂ] C0) :
    HasHypercyclicExponential X :=
  hasHypercyclicExponential_of_isCompl_c0 hM hN hMN eZ

/-! #### Proposition 6.1: Sharpness of the Complemented `ℓ^p`/`c₀` Boundary -/

/-- **Proposition 6.1**: if a bounded linear sandwich `W₁ →[Φ] X →[Ψ] W₂` maps `Z₀ ⊆ W₁` onto a
complemented subspace `Z₂ ⊆ W₂` and satisfies `‖u‖ ≤ C * ‖Ψ (Φ u)‖` on `Z₀`, then `Φ(Z₀)` is a
complemented subspace of `X` isomorphic to `Z₂`. -/
theorem proposition_sharp_sandwich_boundary
    {W₁ X W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
    (Φ : W₁ →L[ℂ] X) (Ψ : X →L[ℂ] W₂)
    (Z₀ : Submodule ℂ W₁) (Z₂ : Submodule ℂ W₂)
    (P₂ : W₂ →L[ℂ] W₂) (hP₂_mem : ∀ w, P₂ w ∈ Z₂) (hP₂_fix : ∀ w ∈ Z₂, P₂ w = w)
    (hmap : ∀ u ∈ Z₀, Ψ (Φ u) ∈ Z₂)
    (hsurj : ∀ z ∈ Z₂, ∃ u ∈ Z₀, Ψ (Φ u) = z)
    {C : ℝ} (hlow : ∀ u ∈ Z₀, ‖u‖ ≤ C * ‖Ψ (Φ u)‖) :
    ∃ P : X →L[ℂ] X,
      P.comp P = P ∧
      LinearMap.range (P : X →ₗ[ℂ] X) = Z₀.map (Φ : W₁ →ₗ[ℂ] X) ∧
      Nonempty (Z₂ ≃L[ℂ] LinearMap.range (P : X →ₗ[ℂ] X)) :=
  sandwich_complemented_of_lower_bound Φ Ψ Z₀ Z₂ P₂ hP₂_mem hP₂_fix hmap hsurj hlow

end Paper2
