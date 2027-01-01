module

public import Mathlib

/-!
# Universal Hypercyclicity on Separable Banach Spaces Containing Complemented `ℓ^p` or `c₀`: Statements

This file imports only Mathlib. It states the main results of Paper 2
(*Universal Hypercyclicity on Separable Banach Spaces Containing Complemented `ℓ^p` or `c₀`*).
Every theorem below has a deliberate proof hole; the proofs are in `Paper2Solution`, which never
imports this file.

All spaces are complex. An operator `T : X →L[ℂ] X` is *transitive* (`IsTransitive T`) when its
only closed invariant linear subspaces are `{0}` and `X`. A space `X` satisfies
`HasHypercyclicExponential X` when there exists a transitive quasinilpotent operator `Q` on `X`
(`σ(Q) = {0}`) whose exponential `U = exp (i Q)` has spectrum `{1}` and makes every nonzero
orbit `{Uⁿ x : n ≥ 0}` dense in `X` (in particular, both `¬ISP(X)` and `¬ISubP(X)` hold).

The 18 Comparator targets cover:

* **Theorem 1.1 (`main_seqLp_prod`, `main_c0_prod`, `main_complemented_seqLp`,
  `main_complemented_c0`):** For `Z ∈ {ℓ^p(ℕ) : 1 ≤ p < ∞} ∪ {c₀(ℕ)}` and an arbitrary
  separable complex Banach space `Y` (with no basis, FDD, or approximation property assumed),
  `Z × Y`—and hence every separable Banach space containing a complemented copy of `Z`—satisfies
  `HasHypercyclicExponential`.
* **Lemma 2.3 (`markushevich_basis`):** Markushevich's theorem (1943) for every
  infinite-dimensional separable complex normed space.
* **Corollary 1.2 (`sobczyk_theorem`, `corollary_sobczyk_embedding`,
  `corollary_sobczyk_subspace`):** Sobczyk's theorem (1941, Veech's 1971 proof) and the
  uncomplemented `c₀ ↪ X` sweep.
* **Corollary 1.3 (`bessaga_pelczynski_theorem`, `corollary_bessaga_pelczynski_embedding`,
  `corollary_bessaga_pelczynski_subspace`):** The Bessaga–Pełczyński theorem (1958, Theorem 4)
  and the `c₀ ↪ X*` sweep.
* **Corollary 1.4 (`corollary_james_space`, `corollary_james_space_universal`):** Existence and
  universal hypercyclicity of the concrete complex James space `J` (and any isometric realization).
* **Corollary 1.5 (`corollary_lp_direct_sum`, `corollary_c0_direct_sum`):** Natural-number-indexed
  `ℓ^p`-direct sums (`1 ≤ p < ∞`) and `c₀`-direct sums of nontrivial separable complex Banach
  spaces (a nontrivial summand at every `n : ℕ`).
* **Corollary 1.6(ii) (`corollary_closed_compl_seqLp`, `corollary_closed_compl_c0`):**
  Closed-complemented subspace / pathological-summand stability forms.
* **Proposition 6.1 (`proposition_sharp_sandwich_boundary`):** Sharpness of the complemented
  `ℓ^p`/`c₀` boundary for bounded linear sandwiches.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace Paper2

section Definitions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A bounded operator `T` on a complex normed space `X` is *transitive* when its only closed
invariant linear subspaces are `⊥ = {0}` and `⊤ = X`. -/
def IsTransitive (T : X →L[ℂ] X) : Prop :=
  ∀ M : Submodule ℂ X, IsClosed (M : Set X) → (∀ x ∈ M, T x ∈ M) → M = ⊥ ∨ M = ⊤

/-- Complex `c₀`: complex sequences tending to zero, with the supremum norm. -/
abbrev C0 : Type := ZeroAtInftyContinuousMap ℕ ℂ

/-- Complex `ℓ^p = ℓ^p(ℕ, ℂ)`. -/
abbrev SeqLp (p : ENNReal) : Type := lp (fun _ : ℕ => ℂ) p

/-- There is a transitive quasinilpotent `Q` on `X` such that `U = exp (i Q)` has spectrum `{1}`
and every nonzero vector has a dense orbit `{Uⁿ x : n ≥ 0}`. -/
def HasHypercyclicExponential (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Prop :=
  ∃ Q : X →L[ℂ] X, spectrum ℂ Q = {0} ∧ IsTransitive Q ∧
    spectrum ℂ (NormedSpace.exp (Complex.I • Q)) = {1} ∧
    ∀ x : X, x ≠ 0 →
      Dense (Set.range fun n : ℕ => (NormedSpace.exp (Complex.I • Q) ^ n) x)

/-- Squared James variation `∑_{i < n} ‖x (p (2i)) - x (p (2i + 1))‖²` along `p : ℕ → ℕ`. -/
def jamesVariationSq (x : ℕ → ℂ) (n : ℕ) (p : ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ‖x (p (2 * i)) - x (p (2 * i + 1))‖ ^ 2

/-- The set of James variations of `x : ℕ → ℂ` over all strictly increasing sequences `p : ℕ → ℕ`. -/
def jamesVariationSet (x : ℕ → ℂ) : Set ℝ :=
  { r : ℝ | ∃ (n : ℕ) (p : ℕ → ℕ), StrictMono p ∧ r = Real.sqrt (jamesVariationSq x n p) }

/-- The James norm `‖x‖_J = sup { (∑_{i < n} |x(p(2i)) - x(p(2i+1))|²)^{1/2} : p strictly increasing }`. -/
def jamesVariationNorm (x : ℕ → ℂ) : ℝ := sSup (jamesVariationSet x)

end Definitions

/-! ### Main results -/

/-! #### Theorem 1.1: Basis-Free Sandwich Factorization -/

/-- **Theorem 1.1 (`ℓ^p` case)**: for every `1 ≤ p < ∞` and every separable complex Banach space
`Y` (with no basis, FDD, or approximation property assumed), `SeqLp p × Y` satisfies
`HasHypercyclicExponential`. -/
theorem main_seqLp_prod (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] :
    HasHypercyclicExponential (SeqLp p × Y) := by
  sorry

/-- **Theorem 1.1 (`c₀` case)**: for every separable complex Banach space `Y` (with no basis, FDD,
or approximation property assumed), `C0 × Y` satisfies `HasHypercyclicExponential`. -/
theorem main_c0_prod
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] :
    HasHypercyclicExponential (C0 × Y) := by
  sorry

/-- **Theorem 1.1 (complemented `ℓ^p` form)**: every separable complex Banach space `X` admitting a
bounded projection `P` onto a subspace linearly homeomorphic to `SeqLp p` (`1 ≤ p < ∞`) satisfies
`HasHypercyclicExponential X`. -/
theorem main_complemented_seqLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (P : X →L[ℂ] X) (hP : P.comp P = P)
    (eZ : LinearMap.range (P : X →ₗ[ℂ] X) ≃L[ℂ] SeqLp p) :
    HasHypercyclicExponential X := by
  sorry

/-- **Theorem 1.1 (complemented `c₀` form)**: every separable complex Banach space `X` admitting a
bounded projection `P` onto a subspace linearly homeomorphic to `C0` satisfies
`HasHypercyclicExponential X`. -/
theorem main_complemented_c0
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (P : X →L[ℂ] X) (hP : P.comp P = P)
    (eZ : LinearMap.range (P : X →ₗ[ℂ] X) ≃L[ℂ] C0) :
    HasHypercyclicExponential X := by
  sorry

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
  sorry

/-! #### Corollary 1.2: Sobczyk's Theorem Sweep -/

/-- **Sobczyk's theorem (1941)**: every isomorphic embedding `J : C0 →L[ℂ] X` (`c * ‖a‖ ≤ ‖J a‖`,
`c > 0`) into a separable complex normed space `X` admits a bounded left inverse `Q : X →L[ℂ] C0`
with `‖Q‖ ≤ 2 * c⁻¹`. -/
theorem sobczyk_theorem
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [TopologicalSpace.SeparableSpace X]
    (J : C0 →L[ℂ] X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖) :
    ∃ Q : X →L[ℂ] C0,
      (∀ a : C0, Q (J a) = a) ∧ ‖Q‖ ≤ 2 * c⁻¹ := by
  sorry

/-- **Corollary 1.2 (embedding form)**: every separable complex Banach space `X` admitting an
isomorphic embedding `J : C0 →L[ℂ] X` (no complementation hypothesis) satisfies
`HasHypercyclicExponential X`. -/
theorem corollary_sobczyk_embedding
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (J : C0 →L[ℂ] X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖) :
    HasHypercyclicExponential X := by
  sorry

/-- **Corollary 1.2 (subspace form)**: every separable complex Banach space `X` containing a
subspace linearly homeomorphic to `C0` (no complementation hypothesis) satisfies
`HasHypercyclicExponential X`. -/
theorem corollary_sobczyk_subspace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (Y : Submodule ℂ X) (e : Y ≃L[ℂ] C0) :
    HasHypercyclicExponential X := by
  sorry

/-! #### Corollary 1.3: Bessaga–Pełczyński Sweep -/

/-- **Bessaga–Pełczyński theorem (1958, Theorem 4)**: if `C0` embeds isomorphically into the dual
`StrongDual ℂ X` of a complex Banach space `X`, then `X` contains a complemented copy of
`SeqLp 1`. -/
theorem bessaga_pelczynski_theorem
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (J : C0 →L[ℂ] StrongDual ℂ X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖) :
    ∃ (P : X →L[ℂ] X),
      P.comp P = P ∧
      Nonempty (LinearMap.range (P : X →ₗ[ℂ] X) ≃L[ℂ] SeqLp 1) := by
  sorry

/-- **Corollary 1.3 (embedding form)**: every separable complex Banach space `X` whose dual
admits an isomorphic embedding of `C0` satisfies `HasHypercyclicExponential X`. -/
theorem corollary_bessaga_pelczynski_embedding
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (J : C0 →L[ℂ] StrongDual ℂ X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖) :
    HasHypercyclicExponential X := by
  sorry

/-- **Corollary 1.3 (subspace form)**: every separable complex Banach space `X` whose dual
contains a subspace linearly homeomorphic to `C0` satisfies `HasHypercyclicExponential X`. -/
theorem corollary_bessaga_pelczynski_subspace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (Y : Submodule ℂ (StrongDual ℂ X)) (e : Y ≃L[ℂ] C0) :
    HasHypercyclicExponential X := by
  sorry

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
  sorry

/-- **Corollary 1.4 (universal form)**: every complex normed space `J` isometrically realizing
`{ x ∈ C₀(ℕ, ℂ) : BddAbove (jamesVariationSet x) }` under `jamesVariationNorm` satisfies
`HasHypercyclicExponential J`. -/
theorem corollary_james_space_universal
    (J : Type*) [NormedAddCommGroup J] [NormedSpace ℂ J]
    (e : J →ₗ[ℂ] C0) (he_inj : Function.Injective e)
    (he_range : ∀ x : C0, x ∈ Set.range e ↔ BddAbove (jamesVariationSet x))
    (he_norm : ∀ u : J, ‖u‖ = jamesVariationNorm (e u)) :
    HasHypercyclicExponential J := by
  sorry

/-! #### Corollary 1.5: Natural-Number-Indexed `ℓ^p`- and `c₀`-Direct Sums -/

/-- **Corollary 1.5 (`ℓ^p`-direct sums)**: for `1 ≤ p < ∞` and any natural-number-indexed family
`E : ℕ → Type*` of nontrivial separable complex Banach spaces, `lp E p` satisfies
`HasHypercyclicExponential`. -/
theorem corollary_lp_direct_sum (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    [∀ n, CompleteSpace (E n)] [∀ n, TopologicalSpace.SeparableSpace (E n)]
    [∀ n, Nontrivial (E n)] :
    HasHypercyclicExponential (lp E p) := by
  sorry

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
      HasHypercyclicExponential S := by
  sorry

/-! #### Corollary 1.6(ii): Closed-Complement / Pathological-Summand Stability -/

/-- **Closed-complement form (`ℓ^p`)**: if `M` and `N` are closed complementary subspaces of a
separable complex Banach space `X` and `M ≃L[ℂ] SeqLp p` (`1 ≤ p < ∞`), then
`HasHypercyclicExponential X`. -/
theorem corollary_closed_compl_seqLp (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {M N : Submodule ℂ X} (hM : IsClosed (M : Set X)) (hN : IsClosed (N : Set X))
    (hMN : IsCompl M N) (eZ : M ≃L[ℂ] SeqLp p) :
    HasHypercyclicExponential X := by
  sorry

/-- **Closed-complement form (`c₀`)**: if `M` and `N` are closed complementary subspaces of a
separable complex Banach space `X` and `M ≃L[ℂ] C0`, then `HasHypercyclicExponential X`. -/
theorem corollary_closed_compl_c0
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {M N : Submodule ℂ X} (hM : IsClosed (M : Set X)) (hN : IsClosed (N : Set X))
    (hMN : IsCompl M N) (eZ : M ≃L[ℂ] C0) :
    HasHypercyclicExponential X := by
  sorry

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
      Nonempty (Z₂ ≃L[ℂ] LinearMap.range (P : X →ₗ[ℂ] X)) := by
  sorry

end Paper2
