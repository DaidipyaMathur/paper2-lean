module

public import Paper2.MainTheorem

/-!
# Banach-Space Geometric Corollaries (Section 5 of Paper 2)

Derives from Theorem 1.1 (`Paper2.MainTheorem`):

1. **Pathological summand stability** (`hasHypercyclicExponential_prod_seqLp_right`,
   `hasHypercyclicExponential_prod_c0_right`): for every separable complex Banach space `Y`
   (without assuming a Schauder basis, FDD, or the approximation property), `Y × SeqLp p`
   (`1 ≤ p < ∞`) and `Y × C0` satisfy `HasHypercyclicExponential`.
2. **Closed-complemented subspace form** (`hasHypercyclicExponential_of_isCompl_seqLp`,
   `hasHypercyclicExponential_of_isCompl_c0`): if `M` and `N` are closed complementary
   subspaces of a separable complex Banach space `X` (`IsCompl M N`) with `M ≃L[ℂ] SeqLp p`
   (or `C0`), then `HasHypercyclicExponential X`.
3. **Natural-number-indexed `ℓ^p`-direct sums** (`hasHypercyclicExponential_lp_sum`,
   `hasHypercyclicExponential_lp_const`): for every `1 ≤ p < ∞` and every `ℕ`-indexed family
   `(E_n)_{n ∈ ℕ}` of nontrivial separable complex Banach spaces, `lp E p` satisfies
   `HasHypercyclicExponential`, strictly generalizing Grivaux–Roginskaya (2014, Theorem 1.1).
4. **James-type `ℓ²`-absorbing spaces** (`hasHypercyclicExponential_of_equiv_seqLp2_prod`):
   any separable complex Banach space satisfying `X ≃L[ℂ] SeqLp 2 × X` (such as James's
   space `J` by Casazza–Lin–Lohman 1977) satisfies `HasHypercyclicExponential X`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace Paper2

open TransitiveOperators

/-! ### Pathological summand stability (Corollary 1.5) -/

/-- For every separable complex Banach space `Y` and `1 ≤ p < ∞`, `Y × SeqLp p` satisfies
`HasHypercyclicExponential`. -/
theorem hasHypercyclicExponential_prod_seqLp_right (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] :
    HasHypercyclicExponential (Y × SeqLp p) :=
  hasHypercyclicExponential_of_equiv (ContinuousLinearEquiv.prodComm ℂ (SeqLp p) Y)
    (hasHypercyclicExponential_seqLp_prod p hp Y)

/-- For every separable complex Banach space `Y`, `Y × C0` satisfies `HasHypercyclicExponential`. -/
theorem hasHypercyclicExponential_prod_c0_right
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] :
    HasHypercyclicExponential (Y × C0) :=
  hasHypercyclicExponential_of_equiv (ContinuousLinearEquiv.prodComm ℂ C0 Y)
    (hasHypercyclicExponential_c0_prod Y)

/-! ### Closed-complemented subspace formulation -/

/-- If `M` and `N` are closed complementary subspaces of a separable complex Banach space `X`
and `M ≃L[ℂ] SeqLp p` (`1 ≤ p < ∞`), then `X` satisfies `HasHypercyclicExponential`. -/
theorem hasHypercyclicExponential_of_isCompl_seqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {M N : Submodule ℂ X} (hM : IsClosed (M : Set X)) (hN : IsClosed (N : Set X))
    (hMN : IsCompl M N) (eZ : M ≃L[ℂ] SeqLp p) :
    HasHypercyclicExponential X := by
  have : CompleteSpace M := hM.completeSpace_coe
  have : CompleteSpace N := hN.completeSpace_coe
  have : SecondCountableTopology X :=
    UniformSpace.secondCountable_of_separable X
  let e : (M × N) ≃L[ℂ] X :=
    (M.prodEquivOfIsCompl N hMN).toContinuousLinearEquivOfContinuous
      (M.subtypeL.coprod N.subtypeL).continuous
  let e' : (SeqLp p × N) ≃L[ℂ] X :=
    (eZ.symm.prodCongr (ContinuousLinearEquiv.refl ℂ N)).trans e
  exact hasHypercyclicExponential_of_equiv e' (hasHypercyclicExponential_seqLp_prod p hp N)

/-- If `M` and `N` are closed complementary subspaces of a separable complex Banach space `X`
and `M ≃L[ℂ] C0`, then `X` satisfies `HasHypercyclicExponential`. -/
theorem hasHypercyclicExponential_of_isCompl_c0
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    {M N : Submodule ℂ X} (hM : IsClosed (M : Set X)) (hN : IsClosed (N : Set X))
    (hMN : IsCompl M N) (eZ : M ≃L[ℂ] C0) :
    HasHypercyclicExponential X := by
  have : CompleteSpace M := hM.completeSpace_coe
  have : CompleteSpace N := hN.completeSpace_coe
  have : SecondCountableTopology X :=
    UniformSpace.secondCountable_of_separable X
  let e : (M × N) ≃L[ℂ] X :=
    (M.prodEquivOfIsCompl N hMN).toContinuousLinearEquivOfContinuous
      (M.subtypeL.coprod N.subtypeL).continuous
  let e' : (C0 × N) ≃L[ℂ] X :=
    (eZ.symm.prodCongr (ContinuousLinearEquiv.refl ℂ N)).trans e
  exact hasHypercyclicExponential_of_equiv e' (hasHypercyclicExponential_c0_prod N)

/-! ### Natural-number-indexed `ℓ^p`-direct sums of nontrivial separable Banach spaces (Corollary 1.5) -/

/-- The `ℓ^p`-direct sum (`1 ≤ p < ∞`) of a natural-number-indexed family of separable Banach
spaces is separable. -/
theorem separableSpace_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    [∀ n, TopologicalSpace.SeparableSpace (E n)] :
    TopologicalSpace.SeparableSpace (lp E p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  choose D hDcount hDdense using fun n : ℕ => TopologicalSpace.exists_countable_dense (E n)
  have hDne : ∀ n, (D n).Nonempty := fun n => (hDdense n).nonempty
  choose u hu using fun n : ℕ => (hDcount n).exists_eq_range (hDne n)
  -- Enumerate finitely supported tuples `l : List ℕ` representing `∑_{k < l.length} e_k (u k (l[k]))`
  let f : List ℕ → lp E p := fun l =>
    ∑ k ∈ Finset.range l.length, lp.single p k (u k (l.getD k 0))
  refine ⟨⟨Set.range f, Set.countable_range f, Metric.dense_iff.2 fun x ε hε => ?_⟩⟩
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (lp.hasSum_single hp x).tendsto_sum_nat
    (ε / 2) (half_pos hε)
  have hxn : ‖(∑ k ∈ Finset.range n, lp.single p k (x k)) - x‖ < ε / 2 := by
    simpa [dist_eq_norm] using hn n le_rfl
  -- Approximate each `x k` (`k < n`) within `ε / (2 * (n + 1))` by `u k (idx k)`
  have hδ : 0 < ε / (2 * ((n : ℝ) + 1)) := by positivity
  have happrox : ∀ k : ℕ, ∃ j : ℕ, ‖u k j - x k‖ < ε / (2 * ((n : ℝ) + 1)) := fun k => by
    obtain ⟨y, hyx, hyD⟩ := Metric.dense_iff.1 (hDdense k) (x k) _ hδ
    rw [hu k] at hyD
    obtain ⟨j, rfl⟩ := hyD
    exact ⟨j, by simpa [Metric.mem_ball, dist_eq_norm] using hyx⟩
  choose idx hidx using happrox
  let l : List ℕ := (List.range n).map idx
  have hlen : l.length = n := by simp [l]
  have hfl : f l = ∑ k ∈ Finset.range n, lp.single p k (u k (idx k)) := by
    simp only [f, hlen]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := Finset.mem_range.1 hk
    simp [l, List.getD_eq_getElem?_getD, List.getElem?_range hk']
  refine ⟨f l, ?_, ⟨l, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, hfl]
  have hsum_diff : ‖(∑ k ∈ Finset.range n, lp.single p k (u k (idx k))) -
      (∑ k ∈ Finset.range n, lp.single p k (x k))‖ ≤
      ∑ k ∈ Finset.range n, ‖u k (idx k) - x k‖ := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← lp.single_sub, lp.norm_single hp0]
  have hsum_lt : ∑ k ∈ Finset.range n, ‖u k (idx k) - x k‖ < ε / 2 := by
    calc ∑ k ∈ Finset.range n, ‖u k (idx k) - x k‖
        ≤ ∑ _k ∈ Finset.range n, (ε / (2 * ((n : ℝ) + 1))) :=
          Finset.sum_le_sum fun k _ => (hidx k).le
      _ = (n : ℝ) * (ε / (2 * ((n : ℝ) + 1))) := by simp
      _ < ((n : ℝ) + 1) * (ε / (2 * ((n : ℝ) + 1))) := by
          gcongr; linarith
      _ = ε / 2 := by field_simp
  calc ‖(∑ k ∈ Finset.range n, lp.single p k (u k (idx k))) - x‖
      ≤ ‖(∑ k ∈ Finset.range n, lp.single p k (u k (idx k))) -
          (∑ k ∈ Finset.range n, lp.single p k (x k))‖ +
        ‖(∑ k ∈ Finset.range n, lp.single p k (x k)) - x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hsum_diff.trans_lt hsum_lt) hxn
    _ = ε := add_halves ε

/-- **Corollary 1.5 (`ℓ^p`-direct sums)**: for every `1 ≤ p < ∞` and every natural-number-indexed
family `(E_n)_{n ∈ ℕ}` of nontrivial separable complex Banach spaces (without any basis, FDD, or
approximation property hypothesis), the `ℓ^p`-direct sum `lp E p` satisfies
`HasHypercyclicExponential`. -/
theorem hasHypercyclicExponential_lp_sum (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    [∀ n, CompleteSpace (E n)] [∀ n, TopologicalSpace.SeparableSpace (E n)]
    [∀ n, Nontrivial (E n)] :
    HasHypercyclicExponential (lp E p) := by
  have : TopologicalSpace.SeparableSpace (lp E p) := separableSpace_lp p hp E
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  -- Pick unit vectors `v n : E n` and norm-1 duals `φ n : StrongDual ℂ (E n)` with `φ n (v n) = 1`
  have hv_ex : ∀ n, ∃ v : E n, ‖v‖ = 1 := fun n => by
    obtain ⟨x, hx⟩ := exists_ne (0 : E n)
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (norm_pos_iff.mpr hx)), inv_mul_cancel₀ hxn]
  choose v hv using hv_ex
  choose φ hφ_norm hφ_val using fun n : ℕ =>
    exists_dual_vector ℂ (v n) (by rw [hv n]; norm_num)
  have hφ_v : ∀ n, φ n (v n) = 1 := fun n => by
    have h := hφ_val n
    rw [hv n] at h
    simpa using h
  have hφ_le : ∀ n (y : E n), ‖φ n y‖ ≤ ‖y‖ := fun n y => by
    calc ‖φ n y‖ ≤ ‖φ n‖ * ‖y‖ := (φ n).le_opNorm y
      _ = 1 * ‖y‖ := by rw [hφ_norm n]
      _ = ‖y‖ := one_mul _
  -- Bounded projection `P : lp E p →L[ℂ] lp E p`, `(P x) n = φ n (x n) • v n`
  have hmemP : ∀ x : lp E p, Memℓp (fun n => φ n (x n) • v n) p := fun x => by
    refine memℓp_gen ?_
    have hx : Summable fun n => ‖x n‖ ^ p.toReal := (memℓp_gen_iff hP).1 x.2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hx
    rw [norm_smul, hv n, mul_one]
    exact Real.rpow_le_rpow (norm_nonneg _) (hφ_le n (x n)) hP.le
  let P : lp E p →L[ℂ] lp E p :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨fun n => φ n (x n) • v n, hmemP x⟩
        map_add' := fun x y => lp.ext (funext fun n => by
          change φ n (x n + y n) • v n = φ n (x n) • v n + φ n (y n) • v n
          rw [map_add, add_smul])
        map_smul' := fun r x => lp.ext (funext fun n => by
          change φ n (r • x n) • v n = r • (φ n (x n) • v n)
          rw [map_smul, smul_eq_mul, mul_smul]) }
      1 fun x => by
        change ‖(⟨fun n => φ n (x n) • v n, hmemP x⟩ : lp E p)‖ ≤ 1 * ‖x‖
        rw [one_mul, lp.norm_eq_tsum_rpow hP, lp.norm_eq_tsum_rpow hP]
        refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by positivity)
        have h1 : Summable fun n => ‖φ n (x n) • v n‖ ^ p.toReal := (memℓp_gen_iff hP).1 (hmemP x)
        have h2 : Summable fun n => ‖x n‖ ^ p.toReal := (memℓp_gen_iff hP).1 x.2
        refine h1.tsum_le_tsum (fun n => ?_) h2
        rw [norm_smul, hv n, mul_one]
        exact Real.rpow_le_rpow (norm_nonneg _) (hφ_le n (x n)) hP.le
  have hPP : P.comp P = P := by
    ext x n
    change φ n (φ n (x n) • v n) • v n = φ n (x n) • v n
    rw [map_smul, smul_eq_mul, hφ_v n, mul_one]
  -- Isometric equivalence `range P ≃L[ℂ] SeqLp p`
  have hmemTo : ∀ x : lp E p, Memℓp (fun n => φ n (x n)) p := fun x => by
    refine memℓp_gen ?_
    have hx : Summable fun n => ‖x n‖ ^ p.toReal := (memℓp_gen_iff hP).1 x.2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hx
    exact Real.rpow_le_rpow (norm_nonneg _) (hφ_le n (x n)) hP.le
  have hmemInv : ∀ c : SeqLp p, Memℓp (fun n => (c : ℕ → ℂ) n • v n) p := fun c => by
    refine memℓp_gen ?_
    have hc : Summable fun n => ‖(c : ℕ → ℂ) n‖ ^ p.toReal := (memℓp_gen_iff hP).1 c.2
    simpa [norm_smul, hv] using hc
  let toSeq : LinearMap.range (P : lp E p →ₗ[ℂ] lp E p) →L[ℂ] SeqLp p :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨fun n => φ n ((x : lp E p) n), hmemTo x⟩
        map_add' := fun x y => lp.ext (funext fun n => map_add (φ n) _ _)
        map_smul' := fun r x => lp.ext (funext fun n => map_smul (φ n) _ _) }
      1 fun x => by
        change ‖(⟨fun n => φ n ((x : lp E p) n), hmemTo x⟩ : SeqLp p)‖ ≤ 1 * ‖(x : lp E p)‖
        rw [one_mul, lp.norm_eq_tsum_rpow hP, lp.norm_eq_tsum_rpow hP]
        refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by positivity)
        have h1 : Summable fun n => ‖φ n ((x : lp E p) n)‖ ^ p.toReal :=
          (memℓp_gen_iff hP).1 (hmemTo x)
        have h2 : Summable fun n => ‖(x : lp E p) n‖ ^ p.toReal :=
          (memℓp_gen_iff hP).1 (x : lp E p).2
        exact h1.tsum_le_tsum (fun n => Real.rpow_le_rpow (norm_nonneg _) (hφ_le n _) hP.le) h2
  let invSeq : SeqLp p →L[ℂ] LinearMap.range (P : lp E p →ₗ[ℂ] lp E p) :=
    LinearMap.mkContinuous
      { toFun := fun c =>
          ⟨⟨fun n => (c : ℕ → ℂ) n • v n, hmemInv c⟩,
            ⟨⟨fun n => (c : ℕ → ℂ) n • v n, hmemInv c⟩,
              lp.ext (funext fun n => by
                change φ n ((c : ℕ → ℂ) n • v n) • v n = (c : ℕ → ℂ) n • v n
                rw [map_smul, smul_eq_mul, hφ_v n, mul_one])⟩⟩
        map_add' := fun c₁ c₂ => Subtype.ext (lp.ext (funext fun n => by
          change ((c₁ : ℕ → ℂ) n + (c₂ : ℕ → ℂ) n) • v n = _
          rw [add_smul]; rfl))
        map_smul' := fun r c => Subtype.ext (lp.ext (funext fun n => by
          change (r * (c : ℕ → ℂ) n) • v n = r • ((c : ℕ → ℂ) n • v n)
          rw [mul_smul])) }
      1 fun c => by
        rw [one_mul]
        change ‖(⟨fun n => (c : ℕ → ℂ) n • v n, hmemInv c⟩ : lp E p)‖ ≤ ‖c‖
        rw [lp.norm_eq_tsum_rpow hP, lp.norm_eq_tsum_rpow hP]
        exact le_of_eq (congrArg (· ^ (1 / p.toReal)) (tsum_congr fun n => by
          rw [norm_smul, hv n, mul_one]))
  let eZ : LinearMap.range (P : lp E p →ₗ[ℂ] lp E p) ≃L[ℂ] SeqLp p :=
    { toLinearEquiv :=
        { toFun := toSeq
          invFun := invSeq
          map_add' := toSeq.map_add'
          map_smul' := toSeq.map_smul'
          left_inv := fun ⟨x, ⟨a, ha⟩⟩ => by
            refine Subtype.ext (lp.ext (funext fun n => ?_))
            change φ n (x n) • v n = x n
            rw [← ha]
            change φ n (φ n (a n) • v n) • v n = φ n (a n) • v n
            rw [map_smul, smul_eq_mul, hφ_v n, mul_one]
          right_inv := fun c => lp.ext (funext fun n => by
            change φ n ((c : ℕ → ℂ) n • v n) = (c : ℕ → ℂ) n
            rw [map_smul, smul_eq_mul, hφ_v n, mul_one]) }
      continuous_toFun := toSeq.continuous
      continuous_invFun := invSeq.continuous }
  exact hasHypercyclicExponential_of_complemented_seqLp p hp P hPP eZ

/-- Single-space specialization of Corollary 1.4: for any nontrivial separable complex Banach
space `Z` (without basis, FDD, or AP) and any `1 ≤ p < ∞`, `lp (fun _ : ℕ => Z) p` satisfies
`HasHypercyclicExponential`. -/
theorem hasHypercyclicExponential_lp_const (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z] [Nontrivial Z] :
    HasHypercyclicExponential (lp (fun _ : ℕ => Z) p) :=
  hasHypercyclicExponential_lp_sum p hp (fun _ => Z)

/-! ### James-type `ℓ²`-absorbing spaces (Corollary 1.3) -/

/-- Any separable complex Banach space `X` satisfying `X ≃L[ℂ] SeqLp 2 × X` (such as James's
space `J` by Casazza–Lin–Lohman 1977) satisfies `HasHypercyclicExponential X`. -/
theorem hasHypercyclicExponential_of_equiv_seqLp2_prod
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (e : X ≃L[ℂ] (SeqLp 2 × X)) :
    HasHypercyclicExponential X :=
  hasHypercyclicExponential_of_equiv e.symm
    (hasHypercyclicExponential_seqLp_prod 2 (by norm_num) X)

/-! ### Natural-number-indexed `c₀`-direct sums of nontrivial separable Banach spaces (Corollary 1.5, `c₀` case) -/

/-- The closed `c₀`-direct sum submodule of `lp E ⊤`: sequences `(x_n)` with `‖x_n‖ → 0`. -/
def c0SumSubmodule (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)] :
    Submodule ℂ (lp E ⊤) where
  carrier := { x : lp E ⊤ | Tendsto (fun n => ‖x n‖) atTop (𝓝 0) }
  zero_mem' := by
    show Tendsto (fun n => ‖((0 : lp E ⊤) : ∀ n, E n) n‖) atTop (𝓝 0)
    simp
  add_mem' {x y} hx hy := by
    show Tendsto (fun n => ‖(x + y : lp E ⊤) n‖) atTop (𝓝 0)
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => norm_add_le (x n) (y n)) ?_
    simpa using hx.add hy
  smul_mem' c {x} hx := by
    show Tendsto (fun n => ‖(c • x : lp E ⊤) n‖) atTop (𝓝 0)
    have h : (fun n => ‖(c • x : lp E ⊤) n‖) = fun n => ‖c‖ * ‖x n‖ :=
      funext fun n => norm_smul c (x n)
    rw [h]
    simpa using hx.const_mul ‖c‖

/-- The `c₀`-direct sum `(⨁_{n ∈ ℕ} E_n)_{c₀}` equipped with the supremum norm. -/
abbrev C0Sum (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)] :
    Type _ :=
  c0SumSubmodule E

theorem isClosed_c0SumSubmodule (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] :
    IsClosed (c0SumSubmodule E : Set (lp E ⊤)) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  show Tendsto (fun n => ‖x n‖) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (half_pos hε)
  have hy_tend : Tendsto (fun n => ‖y n‖) atTop (𝓝 0) := hy_mem
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hy_tend (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hy_n : ‖y n‖ < ε / 2 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  have hxy_n : ‖x n - y n‖ ≤ ‖x - y‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) n
  have hxy_lt : ‖x - y‖ < ε / 2 := by rwa [dist_eq_norm] at hy_dist
  calc ‖x n‖ = ‖(x n - y n) + y n‖ := by rw [sub_add_cancel]
    _ ≤ ‖x n - y n‖ + ‖y n‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖y n‖ := add_le_add hxy_n le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hxy_lt hy_n
    _ = ε := add_halves ε

instance completeSpace_c0Sum (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] [∀ n, CompleteSpace (E n)] :
    CompleteSpace (C0Sum E) :=
  (isClosed_c0SumSubmodule E).completeSpace_coe

/-- A single-coordinate vector `lp.single ⊤ k v` belongs to `c0SumSubmodule E`. -/
theorem single_mem_c0SumSubmodule {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] (k : ℕ) (v : E k) :
    lp.single ⊤ k v ∈ c0SumSubmodule E := by
  show Tendsto (fun n => ‖(lp.single ⊤ k v : lp E ⊤) n‖) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k + 1, fun n hn => ?_⟩)
  have hne : n ≠ k := by omega
  simp [hne]

/-- The `c₀`-direct sum of a natural-number-indexed family of separable Banach spaces is separable. -/
theorem separableSpace_c0Sum (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] [∀ n, TopologicalSpace.SeparableSpace (E n)] :
    TopologicalSpace.SeparableSpace (C0Sum E) := by
  choose D hDcount hDdense using fun n : ℕ => TopologicalSpace.exists_countable_dense (E n)
  have hDne : ∀ n, (D n).Nonempty := fun n => (hDdense n).nonempty
  choose u hu using fun n : ℕ => (hDcount n).exists_eq_range (hDne n)
  let singleC0 (k : ℕ) (v : E k) : C0Sum E := ⟨lp.single ⊤ k v, single_mem_c0SumSubmodule k v⟩
  let f : List ℕ → C0Sum E := fun l =>
    ∑ k ∈ Finset.range l.length, singleC0 k (u k (l.getD k 0))
  refine ⟨⟨Set.range f, Set.countable_range f, Metric.dense_iff.2 fun x ε hε => ?_⟩⟩
  have hx_tend : Tendsto (fun n => ‖(x : lp E ⊤) n‖) atTop (𝓝 0) := x.2
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hx_tend (ε / 2) (half_pos hε)
  have happrox : ∀ k : ℕ, ∃ j : ℕ, ‖u k j - (x : lp E ⊤) k‖ < ε / 2 := fun k => by
    obtain ⟨y, hyx, hyD⟩ := Metric.dense_iff.1 (hDdense k) ((x : lp E ⊤) k) (ε / 2) (half_pos hε)
    rw [hu k] at hyD
    obtain ⟨j, rfl⟩ := hyD
    exact ⟨j, by simpa [Metric.mem_ball, dist_eq_norm] using hyx⟩
  choose idx hidx using happrox
  let l : List ℕ := (List.range n).map idx
  have hlen : l.length = n := by simp [l]
  have hfl_val : ∀ k : ℕ, ((f l : C0Sum E) : lp E ⊤) k =
      if k < n then u k (idx k) else 0 := fun k => by
    have hcoe : ((f l : C0Sum E) : lp E ⊤) =
        ∑ i ∈ Finset.range n, lp.single ⊤ i (u i (idx i)) := by
      dsimp only [f]
      rw [Submodule.coe_sum, hlen]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.1 hi
      simp [singleC0, l, List.getD_eq_getElem?_getD, List.getElem?_range hi']
    rw [hcoe, lp.coeFn_sum, Finset.sum_apply]
    by_cases hk : k < n
    · rw [ite_eq_left hk, Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [hik.symm]
      · intro hkn; exact absurd (Finset.mem_range.2 hk) hkn
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hin : i < n := Finset.mem_range.1 hi
      have hki : k ≠ i := by omega
      simp [hki]
  refine ⟨f l, ?_, ⟨l, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖((f l : C0Sum E) : lp E ⊤) - (x : lp E ⊤)‖ < ε
  refine lt_of_le_of_lt (lp.norm_le_of_forall_le (half_pos hε).le fun k => ?_) (half_lt_self hε)
  change ‖((f l : C0Sum E) : lp E ⊤) k - (x : lp E ⊤) k‖ ≤ ε / 2
  rw [hfl_val k]
  split_ifs with hk
  · exact (hidx k).le
  · rw [zero_sub, norm_neg]
    have h := hn k (not_lt.1 hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    exact h.le

/-- **Corollary 1.5 (`c₀`-direct sums)**: for every natural-number-indexed family `(E_n)_{n ∈ ℕ}`
of nontrivial separable complex Banach spaces (without any basis, FDD, or approximation property
hypothesis), the `c₀`-direct sum `C0Sum E` satisfies `HasHypercyclicExponential`. -/
theorem hasHypercyclicExponential_c0_sum
    (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]
    [∀ n, CompleteSpace (E n)] [∀ n, TopologicalSpace.SeparableSpace (E n)]
    [∀ n, Nontrivial (E n)] :
    HasHypercyclicExponential (C0Sum E) := by
  have : TopologicalSpace.SeparableSpace (C0Sum E) := separableSpace_c0Sum E
  have hv_ex : ∀ n, ∃ v : E n, ‖v‖ = 1 := fun n => by
    obtain ⟨x, hx⟩ := exists_ne (0 : E n)
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (norm_pos_iff.mpr hx)), inv_mul_cancel₀ hxn]
  choose v hv using hv_ex
  choose φ hφ_norm hφ_val using fun n : ℕ =>
    exists_dual_vector ℂ (v n) (by rw [hv n]; norm_num)
  have hφ_v : ∀ n, φ n (v n) = 1 := fun n => by
    have h := hφ_val n
    rw [hv n] at h
    simpa using h
  have hφ_le : ∀ n (y : E n), ‖φ n y‖ ≤ ‖y‖ := fun n y => by
    calc ‖φ n y‖ ≤ ‖φ n‖ * ‖y‖ := (φ n).le_opNorm y
      _ = 1 * ‖y‖ := by rw [hφ_norm n]
      _ = ‖y‖ := one_mul _
  -- Bounded projection `P : C0Sum E →L[ℂ] C0Sum E`, `(P x) n = φ n (x n) • v n`
  have hmemP_lp : ∀ x : C0Sum E, Memℓp (fun n => φ n ((x : lp E ⊤) n) • v n) ⊤ := fun x =>
    memℓp_infty ⟨‖(x : lp E ⊤)‖, by
      rintro _ ⟨n, rfl⟩
      exact (show ‖φ n ((x : lp E ⊤) n) • v n‖ ≤ ‖(x : lp E ⊤)‖ by
        rw [norm_smul, hv n, mul_one]
        exact (hφ_le n _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero (x : lp E ⊤) n))⟩
  have hmemP_c0 : ∀ x : C0Sum E,
      (⟨fun n => φ n ((x : lp E ⊤) n) • v n, hmemP_lp x⟩ : lp E ⊤) ∈ c0SumSubmodule E := fun x => by
    show Tendsto (fun n => ‖φ n ((x : lp E ⊤) n) • v n‖) atTop (𝓝 0)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) x.2
    rw [norm_smul, hv n, mul_one]
    exact hφ_le n _
  let P : C0Sum E →L[ℂ] C0Sum E :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨⟨fun n => φ n ((x : lp E ⊤) n) • v n, hmemP_lp x⟩, hmemP_c0 x⟩
        map_add' := fun x y => Subtype.ext (lp.ext (funext fun n => by
          change φ n ((x : lp E ⊤) n + (y : lp E ⊤) n) • v n =
            φ n ((x : lp E ⊤) n) • v n + φ n ((y : lp E ⊤) n) • v n
          rw [map_add, add_smul]))
        map_smul' := fun r x => Subtype.ext (lp.ext (funext fun n => by
          change φ n (r • (x : lp E ⊤) n) • v n = r • (φ n ((x : lp E ⊤) n) • v n)
          rw [map_smul, smul_eq_mul, mul_smul])) }
      1 fun x => by
        rw [one_mul]
        change ‖(⟨fun n => φ n ((x : lp E ⊤) n) • v n, hmemP_lp x⟩ : lp E ⊤)‖ ≤ ‖(x : lp E ⊤)‖
        refine lp.norm_le_of_forall_le (norm_nonneg _) fun n => ?_
        change ‖φ n ((x : lp E ⊤) n) • v n‖ ≤ ‖(x : lp E ⊤)‖
        rw [norm_smul, hv n, mul_one]
        exact (hφ_le n _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero (x : lp E ⊤) n)
  have hPP : P.comp P = P :=
    ContinuousLinearMap.ext fun x => Subtype.ext (lp.ext (funext fun n => by
      change φ n (φ n ((x : lp E ⊤) n) • v n) • v n = φ n ((x : lp E ⊤) n) • v n
      rw [map_smul, smul_eq_mul, hφ_v n, mul_one]))
  -- Isometric equivalence `range P ≃L[ℂ] C0`
  have hto_zero : ∀ x : C0Sum E,
      Tendsto (fun n => φ n ((x : lp E ⊤) n)) (Filter.cocompact ℕ) (𝓝 0) := fun x => by
    rw [tendsto_cocompact_nat_iff, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hφ_le n _) x.2
  have hinv_lp : ∀ c : C0, Memℓp (fun n => c n • v n) ⊤ := fun c =>
    memℓp_infty ⟨‖c‖, by
      rintro _ ⟨n, rfl⟩
      exact (show ‖c n • v n‖ ≤ ‖c‖ by
        rw [norm_smul, hv n, mul_one, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm c.toBCF n)⟩
  have hinv_c0 : ∀ c : C0, (⟨fun n => c n • v n, hinv_lp c⟩ : lp E ⊤) ∈ c0SumSubmodule E := fun c => by
    show Tendsto (fun n => ‖c n • v n‖) atTop (𝓝 0)
    have heq : (fun n => ‖c n • v n‖) = fun n => ‖c n‖ := funext fun n => by
      rw [norm_smul, hv n, mul_one]
    rw [heq]
    exact tendsto_zero_iff_norm_tendsto_zero.1
      (tendsto_cocompact_nat_iff.1 (ZeroAtInftyContinuousMap.zero_at_infty' c))
  let toC0Lin : LinearMap.range (P : C0Sum E →ₗ[ℂ] C0Sum E) →ₗ[ℂ] C0 :=
    { toFun := fun x => ⟨⟨fun n => φ n ((x.1 : lp E ⊤) n),
          continuous_of_discreteTopology⟩, hto_zero x.1⟩
      map_add' := fun x y => ZeroAtInftyContinuousMap.ext fun n => map_add (φ n) _ _
      map_smul' := fun r x => ZeroAtInftyContinuousMap.ext fun n => map_smul (φ n) _ _ }
  let toC0 : LinearMap.range (P : C0Sum E →ₗ[ℂ] C0Sum E) →L[ℂ] C0 :=
    LinearMap.mkContinuous toC0Lin 1 fun (x : LinearMap.range (P : C0Sum E →ₗ[ℂ] C0Sum E)) => by
      rw [one_mul]
      change ‖(⟨⟨fun n => φ n ((x.1 : lp E ⊤) n),
        continuous_of_discreteTopology⟩, hto_zero x.1⟩ : C0)‖ ≤ ‖(x.1 : lp E ⊤)‖
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun n => ?_
      change ‖φ n ((x.1 : lp E ⊤) n)‖ ≤ ‖(x.1 : lp E ⊤)‖
      exact (hφ_le n _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero (x.1 : lp E ⊤) n)
  let invC0Lin : C0 →ₗ[ℂ] LinearMap.range (P : C0Sum E →ₗ[ℂ] C0Sum E) :=
    { toFun := fun c =>
        ⟨⟨⟨fun n => c n • v n, hinv_lp c⟩, hinv_c0 c⟩,
          ⟨⟨⟨fun n => c n • v n, hinv_lp c⟩, hinv_c0 c⟩,
            Subtype.ext (lp.ext (funext fun n => by
              change φ n (c n • v n) • v n = c n • v n
              rw [map_smul, smul_eq_mul, hφ_v n, mul_one]))⟩⟩
      map_add' := fun c₁ c₂ => Subtype.ext (Subtype.ext (lp.ext (funext fun n => by
        change (c₁ n + c₂ n) • v n = c₁ n • v n + c₂ n • v n
        rw [add_smul])))
      map_smul' := fun r c => Subtype.ext (Subtype.ext (lp.ext (funext fun n => by
        change (r • c n) • v n = r • (c n • v n)
        rw [smul_eq_mul, mul_smul]))) }
  let invC0 : C0 →L[ℂ] LinearMap.range (P : C0Sum E →ₗ[ℂ] C0Sum E) :=
    { toLinearMap := invC0Lin
      cont := AddMonoidHomClass.continuous_of_bound invC0Lin 1 fun c => by
        rw [one_mul]
        change ‖(⟨fun n => c n • v n, hinv_lp c⟩ : lp E ⊤)‖ ≤ ‖c‖
        refine lp.norm_le_of_forall_le (norm_nonneg c) fun n => ?_
        change ‖c n • v n‖ ≤ ‖c‖
        rw [norm_smul, hv n, mul_one, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm c.toBCF n }
  let eZ : LinearMap.range (P : C0Sum E →ₗ[ℂ] C0Sum E) ≃L[ℂ] C0 :=
    { toLinearEquiv :=
        { toFun := toC0
          invFun := invC0
          map_add' := toC0.map_add'
          map_smul' := toC0.map_smul'
          left_inv := fun ⟨x, ⟨a, ha⟩⟩ => by
            refine Subtype.ext (Subtype.ext (lp.ext (funext fun n => ?_)))
            change φ n ((x : lp E ⊤) n) • v n = (x : lp E ⊤) n
            rw [← ha]
            change φ n (φ n ((a : lp E ⊤) n) • v n) • v n = φ n ((a : lp E ⊤) n) • v n
            rw [map_smul, smul_eq_mul, hφ_v n, mul_one]
          right_inv := fun c => ZeroAtInftyContinuousMap.ext fun n => by
            change φ n (c n • v n) = c n
            rw [map_smul, smul_eq_mul, hφ_v n, mul_one] }
      continuous_toFun := toC0.continuous
      continuous_invFun := invC0.continuous }
  exact hasHypercyclicExponential_of_complemented_c0 P hPP eZ

/-- Single-space specialization of Corollary 1.4 (`c₀` case): for any nontrivial separable complex
Banach space `Z` (without basis, FDD, or AP), `C0Sum (fun _ : ℕ => Z)` satisfies
`HasHypercyclicExponential`. -/
theorem hasHypercyclicExponential_c0_const
    (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    [TopologicalSpace.SeparableSpace Z] [Nontrivial Z] :
    HasHypercyclicExponential (C0Sum (fun _ : ℕ => Z)) :=
  hasHypercyclicExponential_c0_sum (fun _ => Z)

/-! ### Proposition 3.2: `2 × 2` coupled-block factoring through `Y / K_m` -/

namespace SandwichTower

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} {Z Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {H : SeqHost p Z} {B : MarkushevichBasis Y}
  (T : SandwichTower p α ω Z Y H B)

/-- `T.R m` annihilates every vector supported in the middle slot of level `k + 1` (`k ≥ m`). -/
theorem R_m_kill_mid {m k : ℕ} (hk : m ≤ k) (z : (T.hK.tower p).E (k + 1))
    (hz : ∀ j : Fin (T.d (k + 1)), (j : ℕ) < T.d k + T.d k →
      WithLp.ofLp (p := p) (V := Fin (T.d (k + 1)) → ℂ) z j = 0) :
    T.R m (T.𝔈.ι (k + 1) z) = 0 := by
  let Tm : (T.hK.tower p).E m →L[ℂ] (T.hK.tower p).E m := (T.hK.stages p m).T
  have hRm : T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m Tm) (T.R m) :=
    T.hR_zero_mid m
  rw [hRm (k + 1) (by omega), (T.hK.tower p).iterDiag_succ _ _ hk]
  obtain ⟨hfst, hlst⟩ := (T.hK.outs p k).fst_lst_zero_of_head_zero z hz
  have hfst' : ((T.hK.tower p).step k).fst z = 0 := hfst
  have hlst' : ((T.hK.tower p).step k).lst z = 0 := hlst
  have hz' : z = ((T.hK.tower p).step k).tri 0 (((T.hK.tower p).step k).mid z) 0 := by
    conv_lhs => rw [← ((T.hK.tower p).step k).tri_fst_mid_lst z]
    rw [hfst', hlst']
  rw [hz', ((T.hK.tower p).step k).diag_tri, map_zero, zero_apply, SeqStep.tri_zero, map_zero]

/-- **Proposition 3.2(i) (`Y / K_m` factorization)**: `R_X m (0, y) = 0` whenever `y` lies in
`K_m = ⋂_{k < m} ker (B.f k)`. Thus the `Y`-column `(J_m, B_m)` factors through `Y / K_m`. -/
theorem R_X_zero_fst_eq_zero_of_ker (m : ℕ) (y : Y) (hy : ∀ k < m, B.f k y = 0) :
    T.R_X m (WithLp.toLp p ((0 : Z), y)) = 0 := by
  set w := T.W.Ψ (WithLp.toLp p ((0 : Z), y)) with hw_def
  let u (k : ℕ) : (T.hK.tower p).E (k + 1) :=
    WithLp.toLp p fun i : Fin (T.d (k + 1)) =>
      if (i : ℕ) = 2 * T.d k then ((B.w k : ℝ) : ℂ) * B.f k y else 0
  have hu_norm : ∀ k, ‖T.𝔈.ι (k + 1) (u k)‖ ≤ (1 / 4 : ℝ) ^ (k + 1) * ‖y‖ := fun k => by
    rw [LinearIsometry.norm_map]
    let uk : FinLp p (Fin (T.d (k + 1))) := u k
    change ‖uk‖ ≤ (1 / 4 : ℝ) ^ (k + 1) * ‖y‖
    have hcoeff : ‖((B.w k : ℝ) : ℂ) * B.f k y‖ ≤ (1 / 4 : ℝ) ^ (k + 1) * ‖y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (B.w_pos k)]
      calc B.w k * ‖B.f k y‖ ≤ B.w k * (‖B.f k‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left ((B.f k).le_opNorm y) (B.w_pos k).le
        _ = (B.w k * ‖B.f k‖) * ‖y‖ := by ring
        _ = (1 / 4 : ℝ) ^ (k + 1) * ‖y‖ := by rw [B.w_mul_norm_f k]
    rcases eq_or_ne p ⊤ with rfl | hp
    · rw [← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      change ‖if (i : ℕ) = 2 * T.d k then ((B.w k : ℝ) : ℂ) * B.f k y else 0‖ ≤ _
      split_ifs
      · exact hcoeff
      · rw [norm_zero]; positivity
    · have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
      have hlt : 2 * T.d k < T.d (k + 1) := (T.two_mul_d_lt_d_iff k (k + 1)).2 (Nat.lt_succ_self k)
      rw [PiLp.norm_eq_sum hP]
      have hsum : ∑ i : Fin (T.d (k + 1)), ‖uk i‖ ^ p.toReal =
          ‖((B.w k : ℝ) : ℂ) * B.f k y‖ ^ p.toReal := by
        rw [Finset.sum_eq_single (⟨2 * T.d k, hlt⟩ : Fin (T.d (k + 1)))]
        · change ‖if (2 * T.d k : ℕ) = 2 * T.d k then _ else _‖ ^ p.toReal = _
          simp
        · intro i _ hi
          have hne : (i : ℕ) ≠ 2 * T.d k := fun h => hi (Fin.ext h)
          change ‖if (i : ℕ) = 2 * T.d k then _ else 0‖ ^ p.toReal = 0
          rw [ite_eq_right hne, norm_zero, Real.zero_rpow hP.ne']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, one_div, Real.rpow_rpow_inv (norm_nonneg _) hP.ne']
      exact hcoeff
  have hgeom : Summable fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1) * ‖y‖ :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_right _
  have hsumm : Summable fun k : ℕ => T.𝔈.ι (k + 1) (u k) :=
    Summable.of_norm_bounded hgeom hu_norm
  have hsum_eq : HasSum (fun k : ℕ => T.𝔈.ι (k + 1) (u k)) w := by
    have h1 := hsumm.hasSum
    suffices heq : ∑' k : ℕ, T.𝔈.ι (k + 1) (u k) = w by rwa [heq] at h1
    apply T.W.S.injective
    apply withLp_prod_ext
    · refine H.ext fun j => ?_
      let F : Z →L[ℂ] ℂ := H.coord (T.e.symm (Sum.inl j))
      have hF : HasSum (fun k => F (T.𝔈.ι (k + 1) (u k))) (F (∑' k, T.𝔈.ι (k + 1) (u k))) :=
        h1.map F.toLinearMap F.continuous
      have hzero : ∀ k, F (T.𝔈.ι (k + 1) (u k)) = 0 := fun k => by
        change H.coord (T.e.symm (Sum.inl j)) (T.𝔈.ι (k + 1) (u k)) = 0
        rw [T.coord_ι]
        split_ifs with hlt
        · change (if T.e.symm (Sum.inl j) = 2 * T.d k then _ else 0) = 0
          have hne : T.e.symm (Sum.inl j) ≠ 2 * T.d k := fun h => by
            have := congrArg T.e h
            rw [Equiv.apply_symm_apply, T.e_idxY k] at this
            exact Sum.inl_ne_inr this
          rw [ite_eq_right hne]
        · rfl
      have hF0 : F (∑' k, T.𝔈.ι (k + 1) (u k)) = 0 := by
        simp_rw [hzero] at hF
        exact hF.unique hasSum_zero
      rw [T.W.coord_S_fst, T.W.coord_S_fst]
      change F (∑' k, T.𝔈.ι (k + 1) (u k)) = _
      rw [hF0, hw_def, ← T.W.coord_S_fst, T.W.Ψ_apply, LinearIsometryEquiv.apply_symm_apply]
      change (0 : ℂ) = H.coord j (0 : Z)
      rw [map_zero]
    · refine H.ext fun k₀ => ?_
      let G : Z →L[ℂ] ℂ := H.coord (T.e.symm (Sum.inr k₀))
      have hG : HasSum (fun k => G (T.𝔈.ι (k + 1) (u k))) (G (∑' k, T.𝔈.ι (k + 1) (u k))) :=
        h1.map G.toLinearMap G.continuous
      have hval : ∀ k, G (T.𝔈.ι (k + 1) (u k)) =
          if k = k₀ then ((B.w k₀ : ℝ) : ℂ) * B.f k₀ y else 0 := fun k => by
        change H.coord (T.e.symm (Sum.inr k₀)) (T.𝔈.ι (k + 1) (u k)) = _
        rw [← T.W.coord_S_snd, T.coord_S_snd_ι]
        by_cases hk : k = k₀
        · subst hk
          have hlt : 2 * T.d k < T.d (k + 1) := (T.two_mul_d_lt_d_iff k (k + 1)).2 (Nat.lt_succ_self k)
          rw [dite_eq_left hlt, ite_eq_left rfl]
          change (if 2 * T.d k = 2 * T.d k then ((B.w k : ℝ) : ℂ) * B.f k y else 0) = _
          rw [ite_eq_left rfl]
        · rw [ite_eq_right hk]
          split_ifs with hlt
          · change (if 2 * T.d k₀ = 2 * T.d k then _ else 0) = 0
            have hne : 2 * T.d k₀ ≠ 2 * T.d k := fun h => hk (T.d_strictMono.injective (by omega)).symm
            rw [ite_eq_right hne]
          · rfl
      have hGval : G (∑' k, T.𝔈.ι (k + 1) (u k)) = ((B.w k₀ : ℝ) : ℂ) * B.f k₀ y := by
        simp_rw [hval] at hG
        rw [← hG.tsum_eq, tsum_eq_single k₀ fun k hk => ite_eq_right hk, ite_eq_left rfl]
      rw [T.W.coord_S_snd]
      change G (∑' k, T.𝔈.ι (k + 1) (u k)) = _
      rw [hGval, hw_def, T.W.Ψ_apply, LinearIsometryEquiv.apply_symm_apply]
      change _ = H.coord k₀ (evalYMap H B y)
      rw [coord_evalYMap]
  have hRm : T.R m w = 0 := by
    have hRsum := hsum_eq.map (T.R m).toLinearMap (T.R m).continuous
    have hR0 : ∀ k, T.R m (T.𝔈.ι (k + 1) (u k)) = 0 := fun k => by
      by_cases hkm : k < m
      · have huk : u k = (0 : (T.hK.tower p).E (k + 1)) :=
          (WithLp.equiv p (Fin (T.d (k + 1)) → ℂ)).injective (funext fun i => by
            change (if (i : ℕ) = 2 * T.d k then ((B.w k : ℝ) : ℂ) * B.f k y else 0) = 0
            rw [hy k hkm, mul_zero]; split_ifs <;> rfl)
        rw [huk, map_zero, map_zero]
      · refine T.R_m_kill_mid (not_lt.1 hkm) (u k) fun j hj => ?_
        change (if (j : ℕ) = 2 * T.d k then _ else 0) = 0
        rw [ite_eq_right (by omega)]
    change HasSum (fun k => T.R m (T.𝔈.ι (k + 1) (u k))) (T.R m w) at hRsum
    simp_rw [hR0] at hRsum
    exact hRsum.unique hasSum_zero
  have hRhat : T.Rhat_m m w = 0 := by
    apply T.W.J₁₂_injective
    rw [SandwichTower.Rhat_m, T.J₁₂_Rhat (T.hR_zero_mid m), hRm, map_zero]
  change T.W.Φ (T.Rhat_m m w) = 0
  rw [hRhat, map_zero]

private theorem lift_zero_snd (v : Z) : (T.W.lift 0 v).snd = 0 := by
  change (∑ k ∈ Finset.range 0,
    (lp.single 1 k ((((B.w k)⁻¹ : ℝ) : ℂ) * H.coord k (T.W.S v).snd) : SeqLp 1)) = 0
  exact Finset.sum_empty

/-- **Proposition 3.2(ii)**: the `Y`-component of `R_X m x` depends only on `π_m (Ψ x)` and
always lies in the `m`-dimensional subspace `Y_m = span {B.y k : k < m}`. -/
theorem R_X_snd_eq_of_π_eq (m : ℕ) {x₁ x₂ : WithLp p (Z × Y)}
    (hπ : T.π.π m (T.W.Ψ x₁) = T.π.π m (T.W.Ψ x₂)) :
    (T.R_X m x₁).snd = (T.R_X m x₂).snd := by
  have hsnd : ∀ x : WithLp p (Z × Y),
      (T.R_X m x).snd = sumYMap B (T.W.lift m (T.R m (T.𝔈.ι m (T.π.π m (T.W.Ψ x))))).snd := fun x => by
    change (T.W.Φ (T.Rhat_m m (T.W.Ψ x))).snd = _
    rw [T.W.Φ_apply]
    change sumYMap B (T.Rhat m (T.R m) (T.W.Ψ x)).snd = _
    rw [T.Rhat_apply]
    change sumYMap B ((T.W.lift m (T.R m (T.𝔈.ι m (T.π.π m (T.W.Ψ x))))).snd +
      (T.W.lift 0 (T.R m (T.W.Ψ x - T.𝔈.ι m (T.π.π m (T.W.Ψ x))))).snd) = _
    rw [T.lift_zero_snd, add_zero]
  rw [hsnd x₁, hsnd x₂, hπ]

theorem R_X_snd_mem_span (m : ℕ) (x : WithLp p (Z × Y)) :
    (T.R_X m x).snd ∈ Submodule.span ℂ (B.y '' { k : ℕ | k < m }) := by
  change (T.W.Φ (T.Rhat_m m (T.W.Ψ x))).snd ∈ _
  rw [T.W.Φ_apply]
  change sumYMap B (T.Rhat m (T.R m) (T.W.Ψ x)).snd ∈ _
  rw [T.Rhat_apply]
  set v := T.R m (T.𝔈.ι m (T.π.π m (T.W.Ψ x)))
  change sumYMap B ((T.W.lift m v).snd +
    (T.W.lift 0 (T.R m (T.W.Ψ x - T.𝔈.ι m (T.π.π m (T.W.Ψ x))))).snd) ∈ _
  rw [T.lift_zero_snd, add_zero]
  change sumYMap B (∑ k ∈ Finset.range m,
      (lp.single 1 k ((((B.w k)⁻¹ : ℝ) : ℂ) * H.coord k (T.W.S v).snd) : SeqLp 1)) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  have hkm : k < m := Finset.mem_range.1 hk
  have hsingle : sumYMap B
      (lp.single 1 k ((((B.w k)⁻¹ : ℝ) : ℂ) * H.coord k (T.W.S v).snd) : SeqLp 1) =
      ((((B.w k)⁻¹ : ℝ) : ℂ) * H.coord k (T.W.S v).snd) • B.y k := by
    rw [sumYMap_apply]
    rw [tsum_eq_single k fun j hjk => by
      simp [hjk]]
    simp
  rw [hsingle]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hkm, rfl⟩)

end SandwichTower

/-! ### Proposition 6.1: Sharpness of the complemented `ℓ^p` / `c₀` boundary -/

/-- **Proposition 6.1 (Sharpness of the complemented `ℓ^p`/`c₀` boundary)**: if a bounded linear
sandwich `W₁ →[Φ] X →[Ψ] W₂` maps a subspace `Z₀ ⊆ W₁` onto a complemented subspace `Z₂ ⊆ W₂`
(with bounded projection `P₂ : W₂ →L[ℂ] W₂` onto `Z₂`) and satisfies the lower bound
`‖u‖ ≤ C ‖Ψ (Φ u)‖` on `Z₀`, then `Φ(Z₀)` is a complemented subspace of `X` isomorphic to `Z₂`. -/
theorem sandwich_complemented_of_lower_bound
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
  let L : Z₀ →ₗ[ℂ] Z₂ :=
    { toFun := fun u => ⟨Ψ (Φ u.1), hmap u.1 u.2⟩
      map_add' := fun u v => Subtype.ext (by simp)
      map_smul' := fun c u => Subtype.ext (by simp) }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : Ψ (Φ u.1) = 0 := congrArg Subtype.val hu
    have hnorm : ‖u.1‖ ≤ 0 := by simpa [h0] using hlow u.1 u.2
    exact Subtype.ext (norm_le_zero_iff.1 hnorm)
  have hL_surj : Function.Surjective L := fun ⟨z, hz⟩ => by
    obtain ⟨u, hu, heq⟩ := hsurj z hz
    exact ⟨⟨u, hu⟩, Subtype.ext heq⟩
  let eLin : Z₀ ≃ₗ[ℂ] Z₂ := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
  have hS_inv : ∀ z : Z₂, Ψ (Φ (eLin.symm z).1) = z.1 := fun z =>
    congrArg Subtype.val (eLin.apply_symm_apply z)
  have hS_left : ∀ u : Z₀, eLin.symm ⟨Ψ (Φ u.1), hmap u.1 u.2⟩ = u := fun u =>
    eLin.symm_apply_apply u
  let S : Z₂ →L[ℂ] Z₀ :=
    LinearMap.mkContinuous eLin.symm.toLinearMap C fun z => by
      change ‖(eLin.symm z).1‖ ≤ C * ‖z.1‖
      have h := hlow (eLin.symm z).1 (eLin.symm z).2
      rwa [hS_inv z] at h
  let P₂' : W₂ →L[ℂ] Z₂ := P₂.codRestrict Z₂ hP₂_mem
  let P : X →L[ℂ] X := Φ.comp (Z₀.subtypeL.comp (S.comp (P₂'.comp Ψ)))
  have hP_Φ : ∀ u : Z₀, P (Φ u.1) = Φ u.1 := fun u => by
    change Φ (S ⟨P₂ (Ψ (Φ u.1)), hP₂_mem _⟩).1 = Φ u.1
    have hPeq : (⟨P₂ (Ψ (Φ u.1)), hP₂_mem _⟩ : Z₂) = ⟨Ψ (Φ u.1), hmap u.1 u.2⟩ :=
      Subtype.ext (hP₂_fix _ (hmap u.1 u.2))
    rw [hPeq]
    exact congrArg (fun v : Z₀ => Φ v.1) (hS_left u)
  have hP_mem : ∀ x : X, P x ∈ Z₀.map (Φ : W₁ →ₗ[ℂ] X) := fun x =>
    ⟨(S (P₂' (Ψ x))).1, (S (P₂' (Ψ x))).2, rfl⟩
  have hPP : P.comp P = P := by
    ext x
    change P (Φ (S (P₂' (Ψ x))).1) = Φ (S (P₂' (Ψ x))).1
    exact hP_Φ (S (P₂' (Ψ x)))
  have hrange : LinearMap.range (P : X →ₗ[ℂ] X) = Z₀.map (Φ : W₁ →ₗ[ℂ] X) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩; exact hP_mem a
    · rintro ⟨u, hu, rfl⟩; exact ⟨Φ u, hP_Φ ⟨u, hu⟩⟩
  let toRan : Z₂ →L[ℂ] LinearMap.range (P : X →ₗ[ℂ] X) :=
    (Φ.comp (Z₀.subtypeL.comp S)).codRestrict (LinearMap.range (P : X →ₗ[ℂ] X)) fun z => by
      rw [hrange]; exact ⟨(S z).1, (S z).2, rfl⟩
  let invRan : LinearMap.range (P : X →ₗ[ℂ] X) →L[ℂ] Z₂ :=
    P₂'.comp (Ψ.comp (LinearMap.range (P : X →ₗ[ℂ] X)).subtypeL)
  let eqv : Z₂ ≃L[ℂ] LinearMap.range (P : X →ₗ[ℂ] X) :=
    { toLinearEquiv :=
        { toFun := toRan
          invFun := invRan
          map_add' := toRan.map_add'
          map_smul' := toRan.map_smul'
          left_inv := fun z => Subtype.ext (by
            change P₂ (Ψ (Φ (eLin.symm z).1)) = z.1
            rw [hS_inv z, hP₂_fix z.1 z.2])
          right_inv := fun ⟨x, hx⟩ => Subtype.ext (by
            rw [hrange] at hx
            obtain ⟨u, hu, rfl⟩ := hx
            exact hP_Φ ⟨u, hu⟩) }
      continuous_toFun := toRan.continuous
      continuous_invFun := invRan.continuous }
  exact ⟨P, hPP, hrange, ⟨eqv⟩⟩

end Paper2
