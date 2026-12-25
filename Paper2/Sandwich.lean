module

public import Paper2.TightenedSeqSpace
public import Paper2.Markushevich

/-!
# Basis-Free Sandwich, `Z`-Range Invariance, and Operator Convergence

Given a sequence-space host `SeqHost p Z` (`Z = SeqLp p` for `1 ≤ p < ∞` or `Z = C0` for
`p = ∞`) and a Markushevich basis `B : MarkushevichBasis Y` of an infinite-dimensional
separable complex Banach space `Y`, we construct:

1. The sandwich `W₁ = WithLp p (Z × SeqLp 1) → X = WithLp p (Z × Y) → W₂ = Z` via contractions
   `Φ : W₁ →L[ℂ] X` and `Ψ : X →L[ℂ] Z` with `J₁₂ = Ψ ∘ Φ` injective.
2. The coordinate placement `idxY m = 2 * d m` of the `Y`-coordinates inside `Z`, ensuring every
   difference slot and every power-block slot lands purely inside `Z ⊕ {0}`.
3. Lemma 3.1 (`Z`-range invariance on `ker π_m`) and the explicit bounded lift
   `Rhat m R : Z →L[ℂ] W₁` satisfying `J₁₂ ∘ Rhat = R`.
4. Proposition 3.4: operator-norm convergence `Rhat_m → Qhat` in `B(Z, W₁)`, algebraic
   intertwining `P(R_{m,X}) = Φ ∘ Rhat(P(R_m)) ∘ Ψ` for `P(0) = 0`, and quasinilpotence
   `σ(Q_X) = {0}` via Jacobson's lemma.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace Paper2

open TransitiveOperators

/-! ### Elementary `WithLp p (α × β)` helpers -/

theorem withLp_prod_ext {p : ℝ≥0∞} {α β : Type*} {x y : WithLp p (α × β)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  (WithLp.equiv p (α × β)).injective (Prod.ext h1 h2)

theorem withLp_prod_sum {p : ℝ≥0∞} {α β ι : Type*}
    [NormedAddCommGroup α] [NormedSpace ℂ α] [NormedAddCommGroup β] [NormedSpace ℂ β]
    (s : Finset ι) (f : ι → α) (g : ι → β) :
    WithLp.toLp p (∑ i ∈ s, f i, ∑ i ∈ s, g i) = ∑ i ∈ s, WithLp.toLp p (f i, g i) := by
  have h := map_sum (WithLp.linearEquiv p ℂ (α × β)).symm (fun i => (f i, g i)) s
  have hpair : ∑ i ∈ s, (f i, g i) = (∑ i ∈ s, f i, ∑ i ∈ s, g i) :=
    Prod.ext Prod.fst_sum Prod.snd_sum
  rw [hpair] at h
  exact h

section ProdLpHelpers

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β : Type*}
  [NormedAddCommGroup α] [NormedAddCommGroup β]

theorem norm_toLp_prod_fst_le (x : WithLp p (α × β)) : ‖x.fst‖ ≤ ‖x‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [WithLp.prod_norm_eq_sup]; exact le_max_left _ _
  · have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [WithLp.prod_norm_eq_add hP]
    calc ‖x.fst‖ = (‖x.fst‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hP.ne']
      _ ≤ (‖x.fst‖ ^ p.toReal + ‖x.snd‖ ^ p.toReal) ^ (1 / p.toReal) := by
          exact Real.rpow_le_rpow (by positivity)
            (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem norm_toLp_prod_snd_le (x : WithLp p (α × β)) : ‖x.snd‖ ≤ ‖x‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [WithLp.prod_norm_eq_sup]; exact le_max_right _ _
  · have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [WithLp.prod_norm_eq_add hP]
    calc ‖x.snd‖ = (‖x.snd‖ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hP.ne']
      _ ≤ (‖x.fst‖ ^ p.toReal + ‖x.snd‖ ^ p.toReal) ^ (1 / p.toReal) := by
          exact Real.rpow_le_rpow (by positivity)
            (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem norm_toLp_prod_zero_snd (a : α) : ‖(WithLp.toLp p (a, (0 : β)))‖ = ‖a‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [WithLp.prod_norm_eq_sup]; change ‖a‖ ⊔ ‖(0 : β)‖ = ‖a‖; simp
  · have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [WithLp.prod_norm_eq_add hP]
    change (‖a‖ ^ p.toReal + ‖(0 : β)‖ ^ p.toReal) ^ (1 / p.toReal) = ‖a‖
    rw [norm_zero, Real.zero_rpow hP.ne', add_zero, one_div,
      Real.rpow_rpow_inv (norm_nonneg _) hP.ne']

theorem norm_toLp_prod_zero_fst (b : β) : ‖(WithLp.toLp p ((0 : α), b))‖ = ‖b‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [WithLp.prod_norm_eq_sup]; change ‖(0 : α)‖ ⊔ ‖b‖ = ‖b‖; simp
  · have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [WithLp.prod_norm_eq_add hP]
    change (‖(0 : α)‖ ^ p.toReal + ‖b‖ ^ p.toReal) ^ (1 / p.toReal) = ‖b‖
    rw [norm_zero, Real.zero_rpow hP.ne', zero_add, one_div,
      Real.rpow_rpow_inv (norm_nonneg _) hP.ne']

theorem norm_toLp_prod_le_add (a : α) (b : β) : ‖WithLp.toLp p (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have h : WithLp.toLp p (a, b) = WithLp.toLp p (a, (0 : β)) + WithLp.toLp p ((0 : α), b) :=
    withLp_prod_ext (by change a = a + 0; simp) (by change b = 0 + b; simp)
  rw [h]
  exact (norm_add_le _ _).trans (by rw [norm_toLp_prod_zero_snd, norm_toLp_prod_zero_fst])

theorem norm_toLp_prod_mono {α' β' : Type*}
    [NormedAddCommGroup α'] [NormedAddCommGroup β']
    {a : α} {b : β} {a' : α'} {b' : β'} (ha : ‖a‖ ≤ ‖a'‖) (hb : ‖b‖ ≤ ‖b'‖) :
    ‖WithLp.toLp p (a, b)‖ ≤ ‖WithLp.toLp p (a', b')‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [WithLp.prod_norm_eq_sup, WithLp.prod_norm_eq_sup]
    exact max_le_max ha hb
  · have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    rw [WithLp.prod_norm_eq_add hP, WithLp.prod_norm_eq_add hP]
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add (Real.rpow_le_rpow (norm_nonneg _) ha hP.le)
        (Real.rpow_le_rpow (norm_nonneg _) hb hP.le)) (by positivity)

end ProdLpHelpers

/-! ### Uniform sequence-space host interface (`SeqLp p` and `C0`) -/

/-- A Banach sequence space `Z` hosting an `ℓ^p` (`1 ≤ p < ∞`) or `c₀` (`p = ⊤`) tower with
coordinate functionals, isometric splitting along any bijection `ℕ ≃ ℕ ⊕ ℕ`, and geometric-decay
sequence construction. -/
structure SeqHost (p : ℝ≥0∞) [Fact (1 ≤ p)] (Z : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z] where
  coord : ℕ → StrongDual ℂ Z
  norm_coord_le : ∀ k z, ‖coord k z‖ ≤ ‖z‖
  ext : ∀ {z₁ z₂ : Z}, (∀ k, coord k z₁ = coord k z₂) → z₁ = z₂
  /-- Standard unit vector `e_k` in `Z`. -/
  single : ℕ → Z
  coord_single : ∀ k j, coord j (single k) = if j = k then 1 else 0
  /-- Dense span of finitely supported vectors. -/
  dense_span_single : Dense (Submodule.span ℂ (Set.range single) : Set Z)
  /-- Dense isometric embedding of any `InitCoords` tower with explicit coordinate formula. -/
  embed : ∀ {E : ℕ → Type*} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace ℂ (E m)]
    {J : ∀ m, E m →ₗᵢ[ℂ] E (m + 1)} (c : InitCoords p J),
    { 𝔈 : TowerEmbedding J Z //
      ∀ m (x : E m) (k : ℕ),
        coord k (𝔈.ι m x) = if hk : k < c.d m then c.e m x ⟨k, hk⟩ else 0 }
  /-- Isometric splitting along any bijection `e : ℕ ≃ ℕ ⊕ ℕ`. -/
  split : ∀ (e : ℕ ≃ ℕ ⊕ ℕ),
    { S : Z ≃ₗᵢ[ℂ] WithLp p (Z × Z) //
      (∀ z j, coord j (S z).fst = coord (e.symm (Sum.inl j)) z) ∧
      (∀ z k, coord k (S z).snd = coord (e.symm (Sum.inr k)) z) }
  /-- Constructing a vector in `Z` from any `4^{-(k+1)}`-bounded sequence. -/
  ofGeom : ∀ (a : ℕ → ℂ) (C : ℝ), 0 ≤ C → (∀ k, ‖a k‖ ≤ (1 / 4 : ℝ) ^ (k + 1) * C) →
    { z : Z // (∀ k, coord k z = a k) ∧ ‖z‖ ≤ C }

/-! #### Instance 1: `SeqLp p` for `1 ≤ p < ∞` -/

def finSeq' {n : ℕ} (y : Fin n → ℂ) (k : ℕ) : ℂ :=
  if h : k < n then y ⟨k, h⟩ else 0

theorem memℓp_finSeq' (p : ℝ≥0∞) {n : ℕ} (y : Fin n → ℂ) : Memℓp (finSeq' y) p :=
  (memℓp_zero ((Set.finite_lt_nat n).subset fun k hk => by
    by_contra h
    exact hk (dite_eq_right h))).of_exponent_ge zero_le

def seqHost_seqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) : SeqHost p (SeqLp p) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hP1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
    simpa using this
  let coord : ℕ → StrongDual ℂ (SeqLp p) := fun k =>
    LinearMap.mkContinuous
      { toFun := fun f => (f : ℕ → ℂ) k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 fun f => by rw [one_mul]; exact lp.norm_apply_le_norm hp0 f k
  refine
    { coord := coord
      norm_coord_le := fun k f => lp.norm_apply_le_norm hp0 f k
      ext := fun h => lp.ext (funext h)
      single := fun k => (lp.single p k (1 : ℂ) : SeqLp p)
      coord_single := fun k j => by
        show ((lp.single p k (1 : ℂ) : SeqLp p) : ℕ → ℂ) j = _
        rw [lp.coeFn_single, Pi.single_apply]
      dense_span_single := by
        intro f
        refine mem_closure_of_tendsto (lp.hasSum_single hp f).tendsto_sum_nat
          (Eventually.of_forall fun n => ?_)
        refine Submodule.sum_mem _ fun k _ => ?_
        have h : (lp.single p k (f k) : SeqLp p) = f k • (lp.single p k (1 : ℂ) : SeqLp p) := by
          refine lp.ext (funext fun j => ?_)
          simp [lp.coeFn_single, Pi.single_apply]
        rw [h]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      embed := fun {E} _ _ {J} c => ?_
      split := fun e => ?_
      ofGeom := fun a C hC ha => ?_ }
  · -- `embed`
    let toLpFin (n : ℕ) : FinLp p (Fin n) →ₗᵢ[ℂ] SeqLp p :=
      { toFun := fun y => ⟨finSeq' (WithLp.ofLp y), memℓp_finSeq' p _⟩
        map_add' := fun y₁ y₂ => lp.ext (funext fun k => by
          change finSeq' (WithLp.ofLp (y₁ + y₂)) k =
            finSeq' (WithLp.ofLp y₁) k + finSeq' (WithLp.ofLp y₂) k
          unfold finSeq'; split_ifs <;> simp)
        map_smul' := fun r y => lp.ext (funext fun k => by
          change finSeq' (WithLp.ofLp (r • y)) k = r * finSeq' (WithLp.ofLp y) k
          unfold finSeq'; split_ifs <;> simp)
        norm_map' := fun y => by
          rw [lp.norm_eq_tsum_rpow hP, PiLp.norm_eq_sum hP]
          congr 1
          rw [tsum_eq_sum (s := Finset.range n) fun k hk => ?_, Finset.sum_range]
          · refine Finset.sum_congr rfl fun i _ => ?_
            change ‖finSeq' (WithLp.ofLp y) i‖ ^ p.toReal = _
            rw [finSeq', dite_eq_left i.2]
          · change ‖finSeq' (WithLp.ofLp y) k‖ ^ p.toReal = 0
            rw [finSeq', dite_eq_right (Finset.mem_range.not.1 hk), norm_zero, Real.zero_rpow hP.ne'] }
    refine ⟨{
      ι := fun m => (toLpFin (c.d m)).comp (c.e m).toLinearIsometry
      ι_J := fun m x => lp.ext (funext fun k => by
        change finSeq' (WithLp.ofLp (c.e (m + 1) (J m x))) k = finSeq' (WithLp.ofLp (c.e m x)) k
        rw [c.e_J]
        unfold finSeq'
        by_cases hk : k < c.d m
        · rw [dite_eq_left (lt_of_lt_of_le hk (c.d_le m)), dite_eq_left hk]
          change (zeroExt p (b := c.d (m + 1)) (c.e m x)) ⟨k, _⟩ = _
          rw [SeqCoord.zeroExt_apply_dite, dite_eq_left hk]
        · rw [dite_eq_right hk]
          split_ifs with hk'
          · change (zeroExt p (b := c.d (m + 1)) (c.e m x)) ⟨k, hk'⟩ = 0
            rw [SeqCoord.zeroExt_apply_dite, dite_eq_right hk]
          · rfl)
      dense := fun f => by
        refine mem_closure_of_tendsto (lp.hasSum_single hp f).tendsto_sum_nat
          (Eventually.of_forall fun n => ?_)
        obtain ⟨m, hm⟩ := (c.d_tendsto.eventually_ge_atTop n).exists
        refine Set.mem_iUnion.2 ⟨m, (c.e m).symm
          (WithLp.toLp p fun k : Fin (c.d m) => if (k : ℕ) < n then f k else 0), lp.ext ?_⟩
        funext k
        change finSeq' (WithLp.ofLp (c.e m ((c.e m).symm _))) k = _
        rw [LinearIsometryEquiv.apply_symm_apply, lp.coeFn_sum, Finset.sum_apply]
        simp only [lp.coeFn_single, Finset.sum_pi_single, Finset.mem_range, finSeq']
        split_ifs with h1 h2 h2 <;> first | rfl | omega }, fun m x k => by
          show finSeq' (WithLp.ofLp (c.e m x)) k = _
          rfl⟩
  · -- `split`: isometric reindexing `ℕ ≃ ℕ ⊕ ℕ`
    have hmemL : ∀ w : SeqLp p, Memℓp (fun j => (w : ℕ → ℂ) (e.symm (Sum.inl j))) p := fun w => by
      refine memℓp_gen ?_
      have hs : Summable fun n : ℕ => ‖(w : ℕ → ℂ) n‖ ^ p.toReal :=
        (memℓp_gen_iff hP).1 w.2
      exact hs.comp_injective (e.symm.injective.comp Sum.inl_injective)
    have hmemR : ∀ w : SeqLp p, Memℓp (fun k => (w : ℕ → ℂ) (e.symm (Sum.inr k))) p := fun w => by
      refine memℓp_gen ?_
      have hs : Summable fun n : ℕ => ‖(w : ℕ → ℂ) n‖ ^ p.toReal :=
        (memℓp_gen_iff hP).1 w.2
      exact hs.comp_injective (e.symm.injective.comp Sum.inr_injective)
    have hmemInv : ∀ u v : SeqLp p, Memℓp (fun n => Sum.elim (u : ℕ → ℂ) (v : ℕ → ℂ) (e n)) p :=
      fun u v => by
        refine memℓp_gen ?_
        have h1 : Summable fun j => ‖(u : ℕ → ℂ) j‖ ^ p.toReal := (memℓp_gen_iff hP).1 u.2
        have h2 : Summable fun k => ‖(v : ℕ → ℂ) k‖ ^ p.toReal := (memℓp_gen_iff hP).1 v.2
        have hsum : Summable (fun s : ℕ ⊕ ℕ => ‖Sum.elim (u : ℕ → ℂ) (v : ℕ → ℂ) s‖ ^ p.toReal) :=
          Summable.sum _ h1 h2
        exact hsum.comp_injective e.injective
    let toF (w : SeqLp p) : WithLp p (SeqLp p × SeqLp p) :=
      WithLp.toLp p (⟨fun j => (w : ℕ → ℂ) (e.symm (Sum.inl j)), hmemL w⟩,
        ⟨fun k => (w : ℕ → ℂ) (e.symm (Sum.inr k)), hmemR w⟩)
    let invF (q : WithLp p (SeqLp p × SeqLp p)) : SeqLp p :=
      ⟨fun n => Sum.elim (q.fst : ℕ → ℂ) (q.snd : ℕ → ℂ) (e n), hmemInv q.fst q.snd⟩
    let Slin : SeqLp p ≃ₗ[ℂ] WithLp p (SeqLp p × SeqLp p) :=
      { toFun := toF
        invFun := invF
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun w => lp.ext (funext fun n => by
          change Sum.elim ((toF w).fst : ℕ → ℂ) ((toF w).snd : ℕ → ℂ) (e n) = (w : ℕ → ℂ) n
          cases h : e n with
          | inl j =>
            simp only [Sum.elim_inl]
            change (w : ℕ → ℂ) (e.symm (Sum.inl j)) = (w : ℕ → ℂ) n
            rw [← h, e.symm_apply_apply]
          | inr k =>
            simp only [Sum.elim_inr]
            change (w : ℕ → ℂ) (e.symm (Sum.inr k)) = (w : ℕ → ℂ) n
            rw [← h, e.symm_apply_apply])
        right_inv := fun q => by
          apply withLp_prod_ext
          · refine lp.ext (funext fun j => ?_)
            change Sum.elim (q.fst : ℕ → ℂ) (q.snd : ℕ → ℂ) (e (e.symm (Sum.inl j))) = _
            rw [e.apply_symm_apply]; rfl
          · refine lp.ext (funext fun k => ?_)
            change Sum.elim (q.fst : ℕ → ℂ) (q.snd : ℕ → ℂ) (e (e.symm (Sum.inr k))) = _
            rw [e.apply_symm_apply]; rfl }
    let S : SeqLp p ≃ₗᵢ[ℂ] WithLp p (SeqLp p × SeqLp p) :=
      { toLinearEquiv := Slin
        norm_map' := fun w => by
          have hL : ‖(toF w).fst‖ ^ p.toReal =
              ∑' j : ℕ, ‖(w : ℕ → ℂ) (e.symm (Sum.inl j))‖ ^ p.toReal :=
            lp.norm_rpow_eq_tsum hP (toF w).fst
          have hR : ‖(toF w).snd‖ ^ p.toReal =
              ∑' k : ℕ, ‖(w : ℕ → ℂ) (e.symm (Sum.inr k))‖ ^ p.toReal :=
            lp.norm_rpow_eq_tsum hP (toF w).snd
          have h1 : Summable fun j => ‖(w : ℕ → ℂ) (e.symm (Sum.inl j))‖ ^ p.toReal :=
            (memℓp_gen_iff hP).1 (hmemL w)
          have h2 : Summable fun k => ‖(w : ℕ → ℂ) (e.symm (Sum.inr k))‖ ^ p.toReal :=
            (memℓp_gen_iff hP).1 (hmemR w)
          have hsum : ‖(toF w).fst‖ ^ p.toReal + ‖(toF w).snd‖ ^ p.toReal =
              ∑' n : ℕ, ‖(w : ℕ → ℂ) n‖ ^ p.toReal := by
            rw [hL, hR, ← Equiv.tsum_eq e.symm (fun n => ‖(w : ℕ → ℂ) n‖ ^ p.toReal)]
            exact (Summable.tsum_sum (f := fun s : ℕ ⊕ ℕ => ‖(w : ℕ → ℂ) (e.symm s)‖ ^ p.toReal)
              h1 h2).symm
          change ‖toF w‖ = ‖w‖
          rw [WithLp.prod_norm_eq_add hP, hsum, lp.norm_eq_tsum_rpow hP] }
    exact ⟨S, fun _ _ => rfl, fun _ _ => rfl⟩
  · -- `ofGeom`
    have hgeom : Summable fun k : ℕ => ((1 / 4 : ℝ) ^ (k + 1)) := by
      have := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      exact (summable_nat_add_iff 1).2 this
    have hgeom_le : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) ≤ 1 := by
      have h1 : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1)) = (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
        simp_rw [pow_succ', tsum_mul_left]
      rw [h1, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hbound : ∀ k, ‖a k‖ ^ p.toReal ≤ (1 / 4 : ℝ) ^ (k + 1) * C ^ p.toReal := fun k => by
      calc ‖a k‖ ^ p.toReal
          ≤ ((1 / 4 : ℝ) ^ (k + 1) * C) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) (ha k) hP.le
        _ = ((1 / 4 : ℝ) ^ (k + 1)) ^ p.toReal * C ^ p.toReal :=
            Real.mul_rpow (by positivity) hC
        _ ≤ (1 / 4 : ℝ) ^ (k + 1) * C ^ p.toReal := by
            gcongr
            exact Real.rpow_le_self_of_le_one (by positivity)
              (pow_le_one₀ (by norm_num) (by norm_num)) hP1
    have hs : Summable fun k => ‖a k‖ ^ p.toReal :=
      Summable.of_nonneg_of_le (fun k => by positivity) hbound (hgeom.mul_right _)
    let z : SeqLp p := ⟨a, memℓp_gen hs⟩
    refine ⟨z, fun _ => rfl, ?_⟩
    rw [lp.norm_eq_tsum_rpow hP]
    have hsum_le : ∑' k, ‖a k‖ ^ p.toReal ≤ C ^ p.toReal := by
      calc ∑' k, ‖a k‖ ^ p.toReal
          ≤ ∑' k, (1 / 4 : ℝ) ^ (k + 1) * C ^ p.toReal :=
            hs.tsum_le_tsum hbound (hgeom.mul_right _)
        _ = (∑' k, (1 / 4 : ℝ) ^ (k + 1)) * C ^ p.toReal := tsum_mul_right
        _ ≤ 1 * C ^ p.toReal := mul_le_mul_of_nonneg_right hgeom_le (by positivity)
        _ = C ^ p.toReal := one_mul _
    calc (∑' k, ‖a k‖ ^ p.toReal) ^ (1 / p.toReal)
        ≤ (C ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) hsum_le (by positivity)
      _ = C := by rw [one_div, Real.rpow_rpow_inv hC hP.ne']

/-! #### Instance 2: `C0` for `p = ⊤` -/

theorem tendsto_cocompact_nat_iff {f : ℕ → ℂ} :
    Tendsto f (Filter.cocompact ℕ) (𝓝 0) ↔ Tendsto f atTop (𝓝 0) := by
  rw [Filter.cocompact_eq_cofinite ℕ, Nat.cofinite_eq_atTop]

def seqHost_c0 : SeqHost ⊤ C0 := by
  let coord : ℕ → StrongDual ℂ C0 := fun k =>
    LinearMap.mkContinuous
      { toFun := fun f => f k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 fun f => by
        rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF k
  let singleC0 (k : ℕ) : C0 :=
    ⟨⟨fun j => if j = k then (1 : ℂ) else 0, continuous_of_discreteTopology⟩,
      tendsto_cocompact_nat_iff.2 <| tendsto_const_nhds.congr'
        (eventually_atTop.2 ⟨k + 1, fun j hj => (ite_eq_right (by omega)).symm⟩)⟩
  refine
    { coord := coord
      norm_coord_le := fun k f => by
        rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF k
      ext := fun h => ZeroAtInftyContinuousMap.ext h
      single := singleC0
      coord_single := fun _ _ => rfl
      dense_span_single := by
        rw [Metric.dense_iff]
        intro f ε hε
        obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1
          (tendsto_cocompact_nat_iff.1 (ZeroAtInftyContinuousMap.zero_at_infty' f))
          (ε / 2) (half_pos hε)
        let g : C0 := ∑ k ∈ Finset.range n, f k • singleC0 k
        have hg_mem : g ∈ (Submodule.span ℂ (Set.range singleC0) : Set C0) :=
          Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
        have hsum_eval : ∀ (m : ℕ) (j : ℕ),
            (∑ k ∈ Finset.range m, f k • singleC0 k) j =
              ∑ k ∈ Finset.range m, (f k • singleC0 k) j := fun m j => by
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl
        have hg_app : ∀ j, g j = if j < n then f j else 0 := fun j => by
          rw [show g j = (∑ k ∈ Finset.range n, f k • singleC0 k) j from rfl, hsum_eval n j]
          by_cases hj : j < n
          · rw [ite_eq_left hj, Finset.sum_eq_single j]
            · simp [singleC0]
            · intro k _ hkj; simp [singleC0, hkj.symm]
            · intro hjn; exact absurd (Finset.mem_range.2 hj) hjn
          · rw [ite_eq_right hj]
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkn : k < n := Finset.mem_range.1 hk
            have hjk : j ≠ k := by omega
            simp [singleC0, hjk]
        refine ⟨g, ?_, hg_mem⟩
        rw [Metric.mem_ball, dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun j => ?_)
          (half_lt_self hε)
        rw [ZeroAtInftyContinuousMap.toBCF_apply, sub_apply, hg_app]
        split_ifs with hjn
        · simp [(half_pos hε).le]
        · have := hn j (not_lt.1 hjn)
          rw [dist_zero_right] at this
          rw [zero_sub, norm_neg]
          exact this.le
      embed := fun {E} _ _ {J} c => ?_
      split := fun e => ?_
      ofGeom := fun a C hC ha => ?_ }
  · -- `embed`
    let toC0FinFun (n : ℕ) (y : FinLp ⊤ (Fin n)) : C0 :=
      ⟨⟨finSeq' (WithLp.ofLp y), continuous_of_discreteTopology⟩,
        tendsto_cocompact_nat_iff.2 <| tendsto_const_nhds.congr'
          (eventually_atTop.2 ⟨n, fun k hk => by
            show (0 : ℂ) = finSeq' (WithLp.ofLp y) k
            rw [finSeq', dite_eq_right (not_lt.2 hk)]⟩)⟩
    let toC0FinLin (n : ℕ) : FinLp ⊤ (Fin n) →ₗ[ℂ] C0 :=
      { toFun := toC0FinFun n
        map_add' := fun y₁ y₂ => ZeroAtInftyContinuousMap.ext fun k => by
          change finSeq' (WithLp.ofLp (y₁ + y₂)) k =
            finSeq' (WithLp.ofLp y₁) k + finSeq' (WithLp.ofLp y₂) k
          unfold finSeq'; split_ifs <;> simp
        map_smul' := fun r y => ZeroAtInftyContinuousMap.ext fun k => by
          change finSeq' (WithLp.ofLp (r • y)) k = r * finSeq' (WithLp.ofLp y) k
          unfold finSeq'; split_ifs <;> simp }
    let toC0Fin (n : ℕ) : FinLp ⊤ (Fin n) →ₗᵢ[ℂ] C0 :=
      { toLinearMap := toC0FinLin n
        norm_map' := fun y => by
          change ‖toC0FinFun n y‖ = ‖y‖
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ← PiLp.norm_ofLp]
          refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun k => ?_)
            ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
          · change ‖finSeq' (WithLp.ofLp y) k‖ ≤ ‖WithLp.ofLp y‖
            unfold finSeq'; split_ifs with hk
            · exact norm_le_pi_norm (WithLp.ofLp y) ⟨k, hk⟩
            · simp
          · have h := BoundedContinuousFunction.norm_coe_le_norm (toC0FinFun n y).toBCF i
            change ‖finSeq' (WithLp.ofLp y) (i : ℕ)‖ ≤ ‖(toC0FinFun n y).toBCF‖ at h
            rwa [finSeq', dite_eq_left i.2] at h }
    refine ⟨{
      ι := fun m => (toC0Fin (c.d m)).comp (c.e m).toLinearIsometry
      ι_J := fun m x => ZeroAtInftyContinuousMap.ext fun k => by
        change finSeq' (WithLp.ofLp (c.e (m + 1) (J m x))) k = finSeq' (WithLp.ofLp (c.e m x)) k
        rw [c.e_J]
        unfold finSeq'
        by_cases hk : k < c.d m
        · rw [dite_eq_left (lt_of_lt_of_le hk (c.d_le m)), dite_eq_left hk]
          change (zeroExt ⊤ (b := c.d (m + 1)) (c.e m x)) ⟨k, _⟩ = _
          rw [SeqCoord.zeroExt_apply_dite, dite_eq_left hk]
        · rw [dite_eq_right hk]
          split_ifs with hk'
          · change (zeroExt ⊤ (b := c.d (m + 1)) (c.e m x)) ⟨k, hk'⟩ = 0
            rw [SeqCoord.zeroExt_apply_dite, dite_eq_right hk]
          · rfl
      dense := Metric.dense_iff.2 fun f ε hε => by
        obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1
          (tendsto_cocompact_nat_iff.1 (ZeroAtInftyContinuousMap.zero_at_infty' f))
          (ε / 2) (half_pos hε)
        obtain ⟨m, hm⟩ := (c.d_tendsto.eventually_ge_atTop n).exists
        set x : FinLp ⊤ (Fin (c.d m)) :=
          WithLp.toLp ⊤ fun k => if (k : ℕ) < n then f k else 0 with hx
        have hxk : ∀ k, finSeq' (WithLp.ofLp x) k = if k < n then f k else 0 := fun k => by
          simp only [finSeq', hx]; split_ifs with h1 h2 h2 <;> first | rfl | omega
        refine ⟨toC0Fin (c.d m) x, ?_, Set.mem_iUnion.2 ⟨m, (c.e m).symm x, ?_⟩⟩
        · rw [Metric.mem_ball, dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun k => ?_)
            (half_lt_self hε)
          rw [ZeroAtInftyContinuousMap.toBCF_apply, sub_apply]
          change ‖finSeq' (WithLp.ofLp x) k - f k‖ ≤ _
          rw [hxk]
          split_ifs with hkn
          · simp [(half_pos hε).le]
          · have := hn k (not_lt.1 hkn)
            rw [dist_zero_right] at this
            rw [zero_sub, norm_neg]
            exact this.le
        · change toC0Fin (c.d m) (c.e m ((c.e m).symm x)) = toC0Fin (c.d m) x
          rw [LinearIsometryEquiv.apply_symm_apply] }, fun m x k => by
            show finSeq' (WithLp.ofLp (c.e m x)) k = _
            rfl⟩
  · -- `split` for `C0`
    have hcomp_inj : ∀ (f : C0) (g : ℕ → ℕ), Function.Injective g →
        Tendsto (fun n => f (g n)) (Filter.cocompact ℕ) (𝓝 0) := fun f g hg => by
      rw [Filter.cocompact_eq_cofinite ℕ]
      have hf : Tendsto f Filter.cofinite (𝓝 0) := by
        have h := ZeroAtInftyContinuousMap.zero_at_infty' f
        rwa [Filter.cocompact_eq_cofinite ℕ] at h
      exact hf.comp hg.tendsto_cofinite
    have hinv_tendsto : ∀ (u v : C0),
        Tendsto (fun n => Sum.elim (fun j => u j) (fun k => v k) (e n))
          (Filter.cocompact ℕ) (𝓝 0) := fun u v => by
      rw [Filter.cocompact_eq_cofinite ℕ, Metric.tendsto_nhds]
      intro ε hε
      have hu : {j : ℕ | ε ≤ ‖u j‖}.Finite := by
        have hu0 : Tendsto u Filter.cofinite (𝓝 0) := by
          have h := ZeroAtInftyContinuousMap.zero_at_infty' u
          rwa [Filter.cocompact_eq_cofinite ℕ] at h
        have h := Metric.tendsto_nhds.1 hu0 ε hε
        rw [Filter.eventually_cofinite] at h
        refine h.subset fun j hj => ?_
        simpa [dist_zero_right] using hj
      have hv : {k : ℕ | ε ≤ ‖v k‖}.Finite := by
        have hv0 : Tendsto v Filter.cofinite (𝓝 0) := by
          have h := ZeroAtInftyContinuousMap.zero_at_infty' v
          rwa [Filter.cocompact_eq_cofinite ℕ] at h
        have h := Metric.tendsto_nhds.1 hv0 ε hε
        rw [Filter.eventually_cofinite] at h
        refine h.subset fun k hk => ?_
        simpa [dist_zero_right] using hk
      rw [Filter.eventually_cofinite]
      have hfin : (e.symm '' (Sum.inl '' {j : ℕ | ε ≤ ‖u j‖} ∪
          Sum.inr '' {k : ℕ | ε ≤ ‖v k‖})).Finite :=
        ((hu.image _).union (hv.image _)).image _
      refine hfin.subset fun n hn => ?_
      simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hn
      refine ⟨e n, ?_, e.symm_apply_apply n⟩
      cases he : e n with
      | inl j => left; exact ⟨j, by simpa [he] using hn, rfl⟩
      | inr k => right; exact ⟨k, by simpa [he] using hn, rfl⟩
    let toF (w : C0) : WithLp ⊤ (C0 × C0) :=
      WithLp.toLp ⊤
        (⟨⟨fun j => w (e.symm (Sum.inl j)), continuous_of_discreteTopology⟩,
          hcomp_inj w _ (e.symm.injective.comp Sum.inl_injective)⟩,
         ⟨⟨fun k => w (e.symm (Sum.inr k)), continuous_of_discreteTopology⟩,
          hcomp_inj w _ (e.symm.injective.comp Sum.inr_injective)⟩)
    let invF (q : WithLp ⊤ (C0 × C0)) : C0 :=
      ⟨⟨fun n => Sum.elim (fun j => q.fst j) (fun k => q.snd k) (e n),
        continuous_of_discreteTopology⟩, hinv_tendsto q.fst q.snd⟩
    let S : C0 ≃ₗᵢ[ℂ] WithLp ⊤ (C0 × C0) :=
      { toFun := toF
        invFun := invF
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun w => ZeroAtInftyContinuousMap.ext fun n => by
          change Sum.elim (fun j => (toF w).fst j) (fun k => (toF w).snd k) (e n) = w n
          cases h : e n with
          | inl j =>
            simp only [Sum.elim_inl]
            change w (e.symm (Sum.inl j)) = w n
            rw [← h, e.symm_apply_apply]
          | inr k =>
            simp only [Sum.elim_inr]
            change w (e.symm (Sum.inr k)) = w n
            rw [← h, e.symm_apply_apply]
        right_inv := fun q => by
          apply withLp_prod_ext
          · refine ZeroAtInftyContinuousMap.ext fun j => ?_
            change Sum.elim (fun j => q.fst j) (fun k => q.snd k) (e (e.symm (Sum.inl j))) = q.fst j
            rw [e.apply_symm_apply]; rfl
          · refine ZeroAtInftyContinuousMap.ext fun k => ?_
            change Sum.elim (fun j => q.fst j) (fun k => q.snd k) (e (e.symm (Sum.inr k))) = q.snd k
            rw [e.apply_symm_apply]; rfl
        norm_map' := fun w => by
          rw [WithLp.prod_norm_eq_sup]
          refine le_antisymm (max_le ?_ ?_) ?_
          · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            refine (BoundedContinuousFunction.norm_le (norm_nonneg w)).2 fun j => ?_
            rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            exact BoundedContinuousFunction.norm_coe_le_norm w.toBCF _
          · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            refine (BoundedContinuousFunction.norm_le (norm_nonneg w)).2 fun k => ?_
            rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            exact BoundedContinuousFunction.norm_coe_le_norm w.toBCF _
          · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
            refine (BoundedContinuousFunction.norm_le (le_max_of_le_left (norm_nonneg _))).2 fun n => ?_
            cases h : e n with
            | inl j =>
              have h1 := BoundedContinuousFunction.norm_coe_le_norm ((toF w).fst).toBCF j
              rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h1
              have h2 : ((toF w).fst : ℕ → ℂ) j = w n := by
                change w (e.symm (Sum.inl j)) = w n
                rw [← h, e.symm_apply_apply]
              rw [ZeroAtInftyContinuousMap.toBCF_apply, ← h2]
              exact h1.trans (le_max_left _ _)
            | inr k =>
              have h1 := BoundedContinuousFunction.norm_coe_le_norm ((toF w).snd).toBCF k
              rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h1
              have h2 : ((toF w).snd : ℕ → ℂ) k = w n := by
                change w (e.symm (Sum.inr k)) = w n
                rw [← h, e.symm_apply_apply]
              rw [ZeroAtInftyContinuousMap.toBCF_apply, ← h2]
              exact h1.trans (le_max_right _ _) }
    exact ⟨S, fun _ _ => rfl, fun _ _ => rfl⟩
  · -- `ofGeom` for `C0`
    have htend : Tendsto a (Filter.cocompact ℕ) (𝓝 0) := by
      rw [tendsto_cocompact_nat_iff, tendsto_zero_iff_norm_tendsto_zero]
      have hgeom : Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1) * C) atTop (𝓝 0) := by
        have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
          (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
        simpa using h1.mul_const C
      exact squeeze_zero (fun k => norm_nonneg _) ha hgeom
    let z : C0 := ⟨⟨a, continuous_of_discreteTopology⟩, htend⟩
    refine ⟨z, fun _ => rfl, ?_⟩
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le hC).2 fun k => ?_
    exact (ha k).trans (mul_le_of_le_one_left hC (pow_le_one₀ (by norm_num) (by norm_num)))

/-! ### Coordinate bijection from a strictly increasing sequence with infinite complement -/

/-- Given a strictly increasing sequence `idxY : ℕ → ℕ` whose range has infinite complement,
construct a bijection `e : ℕ ≃ ℕ ⊕ ℕ` such that `e (idxY k) = Sum.inr k` for all `k`. -/
def coordEquivOfStrictMono (idxY : ℕ → ℕ) (hmono : StrictMono idxY)
    (hinf : (Set.range idxY)ᶜ.Infinite) :
    { e : ℕ ≃ ℕ ⊕ ℕ // ∀ k, e (idxY k) = Sum.inr k } := by
  classical
  let eInr : ℕ ≃ { n : ℕ // n ∈ Set.range idxY } :=
    Equiv.ofBijective (fun k => ⟨idxY k, ⟨k, rfl⟩⟩)
      ⟨fun a b h => hmono.injective (congrArg Subtype.val h),
       fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
  let nthC : ℕ → ℕ := Nat.nth (· ∈ (Set.range idxY)ᶜ)
  have hnth_mono : StrictMono nthC := Nat.nth_strictMono hinf
  have hnth_mem : ∀ j, nthC j ∈ (Set.range idxY)ᶜ := Nat.nth_mem_of_infinite hinf
  have hnth_range : Set.range nthC = (Set.range idxY)ᶜ := Nat.range_nth_of_infinite hinf
  let eInl : ℕ ≃ { n : ℕ // n ∉ Set.range idxY } :=
    Equiv.ofBijective (fun j => ⟨nthC j, hnth_mem j⟩)
      ⟨fun a b h => hnth_mono.injective (congrArg Subtype.val h),
       fun ⟨n, hn⟩ => by
         have hn' : n ∈ Set.range nthC := hnth_range.symm ▸ hn
         obtain ⟨j, hj⟩ := hn'
         exact ⟨j, Subtype.ext hj⟩⟩
  let e : ℕ ≃ ℕ ⊕ ℕ :=
    (Equiv.sumCompl (· ∈ Set.range idxY)).symm.trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCongr eInl.symm eInr.symm))
  refine ⟨e, fun k => ?_⟩
  have h1 : (Equiv.sumCompl (· ∈ Set.range idxY)).symm (idxY k) =
      Sum.inl ⟨idxY k, ⟨k, rfl⟩⟩ := by
    apply (Equiv.sumCompl (· ∈ Set.range idxY)).injective
    rw [Equiv.apply_symm_apply]
    rfl
  change (Equiv.sumCongr eInl.symm eInr.symm)
    ((Equiv.sumComm _ _) ((Equiv.sumCompl (· ∈ Set.range idxY)).symm (idxY k))) = Sum.inr k
  rw [h1]
  change Sum.inr (eInr.symm (eInr k)) = Sum.inr k
  rw [eInr.symm_apply_apply]

/-! ### The Basis-Free Sandwich `W₁ → X → W₂` -/

section SandwichDef

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Z Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- The summation map `c ↦ ∑' k, c_k • y_k` from `ℓ¹(ℕ)` to `Y`, of norm `≤ 1`. -/
def sumYMap (B : MarkushevichBasis Y) : SeqLp 1 →L[ℂ] Y :=
  have hsumm : ∀ c : SeqLp 1, Summable fun k : ℕ => (c : ℕ → ℂ) k • B.y k := fun c => by
    refine Summable.of_norm ?_
    have hc : Summable fun k : ℕ => ‖(c : ℕ → ℂ) k‖ := by
      simpa using (memℓp_gen_iff (show (0 : ℝ) < (1 : ℝ≥0∞).toReal by simp)).1 c.2
    simpa [norm_smul, B.norm_y] using hc
  LinearMap.mkContinuous
    { toFun := fun c => ∑' k : ℕ, (c : ℕ → ℂ) k • B.y k
      map_add' := fun c₁ c₂ => by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hsumm c₁).tsum_add (hsumm c₂)
      map_smul' := fun r c => by
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul]
        exact (hsumm c).tsum_const_smul r }
    1 fun c => by
      rw [one_mul]
      have hc : Summable fun k : ℕ => ‖(c : ℕ → ℂ) k • B.y k‖ := by
        have h1 : Summable fun k : ℕ => ‖(c : ℕ → ℂ) k‖ := by
          simpa using (memℓp_gen_iff (show (0 : ℝ) < (1 : ℝ≥0∞).toReal by simp)).1 c.2
        simpa [norm_smul, B.norm_y] using h1
      calc ‖∑' k : ℕ, (c : ℕ → ℂ) k • B.y k‖
          ≤ ∑' k : ℕ, ‖(c : ℕ → ℂ) k • B.y k‖ := norm_tsum_le_tsum_norm hc
        _ = ∑' k : ℕ, ‖(c : ℕ → ℂ) k‖ := by simp [norm_smul, B.norm_y]
        _ = ‖c‖ := by
            have h := lp.norm_eq_tsum_rpow (show (0 : ℝ) < (1 : ℝ≥0∞).toReal by simp) c
            simpa using h.symm

theorem sumYMap_apply (B : MarkushevichBasis Y) (c : SeqLp 1) :
    sumYMap B c = ∑' k : ℕ, (c : ℕ → ℂ) k • B.y k := rfl

theorem norm_sumYMap_le (B : MarkushevichBasis Y) (c : SeqLp 1) :
    ‖sumYMap B c‖ ≤ ‖c‖ := by
  rw [sumYMap_apply]
  have hc : Summable fun k : ℕ => ‖(c : ℕ → ℂ) k • B.y k‖ := by
    have h1 : Summable fun k : ℕ => ‖(c : ℕ → ℂ) k‖ := by
      simpa using (memℓp_gen_iff (show (0 : ℝ) < (1 : ℝ≥0∞).toReal by simp)).1 c.2
    simpa [norm_smul, B.norm_y] using h1
  calc ‖∑' k : ℕ, (c : ℕ → ℂ) k • B.y k‖
      ≤ ∑' k : ℕ, ‖(c : ℕ → ℂ) k • B.y k‖ := norm_tsum_le_tsum_norm hc
    _ = ∑' k : ℕ, ‖(c : ℕ → ℂ) k‖ := by simp [norm_smul, B.norm_y]
    _ = ‖c‖ := by
        have h := lp.norm_eq_tsum_rpow (show (0 : ℝ) < (1 : ℝ≥0∞).toReal by simp) c
        simpa using h.symm

theorem f_sumYMap (B : MarkushevichBasis Y) (j : ℕ) (c : SeqLp 1) :
    B.f j (sumYMap B c) = (c : ℕ → ℂ) j := by
  have hsumm : Summable fun k : ℕ => (c : ℕ → ℂ) k • B.y k := by
    refine Summable.of_norm ?_
    have hc : Summable fun k : ℕ => ‖(c : ℕ → ℂ) k‖ := by
      simpa using (memℓp_gen_iff (show (0 : ℝ) < (1 : ℝ≥0∞).toReal by simp)).1 c.2
    simpa [norm_smul, B.norm_y] using hc
  have hmap := (hsumm.hasSum.map (B.f j).toLinearMap (B.f j).continuous).tsum_eq
  rw [sumYMap_apply]
  change (B.f j).toLinearMap (∑' k : ℕ, (c : ℕ → ℂ) k • B.y k) = (c : ℕ → ℂ) j
  rw [← hmap]
  simp only [Function.comp_apply, ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul, B.biorth]
  rw [tsum_eq_single j]
  · simp
  · intro k hkj; simp [hkj.symm]

/-- The weighted dual-evaluation map `y ↦ (w_k f_k(y))` from `Y` to `Z`, of norm `≤ 1`. -/
def evalYMap (H : SeqHost p Z) (B : MarkushevichBasis Y) : Y →L[ℂ] Z :=
  have hbd : ∀ y : Y, ∀ k : ℕ, ‖((B.w k : ℝ) : ℂ) * B.f k y‖ ≤ (1 / 4 : ℝ) ^ (k + 1) * ‖y‖ :=
    fun y k => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (B.w_pos k)]
      calc B.w k * ‖B.f k y‖ ≤ B.w k * (‖B.f k‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left ((B.f k).le_opNorm y) (B.w_pos k).le
        _ = (B.w k * ‖B.f k‖) * ‖y‖ := by ring
        _ = (1 / 4 : ℝ) ^ (k + 1) * ‖y‖ := by rw [B.w_mul_norm_f k]
  let toF (y : Y) : Z := (H.ofGeom (fun k => ((B.w k : ℝ) : ℂ) * B.f k y) ‖y‖ (norm_nonneg y)
    (hbd y)).1
  have hcoord : ∀ y k, H.coord k (toF y) = ((B.w k : ℝ) : ℂ) * B.f k y := fun y k =>
    (H.ofGeom _ _ _ (hbd y)).2.1 k
  LinearMap.mkContinuous
    { toFun := toF
      map_add' := fun y₁ y₂ => H.ext fun k => by
        rw [map_add, hcoord, hcoord, hcoord, map_add, mul_add]
      map_smul' := fun r y => H.ext fun k => by
        rw [map_smul, hcoord, hcoord, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul]; ring }
    1 fun y => by
      rw [one_mul]
      exact (H.ofGeom _ _ _ (hbd y)).2.2

omit [CompleteSpace Y] in
theorem coord_evalYMap (H : SeqHost p Z) (B : MarkushevichBasis Y) (y : Y) (k : ℕ) :
    H.coord k (evalYMap H B y) = ((B.w k : ℝ) : ℂ) * B.f k y :=
  (H.ofGeom _ _ _ _).2.1 k

omit [CompleteSpace Y] in
theorem norm_evalYMap_le (H : SeqHost p Z) (B : MarkushevichBasis Y) (y : Y) :
    ‖evalYMap H B y‖ ≤ ‖y‖ :=
  (H.ofGeom _ _ _ _).2.2

/-- The packaged sandwich data `W₁ → X → W₂` for a given coordinate bijection `e : ℕ ≃ ℕ ⊕ ℕ`. -/
structure Sandwich (p : ℝ≥0∞) [Fact (1 ≤ p)] (Z Y : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (H : SeqHost p Z) (B : MarkushevichBasis Y) (e : ℕ ≃ ℕ ⊕ ℕ) where
  S : Z ≃ₗᵢ[ℂ] WithLp p (Z × Z)
  coord_S_fst : ∀ z j, H.coord j (S z).fst = H.coord (e.symm (Sum.inl j)) z
  coord_S_snd : ∀ z k, H.coord k (S z).snd = H.coord (e.symm (Sum.inr k)) z
  Φ : WithLp p (Z × SeqLp 1) →L[ℂ] WithLp p (Z × Y)
  Ψ : WithLp p (Z × Y) →L[ℂ] Z
  Φ_apply : ∀ v, Φ v = WithLp.toLp p (v.fst, sumYMap B v.snd)
  Ψ_apply : ∀ x, Ψ x = S.symm (WithLp.toLp p (x.fst, evalYMap H B x.snd))

def mkSandwich (H : SeqHost p Z) (B : MarkushevichBasis Y) (e : ℕ ≃ ℕ ⊕ ℕ) :
    Sandwich p Z Y H B e := by
  let sp := H.split e
  let Φ : WithLp p (Z × SeqLp 1) →L[ℂ] WithLp p (Z × Y) :=
    LinearMap.mkContinuous
      { toFun := fun v => WithLp.toLp p (v.fst, sumYMap B v.snd)
        map_add' := fun v₁ v₂ => by
          apply withLp_prod_ext
          · rfl
          · change sumYMap B (v₁.snd + v₂.snd) = sumYMap B v₁.snd + sumYMap B v₂.snd
            exact map_add (sumYMap B) _ _
        map_smul' := fun r v => by
          apply withLp_prod_ext
          · rfl
          · change sumYMap B (r • v.snd) = r • sumYMap B v.snd
            exact map_smul (sumYMap B) _ _ }
      1 fun v => by
        rw [one_mul]
        exact norm_toLp_prod_mono le_rfl (norm_sumYMap_le B v.snd)
  let Ψ : WithLp p (Z × Y) →L[ℂ] Z :=
    LinearMap.mkContinuous
      { toFun := fun x => sp.1.symm (WithLp.toLp p (x.fst, evalYMap H B x.snd))
        map_add' := fun x₁ x₂ => by
          rw [← map_add]; congr 1
          apply withLp_prod_ext
          · rfl
          · change evalYMap H B (x₁.snd + x₂.snd) = evalYMap H B x₁.snd + evalYMap H B x₂.snd
            exact map_add (evalYMap H B) _ _
        map_smul' := fun r x => by
          rw [← map_smul]; congr 1
          apply withLp_prod_ext
          · rfl
          · change evalYMap H B (r • x.snd) = r • evalYMap H B x.snd
            exact map_smul (evalYMap H B) _ _ }
      1 fun x => by
        change ‖sp.1.symm (WithLp.toLp p (x.fst, evalYMap H B x.snd))‖ ≤ 1 * ‖x‖
        rw [one_mul, LinearIsometryEquiv.norm_map]
        exact norm_toLp_prod_mono le_rfl (norm_evalYMap_le H B x.snd)
  exact ⟨sp.1, sp.2.1, sp.2.2, Φ, Ψ, fun _ => rfl, fun _ => rfl⟩

namespace Sandwich

variable {H : SeqHost p Z} {B : MarkushevichBasis Y} {e : ℕ ≃ ℕ ⊕ ℕ}
  (W : Sandwich p Z Y H B e)

theorem norm_Φ_le : ‖W.Φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, W.Φ_apply]
    exact norm_toLp_prod_mono le_rfl (norm_sumYMap_le B v.snd)

theorem norm_Ψ_le : ‖W.Ψ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul, W.Ψ_apply, LinearIsometryEquiv.norm_map]
    exact norm_toLp_prod_mono le_rfl (norm_evalYMap_le H B x.snd)

theorem norm_Φ_apply_le (v : WithLp p (Z × SeqLp 1)) : ‖W.Φ v‖ ≤ ‖v‖ :=
  (W.Φ.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) W.norm_Φ_le)

theorem norm_Ψ_apply_le (x : WithLp p (Z × Y)) : ‖W.Ψ x‖ ≤ ‖x‖ :=
  (W.Ψ.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) W.norm_Ψ_le)

/-- The canonical coordinate inclusion `J₁₂ = Ψ ∘ Φ : W₁ →L[ℂ] Z`. -/
def J₁₂ : WithLp p (Z × SeqLp 1) →L[ℂ] Z := W.Ψ.comp W.Φ

theorem S_J₁₂_fst (v : WithLp p (Z × SeqLp 1)) : (W.S (W.J₁₂ v)).fst = v.fst := by
  change (W.S (W.Ψ (W.Φ v))).fst = v.fst
  rw [W.Ψ_apply, W.Φ_apply, LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem coord_S_J₁₂_snd (v : WithLp p (Z × SeqLp 1)) (k : ℕ) :
    H.coord k (W.S (W.J₁₂ v)).snd = ((B.w k : ℝ) : ℂ) * (v.snd : ℕ → ℂ) k := by
  change H.coord k (W.S (W.Ψ (W.Φ v))).snd = _
  rw [W.Ψ_apply, W.Φ_apply, LinearIsometryEquiv.apply_symm_apply]
  change H.coord k (evalYMap H B (sumYMap B v.snd)) = _
  rw [coord_evalYMap, f_sumYMap]

theorem J₁₂_injective : Function.Injective W.J₁₂ := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hfst : v.fst = 0 := by
    rw [← W.S_J₁₂_fst v, hv, map_zero]; rfl
  have hsnd : v.snd = 0 := by
    refine lp.ext (funext fun k => ?_)
    have h1 := W.coord_S_J₁₂_snd v k
    have h0 : (0 : WithLp p (Z × Z)).snd = 0 := rfl
    rw [hv, map_zero, h0, map_zero] at h1
    have hw : ((B.w k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (B.w_pos k).ne'
    exact (mul_eq_zero.1 h1.symm).resolve_left hw
  exact withLp_prod_ext hfst hsnd

theorem Ψ_injective : Function.Injective W.Ψ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hS : WithLp.toLp p (x.fst, evalYMap H B x.snd) = 0 := by
    apply W.S.symm.injective
    rw [map_zero, ← W.Ψ_apply]
    exact hx
  have hfst : x.fst = 0 := congrArg (fun q : WithLp p (Z × Z) => q.fst) hS
  have heval : evalYMap H B x.snd = 0 := congrArg (fun q : WithLp p (Z × Z) => q.snd) hS
  have hsnd : x.snd = 0 := B.total x.snd fun k => by
    have hk := congrArg (H.coord k) heval
    rw [coord_evalYMap, map_zero] at hk
    have hw : ((B.w k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (B.w_pos k).ne'
    exact (mul_eq_zero.1 hk).resolve_left hw
  exact withLp_prod_ext hfst hsnd

/-- Explicit continuous linear lift `lift m : Z →L[ℂ] W₁` inverting `J₁₂` on vectors whose
`Y`-coordinates vanish from index `m` onward. -/
def lift (m : ℕ) : Z →L[ℂ] WithLp p (Z × SeqLp 1) :=
  let term (z : Z) (k : ℕ) : SeqLp 1 :=
    lp.single 1 k ((((B.w k)⁻¹ : ℝ) : ℂ) * H.coord k (W.S z).snd)
  let liftLin : Z →ₗ[ℂ] WithLp p (Z × SeqLp 1) :=
    { toFun := fun z => WithLp.toLp p ((W.S z).fst, ∑ k ∈ Finset.range m, term z k)
      map_add' := fun z₁ z₂ => by
        apply withLp_prod_ext
        · change (W.S (z₁ + z₂)).fst = (W.S z₁).fst + (W.S z₂).fst
          rw [map_add]; rfl
        · change ∑ k ∈ Finset.range m, term (z₁ + z₂) k =
            (∑ k ∈ Finset.range m, term z₁ k) + (∑ k ∈ Finset.range m, term z₂ k)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [term]
          rw [← lp.single_add]
          congr 1
          rw [map_add]
          change (((B.w k)⁻¹ : ℝ) : ℂ) * H.coord k ((W.S z₁).snd + (W.S z₂).snd) = _
          rw [map_add, mul_add]
      map_smul' := fun r z => by
        apply withLp_prod_ext
        · change (W.S (r • z)).fst = r • (W.S z).fst
          rw [map_smul]; rfl
        · change ∑ k ∈ Finset.range m, term (r • z) k =
            r • ∑ k ∈ Finset.range m, term z k
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [term]
          rw [← lp.single_smul]
          congr 1
          rw [map_smul]
          change (((B.w k)⁻¹ : ℝ) : ℂ) * H.coord k (r • (W.S z).snd) = _
          rw [map_smul, smul_eq_mul, smul_eq_mul]; ring }
  LinearMap.mkContinuous liftLin (B.Λ m) fun z => by
    change ‖WithLp.toLp p ((W.S z).fst, ∑ k ∈ Finset.range m, term z k)‖ ≤ B.Λ m * ‖z‖
    refine (norm_toLp_prod_le_add _ _).trans ?_
    have hfst : ‖(W.S z).fst‖ ≤ ‖z‖ :=
      (norm_toLp_prod_fst_le (W.S z)).trans (W.S.norm_map z).le
    have hsnd : ‖(W.S z).snd‖ ≤ ‖z‖ :=
      (norm_toLp_prod_snd_le (W.S z)).trans (W.S.norm_map z).le
    have hterm : ∀ k, ‖term z k‖ ≤ (B.w k)⁻¹ * ‖z‖ := fun k => by
      dsimp only [term]
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 (B.w_pos k))]
      exact mul_le_mul_of_nonneg_left ((H.norm_coord_le k _).trans hsnd)
        (inv_nonneg.2 (B.w_pos k).le)
    have hsum : ‖∑ k ∈ Finset.range m, term z k‖ ≤
        (∑ k ∈ Finset.range m, (B.w k)⁻¹) * ‖z‖ := by
      calc ‖∑ k ∈ Finset.range m, term z k‖
          ≤ ∑ k ∈ Finset.range m, ‖term z k‖ := norm_sum_le (Finset.range m) (term z)
        _ ≤ ∑ k ∈ Finset.range m, (B.w k)⁻¹ * ‖z‖ := Finset.sum_le_sum fun k _ => hterm k
        _ = (∑ k ∈ Finset.range m, (B.w k)⁻¹) * ‖z‖ := (Finset.sum_mul _ _ _).symm
    rw [MarkushevichBasis.Λ, add_mul, one_mul]
    linarith

theorem norm_lift_le (m : ℕ) (z : Z) : ‖W.lift m z‖ ≤ B.Λ m * ‖z‖ :=
  ((W.lift m).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right
      (by unfold lift; dsimp only; exact LinearMap.mkContinuous_norm_le _ (B.Λ_pos m).le _)
      (norm_nonneg z))

theorem norm_lift_zero_le (z : Z) : ‖W.lift 0 z‖ ≤ ‖z‖ := by
  have h := W.norm_lift_le 0 z
  rwa [B.Λ_zero, one_mul] at h

theorem J₁₂_lift {m : ℕ} {z : Z} (hz : ∀ k, m ≤ k → H.coord k (W.S z).snd = 0) :
    W.J₁₂ (W.lift m z) = z := by
  apply W.S.injective
  apply withLp_prod_ext
  · exact W.S_J₁₂_fst (W.lift m z)
  · refine H.ext fun j => ?_
    rw [W.coord_S_J₁₂_snd]
    change ((B.w j : ℝ) : ℂ) *
      ((∑ k ∈ Finset.range m,
          (lp.single 1 k ((((B.w k)⁻¹ : ℝ) : ℂ) * H.coord k (W.S z).snd) : SeqLp 1) : SeqLp 1) :
        ℕ → ℂ) j = H.coord j (W.S z).snd
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_single, Finset.sum_pi_single, Finset.mem_range]
    split_ifs with hjm
    · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (B.w_pos j).ne', Complex.ofReal_one,
        one_mul]
    · rw [mul_zero, hz j (not_lt.1 hjm)]

theorem denseRange_Φ : DenseRange W.Φ := by
  rw [DenseRange, Metric.dense_iff]
  intro x ε hε
  obtain ⟨y', hy'_dist, hy'_span⟩ := Metric.dense_iff.1 B.dense_span x.snd (ε / 2) (half_pos hε)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy'_span
  obtain ⟨a, ha⟩ := hy'_span
  let c : SeqLp 1 := ∑ k ∈ a.support, lp.single 1 k (a k)
  have hsumY : sumYMap B c = y' := by
    rw [← ha, Finsupp.sum]
    have hc_app : ∀ j, (c : ℕ → ℂ) j = a j := fun j => by
      simp only [c, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single,
        Finsupp.mem_support_iff]
      split_ifs with h
      · rfl
      · exact (not_not.1 h).symm
    rw [sumYMap_apply]
    simp_rw [hc_app]
    rw [tsum_eq_sum (s := a.support) fun k hk => by
      simp [Finsupp.notMem_support_iff.1 hk]]
  refine ⟨W.Φ (WithLp.toLp p (x.fst, c)), ?_, ⟨_, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, W.Φ_apply]
  have hsub :
      WithLp.toLp p ((WithLp.toLp p (x.fst, c)).fst, (sumYMap B) (WithLp.toLp p (x.fst, c)).snd) - x =
        WithLp.toLp p ((0 : Z), y' - x.snd) :=
    withLp_prod_ext (by change x.fst - x.fst = 0; exact sub_self _)
      (by change sumYMap B c - x.snd = y' - x.snd; rw [hsumY])
  rw [hsub, norm_toLp_prod_zero_fst]
  rw [Metric.mem_ball, dist_eq_norm] at hy'_dist
  exact lt_trans hy'_dist (half_lt_self hε)

end Sandwich

end SandwichDef

/-! ### Jacobson's lemma for bounded operators between Banach spaces -/

theorem isUnit_sub_comp_of_swap {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (A : E₁ →L[ℂ] E₂) (B : E₂ →L[ℂ] E₁) {μ : ℂ} (hμ : μ ≠ 0)
    (h : IsUnit (algebraMap ℂ (E₁ →L[ℂ] E₁) μ - B.comp A)) :
    IsUnit (algebraMap ℂ (E₂ →L[ℂ] E₂) μ - A.comp B) := by
  obtain ⟨u, hu⟩ := h
  let R : E₁ →L[ℂ] E₁ := (u⁻¹ : (E₁ →L[ℂ] E₁)ˣ)
  have hL : R * (algebraMap ℂ (E₁ →L[ℂ] E₁) μ - B.comp A) = 1 := by
    rw [← hu]; exact u.inv_mul
  have hR : (algebraMap ℂ (E₁ →L[ℂ] E₁) μ - B.comp A) * R = 1 := by
    rw [← hu]; exact u.mul_inv
  let S : E₂ →L[ℂ] E₂ := μ⁻¹ • (1 + A.comp (R.comp B))
  have hmul_left : S * (algebraMap ℂ (E₂ →L[ℂ] E₂) μ - A.comp B) = 1 := by
    ext x
    have h1 : R (μ • B x - B (A (B x))) = B x := by
      have := congrArg (fun T : E₁ →L[ℂ] E₁ => T (B x)) hL
      simpa [mul_apply_eq_comp, ContinuousLinearMap.algebraMap_apply] using this
    rw [mul_apply_eq_comp, one_apply_eq_self]
    change μ⁻¹ • ((μ • x - A (B x)) + A (R (B (μ • x - A (B x))))) = x
    rw [map_sub, map_smul, h1]
    have hsimp : μ • x - A (B x) + A (B x) = μ • x := sub_add_cancel _ _
    rw [hsimp, inv_smul_smul₀ hμ]
  have hmul_right : (algebraMap ℂ (E₂ →L[ℂ] E₂) μ - A.comp B) * S = 1 := by
    ext x
    have h1 : μ • R (B x) - B (A (R (B x))) = B x := by
      have := congrArg (fun T : E₁ →L[ℂ] E₁ => T (B x)) hR
      simpa [mul_apply_eq_comp, ContinuousLinearMap.algebraMap_apply] using this
    rw [mul_apply_eq_comp, one_apply_eq_self]
    change μ • (μ⁻¹ • (x + A (R (B x)))) - A (B (μ⁻¹ • (x + A (R (B x))))) = x
    rw [smul_comm μ μ⁻¹, map_smul, map_smul, ← smul_sub, smul_add, map_add, map_add]
    have h2 : μ • A (R (B x)) - A (B (A (R (B x)))) = A (B x) := by
      rw [← map_smul, ← map_sub, h1]
    have h3 : μ • x + μ • A (R (B x)) - (A (B x) + A (B (A (R (B x))))) = μ • x := by
      calc μ • x + μ • A (R (B x)) - (A (B x) + A (B (A (R (B x)))))
          = μ • x + (μ • A (R (B x)) - A (B (A (R (B x))))) - A (B x) := by abel
        _ = μ • x + A (B x) - A (B x) := by rw [h2]
        _ = μ • x := by abel
    rw [h3, inv_smul_smul₀ hμ]
  exact ⟨⟨algebraMap ℂ (E₂ →L[ℂ] E₂) μ - A.comp B, S, hmul_right, hmul_left⟩, rfl⟩

/-- **Jacobson's lemma**: for bounded linear maps `U : B₁ →L[ℂ] B₂` and `V : B₂ →L[ℂ] B₁`,
`σ(U ∘ V) \ {0} = σ(V ∘ U) \ {0}`. -/
theorem spectrum_comp_eq_swap_of_ne_zero {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℂ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]
    (U : B₁ →L[ℂ] B₂) (V : B₂ →L[ℂ] B₁) {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ spectrum ℂ (U.comp V) ↔ μ ∈ spectrum ℂ (V.comp U) := by
  simp only [spectrum.mem_iff]
  exact ⟨fun h hunit => h (isUnit_sub_comp_of_swap U V hμ hunit),
         fun h hunit => h (isUnit_sub_comp_of_swap V U hμ hunit)⟩

/-! ### The Coupled Sandwich Tower (`SandwichTower`) -/

/-- Bundles all ingredients of the tightened sequence tower placed inside `Z` via `idxY m = 2 d_m`
and sandwiched with `Y`. -/
structure SandwichTower (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω : ℕ → ℝ) (Z Y : Type*)
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (H : SeqHost p Z) (B : MarkushevichBasis Y) where
  hK : TightHyp α ω B.τ
  e : ℕ ≃ ℕ ⊕ ℕ
  e_idxY : ∀ m, e (2 * (hK.stages p m).d) = Sum.inr m
  W : Sandwich p Z Y H B e
  𝔈 : TowerEmbedding (hK.tower p).J Z
  coord_ι : ∀ m (x : (hK.tower p).E m) (k : ℕ),
    H.coord k (𝔈.ι m x) =
      if hk : k < (hK.stages p m).d then
        WithLp.ofLp (p := p) (V := Fin (hK.stages p m).d → ℂ) x ⟨k, hk⟩
      else 0
  π : (hK.tower p).Truncation 𝔈
  R : ℕ → Z →L[ℂ] Z
  hR : ∀ m, 𝔈.ExtendsOp m ((hK.tower p).iterDiag (hK.seqRecord p).V m ((hK.stages p m).T)) (R m)
  Q_W : Z →L[ℂ] Z
  hQ_W : Tendsto R atTop (𝓝 Q_W)

/-- Construct `SandwichTower` from any valid weight parameters `α, ω`, sequence host `H`, and
Markushevich basis `B`. -/
def mkSandwichTower {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} {Z Y : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (hα0 : ∀ m, 0 < α m) (hα1 : ∀ m, α m < 1) (hω : ∀ m, 0 < ω m)
    (H : SeqHost p Z) (B : MarkushevichBasis Y) : SandwichTower p α ω Z Y H B := by
  let hK : TightHyp α ω B.τ := ⟨hα0, hα1, hω, B.τ_pos, B.τ_le_one⟩
  let idxY : ℕ → ℕ := fun m => 2 * (hK.stages p m).d
  have hmono : StrictMono idxY := strictMono_nat_of_lt_succ fun m => by
    have h1 := hK.two_mul_d_lt_d_succ p m
    have h2 : (hK.stages p (m + 1)).d < 2 * (hK.stages p (m + 1)).d := by
      have := (hK.stages p (m + 1)).one_le_d; omega
    exact h1.trans h2
  have hinf : (Set.range idxY)ᶜ.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun m => 2 * (hK.stages p m).d + 1) ?_ ?_
    · intro a b hab
      dsimp only at hab
      apply hmono.injective
      change 2 * (hK.stages p a).d = 2 * (hK.stages p b).d
      omega
    · intro m ⟨k, hk⟩
      have h1 : idxY k = 2 * (hK.stages p m).d + 1 := hk
      have h2 : idxY k = 2 * (hK.stages p k).d := rfl
      omega
  let ce := coordEquivOfStrictMono idxY hmono hinf
  let W := mkSandwich H B ce.1
  let emb := H.embed (hK.initCoords p)
  let π := Classical.choice ((hK.tower p).exists_truncation emb.1)
  have hR_ex := (hK.seqRecord p).exists_ref emb.1
  let R := Classical.choose hR_ex
  have hR := Classical.choose_spec hR_ex
  have hQ_ex := (hK.seqRecord p).exists_tendsto_R hR
  let Q_W := Classical.choose hQ_ex
  have hQ_W := Classical.choose_spec hQ_ex
  exact ⟨hK, ce.1, ce.2, W, emb.1, emb.2, π, R, hR, Q_W, hQ_W⟩

namespace SandwichTower

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} {Z Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {H : SeqHost p Z} {B : MarkushevichBasis Y}
  (T : SandwichTower p α ω Z Y H B)

abbrev 𝔯 := T.hK.seqPowRecord p
abbrev d (m : ℕ) : ℕ := (T.hK.stages p m).d

theorem e_symm_inr (k : ℕ) : T.e.symm (Sum.inr k) = 2 * T.d k := by
  apply T.e.injective
  rw [Equiv.apply_symm_apply, T.e_idxY k]

theorem d_strictMono : StrictMono T.d :=
  strictMono_nat_of_lt_succ fun m => (T.hK.outs p m).d_lt

theorem two_mul_d_lt_d_iff (k m : ℕ) : 2 * T.d k < T.d m ↔ k < m := by
  constructor
  · intro h
    by_contra hkm
    have hmk : m ≤ k := not_lt.1 hkm
    have hdm : T.d m ≤ T.d k := T.d_strictMono.monotone hmk
    have hd1 : 1 ≤ T.d k := (T.hK.stages p k).one_le_d
    omega
  · intro h
    exact lt_of_lt_of_le (T.hK.two_mul_d_lt_d_succ p k) (T.d_strictMono.monotone h)

theorem two_mul_d_not_mem_diff (k r : ℕ) :
    ¬ (T.d r ≤ 2 * T.d k ∧ 2 * T.d k < T.d r + T.d r) := by
  intro ⟨h1, h2⟩
  rcases lt_or_ge k r with hkr | hrk
  · have := (T.two_mul_d_lt_d_iff k r).2 hkr; omega
  · have := T.d_strictMono.monotone hrk; omega

theorem two_mul_d_not_mem_pow (k m : ℕ) :
    ¬ ((T.hK.outs p m).d' ≤ 2 * T.d k ∧ 2 * T.d k < T.d (m + 1)) := by
  intro ⟨h1, h2⟩
  rcases le_or_gt k m with hkm | hmk
  · have hdk : T.d k ≤ T.d m := T.d_strictMono.monotone hkm
    have hlt : 2 * T.d m < (T.hK.outs p m).d' := (T.hK.outs p m).two_mul_d_lt_d'
    omega
  · have hdm : T.d (m + 1) ≤ T.d k := T.d_strictMono.monotone hmk
    have hd1 : 1 ≤ T.d k := (T.hK.stages p k).one_le_d
    omega

theorem coord_S_snd_ι (m : ℕ) (x : (T.hK.tower p).E m) (k : ℕ) :
    H.coord k (T.W.S (T.𝔈.ι m x)).snd =
      if hk : 2 * T.d k < T.d m then
        WithLp.ofLp (p := p) (V := Fin (T.d m) → ℂ) x ⟨2 * T.d k, hk⟩
      else 0 := by
  rw [T.W.coord_S_snd, T.e_symm_inr, T.coord_ι]

theorem coord_S_snd_ι_eq_zero_of_le (m : ℕ) (x : (T.hK.tower p).E m) {k : ℕ} (hk : m ≤ k) :
    H.coord k (T.W.S (T.𝔈.ι m x)).snd = 0 := by
  rw [T.coord_S_snd_ι, dite_eq_right]
  rw [T.two_mul_d_lt_d_iff]
  omega

/-- Embedding of level `m` into `W₁`: `ι₁ m x = lift m (𝔈.ι m x)`. -/
def ι₁ (m : ℕ) : (T.hK.tower p).E m →L[ℂ] WithLp p (Z × SeqLp 1) :=
  (T.W.lift m).comp (T.𝔈.ι m).toContinuousLinearMap

theorem J₁₂_ι₁ (m : ℕ) (x : (T.hK.tower p).E m) : T.W.J₁₂ (T.ι₁ m x) = T.𝔈.ι m x :=
  T.W.J₁₂_lift fun _ hk => T.coord_S_snd_ι_eq_zero_of_le m x hk

theorem norm_ι₁_le (m : ℕ) (x : (T.hK.tower p).E m) : ‖T.ι₁ m x‖ ≤ B.Λ m * ‖x‖ := by
  calc ‖T.ι₁ m x‖ ≤ B.Λ m * ‖T.𝔈.ι m x‖ := T.W.norm_lift_le m _
    _ = B.Λ m * ‖x‖ := by rw [LinearIsometry.norm_map]

theorem ι₁_J (m : ℕ) (x : (T.hK.tower p).E m) :
    T.ι₁ (m + 1) ((T.hK.tower p).J m x) = T.ι₁ m x := by
  apply T.W.J₁₂_injective
  rw [T.J₁₂_ι₁, T.J₁₂_ι₁, T.𝔈.ι_J]

theorem ι₁_Jpow (N K : ℕ) (x : (T.hK.tower p).E N) :
    T.ι₁ (N + K) (Jpow (T.hK.tower p).J N K x) = T.ι₁ N x := by
  apply T.W.J₁₂_injective
  rw [T.J₁₂_ι₁, T.J₁₂_ι₁, T.𝔈.ι_Jpow]

/-- If `x ∈ E m` has zero `Y`-coordinates (`x (2 d_k) = 0` for all `k < m`), then `‖ι₁ m x‖ ≤ ‖x‖`. -/
theorem norm_ι₁_le_of_snd_zero {m : ℕ} {x : (T.hK.tower p).E m}
    (hx : ∀ k, H.coord k (T.W.S (T.𝔈.ι m x)).snd = 0) :
    ‖T.ι₁ m x‖ ≤ ‖x‖ := by
  have heq : T.ι₁ m x = T.W.lift 0 (T.𝔈.ι m x) := by
    apply T.W.J₁₂_injective
    rw [T.J₁₂_ι₁, T.W.J₁₂_lift (fun k _ => hx k)]
  rw [heq]
  exact (T.W.norm_lift_zero_le _).trans (LinearIsometry.norm_map _ _).le

/-- Any difference-slot vector `tri u 0 0` vanishes on every `Y`-coordinate. -/
theorem coord_S_snd_tri_zero_zero (r : ℕ) (u : (T.hK.tower p).E r) (k : ℕ) :
    H.coord k (T.W.S (T.𝔈.ι (r + 1) (((T.hK.tower p).step r).tri u 0 0))).snd = 0 := by
  rw [T.coord_S_snd_ι]
  split_ifs with hlt
  · by_cases h1 : 2 * T.d k < T.d r
    · exact (T.hK.outs p r).tri_fst_apply u 0 ⟨2 * T.d k, hlt⟩ h1
    · have h2 : T.d r + T.d r ≤ 2 * T.d k := by
        have := T.two_mul_d_not_mem_diff k r; omega
      exact (T.hK.outs p r).tri_zero_tail u 0 ⟨2 * T.d k, hlt⟩ h2
  · rfl

/-- Any `blockSum` vanishes on every `Y`-coordinate, so its `W₁`-norm equals its `W₂`-norm (≤ ‖x‖). -/
theorem coord_S_snd_blockSum (N : ℕ) (y : ∀ i, (T.hK.tower p).E (N + i)) (K k : ℕ) :
    H.coord k (T.W.S (T.𝔈.ι (N + K) ((T.hK.tower p).blockSum N y K))).snd = 0 := by
  induction K with
  | zero =>
    change H.coord k (T.W.S (T.𝔈.ι N 0)).snd = 0
    simp
  | succ K ih =>
    change H.coord k (T.W.S (T.𝔈.ι (N + K + 1)
      ((T.hK.tower p).J (N + K) ((T.hK.tower p).blockSum N y K) +
        ((T.hK.tower p).step (N + K)).tri (y K) 0 0))).snd = 0
    have hsnd_add : ∀ u v : WithLp p (Z × Z), (u + v).snd = u.snd + v.snd := fun _ _ => rfl
    rw [map_add, T.𝔈.ι_J, map_add, hsnd_add, map_add, ih,
      T.coord_S_snd_tri_zero_zero, add_zero]

/-- Any power-block output `Zext z` vanishes on every `Y`-coordinate. -/
theorem coord_S_snd_Zext (m : ℕ) (z : FinLp p (Fin (T.hK.outs p m).nx.d)) (k : ℕ) :
    H.coord k (T.W.S (T.𝔈.ι (m + 1) ((T.hK.outs p m).Zext z))).snd = 0 := by
  rw [T.coord_S_snd_ι (m + 1) ((T.hK.outs p m).Zext z) k]
  split_ifs with hlt
  · have hlt' : 2 * T.d k < (T.hK.outs p m).d' := by
      have := T.two_mul_d_not_mem_pow k m; omega
    exact (T.hK.outs p m).Zext_support z ⟨2 * T.d k, hlt⟩ hlt'
  · rfl

/-! ### Lemma 3.1: `Z`-range invariance on `ker π_m` and the bounded lift `Rhat` -/

/-- **Lemma 3.1 (finite-level induction)**: `iterDiag 0 m A k (z - trunc m k z)` vanishes at
every `Y`-coordinate `2 d_r < d_k`. -/
theorem iterDiag_sub_trunc_coord_zero {m : ℕ} (A : (T.hK.tower p).E m →L[ℂ] (T.hK.tower p).E m)
    {k : ℕ} (hk : m ≤ k) (z : (T.hK.tower p).E k) (r : ℕ) (hr : 2 * T.d r < T.d k) :
    WithLp.ofLp (p := p) (V := Fin (T.d k) → ℂ)
      ((T.hK.tower p).iterDiag (fun _ => 0) m A k (z - (T.hK.tower p).trunc m k z))
      ⟨2 * T.d r, hr⟩ = 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [(T.hK.tower p).trunc_of_le le_rfl, one_apply_eq_self, sub_self, map_zero]
    rfl
  | succ k hk ih =>
    have hsub : z - (T.hK.tower p).trunc m (k + 1) z =
        ((T.hK.tower p).step k).tri
          (((T.hK.tower p).step k).fst z - (T.hK.tower p).trunc m k (((T.hK.tower p).step k).lst z))
          (((T.hK.tower p).step k).mid z)
          (((T.hK.tower p).step k).lst z - (T.hK.tower p).trunc m k (((T.hK.tower p).step k).lst z)) := by
      rw [(T.hK.tower p).trunc_succ hk, SeqTower.J_apply]
      conv_lhs => arg 1; rw [← ((T.hK.tower p).step k).tri_fst_mid_lst z]
      rw [← ((T.hK.tower p).step k).tri_sub, sub_zero]
    rw [hsub, (T.hK.tower p).iterDiag_succ _ _ hk, ((T.hK.tower p).step k).diag_tri, zero_apply]
    by_cases h1 : 2 * T.d r < T.d k
    · exact ((T.hK.outs p k).tri_fst_apply _ _ ⟨2 * T.d r, hr⟩ h1).trans
        (ih (((T.hK.tower p).step k).lst z) h1)
    · have h2 : T.d k + T.d k ≤ 2 * T.d r := by
        have := T.two_mul_d_not_mem_diff r k; omega
      exact (T.hK.outs p k).tri_zero_tail _ _ ⟨2 * T.d r, hr⟩ h2

/-- **Lemma 3.1(i)**: For any `R` extending `iterDiag 0 m A`, `R (w - ι_m (π_m w))` vanishes on
every `Y`-coordinate (i.e., lies in `Z ⊕ {0}`). -/
theorem coord_S_snd_iterDiag_tail_zero {m : ℕ} {A : (T.hK.tower p).E m →L[ℂ] (T.hK.tower p).E m}
    {R : Z →L[ℂ] Z} (hR : T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m A) R)
    (w : Z) (r : ℕ) :
    H.coord r (T.W.S (R (w - T.𝔈.ι m (T.π.π m w)))).snd = 0 := by
  let F : Z → ℂ := fun u => H.coord r (T.W.S (R (u - T.𝔈.ι m (T.π.π m u)))).snd
  have hFcont : Continuous F := by
    have h1 : Continuous fun u : Z => u - T.𝔈.ι m (T.π.π m u) :=
      continuous_id.sub ((T.𝔈.ι m).continuous.comp (T.π.π m).continuous)
    have h2 : Continuous fun q : WithLp p (Z × Z) => q.snd :=
      continuous_snd.comp (WithLp.prod_continuous_ofLp p Z Z)
    exact (H.coord r).continuous.comp (h2.comp (T.W.S.continuous.comp (R.continuous.comp h1)))
  refine T.𝔈.forall_of_forall_ι (N := m) (P := fun u => F u = 0)
    (isClosed_eq hFcont continuous_const) (fun k hk z => ?_) w
  change H.coord r (T.W.S (R (T.𝔈.ι k z - T.𝔈.ι m (T.π.π m (T.𝔈.ι k z))))).snd = 0
  rw [T.π.ι_π_ι m k hk z, ← map_sub, hR k hk _, T.coord_S_snd_ι]
  split_ifs with hr
  · exact T.iterDiag_sub_trunc_coord_zero A hk z r hr
  · rfl

/-- The explicit bounded lift `Rhat : Z →L[ℂ] W₁` of any `R : Z →L[ℂ] Z` extending
`iterDiag 0 m A`, defined by `w ↦ lift m (R (ι_m (π_m w))) + lift 0 (R (w - ι_m (π_m w)))`. -/
def Rhat (m : ℕ) (R : Z →L[ℂ] Z) : Z →L[ℂ] WithLp p (Z × SeqLp 1) :=
  let P_m : Z →L[ℂ] Z := (T.𝔈.ι m).toContinuousLinearMap.comp (T.π.π m)
  (T.W.lift m).comp (R.comp P_m) + (T.W.lift 0).comp (R.comp (1 - P_m))

theorem Rhat_apply (m : ℕ) (R : Z →L[ℂ] Z) (w : Z) :
    T.Rhat m R w =
      T.W.lift m (R (T.𝔈.ι m (T.π.π m w))) + T.W.lift 0 (R (w - T.𝔈.ι m (T.π.π m w))) := by
  simp only [Rhat, add_apply, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self]
  rfl

/-- `J₁₂ ∘ Rhat m R = R` whenever `R` extends `iterDiag 0 m A`. -/
theorem J₁₂_Rhat {m : ℕ} {A : (T.hK.tower p).E m →L[ℂ] (T.hK.tower p).E m}
    {R : Z →L[ℂ] Z} (hR : T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m A) R)
    (w : Z) : T.W.J₁₂ (T.Rhat m R w) = R w := by
  rw [T.Rhat_apply, map_add]
  have h1 : T.W.J₁₂ (T.W.lift m (R (T.𝔈.ι m (T.π.π m w)))) = R (T.𝔈.ι m (T.π.π m w)) := by
    rw [hR m le_rfl, SeqTower.iterDiag_self]
    exact T.W.J₁₂_lift fun _ hk => T.coord_S_snd_ι_eq_zero_of_le m _ hk
  have h2 : T.W.J₁₂ (T.W.lift 0 (R (w - T.𝔈.ι m (T.π.π m w)))) =
      R (w - T.𝔈.ι m (T.π.π m w)) :=
    T.W.J₁₂_lift fun r _ => T.coord_S_snd_iterDiag_tail_zero hR w r
  rw [h1, h2, ← map_add, add_sub_cancel]

/-- On level `m`, `Rhat m R (ι_m x) = ι₁ m (A x)`. -/
theorem Rhat_ι {m : ℕ} {A : (T.hK.tower p).E m →L[ℂ] (T.hK.tower p).E m}
    {R : Z →L[ℂ] Z} (hR : T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m A) R)
    (x : (T.hK.tower p).E m) : T.Rhat m R (T.𝔈.ι m x) = T.ι₁ m (A x) := by
  apply T.W.J₁₂_injective
  rw [T.J₁₂_Rhat hR, T.J₁₂_ι₁, hR m le_rfl, SeqTower.iterDiag_self]

/-- On `ker π_m`, `Rhat m R` has `W₁`-norm controlled purely by the auxiliary norm of `A`. -/
theorem norm_Rhat_tail_le {m : ℕ} {A : (T.hK.tower p).E m →L[ℂ] (T.hK.tower p).E m}
    {R : Z →L[ℂ] Z} (hR : T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m A) R)
    {C_Y : ℝ} (hCY : 0 ≤ C_Y) (hAy : ∀ y, (T.hK.tower p).ny m (A y) ≤ C_Y * (T.hK.tower p).ny m y)
    (w : Z) :
    ‖T.Rhat m R (w - T.𝔈.ι m (T.π.π m w))‖ ≤ C_Y * ‖w - T.𝔈.ι m (T.π.π m w)‖ := by
  have heq : T.Rhat m R (w - T.𝔈.ι m (T.π.π m w)) =
      T.W.lift 0 (R (w - T.𝔈.ι m (T.π.π m w))) := by
    apply T.W.J₁₂_injective
    rw [T.J₁₂_Rhat hR, T.W.J₁₂_lift fun r _ => T.coord_S_snd_iterDiag_tail_zero hR w r]
  rw [heq]
  refine (T.W.norm_lift_zero_le _).trans ?_
  exact T.π.norm_sub_π_le hR hCY hAy (fun _ _ => by simp [hCY]) w

/-- **Lemma 3.1(iii)**: `‖Rhat m R‖ ≤ Λ_m ‖A‖ + 2 C_Y`. -/
theorem norm_Rhat_le {m : ℕ} {A : (T.hK.tower p).E m →L[ℂ] (T.hK.tower p).E m}
    {R : Z →L[ℂ] Z} (hR : T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m A) R)
    {C_X C_Y : ℝ} (hCX : 0 ≤ C_X) (hCY : 0 ≤ C_Y)
    (hAx : ‖A‖ ≤ C_X) (hAy : ∀ y, (T.hK.tower p).ny m (A y) ≤ C_Y * (T.hK.tower p).ny m y) :
    ‖T.Rhat m R‖ ≤ B.Λ m * C_X + 2 * C_Y := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := B.Λ_pos m; positivity) fun w => ?_
  rw [T.Rhat_apply]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖T.W.lift m (R (T.𝔈.ι m (T.π.π m w)))‖ ≤ B.Λ m * C_X * ‖w‖ := by
    rw [hR m le_rfl, SeqTower.iterDiag_self]
    calc ‖T.W.lift m (T.𝔈.ι m (A (T.π.π m w)))‖
        ≤ B.Λ m * ‖T.𝔈.ι m (A (T.π.π m w))‖ := T.W.norm_lift_le m _
      _ = B.Λ m * ‖A (T.π.π m w)‖ := by rw [LinearIsometry.norm_map]
      _ ≤ B.Λ m * (C_X * ‖T.π.π m w‖) :=
          mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hAx (norm_nonneg _))) (B.Λ_pos m).le
      _ ≤ B.Λ m * (C_X * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (T.π.norm_le m w) hCX)
            (B.Λ_pos m).le
      _ = B.Λ m * C_X * ‖w‖ := by ring
  have h2 : ‖T.W.lift 0 (R (w - T.𝔈.ι m (T.π.π m w)))‖ ≤ 2 * C_Y * ‖w‖ := by
    have hw2 : ‖w - T.𝔈.ι m (T.π.π m w)‖ ≤ 2 * ‖w‖ := by
      calc ‖w - T.𝔈.ι m (T.π.π m w)‖ ≤ ‖w‖ + ‖T.𝔈.ι m (T.π.π m w)‖ := norm_sub_le _ _
        _ = ‖w‖ + ‖T.π.π m w‖ := by rw [LinearIsometry.norm_map]
        _ ≤ ‖w‖ + ‖w‖ := add_le_add le_rfl (T.π.norm_le m w)
        _ = 2 * ‖w‖ := by ring
    calc ‖T.W.lift 0 (R (w - T.𝔈.ι m (T.π.π m w)))‖
        ≤ ‖R (w - T.𝔈.ι m (T.π.π m w))‖ := T.W.norm_lift_zero_le _
      _ ≤ C_Y * ‖w - T.𝔈.ι m (T.π.π m w)‖ :=
          T.π.norm_sub_π_le hR hCY hAy (fun _ _ => by simp [hCY]) w
      _ ≤ C_Y * (2 * ‖w‖) := mul_le_mul_of_nonneg_left hw2 hCY
      _ = 2 * C_Y * ‖w‖ := by ring
  linarith

/-! ### Proposition 3.4: Convergence to `Q_X`, intertwining, and quasinilpotence -/

theorem hR_zero_mid (m : ℕ) :
    T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m (T.hK.stages p m).T) (T.R m) := by
  have hV : (T.hK.seqRecord p).V = fun _ => 0 :=
    funext fun k => (T.hK.outs p k).V_eq_zero
  intro k hk x
  have h := T.hR m k hk x
  rwa [hV] at h

/-- The lifted level-`m` operator `Rhat_m : Z →L[ℂ] W₁`. -/
def Rhat_m (m : ℕ) : Z →L[ℂ] WithLp p (Z × SeqLp 1) := T.Rhat m (T.R m)

/-- The level-`m` operator on `X = WithLp p (Z × Y)`. -/
def R_X (m : ℕ) : WithLp p (Z × Y) →L[ℂ] WithLp p (Z × Y) :=
  T.W.Φ.comp ((T.Rhat_m m).comp T.W.Ψ)

theorem Rhat_m_zero : T.Rhat_m 0 = 0 := by
  ext w
  apply T.W.J₁₂_injective
  rw [zero_apply, map_zero, SandwichTower.Rhat_m, T.J₁₂_Rhat (T.hR_zero_mid 0)]
  have h0 : T.R 0 = 0 := by
    refine TowerEmbedding.ExtendsOp.unique T.𝔈 (T.hR_zero_mid 0) ?_
    refine TowerEmbedding.ExtendsOp.congr T.𝔈 (N := 0) (A := fun _ => 0)
      (fun _ _ _ => by simp) (fun k _ => ?_)
    have hT0 : (T.hK.stages p 0).T = (0 : (T.hK.tower p).E 0 →L[ℂ] (T.hK.tower p).E 0) := rfl
    rw [hT0]
    induction k with
    | zero => rw [SeqTower.iterDiag_self]
    | succ k ih =>
      rw [SeqTower.iterDiag_succ _ _ _ (Nat.zero_le k), ih (Nat.zero_le k)]
      ext z
      rw [SeqStep.diag_apply, zero_apply, zero_apply, zero_apply, SeqStep.tri_zero]
      rfl
  rw [h0]; rfl

theorem norm_Rhat_succ_sub_le_θ (m : ℕ) :
    ‖T.Rhat_m (m + 1) - T.Rhat_m m‖ ≤ (B.Λ (m + 1) + 2) * (T.hK.outs p m).θ := by
  let T1 : (T.hK.tower p).E (m + 1) →L[ℂ] (T.hK.tower p).E (m + 1) := (T.hK.stages p (m + 1)).T
  let D0 : (T.hK.tower p).E (m + 1) →L[ℂ] (T.hK.tower p).E (m + 1) :=
    ((T.hK.tower p).step m).diag (T.hK.stages p m).T 0 (T.hK.stages p m).T
  have h1 : T.𝔈.ExtendsOp (m + 1) ((T.hK.tower p).iterDiag (fun _ => 0) (m + 1) D0) (T.R m) :=
    TowerEmbedding.ExtendsOp.congr T.𝔈
      (TowerEmbedding.ExtendsOp.mono T.𝔈 (T.hR_zero_mid m) (Nat.le_succ m))
      fun k hk => (T.hK.tower p).iterDiag_succ_base _ _ hk
  have hdiff : T.𝔈.ExtendsOp (m + 1)
      ((T.hK.tower p).iterDiag (fun _ => 0) (m + 1) (T1 - D0)) (T.R (m + 1) - T.R m) :=
    TowerEmbedding.ExtendsOp.congr T.𝔈
      (TowerEmbedding.ExtendsOp.sub T.𝔈 (T.hR_zero_mid (m + 1)) h1)
      fun k _ => ((T.hK.tower p).iterDiag_sub _ _ _ k).symm
  have heq : T.Rhat_m (m + 1) - T.Rhat_m m = T.Rhat (m + 1) (T.R (m + 1) - T.R m) := by
    ext w
    apply T.W.J₁₂_injective
    rw [sub_apply, map_sub, SandwichTower.Rhat_m, SandwichTower.Rhat_m,
      T.J₁₂_Rhat (T.hR_zero_mid (m + 1)), T.J₁₂_Rhat (T.hR_zero_mid m), T.J₁₂_Rhat hdiff, sub_apply]
  rw [heq]
  have hinc : ‖T1 - D0‖ ≤ (T.hK.outs p m).θ := by
    have h := (T.hK.outs p m).inc
    rwa [(T.hK.outs p m).V_eq_zero] at h
  have hinc_ny : ∀ y, (T.hK.tower p).ny (m + 1) ((T1 - D0) y) ≤
      (T.hK.outs p m).θ * (T.hK.tower p).ny (m + 1) y := by
    intro y
    have h := (T.hK.outs p m).inc_ny y
    rwa [(T.hK.outs p m).V_eq_zero] at h
  have hθ0 : 0 ≤ (T.hK.outs p m).θ := (norm_nonneg _).trans hinc
  have hbd := T.norm_Rhat_le hdiff hθ0 hθ0 hinc hinc_ny
  linarith

theorem norm_Rhat_succ_sub_le (m : ℕ) :
    ‖T.Rhat_m (m + 1) - T.Rhat_m m‖ ≤ (1 / 2 : ℝ) ^ (m + 2) * (T.hK.outs p m).r := by
  have hθ_t := T.hK.θ_tight_le p m m le_rfl
  change (T.hK.outs p m).θ ≤ B.τ m * (1 / 2) ^ (m + 2) * (T.hK.outs p m).r at hθ_t
  calc ‖T.Rhat_m (m + 1) - T.Rhat_m m‖
      ≤ (B.Λ (m + 1) + 2) * (T.hK.outs p m).θ := T.norm_Rhat_succ_sub_le_θ m
    _ ≤ (B.Λ (m + 1) + 2) * (B.τ m * (1 / 2) ^ (m + 2) * (T.hK.outs p m).r) :=
        mul_le_mul_of_nonneg_left hθ_t (by linarith [B.one_le_Λ (m + 1)])
    _ = ((B.Λ (m + 1) + 2) * B.τ m) * ((1 / 2) ^ (m + 2) * (T.hK.outs p m).r) := by ring
    _ = (1 / 2) ^ (m + 2) * (T.hK.outs p m).r := by rw [B.Λ_add_two_mul_τ m, one_mul]

theorem norm_Rhat_succ_sub_le_of_le {i m : ℕ} (hi : i ≤ m) :
    ‖T.Rhat_m (m + 1) - T.Rhat_m m‖ ≤ (1 / 2 : ℝ) ^ (m + 2) * (T.hK.outs p i).r := by
  have hθ_t := T.hK.θ_tight_le p m i hi
  change (T.hK.outs p m).θ ≤ B.τ m * (1 / 2) ^ (m + 2) * (T.hK.outs p i).r at hθ_t
  calc ‖T.Rhat_m (m + 1) - T.Rhat_m m‖
      ≤ (B.Λ (m + 1) + 2) * (T.hK.outs p m).θ := T.norm_Rhat_succ_sub_le_θ m
    _ ≤ (B.Λ (m + 1) + 2) * (B.τ m * (1 / 2) ^ (m + 2) * (T.hK.outs p i).r) :=
        mul_le_mul_of_nonneg_left hθ_t (by linarith [B.one_le_Λ (m + 1)])
    _ = ((B.Λ (m + 1) + 2) * B.τ m) * ((1 / 2) ^ (m + 2) * (T.hK.outs p i).r) := by ring
    _ = (1 / 2) ^ (m + 2) * (T.hK.outs p i).r := by rw [B.Λ_add_two_mul_τ m, one_mul]

theorem norm_Rhat_succ_sub_le_one (m : ℕ) :
    ‖T.Rhat_m (m + 1) - T.Rhat_m m‖ ≤ (1 / 2 : ℝ) ^ (m + 2) := by
  have hθ_t := T.hK.θ_tight_le_one p m
  change (T.hK.outs p m).θ ≤ B.τ m * (1 / 2) ^ (m + 2) at hθ_t
  calc ‖T.Rhat_m (m + 1) - T.Rhat_m m‖
      ≤ (B.Λ (m + 1) + 2) * (T.hK.outs p m).θ := T.norm_Rhat_succ_sub_le_θ m
    _ ≤ (B.Λ (m + 1) + 2) * (B.τ m * (1 / 2) ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left hθ_t (by linarith [B.one_le_Λ (m + 1)])
    _ = ((B.Λ (m + 1) + 2) * B.τ m) * (1 / 2) ^ (m + 2) := by ring
    _ = (1 / 2) ^ (m + 2) := by rw [B.Λ_add_two_mul_τ m, one_mul]

theorem cauchySeq_Rhat_m : CauchySeq T.Rhat_m := by
  refine cauchySeq_of_le_geometric_two (C := 1 / 2) fun m => ?_
  rw [dist_eq_norm, norm_sub_rev]
  refine (T.norm_Rhat_succ_sub_le_one m).trans (le_of_eq ?_)
  rw [one_div, inv_pow]; field_simp; ring

/-- The limit operator `Qhat : Z →L[ℂ] W₁`. -/
def Qhat : Z →L[ℂ] WithLp p (Z × SeqLp 1) :=
  Classical.choose (cauchySeq_tendsto_of_complete T.cauchySeq_Rhat_m)

theorem tendsto_Rhat_m : Tendsto T.Rhat_m atTop (𝓝 T.Qhat) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete T.cauchySeq_Rhat_m)

/-- The limit operator `Q_X = Φ ∘ Qhat ∘ Ψ` on `X = WithLp p (Z × Y)`. -/
def Q_X : WithLp p (Z × Y) →L[ℂ] WithLp p (Z × Y) :=
  T.W.Φ.comp (T.Qhat.comp T.W.Ψ)

theorem J₁₂_comp_Qhat : T.W.J₁₂.comp T.Qhat = T.Q_W := by
  have h1 : Tendsto (fun m => T.W.J₁₂.comp (T.Rhat_m m)) atTop (𝓝 (T.W.J₁₂.comp T.Qhat)) :=
    ((ContinuousLinearMap.compL ℂ Z _ Z T.W.J₁₂).continuous.tendsto T.Qhat).comp T.tendsto_Rhat_m
  have h2 : (fun m => T.W.J₁₂.comp (T.Rhat_m m)) = T.R := funext fun m =>
    ContinuousLinearMap.ext fun w => T.J₁₂_Rhat (T.hR_zero_mid m) w
  rw [h2] at h1
  exact tendsto_nhds_unique h1 T.hQ_W

theorem norm_Qhat_sub_Rhat_le_mul (m : ℕ) :
    ‖T.Qhat - T.Rhat_m m‖ ≤ (T.hK.outs p m).r * (1 / 2 : ℝ) ^ (m + 1) := by
  have key := dist_le_of_forall_dist_succ_le T.tendsto_Rhat_m (m := m) (c := (T.hK.outs p m).r)
    fun k hk => by
      rw [dist_eq_norm, norm_sub_rev, mul_comm]
      exact T.norm_Rhat_succ_sub_le_of_le hk
  rwa [dist_eq_norm, norm_sub_rev] at key

theorem norm_Qhat_sub_Rhat_le (m : ℕ) : ‖T.Qhat - T.Rhat_m m‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  have key := dist_le_of_forall_dist_succ_le T.tendsto_Rhat_m (m := m) (c := 1) fun k _ => by
    rw [dist_eq_norm, norm_sub_rev, one_mul]
    exact T.norm_Rhat_succ_sub_le_one k
  rwa [dist_eq_norm, norm_sub_rev, one_mul] at key

theorem norm_Qhat_le : ‖T.Qhat‖ ≤ 1 / 2 := by
  have h := T.norm_Qhat_sub_Rhat_le 0
  rw [T.Rhat_m_zero, sub_zero, pow_one] at h
  exact h

theorem norm_Rhat_m_le (m : ℕ) : ‖T.Rhat_m m‖ ≤ 1 / 2 := by
  induction m with
  | zero => rw [T.Rhat_m_zero, norm_zero]; norm_num
  | succ m _ =>
    have hsum : ‖T.Rhat_m (m + 1)‖ ≤ ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (k + 2) := by
      have htel : T.Rhat_m (m + 1) = ∑ k ∈ Finset.range (m + 1), (T.Rhat_m (k + 1) - T.Rhat_m k) := by
        rw [Finset.sum_range_sub, T.Rhat_m_zero, sub_zero]
      rw [htel]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => T.norm_Rhat_succ_sub_le_one k)
    have hgeom : ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 2 := by
      have h1 : ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (k + 2) =
          (1 / 4 : ℝ) * ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; norm_num; ring
      rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hdiv : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ (m + 1) - 1) / (1 / 2 - 1)) =
          (1 - (1 / 2 : ℝ) ^ (m + 1)) / 2 := by ring
      rw [hdiv]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
      linarith
    exact hsum.trans hgeom

theorem norm_Q_X_le : ‖T.Q_X‖ ≤ 1 / 2 := by
  calc ‖T.Q_X‖ ≤ ‖T.W.Φ‖ * ‖T.Qhat.comp T.W.Ψ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖T.Qhat‖ * ‖T.W.Ψ‖) :=
        mul_le_mul T.W.norm_Φ_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * ((1 / 2) * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul T.norm_Qhat_le T.W.norm_Ψ_le (norm_nonneg _) (by norm_num))
          zero_le_one
    _ = 1 / 2 := by ring

theorem norm_R_X_le (m : ℕ) : ‖T.R_X m‖ ≤ 1 / 2 := by
  calc ‖T.R_X m‖ ≤ ‖T.W.Φ‖ * ‖(T.Rhat_m m).comp T.W.Ψ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖T.Rhat_m m‖ * ‖T.W.Ψ‖) :=
        mul_le_mul T.W.norm_Φ_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * ((1 / 2) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (T.norm_Rhat_m_le m) T.W.norm_Ψ_le (norm_nonneg _) (by norm_num)) zero_le_one
    _ = 1 / 2 := by ring

theorem norm_Q_X_sub_R_X_le_mul (m : ℕ) :
    ‖T.Q_X - T.R_X m‖ ≤ (T.hK.outs p m).r * (1 / 2 : ℝ) ^ (m + 1) := by
  have heq : T.Q_X - T.R_X m = T.W.Φ.comp ((T.Qhat - T.Rhat_m m).comp T.W.Ψ) := by
    ext x; simp [Q_X, R_X]
  rw [heq]
  calc ‖T.W.Φ.comp ((T.Qhat - T.Rhat_m m).comp T.W.Ψ)‖
      ≤ ‖T.W.Φ‖ * ‖(T.Qhat - T.Rhat_m m).comp T.W.Ψ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖T.Qhat - T.Rhat_m m‖ * ‖T.W.Ψ‖) :=
        mul_le_mul T.W.norm_Φ_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * ((T.hK.outs p m).r * (1 / 2 : ℝ) ^ (m + 1) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (T.norm_Qhat_sub_Rhat_le_mul m) T.W.norm_Ψ_le (norm_nonneg _)
            (by have := (T.hK.outs p m).r_pos; positivity)) zero_le_one
    _ = (T.hK.outs p m).r * (1 / 2 : ℝ) ^ (m + 1) := by ring

theorem norm_Q_X_sub_R_X_le (m : ℕ) : ‖T.Q_X - T.R_X m‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  have heq : T.Q_X - T.R_X m = T.W.Φ.comp ((T.Qhat - T.Rhat_m m).comp T.W.Ψ) := by
    ext x; simp [Q_X, R_X]
  rw [heq]
  calc ‖T.W.Φ.comp ((T.Qhat - T.Rhat_m m).comp T.W.Ψ)‖
      ≤ ‖T.W.Φ‖ * ‖(T.Qhat - T.Rhat_m m).comp T.W.Ψ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖T.Qhat - T.Rhat_m m‖ * ‖T.W.Ψ‖) :=
        mul_le_mul T.W.norm_Φ_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * ((1 / 2 : ℝ) ^ (m + 1) * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (T.norm_Qhat_sub_Rhat_le m) T.W.norm_Ψ_le (norm_nonneg _) (by positivity))
          zero_le_one
    _ = (1 / 2 : ℝ) ^ (m + 1) := by ring

/-- Algebraic intertwining for any `R` extending `iterDiag 0 m A` and any polynomial `P` with
`P(0) = 0`: `P(Φ ∘ Rhat m R ∘ Ψ) = Φ ∘ Rhat m (P(R)) ∘ Ψ`. -/
theorem aeval_sandwich_eq {m : ℕ} {A : (T.hK.tower p).E m →L[ℂ] (T.hK.tower p).E m}
    {R : Z →L[ℂ] Z} (hR : T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m A) R)
    (P : ℂ[X]) (hP : P.coeff 0 = 0) :
    aeval (T.W.Φ.comp ((T.Rhat m R).comp T.W.Ψ)) P =
      T.W.Φ.comp ((T.Rhat m (aeval R P)).comp T.W.Ψ) := by
  have hPR : ∀ Q : ℂ[X], Q.coeff 0 = 0 →
      T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m (aeval A Q)) (aeval R Q) := by
    intro Q hQ
    refine TowerEmbedding.ExtendsOp.congr T.𝔈 (TowerEmbedding.ExtendsOp.aeval T.𝔈 hR Q) fun k hk => ?_
    rw [(T.hK.tower p).aeval_iterDiag _ _ _ k hk]
    have h0 : ∀ j, aeval (0 : (T.hK.tower p).M j →L[ℂ] (T.hK.tower p).M j) Q = 0 := fun j => by
      rw [← coeff_zero_eq_aeval_zero', hQ, map_zero]
    simp_rw [h0]
  have hpow : ∀ n : ℕ, (T.W.Φ.comp ((T.Rhat m R).comp T.W.Ψ)) ^ (n + 1) =
      T.W.Φ.comp ((T.Rhat m (R ^ (n + 1))).comp T.W.Ψ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ih]
      ext x
      have hRn : T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m (A ^ (n + 1)))
          (R ^ (n + 1)) := by
        simpa [aeval_X_pow] using hPR (X ^ (n + 1)) (by simp [coeff_X_pow])
      have hRn1 : T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m (A ^ (n + 2)))
          (R ^ (n + 2)) := by
        simpa [aeval_X_pow] using hPR (X ^ (n + 2)) (by simp [coeff_X_pow])
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
      congr 1
      apply T.W.J₁₂_injective
      have hJ : T.W.Ψ (T.W.Φ (T.Rhat m (R ^ (n + 1)) (T.W.Ψ x))) =
          T.W.J₁₂ (T.Rhat m (R ^ (n + 1)) (T.W.Ψ x)) := rfl
      rw [hJ, T.J₁₂_Rhat hR, T.J₁₂_Rhat hRn, T.J₁₂_Rhat hRn1]
      symm
      rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ', mul_apply_eq_comp]
  rw [aeval_eq_sum_range, Finset.sum_range_succ', hP, zero_smul, add_zero]
  ext x
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
  have hterm : ∑ k ∈ Finset.range P.natDegree,
        P.coeff (k + 1) • ((T.W.Φ.comp ((T.Rhat m R).comp T.W.Ψ)) ^ (k + 1)) x =
      T.W.Φ (∑ k ∈ Finset.range P.natDegree,
        P.coeff (k + 1) • T.Rhat m (R ^ (k + 1)) (T.W.Ψ x)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpow k, map_smul]; rfl
  rw [hterm]
  congr 1
  apply T.W.J₁₂_injective
  rw [map_sum, T.J₁₂_Rhat (hPR P hP)]
  have hsum_R : aeval R P (T.W.Ψ x) =
      ∑ k ∈ Finset.range P.natDegree, P.coeff (k + 1) • (R ^ (k + 1)) (T.W.Ψ x) := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ', hP, zero_smul, add_zero]
    simp only [sum_apply, smul_apply]
  rw [hsum_R]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hRk : T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m (A ^ (k + 1)))
      (R ^ (k + 1)) := by
    simpa [aeval_X_pow] using hPR (X ^ (k + 1)) (by simp [coeff_X_pow])
  rw [map_smul, T.J₁₂_Rhat hRk]

/-- The unenlarged level-`(m+1)` operator `R'_m : Z →L[ℂ] Z` extending `iterDiag 0 (m+1) (T'ext m)`. -/
def R'_m (m : ℕ) : Z →L[ℂ] Z :=
  Classical.choose <| T.𝔈.exists_extendsOp
    ((T.hK.tower p).isCompat_iterDiag (fun _ => 0) (m + 1) (T.hK.outs p m).T'ext)
    (C := 5) fun k hk => (T.hK.tower p).norm_iterDiag_le _ _ (by norm_num)
      (T.hK.outs p m).norm_T'ext_le (T.hK.outs p m).ny_T'ext_le
      (fun _ _ => by norm_num) k hk

theorem hR'_m (m : ℕ) :
    T.𝔈.ExtendsOp (m + 1) ((T.hK.tower p).iterDiag (fun _ => 0) (m + 1) (T.hK.outs p m).T'ext)
      (T.R'_m m) :=
  Classical.choose_spec _

def R'hat_m (m : ℕ) : Z →L[ℂ] WithLp p (Z × SeqLp 1) := T.Rhat (m + 1) (T.R'_m m)

def R'_X (m : ℕ) : WithLp p (Z × Y) →L[ℂ] WithLp p (Z × Y) :=
  T.W.Φ.comp ((T.R'hat_m m).comp T.W.Ψ)

theorem norm_R'_X_le (m : ℕ) : ‖T.R'_X m‖ ≤ 1 := by
  let T1' : (T.hK.tower p).E (m + 1) →L[ℂ] (T.hK.tower p).E (m + 1) := (T.hK.outs p m).T'ext
  let D0 : (T.hK.tower p).E (m + 1) →L[ℂ] (T.hK.tower p).E (m + 1) :=
    ((T.hK.tower p).step m).diag (T.hK.stages p m).T 0 (T.hK.stages p m).T
  have h1 : T.𝔈.ExtendsOp (m + 1) ((T.hK.tower p).iterDiag (fun _ => 0) (m + 1) D0) (T.R m) :=
    TowerEmbedding.ExtendsOp.congr T.𝔈
      (TowerEmbedding.ExtendsOp.mono T.𝔈 (T.hR_zero_mid m) (Nat.le_succ m))
      fun k hk => (T.hK.tower p).iterDiag_succ_base _ _ hk
  have hdiff : T.𝔈.ExtendsOp (m + 1)
      ((T.hK.tower p).iterDiag (fun _ => 0) (m + 1) (T1' - D0)) (T.R'_m m - T.R m) :=
    TowerEmbedding.ExtendsOp.congr T.𝔈
      (TowerEmbedding.ExtendsOp.sub T.𝔈 (T.hR'_m m) h1)
      fun k _ => ((T.hK.tower p).iterDiag_sub _ _ _ k).symm
  have heq : T.R'hat_m m - T.Rhat_m m = T.Rhat (m + 1) (T.R'_m m - T.R m) := by
    ext w; apply T.W.J₁₂_injective
    rw [sub_apply, map_sub, SandwichTower.R'hat_m, SandwichTower.Rhat_m,
      T.J₁₂_Rhat (T.hR'_m m), T.J₁₂_Rhat (T.hR_zero_mid m), T.J₁₂_Rhat hdiff, sub_apply]
  have hθ0 : 0 ≤ (T.hK.outs p m).θ / 2 :=
    div_nonneg ((norm_nonneg _).trans (T.hK.outs p m).inc) zero_le_two
  have hbd := T.norm_Rhat_le hdiff hθ0 hθ0
    (T.hK.outs p m).T'ext_sub_diag (T.hK.outs p m).T'ext_sub_diag_ny
  have hθ_t := T.hK.θ_tight_le_one p m
  change (T.hK.outs p m).θ ≤ B.τ m * (1 / 2) ^ (m + 2) at hθ_t
  have hdiff_le : ‖T.R'hat_m m - T.Rhat_m m‖ ≤ 1 / 2 := by
    rw [heq]
    have hpow : ((1 : ℝ) / 2) ^ (m + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc ‖T.Rhat (m + 1) (T.R'_m m - T.R m)‖
        ≤ (B.Λ (m + 1) + 2) * ((T.hK.outs p m).θ / 2) := by linarith
      _ ≤ (B.Λ (m + 1) + 2) * (B.τ m * (1 / 2) ^ (m + 2) / 2) := by
          have : 0 ≤ B.Λ (m + 1) + 2 := by linarith [B.one_le_Λ (m + 1)]
          nlinarith
      _ = ((B.Λ (m + 1) + 2) * B.τ m) * ((1 / 2) ^ (m + 2) / 2) := by ring
      _ = (1 / 2) ^ (m + 2) / 2 := by rw [B.Λ_add_two_mul_τ m, one_mul]
      _ ≤ 1 / 2 := by linarith
  have hR'hat_le : ‖T.R'hat_m m‖ ≤ 1 := by
    have h := norm_sub_norm_le (T.R'hat_m m) (T.Rhat_m m)
    linarith [T.norm_Rhat_m_le m]
  calc ‖T.R'_X m‖ ≤ ‖T.W.Φ‖ * ‖(T.R'hat_m m).comp T.W.Ψ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖T.R'hat_m m‖ * ‖T.W.Ψ‖) :=
        mul_le_mul T.W.norm_Φ_le (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hR'hat_le T.W.norm_Ψ_le (norm_nonneg _) zero_le_one)
          zero_le_one
    _ = 1 := by ring

/-- **Proposition 3.4(iv)**: `Q_X` is quasinilpotent (`σ(Q_X) = {0}`), hence `σ(e^{i Q_X}) = {1}`. -/
theorem spectrum_Q_X : spectrum ℂ T.Q_X = {0} := by
  have : Nontrivial (WithLp p (Z × Y)) :=
    ⟨⟨WithLp.toLp p (0, B.y 0), 0, fun h => by
      have h1 : B.y 0 = 0 := congrArg (fun q : WithLp p (Z × Y) => q.snd) h
      have := B.norm_y 0; rw [h1, norm_zero] at this; norm_num at this⟩⟩
  have hspec_W : spectrum ℂ T.Q_W ⊆ {0} :=
    (T.hK.seqRecord p).spectrum_subset T.hR T.hQ_W isCompact_singleton (Set.singleton_nonempty 0)
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨spectrum.nonempty T.Q_X, fun μ hμ => ?_⟩
  by_contra hμ0
  have h1 : μ ∈ spectrum ℂ (T.Qhat.comp T.W.J₁₂) := by
    have := (spectrum_comp_eq_swap_of_ne_zero T.W.Φ (T.Qhat.comp T.W.Ψ) hμ0).1 hμ
    simpa [Sandwich.J₁₂, ContinuousLinearMap.comp_assoc] using this
  have h2 : μ ∈ spectrum ℂ T.Q_W := by
    rw [← T.J₁₂_comp_Qhat]
    exact (spectrum_comp_eq_swap_of_ne_zero T.Qhat T.W.J₁₂ hμ0).1 h1
  exact hμ0 (Set.mem_singleton_iff.1 (hspec_W h2))

theorem spectrum_exp_Q_X : spectrum ℂ (NormedSpace.exp (Complex.I • T.Q_X)) = {1} :=
  spectrum_exp_smul_eq_one T.spectrum_Q_X Complex.I

/-- Density of `Φ (⋃ m, range (ι₁ m))` in `X = WithLp p (Z × Y)`. -/
theorem dense_Φ_iUnion_ι₁ :
    Dense (⋃ m, Set.range fun x : (T.hK.tower p).E m => T.W.Φ (T.ι₁ m x)) := by
  have hdense_W1 : Dense (⋃ m, Set.range (T.ι₁ m)) := by
    have hmem_fst : ∀ j : ℕ, WithLp.toLp p (H.single j, (0 : SeqLp 1)) ∈
        ⋃ m, Set.range (T.ι₁ m) := fun j => by
      let n := T.e.symm (Sum.inl j)
      obtain ⟨m, hm⟩ := ((T.hK.initCoords p).d_tendsto.eventually_ge_atTop (n + 1)).exists
      change n + 1 ≤ T.d m at hm
      have hn : n < T.d m := by omega
      let x : (T.hK.tower p).E m :=
        WithLp.toLp p fun i : Fin (T.d m) => if (i : ℕ) = n then (1 : ℂ) else 0
      refine Set.mem_iUnion.2 ⟨m, x, ?_⟩
      apply T.W.J₁₂_injective
      rw [T.J₁₂_ι₁]
      apply T.W.S.injective
      apply withLp_prod_ext
      · refine H.ext fun j' => ?_
        rw [T.W.S_J₁₂_fst, T.W.coord_S_fst, T.coord_ι]
        change _ = H.coord j' (H.single j)
        rw [H.coord_single]
        by_cases hlt : T.e.symm (Sum.inl j') < T.d m
        · rw [dite_eq_left hlt]
          change (if T.e.symm (Sum.inl j') = n then (1 : ℂ) else 0) = if j' = j then 1 else 0
          have hiff : T.e.symm (Sum.inl j') = n ↔ j' = j :=
            ⟨fun h => Sum.inl.inj (T.e.symm.injective h), fun h => by rw [h]⟩
          simp [hiff]
        · rw [dite_eq_right hlt]
          have hne : j' ≠ j := fun h => hlt (by rwa [h])
          simp [hne]
      · refine H.ext fun k => ?_
        rw [T.W.coord_S_J₁₂_snd]
        change H.coord k (T.W.S (T.𝔈.ι m x)).snd = ((B.w k : ℝ) : ℂ) * ((0 : SeqLp 1) : ℕ → ℂ) k
        rw [lp.coeFn_zero, Pi.zero_apply, mul_zero, T.coord_S_snd_ι]
        split_ifs with hlt
        · change (if 2 * T.d k = n then (1 : ℂ) else 0) = 0
          have hne : 2 * T.d k ≠ n := fun h => by
            have := congrArg T.e h
            rw [T.e_idxY k, Equiv.apply_symm_apply] at this
            exact Sum.inr_ne_inl this
          simp [hne]
        · rfl
    have hmem_snd : ∀ k : ℕ, WithLp.toLp p ((0 : Z), lp.single 1 k (1 : ℂ)) ∈
        ⋃ m, Set.range (T.ι₁ m) := fun k => by
      have hlt : 2 * T.d k < T.d (k + 1) := (T.two_mul_d_lt_d_iff k (k + 1)).2 (Nat.lt_succ_self k)
      let x : (T.hK.tower p).E (k + 1) :=
        WithLp.toLp p fun i : Fin (T.d (k + 1)) =>
          if (i : ℕ) = 2 * T.d k then ((B.w k : ℝ) : ℂ) else 0
      refine Set.mem_iUnion.2 ⟨k + 1, x, ?_⟩
      apply T.W.J₁₂_injective
      rw [T.J₁₂_ι₁]
      apply T.W.S.injective
      apply withLp_prod_ext
      · refine H.ext fun j => ?_
        rw [T.W.S_J₁₂_fst, T.W.coord_S_fst, T.coord_ι]
        change _ = H.coord j (0 : Z)
        rw [map_zero]
        split_ifs with hj
        · change (if T.e.symm (Sum.inl j) = 2 * T.d k then ((B.w k : ℝ) : ℂ) else 0) = 0
          have hne : T.e.symm (Sum.inl j) ≠ 2 * T.d k := fun h => by
            have := congrArg T.e h
            rw [Equiv.apply_symm_apply, T.e_idxY k] at this
            exact Sum.inl_ne_inr this
          simp [hne]
        · rfl
      · refine H.ext fun k' => ?_
        rw [T.W.coord_S_J₁₂_snd]
        change H.coord k' (T.W.S (T.𝔈.ι (k + 1) x)).snd =
          ((B.w k' : ℝ) : ℂ) * ((lp.single 1 k (1 : ℂ) : SeqLp 1) : ℕ → ℂ) k'
        rw [lp.coeFn_single, Pi.single_apply, T.coord_S_snd_ι]
        by_cases hlt' : 2 * T.d k' < T.d (k + 1)
        · rw [dite_eq_left hlt']
          change (if 2 * T.d k' = 2 * T.d k then ((B.w k : ℝ) : ℂ) else 0) =
            ((B.w k' : ℝ) : ℂ) * if k' = k then 1 else 0
          have hiff : 2 * T.d k' = 2 * T.d k ↔ k' = k :=
            ⟨fun h => T.d_strictMono.injective (by omega), fun h => by rw [h]⟩
          split_ifs with h1 h2 h2
          · rw [h2, mul_one]
          · exact absurd (hiff.1 h1) h2
          · exact absurd (hiff.2 h2) h1
          · rw [mul_zero]
        · rw [dite_eq_right hlt']
          have hne : k' ≠ k := fun h => hlt' (by rwa [h])
          simp [hne]
    have hadd : ∀ u v, u ∈ (⋃ m, Set.range (T.ι₁ m)) → v ∈ (⋃ m, Set.range (T.ι₁ m)) →
        u + v ∈ (⋃ m, Set.range (T.ι₁ m)) := by
      rintro _ _ ⟨_, ⟨m₁, rfl⟩, x₁, rfl⟩ ⟨_, ⟨m₂, rfl⟩, x₂, rfl⟩
      rcases le_total m₁ m₂ with hle | hle
      · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hle
        refine Set.mem_iUnion.2 ⟨m₁ + K, Jpow (T.hK.tower p).J m₁ K x₁ + x₂, ?_⟩
        rw [map_add, T.ι₁_Jpow]
      · obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hle
        refine Set.mem_iUnion.2 ⟨m₂ + K, x₁ + Jpow (T.hK.tower p).J m₂ K x₂, ?_⟩
        rw [map_add, T.ι₁_Jpow]
    have hsmul : ∀ (c : ℂ) u, u ∈ (⋃ m, Set.range (T.ι₁ m)) →
        c • u ∈ (⋃ m, Set.range (T.ι₁ m)) := by
      rintro c _ ⟨_, ⟨m, rfl⟩, x, rfl⟩
      exact Set.mem_iUnion.2 ⟨m, c • x, map_smul _ _ _⟩
    have hzero : (0 : WithLp p (Z × SeqLp 1)) ∈ (⋃ m, Set.range (T.ι₁ m)) :=
      Set.mem_iUnion.2 ⟨0, 0, map_zero _⟩
    let Msub : Submodule ℂ (WithLp p (Z × SeqLp 1)) :=
      { carrier := ⋃ m, Set.range (T.ι₁ m)
        add_mem' := fun hu hv => hadd _ _ hu hv
        zero_mem' := hzero
        smul_mem' := fun c _ hu => hsmul c _ hu }
    rw [Metric.dense_iff]
    intro v ε hε
    obtain ⟨z', hz'_dist, hz'_span⟩ := Metric.dense_iff.1 H.dense_span_single v.fst (ε / 2)
      (half_pos hε)
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1
      (lp.hasSum_single (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) v.snd).tendsto_sum_nat
      (ε / 2) (half_pos hε)
    let c' : SeqLp 1 := ∑ k ∈ Finset.range n, lp.single 1 k (v.snd k)
    have hz'_mem : WithLp.toLp p (z', (0 : SeqLp 1)) ∈ Msub := by
      rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hz'_span
      obtain ⟨a, rfl⟩ := hz'_span
      have heq : WithLp.toLp p (a.sum fun j r => r • H.single j, (0 : SeqLp 1)) =
          ∑ j ∈ a.support, a j • WithLp.toLp p (H.single j, (0 : SeqLp 1)) := by
        rw [Finsupp.sum]
        have h0 : (0 : SeqLp 1) = ∑ _j ∈ a.support, (0 : SeqLp 1) := by simp
        conv_lhs => rw [h0]
        rw [withLp_prod_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        apply withLp_prod_ext
        · rfl
        · change (0 : SeqLp 1) = a j • (0 : SeqLp 1); simp
      rw [heq]
      exact Msub.sum_mem fun j _ => Msub.smul_mem _ (hmem_fst j)
    have hc'_mem : WithLp.toLp p ((0 : Z), c') ∈ Msub := by
      have heq : WithLp.toLp p ((0 : Z), c') =
          ∑ k ∈ Finset.range n, (v.snd k) • WithLp.toLp p ((0 : Z), lp.single 1 k (1 : ℂ)) := by
        have h0 : (0 : Z) = ∑ _k ∈ Finset.range n, (0 : Z) := by simp
        conv_lhs => rw [h0]
        rw [withLp_prod_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        apply withLp_prod_ext
        · change (0 : Z) = (v.snd k) • (0 : Z); simp
        · refine lp.ext (funext fun j => ?_)
          change (lp.single 1 k (v.snd k) : ℕ → ℂ) j =
            ((v.snd k) • (lp.single 1 k (1 : ℂ) : SeqLp 1) : ℕ → ℂ) j
          simp [lp.coeFn_single, Pi.single_apply]
      rw [heq]
      exact Msub.sum_mem fun k _ => Msub.smul_mem _ (hmem_snd k)
    refine ⟨WithLp.toLp p (z', c'), ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : WithLp.toLp p (z', c') - v = WithLp.toLp p (z' - v.fst, c' - v.snd) :=
        withLp_prod_ext rfl rfl
      rw [hsub]
      calc ‖WithLp.toLp p (z' - v.fst, c' - v.snd)‖
          ≤ ‖z' - v.fst‖ + ‖c' - v.snd‖ := norm_toLp_prod_le_add _ _
        _ < ε / 2 + ε / 2 := add_lt_add
            (by rw [Metric.mem_ball, dist_eq_norm] at hz'_dist; exact hz'_dist)
            (by simpa [c', dist_eq_norm] using hn n le_rfl)
        _ = ε := add_halves ε
    · have hsum : WithLp.toLp p (z', c') =
          WithLp.toLp p (z', (0 : SeqLp 1)) + WithLp.toLp p ((0 : Z), c') :=
        withLp_prod_ext (by change z' = z' + 0; simp) (by change c' = 0 + c'; simp)
      rw [hsum]
      exact Msub.add_mem hz'_mem hc'_mem
  have himg : (⋃ m, Set.range fun x : (T.hK.tower p).E m => T.W.Φ (T.ι₁ m x)) =
      T.W.Φ '' (⋃ m, Set.range (T.ι₁ m)) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨m, x, rfl⟩; exact ⟨T.ι₁ m x, ⟨m, x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨m, x, rfl⟩, rfl⟩; exact ⟨m, x, rfl⟩
  rw [himg, dense_iff_closure_eq]
  refine Set.eq_univ_of_subset ?_ rfl
  calc (Set.univ : Set (WithLp p (Z × Y)))
      = closure (Set.range T.W.Φ) := T.W.denseRange_Φ.closure_eq.symm
    _ = closure (T.W.Φ '' closure (⋃ m, Set.range (T.ι₁ m))) := by
        rw [hdense_W1.closure_eq, Set.image_univ]
    _ ⊆ closure (closure (T.W.Φ '' (⋃ m, Set.range (T.ι₁ m)))) :=
        closure_mono (image_closure_subset_closure_image T.W.Φ.continuous)
    _ = closure (T.W.Φ '' (⋃ m, Set.range (T.ι₁ m))) := closure_closure

end SandwichTower

end Paper2
