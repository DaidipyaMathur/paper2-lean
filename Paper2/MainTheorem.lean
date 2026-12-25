module

public import Paper2.Sandwich
public import TransitiveOperators.SeqSpace.HypTargets

/-!
# Main Theorem (Theorem 1.1): Universal Hypercyclicity on `Z × Y`

Proves:
1. Proposition 4.1 (`SandwichTower.isTransitive_Q_X`): `Q_X` is transitive on `WithLp p (Z × Y)`.
2. Proposition 4.2 (`SandwichTower.norm_exp_Q_X_le`, `SandwichTower.mem_closure_orbit_Q_X`):
   uniformly bounded exponential returns of `exp (i Q_X)` onto every Gaussian polynomial translate
   `x + P(Q_X) x`, yielding `HasHypercyclicExponential (WithLp p (Z × Y))`.
3. Similarity invariance `HasHypercyclicExponential.of_equiv` across any `ContinuousLinearEquiv`.
4. Finite-dimensional `Y` absorption (`SeqLp p × Y ≃L[ℂ] SeqLp p`, `C0 × Y ≃L[ℂ] C0`).
5. **Theorem 1.1**:
   * `hasHypercyclicExponential_seqLp_prod`: for every `1 ≤ p < ∞` and every separable complex
     Banach space `Y`, `HasHypercyclicExponential (SeqLp p × Y)`.
   * `hasHypercyclicExponential_c0_prod`: for every separable complex Banach space `Y`,
     `HasHypercyclicExponential (C0 × Y)`.
   * `hasHypercyclicExponential_of_complemented_seqLp` and
     `hasHypercyclicExponential_of_complemented_c0`: any separable complex Banach space containing
     a complemented copy of `ℓ^p` (`1 ≤ p < ∞`) or `c₀` satisfies `HasHypercyclicExponential`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial
open scoped ENNReal NNReal

namespace Paper2

open TransitiveOperators

/-! ### Auxiliary helpers for `PiLp` bounds and auxiliary-norm polynomial bounds -/

section Helpers

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem toReal_pos_of_ne_top_p (hp : p ≠ ⊤) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp

private theorem norm_toLp_le_of_abs_le_p {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (h : ∀ i, |f i| ≤ |g i|) :
    ‖(WithLp.toLp p f : PiLp p (fun _ : ι => ℝ))‖ ≤
      ‖(WithLp.toLp p g : PiLp p (fun _ : ι => ℝ))‖ := by
  rcases eq_or_ne p ⊤ with rfl | hp
  · rw [PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    simpa [Real.norm_eq_abs] using (h i).trans (by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp ⊤ g) i)
  · have hP := toReal_pos_of_ne_top_p hp
    rw [PiLp.norm_eq_sum hP, PiLp.norm_eq_sum hP]
    simp only [Real.norm_eq_abs]
    exact Real.rpow_le_rpow (by positivity)
      (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) (h i) hP.le) (by positivity)

private theorem norm_toLp_mul_p {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) (g : ι → ℝ) :
    ‖(WithLp.toLp p (fun i => c * g i) : PiLp p (fun _ : ι => ℝ))‖ =
      c * ‖(WithLp.toLp p g : PiLp p (fun _ : ι => ℝ))‖ := by
  have h : (fun i => c * g i) = c • g := rfl
  rw [h, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem sum_Icc_eq_sum_range_p (g : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Icc N (2 * N), g m = ∑ i ∈ Finset.range (N + 1), g (N + i) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show 2 * N + 1 - N = N + 1 by omega]

private theorem ny_aeval_le_sum_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : E ≃L[ℂ] E) {A : E →L[ℂ] E} {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ y, ‖G (A y)‖ ≤ C * ‖G y‖) (P : ℂ[X]) (y : E) :
    ‖G (aeval A P y)‖ ≤ (∑ k ∈ P.support, ‖P.coeff k‖ * C ^ k) * ‖G y‖ := by
  have hpow : ∀ k : ℕ, ∀ z, ‖G ((A ^ k) z)‖ ≤ C ^ k * ‖G z‖ := fun k => by
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ', mul_apply_eq_comp]
      calc ‖G (A ((A ^ k) z))‖ ≤ C * ‖G ((A ^ k) z)‖ := hA _
        _ ≤ C * (C ^ k * ‖G z‖) := mul_le_mul_of_nonneg_left (ih z) hC
        _ = C ^ (k + 1) * ‖G z‖ := by rw [pow_succ']; ring
  rw [aeval_eq_sum_range, sum_apply, map_sum]
  calc ‖∑ k ∈ Finset.range (P.natDegree + 1), G ((P.coeff k • A ^ k) y)‖
      ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖G ((P.coeff k • A ^ k) y)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖ * C ^ k * ‖G y‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [smul_apply, map_smul, norm_smul]
        calc ‖P.coeff k‖ * ‖G ((A ^ k) y)‖
            ≤ ‖P.coeff k‖ * (C ^ k * ‖G y‖) :=
              mul_le_mul_of_nonneg_left (hpow k y) (norm_nonneg _)
          _ = ‖P.coeff k‖ * C ^ k * ‖G y‖ := by ring
    _ = (∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖ * C ^ k) * ‖G y‖ :=
        (Finset.sum_mul _ _ _).symm
    _ = (∑ k ∈ P.support, ‖P.coeff k‖ * C ^ k) * ‖G y‖ := by
        congr 1
        refine (Finset.sum_subset (fun k hk =>
          Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk)))
          fun k _ hk => ?_).symm
        rw [Polynomial.notMem_support_iff.1 hk, norm_zero, zero_mul]

private theorem sum_coeff_pow_le_powBound (P : ℂ[X]) :
    ∑ k ∈ P.support, ‖P.coeff k‖ * (5 : ℝ) ^ k ≤ powBound 5 P := by
  rw [powBound]
  linarith [le_max_left (∑ k ∈ P.support, ‖P.coeff k‖ * (5 : ℝ) ^ k) (Cpow + 1)]

private theorem norm_aeval_le_powBound_of_norm_le_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {A : E →L[ℂ] E} (hA : ‖A‖ ≤ 1) (P : ℂ[X]) :
    ‖aeval A P‖ ≤ powBound 5 P := by
  have h5 : ‖A‖ ≤ 5 := hA.trans (by norm_num)
  exact (norm_aeval_le_sum_coeff h5 P).trans (sum_coeff_pow_le_powBound P)

end Helpers

/-! ### Proposition 4.1: Transitivity of `Q_X` -/

namespace SandwichTower

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {α ω : ℕ → ℝ} {Z Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  {H : SeqHost p Z} {B : MarkushevichBasis Y}
  (T : SandwichTower p α ω Z Y H B)

private theorem lipC_nonneg_T (N K : ℕ) : 0 ≤ (T.hK.seqRecord p).lipC N K := by
  rw [SeqRecord.lipC]
  have h1 := pw_nonneg p (inv_nonneg.2 (kapW_pos (T.hK.tower p).α_pos (T.hK.tower p).α_lt_one N).le)
  have h2 := (T.hK.tower p).ny_nonneg N (T.hK.b p N)
  have h3 : 0 ≤ ∑ i ∈ Finset.range K, (T.hK.seqRecord p).ε (N + i + 1) :=
    Finset.sum_nonneg fun i _ => (T.hK.seqRecord p).ε_nonneg _
  exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two h1) h2) h3

private theorem lipC_mono_T (N : ℕ) {i K : ℕ} (h : i ≤ K) :
    (T.hK.seqRecord p).lipC N i ≤ (T.hK.seqRecord p).lipC N K :=
  add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      fun _ _ _ => (T.hK.seqRecord p).ε_nonneg _)

private theorem extendsOp_aeval_iterDiag_zero {m : ℕ}
    {A : (T.hK.tower p).E m →L[ℂ] (T.hK.tower p).E m}
    {R : Z →L[ℂ] Z}
    (hR : T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m A) R)
    (Q : ℂ[X]) (hQ : Q.coeff 0 = 0) :
    T.𝔈.ExtendsOp m ((T.hK.tower p).iterDiag (fun _ => 0) m (aeval A Q)) (aeval R Q) := by
  refine TowerEmbedding.ExtendsOp.congr T.𝔈 (TowerEmbedding.ExtendsOp.aeval T.𝔈 hR Q) fun k hk => ?_
  rw [(T.hK.tower p).aeval_iterDiag _ _ _ k hk]
  have h0 : ∀ j, aeval (0 : (T.hK.tower p).M j →L[ℂ] (T.hK.tower p).M j) Q = 0 := fun j => by
    rw [← coeff_zero_eq_aeval_zero', hQ, map_zero]
  simp_rw [h0]

/-- Step 1 of Proposition 4.1: the orbit estimate in `X`-norm. -/
theorem tendsto_infDist_F_X (N : ℕ) (x : WithLp p (Z × Y)) :
    Tendsto (fun K => Metric.infDist
        (T.W.Φ (T.ι₁ (N + K) (T.hK.F p N K (T.π.π (N + K) (T.W.Ψ x)))))
        (cyclicSubspace T.Q_X x : Set (WithLp p (Z × Y))))
      atTop (𝓝 0) := by
  set w := T.W.Ψ x with hw_def
  obtain ⟨Mb, hMb⟩ := (T.hK.seqRecord p).mod N
  set C := max Mb 1 with hC_def
  have hC0 : 0 ≤ C := le_max_of_le_right zero_le_one
  have hbound : ∀ K, ‖w‖ ≤ ((N + K : ℕ) : ℝ) + 1 →
      Metric.infDist
        (T.W.Φ (T.ι₁ (N + K) (T.hK.F p N K (T.π.π (N + K) w))))
        (cyclicSubspace T.Q_X x : Set (WithLp p (Z × Y))) ≤
        ((1 / 2 : ℝ) ^ (N + K) / 2) * ‖x‖ + C * ‖w - T.𝔈.ι (N + K) (T.π.π (N + K) w)‖ := by
    intro K hK
    obtain ⟨g, hg0, hgz, hgY, -, hglip⟩ :=
      hMb K (T.π.π (N + K) w) ((T.π.norm_le (N + K) w).trans hK)
    let TNK : (T.hK.tower p).E (N + K) →L[ℂ] (T.hK.tower p).E (N + K) := (T.hK.stages p (N + K)).T
    have hgR : T.𝔈.ExtendsOp (N + K)
        ((T.hK.tower p).iterDiag (fun _ => 0) (N + K) (aeval TNK g))
        (aeval (T.R (N + K)) g) :=
      T.extendsOp_aeval_iterDiag_zero (A := TNK) (T.hR_zero_mid (N + K)) g hg0
    have hgRX : aeval (T.R_X (N + K)) g x =
        T.W.Φ (T.Rhat (N + K) (aeval (T.R (N + K)) g) w) := by
      have h := T.aeval_sandwich_eq (T.hR_zero_mid (N + K)) g hg0
      exact congrArg (fun op : WithLp p (Z × Y) →L[ℂ] WithLp p (Z × Y) => op x) h
    have hgz' : aeval TNK g (T.π.π (N + K) w) = T.hK.F p N K (T.π.π (N + K) w) := hgz
    have hhead : T.Rhat (N + K) (aeval (T.R (N + K)) g) (T.𝔈.ι (N + K) (T.π.π (N + K) w)) =
        T.ι₁ (N + K) (T.hK.F p N K (T.π.π (N + K) w)) := by
      rw [T.Rhat_ι hgR, hgz']
    have htail : ‖T.W.Φ (T.Rhat (N + K) (aeval (T.R (N + K)) g)
        (w - T.𝔈.ι (N + K) (T.π.π (N + K) w)))‖ ≤
        C * ‖w - T.𝔈.ι (N + K) (T.π.π (N + K) w)‖ := by
      refine (T.W.norm_Φ_apply_le _).trans ?_
      exact T.norm_Rhat_tail_le hgR hC0
        (fun y => (hgY y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          ((T.hK.tower p).ny_nonneg _ _))) w
    have hTR : ‖aeval T.Q_X g - aeval (T.R_X (N + K)) g‖ ≤ (1 / 2 : ℝ) ^ (N + K) / 2 := by
      have hQ6 : ‖T.Q_X‖ ≤ 5 + 1 := T.norm_Q_X_le.trans (by norm_num)
      have hR6 : ‖T.R_X (N + K)‖ ≤ 5 + 1 := (T.norm_R_X_le (N + K)).trans (by norm_num)
      have hlip0 := lipConst_nonneg g (show (0 : ℝ) ≤ 5 + 1 by norm_num)
      refine (norm_aeval_sub_aeval_le g hQ6 hR6).trans (le_trans ?_ hglip)
      refine mul_le_mul_of_nonneg_left ((T.norm_Q_X_sub_R_X_le_mul (N + K)).trans ?_) hlip0
      have hr0 := (T.hK.outs p (N + K)).r_pos
      have h12 : ((1 : ℝ) / 2) ^ (N + K + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact mul_le_of_le_one_right hr0.le h12
    refine (Metric.infDist_le_dist_of_mem (aeval_mem_cyclicSubspace T.Q_X x g)).trans ?_
    rw [dist_eq_norm]
    have hsplit : T.W.Φ (T.ι₁ (N + K) (T.hK.F p N K (T.π.π (N + K) w))) - aeval T.Q_X g x =
        -((aeval T.Q_X g - aeval (T.R_X (N + K)) g) x) -
          T.W.Φ (T.Rhat (N + K) (aeval (T.R (N + K)) g)
            (w - T.𝔈.ι (N + K) (T.π.π (N + K) w))) := by
      rw [map_sub, map_sub, hhead, sub_apply, hgRX]
      abel
    rw [hsplit]
    refine (norm_sub_le _ _).trans (add_le_add ?_ htail)
    rw [norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hTR (norm_nonneg _))
  have hNK : Tendsto (fun K => N + K) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
  have hlim : Tendsto (fun K => ((1 / 2 : ℝ) ^ (N + K) / 2) * ‖x‖ +
      C * ‖w - T.𝔈.ι (N + K) (T.π.π (N + K) w)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K => ((1 / 2 : ℝ) ^ (N + K) / 2)) atTop (𝓝 0) := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).div_const 2).comp hNK
      rw [zero_div] at h
      exact h
    have h2 : Tendsto (fun K => ‖w - T.𝔈.ι (N + K) (T.π.π (N + K) w)‖) atTop (𝓝 0) := by
      have := tendsto_iff_norm_sub_tendsto_zero.1 ((T.π.tendsto w).comp hNK)
      simpa [norm_sub_rev] using this
    simpa using (h1.mul_const ‖x‖).add (h2.const_mul C)
  refine squeeze_zero' (Eventually.of_forall fun _ => Metric.infDist_nonneg) ?_ hlim
  have hρ : Tendsto (fun K => ((N + K : ℕ) : ℝ) + 1) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).comp hNK
  filter_upwards [hρ.eventually_ge_atTop ‖w‖] with K hK
  exact hbound K hK

-- Telescoping components for Step 2 of Proposition 4.1
private def phiX (N : ℕ) (w : Z) (i : ℕ) : ℝ :=
  cutoff ((T.hK.tower p).ny N ((T.hK.tower p).down N i
    (((T.hK.tower p).step (N + i)).fst (T.π.π (N + i + 1) w))))

private def cfX (N : ℕ) (w : Z) (i : ℕ) : ℂ :=
  if i ≤ N then ((lamW α N (N + i) * T.phiX N w i : ℝ) : ℂ) else 0

private def tvX (N : ℕ) (w : Z) (i : ℕ) : (T.hK.tower p).E (N + i) :=
  T.hK.F p N i (((T.hK.tower p).step (N + i)).fst (T.π.π (N + i + 1) w)) -
    T.hK.F p N i (T.π.π (N + i) w)

private def twX (N : ℕ) (w : Z) (i : ℕ) : (T.hK.tower p).E (N + i) :=
  T.cfX N w i • Jpow (T.hK.tower p).J N i (T.hK.b p N)

private def terrX (N : ℕ) (w : Z) (i : ℕ) : (T.hK.tower p).E (N + i + 1) :=
  T.hK.F p N (i + 1) (T.π.π (N + i + 1) w) -
    ((T.hK.tower p).step (N + i)).dmap (T.hK.F p N i) (T.π.π (N + i + 1) w) -
    (T.hK.tower p).grpH (T.hK.b p) N i (T.π.π (N + i + 1) w)

private theorem ι₁_F_eq (N : ℕ) (w : Z) (K : ℕ) :
    T.ι₁ (N + K) (T.hK.F p N K (T.π.π (N + K) w)) =
      ∑ i ∈ Finset.range K, T.ι₁ (N + i + 1) (T.terrX N w i) +
        T.ι₁ (N + K) ((T.hK.tower p).blockSum N (T.tvX N w) K) +
        (∑ i ∈ Finset.range K, T.cfX N w i) • T.ι₁ N (T.hK.b p N) -
        T.ι₁ (N + K) ((T.hK.tower p).blockSum N (T.twX N w) K) := by
  induction K with
  | zero =>
    rw [T.hK.F_zero p, map_zero, Finset.sum_range_zero, Finset.sum_range_zero, zero_smul]
    show (0 : WithLp p (Z × SeqLp 1)) = 0 + T.ι₁ (N + 0) 0 + 0 - T.ι₁ (N + 0) 0
    simp
  | succ K ih =>
    have hz : ((T.hK.tower p).step (N + K)).lst (T.π.π (N + K + 1) w) = T.π.π (N + K) w :=
      T.π.lst_π _ w
    have hF : T.hK.F p N (K + 1) (T.π.π (N + K + 1) w) =
        ((T.hK.tower p).step (N + K)).dmap (T.hK.F p N K) (T.π.π (N + K + 1) w) +
          (T.hK.tower p).grpH (T.hK.b p) N K (T.π.π (N + K + 1) w) + T.terrX N w K := by
      simp only [terrX]; abel
    have hdmap : ((T.hK.tower p).step (N + K)).dmap (T.hK.F p N K) (T.π.π (N + K + 1) w) =
        (T.hK.tower p).J (N + K) (T.hK.F p N K (T.π.π (N + K) w)) +
          ((T.hK.tower p).step (N + K)).tri (T.tvX N w K) 0 0 := by
      rw [SeqStep.dmap, SeqTower.J_apply, ← SeqStep.tri_add, hz, tvX]
      simp [add_sub_cancel]
    have hD : T.ι₁ (N + K + 1) (((T.hK.tower p).step (N + K)).dmap (T.hK.F p N K)
        (T.π.π (N + K + 1) w)) =
        T.ι₁ (N + K) (T.hK.F p N K (T.π.π (N + K) w)) +
          T.ι₁ (N + K + 1) (((T.hK.tower p).step (N + K)).tri (T.tvX N w K) 0 0) := by
      rw [hdmap, map_add, T.ι₁_J]
    have hG : T.ι₁ (N + K + 1) ((T.hK.tower p).grpH (T.hK.b p) N K (T.π.π (N + K + 1) w)) =
        T.cfX N w K • T.ι₁ N (T.hK.b p N) -
          T.ι₁ (N + K + 1) (((T.hK.tower p).step (N + K)).tri (T.twX N w K) 0 0) := by
      by_cases hK : K ≤ N
      · set c : ℂ := ((lamW α N (N + K) * T.phiX N w K : ℝ) : ℂ) with hc
        have hcf : T.cfX N w K = c := by rw [cfX, ite_eq_left hK]
        have hs : ((T.hK.tower p).step (N + K)).tri (c • Jpow (T.hK.tower p).J N K (T.hK.b p N)) 0 0 =
            c • ((T.hK.tower p).step (N + K)).tri (Jpow (T.hK.tower p).J N K (T.hK.b p N)) 0 0 := by
          rw [← SeqStep.tri_smul, smul_zero, smul_zero]
        have htri0 : ((T.hK.tower p).step (N + K)).tri 0 0 (Jpow (T.hK.tower p).J N K (T.hK.b p N)) =
            (T.hK.tower p).J (N + K) (Jpow (T.hK.tower p).J N K (T.hK.b p N)) -
              ((T.hK.tower p).step (N + K)).tri (Jpow (T.hK.tower p).J N K (T.hK.b p N)) 0 0 := by
          rw [SeqTower.J_apply, ← SeqStep.tri_sub]; simp
        rw [hcf, twX, hcf, hs, SeqTower.grpH, ite_eq_left hK]
        change T.ι₁ (N + K + 1) (c • ((T.hK.tower p).step (N + K)).tri 0 0
          (Jpow (T.hK.tower p).J N K (T.hK.b p N))) = _
        rw [htri0, smul_sub, map_sub, map_smul, map_smul, T.ι₁_J, T.ι₁_Jpow]
      · have hcf : T.cfX N w K = 0 := by rw [cfX, ite_eq_right hK]
        rw [SeqTower.grpH, ite_eq_right hK, twX, hcf, zero_smul, zero_smul, SeqStep.tri_zero,
          map_zero, sub_zero]
    have hB : ∀ y : ∀ i, (T.hK.tower p).E (N + i),
        T.ι₁ (N + (K + 1)) ((T.hK.tower p).blockSum N y (K + 1)) =
          T.ι₁ (N + K) ((T.hK.tower p).blockSum N y K) +
            T.ι₁ (N + K + 1) (((T.hK.tower p).step (N + K)).tri (y K) 0 0) := fun y => by
      show T.ι₁ (N + K + 1) ((T.hK.tower p).J (N + K) ((T.hK.tower p).blockSum N y K) +
        ((T.hK.tower p).step (N + K)).tri (y K) 0 0) = _
      rw [map_add, T.ι₁_J]
    show T.ι₁ (N + K + 1) (T.hK.F p N (K + 1) (T.π.π (N + K + 1) w)) = _
    rw [hF, map_add, map_add, hD, hG, hB, hB, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      add_smul]
    abel

/-- Step 2 of Proposition 4.1: the telescoping bound in `X`-norm. -/
theorem norm_Φ_ι₁_F_sub_le (N : ℕ) (w : Z) (hρ : ∀ K, ‖w‖ ≤ ((N + K + 1 : ℕ) : ℝ) + 1)
    (hφ : 1 ≤ (T.hK.tower p).ny N (T.π.π N w)) (K : ℕ) (hK : N + 1 ≤ K) :
    ‖T.W.Φ (T.ι₁ (N + K) (T.hK.F p N K (T.π.π (N + K) w))) -
        T.W.Φ (T.ι₁ N (T.hK.b p N))‖ ≤
      ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (N + i + 1) +
        (T.hK.seqRecord p).lipC N K * secNorm p (fun m => ω m * T.π.diffSeq w m) N K +
        2 * ‖T.W.Φ (T.ι₁ N (T.hK.b p N))‖ *
          ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * T.π.diffSeq w m +
        (T.hK.tower p).ny N (T.hK.b p N) * secNorm p (fun m => lamW α N m * ω m) N (N + 1) := by
  have hα0 := T.hK.α_pos
  have hα1 := T.hK.α_lt_one
  have hω := T.hK.ω_pos
  have hlam : ∀ i, 0 ≤ lamW α N (N + i) := fun i => lamW_nonneg hα0 hα1 N (N + i)
  set A := ∑ i ∈ Finset.range K, T.ι₁ (N + i + 1) (T.terrX N w i) with hA
  set Bv := T.ι₁ (N + K) ((T.hK.tower p).blockSum N (T.tvX N w) K) with hBv
  set S := ∑ i ∈ Finset.range K, T.cfX N w i with hS
  set D := T.ι₁ (N + K) ((T.hK.tower p).blockSum N (T.twX N w) K) with hD
  have hsplit : T.W.Φ (T.ι₁ (N + K) (T.hK.F p N K (T.π.π (N + K) w))) -
      T.W.Φ (T.ι₁ N (T.hK.b p N)) =
      T.W.Φ A + T.W.Φ Bv + (S - 1) • T.W.Φ (T.ι₁ N (T.hK.b p N)) - T.W.Φ D := by
    rw [← map_sub, T.ι₁_F_eq N w K]
    have h1 : A + Bv + S • T.ι₁ N (T.hK.b p N) - D - T.ι₁ N (T.hK.b p N) =
        A + Bv + (S - 1) • T.ι₁ N (T.hK.b p N) - D := by rw [sub_smul, one_smul]; abel
    rw [h1, map_sub, map_add, map_add, map_smul]
  -- Term (a): error sum using `Λ (N + i + 1) * τ (N + i) ≤ 1`
  have e1 : ‖T.W.Φ A‖ ≤ ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (N + i + 1) := by
    refine (T.W.norm_Φ_apply_le _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
    have hterr : ‖T.terrX N w i‖ ≤ B.τ (N + i) * (1 / 2 : ℝ) ^ (N + i + 1) :=
      T.hK.approx_tight p N i (T.π.π (N + i + 1) w) ((T.π.norm_le _ w).trans (hρ i))
    calc ‖T.ι₁ (N + i + 1) (T.terrX N w i)‖
        ≤ B.Λ (N + i + 1) * ‖T.terrX N w i‖ := T.norm_ι₁_le (N + i + 1) _
      _ ≤ B.Λ (N + i + 1) * (B.τ (N + i) * (1 / 2 : ℝ) ^ (N + i + 1)) :=
          mul_le_mul_of_nonneg_left hterr (B.Λ_pos _).le
      _ = (B.Λ (N + i + 1) * B.τ (N + i)) * (1 / 2 : ℝ) ^ (N + i + 1) := by ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ (N + i + 1) :=
          mul_le_mul_of_nonneg_right (B.Λ_mul_τ_le_one (N + i)) (by positivity)
      _ = (1 / 2 : ℝ) ^ (N + i + 1) := one_mul _
  -- Term (b): difference block-sum `tv` (purely in `Z ⊕ {0}`, zero `Λ` factor!)
  have e2 : ‖T.W.Φ Bv‖ ≤
      (T.hK.seqRecord p).lipC N K * secNorm p (fun m => ω m * T.π.diffSeq w m) N K := by
    refine (T.W.norm_Φ_apply_le _).trans ?_
    refine (T.norm_ι₁_le_of_snd_zero (T.coord_S_snd_blockSum N (T.tvX N w) K)).trans ?_
    rw [(T.hK.tower p).norm_blockSum]
    calc _ ≤ ‖(WithLp.toLp p (fun i : Fin K =>
          (T.hK.seqRecord p).lipC N K * (ω (N + i) * T.π.diffSeq w (N + i))) :
          PiLp p (fun _ : Fin K => ℝ))‖ := norm_toLp_le_of_abs_le_p fun i => ?_
      _ = _ := norm_toLp_mul_p (T.lipC_nonneg_T N K) _
    have hny := (T.hK.tower p).ny_nonneg (N + i) (T.tvX N w i)
    have hd := T.π.diffSeq_nonneg w (N + i)
    have hL := T.lipC_nonneg_T N K
    rw [abs_of_nonneg (mul_nonneg (hω _).le hny),
      abs_of_nonneg (mul_nonneg hL (mul_nonneg (hω _).le hd))]
    have hdiff_eq : T.π.diffSeq w (N + i) = (T.hK.tower p).ny (N + i)
        (((T.hK.tower p).step (N + i)).fst (T.π.π (N + i + 1) w) - T.π.π (N + i) w) := by
      rw [SeqTower.Truncation.diffSeq, T.π.lst_π]
    have h1 : (T.hK.tower p).ny (N + i) (T.tvX N w i) ≤
        (T.hK.seqRecord p).lipC N i * T.π.diffSeq w (N + i) := by
      rw [hdiff_eq]
      exact (T.hK.seqRecord p).ny_F_sub_le N i _ _
    have h2 : (T.hK.tower p).ny (N + i) (T.tvX N w i) ≤
        (T.hK.seqRecord p).lipC N K * T.π.diffSeq w (N + i) :=
      h1.trans (mul_le_mul_of_nonneg_right (T.lipC_mono_T N i.isLt.le) hd)
    calc ω (N + i) * (T.hK.tower p).ny (N + i) (T.tvX N w i)
        ≤ ω (N + i) * ((T.hK.seqRecord p).lipC N K * T.π.diffSeq w (N + i)) :=
          mul_le_mul_of_nonneg_left h2 (hω _).le
      _ = (T.hK.seqRecord p).lipC N K * (ω (N + i) * T.π.diffSeq w (N + i)) := by ring
  -- Term (c): cutoff loss
  have e3 : ‖(S - 1) • T.W.Φ (T.ι₁ N (T.hK.b p N))‖ ≤
      2 * ‖T.W.Φ (T.ι₁ N (T.hK.b p N))‖ *
        ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * T.π.diffSeq w m := by
    have hdown_π : ∀ i, (T.hK.tower p).down N i (T.π.π (N + i) w) = T.π.π N w := fun i => by
      induction i with
      | zero => rfl
      | succ i ih =>
        show (T.hK.tower p).down N i (((T.hK.tower p).step (N + i)).lst (T.π.π (N + i + 1) w)) = _
        rw [T.π.lst_π, ih]
    have hphi_sub : ∀ i, |T.phiX N w i - 1| ≤
        2 * (pw p (nuW α N (N + i))⁻¹ * T.π.diffSeq w (N + i)) := fun i => by
      have h1 : cutoff ((T.hK.tower p).ny N (T.π.π N w)) = 1 := cutoff_eq_one hφ
      rw [phiX, ← h1]
      refine (abs_cutoff_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      refine ((T.hK.tower p).abs_ny_sub_ny_le N _ _).trans ?_
      have hν0 := nuW_pos hα1 N (N + i)
      have hν := pw_pos p hν0
      have hd := (T.hK.tower p).pw_nuW_mul_ny_down_le N i
        (((T.hK.tower p).step (N + i)).fst (T.π.π (N + i + 1) w) - T.π.π (N + i) w)
      have hdiff_eq : T.π.diffSeq w (N + i) = (T.hK.tower p).ny (N + i)
          (((T.hK.tower p).step (N + i)).fst (T.π.π (N + i + 1) w) - T.π.π (N + i) w) := by
        rw [SeqTower.Truncation.diffSeq, T.π.lst_π]
      have hpw_inv : pw p (nuW α N (N + i))⁻¹ = (pw p (nuW α N (N + i)))⁻¹ :=
        Real.inv_rpow hν0.le _
      rw [← hdown_π i, ← map_sub, hpw_inv, hdiff_eq, inv_mul_eq_div, le_div_iff₀' hν]
      exact hd
    have hS' : S = ((∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * T.phiX N w i : ℝ) : ℂ) := by
      rw [hS, ← Finset.sum_subset (Finset.range_mono hK) fun i _ hi => ?_]
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [cfX, ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
      · rw [cfX, ite_eq_right]; simpa using hi
    have hsum1 : ∑ i ∈ Finset.range (N + 1), lamW α N (N + i) = 1 := by
      rw [← sum_Icc_eq_sum_range_p (fun m => lamW α N m)]
      exact sum_lamW hα0 hα1 N
    have heq : ∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * T.phiX N w i - 1 =
        ∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * (T.phiX N w i - 1) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum1]
    have habs : |∑ i ∈ Finset.range (N + 1), lamW α N (N + i) * T.phiX N w i - 1| ≤
        ∑ i ∈ Finset.range (N + 1),
          lamW α N (N + i) * (2 * (pw p (nuW α N (N + i))⁻¹ * T.π.diffSeq w (N + i))) := by
      rw [heq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_of_nonneg (hlam i)]
      exact mul_le_mul_of_nonneg_left (hphi_sub i) (hlam i)
    rw [hS', ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_smul, Complex.norm_real,
      Real.norm_eq_abs,
      sum_Icc_eq_sum_range_p (fun m => lamW α N m * pw p (nuW α N m)⁻¹ * T.π.diffSeq w m)]
    calc _ ≤ (∑ i ∈ Finset.range (N + 1),
          lamW α N (N + i) * (2 * (pw p (nuW α N (N + i))⁻¹ * T.π.diffSeq w (N + i)))) *
            ‖T.W.Φ (T.ι₁ N (T.hK.b p N))‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
  -- Term (d): target correction block-sum `tw` (purely in `Z ⊕ {0}`, zero `Λ` factor!)
  have e4 : ‖T.W.Φ D‖ ≤
      (T.hK.tower p).ny N (T.hK.b p N) * secNorm p (fun m => lamW α N m * ω m) N (N + 1) := by
    refine (T.W.norm_Φ_apply_le _).trans ?_
    have hD_eq : D = T.ι₁ (N + (N + 1)) ((T.hK.tower p).blockSum N (T.twX N w) (N + 1)) := by
      have hι_bs : ∀ k, T.ι₁ (N + k) ((T.hK.tower p).blockSum N (T.twX N w) k) =
          ∑ i ∈ Finset.range k,
            T.ι₁ (N + i + 1) (((T.hK.tower p).step (N + i)).tri (T.twX N w i) 0 0) := fun k => by
        induction k with
        | zero => simp [SeqTower.blockSum]
        | succ k ih =>
          rw [Finset.sum_range_succ, ← ih]
          show T.ι₁ (N + k + 1) ((T.hK.tower p).J (N + k) ((T.hK.tower p).blockSum N _ k) +
            ((T.hK.tower p).step (N + k)).tri (T.twX N w k) 0 0) = _
          rw [map_add, T.ι₁_J]
      rw [hD, hι_bs K, hι_bs (N + 1)]
      symm
      refine Finset.sum_subset (Finset.range_mono hK) fun i _ hi => ?_
      have hi' : ¬ i ≤ N := by simp only [Finset.mem_range] at hi; omega
      rw [twX, cfX, ite_eq_right hi', zero_smul, SeqStep.tri_zero, map_zero]
    rw [hD_eq]
    refine (T.norm_ι₁_le_of_snd_zero (T.coord_S_snd_blockSum N (T.twX N w) (N + 1))).trans ?_
    have hb := (T.hK.tower p).ny_nonneg N (T.hK.b p N)
    rw [(T.hK.tower p).norm_blockSum]
    calc _ ≤ ‖(WithLp.toLp p (fun i : Fin (N + 1) =>
          (T.hK.tower p).ny N (T.hK.b p N) * (lamW α N (N + i) * ω (N + i))) :
          PiLp p (fun _ : Fin (N + 1) => ℝ))‖ := norm_toLp_le_of_abs_le_p fun i => ?_
      _ = _ := norm_toLp_mul_p hb _
    have hi : (i : ℕ) ≤ N := Nat.lt_succ_iff.1 i.isLt
    have hφ0 : 0 ≤ T.phiX N w i := cutoff_nonneg _
    have hφ1 : T.phiX N w i ≤ 1 := cutoff_le_one _
    have htw : (T.hK.tower p).ny (N + i) (T.twX N w i) =
        lamW α N (N + i) * T.phiX N w i * (T.hK.tower p).ny N (T.hK.b p N) := by
      rw [twX, (T.hK.tower p).ny_smul, (T.hK.tower p).ny_Jpow, cfX, ite_eq_left hi,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hlam i) hφ0)]
    rw [htw, abs_of_nonneg (mul_nonneg (hω _).le (mul_nonneg (mul_nonneg (hlam i) hφ0) hb)),
      abs_of_nonneg (mul_nonneg hb (mul_nonneg (hlam i) (hω _).le))]
    calc ω (N + i) * (lamW α N (N + i) * T.phiX N w i * (T.hK.tower p).ny N (T.hK.b p N))
        ≤ ω (N + i) * (lamW α N (N + i) * 1 * (T.hK.tower p).ny N (T.hK.b p N)) := by
          gcongr; exact (hω _).le; exact hlam i
      _ = (T.hK.tower p).ny N (T.hK.b p N) * (lamW α N (N + i) * ω (N + i)) := by ring
  rw [hsplit]
  have n1 := norm_sub_le (T.W.Φ A + T.W.Φ Bv + (S - 1) • T.W.Φ (T.ι₁ N (T.hK.b p N))) (T.W.Φ D)
  have n2 := norm_add_le (T.W.Φ A + T.W.Φ Bv) ((S - 1) • T.W.Φ (T.ι₁ N (T.hK.b p N)))
  have n3 := norm_add_le (T.W.Φ A) (T.W.Φ Bv)
  linarith

/-- **Proposition 4.1**: `Q_X` is transitive on `WithLp p (Z × Y)`. -/
theorem isTransitive_Q_X (hw : SeqWeights p α ω) : IsTransitive T.Q_X := by
  rw [isTransitive_iff_forall_cyclicSubspace_eq_top]
  intro x₀ hx₀
  have hw₀ : T.W.Ψ x₀ ≠ 0 := fun h0 => hx₀ (T.W.Ψ_injective (h0.trans (map_zero T.W.Ψ).symm))
  obtain ⟨c, hc, hcev⟩ := T.π.exists_le_ny_π hw hw₀
  set x : WithLp p (Z × Y) := ((c⁻¹ : ℝ) : ℂ) • x₀ with hx_def
  set w : Z := T.W.Ψ x with hw_def
  have hle : cyclicSubspace T.Q_X x ≤ cyclicSubspace T.Q_X x₀ :=
    cyclicSubspace_le (isClosed_cyclicSubspace T.Q_X x₀)
      (fun y hy => apply_mem_cyclicSubspace T.Q_X x₀ hy)
      ((cyclicSubspace T.Q_X x₀).smul_mem _ (mem_cyclicSubspace_self T.Q_X x₀))
  have hφev : ∀ᶠ m in atTop, 1 ≤ (T.hK.tower p).ny m (T.π.π m w) := by
    filter_upwards [hcev] with m hm
    rw [hw_def, hx_def, map_smul, map_smul, (T.hK.tower p).ny_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc), ← div_eq_inv_mul, one_le_div hc]
    exact hm
  choose D hD hrec using T.hK.recur p
  have hsub : ∀ n, ∀ s ∈ D n, T.W.Φ (T.ι₁ n s) ∈ cyclicSubspace T.Q_X x := by
    intro n s hs
    rw [← SetLike.mem_coe, (isClosed_cyclicSubspace T.Q_X x).mem_iff_infDist_zero
      ⟨0, (cyclicSubspace T.Q_X x).zero_mem⟩]
    refine le_antisymm (le_of_forall_pos_lt_add fun e he => ?_) Metric.infDist_nonneg
    obtain ⟨κ₀, hκ₀, hκ⟩ := hw.kap_lower
    have hε_summ : Summable fun i : ℕ => (1 / 2 : ℝ) ^ i :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    set Cs := 2 * pw p κ₀⁻¹ * (T.hK.tower p).ny n s + ∑' i : ℕ, (1 / 2 : ℝ) ^ i with hCs
    have hCs0 : 0 ≤ Cs := add_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (pw_nonneg p (inv_nonneg.2 hκ₀.le)))
        ((T.hK.tower p).ny_nonneg n s)) (tsum_nonneg fun _ => by positivity)
    set e₁ := e / (5 * (Cs + 1)) with he₁
    have he₁0 : 0 < e₁ := by positivity
    have hCe : Cs * e₁ ≤ e / 5 := by
      have : (Cs + 1) * e₁ = e / 5 := by rw [he₁]; field_simp
      nlinarith
    obtain ⟨N₀, hN₀⟩ := exists_secNorm_le (T.π.memℓp_diffSeq w) (T.π.tendsto_diffSeq w) he₁0
    have htailEq : ∀ N, ∑' i : ℕ, (1 / 2 : ℝ) ^ (N + i + 1) =
        ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (N + 1)) := fun N =>
      tsum_congr fun i => by rw [show N + i + 1 = i + (N + 1) by omega]
    have hev1 : ∀ᶠ N in atTop, ∑' i : ℕ, (1 / 2 : ℝ) ^ (N + i + 1) < e / 5 := by
      have h := (tendsto_sum_nat_add (fun i : ℕ => (1 / 2 : ℝ) ^ i)).comp (tendsto_add_atTop_nat 1)
      filter_upwards [h.eventually_lt_const (show (0 : ℝ) < e / 5 by positivity)] with N hN
      rw [htailEq]; exact hN
    have hev2 : ∀ᶠ N in atTop, 2 * ‖T.W.Φ (T.ι₁ n s)‖ *
        ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * T.π.diffSeq w m < e / 5 := by
      have h := (hw.read (T.π.diffSeq w) (T.π.diffSeq_nonneg w) (T.π.memℓp_diffSeq w)
        (T.π.tendsto_diffSeq w)).const_mul (2 * ‖T.W.Φ (T.ι₁ n s)‖)
      rw [mul_zero] at h
      exact h.eventually_lt_const (by positivity)
    have hev3 : ∀ᶠ N in atTop,
        (T.hK.tower p).ny n s * secNorm p (fun m => lamW α N m * ω m) N (N + 1) < e / 5 := by
      have h := hw.target.const_mul ((T.hK.tower p).ny n s)
      rw [mul_zero] at h
      exact h.eventually_lt_const (by positivity)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (((hev1.and hev2).and hev3).and hφev)
    obtain ⟨M, hM⟩ := eventually_atTop.1
      ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).eventually_ge_atTop ‖w‖)
    obtain ⟨K', hK', hbK⟩ := hrec n s hs (max (max N₁ N₀) M)
    set N := n + K' with hN
    have hNge : max (max N₁ N₀) M ≤ N := hK'.trans (Nat.le_add_left K' n)
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, hφN⟩ := hN₁ N (by omega)
    have hι : T.W.Φ (T.ι₁ N (T.hK.b p N)) = T.W.Φ (T.ι₁ n s) := by rw [hbK, T.ι₁_Jpow]
    have hny : (T.hK.tower p).ny N (T.hK.b p N) = (T.hK.tower p).ny n s := by
      rw [hbK, (T.hK.tower p).ny_Jpow]
    have hpw : pw p (kapW α N)⁻¹ ≤ pw p κ₀⁻¹ :=
      Real.rpow_le_rpow (inv_nonneg.2 (kapW_pos T.hK.α_pos T.hK.α_lt_one N).le)
        (inv_anti₀ hκ₀ (hκ N)) (by positivity)
    have hsummN : Summable fun i : ℕ => (1 / 2 : ℝ) ^ (N + i + 1) :=
      ((summable_nat_add_iff (N + 1)).2 hε_summ).congr fun i => by
        rw [show i + (N + 1) = N + i + 1 by omega]
    have htot : ∑' i : ℕ, (1 / 2 : ℝ) ^ (N + i + 1) ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
      rw [htailEq, ← hε_summ.sum_add_tsum_nat_add (N + 1)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)
    set U := ∑' i : ℕ, (1 / 2 : ℝ) ^ (N + i + 1) +
      (2 * pw p (kapW α N)⁻¹ * (T.hK.tower p).ny n s + ∑' i : ℕ, (1 / 2 : ℝ) ^ (N + i + 1)) * e₁ +
      2 * ‖T.W.Φ (T.ι₁ n s)‖ *
        ∑ m ∈ Finset.Icc N (2 * N), lamW α N m * pw p (nuW α N m)⁻¹ * T.π.diffSeq w m +
      (T.hK.tower p).ny n s * secNorm p (fun m => lamW α N m * ω m) N (N + 1) with hU
    have hbd_K : ∀ K, N + 1 ≤ K →
        Metric.infDist (T.W.Φ (T.ι₁ n s)) (cyclicSubspace T.Q_X x : Set (WithLp p (Z × Y))) ≤
          Metric.infDist (T.W.Φ (T.ι₁ (N + K) (T.hK.F p N K (T.π.π (N + K) w))))
            (cyclicSubspace T.Q_X x : Set (WithLp p (Z × Y))) + U := by
      intro K hK
      refine Metric.infDist_le_infDist_add_dist.trans (add_le_add le_rfl ?_)
      rw [dist_comm, dist_eq_norm]
      have htel := T.norm_Φ_ι₁_F_sub_le N w (fun j => hM _ (by omega)) hφN K hK
      rw [hι, hny] at htel
      have htailK : ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (N + i + 1) ≤
          ∑' i : ℕ, (1 / 2 : ℝ) ^ (N + i + 1) :=
        hsummN.sum_le_tsum _ fun _ _ => by positivity
      have hlip_eq : (T.hK.seqRecord p).lipC N K =
          2 * pw p (kapW α N)⁻¹ * (T.hK.tower p).ny n s +
            ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (N + i + 1) := by
        change 2 * pw p (kapW α N)⁻¹ * (T.hK.tower p).ny N (T.hK.b p N) +
            ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ (N + i + 1) = _
        rw [hny]
      have hsecK : secNorm p (fun m => ω m * T.π.diffSeq w m) N K ≤ e₁ := hN₀ N (by omega) K
      have hL : (T.hK.seqRecord p).lipC N K * secNorm p (fun m => ω m * T.π.diffSeq w m) N K ≤
          (2 * pw p (kapW α N)⁻¹ * (T.hK.tower p).ny n s +
            ∑' i : ℕ, (1 / 2 : ℝ) ^ (N + i + 1)) * e₁ := by
        refine mul_le_mul (by rw [hlip_eq]; linarith) hsecK (norm_nonneg _) ?_
        exact add_nonneg
          (mul_nonneg (mul_nonneg zero_le_two
            (pw_nonneg p (inv_nonneg.2 (kapW_pos (T.hK.tower p).α_pos
              (T.hK.tower p).α_lt_one N).le)))
            ((T.hK.tower p).ny_nonneg n s))
          (tsum_nonneg fun _ => by positivity)
      linarith
    have hinf_le : Metric.infDist (T.W.Φ (T.ι₁ n s))
        (cyclicSubspace T.Q_X x : Set (WithLp p (Z × Y))) ≤ U := by
      have hlim := (T.tendsto_infDist_F_X N x).add_const U
      rw [zero_add] at hlim
      exact ge_of_tendsto hlim (eventually_atTop.2 ⟨N + 1, hbd_K⟩)
    have hny0 := (T.hK.tower p).ny_nonneg n s
    have hL2 : (2 * pw p (kapW α N)⁻¹ * (T.hK.tower p).ny n s +
        ∑' i : ℕ, (1 / 2 : ℝ) ^ (N + i + 1)) * e₁ ≤ Cs * e₁ := by
      refine mul_le_mul_of_nonneg_right ?_ he₁0.le
      rw [hCs]
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw zero_le_two) hny0
      linarith
    linarith
  -- Density of `⋃ n, (Φ ∘ ι₁ n) '' D n`
  have hdense : Dense (⋃ n, (fun s => T.W.Φ (T.ι₁ n s)) '' D n) := by
    refine dense_closure.1 (T.dense_Φ_iUnion_ι₁.mono (Set.iUnion_subset fun n => ?_))
    rintro _ ⟨s, rfl⟩
    have hs : s ∈ closure (D n) := by rw [(hD n).closure_eq]; trivial
    exact closure_mono (Set.subset_iUnion (fun n => (fun s => T.W.Φ (T.ι₁ n s)) '' D n) n)
      (image_closure_subset_closure_image (T.W.Φ.continuous.comp (T.ι₁ n).continuous) ⟨s, hs, rfl⟩)
  have hcl : closure (⋃ n, (fun s => T.W.Φ (T.ι₁ n s)) '' D n) ⊆
      (cyclicSubspace T.Q_X x : Set (WithLp p (Z × Y))) :=
    closure_minimal (Set.iUnion_subset fun n => Set.image_subset_iff.2 fun s hs => hsub n s hs)
      (isClosed_cyclicSubspace T.Q_X x)
  rw [hdense.closure_eq] at hcl
  exact eq_top_iff.2 fun y _ => hle (hcl (Set.mem_univ y))

/-! ### Proposition 4.2: Uniformly bounded exponential returns on `X` -/

/-- **Proposition 4.2(i)**: uniform operator-norm bound on `exp (i μ_m Q_X)` along steps
`sched m = P`. -/
theorem norm_exp_Q_X_le (m : ℕ) :
    ‖NormedSpace.exp ((((T.hK.outs p m).μ : ℂ) * Complex.I) • T.Q_X)‖ ≤
      5 * powBound 5 (sched m) + Cpow + 5 := by
  set μ := (T.hK.outs p m).μ
  set deg := (T.hK.outs p m).deg
  set ξ := (T.hK.outs p m).ξ
  set P := sched m
  set c : ℂ := (μ : ℂ) * Complex.I with hc
  set h := expPoly c deg with hh
  have hP0 : P.coeff 0 = 0 := sched_coeff_zero m
  have hh0 : (h - 1).coeff 0 = 0 := expPoly_sub_one_coeff_zero c deg
  have hQ6 : ‖T.Q_X‖ ≤ 5 + 1 := T.norm_Q_X_le.trans (by norm_num)
  have hR6 : ‖T.R_X (m + 1)‖ ≤ 5 + 1 := (T.norm_R_X_le (m + 1)).trans (by norm_num)
  have hξ0 : 0 ≤ ξ := (expTail_nonneg (by positivity) _).trans (T.hK.outs p m).tail_le
  have hξ1 : ξ ≤ 1 := (T.hK.outs p m).ξ_le.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hpb1 : 1 ≤ powBound 5 P := one_le_powBound 5 P
  have hnc : ‖c‖ = μ := by simp [hc]
  -- 1. Taylor tail
  have h1 : ‖NormedSpace.exp (c • T.Q_X) - aeval T.Q_X h‖ ≤ ξ := by
    refine (norm_exp_smul_sub_aeval_expPoly_le c T.Q_X deg).trans
      ((expTail_mono (by positivity) ?_ deg).trans (T.hK.outs p m).tail_le)
    rw [hnc]
    exact mul_le_mul_of_nonneg_left hQ6 (Nat.cast_nonneg μ)
  -- 2. Lipschitz transfer from `R_X (m + 1)` to `Q_X`
  have h2 : ‖aeval T.Q_X (h - 1) - aeval (T.R_X (m + 1)) (h - 1)‖ ≤ ξ := by
    refine (norm_aeval_sub_aeval_le _ hQ6 hR6).trans ?_
    have hL := lipConst_nonneg (h - 1) (show (0 : ℝ) ≤ 5 + 1 by norm_num)
    have hhalf : ((1 : ℝ) / 2) ^ (m + 1 + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hlip : lipConst (h - 1) (5 + 1) * (T.hK.outs p (m + 1)).r ≤ ξ :=
      (mul_le_mul_of_nonneg_left (T.hK.outs p (m + 1)).r_le_rreq hL).trans (T.hK.outs p m).lip_le
    calc lipConst (h - 1) (5 + 1) * ‖T.Q_X - T.R_X (m + 1)‖
        ≤ lipConst (h - 1) (5 + 1) * ((T.hK.outs p (m + 1)).r * (1 / 2 : ℝ) ^ (m + 1 + 1)) :=
          mul_le_mul_of_nonneg_left (T.norm_Q_X_sub_R_X_le_mul (m + 1)) hL
      _ = lipConst (h - 1) (5 + 1) * (T.hK.outs p (m + 1)).r * (1 / 2 : ℝ) ^ (m + 1 + 1) := by ring
      _ ≤ ξ * 1 := mul_le_mul hlip hhalf (by positivity) hξ0
      _ = ξ := mul_one _
  -- 3. Uniform bound on `‖aeval (R_X (m + 1)) (h - 1)‖`
  have h3 : ‖aeval (T.R_X (m + 1)) (h - 1)‖ ≤ 5 * powBound 5 P + Cpow + 2 := by
    let T1 : (T.hK.tower p).E (m + 1) →L[ℂ] (T.hK.tower p).E (m + 1) := (T.hK.stages p (m + 1)).T
    let T1' : (T.hK.tower p).E (m + 1) →L[ℂ] (T.hK.tower p).E (m + 1) := (T.hK.outs p m).T'ext
    let Z1 : (T.hK.tower p).E (m + 1) →L[ℂ] (T.hK.tower p).E (m + 1) := (T.hK.outs p m).Zext
    have hRext : T.𝔈.ExtendsOp (m + 1)
        ((T.hK.tower p).iterDiag (fun _ => 0) (m + 1) (aeval T1 (h - 1)))
        (aeval (T.R (m + 1)) (h - 1)) :=
      T.extendsOp_aeval_iterDiag_zero (A := T1) (T.hR_zero_mid (m + 1)) (h - 1) hh0
    have hR'ext : T.𝔈.ExtendsOp (m + 1)
        ((T.hK.tower p).iterDiag (fun _ => 0) (m + 1) (aeval T1' P))
        (aeval (T.R'_m m) P) :=
      T.extendsOp_aeval_iterDiag_zero (A := T1') (T.hR'_m m) P hP0
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [Cpow_pos]) fun x => ?_
    set w := T.W.Ψ x with hw_def
    have hw_le : ‖w‖ ≤ ‖x‖ := T.W.norm_Ψ_apply_le x
    set z := T.π.π (m + 1) w with hz_def
    have hz_le : ‖z‖ ≤ ‖x‖ := (T.π.norm_le (m + 1) w).trans hw_le
    have htail_w : ‖w - T.𝔈.ι (m + 1) z‖ ≤ 2 * ‖x‖ := by
      calc ‖w - T.𝔈.ι (m + 1) z‖ ≤ ‖w‖ + ‖T.𝔈.ι (m + 1) z‖ := norm_sub_le _ _
        _ = ‖w‖ + ‖z‖ := by rw [LinearIsometry.norm_map]
        _ ≤ ‖x‖ + ‖x‖ := add_le_add hw_le hz_le
        _ = 2 * ‖x‖ := by ring
    have hinter : aeval (T.R_X (m + 1)) (h - 1) x =
        T.W.Φ (T.Rhat (m + 1) (aeval (T.R (m + 1)) (h - 1)) w) :=
      congrArg (fun op : WithLp p (Z × Y) →L[ℂ] WithLp p (Z × Y) => op x)
        (T.aeval_sandwich_eq (T.hR_zero_mid (m + 1)) (h - 1) hh0)
    have hinter' : aeval (T.R'_X m) P x =
        T.W.Φ (T.Rhat (m + 1) (aeval (T.R'_m m) P) w) :=
      congrArg (fun op : WithLp p (Z × Y) →L[ℂ] WithLp p (Z × Y) => op x)
        (T.aeval_sandwich_eq (T.hR'_m m) P hP0)
    -- Split `w = ι (m + 1) z + (w - ι (m + 1) z)`
    have hsplit_w : aeval (T.R_X (m + 1)) (h - 1) x =
        T.W.Φ (T.ι₁ (m + 1) (aeval T1 (h - 1) z)) +
          T.W.Φ (T.Rhat (m + 1) (aeval (T.R (m + 1)) (h - 1)) (w - T.𝔈.ι (m + 1) z)) := by
      rw [hinter]
      have hw_eq : w = T.𝔈.ι (m + 1) z + (w - T.𝔈.ι (m + 1) z) := by abel
      conv_lhs => rw [hw_eq]
      rw [map_add, map_add, T.Rhat_ι hRext]
    -- Bound tail term `≤ 2 * powBound 5 P * ‖x‖`
    have hB_tail : ‖T.W.Φ (T.Rhat (m + 1) (aeval (T.R (m + 1)) (h - 1))
        (w - T.𝔈.ι (m + 1) z))‖ ≤ 2 * powBound 5 P * ‖x‖ := by
      refine (T.W.norm_Φ_apply_le _).trans ?_
      have hb := T.norm_Rhat_tail_le hRext (by linarith) (T.hK.outs p m).bnd_ny w
      calc ‖T.Rhat (m + 1) (aeval (T.R (m + 1)) (h - 1)) (w - T.𝔈.ι (m + 1) z)‖
          ≤ powBound 5 P * ‖w - T.𝔈.ι (m + 1) z‖ := hb
        _ ≤ powBound 5 P * (2 * ‖x‖) := mul_le_mul_of_nonneg_left htail_w (by linarith)
        _ = 2 * powBound 5 P * ‖x‖ := by ring
    -- Split head term into `Δ z + Z1 z + aeval T1' P z`
    set Δ : (T.hK.tower p).E (m + 1) →L[ℂ] (T.hK.tower p).E (m + 1) :=
      aeval T1 (h - 1) - (aeval T1' P + Z1) with hΔ
    have hhead_split : T.W.Φ (T.ι₁ (m + 1) (aeval T1 (h - 1) z)) =
        T.W.Φ (T.ι₁ (m + 1) (Δ z)) + T.W.Φ (T.ι₁ (m + 1) (Z1 z)) +
          T.W.Φ (T.ι₁ (m + 1) (aeval T1' P z)) := by
      have hz_eq : aeval T1 (h - 1) z = Δ z + Z1 z + aeval T1' P z := by
        rw [hΔ, sub_apply, add_apply]; abel
      rw [hz_eq, map_add, map_add, map_add, map_add]
    -- (i) Perturbation `Δ z`: `≤ 1 * ‖x‖`
    have hB_Δ : ‖T.W.Φ (T.ι₁ (m + 1) (Δ z))‖ ≤ 1 * ‖x‖ := by
      refine (T.W.norm_Φ_apply_le _).trans ((T.norm_ι₁_le (m + 1) _).trans ?_)
      have hΔn : ‖Δ‖ ≤ ξ / 2 := (T.hK.outs p m).pow_block_approx
      have hξt : ξ ≤ B.τ m * (1 / 2 : ℝ) ^ m := (T.hK.outs p m).ξ_tight
      have hpow1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc B.Λ (m + 1) * ‖Δ z‖
          ≤ B.Λ (m + 1) * ((ξ / 2) * ‖z‖) :=
            mul_le_mul_of_nonneg_left ((Δ.le_opNorm z).trans
              (mul_le_mul_of_nonneg_right hΔn (norm_nonneg z))) (B.Λ_pos _).le
        _ ≤ B.Λ (m + 1) * ((B.τ m * (1 / 2 : ℝ) ^ m / 2) * ‖x‖) := by
            have hΛ0 := (B.Λ_pos (m + 1)).le
            have hτ0 := (B.τ_pos m).le
            have : ξ / 2 * ‖z‖ ≤ B.τ m * (1 / 2 : ℝ) ^ m / 2 * ‖x‖ :=
              mul_le_mul (by linarith) hz_le (norm_nonneg z) (by positivity)
            exact mul_le_mul_of_nonneg_left this hΛ0
        _ = (B.Λ (m + 1) * B.τ m) * ((1 / 2 : ℝ) ^ m / 2) * ‖x‖ := by ring
        _ ≤ 1 * 1 * ‖x‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
            exact mul_le_mul (B.Λ_mul_τ_le_one m) (by linarith) (by positivity) zero_le_one
        _ = 1 * ‖x‖ := by ring
    -- (ii) Power-block `Z1 z`: purely in `Z ⊕ {0}`, so `≤ (Cpow + 1) * ‖x‖`
    have hB_Z : ‖T.W.Φ (T.ι₁ (m + 1) (Z1 z))‖ ≤ (Cpow + 1) * ‖x‖ := by
      refine (T.W.norm_Φ_apply_le _).trans
        ((T.norm_ι₁_le_of_snd_zero (T.coord_S_snd_Zext m z)).trans ?_)
      exact (Z1.le_opNorm z).trans
        (mul_le_mul (T.hK.outs p m).norm_Zext_le hz_le (norm_nonneg z) (by linarith [Cpow_pos]))
    -- (iii) Old-level polynomial `aeval T1' P z`: rewrite via `aeval (R'_X m) P x`
    have hB_P : ‖T.W.Φ (T.ι₁ (m + 1) (aeval T1' P z))‖ ≤
        3 * powBound 5 P * ‖x‖ := by
      have hP_eq : T.W.Φ (T.ι₁ (m + 1) (aeval T1' P z)) =
          aeval (T.R'_X m) P x -
            T.W.Φ (T.Rhat (m + 1) (aeval (T.R'_m m) P) (w - T.𝔈.ι (m + 1) z)) := by
        rw [hinter', ← map_sub, ← map_sub]
        have hw_eq : w - (w - T.𝔈.ι (m + 1) z) = T.𝔈.ι (m + 1) z := by abel
        rw [hw_eq, T.Rhat_ι hR'ext]
      rw [hP_eq]
      refine (norm_sub_le _ _).trans ?_
      have hP1 : ‖aeval (T.R'_X m) P x‖ ≤ powBound 5 P * ‖x‖ :=
        ((aeval (T.R'_X m) P).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (norm_aeval_le_powBound_of_norm_le_one (T.norm_R'_X_le m) P)
            (norm_nonneg x))
      have hP2 : ‖T.W.Φ (T.Rhat (m + 1) (aeval (T.R'_m m) P) (w - T.𝔈.ι (m + 1) z))‖ ≤
          2 * powBound 5 P * ‖x‖ := by
        refine (T.W.norm_Φ_apply_le _).trans ?_
        have hnyP : ∀ y, (T.hK.tower p).ny (m + 1) (aeval T1' P y) ≤
            powBound 5 P * (T.hK.tower p).ny (m + 1) y := fun y =>
          (ny_aeval_le_sum_coeff (T.hK.stages p (m + 1)).G (by norm_num)
            (T.hK.outs p m).ny_T'ext_le P y).trans
            (mul_le_mul_of_nonneg_right (sum_coeff_pow_le_powBound P) (norm_nonneg _))
        have hb := T.norm_Rhat_tail_le hR'ext (by linarith) hnyP w
        calc ‖T.Rhat (m + 1) (aeval (T.R'_m m) P) (w - T.𝔈.ι (m + 1) z)‖
            ≤ powBound 5 P * ‖w - T.𝔈.ι (m + 1) z‖ := hb
          _ ≤ powBound 5 P * (2 * ‖x‖) := mul_le_mul_of_nonneg_left htail_w (by linarith)
          _ = 2 * powBound 5 P * ‖x‖ := by ring
      linarith
    rw [hsplit_w, hhead_split]
    have n1 := norm_add_le
      (T.W.Φ (T.ι₁ (m + 1) (Δ z)) + T.W.Φ (T.ι₁ (m + 1) (Z1 z)) +
        T.W.Φ (T.ι₁ (m + 1) (aeval T1' P z)))
      (T.W.Φ (T.Rhat (m + 1) (aeval (T.R (m + 1)) (h - 1)) (w - T.𝔈.ι (m + 1) z)))
    have n2 := norm_add_le
      (T.W.Φ (T.ι₁ (m + 1) (Δ z)) + T.W.Φ (T.ι₁ (m + 1) (Z1 z)))
      (T.W.Φ (T.ι₁ (m + 1) (aeval T1' P z)))
    have n3 := norm_add_le
      (T.W.Φ (T.ι₁ (m + 1) (Δ z))) (T.W.Φ (T.ι₁ (m + 1) (Z1 z)))
    linarith
  have hsplit : NormedSpace.exp (c • T.Q_X) =
      (NormedSpace.exp (c • T.Q_X) - aeval T.Q_X h) + 1 +
        ((aeval T.Q_X (h - 1) - aeval (T.R_X (m + 1)) (h - 1)) +
          aeval (T.R_X (m + 1)) (h - 1)) := by
    simp only [map_sub, map_one]; abel
  rw [hsplit]
  have hone : ‖(1 : WithLp p (Z × Y) →L[ℂ] WithLp p (Z × Y))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc _ ≤ ‖NormedSpace.exp (c • T.Q_X) - aeval T.Q_X h‖ +
        ‖(1 : WithLp p (Z × Y) →L[ℂ] WithLp p (Z × Y))‖ +
        (‖aeval T.Q_X (h - 1) - aeval (T.R_X (m + 1)) (h - 1)‖ +
          ‖aeval (T.R_X (m + 1)) (h - 1)‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ _ := by linarith

/-- **Proposition 4.2(ii)**: pointwise exponential returns on `Φ (ι₁ m y)`. -/
theorem norm_exp_Q_X_apply_sub_le (m : ℕ) (y : (T.hK.tower p).E m) :
    ‖NormedSpace.exp ((((T.hK.outs p m).μ : ℂ) * Complex.I) • T.Q_X) (T.W.Φ (T.ι₁ m y)) -
        T.W.Φ (T.ι₁ m y) - aeval T.Q_X (sched m) (T.W.Φ (T.ι₁ m y))‖ ≤
      (1 / 2 : ℝ) ^ m *
        (2 * ‖T.W.Φ (T.ι₁ m y)‖ + ‖y‖ + lipConst (sched m) (5 + 1) * ‖T.W.Φ (T.ι₁ m y)‖) := by
  set μ := (T.hK.outs p m).μ
  set deg := (T.hK.outs p m).deg
  set ξ := (T.hK.outs p m).ξ
  set P := sched m
  set x₀ := T.W.Φ (T.ι₁ m y) with hx₀
  set c : ℂ := (μ : ℂ) * Complex.I with hc
  set h := expPoly c deg with hh
  have hP0 : P.coeff 0 = 0 := sched_coeff_zero m
  have hh0 : (h - 1).coeff 0 = 0 := expPoly_sub_one_coeff_zero c deg
  have hg0 : (h - 1 - P).coeff 0 = 0 := by rw [coeff_sub, hh0, hP0, sub_zero]
  have hQ6 : ‖T.Q_X‖ ≤ 5 + 1 := T.norm_Q_X_le.trans (by norm_num)
  have hR6 : ‖T.R_X (m + 1)‖ ≤ 5 + 1 := (T.norm_R_X_le (m + 1)).trans (by norm_num)
  have hξ0 : 0 ≤ ξ := (expTail_nonneg (by positivity) _).trans (T.hK.outs p m).tail_le
  have hξ_le : ξ ≤ (1 / 2 : ℝ) ^ m := (T.hK.outs p m).ξ_le
  have hnc : ‖c‖ = μ := by simp [hc]
  -- 1. Taylor tail
  have h1 : ‖NormedSpace.exp (c • T.Q_X) - aeval T.Q_X h‖ ≤ (1 / 2 : ℝ) ^ m := by
    refine ((norm_exp_smul_sub_aeval_expPoly_le c T.Q_X deg).trans
      ((expTail_mono (by positivity) ?_ deg).trans (T.hK.outs p m).tail_le)).trans hξ_le
    rw [hnc]; exact mul_le_mul_of_nonneg_left hQ6 (Nat.cast_nonneg μ)
  -- 2. `h - 1` Lipschitz
  have h2 : ‖aeval T.Q_X (h - 1) - aeval (T.R_X (m + 1)) (h - 1)‖ ≤ (1 / 2 : ℝ) ^ m := by
    refine (norm_aeval_sub_aeval_le _ hQ6 hR6).trans ?_
    have hL := lipConst_nonneg (h - 1) (show (0 : ℝ) ≤ 5 + 1 by norm_num)
    have hhalf : ((1 : ℝ) / 2) ^ (m + 1 + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hlip : lipConst (h - 1) (5 + 1) * (T.hK.outs p (m + 1)).r ≤ ξ :=
      (mul_le_mul_of_nonneg_left (T.hK.outs p (m + 1)).r_le_rreq hL).trans (T.hK.outs p m).lip_le
    calc lipConst (h - 1) (5 + 1) * ‖T.Q_X - T.R_X (m + 1)‖
        ≤ lipConst (h - 1) (5 + 1) * ((T.hK.outs p (m + 1)).r * (1 / 2 : ℝ) ^ (m + 1 + 1)) :=
          mul_le_mul_of_nonneg_left (T.norm_Q_X_sub_R_X_le_mul (m + 1)) hL
      _ = lipConst (h - 1) (5 + 1) * (T.hK.outs p (m + 1)).r * (1 / 2 : ℝ) ^ (m + 1 + 1) := by ring
      _ ≤ ξ * 1 := mul_le_mul hlip hhalf (by positivity) hξ0
      _ = ξ := mul_one _
      _ ≤ (1 / 2 : ℝ) ^ m := hξ_le
  -- 3. `P` Lipschitz
  have h3 : ‖aeval T.Q_X P - aeval (T.R_X (m + 1)) P‖ ≤
      lipConst P (5 + 1) * (1 / 2 : ℝ) ^ m := by
    refine (norm_aeval_sub_aeval_le _ hQ6 hR6).trans ?_
    have hL := lipConst_nonneg P (show (0 : ℝ) ≤ 5 + 1 by norm_num)
    have hpow : ((1 : ℝ) / 2) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ m :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_left ((T.norm_Q_X_sub_R_X_le (m + 1)).trans hpow) hL
  -- 4. Level-`(m + 1)` estimate via `est` + `Λ (m + 1) * τ m ≤ 1`
  have h4 : ‖aeval (T.R_X (m + 1)) (h - 1 - P) x₀‖ ≤ (1 / 2 : ℝ) ^ m * ‖y‖ := by
    let T1 : (T.hK.tower p).E (m + 1) →L[ℂ] (T.hK.tower p).E (m + 1) := (T.hK.stages p (m + 1)).T
    have hRext : T.𝔈.ExtendsOp (m + 1)
        ((T.hK.tower p).iterDiag (fun _ => 0) (m + 1) (aeval T1 (h - 1 - P)))
        (aeval (T.R (m + 1)) (h - 1 - P)) :=
      T.extendsOp_aeval_iterDiag_zero (A := T1) (T.hR_zero_mid (m + 1)) (h - 1 - P) hg0
    have hinter : aeval (T.R_X (m + 1)) (h - 1 - P) x₀ =
        T.W.Φ (T.Rhat (m + 1) (aeval (T.R (m + 1)) (h - 1 - P)) (T.W.Ψ x₀)) :=
      congrArg (fun op : WithLp p (Z × Y) →L[ℂ] WithLp p (Z × Y) => op x₀)
        (T.aeval_sandwich_eq (T.hR_zero_mid (m + 1)) (h - 1 - P) hg0)
    have hΨx₀ : T.W.Ψ x₀ = T.𝔈.ι (m + 1) ((T.hK.tower p).J m y) := by
      rw [hx₀]
      change T.W.J₁₂ (T.ι₁ m y) = _
      rw [T.J₁₂_ι₁, T.𝔈.ι_J]
    rw [hinter, hΨx₀, T.Rhat_ι hRext]
    refine (T.W.norm_Φ_apply_le _).trans ((T.norm_ι₁_le (m + 1) _).trans ?_)
    have hest : ‖aeval T1 (h - 1 - P) ((T.hK.tower p).J m y)‖ ≤ ξ * ‖y‖ :=
      (T.hK.outs p m).est y
    have hξt : ξ ≤ B.τ m * (1 / 2 : ℝ) ^ m := (T.hK.outs p m).ξ_tight
    calc B.Λ (m + 1) * ‖aeval T1 (h - 1 - P) ((T.hK.tower p).J m y)‖
        ≤ B.Λ (m + 1) * (ξ * ‖y‖) := mul_le_mul_of_nonneg_left hest (B.Λ_pos _).le
      _ ≤ B.Λ (m + 1) * ((B.τ m * (1 / 2 : ℝ) ^ m) * ‖y‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hξt (norm_nonneg y)) (B.Λ_pos _).le
      _ = (B.Λ (m + 1) * B.τ m) * ((1 / 2 : ℝ) ^ m * ‖y‖) := by ring
      _ ≤ 1 * ((1 / 2 : ℝ) ^ m * ‖y‖) :=
          mul_le_mul_of_nonneg_right (B.Λ_mul_τ_le_one m) (by positivity)
      _ = (1 / 2 : ℝ) ^ m * ‖y‖ := one_mul _
  have hsplit : NormedSpace.exp (c • T.Q_X) x₀ - x₀ - aeval T.Q_X P x₀ =
      (NormedSpace.exp (c • T.Q_X) - aeval T.Q_X h) x₀ +
        ((aeval T.Q_X (h - 1) - aeval (T.R_X (m + 1)) (h - 1)) x₀ -
          (aeval T.Q_X P - aeval (T.R_X (m + 1)) P) x₀) +
        aeval (T.R_X (m + 1)) (h - 1 - P) x₀ := by
    simp only [map_sub, map_one, sub_apply, one_apply_eq_self]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have e1 := ((NormedSpace.exp (c • T.Q_X) - aeval T.Q_X h).le_opNorm x₀).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have e2 := (norm_sub_le _ _).trans (add_le_add
    (((aeval T.Q_X (h - 1) - aeval (T.R_X (m + 1)) (h - 1)).le_opNorm x₀).trans
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
    (((aeval T.Q_X P - aeval (T.R_X (m + 1)) P).le_opNorm x₀).trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))))
  linarith

/-- Every Gaussian polynomial translate `x + P(Q_X) x` lies in the closure of the `exp (i Q_X)`
orbit of `x`. -/
theorem mem_closure_orbit_Q_X (x : WithLp p (Z × Y)) (n : ℕ) :
    x + aeval T.Q_X (gaussPoly n) x ∈
      closure (Set.range fun k : ℕ => (NormedSpace.exp (Complex.I • T.Q_X) ^ k) x) := by
  set P := gaussPoly n with hP
  have key := mem_closure_range_pow_apply (NormedSpace.exp (Complex.I • T.Q_X))
    (1 + aeval T.Q_X P) T.dense_Φ_iUnion_ι₁ (C := 5 * powBound 5 P + Cpow + 5) ?_ x
  · simpa using key
  rintro _ hy ε hε
  obtain ⟨m₀, y, rfl⟩ := Set.mem_iUnion.1 hy
  have hL0 : 0 ≤ lipConst P (5 + 1) := lipConst_nonneg P (by norm_num)
  set A := 2 * ‖T.W.Φ (T.ι₁ m₀ y)‖ + ‖y‖ + lipConst P (5 + 1) * ‖T.W.Φ (T.ι₁ m₀ y)‖ with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N * A ≤ ε := by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (A + 1) by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, ?_⟩
    have h1 : (1 / 2 : ℝ) ^ N * A ≤ (ε / (A + 1)) * (A + 1) :=
      mul_le_mul hN.le (by linarith) hA0 (by positivity)
    rwa [div_mul_cancel₀ _ (by linarith)] at h1
  obtain ⟨m, hm, hsm⟩ := exists_sched_eq_ge n (max m₀ N)
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le (le_of_max_le_left hm)
  have hpowU : NormedSpace.exp (Complex.I • T.Q_X) ^ (T.hK.outs p (m₀ + K)).μ =
      NormedSpace.exp ((((T.hK.outs p (m₀ + K)).μ : ℂ) * Complex.I) • T.Q_X) :=
    exp_smul_pow _ _ _
  refine ⟨(T.hK.outs p (m₀ + K)).μ, ?_, ?_⟩
  · rw [hpowU]; exact (T.norm_exp_Q_X_le (m₀ + K)).trans (by rw [hsm])
  · have hy_eq : T.W.Φ (T.ι₁ m₀ y) = T.W.Φ (T.ι₁ (m₀ + K) (Jpow (T.hK.tower p).J m₀ K y)) := by
      rw [T.ι₁_Jpow]
    have hnorm : ‖Jpow (T.hK.tower p).J m₀ K y‖ = ‖y‖ := LinearIsometry.norm_map _ _
    have hest := T.norm_exp_Q_X_apply_sub_le (m₀ + K) (Jpow (T.hK.tower p).J m₀ K y)
    rw [← hy_eq, hnorm, hsm] at hest
    have hpow : ((1 : ℝ) / 2) ^ (m₀ + K) ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_max_le_right hm)
    rw [hpowU, add_apply, one_apply_eq_self, ← sub_sub]
    exact hest.trans ((mul_le_mul_of_nonneg_right hpow hA0).trans hN)

include T in
/-- `WithLp p (Z × Y)` has `HasHypercyclicExponential` whenever `Y` has a Markushevich basis. -/
theorem hasHypercyclicExponential (hw : SeqWeights p α ω)
    (hinf : ¬ FiniteDimensional ℂ Y) :
    HasHypercyclicExponential (WithLp p (Z × Y)) := by
  have hrank : 1 < Module.rank ℂ (WithLp p (Z × Y)) := by
    refine one_lt_rank_of_not_finiteDimensional fun hfin => hinf ?_
    let sndL : WithLp p (Z × Y) →ₗ[ℂ] Y := (WithLp.fstL p ℂ Z Y |> fun _ => (WithLp.sndL p ℂ Z Y).toLinearMap)
    have hsurj : Function.Surjective sndL := fun y => ⟨WithLp.toLp p (0, y), rfl⟩
    exact Module.Finite.of_surjective sndL hsurj
  have htr : IsTransitive T.Q_X := T.isTransitive_Q_X hw
  refine ⟨T.Q_X, T.spectrum_Q_X, htr, T.spectrum_exp_Q_X, fun x hx => ?_⟩
  exact dense_range_pow_apply htr hrank hx (T.mem_closure_orbit_Q_X x)

end SandwichTower

/-! ### Similarity transport of `HasHypercyclicExponential` -/

/-- `HasHypercyclicExponential` is invariant under continuous linear equivalence. -/
theorem hasHypercyclicExponential_of_equiv {X₁ X₂ : Type*}
    [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [CompleteSpace X₂]
    (e : X₁ ≃L[ℂ] X₂) (h : HasHypercyclicExponential X₁) :
    HasHypercyclicExponential X₂ := by
  obtain ⟨Q₁, hspec₁, htr₁, hexp_spec₁, hdense₁⟩ := h
  let conj : (X₁ →L[ℂ] X₁) →L[ℂ] (X₂ →L[ℂ] X₂) :=
    (ContinuousLinearMap.compL ℂ X₂ X₁ X₂ (e : X₁ →L[ℂ] X₂)).comp
      ((ContinuousLinearMap.compL ℂ X₂ X₁ X₁).flip (e.symm : X₂ →L[ℂ] X₁))
  have hconj_apply : ∀ A : X₁ →L[ℂ] X₁, conj A = (e : X₁ →L[ℂ] X₂).comp (A.comp (e.symm : X₂ →L[ℂ] X₁)) :=
    fun _ => rfl
  have hconj_pow : ∀ (A : X₁ →L[ℂ] X₁) (n : ℕ), conj (A ^ n) = (conj A) ^ n := fun A n => by
    induction n with
    | zero =>
      ext x
      simp [hconj_apply]
    | succ n ih =>
      rw [pow_succ', pow_succ', ← ih]
      ext x
      simp [hconj_apply]
  have hconj_exp : ∀ A : X₁ →L[ℂ] X₁, conj (NormedSpace.exp A) = NormedSpace.exp (conj A) := fun A => by
    have hsum1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
    have hsum2 := hsum1.map conj.toLinearMap conj.continuous
    change HasSum (fun k : ℕ => conj (((k.factorial : ℂ)⁻¹) • A ^ k))
      (conj (NormedSpace.exp A)) at hsum2
    have heq : (fun k : ℕ => conj (((k.factorial : ℂ)⁻¹) • A ^ k)) =
        fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (conj A) ^ k := funext fun k => by
      rw [map_smul, hconj_pow]
    rw [heq] at hsum2
    exact hsum2.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (conj A))
  let Q₂ : X₂ →L[ℂ] X₂ := conj Q₁
  have hspec₂ : spectrum ℂ Q₂ = {0} := by
    rw [← hspec₁]; exact spectrum_conj e Q₁
  have htr₂ : IsTransitive Q₂ := htr₁.conj e
  have hexp_eq : NormedSpace.exp (Complex.I • Q₂) =
      conj (NormedSpace.exp (Complex.I • Q₁)) := by
    rw [show Complex.I • Q₂ = conj (Complex.I • Q₁) from (map_smul conj Complex.I Q₁).symm,
      ← hconj_exp]
  have hexp_spec₂ : spectrum ℂ (NormedSpace.exp (Complex.I • Q₂)) = {1} := by
    rw [hexp_eq, ← hexp_spec₁]; exact spectrum_conj e (NormedSpace.exp (Complex.I • Q₁))
  refine ⟨Q₂, hspec₂, htr₂, hexp_spec₂, fun x hx => ?_⟩
  have hx' : e.symm x ≠ 0 := fun h0 => hx (by simpa using congrArg e h0)
  have hrange : (Set.range fun n : ℕ => (NormedSpace.exp (Complex.I • Q₂) ^ n) x) =
      e '' (Set.range fun n : ℕ => (NormedSpace.exp (Complex.I • Q₁) ^ n) (e.symm x)) := by
    ext y
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨(NormedSpace.exp (Complex.I • Q₁) ^ n) (e.symm x), ⟨n, rfl⟩, ?_⟩
      rw [hexp_eq, ← hconj_pow, hconj_apply]
      rfl
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨n, ?_⟩
      rw [hexp_eq, ← hconj_pow, hconj_apply]
      rfl
  rw [hrange, dense_iff_closure_eq]
  refine Set.eq_univ_of_subset ?_ rfl
  calc (Set.univ : Set X₂) = e '' Set.univ := (Set.image_univ_of_surjective e.surjective).symm
    _ = e '' closure (Set.range fun n : ℕ => (NormedSpace.exp (Complex.I • Q₁) ^ n) (e.symm x)) := by
        rw [(hdense₁ (e.symm x) hx').closure_eq]
    _ ⊆ closure (e '' Set.range fun n : ℕ => (NormedSpace.exp (Complex.I • Q₁) ^ n) (e.symm x)) :=
        image_closure_subset_closure_image e.continuous

/-! ### Finite-dimensional `Y` absorption (`Z × Y ≃L[ℂ] Z`) -/

private def seqLp_prod_fin_equiv (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (n : ℕ) :
    (SeqLp p × (Fin n → ℂ)) ≃L[ℂ] SeqLp p := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hmem_to : ∀ (z : SeqLp p) (v : Fin n → ℂ),
      Memℓp (fun k : ℕ => if h : k < n then v ⟨k, h⟩ else (z : ℕ → ℂ) (k - n)) p := fun z v => by
    refine memℓp_gen ?_
    rw [← summable_nat_add_iff n]
    have hs : Summable fun k : ℕ => ‖(z : ℕ → ℂ) k‖ ^ p.toReal := (memℓp_gen_iff hP).1 z.2
    refine hs.congr fun k => ?_
    have hnk : ¬ k + n < n := by omega
    rw [dite_eq_right hnk, Nat.add_sub_cancel]
  have hmem_inv : ∀ (w : SeqLp p), Memℓp (fun k : ℕ => (w : ℕ → ℂ) (k + n)) p := fun w => by
    refine memℓp_gen ?_
    exact (summable_nat_add_iff n).2 ((memℓp_gen_iff hP).1 w.2)
  let eLin : (SeqLp p × (Fin n → ℂ)) ≃ₗ[ℂ] SeqLp p :=
    { toFun := fun q => ⟨fun k => if h : k < n then q.2 ⟨k, h⟩ else (q.1 : ℕ → ℂ) (k - n),
        hmem_to q.1 q.2⟩
      invFun := fun w => (⟨fun k => (w : ℕ → ℂ) (k + n), hmem_inv w⟩, fun i => (w : ℕ → ℂ) i)
      map_add' := fun _ _ => lp.ext (funext fun k => by
        simp only [Prod.fst_add, Prod.snd_add, lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp)
      map_smul' := fun _ _ => lp.ext (funext fun k => by
        simp only [Prod.smul_fst, Prod.smul_snd, lp.coeFn_smul, Pi.smul_apply,
          RingHom.id_apply]; split_ifs <;> simp)
      left_inv := fun ⟨z, v⟩ => Prod.ext
        (lp.ext (funext fun k => by
          change (if h : k + n < n then v ⟨k + n, h⟩ else (z : ℕ → ℂ) (k + n - n)) = (z : ℕ → ℂ) k
          rw [dite_eq_right (by omega), Nat.add_sub_cancel]))
        (funext fun k => by
          change (if h : (k : ℕ) < n then v ⟨k, h⟩ else _) = v k
          rw [dite_eq_left k.2])
      right_inv := fun w => lp.ext (funext fun k => by
        change (if h : k < n then (w : ℕ → ℂ) k else (w : ℕ → ℂ) (k - n + n)) = (w : ℕ → ℂ) k
        split_ifs with h
        · rfl
        · rw [Nat.sub_add_cancel (not_lt.1 h)]) }
  have hcont_to : Continuous eLin := by
    let C : ℝ := 1 + (n : ℝ)
    refine AddMonoidHomClass.continuous_of_bound eLin C fun ⟨z, v⟩ => ?_
    have hsplit : eLin (z, v) =
        eLin (z, 0) + ∑ i : Fin n, v i • (lp.single p (i : ℕ) (1 : ℂ) : SeqLp p) := by
      refine lp.ext (funext fun k => ?_)
      rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_sum, Finset.sum_apply]
      change (if h : k < n then v ⟨k, h⟩ else (z : ℕ → ℂ) (k - n)) =
        (if h : k < n then (0 : ℂ) else (z : ℕ → ℂ) (k - n)) +
          ∑ i : Fin n, ((v i • (lp.single p (i : ℕ) (1 : ℂ) : SeqLp p) : SeqLp p) : ℕ → ℂ) k
      by_cases hk : k < n
      · rw [dite_eq_left hk, dite_eq_left hk, zero_add]
        rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
        · simp [lp.coeFn_single]
        · intro i _ hi
          have hne : k ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
          simp [lp.coeFn_single, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hk, dite_eq_right hk]
        have hsum0 : ∑ i : Fin n,
            ((v i • (lp.single p (i : ℕ) (1 : ℂ) : SeqLp p) : SeqLp p) : ℕ → ℂ) k = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have hne : k ≠ (i : ℕ) := by omega
            simp [lp.coeFn_single, hne]
        rw [hsum0, add_zero]
    have hnorm_z : ‖eLin (z, 0)‖ = ‖z‖ := by
      rw [lp.norm_eq_tsum_rpow hP, lp.norm_eq_tsum_rpow hP]
      congr 1
      have hs : Summable fun k : ℕ => ‖(eLin (z, 0) : ℕ → ℂ) k‖ ^ p.toReal :=
        (memℓp_gen_iff hP).1 (eLin (z, 0)).2
      rw [← hs.sum_add_tsum_nat_add n]
      have hfirst : ∑ k ∈ Finset.range n, ‖(eLin (z, 0) : ℕ → ℂ) k‖ ^ p.toReal = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk' : k < n := Finset.mem_range.1 hk
          change ‖if h : k < n then (0 : ℂ) else _‖ ^ p.toReal = 0
          rw [dite_eq_left hk', norm_zero, Real.zero_rpow hP.ne']
      rw [hfirst, zero_add]
      refine tsum_congr fun k => ?_
      change ‖if h : k + n < n then (0 : ℂ) else (z : ℕ → ℂ) (k + n - n)‖ ^ p.toReal = _
      rw [dite_eq_right (by omega), Nat.add_sub_cancel]
    rw [hsplit]
    calc ‖eLin (z, 0) + ∑ i : Fin n, v i • (lp.single p (i : ℕ) (1 : ℂ) : SeqLp p)‖
        ≤ ‖eLin (z, 0)‖ + ∑ i : Fin n, ‖v i • (lp.single p (i : ℕ) (1 : ℂ) : SeqLp p)‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ = ‖z‖ + ∑ i : Fin n, ‖v i‖ := by
          rw [hnorm_z]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, lp.norm_single (zero_lt_one.trans_le Fact.out), norm_one, mul_one]
      _ ≤ ‖(z, v)‖ + ∑ _i : Fin n, ‖(z, v)‖ := by
          refine add_le_add (le_max_left _ _) (Finset.sum_le_sum fun i _ => ?_)
          exact (norm_le_pi_norm v i).trans (le_max_right _ _)
      _ = C * ‖(z, v)‖ := by simp [C]; ring
  have hcont_inv : Continuous eLin.symm := by
    refine AddMonoidHomClass.continuous_of_bound eLin.symm 1 fun w => ?_
    rw [one_mul, Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖(⟨fun k => (w : ℕ → ℂ) (k + n), hmem_inv w⟩ : SeqLp p)‖ ≤ ‖w‖
      rw [lp.norm_eq_tsum_rpow hP, lp.norm_eq_tsum_rpow hP]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by positivity)
      have hs : Summable fun k : ℕ => ‖(w : ℕ → ℂ) k‖ ^ p.toReal := (memℓp_gen_iff hP).1 w.2
      rw [← hs.sum_add_tsum_nat_add n]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => by positivity)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => ?_
      exact lp.norm_apply_le_norm hp0 w i
  exact { toLinearEquiv := eLin, continuous_toFun := hcont_to, continuous_invFun := hcont_inv }

private def c0_prod_fin_equiv (n : ℕ) : (C0 × (Fin n → ℂ)) ≃L[ℂ] C0 := by
  let eLin : (C0 × (Fin n → ℂ)) ≃ₗ[ℂ] C0 :=
    { toFun := fun q =>
        ⟨⟨fun k => if h : k < n then q.2 ⟨k, h⟩ else q.1 (k - n), continuous_of_discreteTopology⟩,
         by
           rw [tendsto_cocompact_nat_iff]
           have h1 : Tendsto (fun k => q.1 (k - n)) atTop (𝓝 0) :=
             (tendsto_cocompact_nat_iff.1 (ZeroAtInftyContinuousMap.zero_at_infty' q.1)).comp
               (tendsto_atTop_atTop.2 fun b => ⟨b + n, fun a ha => by omega⟩)
           exact h1.congr' (eventually_atTop.2 ⟨n, fun k hk => by
             show q.1 (k - n) = if h : k < n then q.2 ⟨k, h⟩ else q.1 (k - n)
             rw [dite_eq_right (not_lt.2 hk)]⟩)⟩
      invFun := fun w =>
        (⟨⟨fun k => w (k + n), continuous_of_discreteTopology⟩,
          tendsto_cocompact_nat_iff.2 <|
            (tendsto_cocompact_nat_iff.1 (ZeroAtInftyContinuousMap.zero_at_infty' w)).comp
              (tendsto_add_atTop_nat n)⟩,
         fun i => w i)
      map_add' := fun q₁ q₂ => ZeroAtInftyContinuousMap.ext fun k => by
        change (if h : k < n then (q₁ + q₂).2 ⟨k, h⟩ else (q₁ + q₂).1 (k - n)) =
          (if h : k < n then q₁.2 ⟨k, h⟩ else q₁.1 (k - n)) +
          (if h : k < n then q₂.2 ⟨k, h⟩ else q₂.1 (k - n))
        split_ifs <;> rfl
      map_smul' := fun r q => ZeroAtInftyContinuousMap.ext fun k => by
        change (if h : k < n then (r • q).2 ⟨k, h⟩ else (r • q).1 (k - n)) =
          r • (if h : k < n then q.2 ⟨k, h⟩ else q.1 (k - n))
        split_ifs <;> rfl
      left_inv := fun ⟨z, v⟩ => Prod.ext
        (ZeroAtInftyContinuousMap.ext fun k => by
          change (if h : k + n < n then v ⟨k + n, h⟩ else z (k + n - n)) = z k
          rw [dite_eq_right (by omega), Nat.add_sub_cancel])
        (funext fun k => by
          change (if h : (k : ℕ) < n then v ⟨k, h⟩ else _) = v k
          rw [dite_eq_left k.2])
      right_inv := fun w => ZeroAtInftyContinuousMap.ext fun k => by
        change (if h : k < n then w k else w (k - n + n)) = w k
        split_ifs with h
        · rfl
        · rw [Nat.sub_add_cancel (not_lt.1 h)] }
  have hcont_to : Continuous eLin := by
    refine AddMonoidHomClass.continuous_of_bound eLin 1 fun ⟨z, v⟩ => ?_
    change ‖eLin (z, v)‖ ≤ 1 * ‖(z, v)‖
    rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun k => ?_
    change ‖if h : k < n then v ⟨k, h⟩ else z (k - n)‖ ≤ max ‖z‖ ‖v‖
    split_ifs with hk
    · exact (norm_le_pi_norm v ⟨k, hk⟩).trans (le_max_right _ _)
    · have h1 := BoundedContinuousFunction.norm_coe_le_norm z.toBCF (k - n)
      rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h1
      exact h1.trans (le_max_left _ _)
  have hcont_inv : Continuous eLin.symm := by
    refine AddMonoidHomClass.continuous_of_bound eLin.symm 1 fun w => ?_
    rw [one_mul, Prod.norm_def]
    refine max_le ?_ ?_
    · change ‖(eLin.symm w).1‖ ≤ ‖w‖
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg w)).2 fun k => ?_
      have h1 := BoundedContinuousFunction.norm_coe_le_norm w.toBCF (k + n)
      rwa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h1
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i => ?_
      have h1 := BoundedContinuousFunction.norm_coe_le_norm w.toBCF i
      rwa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at h1
  exact { toLinearEquiv := eLin, continuous_toFun := hcont_to, continuous_invFun := hcont_inv }

/-! ### Theorem 1.1: Universal Hypercyclicity on `SeqLp p × Y` and `C0 × Y` -/

/-- **Theorem 1.1 (`ℓ^p` case, `1 ≤ p < ∞`)**: for every `1 ≤ p < ∞` and every separable complex
Banach space `Y`, `SeqLp p × Y` admits a transitive quasinilpotent `Q` whose exponential
`exp (i Q)` is universally hypercyclic with spectrum `{1}`. -/
theorem hasHypercyclicExponential_seqLp_prod (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] :
    HasHypercyclicExponential (SeqLp p × Y) := by
  by_cases hfin : FiniteDimensional ℂ Y
  · let eY : Y ≃L[ℂ] (Fin (Module.finrank ℂ Y) → ℂ) :=
      (Module.finBasis ℂ Y).equivFun.toContinuousLinearEquiv
    let e : (SeqLp p × Y) ≃L[ℂ] SeqLp p :=
      ((ContinuousLinearEquiv.refl ℂ (SeqLp p)).prodCongr eY).trans
        (seqLp_prod_fin_equiv p hp (Module.finrank ℂ Y))
    exact hasHypercyclicExponential_of_equiv e.symm (hasHypercyclicExponential_seqLp p hp)
  · obtain ⟨B⟩ := exists_markushevichBasis (Y := Y) hfin
    let H := seqHost_seqLp p hp
    rcases eq_or_ne p 1 with rfl | hp1
    · have hw := seqWeights_l1
      let T := mkSandwichTower hw.α_pos hw.α_lt_one hw.ω_pos H B
      exact hasHypercyclicExponential_of_equiv
        (WithLp.prodContinuousLinearEquiv 1 ℂ (SeqLp 1) Y)
        (T.hasHypercyclicExponential hw hfin)
    · have hw := seqWeights_lp p (lt_of_le_of_ne Fact.out hp1.symm) hp
      let T := mkSandwichTower hw.α_pos hw.α_lt_one hw.ω_pos H B
      exact hasHypercyclicExponential_of_equiv
        (WithLp.prodContinuousLinearEquiv p ℂ (SeqLp p) Y)
        (T.hasHypercyclicExponential hw hfin)

/-- **Theorem 1.1 (`c₀` case)**: for every separable complex Banach space `Y`, `C0 × Y` admits a
transitive quasinilpotent `Q` whose exponential `exp (i Q)` is universally hypercyclic with
spectrum `{1}`. -/
theorem hasHypercyclicExponential_c0_prod
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace Y] :
    HasHypercyclicExponential (C0 × Y) := by
  by_cases hfin : FiniteDimensional ℂ Y
  · let eY : Y ≃L[ℂ] (Fin (Module.finrank ℂ Y) → ℂ) :=
      (Module.finBasis ℂ Y).equivFun.toContinuousLinearEquiv
    let e : (C0 × Y) ≃L[ℂ] C0 :=
      ((ContinuousLinearEquiv.refl ℂ C0).prodCongr eY).trans
        (c0_prod_fin_equiv (Module.finrank ℂ Y))
    exact hasHypercyclicExponential_of_equiv e.symm hasHypercyclicExponential_c0
  · obtain ⟨B⟩ := exists_markushevichBasis (Y := Y) hfin
    let H := seqHost_c0
    have hw := seqWeights_c0
    let T := mkSandwichTower hw.α_pos hw.α_lt_one hw.ω_pos H B
    exact hasHypercyclicExponential_of_equiv
      (WithLp.prodContinuousLinearEquiv ⊤ ℂ C0 Y)
      (T.hasHypercyclicExponential hw hfin)

/-! ### Complemented-subspace formulation of Theorem 1.1 -/

/-- A continuous linear projection `P : X →L[ℂ] X` (`P ∘ P = P`) decomposes `X` into
`range P × ker P`. -/
def equivRangeProdKerOfIdempotent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (P : X →L[ℂ] X) (hP : P.comp P = P) :
    X ≃L[ℂ] (LinearMap.range (P : X →ₗ[ℂ] X) × LinearMap.ker (P : X →ₗ[ℂ] X)) := by
  have hPP : ∀ x, P (P x) = P x := fun x => congrArg (fun f : X →L[ℂ] X => f x) hP
  have hker : ∀ x, x - P x ∈ LinearMap.ker (P : X →ₗ[ℂ] X) := fun x => by
    rw [LinearMap.mem_ker]; change P (x - P x) = 0; rw [map_sub, hPP, sub_self]
  let toL : X →L[ℂ] (LinearMap.range (P : X →ₗ[ℂ] X) × LinearMap.ker (P : X →ₗ[ℂ] X)) :=
    (P.codRestrict (LinearMap.range (P : X →ₗ[ℂ] X)) fun x => ⟨x, rfl⟩).prod
      ((1 - P).codRestrict (LinearMap.ker (P : X →ₗ[ℂ] X)) hker)
  let invL : (LinearMap.range (P : X →ₗ[ℂ] X) × LinearMap.ker (P : X →ₗ[ℂ] X)) →L[ℂ] X :=
    (LinearMap.range (P : X →ₗ[ℂ] X)).subtypeL.comp (ContinuousLinearMap.fst ℂ _ _) +
      (LinearMap.ker (P : X →ₗ[ℂ] X)).subtypeL.comp (ContinuousLinearMap.snd ℂ _ _)
  refine
    { toLinearEquiv :=
        { toFun := toL
          invFun := invL
          map_add' := toL.map_add'
          map_smul' := toL.map_smul'
          left_inv := fun x => by
            change P x + (x - P x) = x; abel
          right_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => by
            obtain ⟨a, rfl⟩ := hu
            have hPv : P v = 0 := hv
            ext
            · change P (P a + v) = P a
              rw [map_add, hPP, hPv, add_zero]
            · change (P a + v) - P (P a + v) = v
              rw [map_add, hPP, hPv, add_zero, add_sub_cancel_left] }
      continuous_toFun := toL.continuous
      continuous_invFun := invL.continuous }

/-- Any separable complex Banach space `X` containing a complemented copy of `ℓ^p` (`1 ≤ p < ∞`)
satisfies `HasHypercyclicExponential X`. -/
theorem hasHypercyclicExponential_of_complemented_seqLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (P : X →L[ℂ] X) (hP : P.comp P = P)
    (eZ : LinearMap.range (P : X →ₗ[ℂ] X) ≃L[ℂ] SeqLp p) :
    HasHypercyclicExponential X := by
  have : CompleteSpace (LinearMap.ker (P : X →ₗ[ℂ] X)) := P.isClosed_ker.completeSpace_coe
  have : SecondCountableTopology X :=
    UniformSpace.secondCountable_of_separable X
  let e : X ≃L[ℂ] (SeqLp p × LinearMap.ker (P : X →ₗ[ℂ] X)) :=
    (equivRangeProdKerOfIdempotent P hP).trans
      (eZ.prodCongr (ContinuousLinearEquiv.refl ℂ _))
  exact hasHypercyclicExponential_of_equiv e.symm
    (hasHypercyclicExponential_seqLp_prod p hp (LinearMap.ker (P : X →ₗ[ℂ] X)))

/-- Any separable complex Banach space `X` containing a complemented copy of `c₀` satisfies
`HasHypercyclicExponential X`. -/
theorem hasHypercyclicExponential_of_complemented_c0
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (P : X →L[ℂ] X) (hP : P.comp P = P)
    (eZ : LinearMap.range (P : X →ₗ[ℂ] X) ≃L[ℂ] C0) :
    HasHypercyclicExponential X := by
  have : CompleteSpace (LinearMap.ker (P : X →ₗ[ℂ] X)) := P.isClosed_ker.completeSpace_coe
  have : SecondCountableTopology X :=
    UniformSpace.secondCountable_of_separable X
  let e : X ≃L[ℂ] (C0 × LinearMap.ker (P : X →ₗ[ℂ] X)) :=
    (equivRangeProdKerOfIdempotent P hP).trans
      (eZ.prodCongr (ContinuousLinearEquiv.refl ℂ _))
  exact hasHypercyclicExponential_of_equiv e.symm
    (hasHypercyclicExponential_c0_prod (LinearMap.ker (P : X →ₗ[ℂ] X)))

end Paper2
