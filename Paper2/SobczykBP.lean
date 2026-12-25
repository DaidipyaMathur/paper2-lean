module

public import Paper2.MainTheorem
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Sobczyk's Theorem, the Bessaga–Pełczyński Theorem, and Corollaries 1.2–1.3

This file formalizes two classical Banach-space complementation theorems directly from Mathlib
primitives (with zero `sorry`s) and derives **Corollary 1.2** and **Corollary 1.3** of Paper 2:

1. **Sobczyk's Theorem (`sobczyk_projection`, Veech 1971 cluster-point proof)**:
   Every isomorphic copy `J : C0 →L[ℂ] X` of `c₀(ℕ)` inside a separable complex normed space `X`
   (with lower bound `c * ‖a‖ ≤ ‖J a‖`, `c > 0`) admits a bounded linear left inverse
   `Q : X →L[ℂ] C0` with `Q (J a) = a` and `‖Q‖ ≤ 2 * c⁻¹`. In particular, `P = J ∘ Q` is a
   bounded projection onto `range J` (with `‖P‖ ≤ 2` when `J` is isometric).
   Combined with `hasHypercyclicExponential_of_complemented_c0`, this yields **Corollary 1.2**
   (`hasHypercyclicExponential_of_c0_embedding` and `hasHypercyclicExponential_of_c0_subspace`).

2. **Bessaga–Pełczyński Theorem (`bessaga_pelczynski_projection`, 1958)**:
   If `J : C0 →L[ℂ] StrongDual ℂ X` is an isomorphic embedding of `c₀(ℕ)` into the dual `X*` of a
   complex Banach space `X`, then `X` contains a complemented isomorphic copy of `ℓ¹(ℕ)` (`SeqLp 1`).
   Combined with `hasHypercyclicExponential_of_complemented_seqLp`, this yields **Corollary 1.3**
   (`hasHypercyclicExponential_of_c0_in_dual` and `hasHypercyclicExponential_of_c0_subspace_dual`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace Paper2

open TransitiveOperators

/-! ### Part 1: Sobczyk's Theorem (Veech 1971) and Corollary 1.2 -/

/-- **Sobczyk's Theorem (Veech 1971)**: if `X` is a separable complex normed space and
`J : C0 →L[ℂ] X` satisfies `c * ‖a‖ ≤ ‖J a‖` (`c > 0`), then there exists a bounded linear map
`Q : X →L[ℂ] C0` with `Q (J a) = a` for all `a : C0` and `‖Q‖ ≤ 2 * c⁻¹`.
In particular, `J.comp Q` is a bounded projection onto `range J` (of norm `≤ 2` when `J` is
isometric). -/
theorem sobczyk_projection
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [TopologicalSpace.SeparableSpace X]
    (J : C0 →L[ℂ] X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖) :
    ∃ Q : X →L[ℂ] C0,
      (∀ a : C0, Q (J a) = a) ∧ ‖Q‖ ≤ 2 * c⁻¹ := by
  let M : ℝ := c⁻¹
  have hM_pos : 0 < M := inv_pos.2 hc
  have hle : ∀ a : C0, ‖a‖ ≤ M * ‖J a‖ := fun a =>
    calc ‖a‖ = c⁻¹ * (c * ‖a‖) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ M * ‖J a‖ := mul_le_mul_of_nonneg_left (hJ a) hM_pos.le
  have hJ_inj : Function.Injective J := fun a₁ a₂ h => by
    have h0 : ‖a₁ - a₂‖ ≤ 0 := by
      have hsub : J (a₁ - a₂) = 0 := by rw [map_sub, h, sub_self]
      simpa [hsub] using hle (a₁ - a₂)
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  -- Coordinate functionals on `Y = range J`, extended to `X` by Hahn–Banach
  let Y : Subspace ℂ X := LinearMap.range (J : C0 →ₗ[ℂ] X)
  let eY : C0 ≃ₗ[ℂ] Y := LinearEquiv.ofInjective (J : C0 →ₗ[ℂ] X) hJ_inj
  let yn (n : ℕ) : StrongDual ℂ Y :=
    LinearMap.mkContinuous
      { toFun := fun y => (eY.symm y) n
        map_add' := fun y₁ y₂ => by rw [map_add]; rfl
        map_smul' := fun r y => by rw [map_smul]; rfl }
      M fun y => by
        have hJy : J (eY.symm y) = y.1 := congrArg Subtype.val (eY.apply_symm_apply y)
        calc ‖(eY.symm y) n‖ ≤ ‖eY.symm y‖ := by
              rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
              exact BoundedContinuousFunction.norm_coe_le_norm (eY.symm y).toBCF n
          _ ≤ M * ‖J (eY.symm y)‖ := hle _
          _ = M * ‖y‖ := by rw [hJy]; rfl
  have hyn_norm : ∀ n, ‖yn n‖ ≤ M := fun n => LinearMap.mkContinuous_norm_le _ hM_pos.le _
  choose xn hxn_ext hxn_norm using fun n : ℕ => exists_extension_norm_eq Y (yn n)
  have hxn_le : ∀ n, ‖xn n‖ ≤ M := fun n => (hxn_norm n).le.trans (hyn_norm n)
  have hxn_J : ∀ (n : ℕ) (a : C0), xn n (J a) = a n := fun n a => by
    have h1 : xn n (J a) = yn n ⟨J a, ⟨a, rfl⟩⟩ := hxn_ext n ⟨J a, ⟨a, rfl⟩⟩
    have h2 : eY.symm ⟨J a, ⟨a, rfl⟩⟩ = a := eY.symm_apply_apply a
    change xn n (J a) = (eY.symm ⟨J a, ⟨a, rfl⟩⟩) n at h1
    rwa [h2] at h1
  -- Weak*-compact sets `K = M B_{X*}` and `K₀ = K ∩ Y⊥`
  let K : Set (WeakDual ℂ X) :=
    WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ X) M
  have hK_compact : IsCompact K := WeakDual.isCompact_closedBall (0 : StrongDual ℂ X) M
  have hmemK : ∀ f : WeakDual ℂ X, f ∈ K ↔ ‖WeakDual.toStrongDual f‖ ≤ M := fun f => by
    simp [K, Metric.mem_closedBall, dist_zero_right]
  let Yperp : Set (WeakDual ℂ X) := ⋂ a : C0, { f : WeakDual ℂ X | f (J a) = 0 }
  have hYperp_closed : IsClosed Yperp :=
    isClosed_iInter fun a =>
      isClosed_singleton.preimage
        (WeakDual.continuous_eval (continuous_id : Continuous (id : WeakDual ℂ X → WeakDual ℂ X))
          (J a))
  let K₀ : Set (WeakDual ℂ X) := K ∩ Yperp
  have hK₀_compact : IsCompact K₀ := hK_compact.inter_right hYperp_closed
  have hK₀_nonempty : K₀.Nonempty := by
    refine ⟨0, (hmemK 0).2 ?_, Set.mem_iInter.2 fun a => rfl⟩
    change ‖(0 : StrongDual ℂ X)‖ ≤ M
    rw [norm_zero]; exact hM_pos.le
  -- Countable separating sequence `u : ℕ → X` with `‖u k‖ ≤ 1`
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense X
  obtain ⟨v, hv⟩ := hDcount.exists_eq_range hDdense.nonempty
  let u : ℕ → X := fun k => (((1 + ‖v k‖)⁻¹ : ℝ) : ℂ) • v k
  have hu_norm : ∀ k, ‖u k‖ ≤ 1 := fun k => by
    have hpos : 0 < 1 + ‖v k‖ := by positivity
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
    calc (1 + ‖v k‖)⁻¹ * ‖v k‖ ≤ (1 + ‖v k‖)⁻¹ * (1 + ‖v k‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hpos).le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hu_sep : ∀ f g : WeakDual ℂ X, (∀ k, f (u k) = g (u k)) → f = g := fun f g h => by
    have hv_eq : ∀ k, WeakDual.toStrongDual f (v k) = WeakDual.toStrongDual g (v k) := fun k => by
      have hpos : (1 + ‖v k‖ : ℝ) ≠ 0 := by positivity
      have hvk : v k = ((1 + ‖v k‖ : ℝ) : ℂ) • u k := by
        dsimp only [u]
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos]
        simp
      calc WeakDual.toStrongDual f (v k)
          = WeakDual.toStrongDual f (((1 + ‖v k‖ : ℝ) : ℂ) • u k) := by
              congr 1;
        _ = ((1 + ‖v k‖ : ℝ) : ℂ) • f (u k) := map_smul (WeakDual.toStrongDual f) _ _
        _ = ((1 + ‖v k‖ : ℝ) : ℂ) • g (u k) := by rw [h k]
        _ = WeakDual.toStrongDual g (((1 + ‖v k‖ : ℝ) : ℂ) • u k) :=
            (map_smul (WeakDual.toStrongDual g) _ _).symm
        _ = WeakDual.toStrongDual g (v k) := by rw [← hvk]
    have heq_strong : WeakDual.toStrongDual f = WeakDual.toStrongDual g := by
      refine ContinuousLinearMap.ext_on (hDdense.mono Submodule.subset_span) ?_
      intro x hx
      rw [hv] at hx
      obtain ⟨k, rfl⟩ := hx
      exact hv_eq k
    exact WeakDual.toStrongDual.injective heq_strong
  -- Weak*-continuous pseudometric `d` on `K ×ˢ K`
  let dTerm (k : ℕ) (p : WeakDual ℂ X × WeakDual ℂ X) : ℝ :=
    (1 / 2 : ℝ) ^ k * ‖p.1 (u k) - p.2 (u k)‖
  let d (p : WeakDual ℂ X × WeakDual ℂ X) : ℝ := ∑' k : ℕ, dTerm k p
  have hdom_summ : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k * (2 * M) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (2 * M)
  have hdTerm_bound : ∀ (k : ℕ) (p : WeakDual ℂ X × WeakDual ℂ X),
      p ∈ K ×ˢ K → ‖dTerm k p‖ ≤ (1 / 2 : ℝ) ^ k * (2 * M) := fun k p hp => by
    have h1 : ‖WeakDual.toStrongDual p.1‖ ≤ M := (hmemK p.1).1 hp.1
    have h2 : ‖WeakDual.toStrongDual p.2‖ ≤ M := (hmemK p.2).1 hp.2
    have hnonneg : 0 ≤ dTerm k p := by dsimp only [dTerm]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖p.1 (u k) - p.2 (u k)‖
        ≤ ‖WeakDual.toStrongDual p.1 (u k)‖ + ‖WeakDual.toStrongDual p.2 (u k)‖ :=
          norm_sub_le _ _
      _ ≤ ‖WeakDual.toStrongDual p.1‖ * ‖u k‖ + ‖WeakDual.toStrongDual p.2‖ * ‖u k‖ :=
          add_le_add ((WeakDual.toStrongDual p.1).le_opNorm _)
            ((WeakDual.toStrongDual p.2).le_opNorm _)
      _ ≤ M * 1 + M * 1 :=
          add_le_add
            (mul_le_mul h1 (hu_norm k) (norm_nonneg _) hM_pos.le)
            (mul_le_mul h2 (hu_norm k) (norm_nonneg _) hM_pos.le)
      _ = 2 * M := by ring
  have hd_summ : ∀ p ∈ K ×ˢ K, Summable fun k : ℕ => dTerm k p := fun p hp =>
    Summable.of_norm_bounded hdom_summ fun k => hdTerm_bound k p hp
  have hd_cont : ContinuousOn d (K ×ˢ K) := by
    refine continuousOn_tsum (fun k => ?_) hdom_summ hdTerm_bound
    have hc1 : Continuous fun p : WeakDual ℂ X × WeakDual ℂ X => p.1 (u k) :=
      (WeakDual.continuous_eval (continuous_id : Continuous (id : WeakDual ℂ X → WeakDual ℂ X))
        (u k)).comp continuous_fst
    have hc2 : Continuous fun p : WeakDual ℂ X × WeakDual ℂ X => p.2 (u k) :=
      (WeakDual.continuous_eval (continuous_id : Continuous (id : WeakDual ℂ X → WeakDual ℂ X))
        (u k)).comp continuous_snd
    exact (continuous_const.mul ((hc1.sub hc2).norm)).continuousOn
  have hd_self : ∀ f : WeakDual ℂ X, d (f, f) = 0 := fun f => by
    simp [d, dTerm]
  have hd_eq_of_le_zero : ∀ p ∈ K ×ˢ K, d p ≤ 0 → p.1 = p.2 := fun p hp hle0 => by
    refine hu_sep p.1 p.2 fun k => ?_
    have hterm_le : dTerm k p ≤ 0 :=
      ((hd_summ p hp).le_tsum k fun j _ => by dsimp only [dTerm]; positivity).trans hle0
    have hterm_nn : 0 ≤ dTerm k p := by dsimp only [dTerm]; positivity
    have hterm0 : (1 / 2 : ℝ) ^ k * ‖p.1 (u k) - p.2 (u k)‖ = 0 := le_antisymm hterm_le hterm_nn
    have hpow_ne : ((1 / 2 : ℝ) ^ k) ≠ 0 := by positivity
    have hnorm0 : ‖p.1 (u k) - p.2 (u k)‖ = 0 := (mul_eq_zero.1 hterm0).resolve_left hpow_ne
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  -- Minimizers `zn n ∈ K₀` for `z ↦ d (xnW n, z)`
  let xnW (n : ℕ) : WeakDual ℂ X := StrongDual.toWeakDual (xn n)
  have hxnW_K : ∀ n, xnW n ∈ K := fun n => (hmemK (xnW n)).2 (hxn_le n)
  have hex_min : ∀ n, ∃ z ∈ K₀, ∀ z' ∈ K₀, d (xnW n, z) ≤ d (xnW n, z') := fun n => by
    have hcont_n : ContinuousOn (fun z : WeakDual ℂ X => d (xnW n, z)) K₀ :=
      hd_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun z hz => ⟨hxnW_K n, hz.1⟩
    obtain ⟨z, hz, hmin⟩ := hK₀_compact.exists_isMinOn hK₀_nonempty hcont_n
    exact ⟨z, hz, fun z' hz' => hmin hz'⟩
  choose zn hzn_K₀ hzn_min using hex_min
  -- Perturbed functionals `wn n = xn n - zn n`
  let wn (n : ℕ) : StrongDual ℂ X := xn n - WeakDual.toStrongDual (zn n)
  have hwn_norm : ∀ n, ‖wn n‖ ≤ 2 * M := fun n =>
    calc ‖xn n - WeakDual.toStrongDual (zn n)‖
        ≤ ‖xn n‖ + ‖WeakDual.toStrongDual (zn n)‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hxn_le n) ((hmemK (zn n)).1 (hzn_K₀ n).1)
      _ = 2 * M := by ring
  have hwn_J : ∀ (n : ℕ) (a : C0), wn n (J a) = a n := fun n a => by
    have hzn0 : (zn n) (J a) = 0 := Set.mem_iInter.1 (hzn_K₀ n).2 a
    change xn n (J a) - (zn n) (J a) = a n
    rw [hxn_J n a, hzn0, sub_zero]
  -- Pointwise convergence `wn n x → 0` for every `x : X`
  have hwn_tend : ∀ x : X, Tendsto (fun n => wn n x) atTop (𝓝 0) := fun x => by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ n in atTop, ε ≤ ‖wn n x‖ :=
      Filter.frequently_atTop.2 fun N => by
        obtain ⟨n, hn, hge⟩ := hfreq N
        exact ⟨n, hn, by simpa [dist_zero_right] using hge⟩
    let F : Filter ℕ := atTop ⊓ 𝓟 { n : ℕ | ε ≤ ‖wn n x‖ }
    have hF_neBot : F.NeBot := Filter.frequently_iff_neBot.1 hfreq'
    let seq : ℕ → WeakDual ℂ X × WeakDual ℂ X := fun n => (xnW n, zn n)
    have hmap_sub : Filter.map seq F ≤ 𝓟 (K ×ˢ K₀) :=
      Filter.tendsto_principal.2 (Filter.Eventually.of_forall fun n => ⟨hxnW_K n, hzn_K₀ n⟩)
    obtain ⟨⟨xstar, zstar⟩, ⟨hxstar_K, hzstar_K₀⟩, hcl⟩ :=
      (hK_compact.prod hK₀_compact).exists_mapClusterPt hmap_sub
    -- Step 1: `xstar ∈ K₀` (since `xnW n (J a) = a n → 0` along `F ≤ atTop`)
    have hxstar_K₀ : xstar ∈ K₀ := by
      refine ⟨hxstar_K, Set.mem_iInter.2 fun a => ?_⟩
      have hnorm0 : ‖xstar (J a)‖ ≤ 0 := by
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        rw [zero_add]
        have heval_cont : Continuous fun p : WeakDual ℂ X × WeakDual ℂ X => ‖p.1 (J a)‖ :=
          ((WeakDual.continuous_eval
            (continuous_id : Continuous (id : WeakDual ℂ X → WeakDual ℂ X)) (J a)).comp
            continuous_fst).norm
        have hcl_a : MapClusterPt ‖xstar (J a)‖ F (fun n => ‖a n‖) := by
          have h1 := hcl.continuousAt_comp heval_cont.continuousAt
          have hfun : ((fun p : WeakDual ℂ X × WeakDual ℂ X => ‖p.1 (J a)‖) ∘ seq) =
              fun n => ‖a n‖ := funext fun n => by
            change ‖xn n (J a)‖ = ‖a n‖
            rw [hxn_J n a]
          rwa [hfun] at h1
        have ha_tend : Tendsto (fun n => a n) atTop (𝓝 0) :=
          tendsto_cocompact_nat_iff.1 (ZeroAtInftyContinuousMap.zero_at_infty' a)
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha_tend δ hδ
        have hev : ∀ᶠ n in F, ‖a n‖ ≤ δ :=
          Filter.mem_inf_of_left (Filter.eventually_atTop.2 ⟨N, fun n hn => by
            simpa [dist_zero_right] using (hN n hn).le⟩)
        exact isClosed_Iic.mem_of_mapClusterPt hcl_a hev
      exact norm_le_zero_iff.1 hnorm0
    -- Step 2: `d (xstar, zstar) ≤ 0`, hence `xstar = zstar`
    let ψ : WeakDual ℂ X × WeakDual ℂ X → ℝ := fun p => d p - d (p.1, xstar)
    have hψ_cont : ContinuousOn ψ (K ×ˢ K) :=
      hd_cont.sub (hd_cont.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun p hp => ⟨hp.1, hxstar_K⟩)
    have hmap_KK : Filter.map seq F ≤ 𝓟 (K ×ˢ K) :=
      hmap_sub.trans (Filter.principal_mono.2 (Set.prod_mono Set.Subset.rfl Set.inter_subset_left))
    have hcl_ψ : MapClusterPt (ψ (xstar, zstar)) F (ψ ∘ seq) :=
      hcl.tendsto_comp'
        ((hψ_cont (xstar, zstar) ⟨hxstar_K, hzstar_K₀.1⟩).mono_left (inf_le_inf_left _ hmap_KK))
    have hψ_le0 : ψ (xstar, zstar) ≤ 0 :=
      isClosed_Iic.mem_of_mapClusterPt hcl_ψ
        (Filter.Eventually.of_forall fun n => sub_nonpos.2 (hzn_min n xstar hxstar_K₀))
    have hd_le0 : d (xstar, zstar) ≤ 0 := by
      have h : d (xstar, zstar) - d (xstar, xstar) ≤ 0 := hψ_le0
      rwa [hd_self xstar, sub_zero] at h
    have heq_star : xstar = zstar := hd_eq_of_le_zero (xstar, zstar) ⟨hxstar_K, hzstar_K₀.1⟩ hd_le0
    -- Step 3: `ε ≤ ‖xstar x - zstar x‖ = 0`, contradiction
    have hdiff_cont : Continuous fun p : WeakDual ℂ X × WeakDual ℂ X => ‖p.1 x - p.2 x‖ :=
      (((WeakDual.continuous_eval
        (continuous_id : Continuous (id : WeakDual ℂ X → WeakDual ℂ X)) x).comp
        continuous_fst).sub
       ((WeakDual.continuous_eval
        (continuous_id : Continuous (id : WeakDual ℂ X → WeakDual ℂ X)) x).comp
        continuous_snd)).norm
    have hcl_diff : MapClusterPt ‖xstar x - zstar x‖ F (fun n => ‖wn n x‖) :=
      hcl.continuousAt_comp (f := fun p : WeakDual ℂ X × WeakDual ℂ X => ‖p.1 x - p.2 x‖)
        hdiff_cont.continuousAt
    have hev_ge : ∀ᶠ n in F, ε ≤ ‖wn n x‖ :=
      Filter.mem_inf_of_right (Filter.mem_principal_self _)
    have hge_star : ε ≤ ‖xstar x - zstar x‖ :=
      isClosed_Ici.mem_of_mapClusterPt hcl_diff hev_ge
    rw [heq_star, sub_self, norm_zero] at hge_star
    linarith
  -- Assemble `Q : X →L[ℂ] C0` with `Q (J a) = a` and `‖Q‖ ≤ 2 * c⁻¹`
  let QLin : X →ₗ[ℂ] C0 :=
    { toFun := fun x =>
        ⟨⟨fun n => wn n x, continuous_of_discreteTopology⟩,
          tendsto_cocompact_nat_iff.2 (hwn_tend x)⟩
      map_add' := fun x₁ x₂ => ZeroAtInftyContinuousMap.ext fun n => map_add (wn n) x₁ x₂
      map_smul' := fun r x => ZeroAtInftyContinuousMap.ext fun n => map_smul (wn n) r x }
  let Q : X →L[ℂ] C0 :=
    LinearMap.mkContinuous QLin (2 * M) fun x => by
      change ‖QLin x‖ ≤ 2 * M * ‖x‖
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun n => ?_
      change ‖wn n x‖ ≤ 2 * M * ‖x‖
      exact ((wn n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hwn_norm n) (norm_nonneg x))
  refine ⟨Q, fun a => ZeroAtInftyContinuousMap.ext fun n => hwn_J n a,
    LinearMap.mkContinuous_norm_le _ (by positivity) _⟩

/-- **Corollary 1.2 (Sobczyk's Theorem Sweep — embedding form)**: every separable complex Banach
space `X` admitting a bounded linear isomorphic embedding `J : C0 →L[ℂ] X` (`c * ‖a‖ ≤ ‖J a‖`,
`c > 0`, with no complementation hypothesis) satisfies `HasHypercyclicExponential X`. -/
theorem hasHypercyclicExponential_of_c0_embedding
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (J : C0 →L[ℂ] X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖) :
    HasHypercyclicExponential X := by
  obtain ⟨Q, hQJ, _⟩ := sobczyk_projection J hc hJ
  let P : X →L[ℂ] X := J.comp Q
  have hPP : P.comp P = P :=
    ContinuousLinearMap.ext fun x => by
      change J (Q (J (Q x))) = J (Q x)
      rw [hQJ]
  let toL : LinearMap.range (P : X →ₗ[ℂ] X) →L[ℂ] C0 :=
    Q.comp (LinearMap.range (P : X →ₗ[ℂ] X)).subtypeL
  let invL : C0 →L[ℂ] LinearMap.range (P : X →ₗ[ℂ] X) :=
    J.codRestrict _ fun a => ⟨J a, by change J (Q (J a)) = J a; rw [hQJ]⟩
  let eZ : LinearMap.range (P : X →ₗ[ℂ] X) ≃L[ℂ] C0 :=
    { toLinearEquiv :=
        { toFun := toL
          invFun := invL
          map_add' := toL.map_add'
          map_smul' := toL.map_smul'
          left_inv := fun ⟨x, ⟨y, hy⟩⟩ => Subtype.ext (by
            change J (Q x) = x
            rw [← hy]
            change J (Q (J (Q y))) = J (Q y)
            rw [hQJ])
          right_inv := fun a => hQJ a }
      continuous_toFun := toL.continuous
      continuous_invFun := invL.continuous }
  exact hasHypercyclicExponential_of_complemented_c0 P hPP eZ

/-- **Corollary 1.2 (subspace form)**: if a separable complex Banach space `X` contains a subspace
`Y` linearly homeomorphic to `C0` (with no complementation hypothesis), then
`HasHypercyclicExponential X`. -/
theorem hasHypercyclicExponential_of_c0_subspace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (Y : Submodule ℂ X) (e : Y ≃L[ℂ] C0) :
    HasHypercyclicExponential X := by
  let J : C0 →L[ℂ] X := Y.subtypeL.comp e.symm.toContinuousLinearMap
  have hc : 0 < (‖(e : Y →L[ℂ] C0)‖ + 1)⁻¹ := by positivity
  refine hasHypercyclicExponential_of_c0_embedding J hc fun a => ?_
  have hpos : 0 < ‖(e : Y →L[ℂ] C0)‖ + 1 := by positivity
  have h1 : ‖a‖ ≤ (‖(e : Y →L[ℂ] C0)‖ + 1) * ‖J a‖ := by
    calc ‖a‖ = ‖e (e.symm a)‖ := by rw [e.apply_symm_apply]
      _ ≤ ‖(e : Y →L[ℂ] C0)‖ * ‖e.symm a‖ := (e : Y →L[ℂ] C0).le_opNorm _
      _ ≤ (‖(e : Y →L[ℂ] C0)‖ + 1) * ‖e.symm a‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = (‖(e : Y →L[ℂ] C0)‖ + 1) * ‖J a‖ := rfl
  calc (‖(e : Y →L[ℂ] C0)‖ + 1)⁻¹ * ‖a‖
      ≤ (‖(e : Y →L[ℂ] C0)‖ + 1)⁻¹ * ((‖(e : Y →L[ℂ] C0)‖ + 1) * ‖J a‖) :=
        mul_le_mul_of_nonneg_left h1 hc.le
    _ = ‖J a‖ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-! ### Part 2: Bessaga–Pełczyński Theorem (1958) and Corollary 1.3 -/

/-- Standard `k`-th unit vector in `C0`. -/
private def c0Unit (k : ℕ) : C0 :=
  ⟨⟨fun j => if j = k then (1 : ℂ) else 0, continuous_of_discreteTopology⟩,
    tendsto_cocompact_nat_iff.2 <| tendsto_const_nhds.congr'
      (eventually_atTop.2 ⟨k + 1, fun j hj => (ite_eq_right (by omega)).symm⟩)⟩

private theorem eval_sum_c0Unit {ι : Type*} (s : Finset ι) (a : ι → ℂ) (idx : ι → ℕ) (t : ℕ) :
    (∑ i ∈ s, a i • c0Unit (idx i)) t = ∑ i ∈ s, a i * c0Unit (idx i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change (a i • c0Unit (idx i)) t + (∑ j ∈ s, a j • c0Unit (idx j)) t = _
    rw [ih]; rfl

/-- Finite prefix of the Bessaga–Pełczyński inductive sequence `(n_j, x_j)_{j < k}`. -/
private structure BPPrefix {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℕ → StrongDual ℂ X) (c : ℝ) (k : ℕ) where
  idx : Fin k → ℕ
  vec : Fin k → X
  strictMono : StrictMono idx
  norm_le : ∀ j, ‖vec j‖ ≤ 1
  diag : ∀ j, f (idx j) (vec j) = ((c / 2 : ℝ) : ℂ)
  upper : ∀ i j : Fin k, i < j → f (idx i) (vec j) = 0
  lower : ∀ i j : Fin k, j < i → ‖f (idx i) (vec j)‖ ≤ (c / 4) * (1 / 2 : ℝ) ^ ((i : ℕ) + 1)

private def BPPrefix.empty {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (f : ℕ → StrongDual ℂ X) (c : ℝ) : BPPrefix f c 0 where
  idx := Fin.elim0
  vec := Fin.elim0
  strictMono a := a.elim0
  norm_le j := j.elim0
  diag j := j.elim0
  upper i := i.elim0
  lower i := i.elim0

/-- Inductive step of the Bessaga–Pełczyński construction: given a prefix of length `k`, choose
`n_k > n_{k-1}` making `‖f_{n_k}(x_j)‖ ≤ (c/4) 2^{-(k+1)}` for `j < k`, then pick
`x_k ∈ ⋂_{j < k} ker f_{n_j}` with `‖x_k‖ ≤ 1` and `f_{n_k}(x_k) = c/2`. -/
private theorem BPPrefix.exists_extend
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (J : C0 →L[ℂ] StrongDual ℂ X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖)
    (htend : ∀ x : X, Tendsto (fun m => ‖J (c0Unit m) x‖) atTop (𝓝 0))
    {k : ℕ} (P : BPPrefix (fun m => J (c0Unit m)) c k) :
    ∃ P' : BPPrefix (fun m => J (c0Unit m)) c (k + 1),
      (∀ j : Fin k, P'.idx (Fin.castSucc j) = P.idx j) ∧
      (∀ j : Fin k, P'.vec (Fin.castSucc j) = P.vec j) := by
  let f : ℕ → StrongDual ℂ X := fun m => J (c0Unit m)
  have hε : 0 < (c / 4) * (1 / 2 : ℝ) ^ (k + 1) := by positivity
  have hN_ex : ∀ j : Fin k, ∃ N : ℕ, ∀ m ≥ N, ‖f m (P.vec j)‖ < (c / 4) * (1 / 2 : ℝ) ^ (k + 1) :=
    fun j => by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (htend (P.vec j)) _ hε
      exact ⟨N, fun m hm => by
        have h := hN m hm
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h⟩
  choose N hN using hN_ex
  let nk : ℕ := max (Finset.univ.sup fun j : Fin k => P.idx j + 1) (Finset.univ.sup N)
  have hnk_gt : ∀ j : Fin k, P.idx j < nk := fun j =>
    Nat.lt_of_succ_le ((Finset.le_sup (f := fun j : Fin k => P.idx j + 1) (Finset.mem_univ j)).trans
      (le_max_left _ _))
  have hnk_small : ∀ j : Fin k, ‖f nk (P.vec j)‖ ≤ (c / 4) * (1 / 2 : ℝ) ^ (k + 1) := fun j =>
    (hN j nk ((Finset.le_sup (f := N) (Finset.mem_univ j)).trans (le_max_right _ _))).le
  -- Restrict `f nk` to `Fk = ⋂_{j < k} ker (f (P.idx j))` and lower-bound its norm by `c`
  let Fk : Subspace ℂ X := ⨅ j : Fin k, LinearMap.ker (f (P.idx j) : X →ₗ[ℂ] ℂ)
  let g : StrongDual ℂ Fk := (f nk).comp Fk.subtypeL
  obtain ⟨ftil, hftil_ext, hftil_norm⟩ := exists_extension_norm_eq Fk g
  have hmem_span : f nk - ftil ∈ Submodule.span ℂ (Set.range fun j : Fin k => f (P.idx j)) := by
    refine mem_span_of_forall_ker_le (fun j : Fin k => f (P.idx j)) (f nk - ftil) fun y hy => ?_
    have hyFk : y ∈ Fk := (Submodule.mem_iInf _).2 fun j => LinearMap.mem_ker.2 (hy j)
    have heq : ftil y = f nk y := hftil_ext ⟨y, hyFk⟩
    change f nk y - ftil y = 0
    rw [heq, sub_self]
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem_span
  obtain ⟨lam, hlam⟩ := hmem_span
  have hlam_sum : ∑ j : Fin k, lam j • f (P.idx j) = f nk - ftil := by
    rw [← hlam, Finsupp.sum_fintype]
    intro _; exact zero_smul _ _
  let a : C0 := c0Unit nk - ∑ j : Fin k, lam j • c0Unit (P.idx j)
  have hJa : J a = ftil := by
    dsimp only [a]
    rw [map_sub, map_sum]
    have hsum_eq : ∑ j : Fin k, J (lam j • c0Unit (P.idx j)) =
        ∑ j : Fin k, lam j • f (P.idx j) :=
      Finset.sum_congr rfl fun j _ => map_smul J (lam j) (c0Unit (P.idx j))
    rw [hsum_eq, hlam_sum]
    change f nk - (f nk - ftil) = ftil
    abel
  have ha_nk : a nk = 1 := by
    change c0Unit nk nk - (∑ j : Fin k, lam j • c0Unit (P.idx j)) nk = 1
    rw [eval_sum_c0Unit]
    have hsum0 : ∑ j : Fin k, lam j * c0Unit (P.idx j) nk = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hne : nk ≠ P.idx j := (hnk_gt j).ne'
        change lam j * (if nk = P.idx j then (1 : ℂ) else 0) = 0
        rw [ite_eq_right hne, mul_zero]
    rw [hsum0, sub_zero]
    change (if nk = nk then (1 : ℂ) else 0) = 1
    rw [ite_eq_left rfl]
  have ha_ge_one : 1 ≤ ‖a‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖a nk‖ := by rw [ha_nk]
      _ ≤ ‖a‖ := by
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
          exact BoundedContinuousFunction.norm_coe_le_norm a.toBCF nk
  have hg_ge_c : c ≤ ‖g‖ :=
    calc c = c * 1 := (mul_one c).symm
      _ ≤ c * ‖a‖ := mul_le_mul_of_nonneg_left ha_ge_one hc.le
      _ ≤ ‖J a‖ := hJ a
      _ = ‖ftil‖ := by rw [hJa]
      _ = ‖g‖ := hftil_norm
  -- Extract `y ∈ Fk` with `(c / 2) * ‖y‖ < ‖g y‖`, and normalize to `xk`
  have hy_ex : ∃ y : Fk, (c / 2) * ‖y‖ < ‖g y‖ := by
    by_contra hno
    push Not at hno
    have hle : ‖g‖ ≤ c / 2 := g.opNorm_le_bound (by positivity) hno
    linarith
  obtain ⟨y, hy⟩ := hy_ex
  have hgy_pos : 0 < ‖g y‖ := lt_of_le_of_lt (by positivity) hy
  have hgy_ne : g y ≠ 0 := norm_pos_iff.1 hgy_pos
  let xk : X := (((c / 2 : ℝ) : ℂ) / g y) • y.1
  have hxk_norm : ‖xk‖ ≤ 1 := by
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hc)]
    have hy' : (c / 2) * ‖y.1‖ < ‖g y‖ := hy
    calc (c / 2) / ‖g y‖ * ‖y.1‖ = ((c / 2) * ‖y.1‖) / ‖g y‖ := by ring
      _ ≤ ‖g y‖ / ‖g y‖ := div_le_div_of_nonneg_right hy'.le hgy_pos.le
      _ = 1 := div_self hgy_pos.ne'
  have hxk_diag : f nk xk = ((c / 2 : ℝ) : ℂ) := by
    dsimp only [xk]
    rw [map_smul, smul_eq_mul]
    change (((c / 2 : ℝ) : ℂ) / g y) * g y = ((c / 2 : ℝ) : ℂ)
    exact div_mul_cancel₀ _ hgy_ne
  have hxk_ker : ∀ j : Fin k, f (P.idx j) xk = 0 := fun j => by
    have hyj : f (P.idx j) y.1 = 0 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 y.2 j)
    dsimp only [xk]
    rw [map_smul, hyj, smul_zero]
  -- Assemble the extended prefix via `Fin.snoc`
  refine ⟨{
    idx := Fin.snoc P.idx nk
    vec := Fin.snoc P.vec xk
    strictMono := fun i j hij => by
      revert hij
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i' _ => ?_) i
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact hnk_gt i'
      · refine Fin.lastCases (fun h => absurd h (not_lt.2 (Fin.le_last _))) (fun i' h => ?_) i
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact P.strictMono (Fin.castSucc_lt_castSucc_iff.1 h)
    norm_le := fun j => Fin.lastCases (by rw [Fin.snoc_last]; exact hxk_norm)
      (fun j' => by rw [Fin.snoc_castSucc]; exact P.norm_le j') j
    diag := fun j => Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last]; exact hxk_diag)
      (fun j' => by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact P.diag j') j
    upper := fun i j hij => by
      revert hij
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i' _ => ?_) i
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact hxk_ker i'
      · refine Fin.lastCases (fun h => absurd h (not_lt.2 (Fin.le_last _))) (fun i' h => ?_) i
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact P.upper i' j' (Fin.castSucc_lt_castSucc_iff.1 h)
    lower := fun i j hij => by
      revert hij
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun j' _ => ?_) j
        rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact hnk_small j'
      · refine Fin.lastCases (fun h => absurd h (not_lt.2 (Fin.le_last _))) (fun j' h => ?_) j
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact P.lower i' j' (Fin.castSucc_lt_castSucc_iff.1 h)
  }, fun j => Fin.snoc_castSucc (α := fun _ => ℕ) nk P.idx j,
     fun j => Fin.snoc_castSucc (α := fun _ => X) xk P.vec j⟩

/-- **Bessaga–Pełczyński Theorem (1958, Theorem 4)**: if `X` is a complex Banach space and
`J : C0 →L[ℂ] StrongDual ℂ X` satisfies `c * ‖a‖ ≤ ‖J a‖` (`c > 0`), then `X` admits a bounded
projection `P : X →L[ℂ] X` (`P ∘ P = P`) whose range is linearly homeomorphic to `SeqLp 1` (`ℓ¹`). -/
theorem bessaga_pelczynski_projection
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (J : C0 →L[ℂ] StrongDual ℂ X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖) :
    ∃ (P : X →L[ℂ] X),
      P.comp P = P ∧
      Nonempty (LinearMap.range (P : X →ₗ[ℂ] X) ≃L[ℂ] SeqLp 1) := by
  let f : ℕ → StrongDual ℂ X := fun m => J (c0Unit m)
  -- Step 1: Uniform finite-subset `ℓ¹` bound `∑_{m ∈ F} ‖f m x‖ ≤ ‖J‖ * ‖x‖`
  have hfin_bound : ∀ (x : X) (F : Finset ℕ), ∑ m ∈ F, ‖f m x‖ ≤ ‖J‖ * ‖x‖ := fun x F => by
    let θ : ℕ → ℂ := fun m => if f m x = 0 then 0 else ((‖f m x‖ : ℝ) : ℂ) / f m x
    have hθ_norm : ∀ m, ‖θ m‖ ≤ 1 := fun m => by
      dsimp only [θ]
      split_ifs with hz
      · simp
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.2 hz)]
    have hθ_mul : ∀ m, θ m * f m x = ((‖f m x‖ : ℝ) : ℂ) := fun m => by
      dsimp only [θ]
      split_ifs with hz
      · simp [hz]
      · exact div_mul_cancel₀ _ hz
    let aF : C0 := ∑ m ∈ F, θ m • c0Unit m
    have haF_norm : ‖aF‖ ≤ 1 := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun t => ?_
      change ‖(∑ m ∈ F, θ m • c0Unit m) t‖ ≤ 1
      rw [eval_sum_c0Unit]
      by_cases ht : t ∈ F
      · rw [Finset.sum_eq_single t]
        · change ‖θ t * (if t = t then (1 : ℂ) else 0)‖ ≤ 1
          rw [ite_eq_left rfl, mul_one]
          exact hθ_norm t
        · intro m _ hmt
          change θ m * (if t = m then (1 : ℂ) else 0) = 0
          rw [ite_eq_right hmt.symm, mul_zero]
        · intro h; exact absurd ht h
      · have h0 : ∑ m ∈ F, θ m * c0Unit m t = 0 :=
          Finset.sum_eq_zero fun m hm => by
            have htm : t ≠ m := fun h => ht (h ▸ hm)
            change θ m * (if t = m then (1 : ℂ) else 0) = 0
            rw [ite_eq_right htm, mul_zero]
        rw [h0, norm_zero]; exact zero_le_one
    have hJaF_val : (J aF) x = ((∑ m ∈ F, ‖f m x‖ : ℝ) : ℂ) := by
      dsimp only [aF]
      rw [map_sum, sum_apply]
      push_cast
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, smul_apply, smul_eq_mul]
      exact hθ_mul m
    calc ∑ m ∈ F, ‖f m x‖
        = ‖((∑ m ∈ F, ‖f m x‖ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      _ = ‖(J aF) x‖ := by rw [hJaF_val]
      _ ≤ ‖J aF‖ * ‖x‖ := (J aF).le_opNorm x
      _ ≤ (‖J‖ * ‖aF‖) * ‖x‖ := mul_le_mul_of_nonneg_right (J.le_opNorm aF) (norm_nonneg x)
      _ ≤ (‖J‖ * 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left haF_norm (norm_nonneg J)) (norm_nonneg x)
      _ = ‖J‖ * ‖x‖ := by rw [mul_one]
  have htend : ∀ x : X, Tendsto (fun m => ‖f m x‖) atTop (𝓝 0) := fun x =>
    (summable_of_sum_le (c := ‖J‖ * ‖x‖) (fun _ => norm_nonneg _) (hfin_bound x)).tendsto_atTop_zero
  -- Step 2: Inductive extraction of `(n_k, x_k)_{k ∈ ℕ}`
  let nextP : ∀ {k : ℕ}, BPPrefix f c k → BPPrefix f c (k + 1) :=
    fun P => Classical.choose (BPPrefix.exists_extend J hc hJ htend P)
  have hnext_idx : ∀ {k : ℕ} (P : BPPrefix f c k) (j : Fin k),
      (nextP P).idx (Fin.castSucc j) = P.idx j :=
    fun P => (Classical.choose_spec (BPPrefix.exists_extend J hc hJ htend P)).1
  have hnext_vec : ∀ {k : ℕ} (P : BPPrefix f c k) (j : Fin k),
      (nextP P).vec (Fin.castSucc j) = P.vec j :=
    fun P => (Classical.choose_spec (BPPrefix.exists_extend J hc hJ htend P)).2
  let Pseq : (k : ℕ) → BPPrefix f c k := Nat.rec (BPPrefix.empty f c) (fun _ P => nextP P)
  have hPseq_idx : ∀ {k m : ℕ} (h : k ≤ m) (j : Fin k),
      (Pseq m).idx (Fin.castLE h j) = (Pseq k).idx j := by
    intro k m h
    induction m, h using Nat.le_induction with
    | base => intro j; rfl
    | succ m hm ih =>
      intro j
      change (nextP (Pseq m)).idx (Fin.castSucc (Fin.castLE hm j)) = (Pseq k).idx j
      rw [hnext_idx, ih]
  have hPseq_vec : ∀ {k m : ℕ} (h : k ≤ m) (j : Fin k),
      (Pseq m).vec (Fin.castLE h j) = (Pseq k).vec j := by
    intro k m h
    induction m, h using Nat.le_induction with
    | base => intro j; rfl
    | succ m hm ih =>
      intro j
      change (nextP (Pseq m)).vec (Fin.castSucc (Fin.castLE hm j)) = (Pseq k).vec j
      rw [hnext_vec, ih]
  let n : ℕ → ℕ := fun k => (Pseq (k + 1)).idx (Fin.last k)
  let x : ℕ → X := fun k => (Pseq (k + 1)).vec (Fin.last k)
  have hn_embed : ∀ {k m : ℕ} (h : k < m), (Pseq m).idx ⟨k, h⟩ = n k := fun {k m} h =>
    hPseq_idx h (Fin.last k)
  have hx_embed : ∀ {k m : ℕ} (h : k < m), (Pseq m).vec ⟨k, h⟩ = x k := fun {k m} h =>
    hPseq_vec h (Fin.last k)
  have hn_mono : StrictMono n := fun i j hij => by
    rw [← hn_embed (by omega : i < j + 1), ← hn_embed (Nat.lt_succ_self j)]
    exact (Pseq (j + 1)).strictMono (by show (i : ℕ) < j; exact hij)
  have hx_norm : ∀ k, ‖x k‖ ≤ 1 := fun k => (Pseq (k + 1)).norm_le (Fin.last k)
  have hdiag : ∀ k, f (n k) (x k) = ((c / 2 : ℝ) : ℂ) := fun k => (Pseq (k + 1)).diag (Fin.last k)
  have hupper : ∀ i j, i < j → f (n i) (x j) = 0 := fun i j hij => by
    rw [← hn_embed (by omega : i < j + 1), ← hx_embed (Nat.lt_succ_self j)]
    exact (Pseq (j + 1)).upper ⟨i, by omega⟩ ⟨j, Nat.lt_succ_self j⟩ (by show (i : ℕ) < j; exact hij)
  have hlower : ∀ i j, j < i → ‖f (n i) (x j)‖ ≤ (c / 4) * (1 / 2 : ℝ) ^ (i + 1) :=
    fun i j hij => by
      rw [← hn_embed (Nat.lt_succ_self i), ← hx_embed (by omega : j < i + 1)]
      exact (Pseq (i + 1)).lower ⟨i, Nat.lt_succ_self i⟩ ⟨j, by omega⟩
        (by show (j : ℕ) < i; exact hij)
  -- Step 3: Bounded operators `S : SeqLp 1 →L[ℂ] X` and `Tsub : X →L[ℂ] SeqLp 1`
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  have ha_summ : ∀ a : SeqLp 1, Summable fun j : ℕ => ‖a j‖ := fun a => by
    simpa using (memℓp_gen_iff h1).1 a.2
  have ha_norm : ∀ a : SeqLp 1, ∑' j : ℕ, ‖a j‖ = ‖a‖ := fun a => by
    have h := lp.norm_eq_tsum_rpow h1 a
    simpa using h.symm
  have hS_norm_summ : ∀ a : SeqLp 1, Summable fun j : ℕ => ‖a j • x j‖ := fun a =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hx_norm j))
      (ha_summ a)
  have hS_summ : ∀ a : SeqLp 1, Summable fun j : ℕ => a j • x j := fun a =>
    (hS_norm_summ a).of_norm
  let S : SeqLp 1 →L[ℂ] X :=
    LinearMap.mkContinuous
      { toFun := fun a => ∑' j : ℕ, a j • x j
        map_add' := fun a b => by
          have hadd : (fun j : ℕ => (a + b) j • x j) = fun j => a j • x j + b j • x j :=
            funext fun j => by change (a j + b j) • x j = _; rw [add_smul]
          rw [hadd]
          exact (hS_summ a).tsum_add (hS_summ b)
        map_smul' := fun r a => by
          have hsmul : (fun j : ℕ => (r • a) j • x j) = fun j => r • (a j • x j) :=
            funext fun j => by change (r • a j) • x j = _; rw [smul_eq_mul, mul_smul]
          rw [hsmul]
          exact ((hS_summ a).hasSum.const_smul r).tsum_eq }
      1 fun a => by
        rw [one_mul]
        calc ‖∑' j : ℕ, a j • x j‖
            ≤ ∑' j : ℕ, ‖a j • x j‖ := norm_tsum_le_tsum_norm (hS_norm_summ a)
          _ ≤ ∑' j : ℕ, ‖a j‖ :=
              (hS_norm_summ a).tsum_le_tsum (fun j => by
                rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (hx_norm j))
                (ha_summ a)
          _ = ‖a‖ := ha_norm a
  have hTsub_fin : ∀ (v : X) (s : Finset ℕ), ∑ i ∈ s, ‖f (n i) v‖ ≤ ‖J‖ * ‖v‖ := fun v s => by
    have hinj : Set.InjOn n (s : Set ℕ) := fun _ _ _ _ h => hn_mono.injective h
    calc ∑ i ∈ s, ‖f (n i) v‖
        = ∑ m ∈ s.image n, ‖f m v‖ := (Finset.sum_image (f := fun m => ‖f m v‖) hinj).symm
      _ ≤ ‖J‖ * ‖v‖ := hfin_bound v (s.image n)
  have hTsub_mem : ∀ v : X, Memℓp (fun i => f (n i) v) 1 := fun v =>
    memℓp_gen' (C := ‖J‖ * ‖v‖) fun s => by simpa using hTsub_fin v s
  let Tsub : X →L[ℂ] SeqLp 1 :=
    LinearMap.mkContinuous
      { toFun := fun v => ⟨fun i => f (n i) v, hTsub_mem v⟩
        map_add' := fun v₁ v₂ => lp.ext (funext fun i => map_add (f (n i)) v₁ v₂)
        map_smul' := fun r v => lp.ext (funext fun i => map_smul (f (n i)) r v) }
      ‖J‖ fun v => by
        change ‖(⟨fun i => f (n i) v, hTsub_mem v⟩ : SeqLp 1)‖ ≤ ‖J‖ * ‖v‖
        rw [lp.norm_eq_tsum_rpow h1]
        have htsum : ∑' i : ℕ, ‖f (n i) v‖ ≤ ‖J‖ * ‖v‖ :=
          Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun m =>
            hTsub_fin v (Finset.range m)
        simpa using htsum
  -- Step 4: `‖Tsub ∘ S - (c / 2) • I‖ ≤ c / 4`
  let U : SeqLp 1 →L[ℂ] SeqLp 1 := Tsub.comp S
  let E : SeqLp 1 →L[ℂ] SeqLp 1 := U - ((c / 2 : ℝ) : ℂ) • (1 : SeqLp 1 →L[ℂ] SeqLp 1)
  have hE_norm : ‖E‖ ≤ c / 4 := by
    refine E.opNorm_le_bound (by positivity) fun a => ?_
    have hcoord : ∀ i : ℕ, (E a) i = ∑ j ∈ Finset.range i, a j * f (n i) (x j) := fun i => by
      have hhas : HasSum (fun j : ℕ => a j * f (n i) (x j)) (f (n i) (S a)) := by
        have h := (hS_summ a).hasSum.map (f (n i)).toLinearMap (f (n i)).continuous
        have heq : ((f (n i) : X →ₗ[ℂ] ℂ) ∘ fun j => a j • x j) =
            fun j => a j * f (n i) (x j) := funext fun j => by
          change f (n i) (a j • x j) = _
          rw [map_smul, smul_eq_mul]
        rwa [heq] at h
      have htsum_eq : f (n i) (S a) = ∑ j ∈ Finset.range (i + 1), a j * f (n i) (x j) := by
        rw [← hhas.tsum_eq]
        refine tsum_eq_sum fun j hj => ?_
        have hij : i < j := by
          rw [Finset.mem_range] at hj; omega
        rw [hupper i j hij, mul_zero]
      change f (n i) (S a) - ((c / 2 : ℝ) : ℂ) * a i = _
      rw [htsum_eq, Finset.sum_range_succ, hdiag i]
      ring
    have hcoord_le : ∀ i : ℕ, ‖(E a) i‖ ≤ (c / 4) * (1 / 2 : ℝ) ^ (i + 1) * ‖a‖ := fun i => by
      rw [hcoord i]
      calc ‖∑ j ∈ Finset.range i, a j * f (n i) (x j)‖
          ≤ ∑ j ∈ Finset.range i, ‖a j * f (n i) (x j)‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range i, ‖a j‖ * ((c / 4) * (1 / 2 : ℝ) ^ (i + 1)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hlower i j (Finset.mem_range.1 hj)) (norm_nonneg _)
        _ = (c / 4) * (1 / 2 : ℝ) ^ (i + 1) * ∑ j ∈ Finset.range i, ‖a j‖ := by
            rw [← Finset.sum_mul, mul_comm]
        _ ≤ (c / 4) * (1 / 2 : ℝ) ^ (i + 1) * ‖a‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← ha_norm a]
            exact (ha_summ a).sum_le_tsum (Finset.range i) fun _ _ => norm_nonneg _
    have hgeom_summ : Summable fun i : ℕ => (c / 4) * (1 / 2 : ℝ) ^ (i + 1) * ‖a‖ :=
      (((summable_nat_add_iff 1).2
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))).mul_left (c / 4)).mul_right ‖a‖
    have hgeom_one : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) = 1 := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [← ha_norm (E a)]
    calc ∑' i : ℕ, ‖(E a) i‖
        ≤ ∑' i : ℕ, (c / 4) * (1 / 2 : ℝ) ^ (i + 1) * ‖a‖ :=
          (ha_summ (E a)).tsum_le_tsum hcoord_le hgeom_summ
      _ = (c / 4) * (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) * ‖a‖ := by
          rw [tsum_mul_right, tsum_mul_left]
      _ = (c / 4) * ‖a‖ := by rw [hgeom_one, mul_one]
  -- Step 5: Invert `U` via Neumann series `Units.oneSub`
  let B : SeqLp 1 →L[ℂ] SeqLp 1 :=
    (1 : SeqLp 1 →L[ℂ] SeqLp 1) - ((2 / c : ℝ) : ℂ) • U
  have hB_eq : B = -(((2 / c : ℝ) : ℂ) • E) := by
    dsimp only [B, E]
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul]
    have hmul : (2 / c : ℝ) * (c / 2) = 1 := by field_simp
    rw [hmul, neg_sub]
    simp
  have hB_lt_one : ‖B‖ < 1 := by
    rw [hB_eq, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / c)]
    calc (2 / c) * ‖E‖ ≤ (2 / c) * (c / 4) := mul_le_mul_of_nonneg_left hE_norm (by positivity)
      _ = 1 / 2 := by field_simp; ring
      _ < 1 := by norm_num
  let uB : (SeqLp 1 →L[ℂ] SeqLp 1)ˣ := Units.oneSub B hB_lt_one
  have huB_val : (uB : SeqLp 1 →L[ℂ] SeqLp 1) = ((2 / c : ℝ) : ℂ) • U := by
    rw [Units.val_oneSub]
    dsimp only [B]
    exact sub_sub_cancel _ _
  let Uinv : SeqLp 1 →L[ℂ] SeqLp 1 := ((2 / c : ℝ) : ℂ) • (uB.inv : SeqLp 1 →L[ℂ] SeqLp 1)
  have hUinv_U_apply : ∀ a : SeqLp 1, Uinv (U a) = a := fun a => by
    have h1 : (uB.inv : SeqLp 1 →L[ℂ] SeqLp 1) ((uB : SeqLp 1 →L[ℂ] SeqLp 1) a) = a := by
      have hmul : (uB.inv : SeqLp 1 →L[ℂ] SeqLp 1).comp (uB : SeqLp 1 →L[ℂ] SeqLp 1) = 1 :=
        uB.inv_mul
      exact congrArg (fun L : SeqLp 1 →L[ℂ] SeqLp 1 => L a) hmul
    change ((2 / c : ℝ) : ℂ) • (uB.inv : SeqLp 1 →L[ℂ] SeqLp 1) (U a) = a
    rw [← map_smul]
    change (uB.inv : SeqLp 1 →L[ℂ] SeqLp 1) ((((2 / c : ℝ) : ℂ) • U) a) = a
    rw [← huB_val]
    exact h1
  -- Step 6: Projection `P = S ∘ U⁻¹ ∘ Tsub` onto `S(ℓ¹) ≃ ℓ¹`
  let P : X →L[ℂ] X := S.comp (Uinv.comp Tsub)
  have hPP : P.comp P = P :=
    ContinuousLinearMap.ext fun v => by
      change S (Uinv (U (Uinv (Tsub v)))) = S (Uinv (Tsub v))
      rw [hUinv_U_apply]
  let toL : LinearMap.range (P : X →ₗ[ℂ] X) →L[ℂ] SeqLp 1 :=
    (Uinv.comp Tsub).comp (LinearMap.range (P : X →ₗ[ℂ] X)).subtypeL
  let invL : SeqLp 1 →L[ℂ] LinearMap.range (P : X →ₗ[ℂ] X) :=
    S.codRestrict _ fun a => ⟨S a, by
      change S (Uinv (U a)) = S a
      rw [hUinv_U_apply]⟩
  let eZ : LinearMap.range (P : X →ₗ[ℂ] X) ≃L[ℂ] SeqLp 1 :=
    { toLinearEquiv :=
        { toFun := toL
          invFun := invL
          map_add' := toL.map_add'
          map_smul' := toL.map_smul'
          left_inv := fun ⟨v, ⟨y, hy⟩⟩ => Subtype.ext (by
            change S (Uinv (Tsub v)) = v
            rw [← hy]
            change S (Uinv (U (Uinv (Tsub y)))) = S (Uinv (Tsub y))
            rw [hUinv_U_apply])
          right_inv := fun a => hUinv_U_apply a }
      continuous_toFun := toL.continuous
      continuous_invFun := invL.continuous }
  exact ⟨P, hPP, ⟨eZ⟩⟩

/-- **Corollary 1.3 (Bessaga–Pełczyński Sweep — embedding form)**: every separable complex Banach
space `X` whose dual `StrongDual ℂ X` admits an isomorphic embedding `J : C0 →L[ℂ] StrongDual ℂ X`
satisfies `HasHypercyclicExponential X`. -/
theorem hasHypercyclicExponential_of_c0_in_dual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (J : C0 →L[ℂ] StrongDual ℂ X) {c : ℝ} (hc : 0 < c) (hJ : ∀ a : C0, c * ‖a‖ ≤ ‖J a‖) :
    HasHypercyclicExponential X := by
  obtain ⟨P, hPP, ⟨eZ⟩⟩ := bessaga_pelczynski_projection J hc hJ
  exact hasHypercyclicExponential_of_complemented_seqLp 1 (by norm_num) P hPP eZ

/-- **Corollary 1.3 (subspace form)**: if `X` is a separable complex Banach space whose dual
contains a subspace `Y` linearly homeomorphic to `C0`, then `HasHypercyclicExponential X`. -/
theorem hasHypercyclicExponential_of_c0_subspace_dual
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X]
    (Y : Submodule ℂ (StrongDual ℂ X)) (e : Y ≃L[ℂ] C0) :
    HasHypercyclicExponential X := by
  let J : C0 →L[ℂ] StrongDual ℂ X := Y.subtypeL.comp e.symm.toContinuousLinearMap
  have hJ_emb : Topology.IsEmbedding J :=
    Topology.IsEmbedding.subtypeVal.comp e.symm.toHomeomorph.isEmbedding
  obtain ⟨K, hK⟩ := J.antilipschitz_of_isEmbedding hJ_emb
  have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine hasHypercyclicExponential_of_c0_in_dual J (inv_pos.2 hpos) fun a => ?_
  have h1 : ‖a‖ ≤ ((K : ℝ) + 1) * ‖J a‖ := by
    have hd : dist a 0 ≤ (K : ℝ) * dist (J a) (J 0) :=
      antilipschitzWith_iff_le_mul_dist.1 hK a 0
    rw [map_zero, dist_zero_right, dist_zero_right] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  calc ((K : ℝ) + 1)⁻¹ * ‖a‖
      ≤ ((K : ℝ) + 1)⁻¹ * (((K : ℝ) + 1) * ‖J a‖) :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.2 hpos).le
    _ = ‖J a‖ := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

end Paper2
