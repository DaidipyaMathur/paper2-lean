module

public import TransitiveOperators.SeqSpace.HypConstruction

/-!
# Parameterized tightening of the `SeqSpace` power recursion

This module provides a pre-fixed tightening version of `TransitiveOperators.SeqSpace.HypStep`
and `HypConstruction` taking a positive sequence `τ : ℕ → ℝ` with `0 < τ m ≤ 1`. At step `m`,
the tolerances `ε`, `θ`, and `ξ` are scaled by `τ m`, and the power stage additionally exposes:

* the unenlarged extension `T'ext = T' ⊕ 0` on level `m + 1` (satisfying `‖T'ext‖ ≤ 5` in both
  norms and `‖T'ext - diag(T_m, 0, T_m)‖ ≤ θ / 2` in both norms);
* the power-block operator `Zext` supported strictly on the `N_m` new coordinates `j ≥ d' m`
  with `‖Zext‖ ≤ Cpow + 1`;
* the block-approximation bound
  `‖(h_m - 1)(T_{m+1}) - (P_m(T'ext) + Zext)‖ ≤ ξ_m / 2`;
* the coordinate formulas for `S.tri u 0 v` needed to prove `Z`-range invariance.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial Matrix
open scoped ENNReal NNReal

namespace Paper2

open TransitiveOperators

/-! ### Coordinate step exposing `tri` coordinate formulas -/

theorem exists_seqPowCoordStep_tri (p : ℝ≥0∞) [Fact (1 ≤ p)] {a w : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hw : 0 < w) {d k : ℕ} (G : FinLp p (Fin d) ≃L[ℂ] FinLp p (Fin d)) :
    ∃ (G' : FinLp p (Fin (d + d + k)) ≃L[ℂ] FinLp p (Fin (d + d + k)))
      (S : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin k)) (FinLp p (Fin (d + d + k)))
        (fun z => ‖G z‖) (fun z => ‖G' z‖)),
      (∀ x, S.Jlin x = zeroExt p x) ∧
      ∀ N : ℕ, ∃ (G'' : FinLp p (Fin (d + d + (k + N))) ≃L[ℂ] FinLp p (Fin (d + d + (k + N))))
        (S'' : SeqStep p a w (FinLp p (Fin d)) (FinLp p (Fin (k + N)))
          (FinLp p (Fin (d + d + (k + N)))) (fun z => ‖G z‖) (fun z => ‖G'' z‖)),
        (∀ x, S''.Jlin x = zeroExt p x) ∧ IsExtOne G' G'' ∧
        (∀ z, S''.fst z = S.fst (zeroExt p z)) ∧ (∀ z, S''.lst z = S.lst (zeroExt p z)) ∧
        (∀ u v, S''.tri u 0 v = zeroExt p (S.tri u 0 v)) ∧
        (∀ u v (j : Fin (d + d + (k + N))) (hj : (j : ℕ) < d), S''.tri u 0 v j = v ⟨j, hj⟩) ∧
        (∀ u v (j : Fin (d + d + (k + N))), d + d ≤ (j : ℕ) → S''.tri u 0 v j = 0) ∧
        (∀ z : FinLp p (Fin (d + d + (k + N))),
          (∀ j : Fin (d + d + (k + N)), (j : ℕ) < d + d → z j = 0) →
          S''.fst z = 0 ∧ S''.lst z = 0) := by
  obtain ⟨G', S, hJ, htri, hG'⟩ := exists_seqCoordStep p ha0 ha1 hw (k := k) G
  refine ⟨G', S, hJ, fun N => ?_⟩
  obtain ⟨G'', S'', hJ'', htri'', hG''⟩ := exists_seqCoordStep p ha0 ha1 hw (k := k + N) G
  have hr : ∀ u c v, zeroExt p (S''.tri u c v) = S.tri u (zeroExt p c) v := fun u c v => by
    rw [htri'', htri, zeroExt_toLp_append]
  have hi : ∀ u c v, zeroExt p (S.tri u c v) = S''.tri u (zeroExt p c) v := fun u c v => by
    rw [htri'', htri, zeroExt_toLp_append]
  have hGr : ∀ u c v, zeroExt p (G'' (S''.tri u c v)) = G' (S.tri u (zeroExt p c) v) :=
    fun u c v => by rw [hG'', hG', zeroExt_toLp_append]
  have hGi : ∀ u c v, zeroExt p (G' (S.tri u c v)) = G'' (S''.tri u (zeroExt p c) v) :=
    fun u c v => by rw [hG'', hG', zeroExt_toLp_append]
  have hz'' : ∀ z, ∃ u c v, z = S''.tri u c v := fun z =>
    ⟨_, _, _, (S''.tri_fst_mid_lst z).symm⟩
  have hz : ∀ z, ∃ u c v, z = S.tri u c v := fun z => ⟨_, _, _, (S.tri_fst_mid_lst z).symm⟩
  refine ⟨G'', S'', hJ'', ⟨fun z => ?_, fun z => ?_, fun z hz0 => ?_⟩, fun z => ?_, fun z => ?_,
    fun u v => ?_, fun u v j hj => ?_, fun u v j hj => ?_, fun z hz0 => ?_⟩
  · obtain ⟨u, c, v, rfl⟩ := hz'' z; rw [hGr, hr]
  · obtain ⟨u, c, v, rfl⟩ := hz z; rw [hi, hGi]
  · obtain ⟨u, c, v, rfl⟩ := hz'' z
    rw [hr] at hz0
    have hu : u = 0 := by
      have h := congrArg S.fst hz0
      rwa [SeqStep.fst_tri, SeqStep.fst_zero] at h
    have hv : v = 0 := by
      have h := congrArg S.lst hz0
      rwa [SeqStep.lst_tri, SeqStep.lst_zero] at h
    rw [hu, hv, hG'', htri'']; simp
  · obtain ⟨u, c, v, rfl⟩ := hz'' z; rw [hr, SeqStep.fst_tri, SeqStep.fst_tri]
  · obtain ⟨u, c, v, rfl⟩ := hz'' z; rw [hr, SeqStep.lst_tri, SeqStep.lst_tri]
  · rw [hi, map_zero]
  · rw [htri'', PiLp.toLp_apply]
    have hj_eq : j = Fin.castAdd (k + N) (Fin.castAdd d ⟨(j : ℕ), hj⟩) := Fin.ext rfl
    conv_lhs => rw [hj_eq]
    rw [Fin.append_left, Fin.append_left]
  · rw [htri'', PiLp.toLp_apply]
    have hj_eq : j = Fin.natAdd (d + d) ⟨(j : ℕ) - (d + d), by omega⟩ := by
      ext; simp; omega
    rw [hj_eq, Fin.append_right]
    rfl
  · obtain ⟨u, c, v, rfl⟩ := hz'' z
    have hv : v = 0 := by
      refine (WithLp.equiv p _).injective (funext fun i => ?_)
      have h := hz0 (Fin.castAdd (k + N) (Fin.castAdd d i)) (by simp; omega)
      rw [htri'', PiLp.toLp_apply, Fin.append_left, Fin.append_left] at h
      exact h
    have hu : u = 0 := by
      apply G.injective
      rw [map_zero]
      refine (WithLp.equiv p _).injective (funext fun i => ?_)
      have h := hz0 (Fin.castAdd (k + N) (Fin.natAdd d i)) (by simp)
      rw [htri'', PiLp.toLp_apply, Fin.append_left, Fin.append_right, hv, sub_zero] at h
      change (w : ℂ) * (G u) i = 0 at h
      have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
      exact (mul_eq_zero.1 h).resolve_left hw0
    rw [SeqStep.fst_tri, SeqStep.lst_tri]
    exact ⟨hu, hv⟩

/-! ### Power block exposing `Zext` -/

theorem exists_seqPowerBlock_Z (p : ℝ≥0∞) [Fact (1 ≤ p)] {d' : ℕ}
    (G' : FinLp p (Fin d') ≃L[ℂ] FinLp p (Fin d')) {T' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')}
    (hT' : IsNilpotent T') (hT'5 : ‖T'‖ ≤ 5) (hT'y : ∀ y, ‖G' (T' y)‖ ≤ 5 * ‖G' y‖)
    (P : ℂ[X]) (hP : P.coeff 0 = 0) {η : ℝ} (hη : 0 < η) :
    ∃ μ N : ℕ, ∀ n : ℕ, n = d' + N → ∀ G'' : FinLp p (Fin n) ≃L[ℂ] FinLp p (Fin n),
      IsExtOne G' G'' →
      ∃ (T'' Zext : FinLp p (Fin n) →L[ℂ] FinLp p (Fin n)),
        IsNilpotent T'' ∧
        (∀ z, ‖T'' z - zeroExt p (T' (zeroExt p z))‖ ≤ η * ‖z‖) ∧
        (∀ z, ‖G'' (T'' z - zeroExt p (T' (zeroExt p z)))‖ ≤ η * ‖G'' z‖) ∧
        (∀ y, ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') (zeroExt p y) -
          zeroExt p (y + aeval T' P y)‖ ≤ η * ‖y‖) ∧
        (∀ z, ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') z - z‖ ≤
          (max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) + η) * ‖z‖) ∧
        (∀ z, ‖G'' (NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') z - z)‖ ≤
          (max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) + η) * ‖G'' z‖) ∧
        ‖Zext‖ ≤ Cpow + 1 ∧
        (∀ z (j : Fin n), (j : ℕ) < d' → Zext z j = 0) ∧
        ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') - 1 -
          (aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P + Zext)‖ ≤ η := by
  set c₁ := max ‖(G' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ 1 with hc₁
  set c₂ := max ‖(G'.symm : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d'))‖ 1 with hc₂
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hc₂1 : 1 ≤ c₂ := le_max_right _ _
  have hc₁0 : 0 < c₁ := lt_of_lt_of_le one_pos hc₁1
  have hc₂0 : 0 < c₂ := lt_of_lt_of_le one_pos hc₂1
  have hc0 : 0 < c₁ * c₂ := mul_pos hc₁0 hc₂0
  set η₀ := η / (c₁ * c₂) with hη₀
  have hη₀0 : 0 < η₀ := div_pos hη hc0
  have hη₀c : c₁ * c₂ * η₀ = η := by rw [hη₀]; field_simp
  have hη₀η : η₀ ≤ η := div_le_self hη.le (one_le_mul_of_one_le_of_one_le hc₁1 hc₂1)
  set t := (matOpAlgEquiv p).symm T' with ht
  have hmt : matOp p t = T' := by
    rw [← matOpAlgEquiv_apply]; exact AlgEquiv.apply_symm_apply _ _
  have htn : IsNilpotent t := by rw [← isNilpotent_matOp_iff p, hmt]; exact hT'
  obtain ⟨μ₀, hμ₀⟩ := exists_powerBlock p t htn P hP hη₀0
  obtain ⟨N, s, Z, hs, hsnear, hsexp, hZ⟩ := hμ₀ μ₀ le_rfl
  refine ⟨μ₀, N, fun n hn G'' hG'' => ?_⟩
  subst hn
  have hdN : d' ≤ d' + N := Nat.le_add_right d' N
  have hG''n : ‖(G'' : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N)))‖ ≤ c₁ :=
    hG''.norm_le hdN
  have hG''in : ‖(G''.symm : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N)))‖ ≤ c₂ :=
    hG''.symm.norm_le hdN
  have hY : ∀ (Y : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N))) z,
      ‖G'' (Y z)‖ ≤ c₁ * c₂ * ‖Y‖ * ‖G'' z‖ := fun Y z => by
    have h1 : ‖G'' (Y z)‖ ≤ c₁ * (‖Y‖ * ‖z‖) :=
      (StepAn.norm_cle_le G'' (Y z)).trans
        (mul_le_mul hG''n (Y.le_opNorm z) (norm_nonneg _) hc₁0.le)
    have h2 : ‖z‖ ≤ c₂ * ‖G'' z‖ :=
      (StepAn.norm_le_cle_symm G'' z).trans (mul_le_mul_of_nonneg_right hG''in (norm_nonneg _))
    calc ‖G'' (Y z)‖ ≤ c₁ * (‖Y‖ * ‖z‖) := h1
      _ ≤ c₁ * (‖Y‖ * (c₂ * ‖G'' z‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) hc₁0.le
      _ = c₁ * c₂ * ‖Y‖ * ‖G'' z‖ := by ring
  set T'' := sumConj p d' N (matOp p s) with hT''
  set X := sumConj p d' N (matOp p (fromBlocks t 0 0 (0 : Matrix (Fin N) (Fin N) ℂ))) with hX
  have hT''n : IsNilpotent T'' := ((isNilpotent_matOp_iff p s).2 hs.1).map (sumConj p d' N)
  have hXz : ∀ z, X z = zeroExt p (T' (zeroExt p z)) := fun z => by
    rw [hX, sumConj_matOp_fromBlocks_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, zeroExtL_apply, zeroExtL_apply, hmt]
  have hTX : ‖T'' - X‖ ≤ η₀ := by
    rw [hT'', hX, ← map_sub (sumConj p d' N), norm_sumConj, ← matOp_sub]
    exact hsnear
  have h2 : ∀ z, ‖T'' z - zeroExt p (T' (zeroExt p z))‖ ≤ η * ‖z‖ := fun z => by
    rw [← hXz, ← sub_apply]
    exact ((T'' - X).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hTX.trans hη₀η) (norm_nonneg _))
  have h3 : ∀ z, ‖G'' (T'' z - zeroExt p (T' (zeroExt p z)))‖ ≤ η * ‖G'' z‖ := fun z => by
    rw [← hXz, ← sub_apply]
    refine (hY _ z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← hη₀c]
    exact mul_le_mul_of_nonneg_left hTX hc0.le
  set B : Matrix (Fin d' ⊕ Fin N) (Fin d' ⊕ Fin N) ℂ := fromBlocks (1 + aeval t P) 0 0 Z with hB
  set E := NormedSpace.exp (((μ₀ : ℂ) * Complex.I) • T'') with hE
  have hET : E = sumConj p d' N (NormedSpace.exp (((μ₀ : ℂ) * Complex.I) • matOp p s)) := by
    rw [hE, hT'', sumConj_exp, map_smul]
  have hEB : ‖E - sumConj p d' N (matOp p B)‖ ≤ η₀ := by
    rw [hET, ← map_sub (sumConj p d' N), norm_sumConj]
    exact hsexp
  have hBz : ∀ y, sumConj p d' N (matOp p B) (zeroExt p y) = zeroExt p (y + aeval T' P y) :=
    fun y => by
      rw [hB, sumConj_matOp_fromBlocks_zeroExt, matOp_add, matOp_one, ← aeval_matOp, hmt,
        add_apply, one_apply_eq_self]
  have h4 : ∀ y, ‖E (zeroExt p y) - zeroExt p (y + aeval T' P y)‖ ≤ η * ‖y‖ := fun y => by
    have h := (E - sumConj p d' N (matOp p B)).le_opNorm (zeroExt p y)
    rw [sub_apply, hBz, norm_zeroExt p hdN] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hEB.trans hη₀η) (norm_nonneg _))
  have hB1m : B - 1 = fromBlocks (aeval t P) 0 0 (Z - 1) := by
    rw [sub_eq_iff_eq_add, hB, ← fromBlocks_one, fromBlocks_add]; simp [add_comm]
  have hB1 : sumConj p d' N (matOp p B) - 1 =
      sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1))) := by
    rw [← hB1m, matOp_sub, matOp_one, map_sub, map_one]
  set Mx := max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) with hMx
  have hZ1 : ‖matOp p (Z - 1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ Cpow + 1 := by
    rw [matOp_sub]
    exact (norm_sub_le _ _).trans (add_le_add hZ (norm_matOp_one_le p))
  have hB1n : ‖sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1)))‖ ≤ Mx := by
    rw [norm_sumConj, norm_matOp_fromBlocks_diag, ← aeval_matOp, hmt]
    exact max_le_max (norm_aeval_le_sum_coeff hT'5 P) hZ1
  have hE1 : E - 1 = (E - sumConj p d' N (matOp p B)) +
      sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1))) := by
    rw [← hB1]; abel
  have hE1n : ‖E - 1‖ ≤ Mx + η := by
    rw [hE1]; refine (norm_add_le _ _).trans ?_; linarith [hEB, hB1n, hη₀η]
  have h5 : ∀ z, ‖E z - z‖ ≤ (Mx + η) * ‖z‖ := fun z => by
    have h := (E - 1).le_opNorm z
    rw [sub_apply, one_apply_eq_self] at h
    exact h.trans (mul_le_mul_of_nonneg_right hE1n (norm_nonneg _))
  -- Auxiliary norm estimate
  set g := (matOpAlgEquiv p).symm (G' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) with hg
  set gi := (matOpAlgEquiv p).symm (G'.symm : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')) with hgi
  have hmg : matOp p g = G' := by
    rw [← matOpAlgEquiv_apply]; exact AlgEquiv.apply_symm_apply _ _
  have hmgi : matOp p gi = G'.symm := by
    rw [← matOpAlgEquiv_apply]; exact AlgEquiv.apply_symm_apply _ _
  have hgig : gi * g = 1 := by
    apply (matOpAlgEquiv p).injective
    rw [map_mul, map_one, matOpAlgEquiv_apply, matOpAlgEquiv_apply, hmgi, hmg]
    ext1 x
    rw [mul_apply_eq_comp, one_apply_eq_self, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  have hGc : (G'' : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N))) =
      sumConj p d' N (matOp p (fromBlocks g 0 0 1)) := hG''.coe_eq
  set D' := sumConj p d' N (matOp p (fromBlocks (g * aeval t P * gi) 0 0 (Z - 1))) with hD'
  have hconj : ∀ z, G'' (sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1))) z) =
      D' (G'' z) := fun z => by
    have h1 : (G'' : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N))) *
        sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1))) =
        D' * (G'' : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N))) := by
      rw [hGc, hD', ← map_mul (sumConj p d' N), ← map_mul (sumConj p d' N), ← matOp_mul,
        ← matOp_mul, fromBlocks_multiply, fromBlocks_multiply]
      simp [mul_assoc, hgig]
    have h2 := DFunLike.congr_fun h1 z
    rwa [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe] at h2
  have hD'n : ‖D'‖ ≤ Mx := by
    rw [hD', norm_sumConj, norm_matOp_fromBlocks_diag]
    refine max_le_max ?_ hZ1
    have hTc : ‖G'.conjContinuousAlgEquiv T'‖ ≤ 5 :=
      norm_conjContinuousAlgEquiv_le G' (by norm_num) hT'y
    have heq : matOp p (g * aeval t P * gi) = aeval (G'.conjContinuousAlgEquiv T') P := by
      ext1 x
      rw [matOp_mul, matOp_mul, mul_apply_eq_comp, mul_apply_eq_comp, hmg, hmgi,
        ← aeval_matOp, hmt, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
        cle_aeval_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [heq]
    exact norm_aeval_le_sum_coeff hTc P
  have h6 : ∀ z, ‖G'' (E z - z)‖ ≤ (Mx + η) * ‖G'' z‖ := fun z => by
    have h1 : E z - z = (E - sumConj p d' N (matOp p B)) z +
        sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1))) z := by
      rw [← add_apply, ← hE1, sub_apply, one_apply_eq_self]
    rw [h1, map_add, hconj]
    refine (norm_add_le _ _).trans ?_
    have hA : ‖G'' ((E - sumConj p d' N (matOp p B)) z)‖ ≤ η * ‖G'' z‖ := by
      refine (hY _ z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← hη₀c]
      exact mul_le_mul_of_nonneg_left hEB hc0.le
    have hB' : ‖D' (G'' z)‖ ≤ Mx * ‖G'' z‖ :=
      (D'.le_opNorm _).trans (mul_le_mul_of_nonneg_right hD'n (norm_nonneg _))
    linarith
  -- Decompose `B - 1 = (P(t) ⊕ 0) + (0 ⊕ (Z - 1))`
  set Zext : FinLp p (Fin (d' + N)) →L[ℂ] FinLp p (Fin (d' + N)) :=
    sumConj p d' N (matOp p (fromBlocks (0 : Matrix (Fin d') (Fin d') ℂ) 0 0 (Z - 1))) with hZext
  have hZext_norm : ‖Zext‖ ≤ Cpow + 1 := by
    rw [hZext, norm_sumConj, norm_matOp_fromBlocks_diag, matOp_zero, norm_zero]
    exact max_le (by linarith [Cpow_pos]) hZ1
  have hZext_supp : ∀ z (j : Fin (d' + N)), (j : ℕ) < d' → Zext z j = 0 := by
    intro z j hj
    rw [hZext, sumConj_matOp, matOp_reindex_apply]
    have hsymm : (finSumFinEquiv : Fin d' ⊕ Fin N ≃ Fin (d' + N)).symm j = Sum.inl ⟨j, hj⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
      exact Fin.ext rfl
    rw [hsymm, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun x _ => by rcases x with a | b <;> simp [Matrix.fromBlocks]
  have hP_split : sumConj p d' N (matOp p (fromBlocks (aeval t P) 0 0 (Z - 1))) =
      aeval ((zeroExtL p d' (d' + N)).comp (T'.comp (zeroExtL p (d' + N) d'))) P + Zext := by
    have hfb : fromBlocks (aeval t P) 0 0 (Z - 1) =
        fromBlocks (aeval t P) 0 0 (0 : Matrix (Fin N) (Fin N) ℂ) +
          fromBlocks (0 : Matrix (Fin d') (Fin d') ℂ) 0 0 (Z - 1) := by
      rw [fromBlocks_add]; simp
    rw [hfb, matOp_add, map_add, hZext]
    congr 1
    rw [sumConj_matOp_fromBlocks_zero, ← aeval_matOp, hmt]
    ext1 z
    rw [aeval_zeroExtL_conj hdN T' hP]
    rfl
  have hblock : ‖E - 1 - (aeval ((zeroExtL p d' (d' + N)).comp
      (T'.comp (zeroExtL p (d' + N) d'))) P + Zext)‖ ≤ η := by
    have hsub : E - 1 - (aeval ((zeroExtL p d' (d' + N)).comp
        (T'.comp (zeroExtL p (d' + N) d'))) P + Zext) = E - sumConj p d' N (matOp p B) := by
      rw [← hP_split, ← hB1]; abel
    rw [hsub]
    exact hEB.trans hη₀η
  exact ⟨T'', Zext, hT''n, h2, h3, h4, h5, h6, hZext_norm, hZext_supp, hblock⟩

/-! ### Power fields exposing block approximation -/

theorem exists_seqPowerFields_Z {p : ℝ≥0∞} [Fact (1 ≤ p)] {d' n : ℕ} (hd : d' ≤ n)
    {G'' : FinLp p (Fin n) ≃L[ℂ] FinLp p (Fin n)} {T' : FinLp p (Fin d') →L[ℂ] FinLp p (Fin d')}
    {T'' Zext : FinLp p (Fin n) →L[ℂ] FinLp p (Fin n)}
    (P : ℂ[X]) (hP : P.coeff 0 = 0) (μ : ℕ) {ξ η : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hη : 0 ≤ η)
    (hηξ : (lipConst P (5 + 1) + 1) * η ≤ ξ / 4) (hT'5 : ‖T'‖ ≤ 5) (hT''6 : ‖T''‖ ≤ 5 + 1)
    (hT''y : ∀ z, ‖G'' (T'' z)‖ ≤ (5 + 1) * ‖G'' z‖)
    (hnear : ∀ z, ‖T'' z - zeroExt p (T' (zeroExt p z))‖ ≤ η * ‖z‖)
    (hE1 : ∀ y, ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') (zeroExt p y) -
      zeroExt p (y + aeval T' P y)‖ ≤ η * ‖y‖)
    (hE2 : ∀ z, ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') z - z‖ ≤
      (max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) + η) * ‖z‖)
    (hE2y : ∀ z, ‖G'' (NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') z - z)‖ ≤
      (max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) + η) * ‖G'' z‖)
    (hblock : ‖NormedSpace.exp (((μ : ℂ) * Complex.I) • T'') - 1 -
      (aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P + Zext)‖ ≤ η) :
    ∃ deg : ℕ, expTail ((μ : ℝ) * (5 + 1)) deg ≤ ξ ∧
      (∀ y : FinLp p (Fin d'),
        ‖aeval T'' (expPoly ((μ : ℂ) * Complex.I) deg - 1 - P) (zeroExt p y)‖ ≤ ξ * ‖y‖) ∧
      ‖aeval T'' (expPoly ((μ : ℂ) * Complex.I) deg - 1)‖ ≤ powBound 5 P ∧
      (∀ z, ‖G'' (aeval T'' (expPoly ((μ : ℂ) * Complex.I) deg - 1) z)‖ ≤
        powBound 5 P * ‖G'' z‖) ∧
      ‖aeval T'' (expPoly ((μ : ℂ) * Complex.I) deg - 1) -
        (aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P + Zext)‖ ≤ ξ / 2 := by
  have hlipP := lipConst_nonneg P (by norm_num : (0 : ℝ) ≤ 5 + 1)
  have : CompleteSpace (FinLp p (Fin n) →L[ℂ] FinLp p (Fin n)) :=
    FiniteDimensional.completeSpace ℂ _
  set c : ℂ := (μ : ℂ) * Complex.I with hc_def
  have hc : ‖c‖ = μ := by
    rw [hc_def, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
  obtain ⟨deg, hdeg⟩ := exists_expTail_le ((μ : ℝ) * (5 + 1)) (by positivity : (0 : ℝ) < ξ / 4)
  have htail : ∀ S : FinLp p (Fin n) →L[ℂ] FinLp p (Fin n), ‖S‖ ≤ 5 + 1 →
      ‖NormedSpace.exp (c • S) - aeval S (expPoly c deg)‖ ≤ ξ / 4 := fun S hS => by
    refine (norm_exp_smul_sub_aeval_expPoly_le c S deg).trans
      ((expTail_mono (by positivity) ?_ deg).trans hdeg)
    rw [hc]
    exact mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg μ)
  have hHE : ‖aeval T'' (expPoly c deg) - NormedSpace.exp (c • T'')‖ ≤ ξ / 4 := by
    rw [norm_sub_rev]; exact htail T'' hT''6
  have hTc : ‖G''.conjContinuousAlgEquiv T''‖ ≤ 5 + 1 :=
    norm_conjContinuousAlgEquiv_le G'' (by norm_num) hT''y
  have hHEy : ∀ z, ‖G'' (aeval T'' (expPoly c deg) z - NormedSpace.exp (c • T'') z)‖ ≤
      ξ / 4 * ‖G'' z‖ := fun z => by
    rw [map_sub, cle_aeval_apply, cle_exp_apply, map_smul, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_sub_rev]; exact htail _ hTc
  have hTX : ‖T'' - (zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))‖ ≤ η := by
    refine ContinuousLinearMap.opNorm_le_bound _ hη fun z => ?_
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      zeroExtL_apply, zeroExtL_apply]
    exact hnear z
  have hX6 : ‖(zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))‖ ≤ 5 + 1 :=
    (norm_zeroExtL_comp_le T').trans (by linarith)
  have hPXT : ‖aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P - aeval T'' P‖ ≤
      lipConst P (5 + 1) * η := by
    refine (norm_aeval_sub_aeval_le P hX6 hT''6).trans ?_
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hTX hlipP
  set Mx := max (∑ k ∈ P.support, ‖P.coeff k‖ * 5 ^ k) (Cpow + 1) with hMx
  have hMx0 : 0 ≤ Mx + η := by
    have h1 := Cpow_pos
    have h2 : Cpow + 1 ≤ Mx := le_max_right _ _
    linarith
  have hE1n : ‖NormedSpace.exp (c • T'') - 1‖ ≤ Mx + η :=
    ContinuousLinearMap.opNorm_le_bound _ hMx0 fun z => by
      rw [sub_apply, one_apply_eq_self]; exact hE2 z
  generalize hA : lipConst P (5 + 1) = A at hηξ hlipP hPXT
  have hη4 : η ≤ ξ / 4 := by linarith [mul_nonneg hlipP hη]
  refine ⟨deg, hdeg.trans (by linarith), fun y => ?_, ?_, fun z => ?_, ?_⟩
  · have h1 : aeval T'' (expPoly c deg - 1 - P) (zeroExt p y) =
        (aeval T'' (expPoly c deg) - NormedSpace.exp (c • T'')) (zeroExt p y) +
          (NormedSpace.exp (c • T'') (zeroExt p y) - zeroExt p (y + aeval T' P y)) +
          (aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P - aeval T'' P)
            (zeroExt p y) := by
      simp only [map_sub, map_one, sub_apply, one_apply_eq_self]
      rw [aeval_zeroExtL_conj hd T' hP, zeroExt_zeroExt hd, map_add]; abel
    rw [h1]
    have hA1 : ‖(aeval T'' (expPoly c deg) - NormedSpace.exp (c • T'')) (zeroExt p y)‖ ≤
        ξ / 4 * ‖y‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_zeroExt p hd]; exact mul_le_mul_of_nonneg_right hHE (norm_nonneg _)
    have hA3 : ‖(aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P - aeval T'' P)
        (zeroExt p y)‖ ≤ A * η * ‖y‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_zeroExt p hd]; exact mul_le_mul_of_nonneg_right hPXT (norm_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hηξ (norm_nonneg y)
    have h3 := mul_nonneg hξ.le (norm_nonneg y)
    calc _ ≤ ‖(aeval T'' (expPoly c deg) - NormedSpace.exp (c • T'')) (zeroExt p y)‖ +
          ‖NormedSpace.exp (c • T'') (zeroExt p y) - zeroExt p (y + aeval T' P y)‖ +
          ‖(aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P - aeval T'' P)
            (zeroExt p y)‖ := norm_add₃_le
      _ ≤ ξ / 4 * ‖y‖ + η * ‖y‖ + A * η * ‖y‖ := add_le_add_three hA1 (hE1 y) hA3
      _ ≤ ξ * ‖y‖ := by linarith
  · rw [map_sub, map_one, powBound]
    calc ‖aeval T'' (expPoly c deg) - 1‖ ≤
          ‖aeval T'' (expPoly c deg) - NormedSpace.exp (c • T'')‖ +
            ‖NormedSpace.exp (c • T'') - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ξ / 4 + (Mx + η) := add_le_add hHE hE1n
      _ ≤ Mx + 1 := by linarith
  · have h1 : aeval T'' (expPoly c deg - 1) z =
        (aeval T'' (expPoly c deg) z - NormedSpace.exp (c • T'') z) +
          (NormedSpace.exp (c • T'') z - z) := by
      rw [map_sub, map_one, sub_apply, one_apply_eq_self]; abel
    rw [h1, map_add, powBound]
    calc _ ≤ ‖G'' (aeval T'' (expPoly c deg) z - NormedSpace.exp (c • T'') z)‖ +
          ‖G'' (NormedSpace.exp (c • T'') z - z)‖ := norm_add_le _ _
      _ ≤ ξ / 4 * ‖G'' z‖ + (Mx + η) * ‖G'' z‖ := add_le_add (hHEy z) (hE2y z)
      _ = (ξ / 4 + η + Mx) * ‖G'' z‖ := by ring
      _ ≤ (Mx + 1) * ‖G'' z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  · have hsplit : aeval T'' (expPoly c deg - 1) -
        (aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P + Zext) =
        (aeval T'' (expPoly c deg) - NormedSpace.exp (c • T'')) +
          (NormedSpace.exp (c • T'') - 1 -
            (aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P + Zext)) := by
      simp only [map_sub, map_one]; abel
    rw [hsplit]
    calc _ ≤ ‖aeval T'' (expPoly c deg) - NormedSpace.exp (c • T'')‖ +
          ‖NormedSpace.exp (c • T'') - 1 -
            (aeval ((zeroExtL p d' n).comp (T'.comp (zeroExtL p n d'))) P + Zext)‖ :=
          norm_add_le _ _
      _ ≤ ξ / 4 + η := add_le_add hHE hblock
      _ ≤ ξ / 2 := by linarith

/-! ### Tightened step and recursion -/

/-- One tightened step of the sequence-space power recursion with pre-fixed scaling `τ m ∈ (0, 1]`. -/
structure TightStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω τ : ℕ → ℝ) {m : ℕ}
    (st : SeqPowStage p m) extends SeqPowStepOut p α ω st where
  d' : ℕ
  d'_le : d' ≤ nx.d
  two_mul_d_lt_d' : 2 * st.d < d'
  θ_tight : θ ≤ τ m * (1 / 2) ^ (m + 2) * min st.rmin r
  ξ_tight : ξ ≤ τ m * (1 / 2) ^ m
  approx_tight : ∀ (N : Fin (m + 1)) (z : FinLp p (Fin nx.d)), ‖z‖ ≤ (m : ℝ) + 2 →
    ‖nx.P N.castSucc z z - S.dmap (fun y => st.P N y y) z - stepH α st.toSeqStage S N z‖ ≤
      τ m * (1 / 2) ^ (m + 1)
  T'ext : FinLp p (Fin nx.d) →L[ℂ] FinLp p (Fin nx.d)
  norm_T'ext_le : ‖T'ext‖ ≤ 5
  ny_T'ext_le : ∀ z, ‖nx.G (T'ext z)‖ ≤ 5 * ‖nx.G z‖
  T'ext_sub_diag : ‖T'ext - S.diag st.T 0 st.T‖ ≤ θ / 2
  T'ext_sub_diag_ny : ∀ z, ‖nx.G ((T'ext - S.diag st.T 0 st.T) z)‖ ≤ (θ / 2) * ‖nx.G z‖
  Zext : FinLp p (Fin nx.d) →L[ℂ] FinLp p (Fin nx.d)
  norm_Zext_le : ‖Zext‖ ≤ Cpow + 1
  Zext_support : ∀ z (j : Fin nx.d), (j : ℕ) < d' → Zext z j = 0
  pow_block_approx : ‖aeval nx.T (expPoly ((μ : ℂ) * Complex.I) deg - 1) -
    (aeval T'ext (sched m) + Zext)‖ ≤ ξ / 2
  tri_fst_apply : ∀ u v (j : Fin nx.d) (hj : (j : ℕ) < st.d), S.tri u 0 v j = v ⟨j, hj⟩
  tri_zero_tail : ∀ u v (j : Fin nx.d), st.d + st.d ≤ (j : ℕ) → S.tri u 0 v j = 0
  fst_lst_zero_of_head_zero : ∀ z : FinLp p (Fin nx.d),
    (∀ j : Fin nx.d, (j : ℕ) < st.d + st.d → z j = 0) → S.fst z = 0 ∧ S.lst z = 0

/-- Existence of a tightened power step for any pre-fixed `τ m ∈ (0, 1]`. -/
theorem exists_tightStepOut (p : ℝ≥0∞) [Fact (1 ≤ p)] (α ω τ : ℕ → ℝ) (hα0 : ∀ m, 0 < α m)
    (hα1 : ∀ m, α m < 1) (hω : ∀ m, 0 < ω m) (hτ0 : ∀ m, 0 < τ m) (hτ1 : ∀ m, τ m ≤ 1)
    {m : ℕ} (st : SeqPowStage p m) : Nonempty (TightStepOut p α ω τ st) := by
  classical
  have hhalf : (0 : ℝ) < (1 / 2) ^ m := by positivity
  have hhalf1 : ((1 : ℝ) / 2) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow1 : ((1 : ℝ) / 2) ^ (m + 1) = (1 / 2) ^ m / 2 := by rw [pow_succ]; ring
  have hpow2 : ((1 : ℝ) / 2) ^ (m + 2) = (1 / 2) ^ m / 4 := by rw [pow_add]; norm_num; ring
  have hpos1 : (0 : ℝ) < (1 / 2) ^ (m + 1) := by positivity
  have h0 : (0 : ℂ) ∈ ({0} : Set ℂ) := Set.mem_singleton 0
  have hK1 : ({0} : Set ℂ) ⊆ Metric.closedBall (-1) 1 := by
    rw [Set.singleton_subset_iff, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, zero_add,
      norm_one]
  have h6 : (0 : ℝ) ≤ 5 + 1 := by norm_num
  have hP0 : (sched m).coeff 0 = 0 := sched_coeff_zero m
  have hd1 := st.one_le_d
  have hτm0 : 0 < τ m := hτ0 m
  have hτm1 : τ m ≤ 1 := hτ1 m
  -- 1. Resolvent bound, radius, requests, modified representatives
  obtain ⟨B, r, ρreq', ηreq', Dreq', Areq', hres_t, hB2, hr, hr_le, hrB, hρreq', hρreq_le,
    hηreq', hηreq_le, hDreq_le, hAreq_le, hmod⟩ :=
    exists_seqStepNumbers p isCompact_singleton h0 hK1 st.toSeqStage st.rreq_pos
  -- 0. No middle block: `L = 3 d + 1`, `U = 0`
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = 3 * st.d + 1 := ⟨_, rfl⟩
  have h : 2 * st.d ≤ L := by omega
  have hL : 3 * st.d ≤ L := by omega
  -- 2. Coordinates and enlargements
  obtain ⟨G', S, hSJ, hEnl⟩ :=
    exists_seqPowCoordStep_tri p (hα0 m) (hα1 m) (hω m) (k := 4 * L - 2 * st.d) st.G
  have hd'1 : 1 ≤ st.d + st.d + (4 * L - 2 * st.d) := by omega
  -- Lift tolerances scaled by `τ m`
  obtain ⟨ε, hεdef⟩ : ∃ x : ℝ, x = τ m * (1 / 2) ^ (m + 1) := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ mul_pos hτm0 hpos1
  have hε_le : ε ≤ (1 / 2) ^ (m + 1) := by
    rw [hεdef]; exact mul_le_of_le_one_left hpos1.le hτm1
  have hε4 : 0 < ε / 4 := div_pos hε (by norm_num)
  have hε2 : 0 < ε / 2 := div_pos hε (by norm_num)
  choose ηf hηf hliftf using fun N : Fin (m + 1) =>
    exists_liftField S (hα0 m) (hα1 m) (hω m) st.one_le_d (st.P_field N) (st.P_ny N)
      ((m : ℝ) + 2) hε4
  obtain ⟨η, hηdef⟩ : ∃ x : ℝ, x = Finset.univ.inf' Finset.univ_nonempty ηf := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact (Finset.lt_inf'_iff _).2 fun N _ => hηf N
  have hηle : ∀ N, η ≤ ηf N := fun N => by rw [hηdef]; exact Finset.inf'_le _ (Finset.mem_univ N)
  -- 3. Coupling with tightened `θ`
  obtain ⟨θ, hθdef⟩ : ∃ x : ℝ, x = τ m * (1 / 2) ^ (m + 2) * min st.rmin r := ⟨_, rfl⟩
  have hθ : 0 < θ := hθdef ▸ mul_pos (mul_pos hτm0 (by positivity)) (lt_min st.rmin_pos hr)
  have hθ_std : θ ≤ (1 / 2) ^ (m + 2) * min st.rmin r := by
    rw [hθdef]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hτm1)
      (lt_min st.rmin_pos hr).le
  have hθle : θ ≤ (1 / 2) ^ m / 4 := by
    refine hθ_std.trans ?_
    rw [← hpow2]
    exact mul_le_of_le_one_right (by positivity) ((min_le_left _ _).trans st.rmin_le_one)
  obtain ⟨T', hT'nil, hcyc, hinc', hinc_ny', ⟨Λ, hΛ⟩, hfirst, hlast⟩ :=
    exists_seqCoupling p h S hL G' st.isNilpotent_T (U := 0) IsNilpotent.zero (half_pos hθ) hη
  rw [midOp_zero] at hinc' hinc_ny'
  have hC5 : (0 : ℝ) ≤ 5 - (1 / 2) ^ m := by linarith
  have hDle : ‖S.diag st.T 0 st.T‖ ≤ 5 - (1 / 2) ^ m :=
    S.norm_diag_le_of_ny (hω m).le (fun y => norm_nonneg _) hC5 st.norm_T_le st.ny_T_le
      (by rw [norm_zero]; exact hC5)
  have hT'5 : ‖T'‖ ≤ 5 := by
    have h1 := norm_sub_norm_le T' (S.diag st.T 0 st.T); linarith
  have hT'y : ∀ y, ‖G' (T' y)‖ ≤ 5 * ‖G' y‖ := by
    intro y
    have h1 : ‖G' (S.diag st.T 0 st.T y)‖ ≤ (5 - (1 / 2) ^ m) * ‖G' y‖ :=
      S.ny_diag_le_of_ny (hα0 m).le (hα1 m).le (fun y => norm_nonneg _) hC5 st.ny_T_le
        st.ny_T_le (by rw [norm_zero]; exact hC5) y
    have h3 : G' (T' y) = G' (S.diag st.T 0 st.T y) + G' ((T' - S.diag st.T 0 st.T) y) := by
      rw [← map_add, sub_apply, add_sub_cancel]
    rw [h3]
    calc _ ≤ ‖G' (S.diag st.T 0 st.T y)‖ + ‖G' ((T' - S.diag st.T 0 st.T) y)‖ := norm_add_le _ _
      _ ≤ (5 - (1 / 2) ^ m) * ‖G' y‖ + θ / 2 * ‖G' y‖ := add_le_add h1 (hinc_ny' y)
      _ = (5 - (1 / 2) ^ m + θ / 2) * ‖G' y‖ := by ring
      _ ≤ 5 * ‖G' y‖ := by gcongr; linarith
  -- 4. Lifted fields and new terms
  choose Q hQ hQbd hQapp hQdiff using fun N : Fin (m + 1) =>
    hliftf N T' Λ fun f g hf hg => ⟨(hΛ f g hf hg).1, (hΛ f g hf hg).2.trans
      (mul_le_mul_of_nonneg_right (hηle N) (by positivity))⟩
  choose Q' Mq hQ' hQ'bd hMq hQ'app hQ'diff using fun N : Fin (m + 1) =>
    exists_stepHField st.toSeqStage S α (hα0 m) (hα1 m) (hω m) hT'nil hcyc hfirst hlast N
      ((m : ℝ) + 2) hε4
  have hPny : ∀ N z y, ‖G' ((Q N z + Q' N z) y)‖ ≤ (st.Pbd N + ε / 4 + Mq N) * ‖G' y‖ := by
    intro N z y
    rw [add_apply, map_add]
    calc ‖G' (Q N z y) + G' (Q' N z y)‖ ≤ ‖G' (Q N z y)‖ + ‖G' (Q' N z y)‖ := norm_add_le _ _
      _ ≤ (st.Pbd N + ε / 4) * ‖G' y‖ + Mq N * ‖G' y‖ := add_le_add (hQbd N z y) (hQ'bd N z y)
      _ = (st.Pbd N + ε / 4 + Mq N) * ‖G' y‖ := by ring
  -- 5. Transfer margins
  choose ηt hηt htrans using fun N : Fin (m + 1) =>
    exists_seqTransferField hd'1 G' ((hQ N).add (hQ' N)) (hPny N) ((m : ℝ) + 2) hε2
  obtain ⟨ηtr, hηtrdef⟩ : ∃ x : ℝ, x = Finset.univ.inf' Finset.univ_nonempty ηt := ⟨_, rfl⟩
  have hηtr : 0 < ηtr := by rw [hηtrdef]; exact (Finset.lt_inf'_iff _).2 fun N _ => hηt N
  have hηtrle : ∀ N, ηtr ≤ ηt N := fun N => by
    rw [hηtrdef]; exact Finset.inf'_le _ (Finset.mem_univ N)
  -- 6. Power stage with tightened `ξ = τ m * (1/2)^m`
  obtain ⟨ξ, hξdef⟩ : ∃ x : ℝ, x = τ m * (1 / 2) ^ m := ⟨_, rfl⟩
  have hξ : 0 < ξ := hξdef ▸ mul_pos hτm0 hhalf
  have hξ_std : ξ ≤ (1 / 2) ^ m := by
    rw [hξdef]; exact mul_le_of_le_one_left hhalf.le hτm1
  have hξ1 : ξ ≤ 1 := hξ_std.trans hhalf1
  have hlipP := lipConst_nonneg (sched m) h6
  obtain ⟨ηp, hηpdef⟩ : ∃ x : ℝ,
      x = min (θ / 2) (min ηtr (ξ / 4 / (lipConst (sched m) (5 + 1) + 1))) := ⟨_, rfl⟩
  have hηp : 0 < ηp := by
    rw [hηpdef]
    exact lt_min (half_pos hθ) (lt_min hηtr (div_pos (div_pos hξ (by norm_num)) (by linarith)))
  have hηp1 : ηp ≤ θ / 2 := by rw [hηpdef]; exact min_le_left _ _
  have hηp2 : ηp ≤ ηtr := by rw [hηpdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hηp3 : (lipConst (sched m) (5 + 1) + 1) * ηp ≤ ξ / 4 := by
    have h1 : ηp ≤ ξ / 4 / (lipConst (sched m) (5 + 1) + 1) := by
      rw [hηpdef]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1; linarith
  obtain ⟨μ, Nc, hpow⟩ := exists_seqPowerBlock_Z p G' hT'nil hT'5 hT'y (sched m) hP0 hηp
  obtain ⟨G'', S'', hS''J, hext, hfst, hlst, htri, htri_fst, htri_tail, hfst_lst_zero⟩ := hEnl Nc
  have hdn : st.d + st.d + (4 * L - 2 * st.d) ≤ st.d + st.d + (4 * L - 2 * st.d + Nc) := by omega
  obtain ⟨T'', Zext, hT''nil, hnear, hnear_ny, hE1, hE2, hE2y, hZext_norm, hZext_supp, hblock⟩ :=
    hpow (st.d + st.d + (4 * L - 2 * st.d + Nc)) (by omega) G'' hext
  have hinc2 := SeqStep.sub_diag_enlarge_le hext hdn hfst hlst htri hinc' hinc_ny' hnear hnear_ny
  have hηθ : ηp + θ / 2 ≤ θ := by linarith
  have hinc : ‖T'' - S''.diag st.T 0 st.T‖ ≤ θ :=
    ContinuousLinearMap.opNorm_le_bound _ hθ.le fun z =>
      (hinc2 z).1.trans (mul_le_mul_of_nonneg_right hηθ (norm_nonneg _))
  have hinc_ny : ∀ z, ‖G'' ((T'' - S''.diag st.T 0 st.T) z)‖ ≤ θ * ‖G'' z‖ := fun z =>
    (hinc2 z).2.trans (mul_le_mul_of_nonneg_right hηθ (norm_nonneg _))
  have hD''le : ‖S''.diag st.T 0 st.T‖ ≤ 5 - (1 / 2) ^ m :=
    S''.norm_diag_le_of_ny (hω m).le (fun y => norm_nonneg _) hC5 st.norm_T_le st.ny_T_le
      (by rw [norm_zero]; exact hC5)
  have hT''norm : ‖T''‖ ≤ 5 - (1 / 2) ^ (m + 1) := by
    have h1 := norm_sub_norm_le T'' (S''.diag st.T 0 st.T); rw [hpow1]; linarith
  have hT''ny : ∀ z, ‖G'' (T'' z)‖ ≤ (5 - (1 / 2) ^ (m + 1)) * ‖G'' z‖ := by
    intro z
    have h1 : ‖G'' (S''.diag st.T 0 st.T z)‖ ≤ (5 - (1 / 2) ^ m) * ‖G'' z‖ :=
      S''.ny_diag_le_of_ny (hα0 m).le (hα1 m).le (fun y => norm_nonneg _) hC5 st.ny_T_le
        st.ny_T_le (by rw [norm_zero]; exact hC5) z
    have h3 : G'' (T'' z) = G'' (S''.diag st.T 0 st.T z) +
        G'' ((T'' - S''.diag st.T 0 st.T) z) := by rw [← map_add, sub_apply, add_sub_cancel]
    rw [h3]
    calc _ ≤ ‖G'' (S''.diag st.T 0 st.T z)‖ + ‖G'' ((T'' - S''.diag st.T 0 st.T) z)‖ :=
          norm_add_le _ _
      _ ≤ (5 - (1 / 2) ^ m) * ‖G'' z‖ + θ * ‖G'' z‖ := add_le_add h1 (hinc_ny z)
      _ = (5 - (1 / 2) ^ m + θ) * ‖G'' z‖ := by ring
      _ ≤ (5 - (1 / 2) ^ (m + 1)) * ‖G'' z‖ := by gcongr; rw [hpow1]; linarith
  -- Properties of `T'ext = zeroExt ∘ T' ∘ zeroExt`
  let T'ext : FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d + Nc))) →L[ℂ]
      FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d + Nc))) :=
    (zeroExtL p (st.d + st.d + (4 * L - 2 * st.d)) (st.d + st.d + (4 * L - 2 * st.d + Nc))).comp
      (T'.comp (zeroExtL p (st.d + st.d + (4 * L - 2 * st.d + Nc))
        (st.d + st.d + (4 * L - 2 * st.d))))
  have hT'ext_norm : ‖T'ext‖ ≤ 5 := (norm_zeroExtL_comp_le T').trans hT'5
  have hT'ext_ny : ∀ z, ‖G'' (T'ext z)‖ ≤ 5 * ‖G'' z‖ := fun z => by
    change ‖G'' (zeroExt p (T' (zeroExt p z)))‖ ≤ 5 * ‖G'' z‖
    rw [hext.incl, norm_zeroExt p hdn]
    calc ‖G' (T' (zeroExt p z))‖ ≤ 5 * ‖G' (zeroExt p z)‖ := hT'y _
      _ = 5 * ‖zeroExt p (G'' z)‖ := by rw [← hext.proj]
      _ ≤ 5 * ‖G'' z‖ := mul_le_mul_of_nonneg_left (norm_zeroExt_le p _) (by norm_num)
  have hT'ext_sub_eq : ∀ z, (T'ext - S''.diag st.T 0 st.T) z =
      zeroExt p ((T' - S.diag st.T 0 st.T) (zeroExt p z)) := fun z => by
    rw [sub_apply, SeqStep.diag_zero_enlarge hfst hlst htri st.T st.T z]
    change zeroExt p (T' (zeroExt p z)) - zeroExt p (S.diag st.T 0 st.T (zeroExt p z)) = _
    rw [← map_sub]
    rfl
  have hT'ext_sub : ‖T'ext - S''.diag st.T 0 st.T‖ ≤ θ / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hθ).le fun z => ?_
    rw [hT'ext_sub_eq, norm_zeroExt p hdn]
    exact ((T' - S.diag st.T 0 st.T).le_opNorm _).trans
      (mul_le_mul hinc' (norm_zeroExt_le p z) (norm_nonneg _) (half_pos hθ).le)
  have hT'ext_sub_ny : ∀ z, ‖G'' ((T'ext - S''.diag st.T 0 st.T) z)‖ ≤ (θ / 2) * ‖G'' z‖ :=
    fun z => by
      rw [hT'ext_sub_eq, hext.incl, norm_zeroExt p hdn]
      calc ‖G' ((T' - S.diag st.T 0 st.T) (zeroExt p z))‖
          ≤ θ / 2 * ‖G' (zeroExt p z)‖ := hinc_ny' _
        _ = θ / 2 * ‖zeroExt p (G'' z)‖ := by rw [← hext.proj]
        _ ≤ θ / 2 * ‖G'' z‖ := mul_le_mul_of_nonneg_left (norm_zeroExt_le p _) (half_pos hθ).le
  -- 7. Transferred fields and next stage
  choose Q'' hQ'' hQ''bd hQ''app hQ''diff using fun N : Fin (m + 1) =>
    htrans N (st.d + st.d + (4 * L - 2 * st.d + Nc)) hdn G'' T'' hext fun z =>
      (hnear z).trans (mul_le_mul_of_nonneg_right (hηp2.trans (hηtrle N)) (norm_nonneg _))
  have happrox_tight : ∀ (N : Fin (m + 1))
      (z : FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d + Nc)))), ‖z‖ ≤ (m : ℝ) + 2 →
      ‖Q'' N z z - S''.dmap (fun y => st.P N y y) z - stepH α st.toSeqStage S'' N z‖ ≤
        τ m * (1 / 2) ^ (m + 1) := by
    intro N z hz
    rw [SeqStep.dmap_enlarge hfst hlst htri, stepH_enlarge α st.toSeqStage hfst htri]
    refine (norm_approx_enlarge_le (hQapp N) (hQ'app N) (hQ''app N) z hz).trans_eq ?_
    rw [hεdef]; ring
  have happrox : ∀ (N : Fin (m + 1))
      (z : FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d + Nc)))), ‖z‖ ≤ (m : ℝ) + 2 →
      ‖Q'' N z z - S''.dmap (fun y => st.P N y y) z - stepH α st.toSeqStage S'' N z‖ ≤
        (1 / 2) ^ (m + 1) := fun N z hz =>
    (happrox_tight N z hz).trans (hεdef ▸ hε_le)
  have hdiff : ∀ (N : Fin (m + 1))
      (z z' : FinLp p (Fin (st.d + st.d + (4 * L - 2 * st.d + Nc)))),
      ‖G'' (Q'' N z z - Q'' N z' z')‖ ≤
        ‖G'' (S''.dmap (fun y => st.P N y y) z - S''.dmap (fun y => st.P N y y) z')‖ +
          ‖G'' (stepH α st.toSeqStage S'' N z - stepH α st.toSeqStage S'' N z')‖ +
            (1 / 2) ^ (m + 1) * ‖G'' (z - z')‖ := by
    intro N z z'
    rw [SeqStep.dmap_enlarge hfst hlst htri, SeqStep.dmap_enlarge hfst hlst htri,
      stepH_enlarge α st.toSeqStage hfst htri, stepH_enlarge α st.toSeqStage hfst htri]
    refine (norm_diff_enlarge_le hext hdn hε4.le hε4.le (hQdiff N) (hQ'diff N) (hQ''diff N)
      z z').trans ?_
    have hεsum : ε / 2 + ε / 4 + ε / 4 = ε := by ring
    rw [hεsum]
    gcongr
  have hd'' : 1 ≤ st.d + st.d + (4 * L - 2 * st.d + Nc) := by omega
  let nx : SeqStage p (m + 1) := st.toSeqStage.succ S'' (hα1 m) hd'' hT''nil hT''norm hT''ny
    Q'' hQ'' (fun N => st.Pbd N + ε / 4 + Mq N + ε / 2) hQ''bd (min st.rmin r)
    (lt_min st.rmin_pos hr) ((min_le_left _ _).trans st.rmin_le_one)
    ρreq' hρreq' ηreq' hηreq' Dreq' Areq'
  have hnxP : ∀ N z y, nx.P N.castSucc z y = Q'' N z y := fun N z y => by
    simp only [nx, SeqStage.succ, Fin.lastCases_castSucc]; rfl
  have hnxPbd : ∀ N, nx.Pbd N.castSucc = st.Pbd N + ε / 4 + Mq N + ε / 2 := fun N => by
    simp only [nx, SeqStage.succ, Fin.lastCases_castSucc]
  -- 8. Power fields with block approximation
  have hT''6 : ‖T''‖ ≤ 5 + 1 := by linarith
  have hT''y6 : ∀ z, ‖G'' (T'' z)‖ ≤ (5 + 1) * ‖G'' z‖ := fun z =>
    (hT''ny z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨deg, htail, hest, hbnd, hbnd_ny, hpow_approx⟩ :=
    exists_seqPowerFields_Z hdn (sched m) hP0 μ hξ hξ1 hηp.le hηp3 hT'5 hT''6 hT''y6
      hnear hE1 hE2 hE2y hblock
  have hest' : ∀ x : FinLp p (Fin st.d),
      ‖aeval T'' (expPoly ((μ : ℂ) * Complex.I) deg - 1 - sched m) (S''.Jlin x)‖ ≤
        ξ * ‖x‖ := by
    intro x
    rw [SeqStep.Jlin_enlarge htri x]
    refine (hest (S.Jlin x)).trans_eq ?_
    rw [hSJ x, norm_zeroExt p (show st.d ≤ st.d + st.d + (4 * L - 2 * st.d) by omega)]
  obtain ⟨rreq', hrreq'def⟩ : ∃ x : ℝ, x = ξ /
      (lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) + 1) := ⟨_, rfl⟩
  have hlipE := lipConst_nonneg (expPoly ((μ : ℂ) * Complex.I) deg - 1) h6
  have hrreq' : 0 < rreq' := by rw [hrreq'def]; exact div_pos hξ (by linarith)
  have hlip_le : lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) * rreq' ≤ ξ := by
    rw [hrreq'def]
    generalize lipConst (expPoly ((μ : ℂ) * Complex.I) deg - 1) (5 + 1) = x at hlipE ⊢
    calc x * (ξ / (x + 1)) = ξ * (x / (x + 1)) := by ring
      _ ≤ ξ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hξ.le
      _ = ξ := mul_one ξ
  exact ⟨{
    nx := nx
    k := 4 * L - 2 * st.d + Nc
    S := S''
    S_J := hS''J
    d_lt := by show st.d < st.d + st.d + (4 * L - 2 * st.d + Nc); omega
    V := 0
    θ := θ
    r := r
    B := B
    norm_V_le := by rw [norm_zero]; norm_num
    inc := hinc
    inc_ny := hinc_ny
    θ_le := hθ_std
    r_pos := hr
    rmin_eq := rfl
    res_t := hres_t
    two_mul_le_B := hB2
    r_mul_B_lt := hrB
    res_V := fun _ _ _ hw => res_zero p hw
    eig := eig_zero p (⟨0, by omega⟩ : Fin (4 * L - 2 * st.d + Nc)) m
    dense_succ := fun n i => by
      simp only [nx, SeqStage.succ, SeqStage.succDense, Fin.lastCases_castSucc]; rfl
    tgt_succ := fun N => by
      simp only [nx, SeqStage.succ, Fin.lastCases_castSucc]; rfl
    rd_succ := fun N z => by
      simp only [nx, SeqStage.succ, SeqStage.succRd, Fin.lastCases_castSucc]; rfl
    approx := fun N z hz => by rw [hnxP]; exact happrox N z hz
    diff := fun N z z' => by rw [hnxP, hnxP]; exact hdiff N z z'
    Pbd_le := fun N hN => by
      rw [hnxPbd, hMq N (by omega)]
      linarith
    ρreq_le := hρreq_le
    ηreq_le := hηreq_le
    Dreq_le := hDreq_le
    Areq_le := hAreq_le
    poly := fun q hq0 _ _ => poly_zero p hρreq'.le hηreq'.le q hq0
    mod := hmod
    V_eq_zero := rfl
    r_le_rreq := hr_le
    μ := μ
    deg := deg
    ξ := ξ
    ξ_le := hξ_std
    tail_le := htail
    est := hest'
    bnd := hbnd
    bnd_ny := hbnd_ny
    rreq' := rreq'
    rreq'_pos := hrreq'
    lip_le := hlip_le
    d' := st.d + st.d + (4 * L - 2 * st.d)
    d'_le := hdn
    two_mul_d_lt_d' := by show 2 * st.d < st.d + st.d + (4 * L - 2 * st.d); omega
    θ_tight := hθdef.le
    ξ_tight := hξdef.le
    approx_tight := fun N z hz => by rw [hnxP]; exact happrox_tight N z hz
    T'ext := T'ext
    norm_T'ext_le := hT'ext_norm
    ny_T'ext_le := hT'ext_ny
    T'ext_sub_diag := hT'ext_sub
    T'ext_sub_diag_ny := hT'ext_sub_ny
    Zext := Zext
    norm_Zext_le := hZext_norm
    Zext_support := hZext_supp
    pow_block_approx := hpow_approx
    tri_fst_apply := htri_fst
    tri_zero_tail := htri_tail
    fst_lst_zero_of_head_zero := hfst_lst_zero }⟩

/-! ### The tightened recursion and its record -/

/-- Hypotheses for the tightened sequence-space power recursion. -/
structure TightHyp (α ω τ : ℕ → ℝ) : Prop where
  α_pos : ∀ m, 0 < α m
  α_lt_one : ∀ m, α m < 1
  ω_pos : ∀ m, 0 < ω m
  τ_pos : ∀ m, 0 < τ m
  τ_le_one : ∀ m, τ m ≤ 1

namespace TightHyp

variable (p : ℝ≥0∞) [Fact (1 ≤ p)] {α ω τ : ℕ → ℝ} (hK : TightHyp α ω τ)

def nextOut {m : ℕ} (st : SeqPowStage p m) : TightStepOut p α ω τ st :=
  Classical.choice (exists_tightStepOut p α ω τ hK.α_pos hK.α_lt_one hK.ω_pos
    hK.τ_pos hK.τ_le_one st)

def stages (m : ℕ) : SeqPowStage p m :=
  Nat.rec (motive := fun m => SeqPowStage p m) (SeqPowStage.zero p)
    (fun _ st => (hK.nextOut p st).toSeqPowStepOut.next) m

def outs (m : ℕ) : TightStepOut p α ω τ (hK.stages p m) :=
  hK.nextOut p (hK.stages p m)

theorem stages_succ (m : ℕ) : (hK.stages p (m + 1)).toSeqStage = (hK.outs p m).nx := rfl

theorem stages_zero_T : (hK.stages p 0).T = 0 := rfl

theorem stages_zero_d : (hK.stages p 0).d = 1 := rfl

def tower : SeqTower p α ω where
  E m := FinLp p (Fin (hK.stages p m).d)
  M m := FinLp p (Fin (hK.outs p m).k)
  ny m z := ‖(hK.stages p m).G z‖
  ny_zero_eq _ := rfl
  α_pos := hK.α_pos
  α_lt_one := hK.α_lt_one
  ω_pos := hK.ω_pos
  step m := (hK.outs p m).S

def b (N : ℕ) : (hK.tower p).E N := (hK.stages p N).tgt (Fin.last N)

def F (N K : ℕ) (z : (hK.tower p).E (N + K)) : (hK.tower p).E (N + K) :=
  (hK.stages p (N + K)).P ⟨N, by omega⟩ z z

theorem F_zero (N : ℕ) (z : (hK.tower p).E (N + 0)) : hK.F p N 0 z = 0 := by
  show (hK.stages p N).P (Fin.last N) z z = 0
  rw [(hK.stages p N).P_last]; rfl

theorem le_d (m : ℕ) : m + 1 ≤ (hK.stages p m).d := by
  induction m with
  | zero => exact (SeqStage.zero p).one_le_d
  | succ m ih => exact (Nat.succ_le_succ ih).trans (hK.outs p m).d_lt

theorem two_mul_d_lt_d_succ (m : ℕ) :
    2 * (hK.stages p m).d < (hK.stages p (m + 1)).d :=
  lt_of_lt_of_le (hK.outs p m).two_mul_d_lt_d' (hK.outs p m).d'_le

def initCoords : InitCoords p (hK.tower p).J where
  d m := (hK.stages p m).d
  d_le m := (hK.outs p m).d_lt.le
  d_tendsto := tendsto_atTop_mono (hK.le_d p) (tendsto_add_atTop_nat 1)
  e _ := LinearIsometryEquiv.refl ℂ _
  e_J m x := (hK.outs p m).S_J x

theorem rmin_le_r {i k : ℕ} (h : i < k) : (hK.stages p k).rmin ≤ (hK.outs p i).r := by
  induction k, h using Nat.le_induction with
  | base => rw [stages_succ, (hK.outs p i).rmin_eq]; exact min_le_right _ _
  | succ k _ ih => rw [stages_succ, (hK.outs p k).rmin_eq]; exact (min_le_left _ _).trans ih

theorem req_mono {m k : ℕ} (h : m ≤ k) :
    (hK.stages p (k + 1)).ρreq ≤ (hK.stages p (m + 1)).ρreq ∧
      (hK.stages p (k + 1)).ηreq ≤ (hK.stages p (m + 1)).ηreq ∧
      (hK.stages p (m + 1)).Dreq ≤ (hK.stages p (k + 1)).Dreq ∧
      (hK.stages p (m + 1)).Areq ≤ (hK.stages p (k + 1)).Areq := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | succ k _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    exact ⟨(hK.outs p (k + 1)).ρreq_le.trans h1, (hK.outs p (k + 1)).ηreq_le.trans h2,
      h3.trans (hK.outs p (k + 1)).Dreq_le, h4.trans (hK.outs p (k + 1)).Areq_le⟩

def θ : ℕ → ℝ
  | 0 => 0
  | m + 1 => (hK.outs p m).θ

theorem θ_tight_le_one (m : ℕ) : hK.θ p (m + 1) ≤ τ m * (1 / 2) ^ (m + 2) :=
  (hK.outs p m).θ_tight.trans (mul_le_of_le_one_right (by have := hK.τ_pos m; positivity)
    ((min_le_left _ _).trans (hK.stages p m).rmin_le_one))

theorem θ_tight_le (m i : ℕ) (hi : i ≤ m) :
    hK.θ p (m + 1) ≤ τ m * (1 / 2) ^ (m + 2) * (hK.outs p i).r := by
  refine (hK.outs p m).θ_tight.trans
    (mul_le_mul_of_nonneg_left ?_ (by have := hK.τ_pos m; positivity))
  rcases hi.lt_or_eq with hi | rfl
  · exact (min_le_left _ _).trans (hK.rmin_le_r p hi)
  · exact min_le_right _ _

theorem θ_le_one (m : ℕ) : hK.θ p (m + 1) ≤ (1 / 2) ^ (m + 2) :=
  (hK.θ_tight_le_one p m).trans (mul_le_of_le_one_left (by positivity) (hK.τ_le_one m))

theorem θ_le (m i : ℕ) (hi : i ≤ m) :
    hK.θ p (m + 1) ≤ (1 / 2) ^ (m + 2) * (hK.outs p i).r :=
  (hK.θ_tight_le p m i hi).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hK.τ_le_one m))
      (hK.outs p i).r_pos.le)

theorem dense_eq (n K i : ℕ) :
    (hK.stages p (n + K)).dense ⟨n, by omega⟩ i =
      Jpow (hK.tower p).J n K ((hK.stages p n).dense (Fin.last n) i) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change (hK.outs p (n + K)).nx.dense (Fin.castSucc ⟨n, by omega⟩) i = _
    rw [(hK.outs p (n + K)).dense_succ, ih]; rfl

theorem tgt_eq (N K : ℕ) :
    (hK.stages p (N + K)).tgt ⟨N, by omega⟩ = Jpow (hK.tower p).J N K (hK.b p N) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change (hK.outs p (N + K)).nx.tgt (Fin.castSucc ⟨N, by omega⟩) = _
    rw [(hK.outs p (N + K)).tgt_succ, ih]; rfl

theorem rd_eq (N K : ℕ) (z : FinLp p (Fin (hK.stages p (N + K)).d)) :
    (hK.stages p (N + K)).rd ⟨N, by omega⟩ z = (hK.tower p).ny N ((hK.tower p).down N K z) := by
  induction K with
  | zero =>
    change (hK.stages p N).rd (Fin.last N) z = _
    rw [(hK.stages p N).rd_last]; rfl
  | succ K ih => exact ((hK.outs p (N + K)).rd_succ ⟨N, by omega⟩ z).trans (ih _)

theorem stepH_eq (N K : ℕ) (z : (hK.tower p).E (N + K + 1)) :
    stepH α (hK.stages p (N + K)).toSeqStage (hK.outs p (N + K)).S ⟨N, by omega⟩ z =
      (hK.tower p).grpH (hK.b p) N K z := by
  unfold stepH SeqTower.grpH
  rw [hK.tgt_eq p N K, hK.rd_eq p N K]
  by_cases hKN : K ≤ N
  · rw [ite_eq_left (show N + K ≤ 2 * N by omega), ite_eq_left hKN]; rfl
  · rw [ite_eq_right (show ¬ N + K ≤ 2 * N by omega), ite_eq_right hKN]; rfl

theorem recur (n : ℕ) : ∃ D : Set ((hK.tower p).E n), Dense D ∧
    ∀ y ∈ D, ∀ N₀, ∃ K, N₀ ≤ K ∧ hK.b p (n + K) = Jpow (hK.tower p).J n K y := by
  refine ⟨Set.range ((hK.stages p n).dense (Fin.last n)), (hK.stages p n).dense_last, ?_⟩
  rintro _ ⟨i, rfl⟩ N₀
  obtain ⟨N, hs, hN⟩ :=
    ((frequently_seqSched_eq n i).and_eventually (eventually_ge_atTop (n + N₀))).exists
  obtain ⟨K, rfl⟩ : ∃ K, N = n + K := ⟨N - n, by omega⟩
  refine ⟨K, by omega, ?_⟩
  have h1 : (⟨(seqSched (n + K)).1, Nat.lt_succ_of_le (seqSched_fst_le _)⟩ : Fin (n + K + 1)) =
      ⟨n, by omega⟩ := Fin.ext (by simp [hs])
  have h2 : (seqSched (n + K)).2 = i := by simp [hs]
  change (hK.stages p (n + K)).tgt (Fin.last (n + K)) = _
  rw [(hK.stages p (n + K)).tgt_last, h1, h2, hK.dense_eq p n K i]

theorem approx_tight (N K : ℕ) (z : (hK.tower p).E (N + K + 1))
    (hz : ‖z‖ ≤ ((N + K + 1 : ℕ) : ℝ) + 1) :
    ‖hK.F p N (K + 1) z - ((hK.tower p).step (N + K)).dmap (hK.F p N K) z -
      (hK.tower p).grpH (hK.b p) N K z‖ ≤ τ (N + K) * (1 / 2) ^ (N + K + 1) := by
  rw [← hK.stepH_eq p N K z]
  exact (hK.outs p (N + K)).approx_tight ⟨N, by omega⟩ z (hz.trans (by push_cast; linarith))

theorem approx (N K : ℕ) (z : (hK.tower p).E (N + K + 1))
    (hz : ‖z‖ ≤ ((N + K + 1 : ℕ) : ℝ) + 1) :
    ‖hK.F p N (K + 1) z - ((hK.tower p).step (N + K)).dmap (hK.F p N K) z -
      (hK.tower p).grpH (hK.b p) N K z‖ ≤ (1 / 2) ^ (N + K + 1) :=
  (hK.approx_tight p N K z hz).trans
    (mul_le_of_le_one_left (by positivity) (hK.τ_le_one (N + K)))

theorem diff : (hK.tower p).DiffIneq (hK.b p) (fun n => (1 / 2) ^ n) (hK.F p) := by
  intro N K z z'
  rw [← hK.stepH_eq p N K z, ← hK.stepH_eq p N K z']
  exact (hK.outs p (N + K)).diff ⟨N, by omega⟩ z z'

def pbd (N K : ℕ) : ℝ := (hK.stages p (N + K)).Pbd ⟨N, by omega⟩

theorem pbd_le (N j : ℕ) : hK.pbd p N (N + 1 + j) ≤ hK.pbd p N (N + 1) + (1 - (1 / 2) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : hK.pbd p N (N + 1 + j + 1) ≤
        hK.pbd p N (N + 1 + j) + (1 / 2) ^ (N + (N + 1 + j) + 1) :=
      (hK.outs p (N + (N + 1 + j))).Pbd_le ⟨N, by omega⟩ (show 2 * N < N + (N + 1 + j) by omega)
    have h2 : ((1 : ℝ) / 2) ^ (N + (N + 1 + j) + 1) ≤ (1 / 2) ^ (j + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : ((1 : ℝ) / 2) ^ (j + 1) = (1 / 2) ^ j / 2 := by rw [pow_succ]; ring
    rw [show N + 1 + (j + 1) = N + 1 + j + 1 by omega, pow_succ]
    linarith

theorem pbd_le_sum (N K : ℕ) :
    hK.pbd p N K ≤ ∑ j ∈ Finset.range (N + 2), |hK.pbd p N j| + 1 := by
  have hlow : ∀ K, K ≤ N + 1 → hK.pbd p N K ≤ ∑ j ∈ Finset.range (N + 2), |hK.pbd p N j| :=
    fun K hKN => (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |hK.pbd p N j|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
  rcases le_or_gt K (N + 1) with hKN | hKN
  · linarith [hlow K hKN]
  · obtain ⟨j, rfl⟩ : ∃ j, K = N + 1 + j := ⟨K - (N + 1), by omega⟩
    have := hK.pbd_le p N j
    have := hlow (N + 1) le_rfl
    have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    linarith

theorem mod (N : ℕ) : ∃ Mb : ℝ, ∀ K (z : (hK.tower p).E (N + K)),
    ‖z‖ ≤ ((N + K : ℕ) : ℝ) + 1 →
    ∃ g : ℂ[X], g.coeff 0 = 0 ∧ aeval (hK.stages p (N + K)).T g z = hK.F p N K z ∧
      (∀ y, (hK.tower p).ny (N + K) (aeval (hK.stages p (N + K)).T g y) ≤
        Mb * (hK.tower p).ny (N + K) y) ∧
      (∀ k, N + K ≤ k → ‖aeval (hK.outs p k).V g‖ ≤ 1) ∧
      lipConst g (5 + 1) * (hK.outs p (N + K)).r ≤ (1 / 2) ^ (N + K) / 2 := by
  refine ⟨∑ j ∈ Finset.range (N + 2), |hK.pbd p N j| + 1, fun K z hz => ?_⟩
  obtain ⟨n, a, q, δ, haeval, hlip, hsum, hq⟩ := (hK.outs p (N + K)).mod ⟨N, by omega⟩ z hz
  refine ⟨∑ i, a i • q i, ?_, ?_, fun y => ?_, fun k hk => ?_, hlip⟩
  · simp [(hq _).1]
  · rw [haeval]; rfl
  · rw [haeval]
    exact ((hK.stages p (N + K)).P_ny ⟨N, by omega⟩ z y).trans
      (mul_le_mul_of_nonneg_right (hK.pbd_le_sum p N K) (norm_nonneg _))
  obtain ⟨hρ, hη, hD, hA⟩ := hK.req_mono p hk
  have hqk : ∀ i, ‖aeval (hK.outs p k).V (q i)‖ ≤
      2 * δ + (hK.stages p (N + K + 1)).ηreq := by
    intro i
    obtain ⟨hq0, hqD, hqA, hqK⟩ := hq i
    refine ((hK.outs p k).poly (q i) hq0 (lt_of_lt_of_le hqD hD) (hqA.trans hA) δ
      fun z hz => hqK z (hz.trans hρ)).trans ?_
    change 2 * δ + (hK.stages p (k + 1)).ηreq ≤ _
    linarith
  rw [map_sum]
  calc ‖∑ i, aeval (hK.outs p k).V (a i • q i)‖
      ≤ ∑ i, ‖aeval (hK.outs p k).V (a i • q i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ * (2 * δ + (hK.stages p (N + K + 1)).ηreq) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_smul, norm_smul]
        exact mul_le_mul_of_nonneg_left (hqk i) (norm_nonneg _)
    _ = (∑ i, ‖a i‖) * (2 * δ + (hK.stages p (N + K + 1)).ηreq) := by rw [Finset.sum_mul]
    _ ≤ 1 := hsum

def seqRecord : SeqRecord p α ω {0} where
  tower := hK.tower p
  t m := (hK.stages p m).T
  V m := (hK.outs p m).V
  bound := 5
  norm_t_le m := (hK.stages p m).norm_T_le.trans (sub_le_self _ (by positivity))
  ny_t_le m z := ((hK.stages p m).ny_T_le z).trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (norm_nonneg _))
  norm_V_le m := (hK.outs p m).norm_V_le
  θ := hK.θ p
  r m := (hK.outs p m).r
  r_pos m := (hK.outs p m).r_pos
  inc m := (hK.outs p m).inc
  inc_ny m := (hK.outs p m).inc_ny
  θ_le_one := hK.θ_le_one p
  θ_le := hK.θ_le p
  B m := (hK.outs p m).B
  res_t m := (hK.outs p m).res_t
  res_V m k hmk w hw := by
    obtain ⟨hu, hinv⟩ := (hK.outs p k).res_V m hmk w hw
    exact ⟨hu, hinv.trans (hK.outs p m).two_mul_le_B⟩
  r_mul_B_lt m := (hK.outs p m).r_mul_B_lt
  eig m := (hK.outs p m).eig
  ρ m := (m : ℝ) + 1
  ρ_tendsto := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  ε n := (1 / 2) ^ n
  ε_nonneg n := by positivity
  ε_summable := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  γ m := (1 / 2) ^ m / 2
  γ_tendsto := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).div_const 2
    rwa [zero_div] at h
  b := hK.b p
  recur := hK.recur p
  F := hK.F p
  F_zero := hK.F_zero p
  approx N K z hz := hK.approx p N K z hz
  diff := hK.diff p
  mod N := hK.mod p N

def seqPowRecord : SeqPowRecord p α ω where
  toSeqRecord := hK.seqRecord p
  V_eq_zero m := (hK.outs p m).V_eq_zero
  μ m := (hK.outs p m).μ
  deg m := (hK.outs p m).deg
  ξ m := (hK.outs p m).ξ
  ξ_le m := (hK.outs p m).ξ_le
  tail_le m := (hK.outs p m).tail_le
  lip_le m := (mul_le_mul_of_nonneg_left (hK.outs p (m + 1)).r_le_rreq
    (lipConst_nonneg _ (by show (0 : ℝ) ≤ 5 + 1; norm_num))).trans (hK.outs p m).lip_le
  est m := (hK.outs p m).est
  bnd m := (hK.outs p m).bnd
  bnd_ny m := (hK.outs p m).bnd_ny

end TightHyp

end Paper2
