module

public import Mathlib

/-!
# Markushevich bases for infinite-dimensional separable complex Banach spaces

A self-contained proof of Markushevich's theorem (1943): every infinite-dimensional separable
complex normed space `Y` admits a normalized Markushevich basis `(y_k, f_k)_{k ≥ 0}` in
`Y × Y*` satisfying:

* biorthogonality `f_i (y_j) = δ_{ij}`;
* normalization `‖y_i‖ = 1`;
* fundamentality `Dense (span ℂ (range y))`;
* totality `(∀ i, f_i x = 0) → x = 0`.

We also define the pre-fixed sandwich weights `w k`, level-norm ratios `Λ m`, and tightening
factors `τ m = 1 / (Λ (m + 1) + 2) ∈ (0, 1]`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Paper2

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-! ### Elementary finite-dimensional dual helper lemmas -/

/-- Given a finite-dimensional subspace `M` and `v ∉ M`, there is a continuous linear functional
vanishing on `M` and taking the value `1` at `v`. -/
theorem exists_dual_eq_one_of_notMem_finDim (M : Submodule ℂ Y) [FiniteDimensional ℂ M]
    {v : Y} (hv : v ∉ M) :
    ∃ φ : StrongDual ℂ Y, (∀ x ∈ M, φ x = 0) ∧ φ v = 1 := by
  let L : (M × ℂ) →ₗ[ℂ] Y :=
    { toFun := fun p => (p.1 : Y) + p.2 • v
      map_add' := fun p q => by simp [add_smul]; abel
      map_smul' := fun c p => by simp [smul_add, mul_smul] }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x, hx⟩, c⟩ h
    change x + c • v = 0 at h
    have hc : c = 0 := by
      by_contra hc0
      have hvM : v ∈ M := by
        have h1 : c • v = -x := eq_neg_of_add_eq_zero_right h
        have h2 : v = c⁻¹ • (-x) := by rw [← h1, inv_smul_smul₀ hc0]
        rw [h2]
        exact M.smul_mem _ (M.neg_mem hx)
      exact hv hvM
    subst hc
    simp only [zero_smul, add_zero] at h
    ext
    · exact h
    · rfl
  let e : (M × ℂ) ≃ₗ[ℂ] LinearMap.range L := LinearEquiv.ofInjective L hLinj
  have : FiniteDimensional ℂ (LinearMap.range L) := Module.Finite.equiv e
  let ψ₀ : LinearMap.range L →ₗ[ℂ] ℂ := (LinearMap.snd ℂ M ℂ).comp e.symm.toLinearMap
  let ψ : StrongDual ℂ (LinearMap.range L) := LinearMap.toContinuousLinearMap ψ₀
  obtain ⟨φ, hφ, -⟩ := exists_extension_norm_eq (LinearMap.range L) ψ
  refine ⟨φ, fun x hx => ?_, ?_⟩
  · have hmem : x ∈ LinearMap.range L := ⟨(⟨x, hx⟩, 0), by simp [L]⟩
    have h1 : φ x = ψ ⟨x, hmem⟩ := hφ ⟨x, hmem⟩
    have h2 : e (⟨x, hx⟩, 0) = ⟨x, hmem⟩ := Subtype.ext (by simp [e, L])
    rw [h1]
    change (LinearMap.snd ℂ M ℂ) (e.symm ⟨x, hmem⟩) = 0
    rw [← h2, e.symm_apply_apply]
    rfl
  · have hmem : v ∈ LinearMap.range L := ⟨(0, 1), by simp [L]⟩
    have h1 : φ v = ψ ⟨v, hmem⟩ := hφ ⟨v, hmem⟩
    have h2 : e (0, 1) = ⟨v, hmem⟩ := Subtype.ext (by simp [e, L])
    rw [h1]
    change (LinearMap.snd ℂ M ℂ) (e.symm ⟨v, hmem⟩) = 1
    rw [← h2, e.symm_apply_apply]
    rfl

/-- Finite-dimensional annihilator lemma: if `ψ` vanishes on `⋂_i ker (φ_i)`, then `ψ` is a
linear combination of `φ_0, …, φ_{m-1}`. -/
theorem mem_span_of_forall_ker_le {m : ℕ} (φ : Fin m → StrongDual ℂ Y) (ψ : StrongDual ℂ Y)
    (h : ∀ x : Y, (∀ i, φ i x = 0) → ψ x = 0) :
    ψ ∈ Submodule.span ℂ (Set.range φ) := by
  let T : Y →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun x i => φ i x
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }
  have hker : LinearMap.ker T ≤ LinearMap.ker ψ.toLinearMap := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact h x fun i => congrFun hx i
  let q : LinearMap.range T →ₗ[ℂ] ℂ :=
    ((LinearMap.ker T).liftQ ψ.toLinearMap hker).comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨H, hH⟩ := LinearMap.exists_extend q
  have hψ_eq : ψ = ∑ i : Fin m, H (Pi.single i (1 : ℂ)) • φ i := by
    ext x
    have hTx : T x = ∑ i : Fin m, φ i x • Pi.single i (1 : ℂ) := by
      ext j
      simp [T, Finset.sum_apply, Pi.single_apply]
    have hqTx : H (T x) = ψ x := by
      have h1 := LinearMap.congr_fun hH ⟨T x, ⟨x, rfl⟩⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
      rw [h1]
      change (LinearMap.ker T).liftQ ψ.toLinearMap hker
        (T.quotKerEquivRange.symm ⟨T x, ⟨x, rfl⟩⟩) = ψ x
      have h2 : T.quotKerEquivRange (Submodule.Quotient.mk x) = ⟨T x, ⟨x, rfl⟩⟩ := rfl
      rw [← h2, LinearEquiv.symm_apply_apply]
      rfl
    rw [← hqTx, hTx, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hψ_eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Every separable nontrivial normed space has a dense sequence `u : ℕ → Y` and a separating
sequence of functionals `g : ℕ → StrongDual ℂ Y`. -/
theorem exists_dense_and_separating [TopologicalSpace.SeparableSpace Y] [Nontrivial Y] :
    ∃ (u : ℕ → Y) (g : ℕ → StrongDual ℂ Y),
      Dense (Set.range u) ∧ ∀ x : Y, (∀ n, g n x = 0) → x = 0 := by
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense Y
  have hDne : D.Nonempty := hDdense.nonempty
  obtain ⟨u, hu⟩ := hDcount.exists_eq_range hDne
  choose g hg_norm hg_val using fun n : ℕ => exists_dual_vector'' ℂ (u n)
  refine ⟨u, g, hu ▸ hDdense, fun x hx => ?_⟩
  by_contra hx0
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨y, hyx, hyD⟩ := Metric.dense_iff.1 hDdense x (‖x‖ / 3) (by positivity)
  rw [hu] at hyD
  obtain ⟨n, rfl⟩ := hyD
  rw [Metric.mem_ball, dist_eq_norm] at hyx
  have hun : 2 * ‖x‖ / 3 < ‖u n‖ := by
    have h1 := norm_sub_norm_le x (u n)
    rw [norm_sub_rev] at h1
    linarith
  have hdiff : ‖g n (u n) - g n x‖ < ‖x‖ / 3 := by
    rw [← map_sub]
    calc ‖g n (u n - x)‖ ≤ ‖g n‖ * ‖u n - x‖ := (g n).le_opNorm _
      _ ≤ 1 * ‖u n - x‖ := mul_le_mul_of_nonneg_right (hg_norm n) (norm_nonneg _)
      _ = ‖u n - x‖ := one_mul _
      _ < ‖x‖ / 3 := hyx
  rw [hg_val n, hx n, sub_zero, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hdiff
  linarith

/-! ### Inductive construction of a Markushevich basis -/

/-- A finite normalized biorthogonal system of length `m` in `Y × Y*`. -/
structure BiorthSys (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] (m : ℕ) where
  y : Fin m → Y
  f : Fin m → StrongDual ℂ Y
  biorth : ∀ i j, f i (y j) = if i = j then 1 else 0
  norm_y : ∀ i, ‖y i‖ = 1

/-- Extend a finite biorthogonal system by one step so that `v` lies in the span of the vectors. -/
theorem BiorthSys.extend_vec {m : ℕ} (hinf : ¬ FiniteDimensional ℂ Y)
    (B : BiorthSys Y m) (v : Y) :
    ∃ B' : BiorthSys Y (m + 1),
      (∀ i : Fin m, B'.y i.castSucc = B.y i) ∧
      (∀ i : Fin m, B'.f i.castSucc = B.f i) ∧
      v ∈ Submodule.span ℂ (Set.range B'.y) := by
  -- Pick a vector `v₁ ∉ span (range B.y)`: use `v` itself if possible, else any vector outside
  have hex : ∃ v₁ : Y, v₁ ∉ Submodule.span ℂ (Set.range B.y) ∧
      (v ∉ Submodule.span ℂ (Set.range B.y) → v₁ = v) := by
    by_cases hv : v ∈ Submodule.span ℂ (Set.range B.y)
    · have hne : Submodule.span ℂ (Set.range B.y) ≠ ⊤ := by
        intro htop
        apply hinf
        have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range B.y)) :=
          FiniteDimensional.span_of_finite ℂ (Set.finite_range B.y)
        exact Module.Finite.equiv (LinearEquiv.ofTop _ htop)
      obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Y, v₁ ∉ Submodule.span ℂ (Set.range B.y) := by
        by_contra h
        push Not at h
        exact hne (eq_top_iff.2 fun x _ => h x)
      exact ⟨v₁, hv₁, fun h => absurd hv h⟩
    · exact ⟨v, hv, fun _ => rfl⟩
  obtain ⟨v₁, hv₁_not, hv₁_eq⟩ := hex
  let proj : Y := ∑ i : Fin m, B.f i v₁ • B.y i
  have hproj_mem : proj ∈ Submodule.span ℂ (Set.range B.y) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let w : Y := v₁ - proj
  have hw_not : w ∉ Submodule.span ℂ (Set.range B.y) := by
    intro hw
    have : v₁ = w + proj := by simp [w]
    rw [this] at hv₁_not
    exact hv₁_not (Submodule.add_mem _ hw hproj_mem)
  have hw_ne : w ≠ 0 := fun h => hw_not (h ▸ Submodule.zero_mem _)
  have hw_norm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  have hfw : ∀ i : Fin m, B.f i w = 0 := fun i => by
    simp only [w, proj, map_sub, map_sum, map_smul, smul_eq_mul, B.biorth]
    simp
  let ynew : Y := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hynew_norm : ‖ynew‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.mpr hw_ne)),
      inv_mul_cancel₀ hw_norm]
  have hynew_not : ynew ∉ Submodule.span ℂ (Set.range B.y) := by
    intro hy
    have hw_eq : w = ((‖w‖ : ℝ) : ℂ) • ynew := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hw_norm, Complex.ofReal_one, one_smul]
    rw [hw_eq] at hw_not
    exact hw_not (Submodule.smul_mem _ _ hy)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range B.y)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range B.y)
  obtain ⟨fnew, hfnew_zero, hfnew_one⟩ :=
    exists_dual_eq_one_of_notMem_finDim (Submodule.span ℂ (Set.range B.y)) hynew_not
  let B' : BiorthSys Y (m + 1) :=
    { y := Fin.snoc B.y ynew
      f := Fin.snoc B.f fnew
      biorth := fun i j => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · refine Fin.lastCases ?_ (fun j => ?_) j
          · simp [hfnew_one]
          · simp [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j).symm]
            exact hfnew_zero (B.y j) (Submodule.subset_span ⟨j, rfl⟩)
        · refine Fin.lastCases ?_ (fun j => ?_) j
          · simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last i, ynew, hfw i]
          · simp [Fin.snoc_castSucc, Fin.castSucc_inj, B.biorth i j]
      norm_y := fun i => Fin.lastCases (by simp [hynew_norm]) (fun i => by simp [B.norm_y i]) i }
  have hspan_mono : Submodule.span ℂ (Set.range B.y) ≤ Submodule.span ℂ (Set.range B'.y) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.castSucc, by simp [B']⟩
  refine ⟨B', fun i => by simp [B'], fun i => by simp [B'], ?_⟩
  by_cases hv : v ∈ Submodule.span ℂ (Set.range B.y)
  · exact hspan_mono hv
  · have hv_eq : v = proj + ((‖w‖ : ℝ) : ℂ) • ynew := by
      have hw_eq : w = ((‖w‖ : ℝ) : ℂ) • ynew := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hw_norm, Complex.ofReal_one, one_smul]
      rw [← hv₁_eq hv, ← hw_eq]; simp [w]
    rw [hv_eq]
    exact Submodule.add_mem _ (hspan_mono hproj_mem)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, by simp [B']⟩))

/-- Extend a finite biorthogonal system by one step so that `ψ` lies in the span of the duals. -/
theorem BiorthSys.extend_dual {m : ℕ} (hinf : ¬ FiniteDimensional ℂ Y)
    (B : BiorthSys Y m) (ψ : StrongDual ℂ Y) :
    ∃ B' : BiorthSys Y (m + 1),
      (∀ i : Fin m, B'.y i.castSucc = B.y i) ∧
      (∀ i : Fin m, B'.f i.castSucc = B.f i) ∧
      ψ ∈ Submodule.span ℂ (Set.range B'.f) := by
  by_cases hψ : ψ ∈ Submodule.span ℂ (Set.range B.f)
  · obtain ⟨B', hy, hf, -⟩ := B.extend_vec hinf 0
    have hmono : Submodule.span ℂ (Set.range B.f) ≤ Submodule.span ℂ (Set.range B'.f) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.castSucc, hf i⟩
    exact ⟨B', hy, hf, hmono hψ⟩
  · let proj : StrongDual ℂ Y := ∑ i : Fin m, ψ (B.y i) • B.f i
    have hproj_mem : proj ∈ Submodule.span ℂ (Set.range B.f) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    let ψ' : StrongDual ℂ Y := ψ - proj
    have hψ'_not : ψ' ∉ Submodule.span ℂ (Set.range B.f) := by
      intro hmem
      have : ψ = ψ' + proj := by simp [ψ']
      rw [this] at hψ
      exact hψ (Submodule.add_mem _ hmem hproj_mem)
    have hψ'y : ∀ i : Fin m, ψ' (B.y i) = 0 := fun i => by
      simp only [ψ', proj, sub_apply, sum_apply, smul_apply, smul_eq_mul, B.biorth]
      simp
    obtain ⟨w, hfw, hψ'w⟩ : ∃ w : Y, (∀ i : Fin m, B.f i w = 0) ∧ ψ' w ≠ 0 := by
      by_contra h
      push Not at h
      exact hψ'_not (mem_span_of_forall_ker_le B.f ψ' h)
    have hw_ne : w ≠ 0 := fun h0 => hψ'w (by rw [h0, map_zero])
    have hw_norm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    let ynew : Y := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    have hynew_norm : ‖ynew‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 (norm_pos_iff.mpr hw_ne)), inv_mul_cancel₀ hw_norm]
    have hψ'ynew : ψ' ynew ≠ 0 := by
      simp only [ynew, map_smul, smul_eq_mul, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero,
        inv_eq_zero, hw_norm, false_or]
      exact hψ'w
    let fnew : StrongDual ℂ Y := (ψ' ynew)⁻¹ • ψ'
    have hfnew_one : fnew ynew = 1 := by
      simp [fnew, inv_mul_cancel₀ hψ'ynew]
    have hfnew_zero : ∀ j : Fin m, fnew (B.y j) = 0 := fun j => by
      simp [fnew, hψ'y j]
    let B' : BiorthSys Y (m + 1) :=
      { y := Fin.snoc B.y ynew
        f := Fin.snoc B.f fnew
        biorth := fun i j => by
          refine Fin.lastCases ?_ (fun i => ?_) i
          · refine Fin.lastCases ?_ (fun j => ?_) j
            · simp [hfnew_one]
            · simp [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j).symm, hfnew_zero j]
          · refine Fin.lastCases ?_ (fun j => ?_) j
            · simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last i, ynew, hfw i]
            · simp [Fin.snoc_castSucc, Fin.castSucc_inj, B.biorth i j]
        norm_y := fun i => Fin.lastCases (by simp [hynew_norm]) (fun i => by simp [B.norm_y i]) i }
    have hmono : Submodule.span ℂ (Set.range B.f) ≤ Submodule.span ℂ (Set.range B'.f) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.castSucc, by simp [B']⟩
    refine ⟨B', fun i => by simp [B'], fun i => by simp [B'], ?_⟩
    have hψ_eq : ψ = proj + ψ' ynew • fnew := by
      ext x
      simp only [fnew, add_apply, smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hψ'ynew, one_mul]
      simp [ψ']
    rw [hψ_eq]
    exact Submodule.add_mem _ (hmono hproj_mem)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.last m, by simp [B']⟩))

/-- A normalized Markushevich basis `(y_k, f_k)_{k ≥ 0}` of a complex normed space `Y`. -/
structure MarkushevichBasis (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℂ Y] where
  y : ℕ → Y
  f : ℕ → StrongDual ℂ Y
  biorth : ∀ i j, f i (y j) = if i = j then 1 else 0
  norm_y : ∀ i, ‖y i‖ = 1
  dense_span : Dense (Submodule.span ℂ (Set.range y) : Set Y)
  total : ∀ x : Y, (∀ i, f i x = 0) → x = 0

/-- **Markushevich's theorem (1943)**: every infinite-dimensional separable complex normed space
admits a normalized Markushevich basis. -/
theorem exists_markushevichBasis [TopologicalSpace.SeparableSpace Y]
    (hinf : ¬ FiniteDimensional ℂ Y) : Nonempty (MarkushevichBasis Y) := by
  have : Nontrivial Y := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hinf inferInstance
  obtain ⟨u, g, hu_dense, hg_sep⟩ := exists_dense_and_separating (Y := Y)
  let step : ∀ m, (B : BiorthSys Y m) →
      { B' : BiorthSys Y (m + 1) //
        (∀ i : Fin m, B'.y i.castSucc = B.y i) ∧
        (∀ i : Fin m, B'.f i.castSucc = B.f i) ∧
        (Even m → u (m / 2) ∈ Submodule.span ℂ (Set.range B'.y)) ∧
        (Odd m → g (m / 2) ∈ Submodule.span ℂ (Set.range B'.f)) } :=
    fun m B =>
      if hm : Even m then
        let h := B.extend_vec hinf (u (m / 2))
        ⟨Classical.choose h,
          (Classical.choose_spec h).1,
          (Classical.choose_spec h).2.1,
          fun _ => (Classical.choose_spec h).2.2,
          fun ho => absurd hm (Nat.not_even_iff_odd.2 ho)⟩
      else
        let h := B.extend_dual hinf (g (m / 2))
        ⟨Classical.choose h,
          (Classical.choose_spec h).1,
          (Classical.choose_spec h).2.1,
          fun he => absurd he hm,
          fun _ => (Classical.choose_spec h).2.2⟩
  let emptySys : BiorthSys Y 0 :=
    { y := Fin.elim0, f := Fin.elim0, biorth := fun i => i.elim0, norm_y := fun i => i.elim0 }
  let sys : ∀ m, BiorthSys Y m := fun m =>
    Nat.rec (motive := fun k => BiorthSys Y k) emptySys (fun k B => (step k B).1) m
  have hstep_y : ∀ m (i : Fin m), (sys (m + 1)).y i.castSucc = (sys m).y i := fun m i =>
    (step m (sys m)).2.1 i
  have hstep_f : ∀ m (i : Fin m), (sys (m + 1)).f i.castSucc = (sys m).f i := fun m i =>
    (step m (sys m)).2.2.1 i
  have hcoh_y : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (sys n).y (Fin.castLE hmn i) = (sys m).y i := by
    intro m n hmn i
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ k hmk ih =>
      have hcast : Fin.castLE (Nat.le_succ_of_le hmk) i = (Fin.castLE hmk i).castSucc := rfl
      rw [hcast, hstep_y, ih]
  have hcoh_f : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      (sys n).f (Fin.castLE hmn i) = (sys m).f i := by
    intro m n hmn i
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ k hmk ih =>
      have hcast : Fin.castLE (Nat.le_succ_of_le hmk) i = (Fin.castLE hmk i).castSucc := rfl
      rw [hcast, hstep_f, ih]
  let y : ℕ → Y := fun n => (sys (n + 1)).y (Fin.last n)
  let f : ℕ → StrongDual ℂ Y := fun n => (sys (n + 1)).f (Fin.last n)
  have hy_eq : ∀ {m : ℕ} (i : Fin m), (sys m).y i = y i := by
    intro m i
    have hi : (i : ℕ) + 1 ≤ m := i.isLt
    have h1 := hcoh_y hi (Fin.last (i : ℕ))
    have h2 : Fin.castLE hi (Fin.last (i : ℕ)) = i := Fin.ext rfl
    rw [h2] at h1
    exact h1
  have hf_eq : ∀ {m : ℕ} (i : Fin m), (sys m).f i = f i := by
    intro m i
    have hi : (i : ℕ) + 1 ≤ m := i.isLt
    have h1 := hcoh_f hi (Fin.last (i : ℕ))
    have h2 : Fin.castLE hi (Fin.last (i : ℕ)) = i := Fin.ext rfl
    rw [h2] at h1
    exact h1
  refine ⟨{
    y := y
    f := f
    biorth := fun i j => by
      let m := max i j + 1
      have hi : i < m := by omega
      have hj : j < m := by omega
      rw [← hy_eq ⟨j, hj⟩, ← hf_eq ⟨i, hi⟩, (sys m).biorth]
      simp [Fin.ext_iff]
    norm_y := fun i => (sys (i + 1)).norm_y (Fin.last i)
    dense_span := by
      refine hu_dense.mono ?_
      rintro _ ⟨k, rfl⟩
      have hev : Even (2 * k) := ⟨k, by omega⟩
      have hdiv : (2 * k) / 2 = k := by omega
      have hmem : u k ∈ Submodule.span ℂ (Set.range (sys (2 * k + 1)).y) := by
        simpa [hdiv] using (step (2 * k) (sys (2 * k))).2.2.2.1 hev
      have hsub : Submodule.span ℂ (Set.range (sys (2 * k + 1)).y) ≤
          Submodule.span ℂ (Set.range y) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [hy_eq i]
        exact Submodule.subset_span ⟨(i : ℕ), rfl⟩
      exact hsub hmem
    total := fun x hx => by
      refine hg_sep x fun k => ?_
      have hodd : Odd (2 * k + 1) := ⟨k, by omega⟩
      have hdiv : (2 * k + 1) / 2 = k := by omega
      have hmem : g k ∈ Submodule.span ℂ (Set.range (sys (2 * k + 2)).f) := by
        simpa [hdiv] using (step (2 * k + 1) (sys (2 * k + 1))).2.2.2.2 hodd
      have hsub : Submodule.span ℂ (Set.range (sys (2 * k + 2)).f) ≤
          Submodule.span ℂ (Set.range f) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rw [hf_eq i]
        exact Submodule.subset_span ⟨(i : ℕ), rfl⟩
      have hgk : g k ∈ Submodule.span ℂ (Set.range f) := hsub hmem
      have hle : Submodule.span ℂ (Set.range f) ≤
          LinearMap.ker (ContinuousLinearMap.apply ℂ ℂ x).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hx i
      exact hle hgk }⟩

/-! ### Sandwich weights, level-norm ratios `Λ_m`, and tightening factors `τ_m` -/

namespace MarkushevichBasis

variable (B : MarkushevichBasis Y)

theorem one_le_norm_f (k : ℕ) : 1 ≤ ‖B.f k‖ := by
  have h1 := (B.f k).le_opNorm (B.y k)
  rw [B.biorth k k, ite_eq_left rfl, norm_one, B.norm_y k, mul_one] at h1
  exact h1

theorem norm_f_pos (k : ℕ) : 0 < ‖B.f k‖ := lt_of_lt_of_le one_pos (B.one_le_norm_f k)

/-- Rapidly decaying positive weights `w k = 4^{-(k+1)} / ‖f_k‖`. -/
def w (k : ℕ) : ℝ := (1 / 4 : ℝ) ^ (k + 1) / ‖B.f k‖

theorem w_pos (k : ℕ) : 0 < B.w k := div_pos (by positivity) (B.norm_f_pos k)

theorem w_mul_norm_f (k : ℕ) : B.w k * ‖B.f k‖ = (1 / 4 : ℝ) ^ (k + 1) :=
  div_mul_cancel₀ _ (B.norm_f_pos k).ne'

/-- Pre-fixed level-norm ratio `Λ m = 1 + ∑_{k < m} w_k⁻¹`. -/
def Λ (m : ℕ) : ℝ := 1 + ∑ k ∈ Finset.range m, (B.w k)⁻¹

theorem Λ_zero : B.Λ 0 = 1 := by simp [Λ]

theorem one_le_Λ (m : ℕ) : 1 ≤ B.Λ m :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => inv_nonneg.2 (B.w_pos k).le)

theorem Λ_pos (m : ℕ) : 0 < B.Λ m := lt_of_lt_of_le one_pos (B.one_le_Λ m)

theorem Λ_mono {m n : ℕ} (h : m ≤ n) : B.Λ m ≤ B.Λ n :=
  add_le_add_right
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ =>
      inv_nonneg.2 (B.w_pos k).le) 1

/-- Pre-fixed tightening factor `τ m = 1 / (Λ (m + 1) + 2) ∈ (0, 1]`. -/
def τ (m : ℕ) : ℝ := 1 / (B.Λ (m + 1) + 2)

theorem τ_pos (m : ℕ) : 0 < B.τ m := div_pos one_pos (by linarith [B.one_le_Λ (m + 1)])

theorem τ_le_one (m : ℕ) : B.τ m ≤ 1 := by
  rw [τ, div_le_one (by linarith [B.one_le_Λ (m + 1)])]
  linarith [B.one_le_Λ (m + 1)]

theorem Λ_add_two_mul_τ (m : ℕ) : (B.Λ (m + 1) + 2) * B.τ m = 1 := by
  rw [τ, mul_one_div_cancel (by linarith [B.one_le_Λ (m + 1)])]

theorem Λ_mul_τ_le_one (m : ℕ) : B.Λ (m + 1) * B.τ m ≤ 1 := by
  have h := B.Λ_add_two_mul_τ m
  have hτ := B.τ_pos m
  nlinarith

end MarkushevichBasis

end Paper2
