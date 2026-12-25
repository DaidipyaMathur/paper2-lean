module

public import Paper2.MainTheorem

/-!
# Complex James Space `J` and Corollary 1.4

Constructs the concrete complex James space `JamesSpace` directly from its classical definition:
sequences `x ∈ C₀(ℕ, ℂ)` with finite James norm
```
‖x‖_J = sup { (∑_{i < n} |x(p(2i)) - x(p(2i+1))|²)^{1/2} : n ∈ ℕ, p : Fin (2n) → ℕ strictly increasing }.
```
We prove:
1. `NormedAddCommGroup JamesSpace`, `NormedSpace ℂ JamesSpace`, `CompleteSpace JamesSpace`,
   and `TopologicalSpace.SeparableSpace JamesSpace` (via convergence of the canonical truncations
   `truncJ N x → x`).
2. The even/odd difference projection `jamesEvenProj : JamesSpace →L[ℂ] JamesSpace`
   (`(P x)(2j + 1) = x(2j + 1) - x(2j)`, `(P x)(2j) = 0`) is a bounded idempotent with
   `range jamesEvenProj ≃L[ℂ] SeqLp 2` (`jamesEvenEquiv`), giving a self-contained proof of
   **Corollary 1.4**: `hasHypercyclicExponential_jamesSpace : HasHypercyclicExponential JamesSpace`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal

namespace Paper2

open TransitiveOperators

/-! ### The James variation seminorm -/

/-- Squared James variation of a sequence `x : ℕ → ℂ` along a `2n`-tuple `p : Fin (2 * n) → ℕ`. -/
def jamesSqSum (x : ℕ → ℂ) {n : ℕ} (p : Fin (2 * n) → ℕ) : ℝ :=
  ∑ i : Fin n, ‖x (p ⟨2 * i.1, by omega⟩) - x (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2

/-- James variation `(∑_{i < n} ‖x (p (2i)) - x (p (2i + 1))‖²)^{1/2}`. -/
def jamesVar (x : ℕ → ℂ) {n : ℕ} (p : Fin (2 * n) → ℕ) : ℝ :=
  Real.sqrt (jamesSqSum x p)

theorem jamesSqSum_nonneg (x : ℕ → ℂ) {n : ℕ} (p : Fin (2 * n) → ℕ) :
    0 ≤ jamesSqSum x p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem jamesVar_nonneg (x : ℕ → ℂ) {n : ℕ} (p : Fin (2 * n) → ℕ) :
    0 ≤ jamesVar x p :=
  Real.sqrt_nonneg _

theorem jamesVar_sq (x : ℕ → ℂ) {n : ℕ} (p : Fin (2 * n) → ℕ) :
    jamesVar x p ^ 2 = jamesSqSum x p :=
  Real.sq_sqrt (jamesSqSum_nonneg x p)

theorem jamesVar_zero {n : ℕ} (p : Fin (2 * n) → ℕ) : jamesVar (0 : ℕ → ℂ) p = 0 := by
  simp [jamesVar, jamesSqSum]

theorem jamesVar_neg (x : ℕ → ℂ) {n : ℕ} (p : Fin (2 * n) → ℕ) :
    jamesVar (-x) p = jamesVar x p := by
  unfold jamesVar jamesSqSum
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖-x (p ⟨2 * i.1, by omega⟩) - -x (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2 = _
  rw [show -x (p ⟨2 * i.1, by omega⟩) - -x (p ⟨2 * i.1 + 1, by omega⟩) =
      -(x (p ⟨2 * i.1, by omega⟩) - x (p ⟨2 * i.1 + 1, by omega⟩)) by ring, norm_neg]

theorem jamesVar_add_le (x y : ℕ → ℂ) {n : ℕ} (p : Fin (2 * n) → ℕ) :
    jamesVar (x + y) p ≤ jamesVar x p + jamesVar y p := by
  let u : FinLp 2 (Fin n) :=
    WithLp.toLp 2 fun i : Fin n => x (p ⟨2 * i.1, by omega⟩) - x (p ⟨2 * i.1 + 1, by omega⟩)
  let v : FinLp 2 (Fin n) :=
    WithLp.toLp 2 fun i : Fin n => y (p ⟨2 * i.1, by omega⟩) - y (p ⟨2 * i.1 + 1, by omega⟩)
  have hu : ‖u‖ = jamesVar x p := PiLp.norm_eq_of_L2 u
  have hv : ‖v‖ = jamesVar y p := PiLp.norm_eq_of_L2 v
  have huv : ‖u + v‖ = jamesVar (x + y) p := by
    rw [PiLp.norm_eq_of_L2]
    unfold jamesVar jamesSqSum
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖(x (p ⟨2 * i.1, _⟩) - x (p ⟨2 * i.1 + 1, _⟩)) +
        (y (p ⟨2 * i.1, _⟩) - y (p ⟨2 * i.1 + 1, _⟩))‖ ^ 2 =
      ‖(x (p ⟨2 * i.1, _⟩) + y (p ⟨2 * i.1, _⟩)) -
        (x (p ⟨2 * i.1 + 1, _⟩) + y (p ⟨2 * i.1 + 1, _⟩))‖ ^ 2
    congr 2; ring
  rw [← huv, ← hu, ← hv]
  exact norm_add_le u v

theorem jamesVar_smul (c : ℂ) (x : ℕ → ℂ) {n : ℕ} (p : Fin (2 * n) → ℕ) :
    jamesVar (c • x) p = ‖c‖ * jamesVar x p := by
  unfold jamesVar jamesSqSum
  have hsum : (∑ i : Fin n, ‖(c • x) (p ⟨2 * i.1, by omega⟩) -
      (c • x) (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2) =
      ‖c‖ ^ 2 * ∑ i : Fin n, ‖x (p ⟨2 * i.1, by omega⟩) -
        x (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖c * x (p ⟨2 * i.1, _⟩) - c * x (p ⟨2 * i.1 + 1, _⟩)‖ ^ 2 = _
    rw [← mul_sub, norm_mul, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

/-- The set of James variations of `x` over all strictly increasing finite partitions. -/
def jamesSet (x : ℕ → ℂ) : Set ℝ :=
  { r : ℝ | ∃ (n : ℕ) (p : Fin (2 * n) → ℕ), StrictMono p ∧ r = jamesVar x p }

theorem zero_mem_jamesSet (x : ℕ → ℂ) : (0 : ℝ) ∈ jamesSet x :=
  ⟨0, Fin.elim0, fun a => a.elim0, by simp [jamesVar, jamesSqSum]⟩

theorem jamesSet_nonempty (x : ℕ → ℂ) : (jamesSet x).Nonempty :=
  ⟨0, zero_mem_jamesSet x⟩

/-- A sequence `x ∈ C₀(ℕ, ℂ)` belongs to the James space if its partition variations are bounded. -/
def IsJames (x : C0) : Prop := BddAbove (jamesSet x)

/-- The James norm `‖x‖_J = sup (jamesSet x)`. -/
def jamesNorm (x : ℕ → ℂ) : ℝ := sSup (jamesSet x)

theorem jamesNorm_nonneg {x : ℕ → ℂ} (hx : BddAbove (jamesSet x)) : 0 ≤ jamesNorm x :=
  le_csSup hx (zero_mem_jamesSet x)

theorem jamesVar_le_jamesNorm {x : ℕ → ℂ} (hx : BddAbove (jamesSet x)) {n : ℕ}
    {p : Fin (2 * n) → ℕ} (hp : StrictMono p) :
    jamesVar x p ≤ jamesNorm x :=
  le_csSup hx ⟨n, p, hp, rfl⟩

theorem jamesSqSum_le_jamesNorm_sq {x : ℕ → ℂ} (hx : BddAbove (jamesSet x)) {n : ℕ}
    {p : Fin (2 * n) → ℕ} (hp : StrictMono p) :
    jamesSqSum x p ≤ jamesNorm x ^ 2 := by
  rw [← jamesVar_sq x p]
  exact pow_le_pow_left₀ (jamesVar_nonneg x p) (jamesVar_le_jamesNorm hx hp) 2

theorem jamesNorm_le_of_forall {x : ℕ → ℂ} {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (p : Fin (2 * n) → ℕ), StrictMono p → jamesVar x p ≤ C) :
    jamesNorm x ≤ C := by
  refine csSup_le (jamesSet_nonempty x) ?_
  rintro r ⟨n, p, hp, rfl⟩
  exact h n p hp

theorem bddAbove_jamesSet_of_forall {x : ℕ → ℂ} {C : ℝ}
    (h : ∀ (n : ℕ) (p : Fin (2 * n) → ℕ), StrictMono p → jamesVar x p ≤ C) :
    BddAbove (jamesSet x) :=
  ⟨C, by rintro r ⟨n, p, hp, rfl⟩; exact h n p hp⟩

theorem jamesNorm_zero : jamesNorm (0 : ℕ → ℂ) = 0 :=
  le_antisymm (jamesNorm_le_of_forall le_rfl fun _ p _ => by rw [jamesVar_zero])
    (jamesNorm_nonneg (bddAbove_jamesSet_of_forall (C := 0) fun _ p _ => by rw [jamesVar_zero]))

theorem jamesNorm_neg (x : ℕ → ℂ) : jamesNorm (-x) = jamesNorm x := by
  unfold jamesNorm jamesSet
  congr 1; ext r
  simp_rw [jamesVar_neg]

theorem isJames_zero : IsJames (0 : C0) :=
  bddAbove_jamesSet_of_forall (C := 0) fun _ p _ => by
    change jamesVar (0 : ℕ → ℂ) p ≤ 0; rw [jamesVar_zero]

theorem isJames_neg {x : C0} (hx : IsJames x) : IsJames (-x) :=
  bddAbove_jamesSet_of_forall (C := jamesNorm x) fun _ p hp => by
    change jamesVar (-(x : ℕ → ℂ)) p ≤ jamesNorm x
    rw [jamesVar_neg]; exact jamesVar_le_jamesNorm hx hp

theorem isJames_add {x y : C0} (hx : IsJames x) (hy : IsJames y) : IsJames (x + y) :=
  bddAbove_jamesSet_of_forall (C := jamesNorm x + jamesNorm y) fun _ p hp => by
    change jamesVar ((x : ℕ → ℂ) + (y : ℕ → ℂ)) p ≤ jamesNorm x + jamesNorm y
    exact (jamesVar_add_le x y p).trans
      (add_le_add (jamesVar_le_jamesNorm hx hp) (jamesVar_le_jamesNorm hy hp))

theorem isJames_sub {x y : C0} (hx : IsJames x) (hy : IsJames y) : IsJames (x - y) := by
  rw [sub_eq_add_neg]; exact isJames_add hx (isJames_neg hy)

theorem isJames_smul (c : ℂ) {x : C0} (hx : IsJames x) : IsJames (c • x) :=
  bddAbove_jamesSet_of_forall (C := ‖c‖ * jamesNorm x) fun _ p hp => by
    change jamesVar (c • (x : ℕ → ℂ)) p ≤ ‖c‖ * jamesNorm x
    rw [jamesVar_smul]
    exact mul_le_mul_of_nonneg_left (jamesVar_le_jamesNorm hx hp) (norm_nonneg c)

theorem jamesNorm_add_le {x y : ℕ → ℂ} (hx : BddAbove (jamesSet x)) (hy : BddAbove (jamesSet y)) :
    jamesNorm (x + y) ≤ jamesNorm x + jamesNorm y :=
  jamesNorm_le_of_forall (add_nonneg (jamesNorm_nonneg hx) (jamesNorm_nonneg hy)) fun _ p hp =>
    (jamesVar_add_le x y p).trans
      (add_le_add (jamesVar_le_jamesNorm hx hp) (jamesVar_le_jamesNorm hy hp))

theorem jamesNorm_smul (c : ℂ) {x : ℕ → ℂ} (hx : BddAbove (jamesSet x)) :
    jamesNorm (c • x) = ‖c‖ * jamesNorm x := by
  refine le_antisymm ?_ ?_
  · refine jamesNorm_le_of_forall (mul_nonneg (norm_nonneg c) (jamesNorm_nonneg hx)) fun _ p hp => ?_
    rw [jamesVar_smul]
    exact mul_le_mul_of_nonneg_left (jamesVar_le_jamesNorm hx hp) (norm_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc
    · simp [jamesNorm_zero]
    · have hcx : BddAbove (jamesSet (c • x)) :=
        bddAbove_jamesSet_of_forall (C := ‖c‖ * jamesNorm x) fun _ p hp => by
          rw [jamesVar_smul]
          exact mul_le_mul_of_nonneg_left (jamesVar_le_jamesNorm hx hp) (norm_nonneg c)
      have h1 : jamesNorm x ≤ ‖c⁻¹‖ * jamesNorm (c • x) := by
        refine jamesNorm_le_of_forall (mul_nonneg (norm_nonneg _) (jamesNorm_nonneg hcx))
          fun _ p hp => ?_
        have hx' : x = c⁻¹ • (c • x) := by ext k; simp [hc]
        conv_lhs => rw [hx']
        rw [jamesVar_smul]
        exact mul_le_mul_of_nonneg_left (jamesVar_le_jamesNorm hcx hp) (norm_nonneg _)
      have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
      rw [norm_inv] at h1
      calc ‖c‖ * jamesNorm x ≤ ‖c‖ * (‖c‖⁻¹ * jamesNorm (c • x)) :=
            mul_le_mul_of_nonneg_left h1 hc0.le
        _ = jamesNorm (c • x) := by rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]

/-- Pointwise dominance `‖x k‖ ≤ ‖x‖_J` for every `x ∈ C₀(ℕ, ℂ)` with finite James norm. -/
theorem norm_apply_le_jamesNorm {x : C0} (hx : IsJames x) (k : ℕ) :
    ‖x k‖ ≤ jamesNorm x := by
  have hdiff : ∀ m : ℕ, k < m → ‖x k - x m‖ ≤ jamesNorm x := fun m hkm => by
    let p : Fin (2 * 1) → ℕ := fun i => if i.1 = 0 then k else m
    have hp : StrictMono p := fun a b hab => by
      have ha : a.1 = 0 := by omega
      have hb : b.1 ≠ 0 := by omega
      show (if a.1 = 0 then k else m) < if b.1 = 0 then k else m
      rw [ite_eq_left ha, ite_eq_right hb]
      exact hkm
    have hvar : jamesVar x p = ‖x k - x m‖ := by
      unfold jamesVar jamesSqSum
      simp [p, Real.sqrt_sq (norm_nonneg _)]
    rw [← hvar]
    exact jamesVar_le_jamesNorm hx hp
  have htend0 : Tendsto (fun m : ℕ => x m) atTop (𝓝 0) :=
    tendsto_cocompact_nat_iff.1 (ZeroAtInftyContinuousMap.zero_at_infty' x)
  have htend : Tendsto (fun m : ℕ => ‖x k - x m‖) atTop (𝓝 ‖x k‖) := by
    have h1 : Tendsto (fun m : ℕ => x k - x m) atTop (𝓝 (x k - 0)) :=
      tendsto_const_nhds.sub htend0
    rw [sub_zero] at h1
    exact h1.norm
  exact le_of_tendsto htend (eventually_atTop.2 ⟨k + 1, fun m hm => hdiff m (by omega)⟩)

theorem norm_c0_le_jamesNorm {x : C0} (hx : IsJames x) : ‖x‖ ≤ jamesNorm x := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le (jamesNorm_nonneg hx)).2 fun k =>
    norm_apply_le_jamesNorm hx k

/-! ### The complex Banach space `JamesSpace` -/

/-- The complex James space `J = { x ∈ C₀(ℕ, ℂ) : ‖x‖_J < ∞ }`. -/
structure JamesSpace where
  toC0 : C0
  isJames : IsJames toC0

namespace JamesSpace

theorem ext {x y : JamesSpace} (h : x.toC0 = y.toC0) : x = y := by
  cases x; cases y; congr

theorem toC0_injective : Function.Injective JamesSpace.toC0 := fun _ _ h => ext h

instance : Zero JamesSpace := ⟨⟨0, isJames_zero⟩⟩
instance : Add JamesSpace := ⟨fun x y => ⟨x.toC0 + y.toC0, isJames_add x.isJames y.isJames⟩⟩
instance : Neg JamesSpace := ⟨fun x => ⟨-x.toC0, isJames_neg x.isJames⟩⟩
instance : Sub JamesSpace := ⟨fun x y => ⟨x.toC0 - y.toC0, isJames_sub x.isJames y.isJames⟩⟩
instance : SMul ℕ JamesSpace := ⟨fun n x => ⟨n • x.toC0, by
  have : n • x.toC0 = ((n : ℂ) • x.toC0) := ZeroAtInftyContinuousMap.ext fun k => by
    change n • x.toC0 k = (n : ℂ) • x.toC0 k; simp
  rw [this]; exact isJames_smul _ x.isJames⟩⟩
instance : SMul ℤ JamesSpace := ⟨fun n x => ⟨n • x.toC0, by
  have : n • x.toC0 = ((n : ℂ) • x.toC0) := ZeroAtInftyContinuousMap.ext fun k => by
    change n • x.toC0 k = (n : ℂ) • x.toC0 k; simp
  rw [this]; exact isJames_smul _ x.isJames⟩⟩
instance : SMul ℂ JamesSpace := ⟨fun c x => ⟨c • x.toC0, isJames_smul c x.isJames⟩⟩

@[simp] theorem toC0_zero : (0 : JamesSpace).toC0 = 0 := rfl
@[simp] theorem toC0_add (x y : JamesSpace) : (x + y).toC0 = x.toC0 + y.toC0 := rfl
@[simp] theorem toC0_neg (x : JamesSpace) : (-x).toC0 = -x.toC0 := rfl
@[simp] theorem toC0_sub (x y : JamesSpace) : (x - y).toC0 = x.toC0 - y.toC0 := rfl
@[simp] theorem toC0_smul (c : ℂ) (x : JamesSpace) : (c • x).toC0 = c • x.toC0 := rfl

instance : AddCommGroup JamesSpace :=
  toC0_injective.addCommGroup toC0 toC0_zero toC0_add toC0_neg toC0_sub
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Additive homomorphism `JamesSpace →+ C0`. -/
def toC0AddHom : JamesSpace →+ C0 where
  toFun := toC0
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℂ JamesSpace :=
  Function.Injective.module (R := ℂ) toC0AddHom toC0_injective toC0_smul

/-- The James norm as an `AddGroupNorm` on `JamesSpace`. -/
def jamesAddGroupNorm : AddGroupNorm JamesSpace where
  toFun x := jamesNorm x.toC0
  map_zero' := jamesNorm_zero
  add_le' x y := jamesNorm_add_le x.isJames y.isJames
  neg' x := jamesNorm_neg x.toC0
  eq_zero_of_map_eq_zero' x hx := by
    apply ext
    have hle : ‖x.toC0‖ ≤ 0 := by simpa [hx] using norm_c0_le_jamesNorm x.isJames
    exact norm_le_zero_iff.1 hle

instance : NormedAddCommGroup JamesSpace := jamesAddGroupNorm.toNormedAddCommGroup

theorem norm_def (x : JamesSpace) : ‖x‖ = jamesNorm x.toC0 := rfl

instance : NormedSpace ℂ JamesSpace where
  norm_smul_le c x := by
    rw [norm_def, toC0_smul]
    change jamesNorm (c • (x.toC0 : ℕ → ℂ)) ≤ ‖c‖ * ‖x‖
    rw [jamesNorm_smul c x.isJames]; rfl

theorem norm_toC0_le (x : JamesSpace) : ‖x.toC0‖ ≤ ‖x‖ :=
  norm_c0_le_jamesNorm x.isJames

theorem norm_apply_le (x : JamesSpace) (k : ℕ) : ‖x.toC0 k‖ ≤ ‖x‖ :=
  norm_apply_le_jamesNorm x.isJames k

theorem jamesVar_le_norm (x : JamesSpace) {n : ℕ} {p : Fin (2 * n) → ℕ} (hp : StrictMono p) :
    jamesVar x.toC0 p ≤ ‖x‖ :=
  jamesVar_le_jamesNorm x.isJames hp

theorem jamesSqSum_le_norm_sq (x : JamesSpace) {n : ℕ} {p : Fin (2 * n) → ℕ} (hp : StrictMono p) :
    jamesSqSum x.toC0 p ≤ ‖x‖ ^ 2 :=
  jamesSqSum_le_jamesNorm_sq x.isJames hp

theorem norm_le_of_forall {x : JamesSpace} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (p : Fin (2 * n) → ℕ), StrictMono p → jamesVar x.toC0 p ≤ C) :
    ‖x‖ ≤ C :=
  jamesNorm_le_of_forall hC h

/-- Completeness of the complex James space `J`. -/
instance : CompleteSpace JamesSpace := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have huC0 : CauchySeq fun m => (u m).toC0 := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [dist_eq_norm, ← toC0_sub]
    exact (norm_toC0_le (u m - u k)).trans_lt (by simpa [dist_eq_norm] using hN m hm k hk)
  obtain ⟨x₀, hx₀_tend⟩ := cauchySeq_tendsto_of_complete huC0
  have hpt : ∀ k : ℕ, Tendsto (fun m => (u m).toC0 k) atTop (𝓝 (x₀ k)) := fun k => by
    have hcont : Continuous fun f : C0 => f k := by
      have hlip : LipschitzWith 1 (fun f : C0 => f k) := LipschitzWith.of_dist_le_mul fun f g => by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
          ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm (f - g).toBCF k
      exact hlip.continuous
    exact (hcont.tendsto x₀).comp hx₀_tend
  have hvar_tend : ∀ (m : ℕ) (n : ℕ) (p : Fin (2 * n) → ℕ),
      Tendsto (fun k => jamesVar ((u m).toC0 - (u k).toC0) p) atTop
        (𝓝 (jamesVar ((u m).toC0 - x₀) p)) := fun m n p => by
    unfold jamesVar jamesSqSum
    refine Real.continuous_sqrt.continuousAt.tendsto.comp ?_
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 : Tendsto (fun k => (u m).toC0 (p ⟨2 * i.1, by omega⟩) -
        (u k).toC0 (p ⟨2 * i.1, by omega⟩)) atTop
        (𝓝 ((u m).toC0 (p ⟨2 * i.1, by omega⟩) - x₀ (p ⟨2 * i.1, by omega⟩))) :=
      tendsto_const_nhds.sub (hpt _)
    have h2 : Tendsto (fun k => (u m).toC0 (p ⟨2 * i.1 + 1, by omega⟩) -
        (u k).toC0 (p ⟨2 * i.1 + 1, by omega⟩)) atTop
        (𝓝 ((u m).toC0 (p ⟨2 * i.1 + 1, by omega⟩) - x₀ (p ⟨2 * i.1 + 1, by omega⟩))) :=
      tendsto_const_nhds.sub (hpt _)
    exact ((h1.sub h2).norm).pow 2
  have htail_bound : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ (n : ℕ) (p : Fin (2 * n) → ℕ),
      StrictMono p → jamesVar ((u m).toC0 - x₀) p ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n p hp => ?_⟩
    refine le_of_tendsto (hvar_tend m n p) (eventually_atTop.2 ⟨N, fun k hk => ?_⟩)
    have hmk : ‖u m - u k‖ < ε := by simpa [dist_eq_norm] using hN m hm k hk
    have hvar : jamesVar ((u m).toC0 - (u k).toC0) p ≤ ‖u m - u k‖ :=
      jamesVar_le_norm (u m - u k) hp
    exact hvar.trans hmk.le
  obtain ⟨N₀, hN₀⟩ := htail_bound 1 zero_lt_one
  have hx₀_james : IsJames x₀ :=
    bddAbove_jamesSet_of_forall (C := ‖u N₀‖ + 1) fun n p hp => by
      have hdecomp : (x₀ : ℕ → ℂ) =
          ((u N₀).toC0 : ℕ → ℂ) + -(((u N₀).toC0 : ℕ → ℂ) - (x₀ : ℕ → ℂ)) := by
        ext k; change x₀ k = (u N₀).toC0 k + -((u N₀).toC0 k - x₀ k); ring
      rw [hdecomp]
      calc jamesVar (((u N₀).toC0 : ℕ → ℂ) + -(((u N₀).toC0 : ℕ → ℂ) - (x₀ : ℕ → ℂ))) p
          ≤ jamesVar (u N₀).toC0 p + jamesVar (-(((u N₀).toC0 : ℕ → ℂ) - (x₀ : ℕ → ℂ))) p :=
            jamesVar_add_le _ _ p
        _ = jamesVar (u N₀).toC0 p + jamesVar (((u N₀).toC0 : ℕ → ℂ) - (x₀ : ℕ → ℂ)) p := by
            rw [jamesVar_neg]
        _ ≤ ‖u N₀‖ + 1 := add_le_add (jamesVar_le_norm (u N₀) hp) (hN₀ N₀ le_rfl n p hp)
  refine ⟨⟨x₀, hx₀_james⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := htail_bound (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_of_forall (half_pos hε).le fun n p hp => ?_) (half_lt_self hε)
  exact hN m hm n p hp

/-! ### Canonical basis, truncations, and separability of `JamesSpace` -/

/-- The `k`-th standard unit vector in `C₀(ℕ, ℂ)`. -/
def c0Basis (k : ℕ) : C0 :=
  ⟨⟨fun j => if j = k then (1 : ℂ) else 0, continuous_of_discreteTopology⟩,
    tendsto_cocompact_nat_iff.2 <| tendsto_const_nhds.congr'
      (eventually_atTop.2 ⟨k + 1, fun j hj => (ite_eq_right (by omega)).symm⟩)⟩

theorem jamesVar_c0Basis_le_one (k : ℕ) {n : ℕ} {p : Fin (2 * n) → ℕ} (hp : StrictMono p) :
    jamesVar (c0Basis k) p ≤ 1 := by
  unfold jamesVar jamesSqSum
  rw [← Real.sqrt_one]
  refine Real.sqrt_le_sqrt ?_
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
    p ⟨2 * i.1, by omega⟩ = k ∨ p ⟨2 * i.1 + 1, by omega⟩ = k
  have hScard : S.card ≤ 1 := by
    refine Finset.card_le_one.2 fun i₁ hi₁ i₂ hi₂ => ?_
    rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
    · exfalso
      have h1 := (Finset.mem_filter.1 hi₁).2
      have h2 := (Finset.mem_filter.1 hi₂).2
      have hp1 : p ⟨2 * i₁.1, by omega⟩ < p ⟨2 * i₁.1 + 1, by omega⟩ :=
        hp (by show (2 * i₁.1 : ℕ) < 2 * i₁.1 + 1; omega)
      have hp2 : p ⟨2 * i₁.1 + 1, by omega⟩ < p ⟨2 * i₂.1, by omega⟩ :=
        hp (by show (2 * i₁.1 + 1 : ℕ) < 2 * i₂.1; omega)
      have hp3 : p ⟨2 * i₂.1, by omega⟩ < p ⟨2 * i₂.1 + 1, by omega⟩ :=
        hp (by show (2 * i₂.1 : ℕ) < 2 * i₂.1 + 1; omega)
      omega
    · exact heq
    · exfalso
      have h1 := (Finset.mem_filter.1 hi₁).2
      have h2 := (Finset.mem_filter.1 hi₂).2
      have hp1 : p ⟨2 * i₂.1, by omega⟩ < p ⟨2 * i₂.1 + 1, by omega⟩ :=
        hp (by show (2 * i₂.1 : ℕ) < 2 * i₂.1 + 1; omega)
      have hp2 : p ⟨2 * i₂.1 + 1, by omega⟩ < p ⟨2 * i₁.1, by omega⟩ :=
        hp (by show (2 * i₂.1 + 1 : ℕ) < 2 * i₁.1; omega)
      have hp3 : p ⟨2 * i₁.1, by omega⟩ < p ⟨2 * i₁.1 + 1, by omega⟩ :=
        hp (by show (2 * i₁.1 : ℕ) < 2 * i₁.1 + 1; omega)
      omega
  have hsum_eq : (∑ i : Fin n, ‖c0Basis k (p ⟨2 * i.1, by omega⟩) -
      c0Basis k (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2) =
      ∑ i ∈ S, ‖c0Basis k (p ⟨2 * i.1, by omega⟩) -
        c0Basis k (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
    have hnot : ¬ (p ⟨2 * i.1, by omega⟩ = k ∨ p ⟨2 * i.1 + 1, by omega⟩ = k) := fun h =>
      hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    push Not at hnot
    change ‖(if p ⟨2 * i.1, _⟩ = k then (1 : ℂ) else 0) -
      (if p ⟨2 * i.1 + 1, _⟩ = k then (1 : ℂ) else 0)‖ ^ 2 = 0
    simp [hnot.1, hnot.2]
  rw [hsum_eq]
  calc ∑ i ∈ S, ‖c0Basis k (p ⟨2 * i.1, by omega⟩) -
          c0Basis k (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2
      ≤ ∑ _i ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hne : p ⟨2 * i.1, by omega⟩ ≠ p ⟨2 * i.1 + 1, by omega⟩ :=
          (hp (by show (2 * i.1 : ℕ) < 2 * i.1 + 1; omega)).ne
        change ‖(if p ⟨2 * i.1, _⟩ = k then (1 : ℂ) else 0) -
          (if p ⟨2 * i.1 + 1, _⟩ = k then (1 : ℂ) else 0)‖ ^ 2 ≤ 1
        split_ifs with h1 h2
        · exact absurd (h1.trans h2.symm) hne
        · norm_num
        · norm_num
        · norm_num
    _ = (S.card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hScard

theorem isJames_c0Basis (k : ℕ) : IsJames (c0Basis k) :=
  bddAbove_jamesSet_of_forall (C := 1) fun _ _ hp => jamesVar_c0Basis_le_one k hp

/-- The `k`-th canonical basis vector `e_k` in `JamesSpace`. -/
def basis (k : ℕ) : JamesSpace := ⟨c0Basis k, isJames_c0Basis k⟩

theorem norm_basis_le_one (k : ℕ) : ‖basis k‖ ≤ 1 :=
  norm_le_of_forall zero_le_one fun _ _ hp => jamesVar_c0Basis_le_one k hp

/-- Finite coordinate truncation `truncJ N x = ∑_{k < N} x(k) e_k` in `JamesSpace`. -/
def truncJ (N : ℕ) (x : JamesSpace) : JamesSpace :=
  ∑ k ∈ Finset.range N, x.toC0 k • basis k

theorem toC0_truncJ_apply (N : ℕ) (x : JamesSpace) (j : ℕ) :
    (truncJ N x).toC0 j = if j < N then x.toC0 j else 0 := by
  have hsum : (truncJ N x).toC0 = ∑ k ∈ Finset.range N, x.toC0 k • c0Basis k :=
    map_sum toC0AddHom (fun k => x.toC0 k • basis k) (Finset.range N)
  have heval : ∀ (m : ℕ), (∑ k ∈ Finset.range m, x.toC0 k • c0Basis k) j =
      ∑ k ∈ Finset.range m, (x.toC0 k • c0Basis k) j := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl
  rw [hsum, heval N]
  by_cases hj : j < N
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp [c0Basis]
    · intro k _ hkj; simp [c0Basis, hkj.symm]
    · intro hjn; exact absurd (Finset.mem_range.2 hj) hjn
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkn : k < N := Finset.mem_range.1 hk
    have hjk : j ≠ k := by omega
    simp [c0Basis, hjk]

theorem toC0_sub_truncJ_apply (N : ℕ) (x : JamesSpace) (j : ℕ) :
    (x - truncJ N x).toC0 j = if j < N then 0 else x.toC0 j := by
  change x.toC0 j - (truncJ N x).toC0 j = _
  rw [toC0_truncJ_apply]
  split_ifs <;> simp

/-- The finite coordinate truncations `truncJ N x` converge to `x` in the James norm. -/
theorem tendsto_truncJ (x : JamesSpace) : Tendsto (fun N => truncJ N x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases eq_or_ne x 0 with rfl | hx0
  · refine ⟨0, fun N _ => ?_⟩
    have ht0 : truncJ N 0 = 0 := by simp [truncJ]
    rw [ht0, dist_self]; exact hε
  have hxn_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  -- Choose a finite partition `q` whose squared variation is within `(ε / 2)²` of `‖x‖²`.
  let t : ℝ := Real.sqrt (max 0 (‖x‖ ^ 2 - (ε / 2) ^ 2))
  have ht_lt : t < ‖x‖ := by
    have h1 : max 0 (‖x‖ ^ 2 - (ε / 2) ^ 2) < ‖x‖ ^ 2 := by
      refine max_lt (sq_pos_of_pos hxn_pos) ?_
      have hε2 : 0 < (ε / 2) ^ 2 := by positivity
      linarith
    calc t = Real.sqrt (max 0 (‖x‖ ^ 2 - (ε / 2) ^ 2)) := rfl
      _ < Real.sqrt (‖x‖ ^ 2) := Real.sqrt_lt_sqrt (le_max_left _ _) h1
      _ = ‖x‖ := Real.sqrt_sq hxn_pos.le
  obtain ⟨r, ⟨m, q, hq, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup (jamesSet_nonempty x.toC0) ht_lt
  have hq_sq : ‖x‖ ^ 2 - (ε / 2) ^ 2 ≤ jamesSqSum x.toC0 q := by
    have h1 : t ^ 2 ≤ jamesVar x.toC0 q ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hr_gt.le 2
    rw [Real.sq_sqrt (le_max_left _ _), jamesVar_sq] at h1
    exact (le_max_right _ _).trans h1
  let M₀ : ℕ := Finset.univ.sup (fun j : Fin (2 * m) => q j + 1)
  have hq_lt : ∀ j : Fin (2 * m), q j < M₀ := fun j =>
    Nat.lt_of_succ_le (Finset.le_sup (f := fun j : Fin (2 * m) => q j + 1) (Finset.mem_univ j))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1
    (tendsto_cocompact_nat_iff.1 (ZeroAtInftyContinuousMap.zero_at_infty' x.toC0))
    (ε / 2) (half_pos hε)
  refine ⟨max N₀ M₀, fun N hN => ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hbound : ‖x - truncJ N x‖ ≤ Real.sqrt ((ε / 2) ^ 2 + (ε / 2) ^ 2) := by
    refine norm_le_of_forall (Real.sqrt_nonneg _) fun n p hp => ?_
    unfold jamesVar
    refine Real.sqrt_le_sqrt ?_
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => N ≤ p ⟨2 * i.1, by omega⟩
    let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n =>
      p ⟨2 * i.1, by omega⟩ < N ∧ N ≤ p ⟨2 * i.1 + 1, by omega⟩
    have hdisj : Disjoint S B := Finset.disjoint_filter.2 fun i _ hS hB => by omega
    have hsplit : jamesSqSum (x - truncJ N x).toC0 p =
        (∑ i ∈ S, ‖(x - truncJ N x).toC0 (p ⟨2 * i.1, by omega⟩) -
            (x - truncJ N x).toC0 (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2) +
        (∑ i ∈ B, ‖(x - truncJ N x).toC0 (p ⟨2 * i.1, by omega⟩) -
            (x - truncJ N x).toC0 (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2) := by
      rw [← Finset.sum_union hdisj]
      unfold jamesSqSum
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      have hp12 : p ⟨2 * i.1, by omega⟩ < p ⟨2 * i.1 + 1, by omega⟩ :=
        hp (by show (2 * i.1 : ℕ) < 2 * i.1 + 1; omega)
      have hlt2 : p ⟨2 * i.1 + 1, by omega⟩ < N := by
        by_contra hge
        push Not at hge
        by_cases hlt1 : p ⟨2 * i.1, by omega⟩ < N
        · exact hi (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt1, hge⟩))
        · exact hi (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ i, not_lt.1 hlt1⟩))
      have hlt1 : p ⟨2 * i.1, by omega⟩ < N := lt_trans hp12 hlt2
      rw [toC0_sub_truncJ_apply, toC0_sub_truncJ_apply, ite_eq_left hlt1, ite_eq_left hlt2]
      simp
    -- Bound on `B` (at most one boundary pair, each ≤ (ε/2)²)
    have hB_le : (∑ i ∈ B, ‖(x - truncJ N x).toC0 (p ⟨2 * i.1, by omega⟩) -
        (x - truncJ N x).toC0 (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2) ≤ (ε / 2) ^ 2 := by
      have hBcard : B.card ≤ 1 := Finset.card_le_one.2 fun i₁ hi₁ i₂ hi₂ => by
        rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
        · exfalso
          have h1 := (Finset.mem_filter.1 hi₁).2
          have h2 := (Finset.mem_filter.1 hi₂).2
          have hp2 : p ⟨2 * i₁.1 + 1, by omega⟩ < p ⟨2 * i₂.1, by omega⟩ :=
            hp (by show (2 * i₁.1 + 1 : ℕ) < 2 * i₂.1; omega)
          omega
        · exact heq
        · exfalso
          have h1 := (Finset.mem_filter.1 hi₁).2
          have h2 := (Finset.mem_filter.1 hi₂).2
          have hp2 : p ⟨2 * i₂.1 + 1, by omega⟩ < p ⟨2 * i₁.1, by omega⟩ :=
            hp (by show (2 * i₂.1 + 1 : ℕ) < 2 * i₁.1; omega)
          omega
      calc ∑ i ∈ B, ‖(x - truncJ N x).toC0 (p ⟨2 * i.1, by omega⟩) -
              (x - truncJ N x).toC0 (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2
          ≤ ∑ _i ∈ B, (ε / 2) ^ 2 := by
            refine Finset.sum_le_sum fun i hi => ?_
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hi).2
            rw [toC0_sub_truncJ_apply, toC0_sub_truncJ_apply, ite_eq_left h1,
              ite_eq_right (not_lt.2 h2), zero_sub, norm_neg]
            have hgeN0 : N₀ ≤ p ⟨2 * i.1 + 1, by omega⟩ := (le_max_left N₀ M₀).trans (hN.trans h2)
            have hltε : ‖x.toC0 (p ⟨2 * i.1 + 1, by omega⟩)‖ < ε / 2 := by
              simpa [dist_zero_right] using hN₀ _ hgeN0
            exact pow_le_pow_left₀ (norm_nonneg _) hltε.le 2
        _ = (B.card : ℝ) * (ε / 2) ^ 2 := by simp
        _ ≤ 1 * (ε / 2) ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact_mod_cast hBcard
        _ = (ε / 2) ^ 2 := one_mul _
    -- Bound on `S` (concatenate `q` with pairs in `S` to stay ≤ `‖x‖²`)
    have hS_le : (∑ i ∈ S, ‖(x - truncJ N x).toC0 (p ⟨2 * i.1, by omega⟩) -
        (x - truncJ N x).toC0 (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2) ≤ (ε / 2) ^ 2 := by
      let s := S.card
      let emb : Fin s ↪o Fin n := S.orderEmbOfFin rfl
      let r : Fin (2 * (m + s)) → ℕ := fun a =>
        if ha : a.1 < 2 * m then q ⟨a.1, ha⟩
        else
          let j : Fin s := ⟨(a.1 - 2 * m) / 2, by omega⟩
          p ⟨2 * (emb j).1 + (a.1 - 2 * m) % 2, by have := (emb j).2; omega⟩
      have hr_mono : StrictMono r := fun a b hab => by
        have hab' : a.1 < b.1 := hab
        by_cases ha : a.1 < 2 * m
        · by_cases hb : b.1 < 2 * m
          · simp only [r, dite_eq_left ha, dite_eq_left hb]
            exact hq (by show (a.1 : ℕ) < b.1; exact hab')
          · simp only [r, dite_eq_left ha, dite_eq_right hb]
            let j : Fin s := ⟨(b.1 - 2 * m) / 2, by omega⟩
            have hjS : emb j ∈ S := S.orderEmbOfFin_mem rfl j
            have hgeN : N ≤ p ⟨2 * (emb j).1, by have := (emb j).2; omega⟩ :=
              (Finset.mem_filter.1 hjS).2
            have hle : p ⟨2 * (emb j).1, by have := (emb j).2; omega⟩ ≤
                p ⟨2 * (emb j).1 + (b.1 - 2 * m) % 2, by have := (emb j).2; omega⟩ :=
              hp.monotone (by show 2 * (emb j).1 ≤ 2 * (emb j).1 + (b.1 - 2 * m) % 2; omega)
            have hqM : q ⟨a.1, ha⟩ < M₀ := hq_lt ⟨a.1, ha⟩
            have hMN : M₀ ≤ N := (le_max_right N₀ M₀).trans hN
            exact hqM.trans_le (hMN.trans (hgeN.trans hle))
        · have hb : ¬ b.1 < 2 * m := by omega
          simp only [r, dite_eq_right ha, dite_eq_right hb]
          let j₁ : Fin s := ⟨(a.1 - 2 * m) / 2, by omega⟩
          let j₂ : Fin s := ⟨(b.1 - 2 * m) / 2, by omega⟩
          apply hp
          change 2 * (emb j₁).1 + (a.1 - 2 * m) % 2 < 2 * (emb j₂).1 + (b.1 - 2 * m) % 2
          by_cases hjeq : (a.1 - 2 * m) / 2 = (b.1 - 2 * m) / 2
          · have hjj : j₁ = j₂ := Fin.ext hjeq
            rw [hjj]; omega
          · have hjlt : j₁ < j₂ := by show (a.1 - 2 * m) / 2 < (b.1 - 2 * m) / 2; omega
            have hel : (emb j₁).1 < (emb j₂).1 := emb.strictMono hjlt
            omega
      have hr_sq : jamesSqSum x.toC0 r = jamesSqSum x.toC0 q +
          ∑ i ∈ S, ‖(x - truncJ N x).toC0 (p ⟨2 * i.1, by omega⟩) -
            (x - truncJ N x).toC0 (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2 := by
        unfold jamesSqSum
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          have h1 : 2 * j.1 < 2 * m := by omega
          have h2 : 2 * j.1 + 1 < 2 * m := by omega
          simp only [r, Fin.val_castAdd, dite_eq_left h1, dite_eq_left h2]
        · have hbij : ∑ j : Fin s, ‖x.toC0 (r ⟨2 * (Fin.natAdd m j).1, by omega⟩) -
              x.toC0 (r ⟨2 * (Fin.natAdd m j).1 + 1, by omega⟩)‖ ^ 2 =
              ∑ j : Fin s, ‖x.toC0 (p ⟨2 * (emb j).1, by have := (emb j).2; omega⟩) -
                x.toC0 (p ⟨2 * (emb j).1 + 1, by have := (emb j).2; omega⟩)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have h1 : ¬ 2 * (m + j.1) < 2 * m := by omega
            have h2 : ¬ 2 * (m + j.1) + 1 < 2 * m := by omega
            have hd1 : (2 * (m + j.1) - 2 * m) / 2 = j.1 := by omega
            have hm1 : (2 * (m + j.1) - 2 * m) % 2 = 0 := by omega
            have hd2 : (2 * (m + j.1) + 1 - 2 * m) / 2 = j.1 := by omega
            have hm2 : (2 * (m + j.1) + 1 - 2 * m) % 2 = 1 := by omega
            simp only [r, Fin.val_natAdd, dite_eq_right h1, dite_eq_right h2, hd1, hm1, hd2, hm2,
              add_zero, Fin.eta]
          rw [hbij]
          refine Finset.sum_bij (fun (j : Fin s) _ => emb j)
            (fun j _ => S.orderEmbOfFin_mem rfl j)
            (fun _ _ _ _ h => emb.injective h)
            (fun i hi => ?_)
            (fun j _ => ?_)
          · have hmem : i ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hi
            obtain ⟨j, rfl⟩ := hmem
            exact ⟨j, Finset.mem_univ j, rfl⟩
          · have hge1 : N ≤ p ⟨2 * (emb j).1, by have := (emb j).2; omega⟩ :=
              (Finset.mem_filter.1 (S.orderEmbOfFin_mem rfl j)).2
            have hge2 : N ≤ p ⟨2 * (emb j).1 + 1, by have := (emb j).2; omega⟩ :=
              hge1.trans (hp.monotone (by show 2 * (emb j).1 ≤ 2 * (emb j).1 + 1; omega))
            rw [toC0_sub_truncJ_apply, toC0_sub_truncJ_apply,
              ite_eq_right (not_lt.2 hge1), ite_eq_right (not_lt.2 hge2)]
      have htot : jamesSqSum x.toC0 r ≤ ‖x‖ ^ 2 := jamesSqSum_le_norm_sq x hr_mono
      linarith
    rw [hsplit]
    exact add_le_add hS_le hB_le
  refine hbound.trans_lt ?_
  have hlt_sq : (ε / 2) ^ 2 + (ε / 2) ^ 2 < ε ^ 2 := by nlinarith
  calc Real.sqrt ((ε / 2) ^ 2 + (ε / 2) ^ 2) < Real.sqrt (ε ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) hlt_sq
    _ = ε := Real.sqrt_sq hε.le

/-- Separability of the complex James space `J`. -/
instance : TopologicalSpace.SeparableSpace JamesSpace := by
  let ratC (q : ℚ × ℚ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
  let f : List (ℚ × ℚ) → JamesSpace := fun l =>
    ∑ k ∈ Finset.range l.length, ratC (l.getD k (0, 0)) • basis k
  refine ⟨⟨Set.range f, Set.countable_range f, Metric.dense_iff.2 fun x ε hε => ?_⟩⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_truncJ x) (ε / 2) (half_pos hε)
  have htrunc : ‖truncJ N x - x‖ < ε / 2 := by simpa [dist_eq_norm] using hN N le_rfl
  have hδ : 0 < ε / (2 * ((N : ℝ) + 1)) := by positivity
  have hδ4 : 0 < ε / (4 * ((N : ℝ) + 1)) := by positivity
  have happrox : ∀ k : ℕ, ∃ q : ℚ × ℚ, ‖ratC q - x.toC0 k‖ < ε / (2 * ((N : ℝ) + 1)) := fun k => by
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn
      (show (x.toC0 k).re - ε / (4 * ((N : ℝ) + 1)) < (x.toC0 k).re + ε / (4 * ((N : ℝ) + 1)) by
        linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn
      (show (x.toC0 k).im - ε / (4 * ((N : ℝ) + 1)) < (x.toC0 k).im + ε / (4 * ((N : ℝ) + 1)) by
        linarith)
    refine ⟨(a, b), ?_⟩
    have hre : |(a : ℝ) - (x.toC0 k).re| < ε / (4 * ((N : ℝ) + 1)) :=
      abs_lt.2 ⟨by linarith, by linarith⟩
    have him : |(b : ℝ) - (x.toC0 k).im| < ε / (4 * ((N : ℝ) + 1)) :=
      abs_lt.2 ⟨by linarith, by linarith⟩
    have hsplit : ratC (a, b) - x.toC0 k =
        (((a : ℝ) - (x.toC0 k).re : ℝ) : ℂ) + (((b : ℝ) - (x.toC0 k).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [ratC]
    rw [hsplit]
    calc ‖(((a : ℝ) - (x.toC0 k).re : ℝ) : ℂ) + (((b : ℝ) - (x.toC0 k).im : ℝ) : ℂ) * Complex.I‖
        ≤ ‖(((a : ℝ) - (x.toC0 k).re : ℝ) : ℂ)‖ +
          ‖(((b : ℝ) - (x.toC0 k).im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(a : ℝ) - (x.toC0 k).re| + |(b : ℝ) - (x.toC0 k).im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < ε / (4 * ((N : ℝ) + 1)) + ε / (4 * ((N : ℝ) + 1)) := add_lt_add hre him
      _ = ε / (2 * ((N : ℝ) + 1)) := by field_simp; ring
  choose q hq using happrox
  let l : List (ℚ × ℚ) := (List.range N).map q
  have hlen : l.length = N := by simp [l]
  have hfl : f l = ∑ k ∈ Finset.range N, ratC (q k) • basis k := by
    simp only [f, hlen]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < N := Finset.mem_range.1 hk
    simp [l, List.getD_eq_getElem?_getD, List.getElem?_range hk']
  refine ⟨f l, ?_, ⟨l, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : ‖f l - truncJ N x‖ < ε / 2 := by
    rw [hfl, truncJ, ← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.range N, (ratC (q k) • basis k - x.toC0 k • basis k)‖
        ≤ ∑ k ∈ Finset.range N, ‖ratC (q k) • basis k - x.toC0 k • basis k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, (ε / (2 * ((N : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sub_smul, norm_smul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (norm_basis_le_one k)).trans (hq k).le
      _ = (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
      _ < ((N : ℝ) + 1) * (ε / (2 * ((N : ℝ) + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε / 2 := by field_simp
  calc ‖f l - x‖ ≤ ‖f l - truncJ N x‖ + ‖truncJ N x - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff htrunc
    _ = ε := add_halves ε

/-! ### Complemented copy of `ℓ²` inside `JamesSpace` and Corollary 1.3 -/

theorem memℓp_evenDiff (x : JamesSpace) :
    Memℓp (fun j : ℕ => x.toC0 (2 * j + 1) - x.toC0 (2 * j)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen ?_
  have hsum : Summable fun j : ℕ => ‖x.toC0 (2 * j + 1) - x.toC0 (2 * j)‖ ^ 2 := by
    refine summable_of_sum_range_le (c := ‖x‖ ^ 2) (fun _ => sq_nonneg _) fun m => ?_
    let p : Fin (2 * m) → ℕ := fun t => t.1
    have hp : StrictMono p := fun a b hab => hab
    have heq : ∑ j ∈ Finset.range m, ‖x.toC0 (2 * j + 1) - x.toC0 (2 * j)‖ ^ 2 =
        jamesSqSum x.toC0 p := by
      unfold jamesSqSum
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖x.toC0 (2 * i.1 + 1) - x.toC0 (2 * i.1)‖ ^ 2 =
        ‖x.toC0 (2 * i.1) - x.toC0 (2 * i.1 + 1)‖ ^ 2
      rw [norm_sub_rev]
    rw [heq]
    exact jamesSqSum_le_norm_sq x hp
  simpa using hsum

/-- The contractive linear map `x ↦ (x(2j + 1) - x(2j))_{j ∈ ℕ}` from `JamesSpace` to `SeqLp 2`. -/
def evenDiff : JamesSpace →L[ℂ] SeqLp 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun j => x.toC0 (2 * j + 1) - x.toC0 (2 * j), memℓp_evenDiff x⟩
      map_add' := fun x y => lp.ext (funext fun j => by
        change (x.toC0 (2 * j + 1) + y.toC0 (2 * j + 1)) -
            (x.toC0 (2 * j) + y.toC0 (2 * j)) =
          (x.toC0 (2 * j + 1) - x.toC0 (2 * j)) + (y.toC0 (2 * j + 1) - y.toC0 (2 * j))
        ring)
      map_smul' := fun r x => lp.ext (funext fun j => by
        change r * x.toC0 (2 * j + 1) - r * x.toC0 (2 * j) =
          r * (x.toC0 (2 * j + 1) - x.toC0 (2 * j))
        ring) }
    1 fun x => by
      rw [one_mul]
      change ‖(⟨fun j => x.toC0 (2 * j + 1) - x.toC0 (2 * j), memℓp_evenDiff x⟩ : SeqLp 2)‖ ≤ ‖x‖
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow h2]
      have htsum : ∑' j : ℕ, ‖x.toC0 (2 * j + 1) - x.toC0 (2 * j)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x‖ ^ 2 := by
        have hsum : Summable fun j : ℕ => ‖x.toC0 (2 * j + 1) - x.toC0 (2 * j)‖ ^ 2 := by
          simpa using (memℓp_gen_iff h2).1 (memℓp_evenDiff x)
        have hle : ∀ m, ∑ j ∈ Finset.range m, ‖x.toC0 (2 * j + 1) - x.toC0 (2 * j)‖ ^ 2 ≤ ‖x‖ ^ 2 :=
          fun m => by
            let p : Fin (2 * m) → ℕ := fun t => t.1
            have hp : StrictMono p := fun a b hab => hab
            have heq : ∑ j ∈ Finset.range m, ‖x.toC0 (2 * j + 1) - x.toC0 (2 * j)‖ ^ 2 =
                jamesSqSum x.toC0 p := by
              unfold jamesSqSum
              rw [Finset.sum_range]
              refine Finset.sum_congr rfl fun i _ => ?_
              change ‖x.toC0 (2 * i.1 + 1) - x.toC0 (2 * i.1)‖ ^ 2 =
                ‖x.toC0 (2 * i.1) - x.toC0 (2 * i.1 + 1)‖ ^ 2
              rw [norm_sub_rev]
            rw [heq]
            exact jamesSqSum_le_norm_sq x hp
        simpa using hsum.tsum_le_of_sum_range_le hle
      have hpow : (∑' j : ℕ, ‖x.toC0 (2 * j + 1) - x.toC0 (2 * j)‖ ^ (2 : ℝ≥0∞).toReal) ^
          (1 / (2 : ℝ≥0∞).toReal) ≤ (‖x‖ ^ 2) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) htsum (by positivity)
      refine hpow.trans_eq ?_
      rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, ← Real.rpow_natCast ‖x‖ 2,
        ← Real.rpow_mul (norm_nonneg x)]
      norm_num

/-- Odd-coordinate embedding of `a ∈ SeqLp 2` into `C₀(ℕ, ℂ)`: `y(2j + 1) = a j`, `y(2j) = 0`. -/
def oddEmbC0 (a : SeqLp 2) : C0 :=
  ⟨⟨fun k => if k % 2 = 1 then (a : ℕ → ℂ) (k / 2) else 0, continuous_of_discreteTopology⟩, by
    rw [tendsto_cocompact_nat_iff, tendsto_zero_iff_norm_tendsto_zero]
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have ha_sq : Summable fun j : ℕ => ‖(a : ℕ → ℂ) j‖ ^ 2 := by
      simpa using (memℓp_gen_iff h2).1 a.2
    have ha0 : Tendsto (fun j : ℕ => ‖(a : ℕ → ℂ) j‖) atTop (𝓝 0) := by
      have hsq0 : Tendsto (fun j : ℕ => ‖(a : ℕ → ℂ) j‖ ^ 2) atTop (𝓝 0) := ha_sq.tendsto_atTop_zero
      have := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
      have hsq_eq : (fun j : ℕ => Real.sqrt (‖(a : ℕ → ℂ) j‖ ^ 2)) = fun j => ‖(a : ℕ → ℂ) j‖ :=
        funext fun j => Real.sqrt_sq (norm_nonneg _)
      rw [Real.sqrt_zero] at this
      exact hsq_eq ▸ this
    have hdiv : Tendsto (fun k : ℕ => k / 2) atTop atTop :=
      tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun k hk => by omega⟩
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) (ha0.comp hdiv)
    change ‖if k % 2 = 1 then (a : ℕ → ℂ) (k / 2) else 0‖ ≤ ‖(a : ℕ → ℂ) (k / 2)‖
    split_ifs <;> simp⟩

theorem jamesVar_oddEmbC0_le (a : SeqLp 2) {n : ℕ} {p : Fin (2 * n) → ℕ} (hp : StrictMono p) :
    jamesVar (oddEmbC0 a) p ≤ Real.sqrt 2 * ‖a‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have ha_sq : Summable fun j : ℕ => ‖(a : ℕ → ℂ) j‖ ^ 2 := by
    simpa using (memℓp_gen_iff h2).1 a.2
  have ha_norm_sq : ∑' j : ℕ, ‖(a : ℕ → ℂ) j‖ ^ 2 = ‖a‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum h2 a
    simpa using h.symm
  have hsq : jamesSqSum (oddEmbC0 a) p ≤ 2 * ‖a‖ ^ 2 := by
    have hstep1 : jamesSqSum (oddEmbC0 a) p ≤
        2 * ∑ t : Fin (2 * n), ‖oddEmbC0 a (p t)‖ ^ 2 := by
      have hpair : ∑ t : Fin (2 * n), ‖oddEmbC0 a (p t)‖ ^ 2 =
          ∑ i : Fin n, (‖oddEmbC0 a (p ⟨2 * i.1, by omega⟩)‖ ^ 2 +
            ‖oddEmbC0 a (p ⟨2 * i.1 + 1, by omega⟩)‖ ^ 2) := by
        rw [Finset.sum_add_distrib]
        let f : Fin (2 * n) → ℝ := fun t => ‖oddEmbC0 a (p t)‖ ^ 2
        let S₀ : Finset (Fin (2 * n)) := Finset.univ.filter fun t => t.1 % 2 = 0
        let S₁ : Finset (Fin (2 * n)) := Finset.univ.filter fun t => t.1 % 2 = 1
        have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.2 fun t _ h0 h1 => by omega
        have hunion : S₀ ∪ S₁ = Finset.univ := by
          ext t; simp [S₀, S₁]; omega
        change ∑ t ∈ Finset.univ, f t =
          (∑ i : Fin n, f ⟨2 * i.1, by omega⟩) + (∑ i : Fin n, f ⟨2 * i.1 + 1, by omega⟩)
        rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · refine (Finset.sum_bij (fun (i : Fin n) _ => (⟨2 * i.1, by omega⟩ : Fin (2 * n)))
            (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by show (2 * i.1) % 2 = 0; omega⟩)
            (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun t ht => ⟨⟨t.1 / 2, by have := t.2; omega⟩, Finset.mem_univ _,
              Fin.ext (by have := (Finset.mem_filter.1 ht).2; dsimp; omega)⟩)
            (fun _ _ => rfl)).symm
        · refine (Finset.sum_bij (fun (i : Fin n) _ => (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * n)))
            (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, by show (2 * i.1 + 1) % 2 = 1; omega⟩)
            (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            (fun t ht => ⟨⟨t.1 / 2, by have := t.2; omega⟩, Finset.mem_univ _,
              Fin.ext (by have := (Finset.mem_filter.1 ht).2; dsimp; omega)⟩)
            (fun _ _ => rfl)).symm
      rw [hpair, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : ‖oddEmbC0 a (p ⟨2 * i.1, by omega⟩) - oddEmbC0 a (p ⟨2 * i.1 + 1, by omega⟩)‖ ≤
          ‖oddEmbC0 a (p ⟨2 * i.1, by omega⟩)‖ + ‖oddEmbC0 a (p ⟨2 * i.1 + 1, by omega⟩)‖ :=
        norm_sub_le _ _
      nlinarith [norm_nonneg (oddEmbC0 a (p ⟨2 * i.1, by omega⟩) - oddEmbC0 a (p ⟨2 * i.1 + 1, by omega⟩)),
        norm_nonneg (oddEmbC0 a (p ⟨2 * i.1, by omega⟩)),
        norm_nonneg (oddEmbC0 a (p ⟨2 * i.1 + 1, by omega⟩)),
        sq_nonneg (‖oddEmbC0 a (p ⟨2 * i.1, by omega⟩)‖ - ‖oddEmbC0 a (p ⟨2 * i.1 + 1, by omega⟩)‖)]
    have hstep2 : ∑ t : Fin (2 * n), ‖oddEmbC0 a (p t)‖ ^ 2 ≤ ‖a‖ ^ 2 := by
      let Sodd : Finset (Fin (2 * n)) := Finset.univ.filter fun t => p t % 2 = 1
      have hfilt : ∑ t : Fin (2 * n), ‖oddEmbC0 a (p t)‖ ^ 2 =
          ∑ t ∈ Sodd, ‖(a : ℕ → ℂ) (p t / 2)‖ ^ 2 := by
        refine (Finset.sum_subset (Finset.filter_subset (fun t => p t % 2 = 1) _) fun t _ ht => ?_).symm.trans ?_
        · have hnot : p t % 2 ≠ 1 := fun h => ht (Finset.mem_filter.2 ⟨Finset.mem_univ t, h⟩)
          change ‖if p t % 2 = 1 then (a : ℕ → ℂ) (p t / 2) else 0‖ ^ 2 = 0
          rw [ite_eq_right hnot, norm_zero, zero_pow two_ne_zero]
        · refine Finset.sum_congr rfl fun t ht => ?_
          have hodd : p t % 2 = 1 := (Finset.mem_filter.1 ht).2
          change ‖if p t % 2 = 1 then (a : ℕ → ℂ) (p t / 2) else 0‖ ^ 2 = _
          rw [ite_eq_left hodd]
      rw [hfilt, ← ha_norm_sq]
      let img : Finset ℕ := Sodd.image (fun t => p t / 2)
      have hinj : Set.InjOn (fun t => p t / 2) (Sodd : Set (Fin (2 * n))) := fun t₁ ht₁ t₂ ht₂ h => by
        dsimp only at h
        have h1 : p t₁ % 2 = 1 := (Finset.mem_filter.1 ht₁).2
        have h2 : p t₂ % 2 = 1 := (Finset.mem_filter.1 ht₂).2
        exact hp.injective (by omega)
      calc ∑ t ∈ Sodd, ‖(a : ℕ → ℂ) (p t / 2)‖ ^ 2
          = ∑ k ∈ img, ‖(a : ℕ → ℂ) k‖ ^ 2 :=
            (Finset.sum_image (f := fun k => ‖(a : ℕ → ℂ) k‖ ^ 2) hinj).symm
        _ ≤ ∑' j : ℕ, ‖(a : ℕ → ℂ) j‖ ^ 2 :=
            ha_sq.sum_le_tsum img fun _ _ => sq_nonneg _
    linarith
  unfold jamesVar
  calc Real.sqrt (jamesSqSum (oddEmbC0 a) p) ≤ Real.sqrt (2 * ‖a‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * ‖a‖ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg a)]

/-- Bounded linear embedding `oddEmb : SeqLp 2 →L[ℂ] JamesSpace` onto the odd-coordinate subspace. -/
def oddEmb : SeqLp 2 →L[ℂ] JamesSpace :=
  LinearMap.mkContinuous
    { toFun := fun a => ⟨oddEmbC0 a,
        bddAbove_jamesSet_of_forall (C := Real.sqrt 2 * ‖a‖) fun _ _ hp => jamesVar_oddEmbC0_le a hp⟩
      map_add' := fun a b => ext (ZeroAtInftyContinuousMap.ext fun k => by
        change (if k % 2 = 1 then ((a + b : SeqLp 2) : ℕ → ℂ) (k / 2) else 0) =
          (if k % 2 = 1 then (a : ℕ → ℂ) (k / 2) else 0) +
          (if k % 2 = 1 then (b : ℕ → ℂ) (k / 2) else 0)
        split_ifs <;> simp)
      map_smul' := fun r a => ext (ZeroAtInftyContinuousMap.ext fun k => by
        change (if k % 2 = 1 then ((r • a : SeqLp 2) : ℕ → ℂ) (k / 2) else 0) =
          r • (if k % 2 = 1 then (a : ℕ → ℂ) (k / 2) else 0)
        split_ifs <;> simp) }
    (Real.sqrt 2) fun a => by
      change ‖(⟨oddEmbC0 a, _⟩ : JamesSpace)‖ ≤ Real.sqrt 2 * ‖a‖
      exact norm_le_of_forall (by positivity) fun _ _ hp => jamesVar_oddEmbC0_le a hp

theorem evenDiff_oddEmb (a : SeqLp 2) : evenDiff (oddEmb a) = a := by
  refine lp.ext (funext fun j => ?_)
  change (if (2 * j + 1) % 2 = 1 then (a : ℕ → ℂ) ((2 * j + 1) / 2) else 0) -
      (if (2 * j) % 2 = 1 then (a : ℕ → ℂ) ((2 * j) / 2) else 0) = (a : ℕ → ℂ) j
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j) % 2 ≠ 1 := by omega
  have h3 : (2 * j + 1) / 2 = j := by omega
  rw [ite_eq_left h1, ite_eq_right h2, h3, sub_zero]

/-- Bounded projection `P(x)(2j + 1) = x(2j + 1) - x(2j)`, `P(x)(2j) = 0` onto `ℓ² ⊂ J`. -/
def jamesEvenProj : JamesSpace →L[ℂ] JamesSpace := oddEmb.comp evenDiff

theorem jamesEvenProj_idempotent : jamesEvenProj.comp jamesEvenProj = jamesEvenProj := by
  ext x
  change oddEmb (evenDiff (oddEmb (evenDiff x))) = oddEmb (evenDiff x)
  rw [evenDiff_oddEmb]

/-- Continuous linear isomorphism between `range jamesEvenProj` and `SeqLp 2`. -/
def jamesEvenEquiv : LinearMap.range (jamesEvenProj : JamesSpace →ₗ[ℂ] JamesSpace) ≃L[ℂ] SeqLp 2 :=
  let toL : LinearMap.range (jamesEvenProj : JamesSpace →ₗ[ℂ] JamesSpace) →L[ℂ] SeqLp 2 :=
    evenDiff.comp (LinearMap.range (jamesEvenProj : JamesSpace →ₗ[ℂ] JamesSpace)).subtypeL
  let invL : SeqLp 2 →L[ℂ] LinearMap.range (jamesEvenProj : JamesSpace →ₗ[ℂ] JamesSpace) :=
    oddEmb.codRestrict _ fun a => ⟨oddEmb a, by
      change oddEmb (evenDiff (oddEmb a)) = oddEmb a
      rw [evenDiff_oddEmb]⟩
  { toLinearEquiv :=
      { toFun := toL
        invFun := invL
        map_add' := toL.map_add'
        map_smul' := toL.map_smul'
        left_inv := fun ⟨x, ⟨y, hy⟩⟩ => Subtype.ext (by
          change oddEmb (evenDiff x) = x
          rw [← hy]
          change oddEmb (evenDiff (oddEmb (evenDiff y))) = oddEmb (evenDiff y)
          rw [evenDiff_oddEmb])
        right_inv := fun a => evenDiff_oddEmb a }
    continuous_toFun := toL.continuous
    continuous_invFun := invL.continuous }

end JamesSpace

/-- **Corollary 1.3 (James's Space `J`)**: the complex James space `JamesSpace` admits a transitive
quasinilpotent operator `Q` whose exponential `exp (i Q)` is universally hypercyclic with
spectrum `{1}`. -/
theorem hasHypercyclicExponential_jamesSpace : HasHypercyclicExponential JamesSpace :=
  hasHypercyclicExponential_of_complemented_seqLp 2 (by norm_num)
    JamesSpace.jamesEvenProj JamesSpace.jamesEvenProj_idempotent JamesSpace.jamesEvenEquiv

end Paper2
