module

public import Paper2.Statement
public import Paper2.TightenedSeqSpace
public import Paper2.Markushevich
public import Paper2.Sandwich
public import Paper2.MainTheorem
public import Paper2.Corollaries
public import Paper2.James
public import Paper2.SobczykBP
public import Paper2.Main

/-!
# Paper 2: Universal Hypercyclicity on Separable Banach Spaces Containing Complemented `ℓ^p` or `c₀`

Root module importing the complete Lean 4 formalization of Paper 2:

* `Paper2.Statement`: pure-Mathlib statement definitions synced verbatim from `Paper2Challenge.lean`.
* `Paper2.TightenedSeqSpace`: pre-fixed tightening `τ_m ∈ (0, 1]` of the `SeqSpace` power
  recursion from `TransitiveOperators`, exposing `T'ext`, `Zext`, and coordinate formulas.
* `Paper2.Markushevich`: self-contained proof of Markushevich's theorem (1943) for every
  infinite-dimensional separable complex normed space `Y`.
* `Paper2.Sandwich`: the basis-free sandwich `W₁ → X → W₂`, coordinate placement
  `idxY m = 2 d_m`, Lemma 3.1 (`Z`-range invariance), and Proposition 3.4 (convergence,
  intertwining, and quasinilpotence via Jacobson's lemma).
* `Paper2.MainTheorem`: Propositions 4.1–4.2 and **Theorem 1.1**
  (`hasHypercyclicExponential_seqLp_prod`, `hasHypercyclicExponential_c0_prod`, and their
  complemented-subspace forms).
* `Paper2.Corollaries`: pathological summand stability, closed-complemented subspaces,
  natural-number-indexed `ℓ^p`- and `c₀`-direct sums (Corollary 1.5), `ℓ²`-absorbing spaces, Proposition 3.2
  (`Y / K_m` factoring of the coupled blocks), and Proposition 6.1 (sharpness of the complemented
  `ℓ^p`/`c₀` boundary).
* `Paper2.James`: concrete complex James space `JamesSpace`, completeness, separability,
  bounded even/odd difference projection onto `ℓ²`, and Corollary 1.4
  (`hasHypercyclicExponential_jamesSpace`).
* `Paper2.SobczykBP`: self-contained proofs of Sobczyk's theorem (Veech 1971) and the
  Bessaga–Pełczyński theorem (1958), yielding Corollary 1.2 (`c₀ ↪ X`) and Corollary 1.3
  (`c₀ ↪ X*`).
* `Paper2.Main`: assembly of all 18 Comparator targets matching `Paper2Challenge.lean` verbatim.
-/
