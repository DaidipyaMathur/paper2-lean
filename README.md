# Universal Hypercyclicity on Separable Banach Spaces Containing Complemented $\ell^p$ or $c_0$

A Lean 4 (`v4.37.0-rc2`) and Mathlib formalization combining classical Banach-space structure theorems (Markushevich 1943, Sobczyk 1941 via Veech 1971, Bessaga–Pełczyński 1958, and complex James space) with the Basis-Free Sandwich Factorization theorem and geometric corollaries of **Paper 2** (*Universal Hypercyclicity on Separable Banach Spaces Containing Complemented $\ell^p$ or $c_0$*), built on the `SeqSpace` two-norm difference-coordinate tower of [`CoolRmal/transitive-operators`](https://github.com/CoolRmal/transitive-operators) (`PALOMAR-2026-12-07-000002`).

Read's constructions on $\ell^1$ (1988, 1997) and `PALOMAR-2026-12-07-000002` treat the base sequence spaces $\ell^p(\mathbb{N})$ ($1 \le p < \infty$) and $c_0(\mathbb{N})$ alone (zero complement); Theorem 1.1 extends the full `HasHypercyclicExponential` conclusion to $Z \times Y$ for an *arbitrary* separable complex Banach space complement $Y$ (with no Schauder basis, FDD, or approximation property assumed).

All **18 Comparator targets** in [`Paper2Challenge.lean`](Paper2Challenge.lean) are proved unconditionally in [`Paper2Solution.lean`](Paper2Solution.lean) using only the three standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Main formalized statements

| Lean target (`Paper2.*`) | Paper 2 result | Summary |
| --- | --- | --- |
| `main_seqLp_prod`, `main_c0_prod`, `main_complemented_seqLp`, `main_complemented_c0` | **Theorem 1.1** | For $Z \in \{\ell^p(\mathbb{N}) : 1 \le p < \infty\} \cup \{c_0(\mathbb{N})\}$ and *any* separable complex Banach space $Y$ (no basis, FDD, or AP assumed), $Z \times Y$—and any separable Banach space containing a complemented copy of $Z$—admits a transitive quasinilpotent $Q$ with $\sigma(e^{iQ}) = \{1\}$ and every nonzero orbit of $e^{iQ}$ dense. |
| `markushevich_basis` | **Lemma 2.3** | Self-contained proof of Markushevich's theorem (1943) on every infinite-dimensional separable complex normed space. |
| `sobczyk_theorem`, `corollary_sobczyk_embedding`, `corollary_sobczyk_subspace` | **Corollary 1.2** | Self-contained proof of Sobczyk's theorem (1941, Veech's 1971 cluster-point proof) and universal hypercyclicity whenever $c_0 \hookrightarrow X$ (no complementation hypothesis). |
| `bessaga_pelczynski_theorem`, `corollary_bessaga_pelczynski_embedding`, `corollary_bessaga_pelczynski_subspace` | **Corollary 1.3** | Self-contained proof of the Bessaga–Pełczyński theorem (1958, Theorem 4: $c_0 \hookrightarrow X^* \implies$ complemented $\ell^1 \hookrightarrow X$) and the resulting universal hypercyclicity sweep. |
| `corollary_james_space`, `corollary_james_space_universal` | **Corollary 1.4** | Existence and universal hypercyclicity of the concrete complex James space $J$ (and every isometric realization of it). |
| `corollary_lp_direct_sum`, `corollary_c0_direct_sum` | **Corollary 1.5** | Universal hypercyclicity on natural-number-indexed $\ell^p$-direct sums ($1 \le p < \infty$) and $c_0$-direct sums (`C0Sum`) of nontrivial separable complex Banach spaces (requiring a nontrivial summand at every $n \in \mathbb{N}$). |
| `corollary_closed_compl_seqLp`, `corollary_closed_compl_c0` | **Corollary 1.6(ii)** | Closed-complemented subspace / pathological-summand stability forms. |
| `proposition_sharp_sandwich_boundary` | **Proposition 6.1** | Sharpness of the complemented $\ell^p$/$c_0$ boundary for bounded linear sandwiches. |

## Repository layout

* [`Paper2Challenge.lean`](Paper2Challenge.lean): independent specification importing only Mathlib, with all 18 target statements and deliberate proof holes.
* [`Paper2Solution.lean`](Paper2Solution.lean): proof entry point (imports `Paper2.Main`, never `Paper2Challenge`).
* [`Paper2/Statement.lean`](Paper2/Statement.lean): verbatim copy of the definitions of `Paper2Challenge.lean`, kept in sync by [`scripts/sync-statement.py`](scripts/sync-statement.py).
* `Paper2/`:
  * [`TightenedSeqSpace.lean`](Paper2/TightenedSeqSpace.lean): pre-fixed tightening $\tau_m \in (0, 1]$ of the `SeqSpace` recursion.
  * [`Markushevich.lean`](Paper2/Markushevich.lean): Markushevich's theorem (1943) and sandwich weights.
  * [`Sandwich.lean`](Paper2/Sandwich.lean): basis-free sandwich $W_1 \to X \to W_2$, Lemma 3.1, and Proposition 3.4 (convergence and quasinilpotence via Jacobson's lemma).
  * [`MainTheorem.lean`](Paper2/MainTheorem.lean): Propositions 4.1–4.2 and Theorem 1.1.
  * [`Corollaries.lean`](Paper2/Corollaries.lean): Proposition 3.2 ($2 \times 2$ coupled-block factoring through $Y/K_m$), $\ell^p$- and $c_0$-direct sums, closed-complement forms, and Proposition 6.1.
  * [`James.lean`](Paper2/James.lean): completeness, separability, and complemented $\ell^2$ in `JamesSpace`.
  * [`SobczykBP.lean`](Paper2/SobczykBP.lean): Sobczyk's theorem (Veech 1971) and the Bessaga–Pełczyński theorem (1958).
  * [`Main.lean`](Paper2/Main.lean): assembly of all 18 Comparator targets.
* [`comparator.json`](comparator.json): Comparator configuration (standard axioms only).
* [`formalization.yaml`](formalization.yaml): Palomar metadata (v0.4 schema).

## Building and verifying

```bash
lake exe cache get
lake build Paper2 Paper2Challenge Paper2Solution
python3 scripts/check-lean-sources.py
python3 scripts/sync-statement.py --check
python3 scripts/check-proof-status.py --strict
```

To run the Comparator check locally (Linux with `bwrap` and all three kernels Lean, NanoDa, and `con-ron`):

```bash
./scripts/verify-comparator.sh
```

(Or `./scripts/verify-comparator.sh --preliminary` on hosts without `bwrap`.)

## Scope and limitations

* Every original theorem and structural proposition of Paper 2, plus Sobczyk's theorem, Bessaga–Pełczyński, Markushevich's theorem, and concrete complex James space $J$, is formally verified with zero `sorry`.
* Outside the formalization: Corollary 1.6(i) (James's reflexivity characterization of non-reflexive unconditional FDDs), concrete constructions of the named example spaces cited in the prose ($C(K)$, $C^*$-algebras, $A(\mathbb{D})$, $\mathcal{K}(H)$, $M$-embedded spaces, $X_{\mathrm{AH}}$, $E_{\mathrm{Enflo}}$, and rearrangement-invariant spaces in Remark 5.1), and the Section 6 prose remarks on Tsirelson's space $T$ and the Kalton–Peck space $Z_2$.
