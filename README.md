# The Neumann Pólya inequality on Lipschitz domains in sufficiently high dimensions

**Paper authors — Quanyu Tang and Zuoqin Wang**

Codex carried out the Lean 4 formalization based on the authors’ original
informal proof. It continued an earlier partial Lean development and used
Section 1 of the revised manuscript for the two statements below.

[Main proofs](HighDimensionalNeumannPolya/MainTheorems.lean) ·
[Independent statements](Challenge.lean) · [Solution](Solution.lean) ·
[Proof guide](PROOF_GUIDE.md) · [Axiom checks](verification/Audit.lean) ·
[Metadata](formalization.yaml)

## Results

Let $`\Omega\subset\mathbb{R}^d`$ be a bounded, nonempty, connected open set.
At every boundary point, in suitable rigid coordinates, the domain
locally coincides with the region above a Lipschitz graph. Write $`V=|\Omega|`$ for
its volume and $`\omega_d=|B(0,1)|`$ for the volume of the unit ball.

The Neumann Laplacian is associated with the quadratic form
$`\int_\Omega |\nabla u|^2`$ on $`H^1(\Omega)`$. We list its eigenvalues
**with multiplicity**, starting at index zero.

```math
0=\mu_0(\Omega) \lt \mu_1(\Omega) \le \mu_2(\Omega) \le \cdots
```

### Theorem 1.1 · Strict Neumann Pólya inequality

There is an integer $`d_{\ast}\ge 2`$ such that for every $`d\ge d_{\ast}`$,
every such domain and every integer $`j\ge 1`$,

```math
\mu_j(\Omega) \lt 4\pi^2 \left(\frac{j}{\omega_d V}\right)^{2/d}.
```

The same threshold works for all volumes, all Lipschitz chart constants
and all positive indices.

### Theorem 1.2 · Quantitative strict count

For $`E\gt 0`$, the counting function excludes every eigenvalue equal to $E$.

```math
N_N(E) = \#\{j \ge 0 : \mu_j(\Omega) \lt E\}.
```

The Weyl term is

```math
W(E)=\frac{\omega_d V}{(2\pi)^d}\,E^{d/2}.
```

Let $`\chi=\mathbf{1}_{\Omega}`$. At time $t=d/(8E)$, the fraction of
heat lost from the domain under the **whole-space** heat flow is

```math
\alpha_E = 1 - \frac{\langle \chi, e^{t\Delta}\chi\rangle_{L^2(\mathbb{R}^d)}}{V}.
```

For each $`0\lt c\lt 1`$ there is an integer $`d_0(c)\ge 2`$ such that for
every $`d\ge d_0(c)`$, every such domain and every $`E\gt 0`$,

```math
N_N(E) \ge (1+c\alpha_E)\,W(E) \gt W(E).
```

The heat loss satisfies $`0\lt\alpha_E\lt 1`$, with no uniform lower bound
assumed. All fractional powers and the heat time use real division,
including in odd dimensions.

To get Theorem 1.1, take $c=1/2$ and substitute the proposed upper bound
$`E_j`$ for $E$. Then $`W(E_j)=j`$ and $`N_N(E_j)\gt j`$. With zero-based indexing,
this places $`\mu_j`$ strictly below $`E_j`$, even for repeated eigenvalues.

## What is checked

| Revised manuscript | Comparator declaration in `Solution.lean` | Proof in the development |
| --- | --- | --- |
| Theorem 1.1, `sharp:indices` | `NeumannPolya.sharpIndices` | [`HighDimensionalNeumannPolya.sharpIndices`](HighDimensionalNeumannPolya/MainTheorems.lean) |
| Theorem 1.2, `sharp:goal` | `NeumannPolya.sharpGoal` | [`HighDimensionalNeumannPolya.sharpGoal`](HighDimensionalNeumannPolya/MainTheorems.lean) |
| Section 1, spectral conventions | `NeumannPolya.spectrum` | [Min–max equality](HighDimensionalNeumannPolya/LipschitzMinMax.lean), [multiplicity](HighDimensionalNeumannPolya/LipschitzMultiplicity.lean), [zero mode](HighDimensionalNeumannPolya/LipschitzGroundState.lean) |

The [Challenge](Challenge.lean) uses Mathlib alone. It defines the Sobolev
space as the graph of the weak gradient in complex $L^2$ and uses the
min–max formula on subspaces of dimension $j+1$. The companion spectrum
theorem proves that this graph consists exactly of weak-gradient pairs,
the min–max levels are finite, zero occurs once, the sequence is ordered
and tends to infinity, and every strict sublevel is finite. For every
$`s\ge0`$, the indices at $s$ label an orthonormal basis of the weak
eigenspace. Thus conversion of a level to a real number and use of a
finite cardinality in the count are justified. As an endpoint check,
`Bridge.count_at_first_positive` proves $`N_N(\mu_1)=1`$ even when
$`\mu_1`$ has multiplicity greater than one. The [operator construction](HighDimensionalNeumannPolya/ComplexNeumannOperator.lean)
distinguishes the operator domain from its form domain.

The heat expression in the Challenge uses Plancherel. Mathlib’s Fourier
phase is $`-2\pi i x\cdot\xi`$, so the multiplier is
$`\exp(-4\pi^2 t|\xi|^2)`$ at $t=d/(8E)$. The
[heat pairing](HighDimensionalNeumannPolya/HeatContent.lean) is proved
equal to the real part of the whole-space inner product.
`Bridge.alpha_inner`, `Bridge.alpha_bounds` and `Bridge.W_gamma` make
the heat pairing, strict bounds and equivalent Gamma-function expression
explicit for the definitions in the statement.

The two principal theorems are unconditional. The dimension thresholds
are existential. This result leaves the smaller dimensions open within
this development and makes no assertion about Dirichlet eigenvalues.
There is no requirement of convexity, simple connectivity, uniform chart
bounds or smooth boundary.

## Proof outline

1. The compact resolvent identifies the strict count with the positive
   index of the shifted form. Dilation reduces the energy to $p=d/2$.
   At that energy set $`B=W(p)\alpha_p`$. A counterexample in arbitrarily
   high dimensions gives a sequence with $`(N_N(p)-W(p))/B\lt c`$.
2. A quadratic trial identity, angular decomposition and spectral
   averaging control a smooth relative trace. The proof uses finite
   weighted quadrature, compares coupled rows against diagonal references
   and passes to the continuum with explicit threshold bounds.
3. A variance identity supplies a trace gain on the scale $B$. A spatial
   cutoff and an approximation of a commutator control the contribution
   of small eigenvalues. Retaining $B$ in the errors is essential when
   the heat loss tends to zero.
4. On the putative counterexample sequence, lower and upper estimates for
   the same truncated moment imply $`2\le 2c`$. This contradicts $`c\lt 1`$.
   The [proof guide](PROOF_GUIDE.md) links these steps to the Lean declarations
   and explains changes to the informal argument.

## Reproducing the checks

Use [elan](https://github.com/leanprover/elan) and Python 3.9 or newer.
The project pins Lean `v4.36.0` and [Mathlib at `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
From a fresh Git checkout, run

```sh
python3 scripts/check_repository.py
lake exe cache get
lake build
lake build Challenge
lake env lean -DautoImplicit=false verification/Audit.lean
python3 scripts/audit.py
```

The default target builds the full proof library and `Solution`. Only
`Challenge.lean` contains deliberate `sorry` placeholders, one for each
of the three statements. The warnings in that separate build are expected.
No proof imports `Challenge`. The [audit](verification/Audit.lean) prints
the dependencies of the main theorems and checks that the only axioms
they use are `propext`, `Classical.choice` and `Quot.sound`. The Python
driver repeats these checks with all proof modules imported in full.
This second pass includes private declarations and reports the total
number of project declarations checked.

On Linux with bubblewrap and user namespaces available, run

```sh
lake comparator --config comparator.json
```

[GitHub Actions](.github/workflows/ci.yml) checks this repository on pushes
to `main` and in pull requests. It checks the metadata with the pinned
[Palomar validators](https://github.com/PalomarRegistry/PalomarSubmission/tree/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92)
and adds the [pinned con-ron checker](https://github.com/PalomarRegistry/PalomarSubmission/blob/c18d9ea8e9c24a9e334bc0e6c0900b241162ea92/checker-revisions.json)
to a temporary Comparator configuration. Both kernels check the same
solution export. The workflow does not publish the development or
send anything to the registry. The [Palomar submission instructions](https://palomar-registry.org/how-to-submit)
require a public repository and an exact commit for a future submission.
This repository is a preparation copy. No registration or editorial decision
is claimed.

## Context and attribution

The classical [Pólya problem](https://doi.org/10.1112/plms/s3-11.1.419)
asks for a Weyl bound on individual eigenvalues. Relevant comparisons
include [Kröger’s universal Neumann bounds](https://doi.org/10.1016/0022-1236(92)90052-K)
and the [result for balls in dimensions three and higher](https://arxiv.org/abs/2607.29305v2).
Here the dimension is sufficiently large and the domain may vary freely
within the stated class. The additional gain in the count measures heat
lost by that particular domain at that particular energy.

The private revised manuscript is identified by its source digest in
[formalization.yaml](formalization.yaml). Its text is excluded. This is a
formalization of the authors’ results, with no independent priority or
novelty claim. Codex performed the statement checks and implementation.
No independent human review is claimed.

The earlier [planar comparison](https://github.com/QuanyuTang/planar-neumann-dirichlet-comparison-palomar/tree/097db4d249e46d6dfff0b1c552243265660282be)
and [planar Pólya](https://github.com/QuanyuTang/polya-neumann-simply-connected-formalization-Palomar-version-v2/tree/9cc94306a4d35e1cfaca22ae4cd6aab36198fb2a)
developments supply adapted geometric, Sobolev and spectral foundations.
See [NOTICE](NOTICE) for file-level credits and the earlier eigenvalue-product project.

The repository is distributed under the [Apache License 2.0](LICENSE).
