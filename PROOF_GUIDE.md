# Guide to the Lean proof

Start with [Challenge.lean](Challenge.lean) for the mathematical statements.
It imports only Mathlib. Read [Solution.lean](Solution.lean) for the
identification of its definitions with the spectral theory used in the
proof. The two proofs meet in [MainTheorems](HighDimensionalNeumannPolya/MainTheorems.lean).

The sections below follow the revised manuscript. Each link goes to the
module that proves or combines the relevant results. Some reductions have
hypotheses such as `SmallVarianceTail`. The last section explains exactly
where these hypotheses are discharged.

## Section 1 · Domain, form and spectrum

* [Lipschitz geometry](NeumannProduct/LipschitzGeometry.lean) uses a chart centred at the
  boundary point, an orthogonal map and the choice of a vertical axis.
  A local graph on the horizontal ball suffices. The open set is bundled
  with connectedness (including nonemptiness) and boundedness in
  [LipschitzDomain](HighDimensionalNeumannPolya/LipschitzDomain.lean).
  `NeumannPolya.Bridge.ball` shows that the class is inhabited in every
  positive dimension.
* The graph description of $H^1$ uses all weak gradients. The test
  functions defining the derivatives have compact support. The functions
  in the form domain need no boundary condition. The compactness proof
  uses [Rellich](NeumannProduct/Rellich.lean). The
  [operator](HighDimensionalNeumannPolya/ComplexNeumannOperator.lean)
  satisfies the weak form identity and is nonnegative and self-adjoint.
* [LipschitzSpectrum](HighDimensionalNeumannPolya/LipschitzSpectrum.lean)
  constructs the ordered sequence from the compact resolvent. If $`\rho_j`$
  is its $j$-th eigenvalue, $`\mu_j=\rho_j^{-1}-1`$.
  `N_eq_formIndex` identifies the strict count with the positive index
  of $`E\lVert u\rVert_2^2-\lVert \nabla u\rVert_2^2`$. The strict inequality is essential in
  `mu_lt_iff_lt_N`.
* [Multiplicity](HighDimensionalNeumannPolya/LipschitzMultiplicity.lean)
  gives a basis for each eigenspace indexed by the corresponding fibre of
  the sequence. [Ground state](HighDimensionalNeumannPolya/LipschitzGroundState.lean)
  proves that the kernel consists of constants and has dimension one.
  [Min–max](HighDimensionalNeumannPolya/LipschitzMinMax.lean) identifies the
  infimum over $(j+1)$-dimensional subspaces. These results justify the
  indexing in `NeumannPolya.spectrum`. In particular the conversion
  `ENNReal.toReal` is applied to finite levels, and the sets measured
  by `Set.ncard` in the strict count are finite.
* [Weyl](HighDimensionalNeumannPolya/Weyl.lean) proves
  $`\omega_d=\pi^{d/2}/\Gamma(1+d/2)`$ from the volume of the unit ball.
  [HeatContent](HighDimensionalNeumannPolya/HeatContent.lean) identifies
  the Fourier integral with the heat pairing of the indicator and proves
  both strict bounds on the loss. [HeatSemigroup](HighDimensionalNeumannPolya/HeatSemigroup.lean)
  verifies the free heat operators, including continuity in time.

## Normalization and the contradiction argument

[LipschitzDomain.scale and the uniform reduction](HighDimensionalNeumannPolya/SharpNormalization.lean)
apply the dilation $`s=\sqrt{E/p}`$, with $p=d/2$. The strict count, Weyl
term and heat loss at $p$ on $`s\Omega`$ equal their values at $E$ on
$`\Omega`$. The new domain still satisfies all geometric hypotheses.

For the rest of the proof write $`N=N_N(p)`$, $W=W(p)$ and
$`B=W\alpha_p`$. We have $`0\lt B\lt W`$. For a fixed $c$ the desired inequality
is equivalent to $`(N-W)/B\ge c`$. By
`sharpGoal_iff_no_counterexample_sequence`, failure produces a sequence
of domains in dimensions tending to infinity with **one fixed** $`0\lt c\lt 1`$
and excess $`(N-W)/B\lt c`$ at every term. Both the upper and lower estimates
below are relative to $B$. This permits domains for which $`\alpha_p`$
approaches zero.

## Sections 2–12 · Upper bound for the relative trace

The same test function must be used in the two estimates. For
$`0\lt q\le 1/16`$ and $`T\ge 1`$, use [the difference](HighDimensionalNeumannPolya/CappedMoment.lean)
$`f_{q,T}=f_q-f_T`$ of two [smooth truncated moments](HighDimensionalNeumannPolya/TruncatedMoment.lean).
Here $`f_q(0)=0`$ and the slope increases from $0$ to $1$ between $2q^2$
and $3q^2$. Write $`X(\xi)=(p-|2\pi\xi|^2)_+`$, $`K=\sqrt X`$ and let $P$
be multiplication by the domain indicator in position space, conjugated
to frequency space. The [operators](HighDimensionalNeumannPolya/SharpOperators.lean)
include $C=KPK$ and the unregularized trial numerator $Z$.
The quantity to control is

```math
R(f)=\operatorname{Re}\operatorname{Tr} f(Z)-V\int_{\mathbb R^d} f(X(\xi)^2)\,d\xi.
```

The target upper bound is $`R(f_{q,T})/B\le 2c+\eta`$ for every fixed
$`\eta\gt 0`$, eventually along the counterexample sequence.

1. [Radial transport and mixing](HighDimensionalNeumannPolya/SharpFrameMixing.lean)
   compare a Gaussian average with a smooth count for a translated trial.
   [Integration](HighDimensionalNeumannPolya/SharpFrameAverage.lean)
   uses one probability law for the entire time interval $`[q,2T]`$.
   The integral of the exponential weight against the moment measure is
   at most $2$. This is the source of the coefficient of $c$.
2. The finite comparison uses a [weighted quadrature](HighDimensionalNeumannPolya/FiniteQuadrature.lean)
   on compact frequency sets. Each positive-volume cell contributes a
   sample and a weight. [GridTrialComparison](HighDimensionalNeumannPolya/GridTrialComparison.lean)
   and [PrimaryGridComparison](HighDimensionalNeumannPolya/PrimaryGridComparison.lean)
   compare coupled and decoupled rows on the same finite grid. The latter
   separates a term controlled in trace norm from the term requiring an
   estimate for separated pairs.
3. For the spatial cutoff $U$, [TwoReferences](HighDimensionalNeumannPolya/TwoReferences.lean)
   splits the identity as $U+(1-U)$. For a row $D-W$ the two reference
   operators are $D-M$ and $D$. The errors reduce to $UD-DU$, $WU-UM$
   and $W(1-U)$. This arrangement avoids a further separation after the
   comparison. See [GridRowReferences](HighDimensionalNeumannPolya/GridRowReferences.lean).
4. The [Schur complement bound](HighDimensionalNeumannPolya/SchurRankBound.lean)
   and the [pair average](HighDimensionalNeumannPolya/FreePairAverage.lean)
   control the finite comparison across scales. The pair estimate permits
   dependence between the two free inverses.
   [FrameNetBound](HighDimensionalNeumannPolya/FrameNetBound.lean)
   supplies a majorant uniform in time and threshold.
5. [MeanFrameComparison](HighDimensionalNeumannPolya/MeanFrameComparison.lean)
   chooses the threshold interval after the translation scale is fixed.
   [smoothFrameComparison](HighDimensionalNeumannPolya/SmoothFrameComparison.lean)
   gives the simultaneous frame bound in sufficiently large dimension.
   [SharpIntegratedUpper](HighDimensionalNeumannPolya/SharpIntegratedUpper.lean)
   combines it with the regularization limit to give the required upper
   estimate for the original test.

## Section 13 · The small spectral tail

In a complete orthonormal eigenbasis of $C$, with eigenvalues $`a_i`$,
the [variance entries](HighDimensionalNeumannPolya/SharpVarianceEntries.lean)
are the real diagonal entries of $C(X-C)$. Each equals
$`a_i(\langle e_i,Xe_i\rangle-a_i)\ge0`$. The sum over $`a_i\le r`$
is denoted by $`\mathrm{tail}(r)`$, including a zero contribution from
the kernel. We need $`\mathrm{tail}(r)/B\to0`$ whenever $`r\downarrow0`$
and the dimensions tend to infinity along the sequence. Monotonicity
of the sequence of thresholds is unnecessary.

* [TailProfile](HighDimensionalNeumannPolya/TailProfile.lean) constructs
  a spatial density using the low spectral projection.
  [DiluteLevel](HighDimensionalNeumannPolya/DiluteLevel.lean) and
  [TailLevelSmall](HighDimensionalNeumannPolya/TailLevelSmall.lean)
  bound its superlevel sets on domains of excess at most one.
  [SurfaceMass](HighDimensionalNeumannPolya/SurfaceMass.lean) converts
  this into a small error for a spatial cutoff.
* [SurfaceBand](HighDimensionalNeumannPolya/SurfaceBand.lean) starts with
  a frequency truncation of the indicator. A smooth spatial cutoff $U$
  gives a commutator with $X$. For every $`\eta\gt 0`$,
  [approximateCommutator](HighDimensionalNeumannPolya/TailApproximation.lean)
  proves $UX-XU=S+R$, with
  $`\lVert SK\rVert_1\le L_\eta B`$, $`R^{\ast}=-R`$ and $`\lVert R\rVert_{\mathrm{HS}}^2\le\eta B`$.
* The approximation exploits the positive part in $X$. With signed
  energies $`x\gt 0`$, $`y\le0`$, [TailBins](HighDimensionalNeumannPolya/TailBins.lean)
  divides $-y$ into intervals $`[j\delta^2,(j+1)\delta^2)`$. On a retained
  interval the factor for the divided difference is
  $`x/(x+(j+1)\delta^2)`$. Only the exterior variable is discretized.
  [TailPrincipalRows](HighDimensionalNeumannPolya/TailPrincipalRows.lean)
  treats the symmetric regions of the kernel and bounds the remainder.
* In [TailDecomposition](HighDimensionalNeumannPolya/TailDecomposition.lean)
  the trace norm error carries a factor $`\sqrt r`$.
  [TailCriterion](HighDimensionalNeumannPolya/TailCriterion.lean) first
  fixes the Hilbert–Schmidt tolerance and then makes $r$ small enough
  for the resulting $`L_\eta`$. This order gives a uniform tail estimate
  for all large dimensions and all sufficiently small positive $r$.

## Sections 14–15 · Lower bound and conclusion

[SharpVarianceGain](HighDimensionalNeumannPolya/SharpVarianceGain.lean)
bounds the full variance from below by $`b_p B`$ where
$`b_p=2p^2/((p+1)(p+2))\to2`$. To retain this gain under truncation, the
proof compares diagonal entries in the eigenbasis of $C$.
[SharpMomentCompression](HighDimensionalNeumannPolya/SharpMomentCompression.lean)
uses a scalar Taylor bound, and [SharpTruncatedGain](HighDimensionalNeumannPolya/SharpTruncatedGain.lean)
sums the resulting inequalities. Removing the upper part of the test costs
at most a constant times $B/T$ by [SharpHighMoment](HighDimensionalNeumannPolya/SharpHighMoment.lean).
The combined [normalized lower bound](HighDimensionalNeumannPolya/SharpCappedGain.lean) is

```math
(1-16q)b_p-C_1\frac{\mathrm{tail}(\sqrt q)}B-\frac{C_2}T
\ \le\ \frac{R(f_{q,T})}{B}.
```

[SharpMomentLimit](HighDimensionalNeumannPolya/SharpMomentLimit.lean)
takes $`T_n=n+1`$ and $`q_n=1/(16T_n)`$. For each $n$ it selects a term
with index at least $n$ for which the **fixed-parameter** upper estimate
holds with error $`1/T_n`$. The selected dimensions still tend to infinity.
The tail estimate applies to this selection. Passing to the limit yields
$`2\le 2c`$, contradicting $`c\lt 1`$. This avoids any need for a uniform
dimension threshold as the two cutoffs vary.

[MainTheorems](HighDimensionalNeumannPolya/MainTheorems.lean) supplies
`approximateCommutator` to `smallTail_of_approximateCommutator` and then
feeds `smallVarianceTail` to `sharpGoal_of_smallVarianceTail`, which already
uses `smoothFrameComparison`. This gives Theorem 1.2.
[SharpStatements](HighDimensionalNeumannPolya/SharpStatements.lean)
specializes it to $c=1/2$ at the Weyl energy of index $j$. Since the
strict count there is greater than $j$, Theorem 1.1 follows with the
same dimension threshold for every domain and every $`j\ge1`$.
