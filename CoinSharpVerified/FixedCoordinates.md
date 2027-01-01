# Fixed-coordinate critical kernels

The [MathOverflow question](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals) asks about the ratio for two coins with a single shared draw of biases and matching marginals. The [lower proof](FormalLower.md) remains unconditional in the finite model. The work below removes the analytic input hypothesis from the estimate for a single first-branch critical arc (§§4.4–4.5 of the [upper manuscript](SharpUpper.md)). The [complete upper proof](FormalUpper.md) also treats the intermediate strip. Each limitation mentioned here describes an intermediate result.

## The identity

Use $T=\tau\theta$ and the two arctangent roots $w_0,z_0$ in GraphPhase. Write $k=r/H$ and use the fixed axes $w=w_0+kX$, $z=z_0+kY/\tau$. The normalized symbol $Z$ is the original complex deletion symbol pulled back to these variables and divided by $k$, including its complex phase. The longitudinal bump is $h(\tau\theta)\alpha(\theta)$ and the transverse cutoff is $\psi_j$, a disk for $j=0$ and a difference of nested disks otherwise. Put $f=h\alpha\psi_j$ and $p=0$ or $4$ respectively. Let $e$ be the unit direction of the scaled graph acceleration, using $(1,0)$ in the identically flat case.

On the support where $f\ne0$, take
$$
 Q=\frac{f}{Z^p D_e Z},\qquad P=Z Q.
$$
The two primitives retain the same compact support. The product rule gives
$$
 Z^p D_e P - Z^{p+1} D_e Q = f.
$$
The second term has a minus sign. In [Primitive.resolve](Primitive.lean) both inverses are replaced by globally smooth functions equal to the inverse outside radius $10^{-5}$. For $p=0$ the symbol need not be invertible. At $f=0$ the derivative terms involving $D_e Q$ cancel identically. In [ProfilesFixed.original](ProfilesFixed.lean) the actual deletion symbol satisfies this equality on the entire angular window. Its hypotheses include $0<\tau\le1$, $0\le\lambda,\mu\le9/10$, $\mu\le\tau$, the two rate equations, $0<k$, and $96k/\tau^2\le1/23040$. The nonzero annular cutoff implies $X^2+Y^2>1/4$. The scaled symbol and its unit-direction derivative satisfy the required lower bounds there. This argument replaces the slice integral of the earlier manuscript.

## Uniformity and cancellation

[Parameters](Parameters.lean) uses the compact coordinates $\tau,\lambda,u=\mu/\tau,v=k/\tau^2,w=\lambda\tau^3/(\lambda\tau^3+\mu)$, extending $w=1$ when both rates vanish. [SymbolFamily](SymbolFamily.lean) uses the smooth sinc extension of $\sin(\tau\theta)/\tau$ and expands the rotated symbol exactly. [NormalFrame](NormalFrame.lean) and [SmoothFrame](SmoothFrame.lean) remove the common curvature scale and verify smoothness of the unit direction on this enlarged compact family. Its real angular window is $[1/2,6/5]$. The gate $h(T)$ is smooth, equals one before the sector overlap, and obeys $h(T)+h(\pi/2-T)=1$. [SectorGate](SectorGate.lean) verifies the full angular partition, including the seam. The longitudinal support $[21/40,23/20]$ lies strictly inside. The transverse support lies in $[-2,2]^2$.

The compactness arguments in [UniformBox](UniformBox.lean) and [UniformJet](UniformJet.lean) give simultaneous bounds for the first three longitudinal derivatives, eight transverse derivatives on either fixed axis, and the direction jets. The bounds are independent of the shell, including limiting parameters. [SmoothPartition](SmoothPartition.lean) verifies the disk and one-sided angular telescopes and their multiplicities. [FixedKernel](FixedKernel.lean) integrates a directional derivative by parts and obtains the exact multiplier $-i(\omega e_1+\eta e_2)$, with $\omega=(r/H)X$ and $\eta=(r/H)Y/\tau$ for dual displacements $X,Y$. The projection against the phase acceleration gives the extra cancellation.

[Concrete.uniform and Concrete.envelope](Concrete.lean) prove the absolute estimate for the actual integral with Jacobian $r^2/H^2$. For one constant $C>0$, all $H>0$, $r\ge1$ and the stated scale conditions $M\ge1$, $H\lambda\tau,H\mu/\tau^2\le M\le4\max(\tau^{-2},H\lambda\tau,H\mu/\tau^2)$, the bound is
$$
 \frac{C r^{5/2}}{H^2\tau\sqrt M}
 (1+|X|/H+|Y|/(H\tau))^{-5}
 (1+\tau |d|/M)^{-2}.
$$
This theorem has no assumed derivative, integral or cancellation estimate. It permits the whole compact family of symbol profiles. Identifying this integral with a piece of the actual reconstruction requires $v=(r/H)/\tau^2$ and the smallness assumptions for the identity above.

## Independent checks and limits

An independent internal review checked the sign of the commutator, the reversed order of the two transverse arguments in the Fourier integral, the Jacobian, the full symbol phase, and the exponents in §4.6. For a unit plateau the review recommended shrinking the reconstruction threshold to $|P_{\mathrm{symbol}}|\le1/(100000S)$ and retaining critical charts with $\tau\ge1500/\sqrt S$. These are changes of constants in the analytical plan. A global partition and the transition across $\pi/4$ still require separate verification. The active source page displayed no answer when revisited. This observation does not establish priority or current open status.

## From one arc to the dyadic sum

[Annuli.telescope and Annuli.summed](Annuli.lean) use $r=2^j$ through an arbitrary last shell $J$. Dividing the kernels by $r^p$ and $r^{p+1}$ makes their sum uniformly bounded by the spatial majorant, since $p=4$ except on the innermost disk. [Centered](Centered.lean), [RadialIntegral](RadialIntegral.lean) and [BandRestore.bound](BandRestore.lean) lift the actual profiles to the torus, prove the Jacobian and normalized Haar factor, and transfer the deletion powers to the localized input. The multiplier identity holds on the torus. The policy-weighted cost uses the norm of the reconstructed band at each terminal.

[SourceMass](SourceMass.lean) majorizes the four deletion orders with one weight per integer source, the mass in a fixed neighborhood of radius five. The per-split bound is $1331$ and the bound over a split range is $5324H^2$, before multiplying by the fixed localization constant. [CubeKey](CubeKey.lean) indexes a terminal cube relative to a source cube by an integer displacement with each coordinate at most $7n$ in absolute value, where $n$ here is the fixed localization order. This prevents a growing multiplicity in the mass budget. [RateBand](RateBand.lean) verifies both the local strip and global shear conditions. [Charges](Charges.lean), [Batch](Batch.lean) and [Regroup](Regroup.lean) build actual charge families, including the angular budget with a common constant. [AlignedCube](AlignedCube.lean) proves alignment on the entire enlarged support at width $\lfloor H/2\rfloor$.

[CriticalArcs.main](CriticalArcs.lean) sums the reconstructed costs on either branch. [SplitScale](SplitScale.lean), [RateCoords](RateCoords.lean) and [Canonical.critical](Canonical.lean) provide a concrete instance with no assumed estimates. For each localization order $n\ge5$ a constant $C_n$ bounds the indicated contribution by $C_n N^{6/7}$ for every positive toss budget $N$, eligible signed pair, policy tree, and both truncation functions. The constant here denotes a proof constant, unrelated to the question's supremum. The split ranges use $H^2=N/2^{i+1}$ with $H\ge100(n+1)$ and the first tape short. The upper split endpoint is open and the selected split bands are disjoint. Prior to choosing an anchor, cells are filtered by the empirical sector. Selected cubes have frozen rates $1/20\le a\le b\le1-a$. Selected angular indices satisfy $\mu\le\tau$ and $(H/2^J)\tau^2\ge2880000$. All terms are nonnegative. The first and second branches have separate rate and sign conventions. [SwapRestore](SwapRestore.lean) separately establishes the second-branch kernel transport. [MatchedRoot](MatchedRoot.lean) checks a real-coordinate matched-root selection and regular plateau with scalar end weights, including a stricter $1700/\sqrt S$ threshold. Gluing all torus pieces and bounding the remaining terms are separate obligations. [ParityPatch](ParityPatch.lean) accounts for transverse representatives.

## Exact remainder for the ratio

[Sectors](Sectors.lean) proves the four quarter-turns preserve every centered character. The transverse half-turns give four copies, and reflection conjugates the recovered value for the real cutoff. The full orbit restores exactly 32 times the real part of the original integral. The signed rate coordinate on the second branch uses the second bias complemented. [WindowCost](WindowCost.lean) proves disjointness of the selected cubes, inversion on every covered cell, and an absolute difference bound for replacing a multiplier by its complement.

An intermediate result is [SectorCost.remove](SectorCost.lean). With the same budget and order convention as above, for every $n\ge5$ there is a fixed $C>0$ such that for all eligible grid pairs $P$, every policy $t$ and every two truncation functions $J,A$,
$
 \left|\frac{\operatorname{adaptive}(P,t)}{\operatorname{best}(N,P)}
        -\operatorname{remainder}(N,n,P,t,J,A)\right| \le C N^{6/7}.
$
Here the remainder is the original normalized contribution from unselected cells plus, on each selected cube, the policy-weighted absolute values of the actual torus restore with multiplier $1-\mathrm{criticalPart}$. Both branches, reflected sectors and translations are included. Every cube, mask and frequency cutoff is defined explicitly. This is an unconditional bound on the change in the statistic. It gives no upper bound of the target order on the remainder itself. In particular the second-tape-short ranges, other empirical rate sectors, small empirical rates, noncritical regular arcs, the angular ends and the high-symbol reconstruction tail have not all been bounded here. SectorCost.upper gives the corresponding conditional implication for the full supremum.

A separate review verified the first-branch theorem and flagged seam and split boundary issues during development. The current files implement the longitudinal gate and half-open split intervals. The earlier analytic proposal using 1500 for the angular threshold is superseded by 1700 for the matched-root argument.

## Interior square and very small rates

[Uncovered.remove](Uncovered.lean) proves the following estimate with no chart, concentration, or remainder assumptions. For an eligible pair on a common finite grid, use the normalized signed count table $U$ and the policy fraction $h$ of §1. Put $p=i/k$, $q=j/(N-k)$ with zero in place of division by zero, and $z=\min(p,1-p,q,1-q)$. For all positive budgets $N$ and all policies,
$$
  0 \le \frac{\operatorname{adaptive}(P,t)}{\operatorname{best}(N,P)}
      - \sum_{N^{-1/7}<z<1/20} h(k,i,j)|U(k,i,j)| \le C N^{6/7}.
$$
The constant is independent of the number of atoms and the policy. The remaining sum is a nonnegative contribution of the original statistic. There is no unresolved Fourier term in this formula. [Uncovered.upper](Uncovered.lean) gives the corresponding implication for the supremum by compression to the budget-sized grid.

**Interior.** [InteriorCover.main](InteriorCover.lean) handles all $z\ge 1/20$. [TapeSymmetry](TapeSymmetry.lean) transports counts and policy fractions, permitting a different choice of orientation per terminal, and [SmallSplit](SmallSplit.lean) treats both ends of the split range. [LongFirst](LongFirst.lean) proves the alternative global count when the shorter tape is second. [SplitScale](SplitScale.lean) filters the physical cells before choosing anchors. Thus ties and the boundary of the sorted sector cause no missing cells. Rows are disjoint within each orientation.

[SectorComplete](SectorComplete.lean) checks the full plateau and norm bound and the cost inequality. [RegularCost](RegularCost.lean) proves the contribution of the noncritical regular arcs by a fixed shear and transverse cancellation. [EndCost](EndCost.lean) proves the complete endpoint contribution with decay $O(h^{3/4})$ by four translations and the three actual rectangle kernels. [ErrorSum](ErrorSum.lean) bounds the reconstruction tail. [Cutoffs](Cutoffs.lean) chooses $P=2^r\ge2$ with $(P/2)^{1000}\le N\le P^{1000}$, keeps split rows of height $H\ge P^{420}$, and chooses a dyadic angle between $1700/\sqrt{H/P}$ and $3400/\sqrt{H/P}$. [InteriorFinal](InteriorFinal.lean) combines the estimates at localization order 10000.

**Very small rates.** [PrefixDefect](PrefixDefect.lean) and [LowRate](LowRate.lean) use a different proof. Charge a policy the positive part of the excess from the two first-tape children over the two second-tape children at every prefix pair. For the first rate at most $A$, the weight $\min(1,(Ak+1)/(i+1))$ majorizes the indicator. Signed deletion bounds the total normalized charge by $3AN+2\sum_{k=1}^N 1/k$ plus an initial cost at most one. Orientations and $A=N^{-1/7}$ give the required estimate for $z\le N^{-1/7}$.

The intermediate strip is handled by [RareCertificate.available](RareCertificate.lean) and [RareAssembly.upper](RareAssembly.lean). See [the upper proof guide](FormalUpper.md).
