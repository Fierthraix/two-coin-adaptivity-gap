# Upper bound and remaining work

The [written upper argument](SharpUpper.md) claims $O(n^{6/7})$ for [MO 515367](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals). It remains a mathematical manuscript under review. The strongest unconditional upper bound for the full supremum proved in these files is the question’s elementary $C_n\le n-1$. The additional Lean results address major steps in the stronger argument.

## Formal statement at the boundary

[Critical.upper](Critical.lean) proves for $n\ge2$, $D\ge1$, $C>0$, $E\ge0$, and a natural number $R$,
$$
\mathrm{Decomposition}(n,R,D,C,E)
\ \Longrightarrow\
 C_n \le (E+16R\cdot 950400 D^2 C)n^{6/7}.
$$
Here $D$ is a geometric slack constant unrelated to a grid size, $C$ controls source mass, $R$ counts chart families and $E$ covers all remainders. An unconditional result would need a proof of this decomposition with fixed constants for all sufficiently large $n$. The code does not supply one. Even for one $n$, the hypothesis includes the bound on all remaining terms.

The hypothesis quantifies over every eligible grid pair and every depth-$n$ tree. It requires domination of the actual normalized count sum by the remainder $En^{6/7}$ plus the total costs of $R$ families. Each family has finitely many split ranges of scale $H_i$ with $1\le H_i$ and $H_i^2\le n/2^i$, and finitely many curvature scales $M=4^a$. For a given $i,a$, angular indices have $\tau=2^{-b}$, $0\le b\le a$. Write $L=\sqrt M$. For each angle the required data include

* a set of terminals in a sheared band of empirical rates of widths $DL^2/(H\tau)$ and $D(L\tau)^2/H$ in the short-tape orientation,
* nonnegative source weights totaling at most $C$ at each split and at most $CH^2$ across all angles combined for the given $i,a$,
* a nonnegative array of source-to-terminal charges. For each source its nonzero entries must be in an admissible cube, bounded by its weight times
$$
\frac{(1+|\Delta k|\tau/L^2)^{-2}}{H^2\tau L}
\left(1+\frac{|X-u|}H+\frac{|Y-v|}{H\tau}\right)^{-5}.
$$
The two axes may be exchanged. The precise local drift, noise, and length constraints appear in [LocalMass.Geometry and Cube](LocalMass.lean). The rate and source constraints and the complete dominating inequality appear in [Critical.Fit, Scale, Family.valid and Decomposition](Critical.lean). Family data may depend on the pair and policy. A decomposition by actual Fourier charts is a sufficient way to supply them.

## What goes into the checked estimates

**Arrays and frequency localization.** [IntegerCounts](IntegerCounts.lean) proves a normalized signed count expansion for the adaptive-to-fixed ratio, positivity and attainment of the fixed denominator, the unit mass bound at every split, exact deletion including zero extension, and a cover inequality for arbitrary omitted split sets. [Localization](Localization.lean) constructs a discrete cutoff and proves arbitrary-order pointwise and summed bounds for frozen deletion powers on suitably aligned enlargements. The power estimate holds uniformly at unitary characters outside the low-symbol set. [Reconstruction](Reconstruction.lean) proves normalized torus inversion and reconstruction through the integer cover with error bounded using the deletion order. The local kernel test still needs an actual multiplier satisfying the support, boundedness, and measurability conditions. Individual power estimates alone do not partition the input.

**Policy concentration.** [Oscillatory](Oscillatory.lean) derives local drift-corrected rectangle and global rate square estimates by exact quadratic posterior calculations. [LocalMass.tail](LocalMass.lean) partitions into strips and sums the spatial tails with constant $19440$ times the squared slack radius times $\tau$. [GlobalMass.sheared](GlobalMass.lean) counts the tilted boxes by two integer indices. [GlobalMass.globalCost](GlobalMass.lean) sums the inverse-square longitudinal tail over source splits. Combining these estimates gives [Critical.Scale.both](Critical.lean), the two bounds of (11), and Critical.Family.bound sums them without a logarithmic loss. [AngularCount](AngularCount.lean) independently proves at most three angular indices per scale for fixed parameters, sharp for the scale rule, and a dyadic radius sum at most two. These computations do not construct global source weights or verify bounded overlap for the specific cover.

**Plane estimate at the ends.** [Plane.uniform](Plane.lean) provides a different route to the accuracy needed at §4.1. At lengths $K,L$ and $d$ extra tosses with $d\ge1$, $K,L\ge d^2$, consider a common bias $1/20\le p\le19/20$ and radius $\delta\ge0$ with $d\delta^2\le R$. On a plane $i+j=m$ restrict both counts to intervals of length $d$, require $k\ge K,l\ge L$, $k+l=K+L+d$ and
$$
 |i-kp|\le\delta K,\qquad |j-lp|\le\delta L.
$$
For every finite set of these terminals and every tree it proves
$$
\left(\sum h\right)^4 \le (2d+1)^5 \exp(96000(2R+33)).
$$
[PlaneStep](PlaneStep.lean) retains the cancelling linear terms in a fourth-moment estimate for the reverse sampling weights. [PlaneParts](PlaneParts.lean) and [PlaneMix](PlaneMix.lean) combine common-bias pooled probabilities with that moment via two Cauchy inequalities. A superharmonic bound after the common prefixes handles either policy action, including cases where one prefix is consumed before the other.

This proves $O_R(d^{5/4})$, weaker than the displayed estimate (5) in the manuscript. In the regime $r\ge L_0^{-1/2}$ of §4.1, take $L_0=1/h_0\asymp\sqrt S$, $d\asymp L_0$ and $\delta=O(1/\sqrt d)$. The argument covers $O(1/r)$ parallel planes. Multiplying by volume $O(h_0^2r)$ costs $O(L_0^{-3/4})=O(S^{-3/8})$, enough for $O(S^{-1/3})$. For the exchanged coordinate complement one tape. The translation into frequency cutoffs and summation of their tails is a written step.

**Critical geometry and cancellation.** [Rotation](Rotation.lean), [Chart](Chart.lean), [RootSelect](RootSelect.lean), [CriticalGeometry](CriticalGeometry.lean) and [Joint](Joint.lean) give exact symbol, symmetry and root identities. RootSelect selects one of two projective $w$ directions when the symbol is small. On the first critical branch, when the second tube is excluded, Joint.select bounds $|\sin(w-w_0)|$ and $\tau|\sin(z-z_0)|$ by $40000\epsilon$ for the stated smallness threshold. This is a local implication. It does not give a global smooth partition of unity. CriticalGeometry verifies the scaled nonlinear lower estimate and a denominator estimate on a sufficiently small transverse disk. [Transverse](Transverse.lean) proves the integral identities in (9) for the stated inputs.

**Oscillation.** [GraphPhase](GraphPhase.lean) differentiates the two arctangent roots and proves at most two monotonicity intervals using monotonicity of the squared ratio of the two trigonometric denominators. [PhaseBounds](PhaseBounds.lean) controls the phase derivatives up to order four. The transverse cancellation estimate in [Oscillatory](Oscillatory.lean) and the variable-phase integration by parts in [Longitudinal](Longitudinal.lean) yield the two decay factors. [Explicit](Explicit.lean) absorbs the geometric factor $1250$ in the projection. [Profiles.envelope](Profiles.lean) supplies the pointwise estimate in the form used for critical charges for a normalized first-branch angular interval of length at most one. It computes the rotated frequencies from the actual root curvature. The remaining profile hypothesis is Profiles.Input. It requires motion under the integrals, endpoint vanishing, integrable derivative chains, moment bounds, and cancellation at order zero including the corresponding transverse derivatives.

## Specific missing implications

1. Construct and glue the full finite smooth frequency partitions, with multiplicity, branch matching, derivative estimates, normalization and small-symbol reproduction on every cube, including singular ends and both orientations. Supply the spatial cover and alignment uniformly and sum the reconstruction errors.
2. Verify Profiles.Input for the concrete consecutive-power quotients and bumps. This requires uniform mixed derivative and support control through the required orders. Connect their scaled integrals to the reconstructed Fourier terms via actual chart changes of variables, then construct the finite source weights and prove the required budgets and terminal geometry globally.
3. Bound all noncritical terms, including the small empirical rate regimes of §5, the end charts and the $\tau<\mu$ charts, together with all derivative and tail losses. Verify the final choice of small loss exponent and its uniformity.

The missing steps are substantial. No theorem in this local run proves the full asymptotic upper bound, sublinearity, or the sharp order without extra hypotheses.
