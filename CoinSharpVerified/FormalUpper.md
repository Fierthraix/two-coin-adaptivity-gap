# How the upper bound is proved

The final theorem [Gap.sharpUpper](SharpGap.lean) gives one absolute bound for every budget $N\ge2$. It has no external estimate hypothesis. The proof uses the deletion identity, Fourier reconstruction and the fact that a single policy cannot put large weight on many different terminal counts. It treats the rates near zero separately. All rates below refer to **observed counts divided by tape lengths**, not to the sampled biases.

## A statistic with unit budget at each split

For a fixed split $(k,N-k)$, take the signed probability difference at the head counts $(i,j)$. Divide by the maximum over splits of the sum of absolute differences. Denote this normalized table by $U$. At each split its absolute mass is at most one. The normalization is positive by eligibility.

A deterministic policy is run on two random ordered tapes with fixed terminal counts. Write $h(k,i,j)$ for the fraction of orderings using exactly those tape lengths. Every compatible terminal transcript has the same likelihood. [IntegerCounts.adaptive_ratio](IntegerCounts.lean) rewrites the TV ratio for a policy as
$$
 \sum_{k,i,j} h(k,i,j)\,|U(k,i,j)|.
$$
In this expression both factors of one half have canceled. The proof uses no uniform lower bound on the fixed TV. [TapeSymmetry](TapeSymmetry.lean) allows reflecting either tape and exchanging the tapes, with exact transport of both factors. Positive sums permit a different orientation per terminal, by bounding them with a sum over eight globally transformed experiments.

Let $z$ be the smallest of the four empirical head and tail rates. Use value zero for a head rate on a tape of length zero. The outer ranges are paid in [Uncovered.remove](Uncovered.lean). The remaining strip is paid in [RareAssembly.strip](RareAssembly.lean) with the input from [RareCertificate.available](RareCertificate.lean).

## The two outer ranges

* For $z\le N^{-1/7}$ the deletion identity itself suffices. [PrefixDefect](PrefixDefect.lean) charges an adaptive tree the positive part of the excess of its two first-tape children over the two second-tape children. [LowRate](LowRate.lean) uses the weight $\min(1,(Ak+1)/(i+1))$ to cover $i/k\le A$. This costs at most $1+3AN+2\sum_{k=1}^N1/k$ before orientation.
* For $z\ge1/20$ the full interior estimate is [InteriorCover.main](InteriorCover.lean). The [critical kernel guide](FixedCoordinates.md) describes the cancellation and the aggregation of the estimates. Both split orderings are included. The second-tape-short estimate [LongFirst](LongFirst.lean) exchanges tapes in the global counting argument while preserving the orientation of the selected frequency chart.

## The intermediate strip

This part of the formal proof uses the centered symbol of §4 throughout. It replaces the separate inverse-sine charts of §5 in the earlier manuscript.

Orient and freeze the rates at $N^{-1/7}\le a\le1/20$, $a\le b\le1/2$. Set $D=1-a-b$, $E=b-a$. [RareRoot](RareRoot.lean) uses $0\le y\le x<1$ with
$$
 D=\frac{x(1-y^2)}{1-x^2y^2},\quad E=\frac{y(1-x^2)}{1-x^2y^2},\quad
 r=\frac{(1-x^2)(1-y^2)}{1-x^2y^2}.
$$
In particular $D\ge9/20$, $a\le r$ and $r^2\le16ab$. Write $S=H/P$ for the reduced frequency scale, where $H$ is the square root of a dyadic split length. On an arc $T=\tau t$ keep $aS\tau^2\ge10^{40}$.

**Fixed transverse coordinates.** For offsets $u,v$ from the first graph use
$$
 \big(S(u+(E/D)v),\ Sr\tau v\big).
$$
The other graph uses exchanged offsets and a quarter-turn. [RareRootMatch](RareRootMatch.lean) localizes the small symbol, [RareRootPatch](RareRootPatch.lean) proves the shifted cutoff identities and [RareSector](RareSector.lean) glues the sectors. [RareTransform](RareTransform.lean) changes variables in the two Fourier integrals. The dual frequencies on the first graph are $X/S$ and $(Y-(E/D)X)/(Sr\tau)$. The angular integration cancels the angular factor in the Jacobian, giving the common prefactor $1/(rS^2)$.

**Avoiding a vanishing direction.** Write $(l,m)=(x,y)$ or $(y,x)$ according to the branch. The two acceleration components have a common factor. After removing it, use weights proportional to
$$
 l^2\tau^4,\qquad m^2,\qquad \pm x\left(\frac{1-y^2}{1-x^2 y^2}\right)^2\tau y
$$
normalized by the sum of their absolute values. The first two weights have product at most $10^4$ times the square of the third. If the third vanishes at a limit, exactly one of the first two is nonzero. [RareDirection](RareDirection.lean) uses this fact to control smooth derivatives uniformly by compactness. [RareCoords](RareCoords.lean), [RareBend](RareBend.lean) and [RareGain](RareGain.lean) verify the factorization on both graphs and give a curvature scale $Q=Sa\tau^3/10^4$. [RareProfile](RareProfile.lean) shifts a disk by three units in each direction along the normalized vector and subtracts the average of the two translates. This gives a vanishing factor in the Fourier amplitude when the projected acceleration vanishes.

**Kernel and policy.** In the original orientation let
$$
 A=\max(1, |X|/S, |Y-(E/D)X|/(Sr\tau)).
$$
[The near estimate](RareGraph.lean) costs $O((rS^2 A^7\sqrt{1+Q})^{-1})$. Where the split displacement $d$ satisfies $|X+2Dd|>10^4 ASr$, [RareSlope](RareSlope.lean) and [RareFar](RareFar.lean) replace $\sqrt{1+Q}$ by $Sr\tau$ using one integration by parts. [RareStrip](RareStrip.lean) estimates the policy mass on the two regions. Near the tangent it uses both the shear and the restricted split direction. [RareStripCost](RareStripCost.lean) sums the resulting bounds, yielding cost $O((H/S)^2 S^{-1/3})$ per angular index and source. [RareLift](RareLift.lean) and [RareSectorCost](RareSectorCost.lean) identify and sum the actual torus coefficients, including the swapped branch and all translates.

**Angular end.** [RareEndGeometry](RareEndGeometry.lean) needs only one type of rectangle. If $h$ is the final angular scale, its widths are $h,16h,w$ with $16h\le w\le1$ and $(b-a)w\le16bh$. [RarePlane](RarePlane.lean) and [RareEndMass](RareEndMass.lean) use the eighth moment to give a cost $O(h^{7/8})$, transferred to the kernel in [RareEndCost](RareEndCost.lean).

**Summing.** [RareCutoffs](RareCutoffs.lean) chooses the last angular index separately in each cube. For $P=2^r$ with $(P/2)^{1000}\le N\le P^{1000}$ and $H\ge P^{420}$ one has $S\ge P^{419}$ and $a\ge P^{-143}$. In particular $a^5 S^2\ge1$. The number of angles per cube is at most $500P$, and $H^2 h^{7/8}$ fits inside a constant times $P^{855}$. There are at most $1000P$ retained split rows. [RareAggregate](RareAggregate.lean) includes the reconstruction error, and [RareAssembly](RareAssembly.lean) absorbs the small split lengths. The final comparison uses $P^{856}\le 2^{856}N^{6/7}$.

[The certificate](RareCertificate.lean) supplies integrability, norm, plateau and per-source estimates for a concrete regular multiplier, independent of policy. Its existence discharges the premise of RareAssembly.upper. The earlier conditional results Comparison.sharpFromEstimates and Critical.upper are not assumptions of [Gap.sharp](SharpGap.lean).
