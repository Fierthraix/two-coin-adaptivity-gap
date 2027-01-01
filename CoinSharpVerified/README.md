# Sharp order of the two-coin adaptivity gap

[Shannon Morris’s MathOverflow question 515367](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals) asks how much a policy gains by choosing the next coin from the observations so far. A single pair of biases is drawn at the start and used throughout. The two possible mixing laws have finite support in $[1/4,3/4]^2$ with the same coordinate marginals. Both policies and fixed schedules compare the two models by total variation. Pairs with zero best fixed-split TV are excluded from the ratio.

**The answer is $C_n=\Theta(n^{6/7})$.** There are absolute constants $b,B>0$ such that for every integer $n\ge2$,
$$
 b\,n^{6/7}\le C_n\le B\,n^{6/7}.
$$
The gain is unbounded and sublinear. The proof does not determine an asymptotic leading constant.

| Result | Lean declaration |
|---|---|
| Full ordered transcript TV and fixed ordered words | [TranscriptModel.Input.sharp](TranscriptModel.lean) |
| Original supremum over arbitrary finite support sizes | [Gap.sharp](SharpGap.lean) |
| Direct witnesses and uniform upper inequality | [Gap.sharpPolicies](SharpGap.lean) |
| Growth beyond every constant and sublinearity | [Gap.beyond](Gap.lean), [Gap.sublinear](SharpGap.lean) |
| Matching lower bound, all budgets | [Gap.allBudgets](Gap.lean) and [proof guide](FormalLower.md) |
| Unconditional upper bound | [RareCertificate.available](RareCertificate.lean), [Gap.sharpUpper](SharpGap.lean) and [proof guide](FormalUpper.md) |
| All Borel mixing laws on $[0,1]^2$, matching marginals | [Mixture.ratios_eq](BorelEquality.lean) gives the same set of optimal ratios at each budget |
| Upper inequality without marginal or support restrictions inside the square | [Mixture.upper](Mixture.lean) |
| Upper inequality for signed coherent word tables | [Universal.coherentUpper](Universal.lean) |

The finite grid model, likelihood normalization, and deterministic policy maximum are explained in the [verification record](Verification.md). All proofs use deterministic policies as in the source. The reduction from policies with extra independent randomization is discussed there.

## Reproduce the checks

With Lean 4.36.0 and the pinned compiled dependencies described in [Verification.md](Verification.md), set POOL_ROOT to the prepared dependency root. From the extracted folder run

```bash
sha256sum -c SHA256SUMS.txt
bash check.sh
```

The script uses a fresh build directory and two threads per Lean process. [Checks.txt](Checks.txt) records a clean build and kernel replay. [Axioms.txt](Axioms.txt) lists the kernel theorem dependencies. To recreate the source archive from the recorded files, run `python3 package.py /path/to/empty/output` with Python 3 and zlib. No dependency download or source modifications are required.

## Provenance

This local supplement extends [the earlier public snapshot](https://github.com/Fierthraix/two-coin-adaptivity-gap/tree/6cf4cbca31b944af97d6d8048e1f16238afbe7d5). [SharpLower.md](SharpLower.md), [SharpUpper.md](SharpUpper.md) and [FiniteReduction.md](FiniteReduction.md) are background manuscripts from earlier stages. The formal proof takes different routes in several places, especially at small empirical rates. Use the proof guides and declarations above for the present verification status. This is AI-assisted research with internal AI review. No claim of priority or outside peer review is made.
