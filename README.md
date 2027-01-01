# Two-coin testing with identical marginals

**The sharp order is now fully checked in Lean:** for the finite-support model in [MathOverflow 515367](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals), the worst-case adaptivity gap is Theta(n^(6/7)) for n >= 2. The earlier conditional upper-bound hypotheses have been discharged.

See [the complete sharp proof](CoinSharpVerified/README.md), [exact transcript theorem](CoinSharpVerified/TranscriptModel.lean) (TranscriptModel.Input.sharp), and [verification record](CoinSharpVerified/Verification.md). The recorded clean build and separate Lean kernel replay cover 141 proof modules and 2,108 named theorem/lemma audits. Only standard Lean axioms occur; the leading constant remains undetermined. The randomized-policy reduction is analytical, as noted in the verification report. No scientific priority or external peer-review claim.

The following earlier snapshot is retained for provenance and is superseded by the sharp proof above. Its conditional-upper-bound limitation applies only to the historical snapshot at the repository root.

## Earlier lower-bound snapshot (historical)

**Lean proves that the worst-case adaptive advantage is unbounded.** For [Shannon Morris’s MathOverflow question 515367](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals), the recorded theorem is
$$
\exists c>0\quad\forall n\ge2,\qquad c\,n^{6/7}\le C_n\le n-1.
$$
The two finite mixing laws have identical coordinate marginals. A single bias pair is drawn for the entire transcript. The construction works for every integer budget and one policy beats the target factor against all fixed splits simultaneously.

**The matching upper bound is still conditional in Lean.** The [upper manuscript](SharpUpper.md) argues for the sharp order analytically. A checked proof that $C_n=o(n)$ or $C_n=O(n^{6/7})$ is absent from this package.

| Finding | Where to inspect |
|---|---|
| Full lower theorem for the supremum | [Gap.lower, Gap.bounds, Gap.beyond](Gap.lean) |
| Actual witness with positive denominator | [Decay.lower](Decay.lean) and [Gap.allBudgets](Gap.lean) |
| Construction and constants | [Formal lower proof guide](FormalLower.md) |
| Critical chart kernel under profile conditions | [Profiles.envelope](Profiles.lean) |
| Critical summation, conditional upper result | [Critical.Scale.both, Critical.Family.bound, Critical.upper](Critical.lean) |
| Upper proof obligations | [Upper verification guide](FormalUpper.md) |
| Scope and independent checks | [Verification record](Verification.md) |

## Reproduce locally

With the pinned dependencies described in [Verification.md](Verification.md) available, export `POOL_ROOT` to their prepared root. From this directory run

```bash
sha256sum -c SHA256SUMS.txt
bash check.sh
```

[Checks.txt](Checks.txt) records the clean build and kernel replay. [Axioms.txt](Axioms.txt) records the dependencies, including generated helpers. To recreate a deterministic source archive with the recorded logs, run `python3 package.py /path/to/empty/output` using Python 3 and zlib. The scripts do not fetch dependencies. They use a new private build directory under `work/` and at most two Lean threads.

## Provenance

This local research supplement extends [the previous snapshot](https://github.com/Fierthraix/two-coin-adaptivity-gap/tree/6cf4cbca31b944af97d6d8048e1f16238afbe7d5). The older [lower manuscript](SharpLower.md), [upper manuscript](SharpUpper.md) and [finite reduction](FiniteReduction.md) are retained as background. Their references to verification describe the earlier snapshot. The proof guides here describe the current formalization. AI-assisted work and internal independent AI review. No outside peer review or priority claim.

## Preparation of an independent environment

Install Elan and Lean 4.36.0 with ELAN_HOME set to the elan subdirectory of a fresh dependency root. Clone https://github.com/LeanPool/lean-pool into its pool subdirectory and check out the exact commit in Verification.md. In the pinned checkout, obtain the Mathlib compiled cache with lake exe cache get; verify the Mathlib revision in Verification.md. Use lake env printenv LEAN_PATH from that checkout to identify the dependency directories; resolve any relative directories against the checkout and save the colon-separated absolute paths in the root's leanpath file. Export POOL_ROOT to the prepared root. The proof modules import Mathlib and local project sources only.

The original local CoinKernel archive was verified by SHA-256 (bcef6d0da7680c360e689fc5b9af7d0d27bf46ef03f3092d2cece590480bf2ec); this published snapshot removes the local build path from the verification log and adds these independent setup notes. All proof sources are unchanged from that archive.