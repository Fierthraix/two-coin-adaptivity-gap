# Two-coin testing with identical marginals

**Result for [Shannon Morris’s MathOverflow question 515367](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals).** The written proof gives absolute constants $c,C>0$ such that
$$
          c\,n^{6/7} \le C_n\le C\,n^{6/7}\qquad(n\ge2).
$$
Thus the worst-case gap is unbounded and sublinear. No leading constant or convergence of the normalized ratio is asserted.

The earlier probability archive had a loss of $n^\varepsilon$ in the upper estimate. This separate supplement removes it. The sharp theorem is **analytical**, with independent AI review and partial Lean verification. There has been no external peer review; this repository shares AI-assisted research artifacts, not a peer-reviewed publication.

## Proof guide

1. [Upper proof](SharpUpper.md) starts with the exact count-table identity. In §§4.4–4.5 a frequency band is split using two consecutive powers of the deletion symbol. Both coefficients have integral zero along the direction of the curvature. Their Fourier transforms therefore vanish where the oscillatory phase loses its second derivative. This preserves the curvature gain at the full spatial scale.
2. [Section 4.6](SharpUpper.md#46-two-counts-with-no-logarithmic-loss) keeps this gain in the global count of policies. At each $M=4^a$ the global angular sum costs at most $\sum_{b=0}^a 2^{b-a}<2$. In the local estimate each cube enters at only boundedly many angles for fixed $M$. The resulting bounds are $m/\sqrt M$ and $(n/m)M^3$ up to constants. Summing their minimum gives $O(n^{1/7}m^{5/7})$ on a dyadic split range. The other charts have enough slack for the original small losses.
3. [Lower proof](SharpLower.md) uses two-frequency packets and a deterministic policy that identifies a group, then a target, then steers a signed count difference toward zero. The useful adaptive score has order at least $n^{3/7}$, while each fixed score is $O(n^{-3/7})$. A marginal correction and interpolation produce genuine finite probability laws.
4. [Verification record](Verification.md) maps the statements to Lean and documents the remaining analytic obligations, source checks and independent challenges. [Finite reduction](FiniteReduction.md) records the additional exact grid and rational attainment consequences.

## Reproduce

The test environment is WSL Ubuntu, Lean 4.36.0, Lean Pool commit `fe4ae180880786344abaeff253be34ce33a7915b`. From this directory in WSL run

```bash
sha256sum -c SHA256SUMS.txt
bash check.sh
```

Set `POOL_ROOT` to a prepared root containing the matching `pool` checkout, `elan` toolchain and `leanpath` file of absolute compiled dependency directories. See the setup notes below. No dependency installation or rebuild is attempted. [check.sh](check.sh) uses a new local directory under `work/` for every run, one Lean invocation at a time with at most two threads and a timeout of 150 seconds per invocation. The source bundle excludes toolchains, dependency caches and compiled objects.

[Recorded clean run](Checks.txt) · [Axiom output](Axioms.txt) · [Audit commands](Audit.lean) · [Coverage check](audit.py)

## Preparation of an independent environment

Install Elan and Lean 4.36.0 with ELAN_HOME set to the elan subdirectory of a fresh dependency root. Clone https://github.com/LeanPool/lean-pool into its pool subdirectory and check out the exact commit above. In the pinned checkout, obtain Mathlib compiled cache using lake exe cache get; ensure its revision is fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Use lake env printenv LEAN_PATH from the checkout to identify the compiled dependencies; resolve any relative directories against the checkout and save the colon-separated absolute paths in the root's leanpath file. Export POOL_ROOT to that prepared root before running the check. The proof modules import Mathlib, not Lean Pool problem files.

## Provenance

AI-assisted proof development and internal AI review, with partial Lean verification; see Verification.md. Source question: Shannon Morris, MathOverflow 515367. No assertion of priority. This repository does not contain an end-to-end formalization of the sharp theorem.