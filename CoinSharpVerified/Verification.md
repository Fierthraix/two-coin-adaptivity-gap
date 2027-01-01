# Verification record

## Statement review

The [source question](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals) concerns a finite joint law, fresh independent tosses conditional on the fixed latent pair, a policy common to both hypotheses, identical coordinate marginals, and a strictly positive best fixed TV. [TranscriptModel.Input.sharp](TranscriptModel.lean) is the direct formulation. Its definitions use an arbitrary finite atom list with nonnegative weights summing separately to one, where zero weights allow the supports to differ. Marginal agreement is equality of the mass at each real coordinate.

A transcript contains the coin and outcome at each time. The PMF multiplies the conditional likelihoods along that path, mixes the whole product once, and assigns zero to paths incompatible with the policy. TV is half the sum of absolute differences on full transcripts. A fixed split uses two ordered binary words. TranscriptModel checks normalization, the correspondence between causal decisions and full binary trees, the outcome-to-transcript injection, and equality to the tree and word scores. Input.C_eq and Gap.sharp connect these definitions to the sharp bound.

The source notes that deterministic policies suffice. Fixing all independent random choices of a randomized policy in advance gives one of finitely many deterministic trees. The transcript laws are mixtures of the tree laws with common weights. The triangle inequality bounds TV by the average of the tree TVs. This last convexity argument is outside the deterministic Lean theorem.

## Independent checks and extensions

Separate AI reviews checked the lower bound, the two TV factors, the support quantifiers, both orientations, eligibility and the empirical-rate boundaries. An independent worker implemented the literal transcript formulation. A review identified an outdated module list in a development directory. The packaged Audit and Replay files use the complete module list. No outside peer review is claimed.

[Universal](Universal.lean) separates the two one-tape components and one constant component of a coherent signed table. This gives an upper inequality without the marginal restriction. [Mixture](Mixture.lean) applies it to arbitrary Borel laws on the full closed square, allowing zero fixed discrepancies. [BorelWitness](BorelWitness.lean) embeds the finite witnesses. [BorelEquality](BorelEquality.lean) shows that with identical coordinate marginals every attainable optimal ratio on the full square is already attained on a finite interior grid. The proof uses a positive common rescaling of all fixed and adaptive discrepancies. These Borel results use the recursive word and tree definitions.

## Source checks

The canonical MathOverflow page displayed no answer when checked. The [unanswered listings](https://mathoverflow.net/questions/tagged/st.statistics?page=9&tab=unanswered) also surfaced the question. The previous snapshot reported inconsistent cached tag counts. Searches by exact title, number and exponent did not locate an independent matching solution. These checks do not establish open status or priority. The starting code came from a local archive of commit `6cf4cbca31b944af97d6d8048e1f16238afbe7d5`. The earlier probability lane’s pooled-prefix calculation was adapted for PlaneParts. No external submission, edits to the public repository or outreach were performed.

## Environment and audit

- Ubuntu under WSL, Lean 4.36.0, toolchain revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Lean Pool `fe4ae180880786344abaeff253be34ce33a7915b`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The proof modules use Mathlib imports and local sources.
- A prepared `POOL_ROOT` has the pinned checkout in `pool`, an Elan installation with the indicated toolchain in `elan`, and a `leanpath` file containing the colon-separated absolute compiled dependency directories from the checkout’s Lake environment. The bundle omits toolchain files and compiled dependencies. Python 3, Bash, Git, coreutils and awk are used. The scripts create only local working files.
- [check.sh](check.sh) builds the 141 proof modules in order from [Audit.lean](Audit.lean), one invocation at a time, using warnings as errors, two threads and a 150-second timeout per invocation. The compiler uses a new build directory for each run.
- Audit.lean examines every imported project module, rejects added axioms and calls Lean.collectAxioms on every kernel theorem entry. [audit.py](audit.py) matches the dump to source names including nested namespaces and private lemmas. It also checks for admissions, native proof shortcuts and unaccounted modules.
- [Replay.lean](Replay.lean) starts with only dependency imports plus Lean.Replay. It reads the newly built local modules and invokes Lean.Kernel.Environment.replay on their declaration maps in order. This is an additional Lean kernel pass, using the standard handling of duplicate generated theorem entries. It is not a second, independently implemented prover. The two inspection files create no mathematical declarations.
- [Checks.txt](Checks.txt) and [Axioms.txt](Axioms.txt) record 2108 named theorems and lemmas, including 209 private ones. The 4,520 kernel theorem entries include generated auxiliary proofs. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The theorem count has no bearing on whether a hypothesis has been discharged.
