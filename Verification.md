# Verification and scope

## Comparison to the question

The [question](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals) asks about a single latent pair, fresh independent tosses conditional on that pair, and a policy common to both models. Both laws have finite support in the bias square $[1/4,3/4]^2$ and the same two coordinate marginals. The ratio uses full transcript total variation divided by the maximum total variation over all fixed splits with the same total budget. The denominator must be positive.

In [Realize.lean](Realize.lean), `Pair D` stores a list of $D+1$ possible probability values and two nonnegative normalized weight tables. Equal row sums and equal column sums enforce the marginal conditions. Every finite pair in the source can be encoded by taking the union of all probability values on both axes and in both laws, with zeros at unused sites. Repeated values in a list are harmless. In [Score.lean](Score.lean), `Policy n` is a full binary tree of depth $n$, with a coin choice at each internal node and one child per possible outcome. A root-to-leaf path determines exactly one complete transcript. The order of fixed tosses can be chosen with the first coin before the second because a known permutation is a bijection of outcomes.

[Comparison.lean](Comparison.lean) gives a finite formulation without a real supremum. For a nonnegative bound $B$, `Upper n B` says that for every eligible pair and every policy, some fixed split has total variation at least as large after multiplication by $B$. This is equivalent to $C_n\le B$ since the fixed maximum is attained. `Witness n b` exhibits a single eligible pair and a single policy beating $b$ times the fixed value for every split. This implies $C_n\ge b$. The functions called “adaptive” evaluate a specified tree. Optimizing over policies is expressed by the quantifiers. Convexity handles randomized policies in the written proof.

## What Lean establishes

All 84 theorem declarations in the 11 proof modules compiled with warnings treated as errors. [The audit](Axioms.txt) found only `propext`, `Classical.choice` and `Quot.sound` among their axiom dependencies. There are no proof admissions or native proof shortcuts. The audit checks every declared theorem in these files, including the six new modules below.

| Module | Verified content |
|---|---|
| [Rotation](Rotation.lean) | Exact complex deletion symbol in the frequency cover, quarter-turn and end symmetries, and all four Jacobian entries after inserting the root and its normalizers. |
| [Transverse](Transverse.lean) | On a real transverse line with complex values, the integration-by-parts denominator bound, both zero integrals and reconstruction in (9), and a Fourier bound linear in the directional frequency. Smoothness, support and derivative estimates are supplied by the written argument. |
| [Dyadic](Dyadic.lean) | Angular sum, geometric envelope, and the $16C n^{6/7}$ upper bound for all critical split ranges from the two inequalities (11) with common constant $C$. |
| [Realize](Realize.lean) | Two-dimensional Vandermonde interpolation of every coherent signed word table, marginal cancellation, normalization and representation by genuine finite laws. |
| [Score](Score.lean) | A factor of at most four for correcting both marginals at every fixed split, useful-leaf preservation, strict positivity of some fixed value and transfer to full transcript total variation. |
| [Comparison](Comparison.lean) | Exact simultaneous grid compression for arbitrary support size, sufficiency of the smaller grid for every upper bound, and both sharp exponents conditional on the stated estimates. |

The earlier [Tape](Tape.lean), [TapeBox](TapeBox.lean), [TapeDelete](TapeDelete.lean), [Chart](Chart.lean) and [PacketSigns](PacketSigns.lean) modules were rechecked in this run. They cover basic tape sums and box bounds, the adjacent-split identity and per-word conversion, branch and determinant identities, finite sign selection and feedback control. The sharper drift-corrected strip estimates in the manuscript go beyond the basic box theorem.

### Exact boundary of the formal result

`Comparison.sharpFromEstimates` is a conditional theorem. The upper hypothesis `ChartEstimates` supplies the decomposition, the inequalities (11) for the critical costs, and a joint bound for all remaining contributions. The lower hypothesis supplies the coherent table and policy with useful score at least $a n^{3/7}$ and all fixed scores at most $b n^{-3/7}$. The sign choice can be made before the marginal correction since it leaves the useful leaves unchanged. The Lean result gives constants $a/(4b)$ and $E+16C$ from these inputs. The dyadic split family may be extended to all integer indices by using $m_i=n/2^{i+1}$ and assigning zero cost beyond the last active index.

The two manuscripts prove those inputs analytically. In particular the localization by repeated deletion, policy concentration, uniform frequency partitions, oscillatory kernel estimates, rate covering, holomorphic packet construction and probability of successful decoding have **not** been checked end to end in Lean. Axiom auditing does not verify those steps.

## Independent checks and source status

Three independent AI passes challenged the proof. One rechecked the lower construction, marginal correction, and its agreement with the source. The other checks covered the end regions, small empirical rates, both orderings of the branch parameters, the zero-curvature case and removal of the exponent loss. Two reviewers read the integrated upper manuscript, including (9)–(11). They found no substantive gap. Clarifications about diagonal endpoints, symmetry signs, rate ranges and split drift were incorporated. These checks are internal and do not establish priority.

The canonical [MathOverflow post](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals) and a direct public HTML check returned no displayed answer, with an answer count of zero in the latter. Some cached [tag listings](https://mathoverflow.net/questions/tagged/pr.probability?page=2&tab=active) reported one answer. The Stack Exchange API was rate-limited, so the discrepancy could not be reconciled. Searches by title, question number, and the exponent located no independent matching resolution. A search of the pinned Lean Pool checkout found no matching formalization. [Lee and Valiant](https://www.ias.edu/sites/default/files/LeeValiant_Uncertainty.pdf) study adaptive estimation with a population of coins, a different statistical model. No assertion of first solution is made.
