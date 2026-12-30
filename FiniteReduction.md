# A finite maximization for each budget

For the [same question](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals), an exact consequence of the representation argument is that **for every $n\ge 2$, the supremum is attained, and $C_n$ is rational**. The supporting law can be chosen on a common grid of $(n+1)^2$ points with rational biases and probabilities. This corollary concerns existence and gives no efficiency guarantee.

## Uniform compression

Fix
$$
      x_i=\frac14+\frac{i}{2(n+1)},\quad 0\le i\le n .
$$
The ordered word likelihood at a bias pair is
$$
 f_{abcd}(p,q)=p^a(1-p)^b q^c(1-q)^d .
$$
All leaves at budget $n$ have degree at most $n$ in each bias. Thus the difference of the mixing laws, acting on such polynomials, has an exact representation on the grid $(x_i,x_j)$ by interpolation. Its grid weight matrix has every row and column sum zero, by testing the univariate cardinal polynomials. Adding a common positive background as in [SharpLower §5](SharpLower.md#5-equal-marginals-and-the-ratio) and normalizing multiplies every signed leaf difference by one common positive factor. All fixed and adaptive comparisons are preserved simultaneously.

[Comparison.compress](Comparison.lean) proves the simultaneous scaling, and the proof of [Realize.grid](Realize.lean) uses these specific nodes. Neither theorem assumes a bound on the input support in terms of $n$.

## Rational maximization

Let $W$ be the finite-dimensional space of real matrices with zero row and column sums. Map $W$ to the vector of signed word values
$$
 z_{abcd}=\sum_{i,j} w_{ij} f_{abcd}(x_i,x_j),\qquad a+b+c+d=n.
$$
The image $V$ is a rational linear subspace, by Gaussian elimination. Work in the **image**, so any unobservable directions of the original weights disappear. At split $k$ the undivided fixed score is
$$
 L_k(z)=\sum_{a=0}^k\sum_{c=0}^{n-k}
     \binom ka\binom{n-k}c |z_{a,k-a,c,n-k-c}|.
$$
The region in $V$ where $L_k(z)\le1$ for every $k$ is a compact rational polytope. Each inequality is a finite list of signed linear inequalities, and every coordinate occurs with coefficient at least one in one of the absolute sums, so the region is bounded.

For each of finitely many depth-$n$ policies the adaptive score is a sum of absolute coordinate values with multiplicities. The maximum over all policies is therefore the maximum of finitely many rational linear forms. Each attains its maximum at a vertex. Such vertices have rational coordinates by solving the active independent constraints over the rationals. The maximum is positive by the example of the two pairs of diagonal endpoints. At a maximizer the largest fixed score is one by homogeneity. This proves that the maximizing ratio is rational. A rational preimage $w$ exists by Gaussian elimination, and the common-background formula with entries $1+|w_{ij}|$ gives rational mixing probabilities on the grid. The factors of one half in total variation cancel.

The polytope and vertex argument in this section is a written proof outside the Lean audit. It plays no part in the asymptotic estimates.
