# A checked lower bound for the two-coin adaptivity gap

For [Shannon Morris’s question](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals), [Gap.lower](Gap.lean) proves
$$
\exists c>0\quad \forall n\in\mathbb N,\quad n\ge2\ \Longrightarrow\ C_n\ge c n^{6/7}.
$$
[Gap.beyond](Gap.lean) says that every real bound is exceeded for all sufficiently large budgets. The proof does not assume any upper-bound estimates. It uses a finite averaging rule and a quadratic decision-tree argument. The [earlier manuscript](SharpLower.md) gives a different construction at several steps.

## What is being optimized

A pair of mixing laws is encoded by two nonnegative matrices of mass one on one list of biases in $[1/4,3/4]$. Row and column sums agree. This represents every pair in the question by taking the union of coordinate supports, and repeated list values can be merged. For a fixed pair of biases the likelihood of one ordered history with counts $i,k-i,j,l-j$ is
$$
p^i(1-p)^{k-i}q^j(1-q)^{l-j}.
$$
[Realize.law](Realize.lean) averages this whole product once, keeping the latent pair fixed. [Score](Score.lean) sums half the absolute likelihood difference over all ordered paths, with each toss recorded even when different paths have the same terminal counts. A full binary tree records the next coin at every internal node. Deterministic policies suffice as in the source. Conditioning on independent random seeds gives a mixture of deterministic policies and the TV of a mixture is bounded by the mixture of the TVs. This last interpretation is outside Lean.

[Gap.best](Gap.lean) maximizes over the $n+1$ splits. [Steering.opt](Steering.lean) takes a maximum of the two continuation sums at each decision. Theorems Steering.achieve and Gap.leOpt prove attainment and optimality. Gap.C is the real supremum over unrestricted finite support sizes and positive denominators. Gap.crude bounds the ratio by $n-1$ using a tree induction and the equality of the two marginals. Thus the use of the real supremum in Gap.le_C is justified.

## One coherent table

Choose an integer $N\ge1000$ with $N^{14}\le n\le 2N^{14}$, possible for every $n\ge1000^{14}$. Write $\rho=N^{-1}$ and $\epsilon=10^{-6}$. For a target split $t$ and an auxiliary bias $p$ with $\rho\le 1-2p\le 2\rho$, set
$$
X=i-pk,\quad Y=j-p(n-k),\quad c_p=\frac{2p}{1-2p},\qquad
D=(c_p+2p)(k-t)+X-Y.
$$
The goal is to obtain an absolute word value comparable to the bias-$p$ likelihood when $D$ and $X+Y$ are small.

[PacketAnalytic](PacketAnalytic.lean) defines a correction $h$ by a contraction on a complex disk. For $r=\mathrm i\epsilon\rho^5 y$ and $v=\mathrm i\epsilon\rho^3 x$ the estimates hold on $|x|,|y|\le2$, with $|h|\le1536\epsilon^2\rho^7$. Uniform convergence proves holomorphic dependence on the interpolation variable. Put $d(z)=1-p-p e^{r+z}$. The fixed point identity gives
$$
d(-v-h)=d(v+h)\exp\left(2\left(\frac{pv}{1-2p}-ph\right)\right).
$$
Using complex Bernoulli evaluations at $-p e^{r+z}/d(z)$ for $z=\pm(v+h)$, with the coefficient in PacketAnalytic.coeff, gives a coherent table. Coherence means that summing the two extensions on either tape recovers the parent word value. At full length, the expression is exactly
$$
(-1)^{i+j}p^{i+j}(1-p)^{n-i-j}
       \exp(vD+r(X+Y)+h(X-Y)).
$$
The complex evaluations are auxiliary signed-table calculations. Genuine mixing laws are constructed later.

[FourierPacket](FourierPacket.lean) takes the real part and averages over six independent uniform offsets $j/(16M)$, $0\le j<M=4n+1$. Four offsets sum to $x$ and two to $y$. This defines a single table for the whole horizon. The Cauchy derivative estimate and a finite geometric-sum identity give a factor of decay per offset. Theorems table_coherent, table_good and table_le give the three needed conclusions. If $|D|\le N^3$, $|X+Y|\le 3N^5$ and $|X-Y|\le32N^7$, the absolute word value is at least $9/10$ of the bias-$p$ likelihood. Everywhere the ratio to this likelihood is at most
$$
 (97/\epsilon)^6 e^{|X-Y|/N^7}
 (1+|D|/N^3)^{-4}(1+|X+Y|/N^5)^{-2}.
$$

## Cost at any fixed split

[AtomSum](AtomSum.lean) passes to count probabilities, retaining both binomial multiplicities. [TiltSum](TiltSum.lean) uses opposite changes of bias by $\pm 3p(1-p)/N^7$ on the two tapes. The two possible signs and a factor $e^{36}$ absorb a factor $e^{3|X-Y|/N^7}$. This allows two powers of the $D$ decay to be reserved for decay in the split displacement $|k-t|/N^6$.

For $k,n-k\ge n/8$, [BinomialAtom](BinomialAtom.lean) and [KernelCost](KernelCost.lean) bound each tilted binomial atom by $256/N^7$. The map $(i,j)\mapsto(i-j,i+j)$ is injective. Two summable square tails on the integer lattice cost at most $(4N^3)(4N^5)$ together. If either tape is shorter, the separation of the target from the endpoints forces large $|D|$ deterministically. This covers even $k=0,n$.

[Decay.tail](Decay.lean) therefore bounds the sum of absolute values over all ordered words at split $k$ by
$$
\frac{B}{N^6}\left(1+\frac{|k-t|}{N^6}\right)^{-2},
\quad B=2097152\cdot64(97/\epsilon)^6 e^{36}.
$$

## Adaptive score

[GridDecode](GridDecode.lean) uses $\lfloor N^6/10^6\rfloor+1$ groups of $64N^2+1$ targets. The targets fill consecutive points of spacing $N^6$ starting at $\lfloor n/3\rfloor+1$. The central bias of group $g$, numbered from zero, is
$$
q_g=\tfrac12-\tfrac{3}{4N}+\frac{64g}{N^7}.
$$
The biases within the group differ by $1/(2N^9)$ and straddle $q_g$. Three decisions are certified by a backward induction.

1. The first $\lfloor n/4\rfloor$ tosses use coin one. At most one group has positive quadratic credit at the pilot boundary. Thus the credits for all groups can be summed before the pilot.
2. For each group, force prefixes leaving $256N^6$ positions of slack on either side of the target interval. Round the empirical total toward the group bias on the fine grid. [Decode.chooseBias and Decode.tilt](Decode.lean) show that the rounded bias gives at least the likelihood of the central bias, and $|X+Y|\le N^5$ at this boundary.
3. [Steering.steer](Steering.lean) chooses further tosses keeping the terminal drift in $[-1,1+c_p]$ on the useful paths. For a chosen reference point $(x,y)$ the conditional mean of the new squared error $(X-x)^2+(Y-y)^2$ under the auxiliary bias increases by $p(1-p)$ per step. A lower bound on continuation values follows from this identity, with negative credit allowed away from the useful region. No independence of the final tape lengths is assumed.

The score used here is the maximum absolute packet value at each leaf, restricted to leaves with a head on both tapes. The initial Bellman value is at least $9/80$ times the number of groups. [Assembly.select](Assembly.lean) fixes one global sign per packet using finite averaging, after fixing a tree attaining that value. For each leaf the average absolute signed sum is at least the largest summand in absolute value. The fixed cost is controlled simultaneously by the triangle inequality and the separated-target square-tail sum, at most four.

## Return to probability laws

[Realize](Realize.lean) cancels the two single-coordinate margins by inclusion and exclusion at zero heads. Useful leaves do not change. [Score.transfer](Score.lean) proves that the correction costs at most a factor four for each fixed split. Vandermonde interpolation on $n+1$ nodes per coordinate followed by common positive background and normalization yields two probability laws with identical marginals. All signed differences acquire one common positive factor, and a positive adaptive score implies a positive fixed denominator.

The large-budget witness in [Decay.lower](Decay.lean) has factor $c_0 n^{6/7}$ with $c_0=(1/20000000)/(32B)$. For the remaining budgets, an all-heads table followed by correction supplies an eligible pair. Fixed schedules are allowed adaptively, so factor one is always feasible. [Gap.allBudgets](Gap.lean) takes $c=\min(c_0,1/(1000^{14})^{6/7})$. One pair and one policy work against every fixed split at that budget. The small constant and large threshold are explicit proof choices, with no claim of optimality.
