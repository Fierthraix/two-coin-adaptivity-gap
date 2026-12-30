# A two-frequency lower bound for the adaptive two-coin gap

For [Morris's question, MO 515367](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals), the construction gives $C_n\ge c_0 n^{6/7}$ for an absolute $c_0>0$ and all sufficiently large integers $n$. The asymptotic estimate is analytical. The matching estimate is in [SharpUpper.md](SharpUpper.md). [PacketSigns.lean](PacketSigns.lean) checks sign selection on any finite set of leaves, the drift identity and interval control for binary increments given endpoint bounds. The proof of the favorable tape event and the integral estimates are written below.

For a polynomial functional define its score on a deterministic policy as the sum of its absolute values on the leaves' likelihood polynomials. For a fixed split this is the sum over all pairs of ordered words of the prescribed lengths. The ratio of scores for a difference of mixing laws is exactly the transcript total variation ratio, since the factors $1/2$ cancel. We first work with complex evaluations, using an auxiliary real coin law for estimates. Section 5 constructs the required genuine mixtures.

## 1. Parameters and a small complex correction

Throughout the proof implicit constants are independent of $n$ and of the packet. Set $N=n^{1/14}$, which need not be an integer. A packet has a target $k_*\in[n/3,n/2]$ and an auxiliary common head probability $a$ with
$$
  1/N\le d=1-2a\le2/N,\qquad c=2a/d,\qquad \nu=c+2a\asymp N .
$$
Take a small absolute $\epsilon>0$, put $\tau=\epsilon N^{-3}u$, $\sigma=\epsilon N^{-5}v$, and set $F(s)=1-a-a e^{\mathrm i s}$. On $|u|,|v|\le 1$ choose $\theta$ by
$$
 \log\!\frac{F(\sigma-\theta)}{F(\sigma+\theta)}
       +2\mathrm i a\theta=\mathrm i\nu\tau .                 \tag{1}
$$
Use the branch given by subtracting the two logs normalized at zero. There is a solution with
$$
 \|\theta-\tau\|_{C^6}\le C\epsilon^2 N^{-7}.                 \tag{2}
$$
Indeed on $|s|\le c_1/N$ with a sufficiently small absolute $c_1$ we have an analytic expansion
$$
 \log(F(s)/d)=-\mathrm i a s/d+b_2s^2+R(s),
 \quad |b_2|\lesssim N^2,\qquad
 |R^{(j)}(s)|\lesssim N^3|s|^{3-j}\quad(j=0,1)
$$
by the power series on a slightly larger disk. For complex $|u|,|v|\le2$ and $|\theta|\le3\epsilon N^{-3}$, subtract $\mathrm i\nu\theta$ from the left in (1). The residual is $-4 b_2\sigma\theta+R(\sigma-\theta)-R(\sigma+\theta)$, of size $O(\epsilon^2N^{-6})$ with derivative in $\theta$ of size $O(\epsilon N^{-3})$. Subtract this residual divided by $\mathrm i\nu$ from $\tau$. This maps the indicated disk into itself and is a contraction for large $N$. The iterates converge uniformly to a holomorphic solution with displacement $O(\epsilon^2 N^{-7})$. Cauchy's estimates give (2).

## 2. A packet and its fixed-split score

Take a smooth nonnegative probability density $\psi$ supported compactly in $(-1,1)$, and write $d\omega=\psi(u)\psi(v)\,du\,dv$. Put $A=F(\sigma+\theta)$ and $B=F(\sigma-\theta)$. Use
$$
 L(f)=\int A^{k_*}B^{n-k_*}
 e^{-\mathrm i a[(2k_*-n)\theta+n\sigma]}
 f\left(\frac{-a e^{\mathrm i(\sigma+\theta)}}{A},
        \frac{-a e^{\mathrm i(\sigma-\theta)}}{B}\right)d\omega .
$$
For lengths $k,n-k$ and head counts $i,j$ define
$$
 \Delta=k-k_*,\quad X=i-j-a(2k-n),\quad U=i+j-an,\quad
 D=\nu\Delta+X=c\Delta+i-j-a(2k_*-n).
$$
The likelihood of a particular pair of ordered words is $f(p,q)=p^i(1-p)^{k-i}q^j(1-q)^{n-k-j}$. The two tail arguments are $(1-a)/A,(1-a)/B$. Substitution leaves a factor $(B/A)^\Delta$, so (1) gives exactly
$$
 L(f)=(-1)^{i+j} a^{i+j}(1-a)^{n-i-j} I,\qquad
 I=\int e^{\mathrm i(\tau D+\sigma U+(\theta-\tau)X)}\,d\omega .
$$
Thus for any deterministic policy the absolute score is $E_a |I|$ on independent Bernoulli tapes of common bias $a$. We claim that for a fixed split
$$
                E_a|I|\ \lesssim_\epsilon\
 N^{-6}(1+|\Delta|/N^6)^{-2}.                              \tag{3}
$$

Integrate by parts four times in $u$ and twice in $v$ against the two linear frequencies, omitting the integrations for each frequency below one. By (2) the differentiated amplitude is bounded by a constant times $\exp(C\epsilon^2|X|/N^7)$, increasing $C$ to absorb the degree-six polynomial. Hence
$$
 |I|\lesssim_\epsilon
 \frac{\exp(C\epsilon^2 |X|/N^7)}
 {(1+|D|/N^3)^4(1+|U|/N^5)^2}.
$$
For $n/4\le k\le 3n/4$, independence gives point probabilities at most
$C N^{-14}\exp[-c_2(X^2+U^2)/N^{14}]$. Indeed split each binomial into two halves. A deviation $v$ forces one half to deviate by at least $|v|/2$. Use Hoeffding's inequality for that half and the maximal atom bound $O(n^{-1/2})$ by Stirling for the other. The sum and difference transform preserves squared length up to a factor two.

Multiply the score by $(1+|\Delta|/N^6)^2\lesssim (1+|X|/N^7)^2(1+|D|/N^3)^2$. The exponential and polynomial in $X$ are absorbed by the Gaussian. The pair $(D,U)$ lies in a translate of the integer lattice with no repetitions. Summing the two remaining inverse-square weights costs $O(N^3 N^5)$, giving (3). Outside the central interval, $|D|\gtrsim N^{15}$ deterministically because $|X|\le n$. The exponential moment of $|X|/N^7$ is bounded for any fixed exponent by the subgaussian tail. The resulting $O_\epsilon(N^{-48})$ suffices.

## 3. Two stages of decoding

Take $G=\lfloor N^6/1000\rfloor$, $H=\lfloor N^2/100\rfloor$, $R=\lceil N^6\rceil$, and for $0\le g<G$, $0\le h<H$ choose
$$
 a_{g,h}=\tfrac12-N^{-1}+100gN^{-7}+hN^{-9},\qquad
 k_{g,h}=\lceil n/3\rceil+(gH+h)R .
$$
The bounds of §1 hold for large $N$. At each split, (3) sums to $O_\epsilon(N^{-6})$ over the entire family by the target spacing.

Use this deterministic policy, breaking ties by the least index.

1. Toss each coin $\lfloor n/4\rfloor$ times. Choose $g$ minimizing the distance of the first frequency to $a_{g,0}$.
2. For this group continue, first on coin one then on coin two, to lengths $k^\circ=k_{g,0}-100R$, $\ell^\circ=n-k_{g,H-1}-100R$. Both exceed the pilot lengths and leave $(H-1+200)R=O(N^8)$ draws. Choose $h$ by the nearest $a_{g,h}$ to the combined head frequency so far.
3. Use the selected packet. With $k$ the current first length and $i,j$ the current head counts, update $D=c(k-k_*)+i-j-a(2k_*-n)$ after every toss. If $D<0$ use the first coin, otherwise the second. The first adds $c$ or $1+c$, the second subtracts zero or one. The interval $[-1,1+c]$ is invariant, and any change of sign enters it.

## 4. Adaptive mass on the correct leaves

Fix a packet and use independent infinite tapes of its bias $a$. Consider the two pilots and two continuation blocks to its own group's prescribed lengths, whether or not the policy will decode correctly. The four blocks are independent and all have lengths comparable to $n$.

Require absolute deviations from the mean at most $N^7/100$ on each of the first three blocks. Require the fourth to bring the combined deviation within $N^5/20$ of zero. The first three events each have probability bounded below by a constant. Given their counts, the fourth has an interval of $\asymp N^5$ possibilities within $O(N^7)$ of its mean. Each has probability $\gtrsim N^{-7}$ by the uniform central binomial lower estimate from Stirling's formula. The joint probability is therefore $\gtrsim N^{-2}$. The first frequency differs from $a_{g,0}$ by less than $N^{-7}$, and the combined frequency differs from $a$ by less than $N^{-9}/4$. Both decodings succeed.

On each independent remaining tape require all partial sums of the centered bits up to $(H-1+200)R$ further draws to stay within $N^5/20$. This adds conditional failure probability $O(N^{-2})$ by Kolmogorov's maximal inequality. On the resulting event every completion has $|X|\le N^7/5$ and $|U|\le 3N^5/20$, and both coins have heads. If all the remaining draws use the first coin then $\Delta\ge100R$ and terminal $D>0$. If all use the second then $\Delta\le-100R$ and terminal $D<0$. Thus the actual rule enters the invariant interval, for otherwise it stays on one side and always uses the corresponding single coin, a contradiction.

By (2) the modulus of $\tau D+\sigma U+(\theta-\tau)X$ is bounded by $C(\epsilon N^{-2}+\epsilon+\epsilon^2)$ on these leaves. Choose $\epsilon$ small enough to get $\operatorname{Re}I\ge 9/10$. All that matters at the terminal leaf is correct decoding, both counts positive, and the stated bounds on $D,X,U$. Their joint probability is at least the probability of the tape event. These sets of good leaves are disjoint across packets and give absolute score $\gtrsim N^{-2}$ each for the real part of the corresponding functional.

## 5. Equal marginals and the ratio

Apply the real part of each functional to
$$
             f(p,q)-f(p,0)-f(0,q)+f(0,0).
$$
This kills every polynomial in either coordinate alone. It leaves good leaves unchanged since both head counts are positive. At a fixed split, each correction costs at most the original score. For example $q=0$ retains just the all-tails second word, and its likelihood reduces to the sum of the original likelihoods over all second words for the fixed first word. Use the triangle inequality. Thus the total fixed score costs at most a factor four.

Sum the corrected functionals with independent uniform signs. On each good leaf average just over the associated packet's sign. The inequality $(|x+y|+|x-y|)/2\ge |y|$ shows that the expected absolute contribution dominates the designated packet's absolute contribution. Hence some deterministic choice gives adaptive score $\gtrsim GH N^{-2}\asymp N^6$. Every fixed score is $O(N^{-6})$.

The selected signed sum of real functionals also makes sense on all polynomials of degree at most $n$ separately in the two variables. Their values on ordered word probabilities obey both extension identities, since multiplying by the bias and by one minus that bias and adding preserves the polynomial. These are the coherence hypotheses used in [Realize.lean](Realize.lean).

Finally the summed real functional on polynomials of degree at most $n$ separately in each variable is represented by a signed grid measure. Take $n+1$ distinct real nodes in $[1/4,3/4]$ per axis and apply the functional to the products of the one-dimensional Lagrange basis polynomials to obtain the weights. Interpolation proves the identity. Each row and column sum is zero by the univariate cancellation. The adaptive score proves nonzero mass, and any leaf of nonzero value also occurs in its corresponding fixed split. The positive and negative parts have the same strictly positive total. Normalize both to probability laws. They have equal corresponding marginals and the common normalization cancels. The ratio is at least a constant times $N^{12}=n^{6/7}$.

[Realize.lean](Realize.lean) gives an equivalent normalization using a common positive background. If the grid weights are $w_{ij}$ and $b_{ij}=1+|w_{ij}|$, use the two laws $(b_{ij}\pm w_{ij})/\sum b_{ij}$. [Score.lean](Score.lean) checks the factor four, the adaptive comparison and positivity of the denominator. [Comparison.lean](Comparison.lean) applies the exact exponents conditional on the two packet score estimates. The analytic construction of the functionals and the tape estimates proving these inputs remain outside Lean.
