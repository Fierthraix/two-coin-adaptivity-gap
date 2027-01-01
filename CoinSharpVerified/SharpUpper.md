# Sharp growth of the two-coin adaptivity gap

**Theorem.** In [Shannon Morris’s MO 515367](https://mathoverflow.net/questions/515367/how-large-is-the-adaptivity-gap-for-two-coin-mixtures-with-identical-marginals), there are absolute constants $0<c<C<\infty$ such that for every $n\ge2$,
$$
               c\,n^{6/7}\le C_n\le C\,n^{6/7}.
$$
The same pair of biases is used throughout one experiment. The supremum defining $C_n$ is over pairs of finite mixing laws on $[1/4,3/4]^2$ with equal corresponding coordinate marginals and positive best fixed-split total variation. The numerator is the best full adaptive transcript total variation. The [lower bound](SharpLower.md) constructs such laws for all sufficiently large $n$. For smaller budgets use one law uniform on the two endpoints of one diagonal and the other uniform on the two endpoints of the other. The probability of two initial heads when tossing each coin once differs by $1/8$. This gives a positive denominator, and any fixed policy is allowed adaptively. This paper proves the upper bound. In fact it does not require the equal marginals or the bias restriction.

### Organization

The count tables at adjacent splits satisfy a deletion equation. Freezing its coefficients on cubes reduces reconstruction to neighborhoods of the zero curves of a complex trigonometric polynomial in three frequencies. Policy mass estimates bound the reconstruction cost.

* At the ends of the curves, at small empirical rates, and for one family of regular arcs, an estimate of order $n^{5/6}$ with arbitrarily small power losses is enough. Sections 1–3 supply tools, §§4.1–4.3 and 5 give these estimates.
* For the critical regular arcs, §§4.4–4.6 work at the full spatial scale. Two consecutive powers of the deletion operator impose an exact cancellation across each frequency band. The gain applies both to a local policy estimate and to a count over all admissible empirical rates.

This is a written mathematical proof. The accompanying Lean verification covers specified parts of it.

## 1. Counts, localization and scales

Fix a deterministic policy. For the signed difference $\sigma$ of mixing laws put $B_{k,i}(a)=\binom ki a^i(1-a)^{k-i}$. At split $k,l=n-k$ form the signed count probabilities $\int B_{k,i}(a)B_{l,j}(b)\,d\sigma(a,b)$. Divide them by the maximum over splits of their $\ell^1$ norm to get $U(k,i,j)$. Let $h(k,i,j)$ be the fraction of pairs of ordered words with these counts that, used as tapes, cause the policy to finish at exactly these lengths. Extend both arrays by zero off the natural range. Every leaf with these counts has the same likelihood. Thus the ratio for this policy is exactly
$$
               \sum_{k,i,j} h(k,i,j)|U(k,i,j)|.
$$
Policy randomization averages over deterministic policies and cannot do better by convexity. Each split has $\sum_{i,j}|U|\le1$. In particular, $h\le1$ gives the crude bound $n+1$, sufficient for any bounded initial range of $n$. Uniform deletion gives
$$
 (1-i/k)U(k,i,j)+\tfrac{i+1}k U(k,i+1,j)
 =(1-j/(l+1))U(k-1,i,j)+\tfrac{j+1}{l+1}U(k-1,i,j+1).            \tag{1}
$$
This holds for all integer counts by zero extension, including $i=-1$ or $j=-1$.

Take $m\le\min(k,l)<2m$ in dyadic ranges, omitting $m<n^{6/7}$ at total cost $O(n^{6/7})$. Write
$$
 H=\sqrt m,\qquad P_0=2^{\lceil\delta\log_2 n\rceil},\qquad S=H/P_0
$$
for an arbitrarily small fixed $\delta>0$. The dyadic $m$ can be taken as $n/2^{i+1}$ for integers $i\ge0$, with the largest range including the midpoint. The notation $\lessapprox$ permits a factor $C_\delta P_0^C$ for an absolute exponent $C$, allowed to increase a fixed number of times. A logarithmic number of dyadic pieces in each of finitely many parameters is harmless in this notation. Errors $O_\delta(n^{-20})$ per cell or per kernel may be discarded. All polynomially many sums here involve at most $O(n^6)$ pairs of cells and polylogarithmically many charts. The parameter $\delta$ is chosen small enough at the end.

Partition the lattice into cubes of side $\lceil H\rceil$. In each active cube freeze rates $a=i/k,b=j/l$ at any admissible point. Complement and interchange tapes locally to arrange $0\le a\le b\le1/2$, allowing a fixed number of orientations. The resulting pieces have bounded overlap after any fixed enlargement by $O(H)$. The total mass in enlarged pieces is $O(m)$ by the split bound. Take $F=\chi U$ for a smooth cutoff equal to one on the piece and supported in a fixed enlargement, derivatives of order $r$ bounded by $C_r H^{-r}$. Use the constant operator
$$
 PF=(1-a)F(k,i,j)+aF(k,i+1,j)
 -(1-b)F(k-1,i,j)-b F(k-1,i,j+1).
$$
For each fixed positive integer $p$,
$$
                \|P^p F\|_1\le C_p H^{-p}\|U\|_{1,\mathrm{enlarged}}.      \tag{2}
$$
Indeed $PU$ on this neighborhood is a sum of translates of $U$ multiplied by coefficient errors from (1). They are $O(H^{-1})$ with differences of order $r\ge1$ bounded by $C_r H^{-1-r}$ since the denominators are $\gtrsim H^2$ there. Applying $P$ to a coefficient times a translate of $U$ either commutes it through to $U$ or takes a first difference of the coefficient. The discrete product rule proves (2) by induction. Fixed extra shifts are absorbed in the enlargement for large $n$. In particular the same proof gives $H^p |P^p F(z)|\le C_p\sum_{|u|\le C_p}|U(z+u)|$ pointwise on that enlargement and zero outside. Hence $H^p P^p F$ has absolute mass $O_p(1)$ per split in a cube, and $O_p(m)$ in all cubes together.

On the torus with frequencies $t,x,y$ for $k,i,j$ the symbol is
$$
 P=A_a(x)-e^{-it} A_b(y),\qquad A_u(x)=1-u+u e^{\mathrm i x}.
$$
Any bounded multiplier equal to one for $|P|\le 1/S$ reproduces $F$ to the stated precision. Indeed the error at any point is bounded by $C S^p\|P^p F\|_1$ by Fourier inversion. Take $p>30/\delta$. The same argument works on finite covers obtained by integer linear changes of coordinates, integrating with normalized Haar measure. The arrays can equivalently be embedded by zero extension in the enlarged lattice. The kernel $K$ of each piece of the multiplier is tested by
$$
                       \sum_{z\ {\rm in\ piece}} h(z)|K(z-z_0)|,           \tag{3}
$$
uniformly for source points $z_0$ in the enlargement. Multiply this cost by the source mass. One group of pieces in §4.6 will instead be summed first over all sources using the per-split mass bound.

## 2. Policy mass in strips

In a cube the drift-corrected coordinates are $i-ak,j-bl$. On any translated rectangle in these coordinates of widths $W_1,W_2$,
$$
 \sum h\lesssim (W_1+1+\sqrt{aH})(W_2+1+\sqrt{bH}).                \tag{4}
$$
More generally enlarge each coordinate by these errors and count lattice points using unit squares. The same argument applies to strips in their linear combinations.

To see this, take independent tapes of lengths $k_{\max},n-k_{\min}$ for the cube with independent biases uniform on $[0,1]$. The successful prefix events are disjoint and have probabilities $h/((k+1)(l+1))$. Given successful prefixes the remaining first-tape head count in $r=k_{\max}-k=O(H)$ positions is a binomial mixture with beta parameters $i+1,k-i+1$. Its mean is $r(i+1)/(k+2)=ra+O(1)$, and its variance is at most $r(i+1)(k+2+r)/(k+2)^2=O(1+aH)$. The second tape has the corresponding estimates. With conditional probability at least $1/2$, both errors are within sufficiently large constant multiples of the displayed widths. The two full totals are independently uniform, and the denominators at full length are at least those at the prefixes. This proves (4). It also works on a smaller box of side $L\le H$ with $H$ in the square roots replaced by $L$.

We need one sharper form when $a,b$ are bounded away from zero and one. In a box of side $L$ with $1\le L\le H$, if $|a-b|\le C L^{-1/2}$, then
$$
                         \sum_{i+j=u} h(k,i,j)\lessapprox L                \tag{5}
$$
where all three coordinates vary in the box. Complementing one tape permits $i-j-k$ when $|a+b-1|\le C L^{-1/2}$.

Here are details of (5). Use the common prefix lengths $k_0=\min k,l_0=n-\max k$ and let $d=n-k_0-l_0\le L$ (or a fixed multiple). At each terminal triple, extra strings of lengths $r=k-k_0,d-r$ given the two counts are sampled without replacement from the two populations. Given the extra strings, prefix orders are uniform at the remaining counts. Replace the two extra strings by independent common-bias $a$ strings, retaining these conditional success probabilities and giving impossible tuples zero weight.

For an extra string of length $r$ from a population of size $k$ and rate $a'=i/k$, its ordered hypergeometric probability is at most $\exp(Cr^2/k)$ times its iid probability at $a'$, by the falling factorial denominator. Here $|a'-a|\lesssim L^{-1/2}$, also for the second rate. On counts within $\sqrt{C_1 L\log n}$ of $ra'$ the iid likelihood ratio to bias $a$ is at most $\exp(C+C\sqrt{C_1\log n})$ by Taylor expansion of the logs. The discarded probability is $O(n^{-25})$ for large $C_1$ by Hoeffding. Thus the replacement suffices up to the permitted factor.

For each pair of prefix counts $i_0,j_0$, draw their orders uniformly and use one pooled iid tape of length $d$ for the extra bits in chronological order, regardless of the requested coin. Every successful pair of extra strings corresponds bijectively to the bits consumed after the two individual prefix lengths, with the same probability. Discard a run needing more than $d$ extra bits. At fixed $i+j=u$ these successes cost at most $\Pr(\operatorname{Bin}(d,a)=u-i_0-j_0)$. There are $O(L)$ choices for $i_0$ and summing over $j_0$ costs at most one for each. This proves (5).

## 3. A transverse cutoff with a cancellation

We use a graph chart in three frequencies with parameter $r$ on an interval of length comparable to $J$, center $(r,g(r))$, and transverse frequencies $g(r)+B(r)u$ for a real invertible $2\times2$ matrix $B$. The coordinate $r$ may be a fixed rescaling of one frequency. Write $(p,z)$ for the dual displacement, so the phase is $\phi=pr+z\cdot g(r)$. Suppose $|\det B|\asymp V/J$ with bounded variation after dividing by this scale. Let
$$
 M=B^Tz,\qquad D=J^2 B^{-1}g'',\qquad |D|\gtrsim Q .
$$
Use a smooth real bump $\psi$ on $\mathbb R^2$ equal to one on a fixed disk covering the required low-symbol region and supported on a slightly larger disk. Choose a larger fixed shift length $L_0$ and the transverse profile
$$
          \psi(u)-\tfrac12[\psi(u+L_0 e)+\psi(u-L_0 e)],\qquad e=D/|D|.
$$
Thus the profile is still one on the required disk. The charts below are separated from other branches by enough transverse widths to accommodate the shifts, taking the constants in the core cutoffs large. When $Q<1$ use the plain bump. Multiply by a smooth longitudinal cutoff of variation $O(1)$.

After exact transverse integration the kernel has amplitude proportional to
$$
        |\det B|\widehat\psi(M)(1-\cos(L_0 e\cdot M)).
$$
For $Q\ge1$ its absolute value is at most $C(V/J)\min(1,J^2|\phi''|/Q)$ since $e\cdot M=J^2\phi''/|D|$. In all our charts the amplitude has total variation $O(V/J)$, and $\phi'$ has a bounded number of monotonicity intervals. Therefore
$$
                       |K|\lesssim V(1+Q)^{-1/2}.                         \tag{6}
$$
Indeed on $|J\phi'|\le\sqrt Q$ integrate $|\phi''|$ on each monotonicity interval. On its complement use the first derivative bound by integration by parts. This takes care of possible vanishing of the phase curvature on special displacements.

For precision about uniformity, the entries of $M,e$, the normalized determinant and $\phi'$ used below are rational expressions and square roots of bounded degree in a half-angle coordinate on boundedly many intervals. Their number of monotonicity intervals is bounded absolutely. This follows by polynomial elimination for a derivative, or by taking a polynomial of minimal degree over the rational function field for that derivative and using its nonzero constant term unless it vanishes identically. The bounded degree follows from the fixed number of arithmetic and square-root operations, clearing denominators and factoring. In particular $e$ has bounded variation. For unbounded components of $M$ use $\int(1+|M_j|)^{-2}|M_j'|=O(1)$ and rapid decay of $\widehat\psi$ and its derivatives. This also controls differentiation of the cosine. These arguments give the claimed variation bound. The smooth longitudinal partitions have bounded rescaled derivatives to every fixed order.

A point can be ignored with error $O_\delta(n^{-20})$ if $|M|>P_0$ throughout a chart by transverse decay. Further spatial restrictions below use repeated integration by parts in the longitudinal direction. We specify the derivative bounds for these uses. Factors $P_0^C$ in support widths only cost the permitted losses in (4) and (5).

## 4. Rates away from zero

Assume $1/20\le a\le b\le1/2$. Use the coordinates $x_0=2i-k,y_0=2j-l$ and torus variables with phase
$$
  2Tk+(\pi/2+z+w)x_0+(\pi/2+z-w)y_0 .
$$
This linear part is an integer cover of the original frequency torus. In particular when using $T$ as parameter the transverse dual displacements are $X=x_0-y_0$, $Y=x_0+y_0$, always taken as differences from the source. Write $d=1-2a,e=1-2b$, $D=(d+e)/2,E=(d-e)/2$ and define $0\le\mu\le\lambda\le9/10$ by
$$
 d=\frac{\lambda+\mu}{1+\lambda\mu},\quad
 e=\frac{\lambda-\mu}{1-\lambda\mu},\quad
 D=\frac{\lambda(1-\mu^2)}{1-\lambda^2\mu^2},\quad
 E=\frac{\mu(1-\lambda^2)}{1-\lambda^2\mu^2}.
$$
For example take the hyperbolic tangents of the half sum and half difference of the inverse hyperbolic tangents of $d,e$. Up to the complex factor $-2e^{\mathrm i(\pi/2+z+w-T)}$ of modulus two the symbol, with $s=\sin T,c=\cos T$, is $R+\mathrm i I$ where
$$
 R=c\cos z\sin w-Ds\cos z\cos w+Es\sin z\sin w,\qquad
 I=s\sin z\cos w+Ec\cos z\cos w-Dc\sin z\sin w .
$$
This follows by writing $e^{-\mathrm i\xi}A_a(2\xi)=\cos\xi-\mathrm i d\sin\xi$ and similarly for $b$.

### 4.1. The small parameter ends

Set $h_0=C_*/\sqrt S$ with a sufficiently large fixed constant. For $|s|\lesssim h_0$, $|P|\le1/S$ implies
$$
             |\sin w|\lesssim h_0\quad\text{or}\quad |\cos z|\lesssim h_0
$$
since the equation for $R$ implies $|\cos z\sin w|\lesssim h_0^2+h_0(|\cos z|+|\sin w|)$. When both are $O(h_0)$ use smooth product cutoffs of widths $h_0$ in $T,w,z$. The volume $O(h_0^3)$ times the box mass $O(h_0^{-2})$ from (4), allowing the permitted tails, costs $\lessapprox h_0$. For $|\sin w|\lesssim h_0$, $|\cos z|\asymp r\gg h_0$, use product cutoffs of widths $h_0,h_0,r$ in $T,w,z$. Here $E\lesssim h_0/r$ by $I$. Write $L=1/h_0$. The dual widths are $O(L)$ in $k,X$ and $O(1/r)$ in $Y$. If $r\le L^{-1/2}$, (4) in this box costs $\lessapprox L/r$ in mass because the drift in $Y$ is $O(EL)$ and the extra standard deviations are $O(\sqrt L)$. If $r\ge L^{-1/2}$, apply (5) and sum over $O(1/r)$ planes to get the same estimate. When allowing spatial tails enlarged by $P_0$, subdivide into $O(P_0^3)$ original boxes before applying (5). Thus the weighted cost is $\lessapprox h_0$. For $|\cos z|\lesssim h_0$, $|\sin w|\asymp r\gg h_0$ the same proof uses $D\lesssim h_0/r$ and the planes $X=\text{constant}$ after complementing a tape. These cutoffs can be taken as a smooth dyadic partition in the larger coordinate times a plateau on the smaller one, including a central square. Equivalently split each of $|\cos z|,|\sin w|$ into the core and dyadic ranges and retain every product meeting the low-symbol set. The bounds just proved apply with fixed enlargements of all widths. All product kernels decay rapidly beyond the stated scales by smoothness. The end $|c|\lesssim h_0$ follows by interchanging $D,E$ and replacing $(T,w,z)$ by $(\pi/2-T,-z,-w)$, with $X,Y$ interchanged up to sign.

### 4.2. Two regular graphs

On the remaining intervals $|sc|\gtrsim h_0$, the exact roots modulo $\pi$ in each spatial frequency are
$$
 (\cos w,\sin w)\parallel(c,\lambda s),\quad
 (\cos z,\sin z)\parallel(s,-\mu c)                                  \tag{7}
$$
and the second pair with vectors $(\lambda c,s),(\mu s,-c)$. Indeed the determinant of the map from $(\cos z,\sin z)$ to $(R,I)$ at fixed $w$ is
$$
 -\frac{1-\mu^2}{1-\lambda^2\mu^2}
 (c\sin w-\lambda s\cos w)(\lambda c\sin w-s\cos w).
$$
Substitution checks the two pairs. The two linear factors have normals of determinant $(1-\lambda^2)sc$. In particular the derivative of this determinant function at either root in $w$ has size comparable to $|sc|$. Whenever $|P|\le 1/S$, the determinant is $O(1/S)$, and its derivative still has size $\gtrsim|sc|$. For example the determinant as a function of $w$ is a constant plus a sinusoid of frequency two, so the squared derivative differs from its value at a zero by $O(1/S)$. At such a point the Jacobian determinant in $w,z$ differs from that derivative by $O(1/S)$, by differentiating the determinant of the two columns $(R,I)$ and $\partial_z(R,I)$.

Consequently there is a root within $O(1/(S|sc|))$. Indeed the inverse Jacobian has norm $O(1/|sc|)$ and the second derivatives are bounded. The map subtracting the initial inverse Jacobian times the two equations contracts on a ball of a sufficiently large constant times this radius, since $S|sc|^2$ is sufficiently large. Taylor expansion at the root shows the point lies within bounded transverse coordinates for
$$
                 B=S^{-1}\mathcal J^{-1},\quad
                 \mathcal J=\partial_{w,z}(R,I)\ \text{at the root}.
$$
This uses $S/(S|sc|)^2=O(1)$. The two roots are separated by $\gtrsim |sc|$ from the determinant of their first vectors. The second branch becomes (7) by subtracting $\pi/2$ from each of $T,w,z$, which leaves the original angles equivalent up to periods and a quarter-turn in the centered symbol. More explicitly $R,I$ at the shifted arguments are $-I,R$ respectively. The end symmetry of §4.1 acts by $(-I,-R)$ and interchanges $\lambda,\mu$. On dual displacements it sends $(d_k,X,Y)$ to $(-d_k,-Y,-X)$, where $d_k$ is the split displacement. The drifts per split thus interchange with $D,E$. Simultaneous negation of the three angles negates all three displacements and sends $(R,I)$ to $(-R,I)$. Reflections and periods thus allow the following analysis of (7) for $0<T\le\pi/4$ with **either ordering** of $\lambda,\mu$. In doing so one may use smooth partitions overlapping a little past $\pi/4$.

Write $\tau\asymp T$ on a dyadic interval of length comparable to $\tau$, and $L=(c^2+\lambda^2s^2)^{1/2}$, $B_0=(s^2+\mu^2c^2)^{1/2}\asymp\tau+\mu$. At (7), with the displayed orientations,
$$
 \mathcal J=
 \begin{pmatrix}
 (1-E\mu)L s/B_0 & E\lambda s B_0/L\\
 D\mu c L/B_0 & (1-D\lambda)c B_0/L
 \end{pmatrix},
 \qquad |\det\mathcal J|\asymp\tau.                              \tag{8}
$$
The chart volume in (6) is $V\asymp S^{-2}$. The second derivatives of the two graph coordinates are
$$
 w''=2\lambda(1-\lambda^2)sc/L^4,\qquad
 z''=-2\mu(1-\mu^2)sc/B_0^4 .
$$

### 4.3. The arcs with $\tau<\mu$

Here (8) and $|\mathcal J^{-T}(X,Y)^t|\le P_0 S$ somewhere on the arc give
$$
       |Y|\lesssim P_0 S\mu,\qquad
       |X-(D/E)Y|\lesssim P_0 S\tau/\mu .
$$
For the first row the latter coefficient bound follows directly. For the second row subtract $D/E$ times the last entry from the first, using $E=\mu(1-D\lambda)$ and $B_0^2-\mu^2 L^2=(1-\lambda^2\mu^2)s^2$. The difference is $O(\tau^2/\mu^2)$. The indicated combination has zero drift because the drifts in $X,Y$ per split are $-2D,-2E$. Drift in $Y$ is $O(\mu H)$. Errors $O(\sqrt H/\mu)$ in the sheared coordinate and $O(\sqrt H)$ in $Y$ fit up to permitted losses since $\mu>\tau\gtrsim S^{-1/2}$. The shear has constant absolute determinant and enlarging by a unit square costs $O(1/\mu)$ in the sheared width. Thus (4) bounds the mass by $\lessapprox S^2\tau$.

In the second row of (8) applied to $(w'',z'')$, the ratio of the first term to the second in absolute value is $\lambda^2 B_0^2/L^2$, uniformly less than one since $L^2-\lambda^2 B_0^2=c^2(1-\lambda^2\mu^2)$, $\lambda\le9/10$ and $c$ stays bounded away from zero. The second term has size comparable to $\tau/\mu^2$. Therefore in (6) take $Q=S\tau^3/\mu^2$. The cost (3) is
$$
          \lessapprox \frac{\tau}{\sqrt{1+Q}}\lesssim S^{-1/3},
$$
by bounding the quotient by the minimum of $\tau$ and $1/\sqrt{S\tau}$.

### 4.4. Critical arcs and a cancellation using consecutive powers

Assume $\tau\ge\mu$. All estimates in §§4.4–4.6 have ordinary absolute constants, with **no** $P_0$ loss. Let $\tau=2^{-b'}$ with $b'\ge0$, using boundedly many smooth intervals per scale, and write $g=(w_0,z_0)$ for the chosen branch. The matrix $\mathcal J\,\mathrm{diag}(1,\tau^{-1})$ and its inverse are uniformly bounded by (8). All their derivatives in $\theta=T/\tau$ of any fixed order are bounded as well. Indeed $L\asymp1$, $B_0/\tau\asymp1$, and $s/\tau,c,\mu/\tau$ and the normalized formulas in (8) have bounded derivatives. From (7), for every fixed $j\ge1$,
$$
 |\partial_\theta^j w_0|\lesssim_j\lambda\tau,\qquad
 |\partial_\theta^j z_0|\lesssim_j\mu/\tau .
$$
For the second derivatives we have the more precise estimate
$$
 \left|v_0\right|\asymp q_0:=\max(\lambda\tau^3,\mu),\qquad
 v_0=(\partial_\theta^2 w_0,\tau\,\partial_\theta^2 z_0).
$$
All derivatives of $v_0$ are $O_j(q_0)$, directly from the displayed second derivative formulas after (8). Choose the unit direction $e=v_0/|v_0|$ when $q_0>0$, and any fixed unit vector otherwise. This is smooth with uniform derivative bounds on the arc.

For dyadic $1\le r\le P_0$ put
$$
 u=\frac H r(w-w_0,\tau(z-z_0)),\qquad Z=\frac H r P.
$$
Here $P$ is the original complex symbol pulled back to the chart. At $r=P_0$ a fixed disk in $u$ covers the required region by §4.2 and the normalized matrix bounds. Take a smooth compactly supported plateau $\chi$ equal to one on that disk. At $r=1$ use $\psi(u)=\chi(u)$, and on $r>1$ use $\psi(u)=\chi(u)-\chi(2u)$. They telescope to the outer plateau. Multiply by the common longitudinal partition. At neighboring charts each such prescription is one on the required set around its branch, with disjoint transverse supports for distinct roots.

The following construction is exact even for the nonlinear symbol. On a fixed disk containing the supports, $Z$ has a real-linear part in $u$ with both singular values bounded above and below. Its remainder and all mixed derivatives of any fixed orders in $\theta,u$ are
$$
                     O_j\left(\frac r{H\tau^2}\right).
$$
Indeed the linear part is obtained from the normalized Jacobian by a rotation or reflection and scaling by two. Apply Taylor's integral formula to the smooth symbol at $g$, using zero constant term, the bounds on the derivatives of $g$, and $r/(H\tau)\lesssim1$. The remainder is as small in $C^1$ as needed by taking $C_*$ large in the lower threshold for $\tau$. All fixed support radii here are chosen before this last enlargement. Thus $|Z|\gtrsim |u|$ on the disk.

Set $p=0$ at $r=1$ and $p=4$ otherwise, and put $f=\psi/Z^p$, extended by zero around the origin when $p>0$. Write $u=s'e+t'e^\perp$ and fix a smooth nonnegative compact bump $\varphi$ of integral one in the $s'$ coordinate. Define
$$
 C_1(s',t')=\varphi'(s')\,
 \frac{\int_{\mathbb R} f(s,t')\,ds}{\int_{\mathbb R} Z(s,t')\varphi'(s)\,ds},
 \qquad B_1=f-Z C_1 .
$$
Use this formula on a fixed interval containing the projected support of $f$ in its interior, setting $C_1=0$ outside. Take the disk for the Taylor estimate large enough for this rectangle as well. By integration by parts the denominator is minus the average of $\partial_{s'} Z$, within a small error of minus the linear map applied to $e$. It is bounded away from zero. Consequently both profiles are smooth and compactly supported with uniform bounds on all mixed derivatives, also in the unrotated $u$ coordinates. They satisfy
$$
   \psi= Z^p B_1 + Z^{p+1} C_1,\qquad
   \int B_1(s',t')\,ds'=\int C_1(s',t')\,ds'=0.                  \tag{9}
$$
Although these individual profiles may extend beyond one annulus, their recombined multiplier is the exact initial one. Each acts on a source array $(H/r)^jP^jF$, $j=p,p+1$. By (2) and its pointwise form, each costs a factor at most $C r^{-p}$ in total and per-split absolute mass relative to the original bounds.

### 4.5. Kernel estimate at full scale

Let $M=4^a$ for the least integer $a\ge0$ with
$$
        M\ge\max(\tau^{-2}, H\lambda\tau, H\mu/\tau^2).
$$
Thus $b'\le a$ and $1+H q_0\asymp M\tau^2$. Here $a$ denotes only the scale index, distinct from the frozen bias. For the two profiles in (9), with $d_k$ the split displacement, the kernels satisfy
$$
 |K|\lesssim\frac{r^{5/2}}{H^2\,\tau\sqrt M}
 (1+|X|/H+|Y|/(H\tau))^{-5}
 (1+\tau |d_k|/M)^{-2}.                                      \tag{10}
$$
To see this, remove the factor $r^2/H^2$ from the volume and perform the transverse integration. The dual variable is the constant vector $W=(r/H)(X,Y/\tau)$. The remaining phase up to signs and constants is
$$
      \Phi=2d_k\tau\theta+Xw_0+Yz_0.
$$
By smooth compact support the amplitude and any fixed number of $\theta$ derivatives are $O_N((1+|W|)^{-N})$ for every $N$. The amplitude itself also admits the extra factor $\min(1,|W\cdot e|)$ by the cancellation in (9). Indeed its transverse Fourier transform vanishes on the perpendicular line, and the first transverse frequency derivatives have the same rapid decay within distance one of $W$.

Write $Q=H q_0/r$. For $Q\ge1$ we have $|W\cdot e|\lesssim|\Phi''|/Q$ and $\Phi'$ has boundedly many monotonicity intervals as in §3. Splitting where $|\Phi'|\le\sqrt Q$ gives the gain $Q^{-1/2}$ with arbitrary spatial decay by the proof of (6). For $Q<1$ use the direct bound. In both cases the resulting factor $(1+Q)^{-1/2}$ is at most $C\sqrt r/(\tau\sqrt M)$.

For $|d_k|\tau\lesssim (1+|W|)M$, two powers of the rapid spatial decay give the last factor in (10). Beyond this range with a sufficiently large threshold constant, the linear derivative dominates. All positive-order derivatives of the remaining phase are $O_j(|W|(H/r)(\lambda\tau+\mu))=O_j(|W|M)$. Three integrations by parts therefore give a bound $C_N(1+|W|)^{-N}(|d_k|\tau)^{-3}$ before restoring the volume. This suffices since $M\ge1$, $\tau\le1$ and $|d_k|\tau\gtrsim M$. Replacing $|W|$ by the smaller spatial scale in (10) completes the proof.

### 4.6. Two counts with no logarithmic loss

For fixed $M$ let $T_M$ be the total upper estimate obtained by summing absolute kernel contributions times $h$ and absolute source weights over the whole dyadic split range and all critical charts of this $M$. We prove
$$
 T_M\lesssim m/\sqrt M,\qquad
 T_M\lesssim(n/m)M^3 .                                       \tag{11}
$$

**Local estimate.** For each source, sum the spatial weight in (10) against $h$ in the cube. On $|X|\le A H,\ |Y|\le A H\tau$ for $A\ge1$, (4) gives mass $O(A^2 H^2\tau)$. Indeed the drifts are $O(H)$ and $O(\mu H)$ respectively, and $\sqrt H\le C H\tau$ since $\tau\gtrsim S^{-1/2}$. The change from the two drift-corrected counts to these two coordinates has constant nonzero determinant. Summing dyadic $A$ gives $O(H^2\tau)$. For a fixed cube, branch and symmetry, only a bounded number of $\tau$ give the same $M$. At least one of the three defining monomials lies in $(M/4,M]$ and each has nonzero power of $\tau$. Hence by (2), (9) and bounded overlap, the total for this $r$ is at most
$$
                C r^{5/2-p}\,m/\sqrt M .
$$
The dyadic $r$ sum converges since $p=4$ except at $r=1$.

**Global estimate.** For fixed $M,\tau$, the frozen rates lie in the image of
$$
          0\le\lambda\le M/(H\tau),\qquad
          0\le\mu\le M\tau^2/H
$$
after intersection with $[0,9/10]^2$, under boundedly many Lipschitz maps into the rate square by §4 and the tape symmetries. The terminal empirical rates differ from the frozen ones by $O(1/H)$. Cover these rates by
$O((1+M/\tau)(1+M\tau^2))=O(M^2\tau)$ squares of side $O(1/H)$ since $M\ge\tau^{-2}$. All rates are bounded away from zero and one.

Each such square over the entire dyadic split range costs $O(n)$ in total $h$ mass. Suppose $k\asymp m,l\asymp n$ or exchange the tapes. Use a grid of biases with spacings $1/\sqrt m,1/\sqrt n$ using $O(1+\sqrt n/H)$ pairs per square. The nearest pair gives binomial product mass $\gtrsim1/\sqrt{mn}$ by Stirling. At that bias pair the successful events on independent tapes are disjoint. Sum over grid points to get the claim, fixing the tape orientation separately.

At a terminal point only boundedly many charts occur for the fixed $M,\tau,r$. By the per-split bound following (9), summing source weights against the last factor in (10) costs $O(r^{-p}M/\tau)$. Thus the global cost at these scales is at most
$$
 C n M^2\tau\cdot r^{-p}(M/\tau)\cdot
       \frac{r^{5/2}}{H^2\tau\sqrt M}
  = C r^{5/2-p}\frac nm M^3\,\frac1{\tau\sqrt M}.
$$
In particular the curvature gain has been retained in this count too. The sum over $b'=0,\ldots,a$ of $1/(\tau\sqrt M)=2^{b'-a}$ is less than two. Summing $r$ gives the second bound of (11).

For $M=4^a$ the two bounds are constant multiples of $m2^{-a}$ and $(n/m)2^{6a}$. They meet at $2^a=(m^2/n)^{1/7}$. Sum the latter up to this threshold and the former above it, both geometric, to obtain
$$
                  \sum_M T_M\lesssim n^{1/7}m^{5/7}.
$$

## 5. A rate near zero

Assume $0\le a<1/20$, $a\le b\le1/2$ and return to the original frequencies $t,x,y$. Write
$$
 A=aS,\quad B=bS,\qquad
 p^2=\frac{a(1-a)}{b(1-b)},\qquad q^2=1-p^2 .
$$
The quotient is needed only for $A$ larger than a fixed constant. On $|P|\le1/S$ both complex factors have modulus bounded below, since $|A_a|\ge9/10$. Write $\phi_u=\arg A_u$ locally. Comparison of squared moduli and phases gives
$$
 \left| \sin^2(y/2)-p^2\sin^2(x/2)\right|\lesssim 1/B,\qquad
 |t-\phi_b(y)+\phi_a(x)|\lesssim 1/S                                  \tag{12}
$$
with the angular distance modulo $2\pi$. In this section $k,i,j$ inside phase expressions denote displacements from the source. Write $v=\sin(x/2)$ for $0\le x\le2\pi$, $r=|\cos(x/2)|$ and $W\asymp\sqrt{1-p^2 v^2}\asymp\max(q,r)$.

### 5.1. Cores and regular charts

If $A$ is bounded use all $x$, with $y$ of width $O((1+B)^{-1/2})$ about zero and $t-by$ of width $O(1/S)$, with a large enough plateau. Indeed $|y|\lesssim B^{-1/2}$ if $B$ is large, and $\phi_b(y)-by=O(by^2)$ there. For bounded $B$ use all $y$ and $t$ near zero. This also treats $b=0$. The frequency volume is $O(1/(S\sqrt{1+B}))$, the dual widths in $i-ak,j+bk$ are $O(1),O(\sqrt{1+B})$ up to fixed or permitted factors, and (4) gives cost $\lessapprox S^{-1}$. Here and below dual widths describe translates since these are displacements.

For large $A$ choose a large fixed constant $C_*$ for the following core cutoffs. On $v\lesssim C_*/\sqrt A$ use widths $O(A^{-1/2}),O(B^{-1/2}),O(S^{-1})$ in $x,y,t+ax-by$ about zero by (12). The same argument gives cost $\lessapprox S^{-1}$. For $q,r\lesssim C_*/\sqrt A$, both angles are within $O(A^{-1/2})$ of $\pi$, $B\asymp A$, and $b-a=O(1/S)$. Use the two angular widths $O(A^{-1/2})$ and width $O(1/S)$ in
$$
              t-\phi_b'(\pi)(y-\pi)+\phi_a'(\pi)(x-\pi)
$$
about zero, using $\phi_a(\pi)=\phi_b(\pi)=0$ and second derivatives $O(a),O(b)$ here. The volume is $O(1/(S A))$. In physical space $i-ak$ has width $O(A)$ while $i+j$ has width $O(\sqrt A)$, since $\phi_b'(\pi)-\phi_a'(\pi)=O(1/S)$. The sum drift over the cube is $O(H/S)$. Using (4) gives cost $\lessapprox \sqrt A/S$.

On the rest use dyadic charts of $x$ of length $J\asymp vW$, with $v,W$ comparable to their respective values at the center. Near zero these are dyadic $v$. Near $\pi$ use dyadic $r$ until $r\asymp q$, merging the part $r\lesssim q$ into boundedly many charts of length comparable to $q$. Fixed thresholds may be enlarged by fixed factors in the overlapping smooth partitions. In particular $A v^2 W^2$ is larger than a sufficiently large constant. Put
$$
 y_0=\pm2\arcsin(pv),\quad t_0=\phi_b(y_0)-\phi_a(x),\qquad
 \eta=(\sqrt{AB}\,vW)^{-1}.
$$
Use the linear transverse coordinates
$$
              y=y_0+\eta u_1,\qquad
              t=t_0+\phi_b'(y_0)\eta u_1+u_2/S.                        \tag{13}
$$
By (12), $y$ lies within $O(\eta)$ of one of these roots. Indeed $|\sin(y/2)|$ differs from $pv$ by $O(1/(Bpv))$ and the inverse half-sine derivative is $O(1/W)$ since $B W^2$ is large. The second-order phase error is $O(b\eta^2)=O(1/S)$ since $S b\eta^2=1/(A v^2W^2)$. Thus bounded transverse coordinates suffice. The branch separation is $\gtrsim pv W$, larger than $\eta$ by a factor comparable to $A v^2W^2$. One can take $C_*$ large enough for the shifted cutoffs of §3. Use a partition of unity in $x$ including the cores, so that in the overlaps both prescriptions reproduce the required set.

Here $V\asymp J\eta/S=1/(S\sqrt{AB})$. The normalized curvature in §3 is the norm of
$$
          J^2\big(y_0''/\eta,\ S[t_0''-\phi_b'(y_0)y_0'']\big).
$$
The formulas needed for lower bounds are
$$
 \begin{aligned}
 y_0'&=\pm p\cos(x/2)/\sqrt{1-p^2v^2},\qquad
 y_0''=\mp p q^2 v/(2(1-p^2 v^2)^{3/2}),\\
 M(x)&=\frac{2a(1-a)v^2}{1-4a(1-a)v^2},\\
 \phi_a'(x)&=a-(1-2a)M(x),\qquad
 \phi_b'(y_0)=b-(1-2b)M(x),\\
 t_0''-\phi_b'(y_0)y_0''&=M'(x)[(1-2a)-(1-2b)y_0'] .
 \end{aligned}                                                       \tag{14}
$$
In particular $|M'|\asymp a v r$. These follow by differentiation. With $\eta$ fixed per chart, all rescaled derivatives of $y_0'$ are $O_j(p)$, of $y_0''$ are $O_j(pq^2v/W^3)$, and of $M'$ are $O_j(av W)$, using $J\partial_x$ and ordinary zeroth order bounds. These estimates follow directly since the denominator $1-p^2v^2\asymp W^2$ has rescaled derivatives $O_j(W^2)$. If $r\gtrsim q$ and $y_0'>0$, $1-y_0'$ has rescaled derivatives of size $O_j(q^2/W^2)$ by rationalizing, and $b-a\lesssim a q^2$ when $q$ is small.

### 5.2. Physical restrictions

Restrict to $|k|\lesssim P_0 S$ since both points lie in the enlarged cube. In (13) the physical transverse vector is
$$
               (\eta(j+k\phi_b'(y_0)),\, k/S).
$$
We may restrict to
$$
  |j+k\phi_b'(y_0)|\lesssim P_0\sqrt{AB}\,vW,\qquad
  |i-k\phi_a'(x)|\lessapprox A vW                                      \tag{15}
$$
at the chart center. In the second and later physical width restrictions, $\lessapprox$ means a large enough absolute power of $P_0$ suffices. For the first restriction use transverse decay and the variation $O(av^2 W^2)$ of $M$ along the chart. The first coordinate of the transverse vector then has rescaled derivatives of positive order $O_j(P_0)$ by (14). For the second use the longitudinal phase derivative
$$
           i-k\phi_a'(x)+(j+k\phi_b'(y_0))y_0'.
$$
Apart from the constant $i-k\phi_a'$ evaluated at the chart center, this expression and all its rescaled derivatives are $O_j(P_0 A vW)$ by (14), since $p\sqrt{AB}\asymp A$. The amplitude has rescaled derivatives of order $j$ costing at most $C_j P_0^{Cj}$ times its original scale. Indeed the unit curvature vector has bounded rescaled derivatives whenever used, as seen from (14) and the case bounds below. Since $J A v W\gtrsim1$, repeated integration by parts proves (15) outside a negligible tail.

For $q$ small, $r\gtrsim q$ and $y_0'>0$, one further has
$$
            |i+j|\lessapprox A q^2/W^2+1/J.                            \tag{16}
$$
Indeed write the phase derivative as $i+j+j(y_0'-1)+kt_0'$. The last two terms and their rescaled derivatives are $O_j(P_0 A q^2/W^2)$ by (14), (15) and $|j|\lesssim P_0 A$ up to a fixed constant. This proves (16) by the same integration argument.

### 5.3. Costs

Here are the bounds used in (6). The middle column bounds the product of $V$ and the allowed $h$ mass up to permitted losses. The last column is a lower scale for normalized curvature. Use fixed overlapping regimes, for example split $q$ at $1/10$ and $v$ at $9/10$, with $r\lesssim q$ including $r\le 2q$. When $r\gtrsim q$ in the last two rows stay on one side of $\pi$.

| Region | Volume times mass | $Q$ |
|---|---|---|
| $q$ bounded below | $a v^2$ | $A v^4$ |
| $q$ small, $v\le 9/10$, $y_0'<0$ | $a v^2$ | $A v^3$ |
| Same, $y_0'>0$ | $a v\min(v,q^2+A^{-1/2})$ | $A q^2 v^3$ |
| $q$ small, $v\ge9/10$, $r\lesssim q$ | $aW$ | $A W^2$ |
| $q$ small, $v\ge9/10$, $r\gtrsim q$, $y_0'<0$ | $a W$ | $A W^3$ |
| Same, $y_0'>0$ | $a\min(W,q^2/W^2+A^{-1/2})$ | $Aq^2$ |

To verify the middle column, (15) gives widths $A v,\sqrt{AB}v$ in $i-ak,j+bk$ because $M=O(av^2)$. These dominate the standard deviation widths up to permitted factors. For small $q$ we have $B\asymp A$. Near $\pi$, (15) gives width $AW$ for $i+j$ since $|\phi_b'(y_0)-\phi_a'(x)|\lesssim a q^2$, and $AW\gtrsim\sqrt A$. Use (4) in the two coordinates $i-ak,i+j$, adding drift $O((b-a)H)$ to the latter width. On the positive derivative branches also use (16), broadening by $O(\sqrt{AH/S})$. The term $1/J$ is $O(\sqrt A)$. Multiplication by $V$ gives the displayed results.

For curvature the first component in (14) contributes size $\asymp A q^2 v^4$ after normalization. The second contributes
$$
        \asymp A v^3 W^2 r\, |(1-2a)-(1-2b)y_0'|.
$$
This gives the table. In the first and fourth rows the first component alone suffices, in the second and fifth use the second component, and in the third and sixth use $1-y_0'\asymp q^2/W^2$. When $q=0$ and $y_0'=1$ use no curvature gain. To see the claimed smoothness of the unit vector, each nonzero component and its rescaled derivatives are bounded by a constant times the maximum component scale, by (14). This holds across $r=0$ in the fourth row since $r=O(W)$ and $AW^3\lesssim A q^2$ there. In the first row the second component can exceed the first near $v=0$, but for $v$ small the second then has size comparable to $A v^3$ since $p$ is bounded away from one. This gives the same derivative conclusion.

Divide each middle entry by $\sqrt{1+Q}$. Every result is $O(a A^{-1/3})=O(S^{-1/3})$. For example use $(1+Q)^{-1/2}\le Q^{-1/3}$ for positive $Q$ and $\min(W,q^2/W^2)\le q^{2/3}$ in the last row. For $q=0$ the added $A^{-1/2}$ term suffices in the positive-derivative rows. This completes the small-rate estimate.

## 6. Conclusion

The costs outside §§4.4–4.6 are at most $\lessapprox S^{-1/3}$ per unit of absolute source mass, giving $\lessapprox m^{5/6}$ per split range. The implicit powers of $P_0$ are absolute. In detail, smoothness orders in integration by parts and (2) can depend on $\delta$ but only their constants do so in the final bound. In a tail argument with order-$j$ rescaled derivatives costing $C_j P_0^{Cj}$, enlarging the physical width by $P_0^{C+1}$ gives $O_j(P_0^{-j})$. All support enlargements and dyadic sums therefore cost at most $C_\delta n^{C'\delta}$ with $C'$ independent of $\delta$. Choose $\delta>0$ so small that $5/6+C'\delta<6/7$. Inside §§4.4–4.6 the bound is $O(n^{1/7}m^{5/7})$ with no loss. Both estimates sum geometrically in dyadic $m$ to $O(n^{6/7})$. Adding the omitted splits gives the stated upper bound. Together with [the packet construction](SharpLower.md) this determines the order up to absolute constant factors. It does not determine a limiting constant.
