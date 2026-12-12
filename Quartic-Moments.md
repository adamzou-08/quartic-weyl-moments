# The eighth moment of a quartic Weyl sum via projective incidence

**Theorem 1.** Write $e(t)=\exp(2\pi i t)$. For integers $M\ge1$ put
$$F(\alpha)=\sum_{x=1}^M e(\alpha x^4),\qquad I_j(M)=\int_0^1 |F(\alpha)|^j\,d\alpha.$$
For each $\varepsilon>0$ the following bounds hold with constants depending only on $\varepsilon$.
$$I_8(M)\ll_\varepsilon M^{44/9+\varepsilon},\qquad I_6(M)\ll_\varepsilon M^{31/9+\varepsilon}. \tag{1}$$
The first estimate saves $1/9$ in the exponent over Hua's lemma [1, 2]. The argument uses a translated-box estimate obtained by counting lines in a projective plane. It concerns the full interval with unit coefficients. The stronger conditional estimate in [3] plays no part in the proof.

## 1. Prime shifts and the mean of the square sum

Below $\lesssim$ allows a factor $C_\varepsilon M^\varepsilon$ for every $\varepsilon>0$. Set $Q_h(x)=(x+h)^4-x^4$. If $x^4-y^4=n\ne0$, the sign of $x-y$ is known and $|x-y|$ divides $|n|$. For each positive gap $h$, $Q_h$ is strictly increasing. Thus the multiplicity is at most $\tau(|n|)$, where $\tau$ counts positive divisors. The zero coefficient of $|F|^2$ is $M$ and all coefficients sum to $M^2$. Parseval and the divisor bound give $I_4\lesssim M^2$.

Let $P\ge32768$ be an integer with $P^9\le M$. Let $\mathcal P$ consist of the primes in $[P,2P]$, $R=\lfloor M/P\rfloor$ and $W=\sum_{p\in\mathcal P}1/p$. We use $W\gg1/\log P$. An elementary verification is given below. Sums over $g$ run from $1$ to $R$. Define
$$D_h=\sum_{1\le x\le M-h}e(\alpha Q_h(x)),\quad S_g=\sum_{p\in\mathcal P}D_{gp},\quad V=\sum_g |S_g|^2,\quad H=\sum_g\int_0^1|S_g|^4\,d\alpha. \tag{2}$$
In the expansion of the squares of the sums over residue classes, each positive gap is $gp$ for some $1\le g\le R$. Cauchy–Schwarz over classes modulo $p$ gives $|F|^2/p\le M+2\operatorname{Re}\sum_g D_{gp}$. Sum over $p$, square and use $\#\mathcal P\le2P$ and $|\sum_g S_g|^2\le RV$ to obtain
$$|F|^4\le (32/W^2)(P^2M^2+RV). \tag{3}$$
**Proposition 2.** With the parameters above,
$$I_8\lesssim RM^4+R^2H. \tag{4}$$
**Prime weight.** For $P\ge4$, the central binomial coefficient satisfies
$$4^P/P\le \binom{2P}{P}\le(2P)^{\sqrt{2P}}4^{2P/3}(2P)^{\#\mathcal P}.$$
The lower bound follows by induction from $P=4$. For the upper bound each prime contributes a factor at most $2P$. Above $\sqrt{2P}$ the exponent is at most one. Primes in $(2P/3,P)$ do not contribute. Use $\prod_{p\le y}p\le4^y$ for the remaining small primes. Taking logarithms gives $\#\mathcal P\gg P/\log P$ for large $P$, and $W\ge\#\mathcal P/(2P)$. The explicit threshold is checked in DyadicPrimes.lean.

---

## 2. Centring and the cubic count

**Proof of (4).** For fixed $g$, the gap $gp$ determines $p$. Every frequency of $S_g$ is a positive difference of fourth powers. Its multiplicity is $\lesssim1$ by page 1. There are at most $2PM$ terms, so $\bar V=\int_0^1 V\lesssim RPM\le M^2$ up to the divisor loss. If $n\ne0$ occurs in $|S_g|^2$, then $g\mid n$ and $|n|\le M^4$. Writing $a_g(n)$ for its coefficient, Parseval and Cauchy–Schwarz give
$$\int_0^1(V-\bar V)^2=\sum_{n\ne0}\left|\sum_g a_g(n)\right|^2\le\max_{1\le m\le M^4}\tau(m)\sum_{g,n}|a_g(n)|^2\lesssim H.$$
Put $x=|F|^4$, $b=(32/W^2)(P^2M^2+R\bar V)$ and $c=32R/W^2$. Multiply (3) by $x$ and use $2xc(V-\bar V)\le x^2+c^2(V-\bar V)^2$. We get $I_8\le2bI_4+c^2\int_0^1(V-\bar V)^2$. Since $P^2\le R$, this proves (4).

**Exceptional tuples.** Expanding $H$ gives ordered prime tuples. A tuple is exceptional if
$$\sum_{i=1}^4\delta_i p_i^4=0\quad\text{for some }\delta\in\{-1,1\}^4. \tag{5}$$
For each sign pattern, orthogonality and Hölder bound this number by the fourth moment of the sum over $\mathcal P$, which is $\lesssim P^2$ by the same gap argument. There are sixteen patterns, and signs in (5) may differ from those in the moment. For $h>0$, a positive difference $Q_h(y+k)-Q_h(y)$ determines at most one $y$ for each positive divisor $k$ of that difference, by strict convexity. Negative differences reverse the pair and the zero frequency costs at most $M$. Thus $\int_0^1|D_h|^4\lesssim M^2$. For a fixed prime tuple and $g$, orthogonality identifies its contribution with
$$\int_0^1 D_{gp_1} D_{gp_2}\overline{D_{gp_3} D_{gp_4}}\,d\alpha.$$
Hölder bounds this by $\lesssim M^2$. Summing over $g$ and the exceptional tuples gives $\lesssim RP^2M^2$.

**The other tuples.** Put $a=(p_1,p_2,-p_3,-p_4)$, $C(z)=\sum_i a_i z_i^3$ and $L(z)=\sum_i a_i^3 z_i$. Use the identity
$$2Q_h(x)=h\big((2x+h)^3+h^2(2x+h)\big). \tag{6}$$
For $z_i=2x_i+gp_i$ the equality of frequencies becomes, after division by $g$,
$$C(z)+g^2L(z)=0. \tag{7}$$
The tuple and $(z,g)$ recover every $x_i$. We may drop parity and enlarge the range.

**Proposition 3.** For each nonexceptional tuple the number $J(a)$ of solutions of (7) with $1\le z_i\le2M$ and $1\le g\le R$ satisfies, uniformly,
$$J(a)\lesssim M^3/P^3+M^2P^6. \tag{8}$$

---

## 3. Integral coordinates on each level

The vector $h=(a_i^3)_i$ is primitive. Indeed, at least two of the primes differ, since four identical primes satisfy (5). Choose $u\in\mathbb Z^4$ with $L(u)=1$ and an integral basis matrix $B$ for $\Lambda=\ker L\cap\mathbb Z^4$. The decomposition $z=L(z)u+Bx$ is unique with $x\in\mathbb Z^3$, so $(B,u)$ is unimodular and $B$ has an integral left inverse. The height of $u$ above the real span of $\Lambda$ is $1/\|h\|_2$. Consequently
$$D=\det(B^{\mathsf T}B)=\sum_i a_i^6,\qquad P^6\le D\le256P^6.$$

**Choice of basis.** We give the reduction argument to specify the constants used below. Write the Gram matrix as
$$B^{\mathsf T}B=\begin{pmatrix}a&d&e\\d&b&f\\e&f&c\end{pmatrix},\qquad A=ab-d^2,\qquad A'=ac-e^2,$$
where $a$ here denotes a scalar. Minimise the positive integer $aA$ among integral bases. Adding multiples of the first column to the second, then of the second and first to the third, preserves $a,A$. By nearest-integer reduction we can impose
$$|2d|\le a,\qquad |2(af-de)|\le A,\qquad |2e|\le a.$$
Indeed, adding the second column to the third changes $af-de$ by $A$ and adding the first leaves it fixed. Swapping the first two columns, or the last two, at the minimum gives $a\le b$ and $A\le A'$. Hence $ab\le2A$ and $ac\le2A'$, since $d^2,e^2\le a^2/4$ and $A\ge3a^2/4$. Now $aD=AA'-(af-de)^2\ge3AA'/4$. In particular $abc\le8D$.

**Width.** Denote the squared column lengths by $s_i$. Hadamard's inequality gives $D\le\prod_i s_i\le8D$. Fix $t=L(z)$ and write $f(x)=C(Bx)$, returning to the original notation. Then $t\mid C(z)-f(x)$, including equality at $t=0$. On each nonempty level pick one point $z_0$ with coordinates $c_t$ in this chart. For $v=x-c_t$, replacing column $i$ of $B$ by $Bv=z-z_0$ multiplies the Gram determinant by $v_i^2$. Hadamard gives
$$v_i^2s_i\le8\|z-z_0\|_2^2\le512 M^2.$$
Take $X_i$ maximal with $X_i^2s_i\le2048M^2$. Since $s_i\le2048P^6$ and $P^3\le M$, these are positive integers. With $T=64MP^3$ we have
$$2|v_i|\le X_i\le T,\qquad |t|\le T,\qquad V_X=X_1X_2X_3\le10^6 M^3/P^3.$$
The last bound follows by multiplying the three inequalities $X_i^2s_i\le2048M^2$ and using $\prod_i s_i\ge P^6$. Empty levels may use an arbitrary centre.

---

## 4. No line on the reduced cubic

For a nonexceptional tuple define
$$E=6\left(\prod_{i=1}^4p_i\right)\prod_{\delta\in\{-1,1\}^4}\left|\sum_{i=1}^4\delta_i p_i^4\right|.$$
Thus $1\le E\le 6(2P)^4(4(2P)^4)^{16}$. Fix a prime $r\nmid E$ and work over $\mathbb F_r$. The coefficients $a_i$ and $6$ are units. Because $B$ has an integral left inverse, its reduction identifies $\mathbb F_r^3$ with the kernel of $L$. We show directly that the cubic $f=C\circ B$ has at most three zeros on any projective line.

**Two pivots.** Suppose a line were contained in $f=0$. Its image under $B$ is a two-dimensional vector space on which both $C$ and $L$ vanish. Choose two independent coordinate functionals on that space. After permuting the four coordinates and their coefficients we obtain a basis
$$u=(1,0,x,y),\qquad v=(0,1,z,w).$$
Denote the permuted coefficients by $a,b,c,d$. Evaluating $C$ on $u,v,u+v,u-v$ gives
$$a+cx^3+dy^3=b+cz^3+dw^3=0,$$
$$cx^2z+dy^2w=cxz^2+dyw^2=0.$$
The last two expressions come from taking sums and differences and dividing by $6$.

**Forced pairs.** Multiply the first mixed equation by $w$ and subtract $y$ times the second to get $cxz(xw-yz)=0$. If $xz\ne0$, the last two coordinates of $v$ are $z/x$ times those of $u$. The first mixed equation then gives $(z/x)(cx^3+dy^3)=0$, contrary to $a\ne0$. Hence $xz=0$, and the first mixed equation gives $yw=0$. Each of $u,v$ needs a nonzero entry in its last two coordinates, so after a possible interchange we have $y=z=0$.

Now $L(u)=C(u)=0$ gives $a^3=-c^3x$ and $a=-cx^3$. Cubing the first equality and using the second yields $a^9=ac^8$, hence $a^8=c^8$. Likewise $b^8=d^8$. The factorisation $(a^4-c^4)(a^4+c^4)=0$ and its analogue for $b,d$ give equal or opposite fourth powers in each pair. Choosing signs to cancel the two pairs contradicts $r\nmid E$.

**Line intersections.** Each projective line therefore contains a point where $f$ is nonzero. Take that point as the direction at infinity on the line. The remaining zeros are roots of a nonzero polynomial in one variable of degree at most three. This proves the required bound over the base field, including the possibility that the projective cubic has no rational points.

---

## 5. A bound from point–line incidence

Let $r\nmid E$ be prime. On pairs $x,y$ of integral triples consider kernels evaluated at $w=x-y$ modulo $r$. Let $A_r$ be the indicator of $f(w)=0$, $\Delta_r$ the indicator of $w=0$, and $\mathbf 1$ the constant kernel. Write $B\succeq_{\pm}A$ if both $B+A$ and $B-A$ are Gram kernels, meaning finite sums of terms $c\,v(x)v(y)$ with $c\ge0$ and real $v$.

**Local estimate.** We claim
$$B_r=10r\Delta_r+(10/r)\mathbf 1\succeq_{\pm}A_r. \tag{9}$$
Index the $r^2+r+1$ projective lines by $\ell$ and choose a linear form $m_\ell$ representing each. Put $E_\ell(x,y)=1_{m_\ell(x)=m_\ell(y)}$, with equality taken modulo $r$, and $K_\ell=rE_\ell-\mathbf 1$. The lines are the projective classes of nonzero linear forms. There are $(r^3-1)/(r-1)$ of them. The equality kernel $\Delta_r$ is a sum of outer products of residue class indicators. Each $K_\ell$ is also Gram because
$$K_\ell(x,y)=\frac1r\sum_{j\in\mathbb F_r}\big(r1_{m_\ell(x)=j}-1\big)\big(r1_{m_\ell(y)=j}-1\big).$$
Let $U$ be the number of rational projective zeros of the cubic, and $u_\ell$ the number on line $\ell$. The preceding page gives $0\le u_\ell\le3$. Counting incident pairs gives $\sum_\ell u_\ell=(r+1)U$. In particular $U\le3(r^2+r+1)/(r+1)\le6r$.

**The two counts.** For $w\ne0$ exactly $r+1$ lines contain $[w]$, since the forms vanishing there constitute a two-dimensional subspace. Every cubic point other than $[w]$ lies on a unique line through $[w]$. The point $[w]$ itself, when on the cubic, is counted $r+1$ times. At $w=0$ every line contributes. Hence, with constants interpreted as constant kernels,
$$\sum_\ell E_\ell=r+1+r^2\Delta_r,\qquad \sum_\ell u_\ell E_\ell=U+r\big(A_r+(U-1)\Delta_r\big).$$
It follows that $\sum_\ell K_\ell=r^3\Delta_r-1$ and $\sum_\ell u_\ell K_\ell=r^2 A_r+r^2(U-1)\Delta_r-U$. For either sign $s=\pm1$ this gives the identity
$$\begin{aligned}r^2(B_r+s A_r)={}& (10r+3+sU)\mathbf 1\\&+\big(7r^3+s r^2(1-U)\big)\Delta_r+\sum_\ell(3+s u_\ell)K_\ell .\end{aligned}$$
Every coefficient on the right is nonnegative, proving (9). This argument uses the incidence numbers alone. In particular, no estimate for the deviation of $U$ from $r+1$ is required.

**Products.** Pointwise products of Gram kernels are Gram by multiplying features. For example, $BD+AC$ is half the sum of $(B+A)(D+C)$ and $(B-A)(D-C)$. Reversing the signs on $C$ gives $BD-AC$. Thus two-sided domination passes to pointwise products, which allows the prime estimates to be combined.

---

## 6. A translated rectangular box

Let $b$ be positive, squarefree and coprime to $E$. For $q\mid b$, write $\Delta_q(x,y)=1_{x\equiv y\bmod q}$ with all three coordinates included. Let $A_b(x,y)=1_{b\mid f(x-y)}$. Multiplying (9) over $r\mid b$ and expanding gives
$$B_b=\frac{10^{\omega(b)}}{b}\sum_{q\mid b}q^2\Delta_q\succeq_{\pm}A_b, \tag{10}$$
where $\omega(b)$ counts distinct prime factors. The empty product for $b=1$ gives $A_1=B_1=\mathbf1$.

**Translation.** Let $\mathcal D=\prod_i\{0,\ldots,X_i-1\}$. Write $K[F,G]=\sum_{u,v\in\mathcal D}K(F(u),G(v))$. Take $F(u)=c+u$ and $G(u)=u$ for any $c\in\mathbb Z^3$. For a Gram kernel $K$,
$$2tK[F,G]\le K[F,F]+t^2 K[G,G]$$
by applying a square to each feature. Use $K=B_b+A_b$ with $t=1$ and $K=B_b-A_b$ with $t=-1$, then add. Translation invariance of $B_b$ gives $A_b[F,G]\le B_b[G,G]$. Indeed, the left side of the sum is $4A_b[F,G]$ and the right side is $2B_b[F,F]+2B_b[G,G]$. This cancellation uses both signs in (9).

**Triangular weights.** Let $N_b(c)$ count integral triples with $2|x_i-c_i|\le X_i$ and $b\mid f(x)$. Each such triple $x$ has $\prod_i(X_i-|x_i-c_i|)\ge V_X/8$ representations as $c+u-v$. For each $u_i$ at most $1+X_i/q$ choices of $v_i$ are congruent to it. Consequently
$$\frac{V_X}{8}N_b(c)\le B_b[G,G]\le \frac{10^{\omega(b)}}{b}\sum_{q\mid b}q^2 V_X\prod_i(1+X_i/q).$$
The finite calculation uses the following divisor sum, written in two ways by changing $q$ to $b/d$.
$$\mathcal C_b=\sum_{q\mid b}\frac{(X_1+q)(X_2+q)(X_3+q)}{bq}=\frac1{b^2}\sum_{d\mid b}d\prod_i(X_i+b/d).$$
To see how the boundary terms enter, expand an individual summand as
$$\frac{V_X}{bq}+\frac{X_1X_2+X_1X_3+X_2X_3}{b}+\frac{q(X_1+X_2+X_3)}{b}+\frac{q^2}{b}.$$
The first two terms total at most $4V_X/b$ because $q\ge1$ and $X_i\ge1$. The last two cost at most $X_1+X_2+X_3+b$ since $q\le b$. Thus
$$N_b(c)\le 8\,10^{\omega(b)}\mathcal C_b\le 8\,\tau(b)^5\big(4V_X/b+X_1+X_2+X_3+b\big). \tag{11}$$
We used $10^{\omega(b)}\le\tau(b)^4$. The bound holds for each centre, including centres depending on the slice and the modulus.

---

## 7. Summing the levels and finishing the proof

For $1\le n\le T$, define $b(n)=\prod_{r\mid n,\ r\nmid E}r$, with $r$ restricted to primes. This is a positive squarefree divisor of $n$. For a fixed $b=b(n)$ all prime factors of $n$ divide $Eb$. Choose any fixed integer $j\ge1$ and divide each exponent in $n$ by $j$ with remainder. Then
$$n=u v^j,\qquad u\mid(Eb)^j,\qquad v\le T^{1/j}.$$
The number of preimages of $b$ is at most $\tau((Eb)^j)(\lceil T^{1/j}\rceil+1)$. For any prescribed loss $M^\varepsilon$ first take $j$ sufficiently large, then use the divisor bound with a sufficiently small exponent. Since $T$ and $E$ are bounded by fixed powers of $M$, the multiplicity is $\lesssim1$. Hence $\sum_{n\le T}1/b(n)\lesssim 1$ by the harmonic sum.

**The nonzero levels.** For $t=\pm n$, the equation gives $t\mid C(z)$, so page 3 implies $b(n)\mid f(x)$. The triple $x$ and level $t$ recover $z$ and determine at most one positive $g$ through $g^2=-C(z)/t$. The two levels together contribute at most $N_{b(n)}(c_n)+N_{b(n)}(c_{-n})$.

**The zero level.** Here $C(z)=f(x)=0$. Each $x$ occurs in $N_{b(n)}(c_0)$ for every index $1\le n\le T$, even when moduli repeat. Each $x$ allows at most $R\le T$ shifts. Summing over indices retains all these shifts and gives
$$J(a)\le\sum_{n=1}^T\big(N_{b(n)}(c_n)+N_{b(n)}(c_{-n})+N_{b(n)}(c_0)\big).$$
Insert (11), use $X_i,b(n)\le T$ and the reciprocal sum above. We obtain $J(a)\lesssim V_X+T^2\ll M^3/P^3+M^2P^6$, as required in Proposition 3.

**Deduction of (1).** At most $(2P)^4$ tuples remain after removing the exceptional ones. Combining (8) with the bound on page 2 yields
$$H\lesssim RP^2M^2+P^4(M^3/P^3+M^2P^6)\ll PM^3+M^2P^{10}.$$
Using (4) and $R\le M/P$ gives
$$I_8(M)\lesssim M^5/P+M^4P^8.$$
Take $P=\lfloor M^{1/9}\rfloor$ for sufficiently large $M$. Both terms are $O(M^{44/9})$. The constant can absorb the remaining finitely many $M$. Finally $I_6^2\le I_4 I_8$ implies the second bound in (1), since $(2+44/9)/2=31/9$.

**Where the saving occurs.** The volume term contributes $V_X\sum_{n\le T}1/b(n)\lesssim V_X$ across all levels. The boundary terms contribute $T^2$. The two costs balance at $P^9=M$. Retaining the $b$ term in (11) and the repeated moduli at level zero is essential to this calculation.

---

## 8. Reading the formal proof

**Statement.** The file QuarticMoment.lean ends with the theorems `eighth_moment` and `sixth_moment` in the namespace Quartic.Moment. Both statements expand the sum and the integral in (1). The positive constant is chosen after $\varepsilon$ and before $M$. Neither statement takes an analytic estimate or a geometric construction as a hypothesis.

**Two intermediate checks.** `Quartic.Moment.uniform_four` in UniformFour.lean gives (4) for $32768\le P$ and $P^9\le M$. The finite form in EquationFour.lean uses $D=\max_{1\le m\le M^4}\tau(m)$ and $A=32/W^2$. Its bound is
$$I_8\le 2A(1+D)(1+2D)RM^4+A^2 D R^2 H.$$
`Quartic.PropThree.uniform_cubic` in UniformCubic.lean gives (8) for $P^3\le M$. It allows any finite set of positions with $|z_i|\le2M$ and any set of at most $64MP^3$ nonnegative shifts. CubicBound.lean supplies the explicit finite estimate. It constructs the plane and the lattice chart before applying the count. The level $L(z)=0$ is handled in Layer.lean, separately from the Fourier frequency $n=0$ in ShiftIntegral.lean.

**Passage to all lengths.** The main Lean proof combines the finite forms directly. It bounds mixed energies by applying $2uv\le u^2+v^2$ twice to multiplicities. A central binomial coefficient estimate gives $W\log P\ge(\log 4)/24$ for $P\ge32768$. For each fixed integer $j>0$, take $P=n^j$, $M=P^9$. For all sufficiently large $n$, the required divisor maxima and $32/W^2$ are at most $n$, and $T\le(n^{13})^j$, $T\le2^n$. The finite bounds yield
$$I_8(n^{9j})\le n^{44j+100}.$$
Orthogonality expresses $I_8$ as an ordered solution count and makes it nondecreasing in $M$. Take $j>100/(9\varepsilon)$ and round $M^{1/(9j)}$ upwards, allowing a fixed offset for the threshold. This proves the bound for all $M$.

**Status and provenance.** AI systems contributed substantially to the argument, exposition and Lean code. The squarefree grouping comes from an earlier project draft on progressions. The incidence proof replaces the prime-power and Poisson estimates of the original full-interval argument. The accompanying checks concern the formal statements. Priority and independent mathematical review remain open.

**References**

[1] T. D. Wooley, Analytic Number Theory: The Circle Method, Purdue lecture notes (2023), Lemma 4.1.

[2] K. Hughes and T. D. Wooley, Discrete restriction for $(x,x^3)$ and related topics, Int. Math. Res. Not. 2022 (20), 15612–15631, Theorem 4.1.

[3] M. Davidson and T. D. Wooley, Bombieri–Lang, Hypothesis $K^*$, and Waring's problem, Hexagon 2612.01182v1 (11 December 2026).
