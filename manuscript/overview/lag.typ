#import "layout.typ": *
#let title = "A certified round trip for transient square-root impact"
#show: paper.with(title)
#set text(size:14pt)
#set par(leading:.88em,spacing:1.08em)
#block(above:0pt,below:12pt)[
  #set par(leading:4pt,justify:false)
  #text(size:22pt,weight:"bold",fill:dark)[A certified round trip for transient\ square-root impact]
  #v(6pt)
  #text(font:sans,weight:"bold",size:10.7pt)[Cheng Qian] #h(10pt)
  #fine[AI-generated research    /    Preprint]
]
#tag[Abstract][We give a lower bound for the common slippage threshold in Ritter’s transient model. An exact test on 131,072 cells verifies balance, costs and a strict inequality for a pair of averaged signals. It uses four products of three integers, after encoding the inputs in base $2^384$. We transfer this inequality to continuous rates by a quantitative bound on the singular part of the kernel. Four explicit rates give strict negative costs with specified margins. Lean checks the integral estimates, the finite certificate and the transfer.]

= 1. Problem and result
In units with horizon, impact coefficient and reference speed all one, write $R(x)=op("sgn")(x)sqrt(abs(x))$. For a continuous real trading rate $v$ on $[0,1]$ with $integral v = 0$, put
$ I(v)&=integral_0^1 v(t) integral_0^t (t-u)^(-1/4) R(v(u)) dif u dif t, \
  D(v)&=integral_0^1 (v(t)^2 + abs(v(t))) dif t, quad C_s (v)=I(v)+s D(v). $
Write $s_∗$ for the least $s≥0$ giving $C_s≥0$ on all such round trips. Indeed the admissible fees form a closed upper ray. The two kernel marginals are bounded by $4/3$, so $2 abs(x y)≤x^2+y^2$ gives $abs(I)≤2D/3$.

#band[#tag[Theorem 1][The common threshold satisfies
$ s_∗> tau := 0.02459461718255. $
One explicit continuous round trip has cost strictly less than $-1.6 dot 10^(-16)$ for every $0≤s≤tau$.]]

The certificate actually gives $s_∗>0.02459461718255046$. The small reserve over $tau$ pays for the continuous construction at $s=tau$. No optimality of the example is asserted.
#mapping[Impact.Ritter.lag_lower and Impact.Ritter.lag_edge. The latter displays the signed square root, the triangular integral and the two slippage terms directly.]

#pagebreak()
#top[02    /    A FINITE CERTIFICATE][2. Separate averages for the two signals]
Number $N$ equal cells by $0,…,N-1$. A cell $i$ specifies two nonnegative root speeds $a_i/R_0,b_i/R_0$ and the fraction $u_i/M$ assigned to the positive direction. Here $a_i,b_i,u_i$ are integers with $0≤u_i≤M$. Suppress $i$ at first and define
$ x^+ &= u a^2, quad x^- = (M-u)b^2, \
  z^+ &= u a, quad z^- = (M-u)b, \
  e&=u a^4+(M-u)b^4+R_0^2 (x^++x^-). $
The mean rate and mean signed square root on that cell are
$ X=(x^+-x^-)/(M R_0^2), quad Z=(z^+-z^-)/(M R_0). $
Taking the signed square root of $X$ would in general give a different answer from $Z$. This distinction is essential to the construction.

= Averaged impact
Extend the kernel by zero on nonpositive arguments. Denote the integral over the rectangle of current cell $i$ and earlier cell $j$ by $W_(i j)$. A double primitive of the kernel is $P(t)=(16/21) max(t,0)^(7/4)$. Integrating twice gives $W_(i j)=0$ if $j>i$. Otherwise put $d=i-j$ and obtain
$ W_(i j)=P((d+1)/N)-2 P(d/N)+P((d-1)/N). $
At $d=0$ this integrates precisely the causal triangle, including the singularity in the sense of a Lebesgue integral.

#band[#tag[Lemma 2][Set $tau'=0.02459461718255046$. The data in §§3–4 satisfy
$ sum_i X_i =0, quad D_0 := (sum_i e_i)/(N M R_0^4) ≥ 2/5, \
 J := sum_(i,j) W_(i j) X_i Z_j, quad J + tau' D_0 < 0. $]]
We first verify this finite statement. Section 5 then explains why using separate averages is legitimate for an inequality about continuous rates.
#mapping[Impact.Kernel gives the rectangle formula. Lag.balanced, Lag.budget, Lag.exposure and Lag.valid prove the finite test for arbitrary accepted input.]

#pagebreak()
#top[03    /    OUTWARD BOUNDS][3. Checking the weights and putting signs back]
Set $H=2^94$. For $0≤d≤N$ use an integer $p_d$ satisfying
$ (21 p_d)^4 N^7 ≤ (16 H)^4 d^7 ≤ (21(p_d+1))^4 N^7. $
All terms are nonnegative, hence $p_d ≤ H P(d/N) ≤ p_d+1$. Set $p_(-1)=0$. For lag $d$ define
$ l_d=p_(d+1)+p_(d-1)-2p_d-2, quad h_d=l_d+4. $
The data check $l_d≥0$. By taking the lower approximations on positive terms and the upper ones on subtracted terms, we get $l_d ≤ H W_(i j)≤h_d$. The reverse choices give the upper bound. Both inequalities hold also if a corner is exactly zero. The checker permits independent approximations in different rows, with the same inequalities. For the supplied literals the secondary test also verifies equality of repeated approximations to the same corner.

= Signed products
For any three nonnegative integer lists of length $N$ write
$ U(x,z,w) = sum_(0≤j≤i<N) x_i z_j w_(i-j). $
Define positive and negative parts of the upper estimate by
$ A &= U(x^+, z^+,h)+U(x^-, z^-,h), \
  B &= U(x^+, z^-,l)+U(x^-, z^+,l). $
Expansion and nonnegativity give $H M^2 R_0^3 J ≤ A-B$. Thus, if $tau'=p/q$ with $q>0$, the last inequality in Lemma 2 follows from
#band[$ q N R_0 A+p H M sum_i e_i < q N R_0 B. $]

The integer checks also require $sum_i x_i^+ = sum_i x_i^-$ and $5 sum_i e_i ≥ 2 N M R_0^4$. There is no tolerance in the first equality. A floating-point vector with almost equal volumes could give the wrong answer if used without correction.

#mapping[Cert.Scale.corner_pow and checked. Lag.weight_interval treats future cells, zero lag and positive lags. Lag.pair chooses upper and lower integers according to the sign of each product.]

#pagebreak()
#top[04    /    THE LARGE FINITE SUM][4. One digit from a product of three integers]
For $C=2^384$ evaluate the following three polynomials at $C$.
$ sum_i x_i C^(N-1-i), quad sum_j z_j C^j, quad sum_k w_k C^k. $
Their product formally has a term of degree $N-1$ precisely when $j+k=i$. Summing that coefficient yields $U(x,z,w)$. The digits have no carry because, for all four products, we check
$ (sum_i (x_i^+ + x_i^-)) (sum_j (z_j^+ + z_j^-)) (sum_k h_k) < C. $
The left side bounds the sum of all coefficients of any one product. Thus division by $C^(N-1)$ followed by reduction modulo $C$ recovers the coefficient as a natural number. This is an application of classical Kronecker substitution. It avoids explicit iteration over all 8,590,000,128 causal pairs in each product.

= Reproducible certificate
Use $N=131072$, $R_0=10^8$, $M=14796672679864248477679616$. The input is the ordered list of literals in #raw("Impact/Lag/Part00.lean") through #raw("Part31.lean"). Each of the 32 files has 4096 cells. Each low-to-high 448-bit record contains $a_i,b_i$ in 32 bits apiece and $u_i,p_(i+1),p_i,p_(i-1)$ in 96 bits apiece. The Lean files are part of this proof. The checker reconstructs the sums and words in a binary tree. It compares the final integers exactly. All the tests on page 3 and the bound on carries pass, proving Lemma 2.

#band[As a separate arithmetic check, using signed coefficients in decimal base $10^120$, downward truncation of $N R_0 (B-A)/(H M sum e_i)$ to 25 digits after the point gives #text(weight:"bold")[0.0245946171825504675960239]. This is a one-sided estimate for one table. It gives no accuracy guarantee on $s_∗$.]

#mapping[Lag.digit, read_eq, account_append and Data.process_eq. Instance.check00 through check31 prove the 32 equalities to intermediate values and Instance.checking_reserve checks the stronger test. The separate decimal calculation is implemented in checks/lag.py.]

#pagebreak()
#top[05    /    RETURN TO CONTINUOUS TRADING][5. A quantitative averaging lemma]
Let $x,y$ be continuous on the unit interval and let $overline(x),overline(y)$ be their separate means on intervals of a partition of mesh at most $h$. Write $K(x,y)$ for the causal bilinear integral with integrand $x(t) y(u) (t-u)^(-1/4)$, and $F(h)=4h^(3/4)/3$.

#tag[Lemma 3][One has
$ abs(K(x,y)-K(overline(x),overline(y))) ≤ F(2h) integral_0^1 (x^2+y^2). $]
#tag[Proof][Write $G$ for the zero-extended kernel. On each rectangle of current cell $I$ and past cell $J$, replace the kernel by the constant $G(sup I-inf J)$ if $sup J≤inf I$, and by zero otherwise. Call this step kernel $L$. Away from endpoints one has $0≤L≤G(t-u)$. For $t-u>2h$, the two cells are ordered and $sup I-inf J ≤ t-u+2h$, giving $L≥G(t-u+2h)$. In fact for every *ordered* cell pair that last inequality holds.]

For fixed $t$, let $a$ be the left endpoint of its cell. On $0<u≤a$, $L≥G(t-u+2h)$. To see the full marginal bound without double counting the diagonal, sharpen this to $L≥G(t-u+h+(sup I-t))$. Integrating on $0<u≤a$ gives
$ integral L dif u ≥ F(sup I+h)-F(sup I-a+h) ≥ F(t)-F(2h). $
Reversing both time axes and interchanging the variables gives the column bound in the same way. Both marginals of the nonnegative remainder are thus at most $F(2h)$.

For example, the absolute value of the bilinear form of $G-L$ on $x,y$ is bounded by
$ 1/2 integral integral (G-L) (t,u) (x(t)^2+y(u)^2) dif u dif t
  ≤ (F(2h))/2 integral (x^2+y^2). $
The bilinear integral against $L$ depends only on the means. Bounding each of the two remaining integrals by $2 abs(x y)≤x^2+y^2$, and using the fact that taking cell means can only decrease the sum of squares under the integral, proves the claim. $square$

#mapping[Impact.Minorant and Impact.Estimate, especially Tiles.row_bound, Tiles.col_bound, Tiles.residual and Tiles.error. The singularity is retained in the integral throughout.]

#pagebreak()
#top[06    /    EXPLICIT NEGATIVE COSTS][6. Proof of Theorem 1]
Divide every cell into $n$ equal subcells. In each subcell set aside the initial fraction $u_i/M$ for buying and the rest for selling. Omit empty portions. On local time $a in [0,1]$ within a portion use the taper
$ f_r (a)=max(0,min(1,a/r,(1-a)/r)), quad 0<r<1/2. $
The rate on the buy portion is $(a_i f_r/R_0)^2$, and on the sell portion it is $-(b_i f_r/R_0)^2$. The rate vanishes at each join. Set $m_j=integral_0^1 f_r^j$, so that $1-2r≤m_j≤1$ for $j=1,2,4$. The subcell means of the rate and its signed square root are $m_2 X_i$ and $m_1 Z_i$. Consequently the path is balanced, its expense is at most $D_0$ and Lemma 3 gives
$ C_s (v) ≤ m_2 m_1 J + (s+F(2/(N n)))D_0. $
By Lemma 2 this last quantity is strictly negative at $s=tau'$ for sufficiently large finite $n$ and sufficiently small positive $r$. This proves the strict threshold inequality. For explicit rates choose parameters satisfying
$ F(2/(N n)) ≤ delta, quad delta+s+c ≤ (1-2r)^2 tau'. $
Then $C_s (v)< -c D_0≤-2c/5$. The first test uses only $(2/(N n))^3 ≤ (3 delta/4)^4$.
#set text(size:11.8pt)
#table(columns:(1fr,1fr,1fr,1fr,1.6fr),fill:(x,y)=>if calc.even(y){wash},
 [$n$],[$r$],[$delta$],[$c$],[$s$],
 [8],[$10^(-4)$],[$6.85 dot 10^(-5)$],[$1.6 dot 10^(-5)$],[0.0245],
 [1000],[$10^(-5)$],[$1.84 dot 10^(-6)$],[$1.75 dot 10^(-6)$],[0.02459],
 [$10^15$],[$10^(-14)$],[$2 dot 10^(-15)$],[$4.5 dot 10^(-14)$],[0.0245946171825],
 [$10^18$],[$10^(-16)$],[$2 dot 10^(-17)$],[$4 dot 10^(-16)$],[0.02459461718255])
#set text(size:14pt)
All entries satisfy the two rational tests. The last row gives the explicit witness at $s=tau$. Its cost is nondecreasing in $s$, so the same bound holds for all smaller nonnegative fees. $square$

#mapping[Impact.Tiles.playback_spec and Impact.Lag.trade_bound. The main project contains edgePath. See Impact.lean in the Lag-Threshold supplement for shortPath, mediumPath and longPath in Impact.Lag.Instance. Use checks/lag.py for exact point evaluation.]

#pagebreak()
#top[07    /    VERIFICATION AND SCOPE][7. What is being certified]
= Selection of data
Numerical optimization used the quotient $-J/(2 sqrt(S_4 S_2))$ with $S_4$ and $S_2$ the averaged fourth and second powers of the root speeds. Successively finer equal grids used previous solutions as starting values. The numerical calculations employed floating-point convolution. They need not find an optimum. They only supply inputs.

We rounded the two root speeds to multiples of $10^(-8)$ and the buy fractions to multiples of $2^(-30)$. If the uncorrected integer volume discrepancy is $E$, choose a mixed cell $j$ with adequate room. Multiply every duration numerator and its common denominator by $a_j^2+b_j^2$ and subtract $E$ from the new numerator of cell $j$. The discrepancy becomes zero. The checker verifies admissibility and balance on the resulting literals.

= Proof boundary
The input is bundled with Lean 4.24.0 source and a pinned mathlib dependency. The #raw("eval%") elaborator proposes intermediate records. Each equality to the corresponding checked expression has a separate proof using #raw("decide +kernel"). The external optimizer, the secondary Python test, the typeset presentation and the human interpretation of the financial model lie outside the formal proof. No priority or independent peer review is claimed.

= References and disclosure
#ref("https://www.mdpi.com/3043-2405/1/1/2")[G. Ritter (2026), Price Manipulation Theorems for Nonlinear Transient Impact Models, #emph[Investment] 1(1), 2.] Section 3.4 gives the normalized threshold problem, a scale-invariant criterion, exact cell integrals and the original bounds. The example here addresses the transient kernel. The permanent model has its own solution in that article.

#ref("https://fredrikj.net/fdoc/html/algorithms/polynomials/kronecker.html")[FLINT, Kronecker substitution.] Background on recovering polynomial coefficients from integer products.

OpenAI Codex generated this mathematical work, numerical search, code, formalization and manuscript. Cheng Qian is the responsible submitter. The model excludes numerous real market constraints. The example is a test of that model.
#mapping[For the independent version use bash verify.sh inside Lag-Threshold. The main project uses checks/lean.sh. See README.md for the scope of each verification.]
