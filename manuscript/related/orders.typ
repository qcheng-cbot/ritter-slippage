#import "layout-Speed-Levels.typ": *
#let title = "Trading with finitely many speeds under transient square-root impact"
#show: paper.with(title)
#set text(size:13.65pt)
#set par(leading:.85em,spacing:1.06em)
#block(above:0pt,below:14pt)[
  #set par(leading:4pt,justify:false)
  #text(size:22pt,weight:"bold",fill:dark)[Trading with finitely many speeds under transient square-root impact]
  #v(5pt)
  #text(font:sans,weight:"bold",size:10.7pt)[Cheng Qian] #h(10pt)
  #fine[AI-generated research    /    Preprint]
]
#tag[Abstract][We study the cost of restricting round trips in a nonlinear execution model. Using at most $k$ distinct absolute rates lowers the critical common fee by exactly order $k^(-2)$, even with arbitrary switching times. With at most $n$ one-sided blocks the joint loss has order $n^(-3/4)+k^(-2)$. For the upper estimate it suffices to use equal time steps, a fixed list of rational rates and one balancing entry. For the converse we prove local quadratic growth at a terminal arc and show that a nearby rate has to approximate a curve crossing an interval of fixed height. We give an executable sequence of rational bounds on the unrestricted fee, with an explicit continuous negative-cost round trip below each lower bound. All results have accompanying Lean proofs.]

= 1. The problem
A signed trading rate $v$ on the unit interval is a round trip if $integral v=0$. Put $R(x)=op("sgn")(x)sqrt(abs(x))$, $j(z)=z abs(z)$, and write
$ K f(t)=integral_0^t (t-u)^(-1/4) f(u) dif u, quad cal(B)(f,g)=integral f K g. $
Define the impact cost $I(v)=cal(B)(v,R compose v)$ and
$ A=integral v^2, quad B=integral abs(v), quad D=A+B, quad C_s=I+s D. $
All integrals are Lebesgue integrals. The diagonal is immaterial. A common fee $s≥0$ is safe for a class of round trips if $C_s≥0$ on that class. The least such fee for continuous rates is $s_∗$. It is also the least for square-integrable rates. We ask how the fee changes with the number of speeds and with the number of reversals available to a trader.
#mapping[The exact integrals and quantifiers appear in #raw("checks/Audit.lean"). The problem is Ritter's normalized transient example. The bounds here are for the stated model alone.]

#pagebreak()
#top[RESULTS    /    TWO INDEPENDENT RESTRICTIONS][2. Speeds, directions and equal time steps]
Unless continuity is specified, a rate belongs to $L^2$. A restriction applies on a set of full measure. Count a speed by its magnitude, including zero if used for positive time. A rate has at most $n$ blocks if one can assign nondecreasing labels from $0,…,n-1$ so that any two rates with the same label have nonnegative product. Pauses and unused labels are allowed.

Let $s_(n,k)$ be the least safe fee with at most $n$ blocks and at most $k$ speeds. Let $s_(infinity,k)$ refer to the speed constraint alone. All budgets in this paper are positive integers. Safe fees form closed upper rays by intersection of the defining half-lines.

#band[
#tag[Theorem 1][With constants independent of both budgets,
$ s_∗-s_(n,k) asymp n^(-3/4)+k^(-2), quad s_∗-s_(infinity,k) asymp k^(-2). $
Both upper estimates hold with factor $2.1 dot 10^10$. The positive lower constants are existential.]
]
Here $a asymp b$ means that $c b≤a≤C b$ for absolute $c,C>0$. There is no asserted limit for the ratios. The speed restriction concerns measurable rates. A continuous rate with a finite range almost everywhere has a finite range everywhere by continuity and thus is constant.

For an explicit finite family, divide the day into $n$ equal slots. Require $sum x_i=0$, $abs(x_i)≤512$, and in all but possibly one slot
$ x_i in cal(L)_k = { plus.minus 512 (j/k)^4 : j=0,…,k }. $
The remaining rate is forced by balance. Let $T_(n,k)$ be the least safe fee for these step functions.

#tag[Theorem 2][The same two-sided order holds for $s_∗-T_(n,k)$. More precisely, its upper bound is
$ 1.2 dot 10^9 n^(-3/4) + 2.3 dot 10^9 k^(-2). $]
This ticket family uses at most $k+2$ distinct magnitudes. Its fixed grid and extra balancing slot matter for comparing the two theorems.
#mapping[#raw("Levels.combined"), #raw("Levels.pure_levels"), #raw("Levels.matched"), #raw("Orders.lower"). All names in this paper are relative to the namespace #raw("Impact").]

#pagebreak()
#top[RESULTS    /    EXACT VALUE BY RATIONAL BOUNDS][3. A finite test that returns a continuous rate]
A ticket specifies the exceptional slot and a letter of $cal(L)_k$ for every other slot. Replace an infeasible ticket by the zero vector. The count before removing duplicates is $n(2k+1)^(n-1)$. For a ticket $x$ let
$ Q(x)=max(0,-I(x)/D(x)), quad Q(0)=0. $
Thus $T_(n,k)=max_x Q(x)$. Replace each score by an explicit rational number within $1/p$, as detailed in §8, and maximize in lexicographic order on (score, rate list). Write $P$ for the winning score. The winning list is retained.

#band[
#tag[Theorem 3][For any positive integer $r$ let $n=r^8$, $k=r^3$, $p=r^6$ and use the winning score at these parameters. Then
$ L_r=P-2/p ≤ s_∗ ≤ P+3500000001/p=U_r. $
For every $0≤s<L_r$ a single continuous piecewise-linear rate computed from the winning list has cost strictly below zero. Its integral is zero, its magnitude is bounded by 512, and it has at most $n$ blocks.]
]
Consequently $s_∗=sup_(r≥1) L_r=inf_(r≥1) U_r$. Safety is equivalent to $s≥L_r$ for every $r$. The two bounds can be made monotone by taking running maxima and minima. The interval width is exactly $3500000003/r^6$ before that adjustment.

The algorithm supplies a modulus of convergence and witnesses. Its ticket count makes the general bound computationally expensive. For example, $r=2$ already gives $256 dot 17^255$ tickets. The continuous output ramps through additional speeds. Its block count survives the interpolation, while a finite speed count generally does not.

= Plan of proof
Sections 4–8 construct the finite approximation and the continuous output. Sections 9–15 prove a lower estimate that remains valid under unlimited switching. Section 16 combines the bounds.
#mapping[#raw("Orders.count"), #raw("Orders.test"), #raw("Ritter.direct_band"), #raw("Ritter.direct_exact"), #raw("Ritter.realize_bid"). The continuous evaluator is #raw("Ritter.continuousOrder"). Its rational counterpart is #raw("Ritter.orderPath").]


#pagebreak()
#top[FINITE CONSTRUCTION    /    COMPRESSING A RELAXED OPTIMUM][4. From time shares to a table]
We use earlier results from the main study. The supplied Lean project includes their proofs. First, $0.024<s_∗≤1$ and safety at $s_∗$ extends to $L^2$. Second, there exists an optimal time-sharing schedule. At each time take a distribution supported on one buying rate, one selling rate and zero. Expectations below are with respect to this distribution. Write
$ X=bb(E) v, quad Z=bb(E) R(v), quad A=integral bb(E) v^2, quad B=integral bb(E) abs(v). $
The schedule satisfies $abs(v)≤512$ on its support, $integral X=0$, $D=A+B≥1/2000$ and $cal(B)(X,Z)=-s_∗ D$. We also use the terminal and switching results in §§10 and 16.

Set $h=1/n$, $sigma=h^(3/4)$ and let $J_i$ be the equal slots. Define $W_(i j)$ as the integral of the causal kernel on $J_i times J_j$. With $F(a)=4a^(3/4)/3$ for $a≥0$, we have
$ 0≤W_(i j)≤2h sigma, quad sum_i W_(i j)≤2h, quad sum_(i,j) W_(i j)=16/21. $
These follow by integrating in one variable over a slot or the whole day. For triples $w_i=(x_i,z_i,d_i)$ put
$ cal(C)_s (w)=sum_(i,j) W_(i j) x_i z_j + s h sum_i d_i. $

Average within a slot over both time and the schedule. On each sign separately let $a$ and $b$ be the first two unnormalized moments of $sqrt(abs(v))$. Replace that part by mass $a^2/b$ at root magnitude $b/a$, with the same sign. Omit it if $a=0$. Cauchy bounds the new mass by the original, and $b/a≤sqrt(512)$. This preserves both moments. The fourth moment cannot increase by Hölder, since $b^3≤a^2 bb(E)|v|^2$ on the selected sign with unnormalized expectation. Fill unused mass at zero. Take $w_i$ to be the averages of $(v,R(v),v^2+abs(v))$ after this replacement. In particular $sum x_i=0$.
#mapping[#raw("Relax.attained"), #raw("StepGain.pair_fit"), #raw("Orders.mean"), #raw("Orders.wt_entry"), #raw("Orders.wt_column"), #raw("Orders.wt_total").]

#pagebreak()
#top[FINITE CONSTRUCTION    /    THE KERNEL ERROR][5. A comparison uniform in the schedule]
Put $G(a)=a^(-1/4)$ for $a>0$ and zero elsewhere. On each cell rectangle take a constant minorant $g$ of $G(t-u)$. Use the value at the largest lag if the earlier slot is completely to the left. Use zero otherwise.

For fixed $t$, the integral of the nonnegative error in $u$ is at most $F(2h)$. Indeed at lags exceeding $2h$ the minorant is at least $G(t-u+2h)$. One can see the full bound by integrating from lag zero. On a row, let $d$ be the distance from the left edge of the current slot to $t$. The part in the same slot contributes $F(d)$. On the earlier slots the pointwise lower estimate is $G(t-u+2h-d)$, since the far edge of each earlier slot adds at most $h$ and the right edge of the current slot adds $h-d$. Its integral in lag from $d$ to $t$ is $F(t+2h-d)-F(2h)$. The error is at most
$ F(t)-F(t+2h-d)+F(2h) ≤ F(2h). $
Time reversal gives the same estimate for columns.

The original and averaged fields have identical integrals against this rectangle minorant in the bilinear form. For the remaining positive kernel we may use $abs(X)≤512$, $abs(Z)≤23$. For the averaged fields, $2 abs(x_i z_j)≤x_i^2+z_j^2$ and $h sum (x_i^2+z_i^2)≤D$ by Jensen. In particular, the looser estimate used in the formal proof is
$ abs(cal(B)(X,Z)-sum_(i,j) W_(i j) x_i z_j) ≤ (4 dot 512 dot 23+D) F(2h). $
Since $D≥1/2000$ and $F(2h)≤3 sigma$, we obtain for $s≥0$
$ cal(C)_s (w) ≤ (s-s_∗+3 dot 10^8 sigma)D. $
The sign of $s$ is used because compression can lower the fee base. The displayed $D$ remains that of the original schedule.
#mapping[#raw("Minorant.lean"), #raw("Estimate.lean"), #raw("Orders.charge_table"), #raw("Orders.mesh_tol"), #raw("Orders.launch"). The kernel estimate is uniform at the diagonal.]

#pagebreak()
#top[FINITE CONSTRUCTION    /    BALANCED ROUNDING][6. Eliminating mixtures without a net trade]
Call a triple good if $abs(x)≤512$, $abs(z)≤24$ and $d≥x^2+abs(x)$. Ordinary triples $e(x)=(x,R(x),x^2+abs(x))$ for $abs(x)≤512$ are good, and goodness is preserved by convex combinations. For a set $P$ of good triples let $L(P)$ consist of all segments between two points of $P$.

#tag[Rounding lemma][If every row belongs to $L(P)$ and $0≤s≤1$, one can put all rows in $P$ except possibly one ordinary row, preserving $sum x_i$ and increasing the bill by at most $150000 sigma$.]

#tag[Proof][Pick two rows outside $P$. Their two mixing parameters are interior to the unit square. Holding their sum of rates fixed leaves a line through this point. If the constraint is constant, take any such line. The two endpoints of the chord of the square each put at least one of the rows in $P$. Denote the resulting tables by $U,V$. Write $w=(1-t)U+t V$ and use $Delta$ for the difference of their components. Expansion gives
$ (1-t)cal(C)_s (U)+t cal(C)_s (V)-cal(C)_s (w)
    = t(1-t) sum_(i,j) W_(i j) Delta x_i Delta z_j. $
There are at most four terms, $abs(Delta x_i)≤1024$ and $abs(Delta z_j)≤48$. By §4 and $t(1-t)≤1/4$ the error is at most $100000 h sigma$. Keep the cheaper endpoint. In at most $n$ moves there is at most one row outside $P$.

Replace this last row by $e(x)$ at its current rate. Its $d$ does not increase. By the column bound the impact increase is at most $512 dot 48 dot 2 h ≤ 50000 sigma$. This proves the lemma.]
 
Each compressed row belongs to $L(L(P))$ for $P$ the set of ordinary triples. Mix the two active signs, then mix with zero. Applying the lemma twice costs at most $300000 sigma$ in total. As $D≥1/2000$, the resulting ordinary table has bill at most
$ (s-s_∗+9 dot 10^8 sigma)D. $
#mapping[#raw("Orders.bill_gap"), #raw("Orders.shift_pair"), #raw("Orders.decrease"), #raw("Orders.sweep"), #raw("Orders.round_layer"), #raw("Orders.ordinary_launch").]

#pagebreak()
#top[FINITE CONSTRUCTION    /    THE SPEED GRID][7. Fourth powers give second-order accuracy]
A uniform rate grid is awkward near zero because $R$ has an unbounded derivative there. On the positive side take neighboring roots $a=sqrt(512)(j/k)^2$, $b=sqrt(512)((j+1)/k)^2$. Then
$ (b-a)^2≤92 b/k^2, quad b^2-a^2≤2048/k. $
Indeed $(2j+1)^2≤4(j+1)^2$, $sqrt(512)≤23$ and $(j+1)^4-j^4≤4k^3$.

For $x=(1-t)a^2+t b^2$, $0≤t≤1$, replace $e(x)$ by the corresponding mixture of $e(a^2),e(b^2)$. Its mean rate is unchanged. Put $u=(1-t)a+t b$. We have $u≤sqrt(x)$ and
$ x-u^2=t(1-t)(b-a)^2≤92 u/k^2. $
Hence $sqrt(x)-u≤92/k^2$, with the zero case immediate. The increase of the fee base is $t(1-t)(b^2-a^2)^2≤1048576/k^2$. Reflection treats negative rates.

For $0≤s≤1$ the column estimate bounds the aggregate bill increase by $(1024 dot 92+1048576)/k^2≤1150000/k^2$. One more use of the rounding lemma, with $P=e(cal(L)_k)$, gives exactly the permitted balancing exception. Thus some ticket has
$ C_s≤(s-s_∗+1.2 dot 10^9 sigma + 2.3 dot 10^9/k^2)D. $
Take $s=T_(n,k)$, which lies in $[0,s_∗]$ by safety for ordinary square-integrable rates. The left side is nonnegative. Dividing by $D$ proves the upper estimate in Theorem 2.

The exceptional slot has a rational value because it is the negative sum of rational letters. Conversely every permissible table can be encoded by fixing such a slot and using its remaining letters. Thus this is a finite search with no test of membership in a continuum of residual rates.
#mapping[#raw("Orders.gaps"), #raw("Orders.root_error"), #raw("Orders.cash_error"), #raw("Orders.pick_chord"), #raw("Orders.approximate"), #raw("Orders.lower"), #raw("Orders.Book.ticket").]

#pagebreak()
#top[FINITE CONSTRUCTION    /    EFFECTIVE ERROR AND OUTPUT][8. Proof of Theorem 3]
For $P_0 (a)=16a_+^(7/4)/21$ and $d=(i-j)h$, integration gives $W_(i j)=P_0 (d+h)-2P_0 (d)+P_0 (d-h)$. Thus nested square roots, rational operations and maxima suffice to approximate every score. Division by $D$ is exact rational scaling, using zero at $D=0$.

For clarity, a precision argument $p$ requests absolute error at most $1/p$. A sum of $m$ terms requests $(m+1)p$ from each term. For a product of functions $f,g$ of the precision, use $(B_f+B_g+1)p$, where $B_f=floor(abs(f(1)))+2$ bounds the exact magnitude. Expansion of the product bounds the propagated error. For a square root use input precision $(2p)^2$, replace negative values by zero and round the root down to a multiple of $1/(2p)$ by integer square root. The inequality $abs(sqrt(a)-sqrt(b))≤sqrt(abs(a-b))$ proves the error bound. Maximum preserves uniform absolute errors.

Hence $abs(P-T_(n,k))≤1/p$. Substituting $n=r^8,k=r^3,p=r^6$ in §7 gives the claimed interval. If $0≤s<P-2/p$, the winning ticket has $D>0$, $Q>s+1/p$ and $C_s < -D/p$.

Multiply each slot's rate by the common continuous shape, linear from zero to one over fraction $e=D/(10^6 p)$ of the slot, level until fraction $1-e$, then linear down to zero. Take $e=1/4$ on the all-zero ticket. Since $D≤512^2+512$, the ramps fit. Every signed integral scales by $1-e$ so balance is preserved.

At shape value $w$ the absolute changes in rate and root are bounded by $512(1-w)$ and $23(1-w)$ since $sqrt(w)≥w$. The fee base decreases weakly. Expand the bilinear cost one factor at a time. The root and rate potentials are bounded by $2 dot 23$ and $2 dot 512$. Thus the increase is at most $50000 integral (1-w) ≤100000e$. The resulting cost is strictly below $-0.9 D/p$. This proves Theorem 3.
#mapping[#raw("Arithmetic.lean"), #raw("Orders.price_good"), #raw("Orders.certified"), #raw("Orders.run_eq"), #raw("Orders.emit_round"), #raw("Orders.emit_loss"), #raw("Orders.exact_opportunity").]


#pagebreak()
#top[CONVERSE    /    NORMALIZATION AND TRUNCATION][9. Why bounded trades suffice]
We will prove an absolute lower bound
$ m^2 C_(s_∗) (v) ≥ c_0 >0 quad "(∗)" $
for any *eligible* trade taking at most $m$ signed values almost everywhere. Eligible means measurable, balanced, $abs(v)≤512$ and $B≥10^(-5)$. First we deduce the general estimate from this claim.

Take $c=min(c_0/4,1/20000)$ and $s=s_∗-c/m^2>1/100$. Suppose that $-I(v)>2s sqrt(A B)$ for a square-integrable round trip with at most $m$ signed values. Both $A,B$ are positive. Multiply $v$ by $B/A$ and choose a measurable representative. In the new variables $A=B≤1$, $I+2s B<0$ and $C_(s_∗)<2c/m^2$ by homogeneity and Cauchy. Also $norm(K R(v))_infinity≤sqrt(2B)$, so $B>10^(-4)$.

Flip all signs if necessary so clipping to $[-512,512]$ has nonnegative integral. Put $l=(-512-v)_+$. We have $512 integral l≤A$. At upper cap $B/4$ the integral is at most $B/4-B/2+integral l<0$. Choose an upper cap in $[B/4,512]$ by continuity to restore balance. Denote the clipped rate by $w$. Balance gives $integral abs(w-v)=2 integral l$ and $B(w)≥B/2$.

The impact increase is at most $5 integral abs(w-v)$. Indeed $norm(K R(w))_infinity≤2$, $norm(K^∗ v)_infinity≤3 sqrt(B)/2$ and $sqrt(B) abs(R(w)-R(v))≤2 abs(w-v)$ by the lower bound on the absolute cap where clipping occurs. The fee base drops by at least $1024 integral l$ from the tail below $-512$ alone. Since $s_∗>1/100$, the total cost at the threshold cannot increase. All changes compose the rate with scalar functions, apart from null sets. Thus $w$ is eligible with at most $m$ signed values, contradicting $(∗)$. In particular
$ -I(v)≤2(s_∗-c/m^2)sqrt(A B) $
for the entire class, which suffices by $2 sqrt(A B)≤D$.
#mapping[#raw("Levels.normalize"), #raw("Levels.trim"), #raw("Levels.universal"), #raw("Levels.Gap.safe"). The quotient inequality also controls positive unequal fees via #raw("Levels.Gap.product").]

#pagebreak()
#top[CONVERSE    /    THE TERMINAL INTERVAL][10. A nonconstant limiting curve]
If $(∗)$ fails, take eligible $v_i$ with at most $m_i$ signed values and $m_i^2 C_(s_∗) (v_i)→0$. Since each cost is nonnegative and $m_i≥1$, the unscaled costs also tend to zero. No assumption that $m_i$ diverges is needed.

Take a joint weak limit of the rates, signed roots, absolute rates and squares, retaining the positive and negative moments separately. The formal proof uses a common ultrafilter refining the tail filter. Boundedness allows testing against interval indicators. The limit yields a relaxed schedule with fields $X,Z$ and $B≥10^(-5)$. Here are the key points of this compactness argument.

- The compression in §4 extends to the weak limits of the one-sided moments. Its inequalities follow by testing on intervals and differentiating the resulting inequalities. It preserves the first two moments on each sign and never increases the fourth.
- For the product, fix a partition and use the rectangle minorant of §5. Each term factors into two converging interval integrals. The error tends to zero uniformly as the mesh shrinks.
- The limit schedule therefore has cost at most zero. Every such bounded schedule is safe at $s_∗$, by finite compression and time sharing on finer grids. Hence the limit is optimal.

For this optimizer we invoke the terminal theorem proved in the main study. There is an interval ending at 1 where $Z=z$ and $X=j(z)$ almost everywhere, for continuous $z$ with $r=z(1)≠0$. Furthermore
$ 2 r^4=3B, quad lim_(t arrow.t 1) (abs(r)-abs(z(t)))/(1-t)^(3/4)=1/(6s_∗). $
In particular $abs(r)≤24$ and $z$ is nonconstant on every terminal subinterval. For any sufficiently short *fixed* terminal interval $J$, eventually
$ 7/8 r^4 ≤ j(r) abs(J)^(-1) integral_J v_i ≤ 9/8 r^4. $
This follows by continuity at 1 and convergence of the integral on $J$. From now on, eventual statements use the common limit above.
#mapping[#raw("Relax.cluster_fields"), #raw("Clock.terminal"), #raw("Levels.optimal_limit"), #raw("Levels.arc_exists"), #raw("Levels.Arc.live"). The limit theorem only needs positive volume, not uniqueness.]

#pagebreak()
#top[CONVERSE    /    A UNIFORM POINTWISE INEQUALITY][11. The root variable and quadratic growth]
Write $s=s_∗$ throughout §§11–15. Set
$ H(y,q,z)=j(z)y+q z+s(z^4+z^2), quad g=s abs(r)^2/32. $
Suppose $abs(r)/2≤abs(b)≤2abs(r)$, $abs(q)≤s abs(r)^3/100$ and
$ 2 abs(b)y+q+s(4b^3+2b)=0. $
Then for every real $a$,
$ H(y,q,a)-H(y,q,b) ≥ g(a-b)^2. $
The two signs of $a$ are both essential.

#tag[Proof][Let $Delta j=j(a)-j(b)$, $Delta H=H(y,q,a)-H(y,q,b)$. Substitute the stationary equation to obtain
$ 2 abs(b) (s(Delta j)^2-Delta H)
    = q(Delta j-2 abs(b)(a-b))+2s(b j(a)-abs(b)a^2). $
The final term is nonpositive. The map $j$ has derivative $2 abs(z)$, so the absolute value of the remainder multiplying $q$ is at most $(a-b)^2$. Also $2 abs(Delta j)≥abs(b) abs(a-b)$ by considering the two signs. It follows that $s(Delta j)^2≥2g(a-b)^2$. Finally $abs(q)≤2 abs(b)g$. These estimates imply the claim.]

For another such point $a$ with data $Y,Q$, apply growth at each point to the other one. Addition gives
$ 2g(a-b)^2≤ abs(Delta j) abs(Y-y)+abs(a-b)abs(Q-q). $
Since $abs(Delta j)≤4abs(r)abs(a-b)$, a valid Lipschitz constant in the sum of the two data discrepancies is $(4abs(r)+1)/g$. In particular, there is at most one stationary point in the specified range of magnitudes for these data.

This estimate will give a continuous curve even when $v_i$ itself has arbitrary jumps. It is important to use a global estimate on the trial root $a$. Proximity of every value of a nearly optimal trade to the terminal limit has not been assumed.
#mapping[#raw("Levels.rem"), #raw("Levels.grow_raw"), #raw("Levels.Stable.grow"), #raw("Levels.Stable.lipschitz").]

#pagebreak()
#top[CONVERSE    /    A LOCAL REPLACEMENT WITH EXACT BALANCE][12. Choosing a continuous comparison curve]
Fix a sufficiently late $v=v_i$. Put $P=K R(v)$ and $q=K^∗ v$, with
$ (K^∗ v)(t)=integral_t^1 (u-t)^(-1/4) v(u) dif u. $
Both fields have oscillation at most $3 dot 512 ell^(3/4)$ on any interval of length $ell$. For either translated kernel the integral of the absolute difference is bounded by $2F(ell)$, by monotonicity on the overlap and integration on the added strip.

Let $lambda in [3/4,5/4]$. Add a constant to $P$ to give a field $y$ satisfying
$ y(1)=-s(1+2lambda^2 r^2) op("sgn")(r). $
Take $J$ of §10 so short that $80000 abs(J)≤g^2$ and on $J$
$ abs(y-y(1))≤s abs(r)^2/100, quad abs(q)≤s abs(r)^3/100. $
This is possible uniformly in $i,lambda$ since $q(1)=0$.

Substitute $b=u r$ into the stationarity equation of §11. Multiply the left side by $r$. For $1/2≤u≤2$ it differs from $4s r^4 u(u^2-lambda^2)$ by at most $s r^4/20$. At $u=lambda plus.minus 1/8$ it has opposite signs. A root exists between those endpoints. Section 11 gives uniqueness there and a uniform Lipschitz estimate in the data. Call the resulting root $f_lambda (t)$. It is continuous in both variables, uniformly Hölder of order $3/4$ in time.

At $lambda=3/4$ we have $j(r) j(f_lambda)≤(7/8)^2 r^4$. At $lambda=5/4$ it is at least $(9/8)^2 r^4$. Compare with §10 and use continuity of the integral in $lambda$ to choose $f=f_lambda$ satisfying
$ integral_J j(f)=integral_J v. $
Replace $v$ by $w=j(f)$ on $J$, keeping it unchanged elsewhere. This is a balanced bounded trade. The pointwise shift of $P$ is constant in time and therefore costs nothing in the comparison.
#mapping[#raw("Levels.Close.exists_root"), #raw("Levels.Tail.nearby"), #raw("Levels.Tail.curves"), #raw("Levels.Tail.balance"), #raw("Levels.Guide.holder").]


#pagebreak()
#top[CONVERSE    /    ESTIMATING THE DISTANCE TO THE CURVE][13. The cost pays for the squared error]
Put $z=R(v)$ on this page, and define $E=integral_J (f-z)^2$. We claim
$ g E /2 ≤ C_s (v). $
Expand $I(w)-I(v)$ about the original fields, adding the harmless constant shift of §12 against the zero change of integral. We obtain
$ C_s (w)-C_s (v) = integral_J [H(y,q,f)-H(y,q,z)+(w-v)L], $
where $L=K(R(w)-R(v))$. By §11 the first difference inside the integral is at most $-g (f-z)^2$. On $J$,
$ abs(w-v) ≤ (abs(f)+abs(z))abs(f-z) ≤ 100 abs(f-z). $
The kernel has squared integral at most 2 on any row or column. Cauchy therefore gives $L^2≤2 E$ pointwise. Young's inequality yields
$ g(w-v)L ≤ g^2 (f-z)^2/4 + 10000 L^2. $
Combine these estimates, use $80000 abs(J)≤g^2$ and recall that $w$ is balanced. It follows that
$ g(C_s (w)-C_s (v)) ≤ -3g^2 E/4 + 20000 abs(J) E ≤ -g^2 E/2. $
Since $C_s (w)≥0$, the claim follows. In particular $E→0$ along our limiting process.

For later use the same calculations give
$ norm(K(R(w)-R(v)))_infinity ≤ sqrt(2E), $
$ norm(K^∗ (w-v))_infinity ≤ sqrt(20000E). $
Indeed $integral (w-v)^2 ≤10000 E$. The estimates here do not require the replacement to respect the number of speeds or the number of blocks. The only safety used for the replacement is unrestricted safety at $s=s_∗$.
#mapping[#raw("Levels.past_err"), #raw("Levels.future_err"), #raw("Levels.compare"), #raw("Levels.Guide.inside_bill"), #raw("Levels.Guide.control").]

#pagebreak()
#top[CONVERSE    /    REGULARITY AWAY FROM THE ENDPOINT][14. A Lipschitz estimate with a small error]
Fix $d>0$. On the closed part of $J$ at distance at least $d$ from its endpoints we prove, with $M$ independent of the late index $i$,
$ abs(f(t)-f(u)) ≤ M(abs(t-u)+sqrt(E)). $
A Hölder estimate alone would lose a power of the budget.

For $a≥0$ and any real $x$ one has
$ abs(G(x+a)-G(x)) abs(x)^(3/4) ≤ a (G(x+a)^2+G(x)^2). $
For $x>0$, monotonicity of $x G(x)$ gives $x(G(x)-G(x+a))≤a G(x+a)≤a G(x)$. Multiply by $G(x)$. For $x≤0<x+a$, both $abs(x)$ and $x+a$ are at most $a$. This gives $abs(x)^(3/4)≤a G(x+a)$, and the other case is immediate.

Apply this inequality to $w$ and $R(w)$. At a pivot $t$ in the indicated interior, either field $b$ satisfies
$ abs(b(y)-b(t)) ≤ M_1 abs(y-t)^(3/4) $
on the whole day. Inside $J$ this follows from §12, and outside it follows by boundedness and distance $d$. For the past potential take the pivot at the earlier time and subtract its constant value from the input. Integrating the weighted inequality gives a bound $4 M_1 abs(t-u)$ for the change of this remainder since each squared kernel has integral at most 2. For the future potential use the later pivot. The constant parts give ordinary Lipschitz terms because $F$ has bounded derivative at distances at least $d$ from zero.

Thus the potentials of the replacement are uniformly Lipschitz there. By §13 those of the original trade differ from them by at most $200 sqrt(E)$ each at both points. The shift in $y$ cancels. Apply the estimate at the end of §11 to the two original data pairs to obtain the claim.
#mapping[#raw("Levels.weighted"), #raw("Levels.Guide.pivot_both"), #raw("Levels.Guide.gentle"). The distance $d$ is fixed before applying the estimate to the sequence.]

#pagebreak()
#top[CONVERSE    /    COUNTING THE LEVELS THAT ARE MISSED][15. The lower bound for signed values]
The limit curve of §10 is nonconstant. By continuity, two fixed positive-length intervals strictly inside $J$ have averages below $p$ and above $p+b$, respectively, for some $p$ and $b>0$. The intervals may occur in either order. Choose $d>0$ so that both have distance at least $2d$ from the endpoints of $J$.

The signed roots $R(v_i)$ have converging integrals on both intervals. For either such interval $U$ the difference of their integrals from those of the corresponding $f$ is at most $sqrt(abs(U) E)$. Hence eventually $f$ takes a value below $p$ and one above $p+b$ in that interior region. By continuity it takes every value between those witnesses.

Write $m=m_i$ and take $M$ from §14. Set
$ rho=min(1,d,b/(16(M+1))), quad h=rho/m, quad H=(M+1)h. $
If $sqrt(E)>h$ then $m^2 E≥rho^3$. Otherwise take $2m$ targets $p+8l H$, $0≤l<2m$. All are attained by $f$ at distance at least $2d$ from the endpoints. Each of the at most $m$ signed root values of the original trade can be at distance strictly less than $4H$ from at most one target. Thus at least $m$ targets have distance at least $4H$ from every allowed value.

For each such target choose one hitting time and take the ensuing interval of length $h$. It stays in the interior of depth $d$. By §14, throughout it $f$ differs from the target by at most $2H$. These intervals are disjoint by target spacing. The squared discrepancy on each is at least $h^2$ almost everywhere. Consequently
$ E≥m h^3=rho^3/m^2. $
Now $m_i^2 C_s (v_i)≥g rho^3/2$ eventually. This contradicts §10 and proves $(∗)$. The constants $J,d,b,rho$ may depend on the limit. The contradiction proves existence of a universal positive constant without evaluating it.
#mapping[#raw("Levels.Arc.windows"), #raw("Levels.Arc.pass"), #raw("Levels.Guide.count"), #raw("Levels.Guide.floor"), #raw("Levels.eligible_floor").]

#pagebreak()
#top[CONCLUSIONS    /    THE TWO BUDGETS][16. Matching the bounds]
A trade using at most $k$ magnitudes takes at most $2k$ signed values on the same full-measure set. Section 9 shows that $s_∗-s_(infinity,k)≥c/(4k^2)$, and the same holds for $s_∗-s_(n,k)$.

The switching theorem in the main study gives an absolute $c_1>0$ such that $s_∗-s_(n,k)≥c_1 n^(-3/4)$ even if speeds are arbitrary within the blocks. For clarity, the ingredient used is the bound on the least safe fee with a block restriction alone. Every rate considered here satisfies that restriction. Combining the two lower estimates by taking half their sum proves the joint lower bound.

Every ticket defines a rate with at most $n$ blocks and $k+2$ magnitudes. Thus $T_(n,k)≤s_(n,k+2)$. Since $k+2≤3k$, the joint lower bound also holds for $s_∗-T_(n,k)$ with the constant divided by nine. This finishes Theorem 2.

Conversely, for $k≥3$ take the construction of §7 with $k-2$ in place of $k$. Then
$ s_∗-s_(n,k) ≤ s_∗-T_(n,k-2)
  ≤ 1.2 dot 10^9 n^(-3/4) + 2.3 dot 10^9 (k-2)^(-2). $
Use $k/(k-2)≤3$. For $k=1,2$ use $0≤s_(n,k)≤s_∗≤1$. Taking $n$ arbitrarily large gives the speed-only upper bound since $s_(n,k)≤s_(infinity,k)$. This proves Theorem 1. $square$

= Interpreting the powers
The two loss terms have comparable order when $k$ grows like $n^(3/8)$. For example, scaling $n$ by 256 and $k$ by 8 divides each term in the comparison by 64. This gives no exact ratio between the actual gaps at two finite budgets. It does not identify the leading constant or an optimal trade for a specified pair of budgets.
#mapping[#raw("Rate.sharp_order"), #raw("Levels.rate_gap"), #raw("Levels.clock_gap"), #raw("Levels.both_upper"), #raw("Levels.matched"), #raw("Levels.pure_levels"), #raw("Ritter.practical_gap").]

#pagebreak()
#top[VERIFICATION    /    SCOPE AND RELATED WORK][17. Proof audit and references]
#tag[Scope][The cost is deterministic, on a fixed unit interval, for signed square-root impact and the causal power $-1/4$. No conclusion about a realized profit, asset price, alternative kernel or discrete order book follows. Unlimited switching means no imposed finite bound on sign changes. It does not change which functions are measurable or square integrable.]

#tag[Audit][The computer proof defines the ticket evaluator and proves the bid, ask and continuous witness statements for every positive input. A separate smoke test exercises a 36-slot ticket with 35 rates $32/625$ and a final rate $-224/125$. It has $D=134512/703125$. Independent integer root bounds give $Q>0.01261$. The ticket is an implementation check. It does not estimate the supremum accurately. Additional exact arithmetic checks stress the cubic inequality, balanced rounding and the first interval of the fourth-power grid.]

#tag[Sources][G. Ritter, #ref("https://www.mdpi.com/3043-2405/1/1/2")[Price Manipulation Theorems for Nonlinear Transient Impact Models], _Investment_ 1 (2026), article 2, §3.4. Source of the transient example, its scaling and its common-fee question.]

G. Curato, J. Gatheral and F. Lillo, #ref("https://arxiv.org/abs/1412.4839")[Optimal execution with nonlinear transient market impact], especially Appendix A.1. See also M. Lee, #ref("https://arxiv.org/abs/2609.02447")[arXiv:2609.02447], §9, for switching in nonlinear models. The present estimates concern a joint bound on the number of chronological sign blocks and on the number of distinct magnitudes. The literature check on 26 December 2026 identified no previous proof of these exact estimates. No claim of priority follows.

#tag[Companion material][The main threshold manuscript gives the existence, terminal and switching results used here. The formal project includes their dependencies and can be checked separately from the large numerical certificate of that manuscript.]

#tag[Disclosure][OpenAI Codex generated the mathematical arguments, Lean development, checks and manuscript. Cheng Qian is the responsible submitter. Independent review is pending.]
#mapping[Run #raw("bash verify.sh") from the project root. The package includes the toolchain pin, dependency manifest, check logs and a digest list. The verifier checks the proofs against the standard mathlib environment.]


