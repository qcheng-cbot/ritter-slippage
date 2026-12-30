#import "layout.typ": *
#let title = "A computable slippage threshold for transient square-root impact"
#show: paper.with(title)
#block(above:0pt,below:14pt)[
  #set par(leading:5pt,justify:false)
  #text(size:23pt,fill:dark,weight:"bold")[A computable slippage threshold\ for transient square-root impact]
  #v(6pt)
  #text(font:sans,weight:"bold",size:10.8pt)[Cheng Qian] #h(10pt)
  #fine[AI-generated research    /    Preprint]
]

#tag[Abstract][We study the least common slippage that excludes negative expected cost for every continuous, volume-neutral trading rate. For signed square-root impact and the causal kernel $t^(-1/4)$ on a unit horizon, we give a series of nonnegative rational numbers with a proved geometric tail. Every term uses finite integer arithmetic. Independent of the cost of evaluating this series, we certify]
#band[
$ 0.02459460426199 < s_∗ ≤ 0.02484 = 2484/100000. $
]
The 131,072-cell certificate in the companion note improves the lower bound to $0.02459461718255046$. The key approximation keeps the averages of the trading rate and its signed square root separately, with exact volume balance. A fractional integral inequality, a matrix certificate and two price projections supply the upper bound. Every nonzero continuous round trip admits a strictly cheaper nearby round trip. The ratio has no maximizer even among square-integrable rates. A bounded time-sharing model attains it. For at most $M$ one-sided blocks the loss in threshold has exact order $M^(-3/4)$. Sufficiently near the supremum, ordinary rates have any prescribed number of consecutive intervals in which one speed band takes over $16/17$ of the time and a band on the other side is over sixteen times faster. The final one-sided trading interval has a universal coefficient in the expansion of the absolute root speed. A second algorithm uses a quasi-polynomial number of candidate extensions in the inverse tolerance. The results are formalized in Lean 4.

= 1. The problem
Let $v in C([0,1], RR)$ satisfy $integral_0^1 v(t) dif t=0$. Put $r(x)=op("sgn")(x)sqrt(abs(x))$, with $r(0)=0$. Write $K f(t)=integral_0^t (t-u)^(-1/4) f(u) dif u$. All unspecified single integrals use Lebesgue measure on $[0,1]$. In normalized units define
$ A=integral v^2, quad B=integral abs(v), quad I=integral v K(r compose v), quad C_s (v)=I+s(A+B). $
Call $s$ safe when $C_s (v)≥0$ for every such round trip. The critical value $s_∗$ is the infimum of safe $s$. Costs below zero are a property of this idealized execution model.

Ritter [1, §3.4] obtains a variational criterion, solves the permanent case and identifies the transient question, giving $0.02100625<s_∗<0.3567$ for the model above. We provide an effective evaluation of the transient constant. The rate of convergence controls the error as a function of the series index. The work per index grows extremely fast. No elementary expression or high-precision decimal for $s_∗$ is inferred.

#v(1fr)
#block(inset:(left:10pt),stroke:(left:1.8pt+teal))[
  #set par(leading:4pt,justify:false)
  #fine[OpenAI Codex generated the derivation, numerical search, formalization, checks and text. Cheng Qian is the responsible submitter. No independent human verification, peer review or historical priority is claimed.]
]

#pagebreak()
#top[MAIN RESULTS][2. What the series determines]
#tag[Theorem 1][There is an explicit sequence $(a_k)_(k≥0)$ of nonnegative rationals, specified in §§5–6 without using $s_∗$ or an oracle for real numbers, such that]
$ s_∗ = sum_(k=0)^infinity a_k, quad
  0 ≤ s_∗ - sum_(i=0)^k a_i ≤ 4/8^k. $
For each real $s$, there exists a continuous round trip with $C_s (v)<0$ exactly when $s<s_∗$. For $eta, sigma >0$, the cost $I+eta A+sigma B$ is nonnegative on all round trips exactly when $eta sigma ≥ s_∗^2$. The interval in the abstract holds.

#tag[Theorem 2][For every $s≥0$ and every nonzero continuous round trip $v$, each uniform neighborhood of $v$ contains a round trip with strictly smaller $C_s$. In particular $C_(s_∗)(v)>0$ whenever $v≠0$. The supremum]
$ Xi = sup_(v≠0) (-I(v))/sqrt(A(v) B(v)) = 2 s_∗ $
over continuous round trips is never attained. After rescaling each rate by $B/A$, no maximizing sequence is equicontinuous. Section 9 gives a quantitative form.

#tag[Theorem 3][At every $s<s_∗$ there is a negative-cost continuous round trip with $abs(v)≤512$, $B≥1/4000$ and $A+B≤2$. In the measurable time-sharing class of §11 with absolute trading speeds at most $512$, the supremum defining $Xi$ becomes a maximum. One maximizer has $A=B≥1/4000$.]

= Scaling and the endpoints
The elementary estimate $2 abs(x y) ≤ x^2 + y^2$ and the kernel row and column masses bounded by $4/3$ give $abs(I)≤(2(A+B))/3$. Each nonzero trip has $A B>0$. For $k>0$, the cost of $k^2 v$ divided by $k^2$ equals
$ k I + eta k^2 A + sigma B. $
Minimizing the required compensation over $k$ gives the equivalent condition $-I≤2sqrt(eta sigma A B)$ for every trip. This is Ritter's scaling argument [1]. The positive witness in §7 ensures $Xi>0$, so the safe half-line starts at $Xi/2$ and includes that endpoint. Negative $s$ also fail by the same witness.

= How to read the proof
Sections 3–6 determine the real number. Section 7 gives an initial lower bound. Appendix I refines it. Sections 8–12 establish the structural results. Sections 13–19 derive a positive quadratic estimate for the price. Section 20 gives reproduction instructions. Appendix A proves Theorem 4 on the number of candidates needed for a second evaluation method. Appendix B proves strictness in the full finite-energy class and necessity of mixing at the cutoff. Appendix C gives the terminal expansion. Appendix D proves interior continuity and asymmetric time shares. Appendix E strengthens the ratios and gives a fluctuation test for negative cost. Appendix F treats ordinary almost extremizers. Appendix G completes the upper bound using two projections. Appendix H proves the sharp rate for a limit on switches.
#mapping[Impact.Ritter.exact, profitable, unequal, xi, refined_enclosure, strict_at_cut. The file checks/Audit.lean expands the safety statement into its original iterated integral.]

#pagebreak()
#top[FINITE APPROXIMATION][3. Projecting the causal kernel]
Set $G(x)=x^(-1/4)$ for $x>0$ and zero otherwise. Put $F(x)=4/3 (x_+)^(3/4)$ and $P(x)=16/21 (x_+)^(7/4)$, with $x_+=max(x,0)$. Take any finite partition of $(0,1]$ into cells $c_i=(a_i,b_i]$ of lengths $h_i≤h$. Direct integration gives
$ W_(i j) &= integral_(c_i) integral_(c_j) G(t-u) dif u dif t \
 &= P(b_i-a_j)-P(b_i-b_j)-P(a_i-a_j)+P(a_i-b_j). $
In particular $W_(i j)≥0$ and $sum_(i,j) W_(i j)=P(1)=16/21$. The diagonal includes the causal triangle. Dropping that triangle would change the calculation.

Write $X_i$ and $Z_i$ for the cell averages of $v$ and $r(v)$, respectively. The projected cost contribution is $J=sum_(i,j) W_(i j) X_i Z_j$.

#band[#tag[Projection lemma][For every continuous $v$, with no bound on its oscillation,]
$ abs(I-J) ≤ F(2h) (A+B). $]

*Proof.* On $c_i times c_j$ use the lower kernel $L(t,u)=G(b_i-a_j)$ if $b_j≤a_i$ and zero otherwise. Then $0≤L≤G(t-u)$. Fix $t in c_i$. For almost every $u≤a_i$ the earlier cell has $a_j≥u-h$, so $L(t,u)≥G(b_i+h-u)$. Thus the row integral of the residual $G-L$ is bounded by
$ F(t)-F(b_i+h)+F(b_i+h-a_i)≤ F(2h). $
For a fixed $u in c_j$, integrate instead over $t>b_j$. The lower kernel there is at least $G(t+h-a_j)$. The column residual is bounded by
$ F(1-u)-F(1+h-a_j)+F(b_j+h-a_j) ≤ F(2h). $
All kernels here are integrable. Products with bounded measurable functions therefore admit both orders of integration. The contributions of $L$ agree for the original functions and the cell averages. For each pair of inputs $f,g$, the absolute residual contribution is at most
$ 1/2 F(2h) (integral f^2 + integral g^2). $
Apply this once to $v,r(v)$ and once to their cell averages. Averaging contracts the squared norms, and $r(v)^2=abs(v)$. Adding the two errors proves the claim. $square$
#mapping[Impact.Kernel, Form, Minorant and Estimate. The row and column estimates are separate, since the operator is causal.]

#pagebreak()
#top[FINITE APPROXIMATION][4. Compression and continuous recovery]
Each cell stores two root speeds $z_+,z_- ≥0$ and fractions $d_+,d_-≥0$ with $d_+ + d_-≤1$. They represent the rates $z_+^2$ and $-z_-^2$, with any unused fraction idle. For each sign put $p=d z^2$, $q=d z$, $e=d z^4$. Suppressing the cell index, define
$ X=p_+ - p_-, quad Z=q_+ - q_-, quad a=e_+ +e_-, quad b=p_+ +p_-. $
For a table, $A=sum_i h_i a_i'$, $B=sum_i h_i b_i'$ where the primes distinguish these densities from endpoints. Use $D=A+B$ and $J$ from §3. Balance means $sum_i h_i X_i=0$.

= From a path to a table
In a cell of length $l$ let $x_±=sqrt((±v)_+)$. For one sign put $Q=integral_c x$, $V=integral_c x^2$. If $V>0$, take
$ z=V/Q, quad d=Q^2/(l V). $
If $V=0$ take both zero. Then $l p=V$, $l q=Q$. The pointwise identity
$ x^4-3z^2 x^2+2z^3 x=x(x-z)^2 (x+2z)≥0 $
gives $l e≤integral_c x^4$. Integrating $(1-r_+ x_+-r_- x_-)^2≥0$ with $r_±=Q_± slash V_±$ on active signs and zero otherwise proves $d_++d_-≤1$, since $x_+x_-=0$. Thus $X,Z,B$ are preserved and $A$ can only decrease. If all balanced tables on this grid have $J+s D≥0$ for $s≥0$, §3 proves safety at $s+F(2h)$.

= From a table back to paths
Split each cell into $m$ equal subcells carrying identical data. In each subcell assign consecutive slots of fractions $d_+,d_-$, omitting empty slots. On a slot with local coordinate $y in [0,1]$ use the signed rate $± z^2 g_delta (y)^2$, where
$ g_delta (y)=max(0,min(1,y/delta,(1-y)/delta)), quad 0<delta<1/2. $
These paths are continuous. Every moment of root degree $j$ picks up the same factor $b_j=integral_0^1 g_delta^j in [1-2delta,1]$ across signs and cells. Balance is exact. The new projected impact is $b_2 b_1 J$ by additivity of rectangles, and the charges are $b_4 A+b_2 B$. By §3, letting $m→infinity$ and $delta→0$ recovers $J$ and $D$. Thus safety implies $J+s D≥0$ on *every* balanced table.
#mapping[Impact.Mixture, Compression, Pulse, Realization and Threshold. The two directions need different estimates. In recovery the common ramp factor is essential.]

#pagebreak()
#top[FINITE APPROXIMATION][5. Rounding without a volume error]
By §§2 and 4 the table price $pi=max(0,-J/(2sqrt(A B)))$ is at most $s_∗$ on every balanced table. If $A B=0$, both rates vanish on their active slots, $J=0$, and we set $pi=0$. For $s≥pi$ we have $k J+s(k^2 A+B)≥0$ for all $k≥0$.

Use $n≥1$ equal cells and set $M=16n^7$, $tau=1/(M+2)$. For each sign and cell take two integers $C_i,D_i in {0,…,M}$. Give price zero to codes with $D_(i,+)+D_(i,-)>M$ anywhere. For other codes set, separately on each sign,
$ c_i=tau C_i, quad R_±=sum_i c_(i,±), quad
 d'_i=tau (D_i+1), quad p'_(i,±)=c_(i,±) R_∓, quad z'_i=sqrt(p'_i/d'_i). $
Both sides have total mass $R_+ R_-$ before multiplying by $1/n$. Let $S_n$ be the largest of the resulting prices.
#band[$ S_n ≤ s_∗ ≤ S_n + 1/n + 4/3 (2/n)^(3/4). $]

*Proof.* Take a nonzero balanced table on this grid. The unweighted buy and sell mass totals agree and are positive. Scale all root speeds by their common total to the power $-1/2$ so each total becomes one. In this normalization take $C_i=floor(M p_i)$ and $D_i=floor(M d_i)$. The code is valid and
$ 0≤(1-2tau)p_i-c_i≤tau, quad 1-3n tau ≤ R_± ≤1, quad
 (1-2tau)d_i ≤d'_i≤d_i+tau. $
Hence $p'_i≤(1-2tau)p_i$, $p_i-p'_i≤(3n+3)tau$ and $e'_i=(p'_i)^2/d'_i≤e_i$, including at $d_i=0$. With $q'_i=sqrt(p'_i d'_i)$ one has
$ abs(q'_i-q_i)^2≤abs(p'_i d'_i-p_i d_i)≤(3n+5)tau≤n^(-6). $
The sign differences $X,Z$ therefore change by at most $2/n^3$ each. Since $abs(X),abs(Z')≤1$ and the weights sum to $16/21$, $J'-J≤4/n^3$. Also $A'≤A$ and $B'≤B$.

Use $k J'+S_n (k^2 A'+B')≥0$. Here $B=2/n$ and $A≥B^2$ by Jensen's inequality on the time fractions. Thus $k^2 A+B≥2k sqrt(A B)≥(4k)/n^2$. The loss $(4k)/n^3$ is absorbed by adding $1/n$ to $S_n$. Reversing the scale gives nonnegative table cost for the original table. Section 4 concludes the proof. $square$
#mapping[Impact.Price, Normalize, Table, Round and Approximate. Net.enclosure proves the displayed two-sided estimate for every positive integer n.]

#pagebreak()
#top[COMPUTABLE REAL NUMBER][6. Rational coefficients with a tail estimate]
For completeness specify the arithmetic, including the precision of intermediate expressions. An evaluator $f$ for a real $x$ returns $f(p) in QQ$ with $abs(f(p)-x)≤1/p$ at each positive integer $p$. Rational leaves are exact. The following rules preserve this property.

#table(columns:(1fr,3.05fr),align:left+horizon,fill:(x,y)=>if calc.even(y){wash},
 [*Operation*],[*Precision used at the inputs*],
 [Sum or difference],[Use $2p$ at both inputs. For a sum of $N$ terms use $(N+1)p$.],
 [Finite maximum],[Use $p$ for each operand and take the maximum.],
 [Product $f g$],[Use $(b(f)+b(g)+1)p$ at both inputs, where $b(f)=floor(abs(f(1)))+2$.],
 [Square root],[Take $m=2p$, $q=f(m^2)$ and return $floor(sqrt(floor(m^2 max(q,0))))/m$ by integer square root.])
For a product, $abs(x)≤b(f)$ and $abs(g(k))≤b(g)+1$ for $k≥1$. Splitting the error into two products proves the rule. For a radical the error from the input is at most $1/m$ by the square-root modulus. Truncation adds at most $1/m$.

Apply these rules to §5. Use rational leaves for $X,A,B$ and the arguments of the radicals in $q=sqrt(p' d')$ and $P(x)=(16/21)sqrt(sqrt((x_+)^7))$. Associate the two subtractions and final addition in $W$ from left to right. Form $J$ as a sum of row sums of $(W_(i j) X_i) Z_j$. At $T=A B>0$ form $max(0,(J dot (-1/(2T)))sqrt(T))$ using the indicated rational leaf. Return zero for invalid codes and $T=0$. The largest evaluation $E(n,p)$ has error at most $1/p$ from $S_n$.

= The series
For $k≥0$ put $n=16^k$, $p=6 dot 8^k$ and define
$ e_k=E(n,p)-1/p, quad l_0=0, quad l_(k+1)=max(l_k,e_k), quad a_k=l_(k+1)-l_k. $
Then $e_k≤s_∗$ and $s_∗-e_k≤2/p+1/n+4/3 (2/n)^(3/4)≤4/8^k$. Telescoping proves Theorem 1. For accuracy $1/m$ intersect the certified interval with $[e_k,e_k+1/m]$ at $k=ceil(log_8 (4m))$ if necessary. Every strict comparison with a rational eventually separates. Equality need not be decided by this procedure.

The implementation scans one code at a time. When $n=1$, balance forces $X=0$ and the program immediately returns zero. Both optimizations preserve the exact rational maximum. The full search has $(16n^7+1)^(4n)$ codes. The practical bounds below use separate certificates. For $1≤m≤3073$, the supplied bracket needs only the practical bounds. For larger $m$ it uses the lower estimate from Appendix A in place of $e_k$, with the same error guarantee.
#mapping[Impact.Arithmetic, Radical, Scan, Compute, Series and Accuracy. Numeric.algorithm_eq verifies the search. Series.exact_series, Series.tail and Ritter.precision control the error.]

#pagebreak()
#top[CONSTRUCTIVE LOWER BOUNDS][7. Two balanced witnesses]
A single balanced table with $-J>s D$ proves $s<s_∗$ when $s≥0$. Negative cost persists on a sufficiently fine continuous recovery by §4. It is unnecessary to certify a local or global optimum of the numerical search.

= A three-cell example
In each cell use both signs with $d_-=1-d_+$. A zero share contributes zero. The buy and sell columns give actual signed rates, including the sign of the sell order.

#table(columns:(1.7fr,0.9fr,1fr,1fr,1.2fr,1.2fr),fill:(x,y)=>if calc.even(y){wash},
 [*Cell*],[$d_+$],[*Buy*],[*Sell*],[$X$],[$Z$],
 [$(0,1/16]$],[$3/5$],[$1/16$],[$-1$],[$-29/80$],[$-1/4$],
 [$(1/16,3/4]$],[$0$],[$0$],[$-1/16$],[$-1/16$],[$-1/4$],
 [$(3/4,1]$],[$1/5$],[$25/16$],[$-1/16$],[$21/80$],[$1/20$])
The weighted sum of $X$ is zero and $D=3191/10240$. By §3 and $P(1/16)=1/168$,
$ -J=1/20 - 3/40 dot 1/168 - 13/160 P(3/4)-63/800 P(1/4). $
Raising to fourth powers verifies $P(3/4)<0.46053$ and $P(1/4)<0.067344$, which give $-J/D>0.02192$. This small example alone improves the lower bound quoted in §1.

= The 256-cell witness
An exploratory optimization varied the cell lengths, buy fractions and two root speeds. In the certificate, endpoints have denominator $10^8$, root speeds $10^6$, and fractions a common integer denominator specified in the data. One fraction is adjusted rationally for exact balance. Feasibility is checked after this adjustment. To enclose each $P(x)$, use an integer $m$ satisfying
$ m^4≤((16H)/21)^4 (x_+)^7 < (m+1)^4, quad H=10^18. $
Thus $m/H≤P(x)≤(m+1)/H$. In the signed sum for $J$ take the upper endpoint for positive coefficients and the lower for negative coefficients. These checks give $J+q D<0$, $q=0.02459441216$, $D≥2/5$, with mesh at most $0.026$.

The jump calculation in #raw("checks/independent.py") gives $-J/D≈0.02459441216288123$ for this table alone.
By §4, the explicit path with $m$ repeats per cell has cost below $-a D$ if $F(0.052/m)≤b$ and $b+s+a≤q (1-2delta)^2$. Fourth powers suffice for the first check. Two choices give finite continuous round trips.
#table(columns:(1.22fr,.8fr,.8fr,1.45fr,1fr,1.48fr),fill:(x,y)=>if calc.even(y){wash},
 [$s$],[$m$],[$delta$],[$b$],[$a$],[Cost below],
 [$0.024$],[$2000$],[$10^(-3)$],[$4.9 dot 10^(-4)$],[$6 dot 10^(-6)$],[$-2.4 dot 10^(-6)$],
 [$0.024594412$],[$10^12$],[$10^(-10)$],[$1.46 dot 10^(-10)$],[$4 dot 10^(-12)$],[$-1.6 dot 10^(-12)$])
#mapping[Impact.Illustration, Witness and Explicit. Cert.verified_table checks the integers. Ritter.short_margin and Ritter.fine_margin refer to the named paths.]

#pagebreak()
#top[EXTREMAL BEHAVIOR][8. A descent at an inventory peak]
For a nonzero continuous round trip write
$ S(t)=integral_0^t v(u) dif u, quad Q(u)=integral_u^1 G(t-u) v(t) dif t. $
The inventory $S$ vanishes at both endpoints. It cannot vanish everywhere by differentiation. Replacing $v$ by $-v$ preserves cost, so assume $S$ attains a positive maximum at $t_0 in (0,1)$. Necessarily $v(t_0)=0$.

= The future field has a strict sign
Take $0≤a<t_0$. Integration by parts against $S(t)-S(t_0)$ gives
$ integral_(t_0)^1 (t-a)^(-1/4) v(t) dif t ≤ -(1-a)^(-1/4) S(t_0) ≤ -S(t_0), $
since the kernel is decreasing and $S(t)-S(t_0)≤0$. The omitted piece from $a$ to $t_0$ has absolute value at most $norm(v)_infinity F(t_0-a)$. The field $Q$ is continuous by the translation estimate in §9. Thus $m=-Q(t_0)≥S(t_0)>0$.

= A balanced perturbation
For a small $0<e≤1$ use a right window $(t_0,t_0+h]$ on which $abs(v)≤(e/100)^2$ and $abs(Q+m)≤m/100$. Construct $x$ there by the ramps of §4, with fractions $4/5,1/5$, root speeds $e,2e$ and ramp fraction $1/4$. Extend by zero. Then
$ integral x=0, quad abs(x)≤5 e^2, quad integral r(x)≥h e/5. $
This separates volume from signed root mass. Set $P_x=K(r compose (v+x))$, $f(a)=a^2+abs(a)$. By Fubini the exact change in $C_s$ is the integral on the window of
$ x P_x + (r(v+x)-r(v)) Q + s (f(v+x)-f(v)). $
Choose $R$ bounding $abs(P_x)$ uniformly for $e≤1$, for instance $4/3 sqrt(norm(v)_infinity+5)$. The inequality $abs(r(a)-r(b))^2≤2 abs(a-b)$ gives
$ abs(r(v+x)-r(v)-r(x))≤(3e)/100, quad abs(r(v+x)-r(v))≤4e. $
On this window $f(v+x)-f(v)≤42e^2$. For $s≥0$ take $e$ so that $(5R+42s)e≤m/100$, then choose $h$. The integrand is at most $m e/10-m r(x)$. Integration gives a decrease of at least $h m e/10$. The uniform change tends to zero with $e$.

At $s_∗$ a nonzero trip of zero cost would therefore violate safety. If a trip maximized the ratio, scaling it to $A=B$ would produce just such a trip. This proves the strict assertions of Theorem 2.
#mapping[Impact.Adjoint, Inventory, Variation, Spike, Descent and Nonattainment. Ritter.improve gives the full neighborhood statement for every nonnegative fee.]

#pagebreak()
#top[EXTREMAL BEHAVIOR][9. Quantifying the loss under regularity]
Put $hat(v)=(B/A)v$ and $R(v)=-I/sqrt(A B)$ for a nonzero round trip. The quotient is unchanged by this rescaling. For the proof replace $v$ by $hat(v)$ and reuse $A,B$ for the new values. Then $A=B≤1$ by Cauchy–Schwarz.

#band[If $0<h≤10^(-32)$ and $abs(hat(v)(u)-hat(v)(t))≤10^(-24)$ whenever $abs(t-u)≤h$, then
$ Xi - R(v) ≥ h/10^17. $]
*Proof.* The two field estimates we need are
$ abs(K(r compose v)(t))^2 ≤ 2B, quad abs(Q(t)-Q(u))^2≤4 sqrt(abs(t-u)) A. $
For the first, use $integral_0^1 G^2=2$. For the second assume $u≤t$. On $(u,t]$ the squared kernel difference has mass $2 sqrt(t-u)$. On $(t,1]$ it is bounded by the difference of the two squared kernels, whose integral is at most $2 sqrt(t-u)$. Apply Cauchy–Schwarz.

If $-I≤B/25$, §7 gives $Xi-R(v)≥2s_∗-1/25>10^(-49)$. Otherwise the first field estimate implies $B>1/2000$. We claim $max abs(S)>2 dot 10^(-6)$. If this fails, split $Q(u)$ at lag $10^(-8)$ or at the endpoint if earlier. The near part has square at most $A/5000$ by Cauchy–Schwarz. The far part has magnitude at most $2 dot 10^(-6) dot 2 dot 100$ by integration by parts against $S$, since $G(10^(-8))=100$ and $S(1)=0$. Thus
$ Q^2≤1/3125000 + A/2500, quad
 -I ≤ B/100 + 25 integral Q^2 ≤ 0.036 B, $
where the second inequality uses $I=integral r(v) Q$. This contradicts $-I>B/25$.

Flip signs as needed. Now $m≥2 dot 10^(-6)$ at the peak of §8. The field modulus on a window of length $h$ is at most $2 dot 10^(-8)≤m/100$. Since $Q(1)=0$, the whole right window fits. Use $e=10^(-10)$ and $R=4$ in §8, justified by the first field estimate for $v+x$. The flatness hypothesis gives the required bound on $v$. With $s=s_∗≤2/3$ the decrease is at least $h/10^17$. Safety and $B≤1$ give $Xi-R(v)=C_(s_∗)(v)/B≥h/10^17$. $square$

In particular, for $hat(v)$ Lipschitz with constant $L≥1$, use $h=10^(-32)/L$ to get a gap of at least $1/(10^49 L)$. A common modulus would also force a positive gap. These constants are deliberately conservative.
#mapping[Impact.Continuity, StockBound, Normalization, Modulus and Speed. Ritter.flat_gap, oscillation and speed_limit refer to the calibrated rates.]

#pagebreak()
#top[EXISTENCE IN A LARGER CLASS][10. A speed bound with no loss of threshold]
A continuous maximizer is impossible. To extract an optimizer in a larger class we need both a common bound and some trade that survives passage to the limit.

Fix $s<s_∗$, and let $a=max(s,1/50)<s_∗$ by §7. By §2 take a continuous round trip with $R(v)>2a$ and rescale it to $A=B≤1$. Then $C_a (v)<0$ and $B>1/2000$ by §9. Write $w_r=max(-512,min(r,v))$, and reverse the sign of $v$ if necessary so that $integral w_512≥0$.

= Rebalancing after truncation
Let $l(x)=(-512-x)_+$ and $tau=integral l(v)$. Since $512 l(x)≤x^2$, $tau≤B/512$. At $r=B/4$ we have $w_r≤r-(abs(v)-v)/2+l(v)$ and consequently
$ integral w_(B/4) ≤ B/4-B/2+tau ≤0. $
The integral depends continuously on $r$. Choose $B/4≤r≤512$ with $integral w_r=0$, and set $w=w_r$. As $abs(w-v)+(w-v)=2l(v)$, it follows that
$ integral abs(w-v)=2tau, quad B(w)≥B-2tau≥B/2, quad A(w)+B(w)≤2. $

= The cost of the correction
The impact difference is
$ I(w)-I(v) = integral (w-v) K(r_0 compose w)+integral (r_0 (w)-r_0 (v)) Q, $
where $r_0$ denotes the signed root, to distinguish it from the cutoff. The absolute values of the past and future fields are bounded respectively by $2$ and $3/2 sqrt(B)$ by Cauchy–Schwarz. On any changed value the signs agree and $abs(w)≥B/4$. Rationalizing the square roots gives
$ sqrt(B) abs(r_0 (w)-r_0 (v)) ≤2 abs(w-v). $
Thus the impact increase is at most $5 integral abs(w-v)=10tau$. The pointwise fee decrease $f(v)-f(w)$ is at least $512 l(v)$, giving a saving of at least $512 a tau≥10.24tau$. We conclude $C_s (w)≤C_a (w)≤C_a (v)<0$. This proves the first assertion of Theorem 3.

Choose $s_n$ tending to $s_∗$ from below and such a $w_n$ for each. Then
$ 0 ≤ C_(s_∗)(w_n) ≤ 2 (s_∗- s_n), quad B(w_n) ≥1/4000, quad abs(w_n)≤512. $
The next two sections pass this sequence to a limit without assuming convergence of the rates pointwise.
#mapping[Impact.Relax.Clamp, Truncate and Sequence. Relax.capped and Relax.minimizing give the cap and the sequence with nonvanishing volume.]

#pagebreak()
#top[EXISTENCE IN A LARGER CLASS][11. A measurable relaxation with the same value]
Allow the four parameters $d_±,z_±$ of §4 to be measurable functions of time. They satisfy the same pointwise constraints with $z_±≤M$ for some finite $M≥0$. Define $X,Z,a,b$ pointwise as in §4. Impose $integral X=0$ and set
$ I=integral X K Z, quad A=integral a, quad B=integral b. $
The fees average the individual transactions, so $b=p_++p_-$ can strictly exceed $abs(X)$.

= Linear inequalities for six moments
Let $D>0$ denote a time mass in this paragraph. Use $Q,V,E$ for the integrals of $q,p,e$ of one sign, with subscripts to distinguish signs. The following inequalities hold for every such record, for every $z≥0$ and all real $u_+,u_-$,
$ Q,V,E≥0, quad V≤M Q, quad 3z^2 V-2z^3 Q≤E, $
$ sum_(±) (2 u_± Q_±-u_±^2 V_±) ≤D. $
These follow by §4, or by averaging the identities there with the time fractions. Importantly, each constraint is linear in the six moments when the tests are fixed.

Conversely, if $V=0$, the last inequality forces $Q=0$ by taking the corresponding test arbitrarily large. If $Q=0$ then $V=0$ by the cap. In this case use an idle side. Otherwise choose $z=V/Q≤M$ and $d=Q^2/(V D)$. Testing at $u=Q/V$ gives the time budget, and testing the quartic at $V/Q$ shows $D d z^4≤E$. Thus both signs can be reconstructed with the prescribed $Q,V$, spending at most $E$.

= No increase in the extremal quotient
Apply the reconstruction on each cell to the measurable data. It preserves cell averages of $X,Z$, balance and $B$, and gives table expense $A'≤A$. By §§2–4 the table satisfies $k J+s_∗ (k^2 A'+B)≥0$ for every $k≥0$. The projection argument of §3 is valid for bounded measurable $X,Z$. Indeed $X^2≤a$ and $Z^2≤b$ by Jensen's inequality. On refining, $J→I$, so
#band[$ k I+s_∗ (k^2 A+B)≥0 quad "for all" quad k≥0. $]
In particular $-I/sqrt(A B)≤2s_∗$ whenever $A B>0$. This proof applies at any finite cap. It does not require the rescaled schedule to stay below the original cap.
#mapping[Impact.Relax.Hull, Field, Averages, Product and NoGap. Schedule.scale_safe proves the full inequality, with no division by the volume.]

#pagebreak()
#top[EXISTENCE IN A LARGER CLASS][12. Attainment via simultaneous weak limits]
Use the sequence of §10. For each $w_n$ define $x_(±,n)=sqrt((±w_n)_+)$ and take the six functions $x_(±,n)$, $x_(±,n)^2$, $x_(±,n)^4$. They are uniformly bounded. Fix one free ultrafilter $cal(U)$ on the natural numbers for all six limits.

= Passing the linear tests
For any of the six sequences $g_n$, the map $y↦lim_(cal(U)) integral g_n y$ is a bounded linear functional on $L^2 ([0,1])$. Indeed the scalar sequence is bounded by Cauchy–Schwarz, so the limit exists by compactness of a closed bounded real interval. Linearity follows from compatibility of limits with addition and scalar multiplication. By the Hilbert space representation theorem there is a representing function $g$. Testing by indicators gives
$ lim_(cal(U)) integral_E g_n = integral_E g quad "for every measurable subset" E. $
This method takes all limits along one index filter. Ordinary simultaneous weak subsequences would serve equally well.

Choose measurable representatives for the six limit functions. Every fixed linear inequality of §11 with $D=1$, $M=sqrt(512)$ holds almost everywhere for the limits, since it holds after integration on every measurable subset. Intersect the full-measure sets for rational parameters and use continuity to recover every real test. Reconstruct the two sides by the explicit quotients in §11 and set them to zero on the exceptional null set. The resulting data are measurable. Their $X,Z,b$ are the corresponding differences and sum of limit moments, while $a$ is bounded by the sum of the fourth moments.

= The nonlinear term and the endpoint
The field $X$ is balanced and $B≥1/4000$. For fixed cells the integral against the lower kernel $L$ from §3 is a finite bilinear expression in cell integrals. It therefore passes to the limit. The residual is uniformly small in $n$ because all fields are bounded and $F(2h)→0$. Consequently $I=lim_(cal(U)) I(w_n)$. This step avoids assuming that products of weakly converging functions converge weakly.

We obtain $I+s_∗ (A+B)≤0$. By §11 equality holds. Substitution of $k=(A+2B)/(2A+B)$ into that section's inequality gives
$ 0≤s_∗ (k^2 A+B-k(A+B))=-s_∗ ((A-B)^2 (A+B))/(2A+B)^2. $
Hence $A=B>0$ and the quotient is $2s_∗$. This proves Theorem 3. Uniqueness is left open. Appendix B proves that even discontinuous ordinary rates cannot attain this supremum.
#mapping[Impact.Relax.Weak, Trace, Limits, Product, Optimum and Maximum. Relax.attained constructs an optimal schedule existentially. Relax.maximum identifies the greatest score.]

#pagebreak()
#top[UNIVERSAL UPPER BOUND][13. A contradiction on an arbitrary table]
We return to an arbitrary balanced finite table. Its grid is independent of the auxiliary grid introduced later. All terminating decimals in the proof denote exact rationals. Let
$ gamma=100000/2484, quad cal(B)=pi sqrt(2), quad k_0=70 dot 4.443 gamma. $
For the real cube root $u$ of $Y$ put $phi(Y)=u^5$ and $eta(u)=u^3 abs(u)$. The price $Y=gamma K Z+b_0$ can be shifted by any constant since balance gives $integral X Y=gamma J$. Choose the shift by §14 with $gamma Z$ in place of $Z$. For the weight $chi$ in §15 write
$ V_0=integral chi phi(Y) Z, quad R_0=D+gamma J. $
We will show $R_0≥0$, equivalently $J+0.02484D≥0$.

= Where the kernel enters
Sections 14–19 use a regularized left inverse of $K$. A potential and a positive sum of squared differences give $V_0≥0$. Appendix G reuses the potential and weights the two ends of each directed pair differently. For each of fifteen choices of data, G.2 proves
#band[$ L_0^((j))-norm(y^((j)))^2 ≤70 cal(B) gamma V_0 ≤ k_0 V_0. $]
Here $L_0^((j))$ is a weighted integral of $u^8$. Each $y^((j))=M_j y$ uses a fixed two-by-two matrix and the same pair $y$ of weighted integrals of $eta(u)$. The upper inequality uses the initial sign and $cal(B)<4.443$.

= Where the two costs enter
If $R_0<0$ then $E_1^((j))=R_0-k_0 V_0+L_0^((j))<norm(y^((j)))^2$ for every $j$. One may decrease the left side further by replacing $R_0$ by $T R_0$, $T≥1$, separately in each test. Appendix G shows by integration of polynomial inequalities that for every point $y$ at least one of the fifteen strict inequalities fails. This excludes negative cost on every balanced table. Section 4 gives $s_∗≤0.02484$.
#mapping[Impact.Rank.Global and Impact.Cone.Linear. Theorem safe applies the fifteen comparisons to the same field. Theorem by_mesh passes the resulting table inequality to the continuous threshold.]

#pagebreak()
#top[UNIVERSAL UPPER BOUND][14. Centering and the fractional inverse]
Let $ell(t)=t^(-3/4)$ on $(0,1]$. For the step data of §13,
$ K Z(t)=sum_i Z_i (F(t-a_i)-F(t-b_i)) $
is continuous. Choose $b_0$ so that $integral ell chi phi(Y)=0$ with $Y=K Z+b_0$. Such a shift exists by continuity and the intermediate value theorem, since taking the two shifts $±norm(K Z)_infinity$ gives opposite weak signs. The integrable weight $ell chi$ provides domination on this compact shift interval.

= A regularization
For $h>0$ put $W_h (x)=3/4 (h+x)^(-7/4)$ on $x≥0$, zero elsewhere, and set
$ D_h f(t)=h^(-3/4) f(t)-integral_0^t W_h (t-u) f(u) dif u. $
The adjoint $D_h^∗$ is the same formula with time reversed. For absolutely continuous $f$, integration by parts writes the result as
$ ell(h+t) f(0)+integral_0^t ell(h+t-u) f'(u) dif u. $
With $f(t)=F(t-a)$, $0≤a≤1$, it is zero for $t≤a$. For $t>a$ it tends increasingly as $h$ decreases to
$ integral_a^t (t-u)^(-3/4) (u-a)^(-1/4) dif u
   =op("B")(1/4,3/4)=pi sqrt(2)=cal(B). $
Use a linear change of variables and Euler's beta and reflection identities. The bound $cal(B)<4.443$ follows, for example, from $pi<3.1416$ and squaring. The constant function one gives $ell(h+t)$. Consequently, against every bounded continuous test function,
$ D_h Y → cal(B) Z + b_0 ell. $
Dominated convergence uses a finite sum of the preceding constant bounds and $abs(b_0)ell$. Values at partition endpoints have no effect.

= Polynomial inputs
Define the polynomial operator $cal(A)$ by multiplying the coefficient of $t^j$ by $a_j$, where $a_0=1$, $a_j=(4j)/(4j-3) a_(j-1)$ for $j≥1$. The integral above for $f(t)=t^j$ has limit $j op("B")(j,1/4)t^(j-3/4)$ for $j≥1$, giving exactly that recurrence. Each monomial has an integrable majorant $a_j ell(t)$. For polynomials $P,Q$ this proves the tested limits
$ D_h P → ell(t) cal(A)(P)(t), quad D_h^∗ Q →ell(1-t) cal(A)(Q(1- dot ))(1-t). $
#mapping[Impact.Gap.Mean, Smooth, Pair, Convergence, Inverse, Beta, Weak and Monomial. Only weak limits against continuous test functions are needed.]

#pagebreak()
#top[UNIVERSAL UPPER BOUND][15. A positive remainder for the fractional inverse]
Use Chebyshev polynomials $T_0=1,T_1=z,T_(j+1)=2z T_j-T_(j-1)$. At $z=2t-1$ take $p=10^(-10) sum_(j=0)^10 c_j T_j (z)$ and $b=10^(-10) sum_(j=0)^33 e_j T_j (z)$ with these two lists in ascending order.
#block(fill:wash,inset:6pt,width:100%)[
  #set text(size:10.8pt)
  #set par(leading:4.5pt,spacing:8pt,justify:false)
  *c*    8104703830, 2652879615, −1609691665, −814186429, 65371058, −392522534, 36739579, −84263767, −125803701, 38790980, −48099175

  *e*    17517570662, 6675046407, −8153273315, −1980471335, −2038966156, −2839342148, 152967390, −1411932220, −1471952565, −75595679, −1318715112, −327105229, −309986898, −777186927, −307940463, −254796130, −455759989, −98485902, −354447519, −198457483, −57121076, −209251069, −87499717, −80674575, −121787710, −4406429, −69647972, −64218432, 13619076, −36983393, −27648162, 9354523, −13284134, −5876274
]
The interval test of §19 verifies $p,b≥1/1000$ on $[0,1]$. Set
$ chi=b/p^2, quad P=p^3, quad q=chi p^5=p^3 b, quad rho=ell q. $
Put $f=cal(A)(P)$ and $g(t)=cal(A)(q(1- dot ))(1-t)$. With $x=u/p$ and $w=eta(x)$ we have $Y=(p x)^3$, $chi phi(Y)=q x^5$, $u^8=p^8 w^2$ and $integral rho x^5=0$.

= A scalar inequality
With $a_0=175/4$, $a_1=105/4$, $d=25.29565$ and all real $x,y$, §19 gives
$ a_0 x^8+a_1 y^8-70x^5 y^3 ≥ d (eta(x)-eta(y))^2. $
= An energy inequality at positive regularization
For $h>0$ write
$ cal(E)_h =70 integral chi phi(Y) D_h Y - integral (a_0 q D_h P+a_1 P D_h^∗ q) w^2. $
The contributions from $h^(-3/4)$ cancel since $70=a_0+a_1$ and $chi phi(Y) Y=P q w^2$. In the double integral over $u<t$ the remaining integrand has the common factor $W_h (t-u) q(t) P(u)$. The multiplier is the left side of the scalar inequality evaluated at $x(t),x(u)$. It follows that
$ cal(E)_h ≥ d integral_(u<t) W_h (t-u) q(t) P(u) (w(t)-w(u))^2 dif u dif t. $
For fixed $h$ the kernels are bounded. Section 14 and centering give
$ lim_(h↓0) cal(E)_h = 70 cal(B) integral chi phi(Y) Z - integral V w^2, $
where $V(t)=a_0 q(t) ell(t) f(t)+a_1 P(t) ell(1-t) g(t)$. The task is to bound the sum of this positive remainder and the potential $V$.
#mapping[Impact.Gap.Remainder, Mean, Energy and Trial. The singular kernel with h equal to zero is never used as a bounded integration operator.]

#pagebreak()
#top[UNIVERSAL UPPER BOUND][16. Reducing the inequality to a finite matrix]
The following argument explains what the integer data have to certify. Choose a nonnegative partition of unity $lambda_i$ and put $rho_i=lambda_i rho$. Define the moments
$ R_i=integral rho_i, quad U_i=integral rho_i w, quad V_i=integral rho_i w^2, quad R=sum_i R_i. $
In particular $U_i^2≤R_i V_i$ by Cauchy–Schwarz.

= Sufficient conditions
Let $H_i$ be real, $D_i≥0$, $C_(i j)≥0$, $E=C+C^⊤$, and $H(t)=sum_i lambda_i (t)H_i$. The certificate must verify
$ H rho ≤V, $
$ sum_(i,j) C_(i j) rho_i (t) rho_j (u) ≤ d W_h (t-u) q(t) P(u), $
where the first test holds almost everywhere and the second almost everywhere on the full square for all sufficiently small $h>0$. It also verifies, row by row and then jointly,
$ D_i R_i ≤ H_i + sum_j E_(i j) R_j, $
$ cal(M)=op("diag")(D)-E ≽ 0. $
The matrix inequality means positive semidefiniteness. No assumption is made about the sign of the separate $H_i$.

= Proof of sufficiency
Put $L=sum_(i,j) C_(i j) (V_i R_j+R_i V_j-2 U_i U_j)$. Multiplying the second test by $(w(t)-w(u))^2$ and integrating gives $cal(E)_h ≥L$ by §15. By symmetry of $E$, the row bounds and $D_i≥0$,
$ sum_i H_i V_i + L
  &= sum_i (H_i + sum_j E_(i j) R_j) V_i - U^⊤ E U \
  &≥ sum_i D_i U_i^2 -U^⊤ E U \
  &≥ U^⊤ cal(M) U ≥0. $
Taking the limit from §15 and using the first test now gives
$ 70 cal(B) integral chi phi(Y) Z ≥ integral V w^2 + L ≥ sum_i H_i V_i+L ≥0. $
For §13 we apply this to $gamma Z$ to obtain the required sign. Section G.2 goes back to the same kernel minorant and the scalar remainder before the estimate by squared differences. We verify the tests on a grid independent of the input.
#mapping[Impact.Gap.Graph, Boxes and Bound. Graph.bound proves the quadratic estimate. The sign of each directed contribution is preserved before symmetrization.]

#pagebreak()
#top[UNIVERSAL UPPER BOUND][17. Controlling the kernel between sample times]
Use $N=561$ increasing knots $t_i=(z_i/T)^4$ with $T=10^7$, $t_0=0$, $t_560=1$. The hat $lambda_i$ is piecewise affine, one at knot $i$ and zero at the others. For $t in (t_i,t_(i+1)]$ only the two endpoint weights are used. Write $overline(A)(u)=sum_b lambda_b (u) A_b$ with $A_b≥0$ chosen so that $overline(A)(u) chi(u) p(u)^2≤u^(3/4)$, as proved in §18.

= Two interpolation inequalities
Set $beta_a=t_a^(3/4)$ and $overline(beta)(t)=sum_a lambda_a (t) beta_a$. Concavity gives $overline(beta)(t)≤t^(3/4)$. Monotonicity gives $sum_a lambda_a (t) beta_a (t_a-t)≥0$ by expansion on the two adjacent knots. On the earlier segment use shifted times $mu_b≤t_b$ satisfying
$ A_(j+1) mu_(j+1) ≤ A_(j+1) t_j + (t_(j+1)-t_j) A_j. $
Then $sum_b lambda_b (u) A_b (mu_b-u)≤0$. Indeed if $A_(j+1)≤A_j$, replacing the shifted times by the knots gives a nonpositive covariance. Otherwise with $theta=lambda_(j+1) (u)$ the displayed bound makes the sum at most $theta^2 (t_(j+1)-t_j)(A_j-A_(j+1))≤0$.

= A tangent on every ordered pair of segments
We have $C_(a b)=0$ for $a≤b+1$. If $t$ lies in segment $i$ and $u$ in segment $j$ with $i≤j$, all four coefficients vanish. Otherwise $t>u$. Use the affine tangent
$ T_r (x)=(11r^4-7x)/(4 r^11) ≤ x^(-7/4) quad (x>0) $
at $x=r^4$ for one positive rational $r$ depending on $(i,j)$. At each of the four corners $a in {i,i+1}$, $b in {j,j+1}$ we check either $C_(a b)=A_b=0$ or
$ C_(a b)<3/4 d beta_a A_b T_r (t_a-mu_b). $
There are finitely many strict tests. They continue to hold weakly with argument $h+t_a-mu_b$ for all sufficiently small $h>0$. Blend with $lambda_a (t)lambda_b (u)$. The tangent has negative slope, so the two interpolation inequalities give
$ sum_(a,b) C_(a b) lambda_a (t) lambda_b (u) ≤ 3/4 d overline(beta)(t) overline(A)(u) T_r (h+t-u)
 ≤ d W_h (t-u)t^(3/4) overline(A)(u). $
Multiplying by $rho(t)rho(u)$ and using $overline(A)(u) chi(u) p(u)^2≤u^(3/4)$ proves the kernel test for $t,u>0$.
#mapping[Impact.Gap.Hats, Edge, Interpolation and Rectangles. The verified order is uniform in the times. The tangent argument may be zero at a corner, where only its affine formula is used.]

#pagebreak()
#top[FINITE CERTIFICATES][18. One-variable bounds and matrix arithmetic]
Let $z=t^(3/4)$, $v=(1-t)^(3/4)$. On each segment the one-variable tests of §§16–17 reduce to
$ v (a_0 f-H) chi p^2 +a_1 z g ≥0, quad z-overline(A) chi p^2≥0. $
For the first, multiply the potential test by $(z v)/p^3$ for $0<t<1$. Only the resulting polynomial expressions with bounded power factors need be checked at the endpoints.

= Covering whole intervals
The 560 segments are subdivided into 1946 closed bands. On each band each power $z,v$ is bracketed by two affine functions. A lower line follows by concavity and endpoint inequalities checked by fourth powers. An upper line $a+b t$ for $z$ follows from $a,b≥0$, $256 a b^3≥27$ by the arithmetic–geometric mean inequality applied to $a,(b t)/3,(b t)/3,(b t)/3$. Reflect for $v$.

The first test is affine in either power when the other is fixed. Checking all four endpoint combinations of the two line brackets therefore suffices *at every time on the band*. The second test needs only the lower line for $z$. Section 19 details the polynomial check. This yields $5 dot 1946=9730$ polynomial checks and §17 uses $(4 dot 560 dot 559)/2=626080$ corner comparisons.

= Masses, rows and matrix positivity
Since $rho=t^(-3/4)q$ and the hats are affine, the masses follow from the primitive $4/(4j+1) t^(j+1/4)$ for each monomial $t^(j-3/4)$. The knots are fourth powers of rationals. The two arms of a hat are each rounded down at scale $10^20$, giving an enclosure of width $2 dot 10^(-20)$ per mass. For each row of §16 use the upper masses on the left and the lower masses on the right. All mass multipliers are nonnegative.

For the matrix, put $J_0=10^24$, $e=10^19$. The certificate supplies an integer matrix $L_0$ with
$ abs((J_0 cal(M)-N e I_N-L_0 L_0^⊤)_(i j))≤e. $
The quadratic error is bounded in absolute value by $e (sum_i abs(y_i))^2≤N e sum_i y_i^2$. The reserved diagonal absorbs this entire error and $L_0 L_0^⊤$ is positive semidefinite. An independent calculation finds maximum residual $1607126664601727503$, below the tolerance. No floating-point eigenvalue is needed.
#mapping[Impact.Gap.Lines, Potential, Panels, Mass, Moments, Totals, Gram, Factor and Assemble. The exact inequalities are checked after converting scaled integers to real quantities.]

#pagebreak()
#top[FINITE CERTIFICATES][19. Arithmetic details for replication]
= Scalar sign tests
To test a homogeneous polynomial $P(X,Y)$ on the nonnegative quadrant, choose a rational split $a>0$. Expand the two polynomials
$ P(a Y+T,Y), quad P(X,X/a+T). $
If every coefficient in both is nonnegative, the result follows for $X≥a Y$ and $X≤a Y$ respectively. For a single variable, first homogenize to its given degree by replacing each monomial $r^j$ with $X^j Y^(n-j)$. In the table take the right side minus the left side of an inequality written with $≤$, and reverse that subtraction for $≥$. Divide the signed variables into like and unlike signs before using their magnitudes.

#table(columns:(2.5fr,0.65fr,1.1fr,1.1fr,1.4fr),fill:(x,y)=>if calc.even(y){wash},align:(left,center,center,center,right),
 [*Test*],[*Degree*],[$X$],[$Y$],[*Split*],
 [§15 remainder, like signs],[8],[$abs(y)$],[$abs(x)$],[1],
 [§15 remainder, unlike signs],[8],[$abs(y)$],[$abs(x)$],[1.845592])
For each row the expansions have nonnegative rational coefficients. The corresponding Lean proofs use exact ring normalization followed by positivity. The substitutions cover the axes as well.

= Polynomial bands
For §18 use $S=T^4$, coordinate $X=S abs(t-1/2)$, and the appropriate sign on each side. The bands do not straddle the midpoint. Clear positive denominators. On $[l,r]$ with $l≥0$ maintain a lower bound $A+B delta+C delta^2+D delta^3+E delta^4+F delta^5$ on each polynomial tail, with $delta=X-l$. Start from six zeros. To prepend a coefficient $v$ in Horner order, replace the tuple simultaneously by
$ (v+l A, A+l B, B+l C, C+l D, D+l E, E+min(l F,r F)). $
Multiplication by $X≥0$ preserves lower bounds and $X F≥min(l F,r F)$. Starting with $z=F$, set $z=c+min(0,(r-l)z)$ successively for $c=E,D,C,B,A$ and require $z≥0$. The same method verifies the positive weights, with $X=4096 abs(2t-1)$. The independent band check substitutes a ratio of affine functions into the unshifted polynomial and checks coefficients after clearing its denominator.
#mapping[Impact.Gap.Remainder, Poly, Center, Panels and Witness. The 561-node input and the generated data accompany this manuscript.]

#pagebreak()
#top[REPRODUCIBILITY][20. Scope and checks]
= Formal statements
The entry point is #raw("Impact.lean"). The result #raw("Ritter.exact") identifies the complete safe half-line for the original continuous-time cost. The file #raw("checks/Audit.lean") verifies the expanded formula with the signed branch, the iterated integral and zero net volume written out. The rational series and its error bound are checked separately. The construction of each certificate may use search. The proof checks only its final exact inequalities.

The project uses Lean 4.24.0 and matching mathlib. Install the pinned dependencies and run #raw("bash checks/lean.sh"). It stages the build and uses #raw("checks/replay.py") and #raw("checks/Slice.lean") to replay the project in batches over their imports. Both passes use Lean's kernel. The Python arithmetic audit does not reprove the analytic lemmas. The README specifies commands and resource needs.

= Interpretation
The original scale-invariant criterion, rectangular integrations and the use of continuous ramps have antecedents in [1]. Numerical work on nonlinear transient execution includes [2]. The relevance of rapid switching and relaxed controls is also discussed in [3]. Here the explicit rounding error is what turns the variational characterization into a computable real. The finite upper bound uses balance through the choice of a centered field.

The original interval in §1 is about $1367.97$ times as wide as the interval of width $0.00024539573801$ from Appendices G and I. The separate convolution report improves the lower endpoint further. An elementary expression, an efficient high-accuracy evaluation and a classification of all relaxed optimizers remain outside these results. The statements apply to the specified idealized kernel, powers and normalization. They imply no empirical trading performance.

= References
#set par(justify:false,leading:0.55em)
[1] G. Ritter. #ref("https://doi.org/10.3390/investment1010002")[Price manipulation theorems for nonlinear transient impact models]. _Investment_ *1* (2026), article 2. See §3.4, Definition 5, Theorem 3, Remark 2 and Figure 3.

[2] G. Curato, J. Gatheral and F. Lillo. #ref("https://arxiv.org/abs/1412.4839")[Optimal execution with nonlinear transient market impact]. arXiv:1412.4839 (2014).

[3] M. Lee. #ref("https://arxiv.org/abs/2609.02447")[Price manipulation in nonlinear transient impact models] (subtitle omitted). arXiv:2609.02447 (2026), §9.
#v(1fr)
#fine[All exact evidence is contained in the accompanying Lean project. External links identify context and prior work. The manuscript awaits independent review.]

#pagebreak()
#include "appendix.typ"
#pagebreak()
#include "mixing.typ"
#pagebreak()
#include "clock.typ"
#pagebreak()
#include "phase.typ"
#pagebreak()
#include "whole.typ"
#pagebreak()
#include "bins.typ"
#pagebreak()
#include "atlas.typ"
#pagebreak()
#include "rate.typ"
#pagebreak()
#include "fine.typ"
