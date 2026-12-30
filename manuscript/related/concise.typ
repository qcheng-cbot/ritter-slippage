#import "layout-Slippage-Light.typ": *
#let title = "Computing the least safe slippage under transient square-root impact"
#show: paper.with(title)
#block(above:0pt,below:14pt)[
  #set par(leading:5pt,justify:false)
  #text(size:23pt,fill:dark,weight:"bold")[Computing the least safe slippage\ under transient square-root impact]
  #v(6pt)
  #text(font:sans,weight:"bold",size:10.8pt)[Cheng Qian] #h(10pt)
  #fine[AI-generated research    /    Preprint]
]

#tag[Abstract][We give an exact series for the smallest common slippage that prevents negative-cost continuous round trips in a normalized transient impact model. Every term is rational and nonnegative. A geometric error bound follows by compressing two moments separately and rounding with exact volume balance. Two independent finite constructions give]
#band[$ 0.024528 < s_∗ ≤ 1/20. $]
The upper estimate uses two cubics and holds for every continuous rate, even with nonzero net volume. The compact Lean proof uses twelve small modules compiled in sequence. The series requires a very large finite search per term.

= 1. The problem
Let $v in C([0,1], RR)$ satisfy $integral_0^1 v(t) dif t=0$. Put $r(x)=op("sgn")(x)sqrt(abs(x))$, with $r(0)=0$. Write $K f(t)=integral_0^t (t-u)^(-1/4) f(u) dif u$. All unspecified single integrals use Lebesgue measure on $[0,1]$. In normalized units define
$ A=integral v^2, quad B=integral abs(v), quad I=integral v K(r compose v), quad C_s (v)=I+s(A+B). $
Call $s$ safe when $C_s (v)≥0$ for every such round trip. The critical value $s_∗$ is the infimum of safe $s$. Costs below zero are a property of this idealized execution model.

Ritter [1, §3.4] obtains a variational criterion, solves the permanent case and identifies the transient question, giving $0.02100625<s_∗<0.3567$ for the model above. We provide an effective evaluation of the transient constant. The rate of convergence controls the error as a function of the series index. The work per index grows extremely fast. No elementary expression or high-precision decimal for $s_∗$ is inferred.

= Why uniformity matters
A sequence of trades can oscillate faster at each stage of a search. A bound involving its modulus of continuity cannot certify an error for the whole class. We retain the two cell averages that enter the bilinear term separately. Their difference from a naive one-speed model persists even at very small cell sizes.

#v(1fr)
#block(inset:(left:10pt),stroke:(left:1.8pt+teal))[
  #set par(leading:4pt,justify:false)
  #fine[OpenAI Codex generated the derivation, numerical search, formalization, checks and text. Cheng Qian is the responsible submitter. No independent human verification, peer review or historical priority is claimed.]
]

#pagebreak()
#top[MAIN RESULTS][2. The threshold and its evaluation]
#tag[Theorem 1][There are explicitly defined nonnegative rationals $a_0,a_1,…$ such that]
#band[$ s_∗ = sum_(k=0)^infinity a_k, quad
  0 ≤ s_∗ - sum_(i=0)^k a_i ≤ 4/8^k. $]
The algorithm in §§5–6 uses integers and rational arithmetic. In particular, for every $s in RR$,
$ (forall v, C_s (v)≥0) quad arrow.l.r.double quad sum_(k=0)^infinity a_k ≤ s, $
where $v$ ranges over the continuous balanced rates of §1. A negative-cost trip exists exactly for $s<s_∗$. The result permits either strict comparison with a rational by refining bounds whenever that rational differs from the threshold. The comparison procedure need not stop at equality.

= Relation to the original quotient
For $eta,sigma>0$, nonnegativity of $I+eta A+sigma B$ for the whole class is equivalent to $eta sigma≥s_∗^2$. The original scale-invariant supremum is
$ Xi=sup_(v≠0) (-I(v))/sqrt(A(v) B(v)) = 2s_∗. $

The elementary estimate $2 abs(x y) ≤ x^2 + y^2$ and the kernel row and column masses bounded by $4/3$ give $abs(I)≤(2(A+B))/3$. Each nonzero trip has $A B>0$. For $k>0$, the cost of $k^2 v$ divided by $k^2$ equals
$ k I + eta k^2 A + sigma B. $
Minimizing the required compensation over $k$ gives the equivalent condition $-I≤2sqrt(eta sigma A B)$ for every trip. This is Ritter's scaling argument [1]. The positive witness in §7 ensures $Xi>0$, so the safe half-line starts at $Xi/2$ and includes that endpoint. Negative $s$ also fail by the same witness.

= Proof outline
Section 3 controls all inputs on a fixed partition, including the singular diagonal. Section 4 shows how continuous paths and finite tables approximate each other. Sections 5 and 6 give finite rational bounds with a uniform error. Section 7 supplies a small example for the strict positivity used above.
#mapping[Slippage/Exact.lean, slippage_criterion, slippage_error, Impact.Ritter.xi and Impact.Ritter.unequal. The first theorem writes out both signed branches and both integrals.]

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
Then $e_k≤s_∗$ and $s_∗-e_k≤2/p+1/n+4/3 (2/n)^(3/4)≤4/8^k$. Telescoping proves Theorem 1. For accuracy $1/m$ use $[e_k,e_k+1/m]$ at $k=ceil(log_8 (4m))$ for $m≥1$. Every strict comparison with a rational eventually separates. Equality need not be decided by this procedure.

The implementation scans one code at a time. When $n=1$, balance forces $X=0$ and the program immediately returns zero. Both optimizations preserve the exact rational maximum. The full search has $(16n^7+1)^(4n)$ codes. No assertion of practical efficiency follows from this count.
#mapping[Slippage/Scores.lean and Slippage/Series.lean. The lemma Series.tail controls the error for every index.]

#pagebreak()
#top[POSITIVE LOWER BOUND][7. An example with three cells]
A single balanced table with $-J>s D$ proves $s<s_∗$ when $s≥0$. Negative cost persists on a sufficiently fine continuous recovery by §4. It is unnecessary to certify a local or global optimum of the numerical search.


In each cell use both signs with $d_-=1-d_+$. A zero share contributes zero. The buy and sell columns give actual signed rates, including the sign of the sell order.

#table(columns:(1.7fr,0.9fr,1fr,1fr,1.2fr,1.2fr),fill:(x,y)=>if calc.even(y){wash},
 [*Cell*],[$d_+$],[*Buy*],[*Sell*],[$X$],[$Z$],
 [$(0,1/16]$],[$3/5$],[$1/16$],[$-1$],[$-29/80$],[$-1/4$],
 [$(1/16,3/4]$],[$0$],[$0$],[$-1/16$],[$-1/16$],[$-1/4$],
 [$(3/4,1]$],[$1/5$],[$25/16$],[$-1/16$],[$21/80$],[$1/20$])
The weighted sum of $X$ is zero and $D=3191/10240$. By §3 and $P(1/16)=1/168$,
$ -J=1/20 - 3/40 dot 1/168 - 13/160 P(3/4)-63/800 P(1/4). $
Raising to fourth powers verifies $P(3/4)<0.46053$ and $P(1/4)<0.067344$, which give $-J/D>0.02192$. This small example alone improves the lower bound quoted in §1.

= A second pair of bounds
Section 8 gives a sixteen-cell example with all input fields in hundredths. Sections 9–12 give a direct upper estimate. Both proofs are independent of the numerical search in the definition of $a_k$. The inequality in §9 uses no cancellation of the total volume. This is helpful in checking where that assumption enters the problem. A stronger bound specifically for round trips is presented separately in the longer manuscript.

= Verification
With Lean 4.24.0 and the pinned mathlib dependency, run #raw("lake exe cache get") and #raw("bash verify.sh") in the supplied directory. This builds twelve modules and replays their declarations in Lean's kernel over the library imports. Use #raw("bash verify.sh --core") to check the exact series and its tail alone. The additional arithmetic tests require Python 3.10 or later.
= References
#set par(justify:false,leading:0.55em)
[1] G. Ritter. #ref("https://doi.org/10.3390/investment1010002")[Price manipulation theorems for nonlinear transient impact models]. _Investment_ *1* (2026), article 2. See §3.4, Definition 5, Theorem 3, Remark 2 and Figure 3.

#mapping[Impact.Illustration.checked, Impact.Illustration.lower and slippage_positive. All formal statements in this note can be checked without importing the longer project.]

#pagebreak()
#top[AN EXPLICIT LOWER BOUND][8. Sixteen rows with a common denominator]
#tag[Proposition 2][The critical coefficient satisfies $s_∗>0.024528$.]

Divide each of the four entries per row by 100. They give the right endpoint, fraction of time spent buying, buy root magnitude and sell root magnitude. Start at zero. The selling fraction is one minus the buying fraction. Read down the left half first. For example, the first cell has length $0.03$ and rates $0.20^2$ and $-1.08^2$.
#v(3pt)
#table(columns:(.67fr,1fr,1fr,1fr,1fr,.22fr,.67fr,1fr,1fr,1fr,1fr),inset:(x:3pt,y:4pt),
 stroke:none,fill:(x,y)=>if x!=5 and calc.even(y){wash},align:right,
 [$i$],[End],[$d_+$],[$z_+$],[$z_-$],[],[$i$],[End],[$d_+$],[$z_+$],[$z_-$],
 [1],[3],[67],[20],[108],[],[9],[70],[4],[143],[30],
 [2],[5],[58],[16],[95],[],[10],[79],[9],[146],[31],
 [3],[7],[40],[11],[79],[],[11],[86],[14],[144],[30],
 [4],[8],[0],[0],[62],[],[12],[91],[19],[137],[28],
 [5],[10],[0],[0],[48],[],[13],[95],[26],[125],[25],
 [6],[15],[0],[0],[38],[],[14],[97],[36],[114],[21],
 [7],[24],[0],[0],[31],[],[15],[99],[54],[98],[17],
 [8],[63],[0],[0],[27],[],[16],[100],[100],[79],[0])
The total buy and sell volumes are both $0.10456171$. The charges before multiplication by the fee coefficient are
$ A=0.209221484906, quad B=0.20912342, quad D=0.418344904906. $

= Bounding the impact
For $h≥0$ and $H=10^10$, set $m(h)=floor(root(4, (16H/21)^4 h^7))$. Thus
$ m(h)/H ≤ P(h) < (m(h)+1)/H. $
In the rectangular sum of §3 use $h$ equal to each positive part of a time difference. Split $X_i Z_j$ into the four signed products of buy and sell contributions before rounding. Use the upper bound for positive terms of $J$ and the lower for negative terms. This gives
$ -J/D ≥ 513065692973834207/20917245245300000000 > 0.024528. $
Every safe fee satisfies $J+s D≥0$ by §4. This proves Proposition 2.

An independent check extends $X,Z$ by zero outside the trading interval and uses their jumps $Delta X_i,Delta Z_j$ at all 17 knots $t_i$. Collecting terms in the rectangle sum yields $-J=sum_(i,j) Delta X_i Delta Z_j P(t_i-t_j)$. The script with the note gives $0.024528378679 < -J/D < 0.024528378680$ for this table.
#mapping[Impact.Light.verified and Impact.Light.lower. The Lean proof checks signs, order, exact balance and every fourth-power comparison. The independent jump calculation gives the extra digits.]

#pagebreak()
#top[A TWO-POLYNOMIAL CERTIFICATE][9. A universal bound from two cubics]
#tag[Theorem 3][Every continuous real trading rate on $[0,1]$ satisfies]
#band[$ I+(A+B)/20≥0, $]
even when its integral is nonzero. This theorem concerns the cost functional in §1, without any liquidation or inventory valuation term.

= A local inequality
Regard $X,Z$ as step functions taking the values from §4 on the corresponding cells. For §§9–12 define two polynomials on the trading interval by
$ p(t)=1+0.4t+5.8t^2-6t^3, $
$ b(t)=0.278-0.688t+0.944t^2-0.42t^3. $
On $[0,1]$, $p≥1$ by writing $p-1=0.2t+0.2t(1-t)+6t^2(1-t)$. Also $b≥0.114$, since $b-0.114=(1-t)(105t^2-131t+41)/250$ and the quadratic has negative discriminant.
For $c≥0.114$, put $L(c)=25/128 (c+0.0098)^2$. For all real $Y,z$ we claim
$ c Y abs(Y) z ≤ z^4+z^2+Y z abs(z)+L(c)abs(Y)^3. $
Set $x=abs(z), u=abs(Y)$. Use $x^4+x^2≥2x^3$. For like signs the remaining difference, right minus left, is
$ 2x (x-0.07u)^2+25/128 u(2.56 x-(c+0.0098)u)^2. $
For opposite signs the difference is at least
$ 2x (x-0.26u)^2+0.04u(x-0.265u)^2, $
as $L(c)≥0.002809$ and $c≥0.114$. These arguments include zero.

= From a scalar inequality to the estimate we need
Take any finite table as in §4. Let $Y=20 K Z$ and $H=b Y abs(Y)$. Apply the claim in each cell to the signed root speed $z$, including zero on the unused fraction of the cell. Average the choices and integrate to obtain
$ integral H Z ≤ D+20J+integral L(b)abs(Y)^3. $
We will prove $integral L(b)abs(Y)^3 ≤ integral H Z$. That gives $D+20J≥0$. The compression argument of §4 drops balance if the table bound holds without it. For any continuous rate $v$ this gives $I+(1/20+F(2h))(A+B)≥0$. Let $h$ decrease to zero.
#mapping[Impact.Light.charge, mixed, all_tables, continuous and unbalanced. The final statement writes out the entire cost, with only continuity as a hypothesis.]

#pagebreak()
#top[A TWO-POLYNOMIAL CERTIFICATE][10. Recovering the source of the price]
Let $ell(t)=t^(-3/4)$ for $t>0$. Set $cal(B)=pi sqrt(2)<4.443$. For $h>0$ define
$ W_h (x)=3/4(h+x)^(-7/4) quad (x≥0), $
$ D_h v(t)=h^(-3/4)v(t)-integral_0^t W_h (t-r)v(r) dif r. $
The adjoint $D_h^∗$ reverses the direction of time. All limits on this page are tested against continuous functions on $[0,1]$. The Lean proof uses the sequence $h=1/(n+1)$.

= Response to a single step
For absolutely continuous $v$, integration by parts gives
$ D_h v(t)=ell(h+t)v(0)+integral_0^t ell(h+t-r) v'(r) dif r. $
For $v(t)=F(t-a)$ as in §3 with $0≤a≤1$, this vanishes at $t≤a$. For $t>a$ the positive integral tends increasingly as $h$ decreases to
$ integral_a^t (t-r)^(-3/4)(r-a)^(-1/4) dif r
=op("B")(1/4,3/4)=cal(B). $
The identities follow from linear rescaling and the reflection formula for the gamma function. Since $K Z$ is a finite linear combination of such functions, dominated convergence gives
#band[$ D_h Y →20 cal(B) Z. $]

= Response to a polynomial
Define $cal(A)$ on polynomials by multiplying the coefficient of $t^j$ by $a_j$, where
$ a_0=1, quad a_j=(4j)/(4j-3)a_(j-1) quad (j≥1). $
Indeed $D_h 1=ell(h+t)$. For $t^j$ with $j≥1$, the limit is $j op("B")(j,1/4)t^(j-3/4)$ by the same rescaling. The multiplier is $a_j$ by the beta integral recurrence. Each monomial calculation admits the integrable majorant $a_j ell(t)$.
Put $q=b p^2$, $f=cal(A)(p)$ and $g(t)=cal(A)(q(1- dot ))(1-t)$. We have
$ D_h p → ell(t) f(t), quad D_h^∗ q →ell(1-t) g(t). $
#mapping[Impact.Gap.Smooth, Pair, Weak, Inverse, Beta and Monomial in Slippage/Inverse.lean. Impact.Light.weak_P and weak_Q evaluate the two polynomials exactly.]

#pagebreak()
#top[A TWO-POLYNOMIAL CERTIFICATE][11. A positive remainder]
Set $w=abs(Y)/p$, $U=q w^3$ and $V=p w^3$. The positivity of $p$ makes all these functions continuous. For $0≤r≤t≤1$ we have
$ 3 H(t)Y(r) ≤ 3 q(t)p(r)w(t)^2 w(r)
  ≤ 2U(t)p(r)+q(t)V(r). $
The first step takes absolute values. In the second step the difference equals
$ q(t)p(r) (2 w(t)+w(r))(w(t)-w(r))^2 ≥ 0. $
Also $H Y=U p=q V$ pointwise.

= A comparison of three pairings
Multiply by $W_h (t-r)$ and integrate over the triangle. The terms with coefficient $h^(-3/4)$ cancel, since the three diagonal products coincide. Thus
$ 3 integral H D_h Y ≥ 2 integral U D_h p + integral V D_h^∗ q. $
For fixed $h>0$ all factors are bounded, so either order of integration is valid. Apply §10, with $H,U,V$ as continuous test functions. This gives
$ 60 cal(B) integral H Z ≥ integral p w^3 (2 b p f ell(t)+g ell(1-t)). $

= What remains to check
Define the polynomials
$ a=2 b p f, quad d=g, quad R=3 dot 88.86 p^2 L(b). $
Section 12 proves
#band[$ a(t) ell(t) + d(t) ell(1-t) ≥ R(t) quad (0<t<1). $]
Since $p w^3 R=60 dot 4.443 L(b) abs(Y)^3$ and $cal(B)≤4.443$, it follows that
$ integral H Z ≥ integral L(b) abs(Y)^3. $
Section 9 then proves Theorem 3, conditional only on the polynomial calculation.

The argument replaces a time-dependent price with a comparison involving two fixed polynomials. They were chosen by a numerical search. Checking them requires neither a numerical integral nor a search over trading rates.
#mapping[Impact.Light.X_eq, gap_nn, gap_area, compare and estimate. The code extends the divisor as $max(1,p)$ outside the interval to use globally continuous test functions.]

#pagebreak()
#top[A TWO-POLYNOMIAL CERTIFICATE][12. Four univariate sign tests]
For $0<t<1$ put
$ n_0 (t)&=1836000t+975392,\
  d_0 (t)&=1166875t^2+1610794t+33723,\
  n_1 (t)&=780625t^2+4832382t+453681,\
  d_1 (t)&=t(4876960t+1189728). $
Then $n_0/d_0≤ell≤n_1/d_1$. To see this, set $x=t^(1/4)$ and $z=(x-1)^2(5x-3)^2$. Direct multiplication gives
$ d_0 (t)-x^3 n_0 (t) $
$ = z (46675 x^4+75920 x^3+67446 x^2+19984 x+3747), $
$ n_1 (t)-x(4876960 t+1189728) $
$ = z (31225 x^4+99920 x^3+202338 x^2+136656 x+50409). $
Both expressions are nonnegative. The denominators are positive.

= Four corners
Treat the two powers as independent variables in the bounds just obtained, reflecting time for the second one. The expression is affine in each variable. Since $a,d$ can change sign, check all four endpoint combinations. For each $i,j in {0,1}$, write $overline(v)(t)=v(1-t)$ and form
$ C_(i j) = a n_i overline(d_j) + d d_i overline(n_j) - R d_i overline(d_j). $
These polynomials have degree at most 16. Each is nonnegative on the full unit interval by the following finite computation.

For each $l in {0,1,2,3}$ expand
$ C_(i j)((l+x)/4) = sum_(r=0)^16 c_r x^r. $
For $k=0,…,16$ compute $e_k=sum_(r=0)^k c_r binom(k,r)/binom(16,r)$. All 272 rationals so obtained are positive. The included #raw("check.py") gives the calculation. Indeed the binomial theorem gives
$ C_(i j)((l+x)/4)=sum_(k=0)^16 e_k binom(16,k) x^k(1-x)^(16-k). $
This expression is nonnegative for $0≤x≤1$, completing the proof.
#mapping[Impact.Light.rational_limits and support, slippage_interval. Lean checks the polynomial identities separately. For $j=0$ it combines the final two quarters into a single interval.]
