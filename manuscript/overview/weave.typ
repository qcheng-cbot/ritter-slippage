#import "layout.typ": *
#let title = "Regularity of the price fields and a sharper grid estimate for transient impact"
#show: paper.with(title)
#set text(size:13.6pt)
#set par(leading:.93em,spacing:1.2em,justify:false)
#block(above:0pt,below:12pt)[
 #set par(leading:8pt,justify:false)
 #text(size:21.7pt,weight:"bold",fill:dark)[Regularity of the price fields and a sharper\ grid estimate for transient impact]
 #v(6pt)
 #text(font:sans,weight:"bold",size:10.7pt)[Cheng Qian] #h(10pt)
 #fine[AI-generated research    /    Preprint]
]
#tag[Abstract][We study the normalized slippage threshold for square-root impact with causal decay of order $-1/4$. The two supporting price fields of a bounded relaxed optimizer have integrable derivatives and are absolutely continuous. A consequence is an explicit $O(n^(-7/4))$ error bound for the threshold on $n$ equal time cells, improving the previous exponent $3/2$. The proof couples the signed cost of merging cells to estimates on squared and cubed differences. A dyadic decomposition then improves the regularity of the prices twice. We also bound the loss from rounding by $2/n^2$.]

= 1. Results
Put $j(r)=r abs(r)$, $R(v)=op("sgn")(v)sqrt(abs(v))$ and
$ K f(t)=integral_0^t (t-u)^(-1/4) f(u) dif u. $
In the normalization of #ref("https://www.mdpi.com/3043-2405/1/1/2")[Ritter, §3.4], $s_∗$ is the least $s$ such that
$ integral v K R(v) + s integral (v^2+abs(v)) ≥ 0 $
for all continuous $v$ on $[0,1]$ of integral zero. Write $s_n$ for the threshold on $n$ equal time-sharing cells (§2), and $S_n$ for the rounded maximum (§10).
#band[#tag[Theorem 1][For all integers $n≥1$, with $c=10^(-2040)/2$, one has
$ c/n^2 ≤ s_∗-s_n ≤ frac(4 dot 10^33,n^(7/4)), quad 0≤s_n-S_n ≤ 2/n^2. $]]
The lower bound comes from the companion paper on the finite-grid gap. The exponents $7/4$ and $2$ leave an open question about the best order of the error. These constants are chosen for transparency in a formal proof. They do not improve the numerical enclosure in the companion reports.
#v(1fr)
#fine[OpenAI Codex generated the derivation, Lean proof, tests and text. The results await independent review. No claim of priority is made.]

#pagebreak()
#top[SETUP][2. The optimizer and earlier estimates]
At time $t$, let a probability law on signed roots spend fractions $p,q$ at $a≥0,-b≤0$, and $1-p-q$ at zero. Write $E_t$ for this average. Put
$ X=E_t j(r), quad Z=E_t r, quad I=integral X K Z, $
$ A=integral E_t r^4, quad B=integral E_t r^2. $
Balance means $integral X=0$. A table has a constant law on each cell. Its fee test is $I+s(A+B)≥0$. Time sharing permits arbitrarily fine alternation inside a cell. A single ordinary speed per cell would define a different approximation.

The earlier projection paper, on pp. 159–172 of this preprint, supplies the following results. They are proved in the Lean project. The larger relaxation has the same threshold. There is a measurable optimal law $m$ with $a,b≤24$, $A=B≥1/4000$, and $I+s_∗(A+B)=0$. We work with any such law.

#tag[Support][For some constant $L$, the two fields
$ Y=K Z + L, quad Q=K^* X, quad K^*X(t)=integral_t^1 (u-t)^(-1/4)X(u) dif u $
select the positive-share roots almost everywhere. Each minimizes
$ s_∗(r^4+r^2)+Y(t) j(r)+Q(t)r $
over all real $r$. Both $Y$ and $Q$ have modulus $3600 abs(t-u)^(3/4)$, since $abs(X),abs(Z)≤1200$.]

#tag[Projection][For $h=1/n$, replace $X,Z$ by separate cell means to compute a bill $J_h$. Compression preserves both means and $B$, and can only lower $A$. Writing $e(h)=J_h-I$, we know
$ 0≤e(h)≤9.9 dot 10^13 h^(3/2). $
On a grid of width $h$ translated by $-h/2$, extend both fields by zero and divide every cell integral by the full width. Its bill $J_h^prime$ satisfies $J_h^prime ≥ I-8 dot 10^7 h^(7/4)$. Indeed the two clipped cells have unchanged signed masses. The two price oscillations in the comparison cost at most $4 dot 10^7 h^(7/4)$ each by the trimming estimate.]
#mapping[Mesh.exists_best, Choice.support, Mesh.Best.compress, Mesh.Best.accurate, Mesh.Trim.mat and Weave.edge. From this page on, Lean names without another namespace are under Impact.Weave.]

#pagebreak()
#top[ACTIVE LEVELS][3. A quantitative chord inequality]
Fix a pair of real field values and a radius $delta≥0$. Call a root active if it has magnitude at most 24 and wins for some fields within $delta$ of that pair in each coordinate. Take the closed convex hull of $V_r=(j(r),r)$ over these roots. Write $P=(x,z),P'=(x',z')$, $d=x-x'$, $b=z-z'$ and $T(P,U,V)=det(P-U,V-U)$.

The earlier projection paper, §§4–5, gives the following two inequalities for any three points of this hull, with $E=120000 delta$,
$ abs(T(P,P',U))≤ E/2, quad d b ≥ -E. $
#tag[Lemma 2][For the same hull,
$ abs(d)^2 + abs(b)^3 ≤ 104 d b + 5 dot 10^7 delta. $]

*Proof.* Set $D=abs(d)$ and $B_0=abs(b)$. Subtract the determinants at two generating points $V_r,V_s$. With $u=abs(r-s)$, $v=abs(j(r)-j(s))$ this implies
$ abs(D u-B_0 v)≤E, quad u^2≤2v, quad v≤48u. $
The last two follow by separating like and unlike signs of the roots. The width of the hull along any linear functional is at most the supremum of the widths on generating pairs.

If $D≤96B_0$ then $D^2≤96D B_0$. Otherwise select a generating pair with $v>D/2$. Then $D u≤ B_0 v+E ≤ D u/2+E$ and $D^2≤192E$.

If $B_0^2≤8D$ then $B_0^3≤8D B_0$. Otherwise take $u>B_0/2$. We have
$ B_0 u^2/2≤B_0 v≤D u+E≤B_0 u^2/4+E, $
so $B_0^3≤16E$. Adding the two bounds and using $abs(d b)≤d b+2E$ gives $104d b+416 E$, which suffices. $square$

This estimate survives integration over cells even at a branch change or a zero root. No inverse function of the minimizing root is used.
#mapping[Mesh.Hull.triangle and Mesh.Hull.chord are the earlier estimates. Weave.Chord contains hull_out, bill_metric, pressure, pressure_x, pressure_z and pressure_both.]

#pagebreak()
#top[CORRELATIONS][4. A common bound for many intervals]
Suppose a nondecreasing $b$ on $[0,1]$ has $b(1)-b(0)≤M$, $M≥1$. Require that for $0≤s≤u≤t≤1$, $t-s≥h$,
$ max(abs(Y(u)-Y(s)),abs(Q(u)-Q(s)))≤ b(t)-b(s). $
Write $P_i=(x_i,z_i)$ for means on $(i h,(i+1)h]$, extending by zero. Put $t_i=max(0,min(1,i h))$ and
$ r_i=10^12(b(t_i)+b(t_(i+1))+bold(1)_(i≥0)+bold(1)_(i≥n)), quad D=4 dot 10^12 M. $
For $i≤k≤l$ the following two quantities are at most $r_l-r_i$,
$ abs(x_l-x_i)^2+abs(z_l-z_i)^3-104(x_l-x_i)(z_l-z_i), quad
 abs(T(P_i,P_k,P_l)). $
For $0≤i<l<n$ apply §3 with radius $b(t_(l+1))-b(t_i)$. This fits because $t_(i+1)≤t_l$. Across a boundary the extra unit in $r/10^12$ suffices by $abs(x_i),abs(z_i)≤1200$. Outside the trading day the points vanish. If $i=l$ then both quantities vanish.

Define $R_j=h sum_i x_(i+j) z_i$, $S_j=R_j+R_(-j)-2R_0$, $H_j=R_j-R_(-j)$ and $V_j=sum_i(abs(x_(i+j)-x_i)^2+abs(z_(i+j)-z_i)^3)$. For integers $j,k≥0$,
#band[$ h V_j + 104 S_j ≤ j h D, quad
 abs(H_j+H_k-H_(j+k)) ≤ (j+k) h D. $]
Indeed $S_j$ is minus $h$ times the sum of products of the two increments. The odd difference is $h$ times the sum of determinants at indices $i,i+j,i+j+k$. For any finite run of $i$, the sum of $r_(i+j)-r_i$ is at most $j D$ by telescoping. All nonzero summands on the left have finite support.

For $t-s≥h$, the direct Hölder estimate gives
$ 3600 (u-s)^(3/4)≤ 3600 h^(-1/4)(t-s). $
Thus we may take $b(t)=3600 n h^(3/4)t$. Later we replace this growing budget by a constant.
#mapping[Gauge, Gauge.hulls, Gauge.tension, pay_sum, Tension.chords, bend_sum, Tension.oddPart and basic_gauge. Only cells on the grid of origin zero enter the two inequalities.]

#pagebreak()
#top[THE KERNEL][5. Weights for combining consecutive cells]
Write $P(t)=16/21 max(t,0)^(7/4)$ and $w_j=P(j-1)-2P(j)+P(j+1)$. For this page and the next two use grid width $h=1/n$ with $n$ even. Let $rho=2^(-1/4)$, and put
$ A_j=cases(
 (w_(j-1)+2 w_j + w_(j+1))/8 & "if " j " is even",
 w_j/2 & "if " j " is odd"
), quad d_j=A_(j-1)-2A_j+A_(j+1). $
These $A_j$ are auxiliary weights. In particular $rho=2^(3/4)/2$ and $0≤A_j≤1$. 

The two possible pairings of the fine cells have total bill
$ J_(2h) + J_(2h)^prime = 2J_h + 2h^(3/4) sum_j d_j R_j. $
Indeed the original bill is $h^(3/4) sum_j w_j R_j$. Summing products of paired means at coarse lag $k$ gives $(2R_(2k)+R_(2k-1)+R_(2k+1))/2$ for the sum of the two correlations. The identity follows from $A_(2k)=rho w_k/2$ and the definition at odd indices.

The companion paper establishes these bounds and proves $A_(j+1)≤A_j$ for $j≥1$, $d_j≥0$ for $j≥2$, $d_j=0$ for $j< -1$, and $sum_(j=2)^N j d_j≤2$. Also $d_1+d_(-1)=32/21 (1-rho)^2≥1/50$, although $d_1<0$.

= Decay at powers of two
Convexity of the unit weights at $j≥2$ gives $w_j/2≤A_j$ for $j≥1$, including equality for odd $j$. Hence $A_(2^l)≤(6/7)^l$. Put $Delta_N=A_N-A_(N+1)$ and $W_N=A_N+N Delta_N$. For $1≤m≤N$,
$ sum_(j=2)^N max(j-m,0)d_j=A_m-A_N-(N-m)Delta_N. $
This follows by telescoping twice. The left side vanishes for $m>N$. For $N=2^(a+1)$ take $m=N/2$ to obtain $0≤Delta_N≤W_N≤2(6/7)^a$. Choose $N≥n$ of this form with $W_N≤2h$.
#mapping[Mesh.join_bill, Mesh.diff_nn, Mesh.moments, diff_gap, aux_shrink, strip_sum, tail_aux and long_enough. This finite truncation includes all nonzero correlations.]

#pagebreak()
#top[THE SIGNED SUM][6. Removing the linear part of the odd correlation]
Let $N=2^l$ as in §5. For $1≤j≤N$ define
$ E_j=H_j-j H_1, quad C_l (j)=sum_(i=0)^(l-1) max(j-2^i,0). $
Then $abs(E_j)≤2 C_l (j) h D$. To see this, bisect $j≥2$ into $p=floor(j/2)$ and $q=j-p$. The two halves are at most $2^(l-1)$. By §4 the sum of their errors differs from $E_j$ by at most $j h D$. The exact identity
$ C_l (j)=j-1+C_(l-1) (p)+C_(l-1) (q) $
proves the claim by induction since $j≤2(j-1)$, and $E_1=0$. Using the positive-part sum in §5 gives
$ sum_(j=2)^N C_l (j)d_j ≤ sum_(i=0)^(l-1) A_(2^i) ≤ 7. $
Together with $S_j≤j h D$ this bounds $sum_(j=2)^N (S_j+E_j)d_j$ by $16h D$.

= The two exceptional lags
Put $B_d=sum_j d_j R_j$. Summing the zeroth and first moments of $d_j$ through $N$ yields $-Delta_N,-W_N$ respectively. Thus
$ 2B_d=(d_1+d_(-1))S_1+sum_(j=2)^N (S_j+E_j)d_j-W_N H_1-2Delta_N R_0. $
The last two terms together are at most $6h D$ since $abs(H_1),abs(R_0)≤D$ by the bounded means. The first term on the right is at most $S_1/50+4h D$, since $S_1≤h D$ and $1/50≤d_1+d_(-1)≤4$. By §4, $104 S_1+h V_1≤h D$. Combining the inequalities gives
#band[$ 10400 B_d + h V_1 ≤ 200000 h D. $]
The linear term $j H_1$ could instead have been estimated by a growing multiple of $j h D$. Its signed cancellation is what allows a uniform estimate.
#mapping[credit_cut, Tension.excess, credit_total, signed_sum, finite_decomp, Tension.edge_fee, Tension.one_fee and Tension.gain.]

#pagebreak()
#top[THE RECURSION][7. Cost and adjacent differences]
For every $n$ let §4 hold with budget $U(n)≥1$. Assume $U(2n)≤5U(n)/4$. Reset $h=1/n$ and $r=h/2$. Write $V(r)$ for $V_1$ at width $r$. We claim
#band[$ e(h)≤10^15 h^(7/4) U(n), quad V(r)≤2 dot 10^19 U(2n). $]
*Proof.* Use §§5–6 with fine width $r$ and $D=4 dot 10^12 U(2n)$. The shifted coarse bill satisfies the clipping estimate of §2. Combining these facts gives
$ 5200(e(h)-2e(r))+r^(7/4) V(r)≤10^18 r^(7/4)U(2n). $
Indeed the right side before enlargement consists of $8 dot 10^17 r^(7/4) U(2n)$ plus at most $5200 dot 8 dot 10^7 h^(7/4)$. We used $h^(7/4)≤4r^(7/4)$ and $U(2n)≥1$.

Set $L(h)=10^15 h^(7/4)U(n)$. Since $2^(3/4)≥8/5$, $L(r)≤25 L(h)/64$. The inequality $(2+1000/5200) dot 25/64 < 1$ ensures that dropping the nonnegative variation term gives
$ e(h)-L(h)≤2(e(h/2)-L(h/2)). $
Iterating $k$ times leaves at most $2^k e(h/2^k)$. This tends to zero by the $3/2$ bound in §2. Thus $e(h)≤L(h)$. Substitute this bound at width $r$ into the coupled inequality and use $e(h)≥0$ to obtain the second assertion. $square$

= Why keep the variation term?
We may start with $U(n)=3600n^(1/4)$ by §4. The first conclusion alone would recover the earlier rate. The second controls how much the input to each price changes on passing from $n$ to $2n$ cells. This will give a smaller budget, to which the same result applies again.

#mapping[combined, Rates.single, Rates.iterate, Rates.error, Rates.variation and initial_rates. The terminal estimate uses the already proved grid error on the same optimal law.]

#pagebreak()
#top[REGULARITY][8. Prices of pairs of cells]
For $f=X$ or $Z$ let $f_h$ be its cell-average projection, $h=1/n$. The projected prices $K Z_h$ and $K^* X_h$ differ from their targets by at most $14400 h^(3/4)$ at every time in $[0,1]$. For a proof, use the lower step kernel of the projection paper. On an ordered pair of cells use the kernel at the largest lag, and use zero otherwise. The difference has row and column mass at most $4/3 (2h)^(3/4)$. Means preserve the step-kernel contribution. Both input magnitudes are at most 1200, giving a bound $7200 h^(3/4)$ on $(0,1]$. At zero compare with $h$ and use the two Hölder moduli.

Put $F(t)=4/3 max(t,0)^(3/4)$. The images of a cell $(a,b]$ under the two operators are
$ F(t-a)-F(t-b), quad F(b-t)-F(a-t). $
Each is the primitive of an integrable function with $L^1$ norm at most $3(b-a)^(3/4)$ on the unit interval. In fact the derivatives are differences of translates of the causal kernel, or their reflections. Integrating the absolute difference by splitting at the two endpoints gives at most $2 F(b-a)$.

= Haar differences
Let $r=h/2$ and let $d_i$ be the left child mean of $f$ minus the right child mean in parent $i$. The difference $f_r-f_h$ equals $d_i/2$ on the left and $-d_i/2$ on the right. Thus either price difference has derivative norm at most $L_f=3 r^(3/4) sum_i abs(d_i)$. Put $q=r^(1/4)$. For every $T>0$,
$ (L_X+L_Z) T^2 ≤ 3 T^3 + 7200 q V(r). $
Use $y(q T)^2 ≤(q T)^3+y^3$ for $y=abs(d_i)$ and multiply by $3q$. For $X$ bound $y^3≤2400 y^2$. The selected adjacent pairs are disjoint and $2n r=1$. Their sum of squared or cubed differences is bounded by the sum over all adjacent pairs, including the two boundary jumps. By §7 it follows that
$ L_X+L_Z≤4T quad "if" quad 2 dot 10^23 q U(2n)≤T^3. $
#mapping[prices_unit, pulse_dev, mirror_dev, PulseLaw.haar, PulseLaw.detail, evens_le, load_bound and loads. The L¹ estimate uses translated kernels without differentiating at their singularities.]

#pagebreak()
#top[REGULARITY][9. Two improvements in the price budget]
#tag[Theorem 3][For every optimizer satisfying §2, $K Z$ and $K^* X$ each have an integrable density of increments of norm at most $5 dot 10^14$. In particular both functions are absolutely continuous.]

*Proof.* On the step from width $h=2^(-k)$ to $r=h/2$ use first $U(n)=3600n^(1/4)$. Then $q U(2n)=3600$ and §8 permits $T=10^9$. The projection of either price onto $2^k$ cells, meaning the price of the projected input, has derivative norm at most $3600+4 dot 10^9 k$. The base bound is the estimate for one cell in §8.

For arbitrary $n$, take $k=2(floor(log_2 n)+1)$. The two projected prices approximate the true prices with uniform error at most $14400/n$. Let $b(t)$ be the sum of their accumulated absolute derivative integrals up to $t$ plus $28800 t$. It meets §4 at width $1/n$. Its total increase is bounded by
$ U(n)=2 dot 10^10 (8+floor(log_2 n)), quad U(2n)≤5U(n)/4. $

Repeat the argument with this budget. On dyadic levels, $q$ drops by a factor at most $6/7$ and $U(2n)$ increases by a factor at most $9/8$. Their product changes by a factor at most $27/28 < (99/100)^3$. Thus $T=10^12(99/100)^k$ is admissible from level zero onward. The derivative norms of the differences now sum to at most $4 dot 10^14$.

Completeness of $L^1$ gives a sum $g$ of these derivatives and the initial one. Integration over any subinterval is a continuous linear functional on $L^1$. The increments of the projected prices telescope, and the prices converge uniformly. Thus the increment of the limiting price on every $(s,t]$ equals $integral_s^t g(u) dif u$. $square$

Use the accumulated integrals of the absolute densities of the true prices in §4. The constant $U(n)=2 dot 10^15$ suffices. By §7 we obtain
$ e(h)≤2 dot 10^30 h^(7/4), quad V(h/2)≤4 dot 10^34. $
#mapping[The two iterations are checked by first_pass, density_coarse, log_rates, dy_log, second_pass, limit_density, densities, final_rates, accuracy and changes. Lean proves the integrable primitive representation.]

#pagebreak()
#top[THE FINITE PROBLEM][10. Compression and rounding]
Apply §2 to the optimizer and write $A'≤A$ for the quadratic charge of the compressed table. Then $0≤J_h+s_n(A'+B)$ while $I+s_∗(A+B)=0$. Hence
$ (s_∗-s_n)(A+B) ≤ e(h). $
Since $A+B≥1/2000$, this proves the first upper estimate in Theorem 1. The lower estimate is #raw("Floor.all_grids"), proved in the companion paper on pp. 173–184.

= A sharper estimate for the same integer codes
For any nonzero balanced table, normalize the unweighted sum of the absolute cell volumes on each sign to one by a common change of scale. Here a volume $p_i$ is a time fraction $d_i$ times the absolute rate in the cell. Its root moment is $q_i=sqrt(d_i p_i)$ and energy is $p_i^2/d_i$, zero for zero share. For unrounded normalized tables $B=2h$. The identically zero table is harmless.

On each sign let $M=16n^7$, $C_i=floor(M p_i)$, $D_i=floor(M d_i)$ and $c_i=C_i/(M+2)$. Replace $d_i$ by $(D_i+1)/(M+2)$ and $p_i$ by $c_i$ times the sum of $c_j$ on the opposite sign. This maintains balance. Both charges can only fall. With $delta=h^3$, the elementary rounding inequalities give
$ abs(X'_i-X_i)≤2delta^2, quad abs(Z'_i-Z_i)≤2delta, quad abs(Z'_i)≤1. $
Indeed the one-sign volume error is at most $(3n+3)/(M+2)$ and the squared root-moment error is at most $(3n+5)/(M+2)$.

With $J,J'$ the unrounded and rounded bills, the row mass of $K$ is at most $4/3$. Retain $integral abs(X)≤B$ to get
$ J'-J ≤ 2delta^2+8/3 delta B ≤8h^4. $
Define $S_n$ as the maximum of $max(0,-J'/(2sqrt(A' B')))$ over all codes as in §11. For every scale parameter $u≥0$, $4u h^3≤h(u^2A+B)$ by $A≥B^2$. For the rounded table $u J'+S_n(u^2A'+B')≥0$. Adding $2h^2$ to $S_n$ therefore pays for $u(J'-J)$ on returning to the original charges. This proves $s_n≤S_n+2h^2$. Every valid code gives a balanced table, so $S_n≤s_n$.
#mapping[real_bound, row_price, weighted_fee, pack_control, accurate_book, rounding and both_rounding. The two occurrences of primed charges refer to the output of the operation under discussion.]

#pagebreak()
#top[COMPUTABLE VALUE][11. A rational series and checks]
For each $k=0,1,…$ take $n=16^k$, $M=16n^7$. Enumerate all arrays of the four integers of §10 in $[0,M]$ per cell. Require the two $D_i$ to sum to at most $M$ in each cell. The formula in §10 defines a balanced pair of reconstructed volumes for every array. Set a score with zero denominator to zero. The elementary value of a table is computed using $W_(i j)=n^(-7/4) w_(i-j)$ for its bill. Exact interval bounds on square and fourth roots suffice for the arithmetic.

Approximate $S_n$ by a rational $E_k$ within $1/p$ with $p=6 dot 128^k$. The project uses the rational routine #raw("Impact.Numeric.algorithm"). Define
$ L_0=0, quad L_(k+1)=max(L_k,E_k-1/p), quad a_k=L_(k+1)-L_k. $
#band[#tag[Corollary 4][The critical fee has the representation
$ s_∗=sum_(k=0)^infinity a_k, quad a_k≥0, quad 0 < s_∗-L_(k+1)≤frac(5 dot 10^33+1,128^k). $]]
Indeed $E_k-1/p≤S_n≤s_n<s_∗$ by Theorem 1, and $s_∗-S_n≤5 dot 10^33 n^(-7/4)$. Use $16^(7/4)=128$, account for both rounding directions, and telescope. This is an asymptotic error guarantee for a finite procedure. The number of unfiltered codes is $(M+1)^(4n)$. The large prefactor and the size of the search matter in practice.

= Scope and audit
The application is the transient example of Gordon Ritter, #ref("https://doi.org/10.3390/investment1010002")[Price Manipulation Theorems for Nonlinear Transient Impact Models], #emph[Investment] 1 (2026), article 2, §3.4. The proofs depend on the normalized impact and slippage laws. No statistical inference or market data are involved.

The formal development uses Lean 4.24.0. Two Python programs check exact finite identities independently of Lean. The package documents the dependency and axiom audits. A reader should compare the definitions of time sharing, the scalar cost and the exponential tail with those in the formal statements.
#mapping[Impact.Detail.estimate, term, exact_series, gap, solution and finite_test. The statements slippage_detail and slippage_pair in Impact/Horizon/Lattice.lean give the integral criterion and both grid estimates.]

