#import "layout-Grid-Gap.typ": *
#let title = "A three-halves projection bound for the slippage threshold"
#show: paper.with(title)
#block(above:0pt,below:14pt)[
  #set par(leading:5pt,justify:false)
  #text(size:22pt,fill:dark,weight:"bold")[A three-halves projection bound\ for the slippage threshold]
  #v(6pt)
  #text(font:sans,weight:"bold",size:10.8pt)[Cheng Qian] #h(10pt)
  #fine[AI-generated research    /    Preprint]
]
#tag[Abstract][We approximate the sharp common fee in a square-root execution model with quarter-power decay. On a fixed grid of $n$ identical time cells, allow a buy level, a sell level and idle time in each cell. The least safe fee in this class differs from the continuous cutoff by at most $1.98 times 10^17 n^(-3/2)$. The estimate holds for every positive integer $n$. A separately rounded finite table has the same order of error. The proof uses the geometry of the active speeds of one optimizer, an identity for correlations at doubled lags and a comparison of shifted grids. The constant is large and we make no claim of optimality for the exponent.]

= 1. The question
For a continuous rate $v$ on $[0,1]$ with $integral v=0$, put
$ j(r)=r abs(r), quad r(v)=op("sgn")(v)sqrt(abs(v)), quad
 K f(t)=integral_0^t (t-u)^(-1/4) f(u) dif u. $
Unspecified integrals are over the unit interval. Write $s_∗$ for the least number $s$ making
$ integral v K(r(v)) + s integral (v^2 + abs(v)) ≥ 0 $
for every such round trip. This is the normalization of Ritter [1, §3.4]. A convergent rational series with a computable tail is one way of specifying the value. Here we improve the asymptotic number of time cells needed for a given tail guarantee.

#band[The proof concerns the *value* of an optimization problem. It gives no uniform approximation rate for the trading speed of an arbitrary investor. All results concern this particular normalized cost.]
#mapping[The theorem slippage_criterion in Impact.lean expands the integrals. The accompanying Lean project has its own dependency closure and uses a three-cell example to prove positivity.]

#pagebreak()
#top[THEOREMS][2. The two approximations]
At a time $t$, a mixture uses a nonnegative root $a$ for a fraction $p$ and the root $-b≤0$ for a fraction $q$, where $p,q≥0$ and $p+q≤1$. Its remaining time is idle. Write
$ X=p a^2-q b^2, quad Z=p a-q b, $
$ A=integral (p a^4+q b^4), quad B=integral (p a^2+q b^2), quad I=integral X K Z. $
Volume balance means $integral X=0$. A table is a mixture constant on each of finitely many cells. Its cost is $I+s(A+B)$. Time sharing in this sense describes a limiting cost as the alternation becomes fine inside each cell.

#tag[Theorem 1][Let $s_n$ be the least nonnegative fee safe for every balanced table on the $n$ equal cells starting at zero. For all $n≥1$,
$ 0≤s_∗-s_n≤frac(198000000000000000,n^(3/2)). $
The table fee is safe also at equality. The conclusion includes $n=1$.]

#tag[Theorem 2][Let $S_n$ be the finite maximum in §12, with at most $(16n^7+1)^(4n)$ codes. Then
$ 0≤s_∗-S_n≤frac(198000000000000001,n^(3/2)). $]

#tag[Corollary][For integer $k≥0$ one can use $n=min(16^k,4^(k+19))$ to obtain rational estimates and a nonnegative rational series of sum $s_∗$ with error at most $4/8^k$ after $k+1$ terms. See §13.]

= Scope of the improvement
In a table, the mean signed root $Z$ and the mean rate $X$ carry different information. One cannot replace $Z$ by $r(X)$. For example, spending $4/5$ of a cell buying at rate $1$ and $1/5$ selling at rate $4$ gives $X=0$ and $Z=2/5$. Counting the cells in this theorem puts no upper bound on how often an ordinary trading path changes sign.
#mapping[Impact.Ritter.at_cut, grid_convergence and finite_grid. Impact.Accelerated.cells_le, exact_series and tail give the corollary.]

#pagebreak()
#top[STARTING POINT][3. Facts about bounded mixtures]
We recall the inputs from [2, §§3–4, 7, 10–12, Appendix B]. Their proofs are included in the formal project. Write $s=s_∗$ throughout §§3–11.

#tag[Projection][Safety for continuous paths implies safety for all balanced tables. To see why, repeat the cell proportions in smaller subcells, with identical continuous ramps on each active portion. Balance is preserved. The singular strip along the diagonal has total kernel mass going to zero. Conversely, averaging the two signs of a bounded measurable mixture over each cell preserves both mean fields, in the sense of cell averages, and preserves $B$. It can only reduce $A$.]

For one side, write $d,p,q,e$ for the averages of its occupied fraction and of that fraction times the second, first and fourth powers of root magnitude. Use root $p/q$ for time $q^2/p$ if $p>0$. Indeed $q^2≤d p$ and $p^3≤q^2 e$ by Hölder. The zero case requires no occupied time. Thus if $J$ denotes the impact of the averaged fields on a balanced grid, $J+s(A+B)≥0$.

#tag[Attainment][A three-cell table gives $s>0.02192>1/50$. There is a measurable balanced optimizer $m$ with root magnitudes at most $sqrt(512)<24$ such that]
$ A=B≥1/4000, quad I+s(A+B)=0. $
The existence proof clips a normalized maximizing sequence with a balance correction. It passes to simultaneous weak limits of the signed-side moments. Linear inequalities preserve the preceding moment constraints and the impact passes to the limit by compactness. We use only this bounded optimizer from now on.

#tag[Support][For some constant $L$, set $Y=K Z+L$, $Q=K^∗ X$ with the adjoint integrating from $t$ to $1$. For almost every $t$, every occupied root, including zero when idle time is present, minimizes over all real $u$ the function]
$ H_(Y,Q)(u)=j(u)Y+u Q+s(u^4+u^2). $
The multiplier enforces balance. This support property follows by testing the first variation against measurable replacements on sets, first for rational roots and then by continuity.
#mapping[Impact.Relax.attained, Schedule.average, Impact.Choice.support and Impact.Mesh.exists_best. No regularity of the mixing proportions is assumed.]

#pagebreak()
#top[LOCAL GEOMETRY][4. Three active levels]
Call a root $u$ active relative to $(y,q,delta)$ if $abs(u)≤24$ and it minimizes $H_(Y_u,Q_u)$ for some fields with $abs(Y_u-y),abs(Q_u-q)≤delta$. Here $delta≥0$. Suppose $0≤a≤b$, $b>0$, are both active. We claim
$ (b-a)b^2≤10^4 delta, quad (b-a)c^2≤10^4 delta $
where the second bound assumes that $-c$ is also active and $c≥b$.

Stationarity at $a$ gives $Q_a=-4s a^3-2(s+Y_a)a$. Comparing with zero for $a>0$ yields $s+Y_a+3s a^2≥0$. For $a=0$ one has $Q_a=0$ and comparison with $b$ gives $s+Y_a+s b^2≥0$. In both cases
$ Q_a≤2s a^3, quad s+Y_a+s(2a^2+b^2)≥0. $
Subtract the stationary equations at $a,b$. Since the fields differ by at most $2delta$ in each coordinate,
$ (b-a)(4s(b^2+a b+a^2)+2(s+Y_a))≤98delta. $
The bracket is at least $2s b^2$ and also at least $2(s+Y_a)$. The first claim follows. At $-c$, the corresponding equation is
$ Q_(-c)=4s c^3+2(s-Y_(-c))c. $
Since $Q_(-c)≤2s a^3+2delta$ and $c≥a$, we obtain
$ 2c(s-Y_a)+2s c^3≤98delta. $
Multiply by $(b-a)/c≤1$ and add $2(b-a)(s+Y_a)≤98delta$. This proves the second claim since $s>1/50$.

= An area bound
Write $V_u=(j(u),u)$ and $T(P,R,U)=det(P-R,U-R)$. Permute the three levels and, if necessary, reflect all signs to get two nonnegative levels $a≤b$. If all three are nonnegative take the extreme two. Put $M=max(b,abs(c'))$ for the third level $c'$. Factoring $b-a$ gives
$ abs(T(V_a,V_b,V_(c')))≤6(b-a) M^2 ≤60000delta. $
The identical-level case includes $a=b=0$. Reflection preserves the absolute determinant.
#mapping[Impact.Mesh.Roots and Triangle. The branch at zero is checked separately. Bounds on the two fields are local and can come from different points for every level.]

#pagebreak()
#top[LOCAL GEOMETRY][5. From active levels to cell averages]
Let $cal(H)$ be the closed convex hull of the active $V_u$ for a fixed $(y,q,delta)$. In the formal proof a point belongs if it satisfies every affine inequality valid on the generating set. This convention allows integration without choosing a measurable enumeration of that set.

#tag[Lemma][For $P=(x,z)$, $R=(x',z')$, $U in cal(H)$, with $P,R$ also in $cal(H)$, put $e=60000delta$. Then]
$ abs(T(P,R,U))≤e, quad (x-x')(z-z')≥-2e. $
*Proof.* The determinant is affine in each point separately. Transfer both bounds of §4 in succession to the three hull points. Set $d=x-x'$, $b=z-z'$. If $d b<0$, subtract the two determinant bounds at $V_r,V_u$ to get
$ abs(d(r-u)-b(j(r)-j(u)))≤2 e. $
The monotonicity of $j$ implies $d(r-u)≤2 e$ since the two signed terms on the left agree in sign. Average the first root against $R$ and the second against $P$ using the affine inequalities defining the hull. This gives $-d b≤2 e$. For $d b≥0$ there is nothing to prove. $square$

= Applying the lemma
Put $omega(t)=abs(t)^(3/4)$. Both $X$ and $Z$ of the optimizer have absolute value at most $1200$. A direct translation estimate for the one-sided kernel gives
$ abs(Y(t)-Y(u)), abs(Q(t)-Q(u)) ≤ 3600 omega(t-u). $
Indeed a time increment of length $d$ adds kernel mass $4d^(3/4)/3$ and reduces the previous weights by at most that much. Reflection handles the backward field. By §3 any set of cells inside a window of length $w$ in the day has all its average vectors in the same hull, using the fields at one endpoint and $delta=3600 omega(w)$.

#band[This argument does not require choosing a single minimizing root when two levels tie. The area estimate controls the whole convex hull, including mixtures that move a long way along a line segment.]
#mapping[Impact.Mesh.Hull.triangle, Hull.chord and Best.profile. The field estimates are in Impact.Phase.Holder. In the next sections we use the common constant $S=10^12$.]

#pagebreak()
#top[THE EXTENDED GRID][6. The two lag estimates]
For $h=1/n$ and $0≤a<h$ use the cells $(i h-a,(i+1)h-a]$, $i in ZZ$. Extend $X,Z$ by zero off the day. Write $P_i=(x_i,z_i)$ for averages with denominator $h$, even at the two ends. Only $0≤i≤n$ can contribute. For integer $j$ put
$ R_j=h sum_i x_(i+j) z_i, quad H_j=R_j-R_(-j), quad S=10^12. $
For every $j≥1$ we claim
$ R_j+R_(-j)-2R_0≤S omega(j h), quad abs(H_j)≤S omega(j h). $
Also $abs(R_0)≤S$. All the sums here are finite after dropping zero terms.

= Two cancellations
Expanding the following sums and translating indices yields
$ R_j+R_(-j)-2R_0=h sum_i (x_(i+j)-x_i)(z_i-z_(i+j)), $
$ 2H_j-H_(2j)=h sum_i T(P_i,P_(i+j),P_(i+2j)). $
Take $1≤j≤n$. For $1≤i$ and $i+2j<n$ the cells fit in a window of length at most $3j h$. Section 5 applies with $delta≤10800 omega(j h)$. Thus each interior summand in the first sum, and each absolute summand in the second, is bounded above by $1.5 times 10^9 omega(j h)$. There are at most $n$ interior terms.

The remaining terms lie in $[-2j,0] union [n-2j,n]$ and each has magnitude at most $2 times 10^7$ from the sup bounds. Their total after multiplication by $h$ is bounded by $1.2 times 10^8 j h$. As $j h≤omega(j h)$, each of the two sums with the indicated sign or absolute value is at most $10^10 omega(j h)$.

For $j>n$ use vanishing and $abs(R_0)≤2 times 1200^2$. Otherwise descend from the doubled lag using
$ 2 abs(H_j)≤10^10 omega(j h)+abs(H_(2j)), quad 2^(3/4)≤12/7. $
This proves both claims by finite induction since $10^10+12 S/7≤2S$.
#mapping[Impact.Mesh.Track, Moments, Correlations and Slab. The sign in the first identity gives only an upper bound. Both signs in the second identity are controlled.]

#pagebreak()
#top[THE EXTENDED GRID][7. A second difference with one exception]
Define $P(t)=(16/21)max(t,0)^(7/4)$, and in this section use $Delta b_j=b_(j-1)-2b_j+b_(j+1)$. The weights $W_j=Delta P(j)$ are the integrals of the causal kernel over the unit square with the later variable translated by $j$. Thus $W_j=0$ for $j<0$, $W_0=16/21$, and the weights are nonnegative, at most $2$, and decreasing for $j≥1$. Convexity of $t^(-1/4)$ on positive arguments gives $Delta W_j≥0$ for $j≥2$ by integration. An endpoint of measure zero causes no difficulty.

Put $rho=2^(-1/4)$. The double-step identity is
$ W_(2k-1)+2W_(2k)+W_(2k+1)=4rho W_k. $
Define
$ A_j=cases((W_(j-1)+2W_j+W_(j+1))/8 & "for even "j,
 W_j /2 & "for odd "j), quad D_j=Delta A_j. $
By substitution,
$ D_(2k)=rho W_k-W_(2k), quad D_(2k+1)=rho/2(W_k+W_(k+1))-W_(2k+1). $
For $j≥2$ the even case has $D_j=Delta W_j/4$. In the odd case
$ D_j=(Delta W_(j-1)+4 Delta W_j+Delta W_(j+1))/8. $
Consequently $D_j≥0$ for all $j≥2$. For $j< -1$ the coefficients vanish. The term $D_1$ is negative, but the sum with its opposite lag satisfies
$ D_1+D_(-1)=2(1-rho)^2 W_0≥0. $

= Finite tails
We have $0≤A_j≤1$ and $abs(D_j)≤2$. Since the differences $A_(j+1)-A_j$ are nondecreasing for $j≥1$, a positive one would contradict boundedness. For every $n≥1$, telescoping gives
$ sum_(j=-1)^n D_j=A_(n+1)-A_n, quad sum_(j=2)^n j D_j≤2, quad
 n(A_n-A_(n+1))≤2. $
Indeed the weighted sum is $2A_1-A_2-A_n-n(A_n-A_(n+1))$ and is nonnegative.
#mapping[Impact.Mesh.Weight, Bend and Tel. The estimate uses no infinite sum of the bare weights. The single-letter sequences in this section are separate from the quadratic expense.]

#pagebreak()
#top[THE EXTENDED GRID][8. Two ways to merge adjacent cells]
Write $J(h,a)$ for the impact of the two step fields in §6, integrated on their full cells, including their extensions. Scaling the weights gives
$ J(h,a)=omega(h) sum_j W_j R_j. $
Grouping the cells in consecutive pairs gives a grid of width $2h$. The pairing can start at index zero or at index $-1$. If $R'_k,R''_k$ are the two coarser correlation arrays, expansion gives
$ R'_k + R''_k = (2R_(2k)+R_(2k-1)+R_(2k+1))/2. $
The average in each coarser cell is half the sum of its two entries. After multiplication by $omega(2h) W_k$, summing and using §7, we obtain
#band[$ J(2h,a)+J(2h,a+h)-2J(h,a) = 2omega(h) sum_j D_j R_j. $]

= Bounding the gain
Subtract $R_0$ from each $R_j$ on the support $-1≤j≤n$. The total constant part is at most $2S/n≤2S omega(h)$. For the lags $±1$ write their contribution after subtraction as
$ frac(D_1+D_(-1),2)(R_1+R_(-1)-2R_0)+frac(D_1-D_(-1),2) H_1. $
The first coefficient is nonnegative. Section 6 controls this expression from above by $4S omega(h)$. For $j≥2$, §6 gives $R_j-R_0≤S omega(j h)≤S j omega(h)$. Nonnegativity of the remaining $D_j$ and the first moment estimate bound these terms by a further $2S omega(h)$.

Using this total bound of $8S omega(h)$ on the grid of width $h/2$ now gives, whenever $0≤a<h/2$,
$ J(h,a)+J(h,a+h/2)≤2J(h/2,a)+16S omega(h)^2. $
The coarser width in this last formula again divides one exactly.
#mapping[Impact.Mesh.Merge, Bill, Lags.gain and Profile.join. The extended-grid identity is algebraic. Only the lag estimates need the local optimality conditions.]

#pagebreak()
#top[THE HORIZON][9. Shifting the origin and clipping the ends]
The pairing identity uses full cells. Safety holds on the original horizon. Two estimates link these descriptions. We give details because an extension by zero need not leave the cost of a projected path unchanged.

= Moving the grid by $a$
Let $U_i=h^(-1) integral_(i h-a)^(i h) X(t) dif t$, with zero extension, and define $V_i$ in the same way for $Z$. Use superscripts for the offset. Then
$ x_i^a=x_i^0+U_i-U_(i+1), quad z_i^a=z_i^0+V_i-V_(i+1). $
Each flux is bounded by $1200a/h$. With the correlation convention of §6 put $F="corr"(U,z^a)$ and $G="corr"(x^0,V)$. The correlation change is
$ R_j^a-R_j^0=(F_j-F_(j+1))+(G_j-G_(j-1)). $
The arrays have finite support and magnitude at most $2 dot 1200^2 a/h$. The sum of the absolute first differences of $W$ on any finite segment is at most six by monotonicity after lag one and the bound in §7. Summation by parts therefore gives
$ abs(J(h,a)-J(h,0))≤S (a/h)omega(h). $

= Shortening the two end cells
For $0<a<h$, trim the first and last cells to the day. Use the actual lengths to recompute both means, so each of the two signed masses on each cell is conserved. If $J'$ denotes this trimmed projection, then $J'≥I$ by §3 and optimality. Change the $X$ field first, followed by the $Z$ field. For either change the other field has magnitude at most $1200$. Its forward or backward potential varies by at most $3600 omega(h)$ on each affected cell.

Subtract the potential at one endpoint before integrating the difference. Each of the two densities on that cell has absolute integral at most $1200h$. The two ends and two changes thus cost at most $8 times 10^7 h omega(h)$. In particular
$ I-J(h,a)≤S omega(h)^2, $
since $h≤omega(h)$. When $a=0$ the untrimmed projection itself satisfies $J(h,0)≥I$.
#mapping[Impact.Mesh.Flux, TV, Align, Osc, Potential, Trim, Cut, Ident and Ends. The argument includes a single whole cell and arbitrarily short clipped pieces.]

#pagebreak()
#top[REMOVING THE SHIFT][10. From many origins to one]
Define
$ f(h,a)=J(h,a)-I+S omega(h)^2, quad B(h)=100 S omega(h)^2. $
We now have, for every reciprocal integer width,
$ 0≤f(h,a), quad f(h,0)≤2 S omega(h), $
$ f(h,0)≤f(h,a)+S(a/h)omega(h), $
$ f(h,a)+f(h,a+h/2)≤2 f(h/2,a)+18 S omega(h)^2 quad (0≤a<h/2). $
Only the last line restricts the origin to half the range. The crude upper estimate at zero follows from the standard projection estimate [2, §3]. In detail, subtract the common lower rectangular kernel approximation. Its omitted mass is bounded by $4(2h)^(3/4)/3$ in each row and column. The true impact and that of the step fields each change by at most this mass times $1200^2$.

= First iteration
One has $2 B(h/2)+18 S omega(h)^2≤B(h)$. Nonnegativity at the offset $h/2$ thus yields for every integer $r≥0$
$ f(h,0)-B(h)≤2^r (f(h/2^r,0)-B(h/2^r)). $
The factor $2^r$ grows too quickly to use the crude upper bound here.

= Second iteration
Let $M_k (h)$ be the mean of $f(h,i h/2^k)$ over $0≤i<2^k$. Pair the lower and upper halves of the sample. Then
$ M_(k+1)(h)≤ M_k (h/2) +9 S omega(h)^2, $
and induction gives $M_k (h)≤B(h)+f(h/2^k,0)$. In a sample of size $2^(k+j)$ keep the first $2^k$ offsets. Each is below $h/2^j$. Bound the discarded portion below by zero. The one-sided shift estimate gives
#band[$ f(h,0)≤2^j (B(h)+2S omega(h/2^(k+j)))+2^(-j) S omega(h). $]
This finite inequality requires no passage to an integral over the offset. It retains the alignment of the original grid.
#mapping[Impact.Mesh.Radical and Chain. The two finite estimates are Loss.line and Loss.prefix_bound. Nonnegativity for shifted grids is needed in both.]

#pagebreak()
#top[REMOVING THE SHIFT][11. Balancing the two iterations]
Set $b=2^m$ for arbitrary integer $m≥0$. Apply the first iteration in §10 with $r=8m$ and the second at width $h/b^8$ with $k=5m$ and $j=3m$. Using $omega(h/b^8)=omega(h)/b^6$ and dropping the subtracted nonnegative term at the finer scale gives
$ f(h,0)-B(h) &≤ b^8 f(h/b^8,0) \
 &≤ b^8 ( b^3 (B(h)/b^12 + 2S omega(h)/b^12) + S omega(h)/b^9 ) \
 &= (B(h)+3S omega(h))/b. $
Let $m$ increase. The right-hand side tends to zero. Since $a=0$ needs no allowance for the end cells, the resulting estimate is
#band[$ 0≤J(h,0)-I≤99 S h^(3/2). $]

= Proof of Theorem 1
Put $D=A+B≥1/2000$ for our bounded optimizer. By §3 the equal-cell projection yields a balanced table with cost $J(h,0)+t D'$ at fee $t$, where $D'≤D$. If $t≥0$ is safe on this grid, then
$ (s_∗-t)D = -I-t D ≤ J(h,0)-I ≤ 99 S h^(3/2). $
A fee safe for continuous trading is safe for every table. The set of nonnegative safe fees for the grid is therefore nonempty and contains $s_∗$. It is an intersection of closed half-lines, with zero-expense constraints automatically satisfied. Thus the infimum $s_n$ is safe. Applying the last estimate to it gives
$ 0≤s_∗-s_n≤2000 dot 99 dot 10^12 n^(-3/2). quad square $

= What the estimate uses
Only one optimal measurable mixture was needed. In particular, we imposed no bound on how fast two winning branches can exchange their time shares. The proof does not infer smoothness of their pointwise values from an average estimate.
#mapping[Impact.Mesh.Loss.speed, Loss.bound, Best.accurate and grid_bound. Impact.Ritter.grid_cutoff proves the assertion at equality for the nonnegative grid fee.]

#pagebreak()
#top[EXACT ARITHMETIC][12. A finite set of balanced tables]
The price of a balanced table is $pi=max(0,-J/(2sqrt(A B)))$, with price zero when $A B=0$. Scaling root magnitudes by $k≥0$ shows that $s≥pi$ is equivalent to $s≥0$ and
$ k J+s(k^2 A+B)≥0 quad "for all " k≥0. $
In particular $pi≤s_∗$. Take $M=16 n^7$ and $tau=1/(M+2)$. For each cell and each sign choose integers $C_i,D_i in {0,…,M}$. Invalid pairs with $D_(i,+)+D_(i,-)>M$ in any cell receive price zero. Otherwise, separately for each sign, use
$ c_i=tau C_i, quad R_±=sum_i c_(i,±), quad d'_i=tau(D_i+1), quad p'_(i,±)=c_(i,±)R_∓. $
Time $d'_i$ and root magnitude $sqrt(p'_i/d'_i)$ define a table. Both sides have identical total volume $R_+ R_-/n$. Write $S_n$ for the greatest code price.

= Proof of Theorem 2
Normalize any nonzero balanced table by scaling both roots so that the two unweighted totals of side volumes are one. Put $h=1/n$. Now $B=2h$ and $A≥4h^2$. For each side with time $d_i$ and volume $p_i$ take $D_i=floor(M d_i)$ and $C_i=floor(M p_i)$. As proved in [2, §5], the rounded table satisfies
$ A'≤A, quad B'≤B, quad J'-J≤4h^3. $
Indeed the cross factor only reduces $p'_i$ and the construction gives $p'_i≤(1-2tau)p_i$, $d'_i≥(1-2tau)d_i$. The side errors in $p_i$ and $sqrt(p_i d_i)$ are bounded by $h^3$, using $(3n+5)tau≤h^6$. The interaction weights sum to $16/21$, and the normalized signed moments have magnitude at most one.

For $k≥0$ the sharper scaling estimate is
$ h^(3/2)(k^2 A+B)≥h^(3/2)(4k^2 h^2+2h)≥4 k h^3. $
This follows by the arithmetic-geometric mean. Therefore $S_n+h^(3/2)$ absorbs the rounding error for every scale $k$. The zero-volume case is automatic. Thus $S_n≤s_∗$ and $s_n≤S_n+h^(3/2)$. Apply Theorem 1. $square$
#mapping[Impact.Net.approximant, Impact.Mesh.rounded_scale, grid_normal, rounded_nonneg and refined. Both signs are rounded together for exact balance.]

#pagebreak()
#top[EXACT ARITHMETIC][13. A rational series for the cutoff]
Let $E(n,p)$ be a rational evaluation of $S_n$ to absolute error $1/p$. The expression uses additions, multiplications, nonnegative square roots and finite maxima. For clarity, all divisions by potentially zero data are resolved by exact rational tests on $A B$. Use $-J sqrt(A B)/(2A B)$ for the nonzero case. The weights in §7 use fourth roots of rational numbers. The precise evaluation order is specified by Impact.Numeric.algorithm in the formal source.

Set $p=6 dot 8^k$, $n=min(16^k,4^(k+19))$, and put
$ e_k=E(n,p)-1/p, quad l_0=0, quad l_(k+1)=max(l_k,e_k), quad a_k=l_(k+1)-l_k. $
For $k≤19$, $n=16^k$, and the earlier general estimate [2, §§5–6] gives
$ s_∗-S_n≤1/n+4/3 (2/n)^(3/4)≤(11/3)8^(-k). $
For $k>19$ Theorem 2 and $(4^(k+19))^(3/2)=8^(k+19)$ give
$ s_∗-S_n≤198000000000000001/8^(k+19)≤(11/3)8^(-k). $
Adding $2/p$ in either case shows $e_k≤s_∗≤e_k+4/8^k$. Telescoping gives the exact formula
#band[$ s_∗=sum_(k=0)^infinity a_k, quad a_k in QQ_(≥0), quad
 0≤s_∗-sum_(i=0)^k a_i≤4/8^k. $]

= Interpretation
No global optimization over real variables occurs in the terms. The asymptotic grid requirement in this construction is $O(epsilon^(-2/3))$ for tolerance $epsilon$ on the common fee. The enumeration of table codes still grows extremely rapidly. For example, even the unaccelerated first nontrivial index uses $n=16$ cells and over $10^600$ codes. This is an effective description of a real number. Practical numerical enclosures in [2] use separate certificates.
#mapping[Impact.Arithmetic, Radical, Compute, Series and Mesh.Accelerated. The rational series here and the original series have the same sum. The individual rational terms can differ.]

#pagebreak()
#top[VERIFICATION][14. Scope and reproducibility]
The formal project includes all prerequisites for the estimates above, starting with the integral cost. It imports mathlib and has no dependency on a large numerical enclosure. The public interface in Impact.lean connects the ordinary continuous model to the computable series and gives the two error bounds for every positive integer $n$.

#table(columns:(1.15fr,1.8fr),align:left+horizon,fill:(x,y)=>if calc.even(y){wash},
 [*Issue*],[*Check*],
 [Negative first difference weight],[Combine both lag signs before using any one-sided estimate.],
 [Time shifts beyond the horizon],[Conserve each signed mass on the two clipped cells.],
 [Exchange of optimal branches],[Use affine inequalities for every active level in a window.],
 [Passage from averaged origins],[Keep a shrinking prefix and propagate using nonnegativity.],
 [Finite arithmetic],[Use a common normalization for the two charges and exact balance in each code.])
Run the supplied verification script after obtaining the locked dependencies. The audit displays the axioms of the main declarations. The replay submits the project's declarations once more to the same Lean kernel, subject to Lean.Replay's exclusions for compiler helpers. An independent Python program checks finite identities by rational arithmetic, including the first-lag sign and grids with partial end cells. These tests add no assumptions to the proofs.

= References
[1] Gordon Ritter. #ref("https://doi.org/10.3390/investment1010002")[Price Manipulation Theorems for Nonlinear Transient Impact Models]. #emph[Investment] 1(1), article 2 (2026). See §3.4, Definition 5 and Theorem 3.

[2] Cheng Qian. #emph[A computable slippage threshold for transient square-root impact]. Companion chapter in this preprint. The cited prerequisite results are proved again from source in this archive.

#band[#set text(size:10.6pt)
*Disclosure.* OpenAI Codex generated the derivation, text, code and checks. Cheng Qian is the responsible submitter. Independent review is pending. No empirical trading conclusion is asserted.]
