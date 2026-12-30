#import "layout-Grid-Gap.typ": *
#let title = "No finite uniform grid attains the common slippage threshold"
#show: paper.with(title)
#block(above:0pt,below:13pt)[
  #set par(leading:5pt,justify:false)
  #text(size:21.4pt,fill:dark,weight:"bold")[No finite uniform grid attains\ the common slippage threshold]
  #v(7pt)
  #text(font:sans,weight:"bold",size:10.8pt)[Cheng Qian] #h(9pt)
  #fine[AI-generated research    /    Preprint]
]
#tag[Abstract][Let $s_∗$ be the critical common fee in the transient square-root impact model with kernel $t^(-1/4)$ on a unit horizon. Let $s_n$ be the cutoff for balanced tables that mix purchases, sales and rest within $n$ equal time cells. We prove $s_∗-s_n ≥ c n^(-2)$ for every positive $n$, with an explicit $c>0$. We also prove a lower bound of this order for $s_(2n)-s_n$ when $n$ is sufficiently large. The proof constructs a balanced perturbation of a finite-dimensional optimizer. A backward field near the terminal time produces a signed change that dominates the cost of the perturbation. All estimates are proved in Lean.]

= 1. Statement
Put $R(x)=abs(x)^(3/4)$, $G(x)=x^(-1/4)$ for $x>0$ and $G(x)=0$ otherwise. Write $r(v)=op("sgn")(v)sqrt(abs(v))$ and
$ K f(t)=integral_0^t G(t-u) f(u) dif u. $
Here and below a single unmarked integral is over $[0,1]$. The number $s_∗$ is the least $s≥0$ such that
$ integral v K(r(v)) + s integral (v^2+abs(v)) ≥ 0 $
for every continuous rate $v$ with $integral v=0$. This is the common-fee normalization in Ritter [1, §3.4]. All statements concern this specified model.

#band[The main question here concerns discretization. A finite grid can prove a fee unsafe. Can optimization over one grid ever give the full cutoff exactly? Even with real parameters and rapid time sharing in every cell, the answer is no.]
= A first check
With a single cell, balance forces $X_0=0$. The interaction charge is zero for every such table. The computed cutoff is therefore zero, even though the continuous model admits negative cost at positive fees. We will show that a strictly positive gap persists even after arbitrarily many refinements. We also show how to exploit the last part of an optimal table to prove this fact constructively once an optimizer is given.
#mapping[Impact.lean gives slippage_criterion in integral notation. This supplement supplies grid_strict, grid_grows, code_strict and slippage_error_two_sided.]

#pagebreak()
#top[THEOREM][2. The two cutoffs]
Set $h=1/n$. Index the cells by $i=0,…,n-1$. In one cell use nonnegative root magnitudes $a,b$ for fractions $p,q$ with $p,q≥0$ and $p+q≤1$. The signed rates are $a^2,-b^2,0$. Set
$ X=p a^2-q b^2, quad Z=p a-q b, $
$ A_i=p a^4+q b^4, quad B_i=p a^2+q b^2. $
The first two moments are step functions, with values $X_i,Z_i$. A table is balanced if $integral X=0$. Define
$ J=integral X K Z, quad A=h sum_i A_i, quad B=h sum_i B_i, quad D=A+B. $
The least $s≥0$ for which $J+s D≥0$ on all balanced tables is $s_n$. Balance is the only constraint coupling the cells. The inequalities hold at $s_n$ by closure. The time-sharing theorem of [2] gives $s_n≤s_∗$. It approximates tables by balanced continuous rates in cost. We use the same theorem on other finite partitions.
#band[
#tag[Theorem 1][Put $delta=10^(-680)$. For every $n≥1$,
$ delta^3/(2 n^2) ≤ s_∗-s_n ≤ (1.98 times 10^17)/n^(3/2). $
For $n≥10^680$ we have in addition
$ s_(2n)-s_n ≥ delta/(2 n^2). $]]
The upper bound comes from [3]. Sections 3–11 prove the lower bounds. The two powers leave a gap. The constants in the lower bounds were chosen to avoid numerical optimization, and should not be used as error estimates in computations.

We use $0.02192<s_∗≤2/3$ from [2]. The strict lower bound already follows from a three-cell table. On cells of lengths $1/16,11/16,4/16$ use $(p,q,a,b)$ equal to $(3/5,2/5,1/4,1)$, $(0,1,0,1/4)$ and $(1/5,4/5,5/4,1/4)$ respectively. Their signed volumes have numerators $-29,-55,84$ over $1280$. The certificate checks negative cost at the stated fee.
= Why time sharing appears
To approximate any fixed table, repeat its proportions on successively smaller subcells. The two one-variable moments converge weakly to $X$ and $Z$, and the two charges remain exact. The tested kernel on the square belongs to $L^1$, so finite sums of rectangular indicators approximate it in that norm. Uniform boundedness of the rates in the fixed table permits this approximation inside the interaction integral. Smooth the finitely many jumps and restore zero volume by subtracting the mean. Bounded convergence preserves the costs in the smoothing limit. This proves safety transfer at a fixed fee.
#mapping[Impact.Illustration.lower, Impact.Ritter.grid_cutoff, Impact.Mesh.grid_bound. The implementation includes every formal prerequisite from [2] and [3].]

#pagebreak()
#top[KERNEL ESTIMATES][3. The discrete impact operator]
Let $P(x)=(16/21) max(x,0)^(7/4)$ and $w_j=P(j+1)+P(j-1)-2 P(j)$ for every integer $j$. Write
$ U_i=h^(3/4) sum_j w_(i-j) Z_j, quad V_i=h^(3/4) sum_j w_(j-i) X_j. $
Integrating the kernel over two cells gives $h^(7/4)w_(i-j)$. In particular $J=h sum_i X_i U_i=h sum_i Z_i V_i$. There is a nonzero diagonal term $w_0=16/21$, and $w_j=0$ for $j<0$. For $j≥1$, the weights decrease and
$ G(j+1)≤ w_j ≤ 2 G(j+1). $
Indeed, $w_j$ is the mean of $G(j+t-u)$ on the unit square, with possible endpoint exceptions of zero area. For $j≥2$ the mean is at most $G(j-1)≤ 3^(1/4) G(j+1)$. Use $w_1=(2^(7/4)-2)w_0$ at lag one. The upper estimate holds also at zero.

For $m≥1$, summing $G(j+1)^2≤2(sqrt(j+1)-sqrt(j))$ gives
$ sum_(j=0)^(m-1) w_j^2 ≤ 8 sqrt(m), quad sum_(j=0)^(m-1) w_j≤3 R(m). $
The second bound follows by Cauchy–Schwarz. Since $X_i^2≤A_i$ and $Z_i^2≤B_i$, the first yields $abs(U_i)≤sqrt(8 B)$ and $abs(V_i)≤sqrt(8 A)$.

= Translation estimate
If an input is bounded by $M$, moving either operator by $d≥1$ cells changes its output by at most $12 M R(d h)$. For rows $i$ and $i-d$, the total mass in the later row is at least that in the earlier row. Thus the sum of the absolute differences is at most twice the sum of their positive parts. A positive part in the later row can occur only at lags $0$ through $d$. These weights sum to at most $3 R(d+1)≤6 R(d)$. Reflect the indices for the transpose. In particular, if $abs(X_j)≤M$ for all $j$, then $abs(V_i)≤3 M R((n-i)h)$.
#mapping[Impact.Floor.Powers, Tail, Forms, Energy, Mass and Holder. The estimate allows the increase from lag zero to lag one.]

#pagebreak()
#top[EXISTENCE][4. An optimizer with nonzero activity]
Set $s=s_n$. For now assume $s>1/50$. We claim that a balanced optimizing table exists with
$ J+s D=0, quad 1/40000≤ A=B≤1. $
For each $t$ with $1/50≤t<s$ take a table with $J+t D<0$. This forces $A,B>0$. Multiplying all roots by $k=sqrt(B/A)$ multiplies $J,A,B$ by $k^3,k^4,k^2$ respectively. The new charges are equal, and the rescaled cost divided by $k^3$ is $J+2t sqrt(A B)≤J+t D<0$. Now $B^2≤A$ by Cauchy–Schwarz, so $B≤1$. By §3,
$ 2 t B < -J ≤ sqrt(8 B) integral abs(X) ≤ sqrt(8 B) B. $
It follows in particular that $B≥1/40000$.

= Compactness without bounding inactive roots
For one arm of a cell with time share $p$ and root magnitude $a$, put $u=p^(1/4)$ and $v=u a$. Then
#table(columns:(1.2fr,1fr,1fr,1fr),fill:(x,y)=>if calc.even(y){wash},
  [*Time*],[*Volume*],[*Root moment*],[*Energy*],
  [$u^4$],[$u^2 v^2$],[$u^3 v$],[$v^4$])
Apply this change to both arms, using signs for $X,Z$. On the normalized set each coordinate is between $0$ and $n+1$ since each $v^4≤n$. Allow $v>0$ when $u=0$. All constraints, including time capacity and the displayed normalization, are now closed in a compact box.

Minimize $J+s D$ there. Its minimum is at most zero, since the approximants above have costs at most $2(s-t)$ at fee $s$. Decode a minimizing point with the ratio $v/u$ where possible and discard the energy on every arm with $u=0$. This preserves balance, $J$ and $B$, and can only decrease $A$. Safety at $s$ and $s>0$ force equality throughout. This proves the claim.
#mapping[Impact.Floor.Trial, Coordinates, Feasible and Optimum. In particular Box.decode_cost allows a drop in the energy before proving equality.]

#pagebreak()
#top[OPTIMALITY][5. A multiplier and uniform bounds]
Write $N(v)=integral X_v$ for the net volume of a table and $J(u,v)=integral X_u K Z_v$. Two tables can be blended in any convex proportions, preserving the blended $X,Z,B$ and at most the blended energy. To see this for a single sign, reduce a distribution of root magnitudes with first and second moments $z,b>0$ to the level $b/z$ used for time $z^2/b$. Cauchy–Schwarz bounds this time by the available share. Its fourth moment $b^3/z^2$ is no larger than the old one by Hölder. If $b=0$, delete the arm.

Let $w$ be the optimizer of §4. For another balanced table $v$ define
$ F(v)=J(w,v)+J(v,w)+s D_v. $
Blend $w$ toward $v$ by a small fraction $lambda>0$. The cost at $s$ is nonnegative and bounded above by a quadratic in $lambda$ with zero constant term and linear coefficient $F(v)-F(w)$. Thus $F(w)≤F(v)$. The ratio $(F(w)-F(v))/N(v)$ for any positive-net table is at most the corresponding ratio for every negative-net table. Indeed, blend those two to zero net and use convexity of $F$ under the reduction just proved. Both signs occur among the candidates, so a finite multiplier $ell$ between these families gives $F(w)≤F(v)+ell N(v)$ for all $v$.

Set $g=s_∗/s$, $L=g ell$, $Y_i=g U_i+L$ and $Q_i=g V_i$. Replacing one cell at a time shows that every occupied root, including zero on any idle portion, minimizes
$ H_i (r)=r abs(r) Y_i+r Q_i+s_∗(r^4+r^2). $
Consequently $2 abs(r)Y_i+Q_i+s_∗(4r^3+2r)=0$. We have $1≤g≤50$ and $abs(Y_i-L),abs(Q_i)≤150$. Each side has total volume at least $1/80000$, hence has some occupied magnitude at least $10^(-3)$. At these two cells the derivative bounds $L$ from opposite sides, giving $abs(L)≤101000$. Thus $abs(Y_i)≤102000$. For $abs(r)>10^4$, the cubic term would exceed the remaining terms. In particular
$ abs(X_i)≤10^8, quad abs(Z_i)≤10^4, quad A_i≤10^16. $
For detail, at a positive root $r≥10^(-3)$ the derivative identity gives $Y_i≤150/(2r)≤75000$. At a negative root of that magnitude the sign reversal gives $-Y_i≤75000$. These estimates yield the stated bound on $L$. With this bound, a positive root $r>10^4$ would require $4r^3/50≤204000 r+150$, which is impossible. The same argument applies after sign reversal.
#mapping[Impact.Floor.Blend, First, Stationary, Bounds, Uniform and Impact.Choice.Contact. The multiplier is obtained from a supremum of the positive-net ratios.]

#pagebreak()
#top[TERMINAL VOLUME][6. Removing the last cell]
Assume $n≥2$ and $s_∗-s≤h/1000$, so $s>1/50$. Let $l=n-1$. We prove $abs(X_l)≥10^(-20)$. Discard the last cell, set $r=1-h$ and stretch the remaining $n-1$ cells to a unit interval. Primes indicate the stretched table. By causality and homogeneity,
$ r abs(N')=h abs(X_l), quad r D'≤ D, quad r R(r) J'=J-h X_l U_l. $

= Correcting the missing volume
If $abs(X_l)≤1$ then $d=abs(N')≤1$ since $h≤r$. Also $D'≤4$. Add a table of unit speed and sign opposite to $N'$ with relative weight $d$. Normalize the weights to sum to one. This restores balance exactly. Expanding the resulting safety inequality and multiplying by $(1+d)^2$ gives
$ 0≤ J' + d(J(u,v)+J(v,u)+d J(v,v)) $
$ + s_∗(1+d)(D'+2d), $
where $u$ is the stretched table and $v$ is the correction. The total kernel mass is $16/21<1$. The parenthesis multiplying $d$ in the first line is at most $10^8+10^4+1$ by §5. The second line is at most $s_∗ D'+8d$. Thus $0≤J'+s_∗D'+110000000 d$.

Multiply by $r R(r)$, using $abs(U_l)≤3$ and $R(r)≤1$, to get
$ 0≤J+s_∗ R(r)D+110000003 h abs(X_l). $
But $R(r)≤1-h/2$, for instance by squaring both sides. Consequently $s-s_∗ R(r)≥h/200$. Use $J=-s D$ and $D≥1/20000$ to obtain
$ 110000003 h abs(X_l) ≥ h/(200 times 20000). $
This proves the claim. It is automatic if $abs(X_l)>1$. Interchanging purchases and sales changes the signs of $X,Z,Y,Q,L$ and preserves the cost and optimality. In what follows take $X_l≥10^(-20)$.
#mapping[Impact.Floor.Repair, Remove, Charge and Orient. The estimate uses signed net volume per unit time in the last cell. The actual volume in that cell is h times this quantity.]

#pagebreak()
#top[REGULARITY][7. The terminal cells have one sign]
Write $e_i=(n-i)h$ and call $i$ late if $e_i≤10^(-104)$. Assume $h≤delta$ in addition to §6. The last cell is late. From §§3 and 5,
$ abs(Q_i) ≤ 3 g 10^8 R(e_i) ≤ 10^(-60) $
on late cells. For all pairs, put $d_(i j)=R((i-j)h)$. Both $abs(Y_i-Y_j)$ and $abs(Q_i-Q_j)$ are bounded by $10^11 d_(i j)$. On late pairs this is less than $10^(-60)$.

The last cell has an occupied positive root of size at least $10^(-10)$ by §6. The cubic in §5 gives $s_∗+Y_l≤-2 times 10^(-22)$, so $s_∗+Y_i≤-10^(-22)$ at every late cell. Testing $r=10^(-12)$ gives $H_i (r)< -10^(-47)$. For $r≤0$ the term $r abs(r)Y_i$ is nonnegative and $s_∗ r^2+r Q_i≥-Q_i^2/(4s_∗)$. These bounds exclude both idleness and sales. Thus $X_i=Z_i^2$ and the positive root $Z_i$ minimizes $H_i$.

Combining $H_i (Z_i)≤0$ with its zero derivative gives
$ 3 s_∗ Z_i^2+s_∗+Y_i≥0, quad Z_i ≥ m=10^(-13). $
Suppose $r=Z_i≤Z_j=t$ on two late cells. Subtract the two cubics. The coefficient of $t-r$ at the fields of cell $i$ is
$ 4s_∗(t^2+t r+r^2)+2(s_∗+Y_i)≥6s_∗ m^2. $
The field differences contribute at most $(2 times 10^4+1) 10^11 d_(i j)$. Hence the root difference is at most $10^44 d_(i j)$ and the volume difference is at most $10^49 d_(i j)$.

#band[If $e_i≤delta$, for *every* $j$ both differences are at most $10^114 d_(i j)$. Indeed, for a non-late $j$, $d_(i j)≥abs(e_i-e_j)≥1/(2 times 10^104)$ and the global bounds suffice.]
For clarity, the bound on a positive root at the last cell follows by writing $s_∗+Y_l=-2s_∗ r^2-Q_l/(2 r)$. The first term is at most $-4 times 10^(-22)$ and the second has magnitude at most $5 times 10^(-51)$. For the test at any late cell, $H_i (10^(-12))≤-10^(-46)+10^(-48)+10^(-72)$. Both comparisons have slack.
#mapping[Impact.Floor.Ending, Isolate, Smooth, Window and Impact.Choice.Levels. The derivative comparison only uses the positive roots on the late cells.]

#pagebreak()
#top[HALF-CELL DIFFERENCES][8. A signed kernel]
Split every cell into halves. Use the sign $-1$ on the earlier half and $+1$ on the later one. Define, for every integer $k$,
$ rho=2^(-1/4), quad F_k=w_(2 k+1)/(4 rho), quad L_k=F_k-F_(k-1). $
Here $L_k$ is the signed kernel, distinct from the constant multiplier $L$ in §5. The weight of the pair of half-cells $b,c in {0,1}$ belonging to cells $i,j$ is
$ (h/2)^(7/4) w_(2(i-j)+b-c). $
Summing the four weights with signs $2b-1$ gives $h^(7/4) L_(i-j)$. Indeed the terms with $b=c$ cancel. Using signs $2c-1$ gives the opposite value. The unsigned sum is the weight of the original block.

= Summation by parts
For $k≥0$, §3 shows $G(k+1)/4≤F_k≤G(k+1)$. Also $F_k=0$ for $k<0$, $L_k≤0$ for $k≥1$, and $sum_(k=0)^m L_k=F_m$. Since $R(x)=x G(x)$ for $x≥0$ and $G$ decreases on the positive half-line,
$ R(k+1)-R(k)≤G(k+1) quad (k≥0). $
It follows that
$ sum_(k=0)^m abs(L_k) R(k)+ F_m R(m)
  = sum_(k=0)^(m-1) F_k (R(k+1)-R(k)) ≤2 sqrt(m). $

Write the signed forward and backward fields as
$ U'_i=h^(3/4)sum_j L_(i-j) Z_j, quad V'_i=h^(3/4)sum_j L_(j-i) X_j. $
For $e_i≤delta$ subtract the constant $Z_i$ inside the first sum and use §7. This gives
$ abs(U'_i-h^(3/4)F_i Z_i) ≤ 2 times 10^114 h^(3/2)sqrt(n) =2 times 10^114 h. $
Reversing the indices gives the same bound on $abs(V'_i-h^(3/4) F_(n-1-i) X_i)$.
The last step uses $h^(3/4) times h^(3/4) times sqrt(n)=h$. An absolute bound before subtracting the constant would give a term of order $h^(3/4)$, too large to compare with a fixed multiple of $h$ as $h$ tends to zero.
#mapping[Impact.Floor.Haar, Center and Duo. The first weight has positive sign, and the proof keeps the finite sum of the signed weights.]

#pagebreak()
#top[THE COST DECREASE][9. How the imbalance of the fields enters]
For $e_i≤delta$, $(i+1)h≥1/2$ while $G(e_i)≥10^170$. By the bounds on $F$ in §8,
$ h^(3/4) F_i ≤ h G((i+1)h)≤2h, $
$ h^(3/4) F_(n-1-i) ≥ h G(e_i)/4≥10^170 h/4. $
Here the factor $G(e_i)$ is the only one that must become very large. On the same cells $X_i≥10^(-26)$, $Z_i≥10^(-13)$ and $abs(Z_i)≤10^4$. Combining with §8 gives
$ abs(U'_i)≤10^115 h, quad V'_i≥10^143 h. $
In particular the uniform signed estimate
#band[$ 2 c X_i U'_i-Z_i V'_i ≤ -10^129 h quad (0≤c≤1) $]
holds on every such cell. This is the reason for choosing an extremely small, fixed terminal interval.

= A perturbation preserving balance exactly
For these cells put $a_i=h$, and elsewhere set $a_i=0$. Here $a_i$ is a perturbation amplitude, unrelated to the buy magnitude in §2. Let $c_i=sqrt(1-a_i^2)$. On each half-cell of sign $sigma in {-1,1}$ multiply both original root magnitudes by $c_i+sigma a_i$. All factors are nonnegative because $h≤delta$. Since the mean of their squares is one, the new table preserves net volume in each original cell. It also preserves $B$. Its moments become
$ X_i^sigma = X_i+sigma D_i, quad D_i=2 c_i a_i X_i, $
$ Z_i^sigma = Z_i+sigma E_i+T_i, quad E_i=a_i Z_i, quad T_i=(c_i-1) Z_i. $
The fourth powers of the factors average to $1+4c_i^2 a_i^2$. Using $A_i≤10^16$ and $a_i^2≤h a_i$, the new charges satisfy
$ D_("new")≤D+10^17 h^2 sum_i a_i. $
#mapping[Impact.Floor.Gain, Speed and Budget. The sign and the square-root correction in the multiplicative factor are used before any error estimate.]

#pagebreak()
#top[REMAINDER][10. A uniform estimate for the new impact]
For signs $sigma,tau$ the product of the new moments is
$ X_i Z_j+sigma D_i Z_j + X_i tau E_j + R_(i j)^(sigma tau), $
where
$ R_(i j)^(sigma tau)=sigma tau D_i E_j+(X_i+sigma D_i)T_j. $
By §5 and $1-c_j≤a_j^2≤h a_j$,
$ abs(D_i)≤2 times 10^8 h, quad abs(E_j)≤10^4 a_j, quad abs(T_j)≤10^4 h a_j. $
Thus $abs(R_(i j)^(sigma tau))≤10^13 h a_j$. Keeping the dependence on $j$ avoids a factor proportional to the inverse length of the terminal interval. The column sum of the original weights $h^(7/4)w_(i-j)$ is bounded by $3h$ by §3. Since every half-cell weight is nonnegative, the total remainder has magnitude at most $3 times 10^13 h^2 sum_j a_j$.

The two linear terms have a simpler exact expression. Using the two opposite signs in §8, their sum after weighting is
$ h sum_i (D_i U'_i-E_i V'_i)
  = h sum_i a_i (2c_i X_i U'_i-Z_i V'_i) . $
By §9 this is at most $-10^129 h^2 sum_i a_i$. Therefore
$ J_("new")≤J-10^128 h^2 sum_i a_i. $

= Comparing fees
Let $s≤t≤s_∗$ be any fee at which the new table has nonnegative cost. Combining the last display with §9 and $J=-s D$ yields
$ 0≤(t-s)D-(10^128-10^17)h^2 sum_i a_i. $
Since $D≤2$, we get $t-s≥h^2 sum_i a_i$. There are exactly $floor(delta/h)$ active cells for the perturbation, so $sum_i a_i=h floor(delta/h)≥delta/2$ when $h≤delta$.

#band[We may use $t=s_∗$ by time sharing, or $t=s_(2n)$ by reindexing the halves as a uniform grid. The second choice is valid since repeating each old entry twice gives $s≤s_(2n)$.]
#mapping[Impact.Floor.Residual, Block, Improve, Count and Refine. Small.amount accounts for the possible partial overlap at the boundary of the terminal interval.]

#pagebreak()
#top[ALL GRID SIZES][11. Finishing the proof]
We first take $h≤delta$. For the doubling claim we need $s_∗-s_n≤h/1000$. This follows from [3], since $1.98 times 10^17 sqrt(h)≤1/1000$. Thus the hypotheses of §§4–10 hold. Taking $t=s_(2n)$ in §10 proves the doubling estimate.

For the gap to $s_∗$ alone we can dispense with [3]. If $s_∗-s_n>h/1000$ then $s_∗-s_n≥delta h^2/2$ already. Otherwise take $t=s_∗$ in §10. In either case,
$ s_∗-s_n≥delta/(2 n^2) quad (n≥10^680). $
Now let $n$ be arbitrary. Divide each cell into $m=10^680$ equal subcells, copying its mixture without change. The original and refined tables have exactly the same cost. This proves $s_n≤s_(n m)$ and gives
$ s_∗-s_n ≥ s_∗-s_(n m) ≥ delta/(2(n m)^2)=delta^3/(2n^2). $
This proves Theorem 1. #h(1fr) $square.stroked$

= Consequences
Every balanced table with $n$ equal cells satisfies
$ J+s_∗D ≥ delta^3/(2 n^2) D. $
The same cutoff gap holds under exhaustive search at any precision in the finite codes of [3], because the fee required after optimizing the common scale of one such table is at most $s_n$.

Let $q_k$ be the partial sum through index $k$, starting at zero, of the accelerated series in [3]. Each candidate lower estimate uses at most $4^(k+19)$ cells and is bounded above by the corresponding grid cutoff. The running maximum starts at zero. Using the previous paragraph, or directly by induction,
$ delta^3/(2 times 16^(k+19)) ≤ s_∗-q_k ≤ 4/8^k. $
Every partial sum falls strictly short. This says nothing about whether the number $s_∗$ itself is rational.
To verify the claim about scaling, fix one balanced table. The best fee forced by its positive multiples is $max(0,-J/(2 sqrt(A B)))$, taking zero when either charge vanishes. Indeed the fee needed at root scale $k$ is $max(0,-k J/(k^2 A+B))$ and the denominator is at least $2 k sqrt(A B)$, with equality at $k=sqrt(B/A)$ for positive charges. Each of these rescaled tables remains on the same grid.
#mapping[Impact.Floor.Double, Maxima, Series and Impact.lean. At every positive grid size the lower bound is explicit. No monotonicity under a nonnested grid change is assumed.]

#pagebreak()
#top[REVIEW AND REPRODUCTION][12. Scope of the argument]
The cell parameter $X$ records the mean signed speed, $Z$ the mean signed square root and $A,B$ the two unsigned charges. Combining opposite trades by netting before computing the charges would define a different optimization problem. The proof also uses exact integrals over cells, including the causal diagonal.

#table(columns:(1.08fr,1.95fr),align:left+horizon,fill:(x,y)=>if calc.even(y){wash},
 [*Potential gap*],[*Check*],
 [Degenerate optimizer],[The lower bound on $B$ survives compactification. Excess energy at zero time is removed only after comparing costs.],
 [Last-cell truncation],[A separate mixture corrects the volume error before invoking safety.],
 [Signed kernel],[The transpose contributes a minus sign. The proof uses the full signed sum remaining at the endpoint.],
 [Quadratic terms],[Each residual carries the amplitude of its source cell. This gives the same affected fraction as in the linear term.],
 [Small grids],[Replication transfers the gap from a large multiple. The explicit improvement on doubling applies only in the stated range.])

From the project root run #raw("bash verify.sh"). It builds the proofs, lists the axioms of the main results and replays the project declarations using the Lean kernel. The auxiliary Python checks evaluate the signed kernel as a formal combination of exact primitive values and test perturbations with rational right triangles. These checks are separate from the formal proof.

= References
[1] Gordon Ritter. #ref("https://doi.org/10.3390/investment1010002")[Price Manipulation Theorems for Nonlinear Transient Impact Models]. #emph[Investment] 1(1), article 2 (2026), §3.4.

[2] #emph[A computable slippage threshold for transient square-root impact]. Companion chapter in this preprint.

[3] #emph[A three-halves projection bound for the slippage threshold]. Companion chapter in this preprint.

#band[#set text(size:10.6pt)
*Disclosure.* OpenAI Codex produced the derivation, text, Lean proofs and diagnostics. Cheng Qian is the responsible submitter. Independent review is pending. The formal prerequisites from [2] and [3] used here are included. No claim of scientific priority or empirical performance follows from the checks.]
