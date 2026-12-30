#import "layout.typ": *
#set par(justify:true,leading:0.62em)
#top[APPENDIX    /    THE UPPER BOUND][G. Fifteen comparisons in two variables]
#tag[Theorem 14][The normalized threshold satisfies]
#band[$ s_∗ ≤ 2484/100000 = 0.02484. $]
In particular, every square-integrable round trip satisfies
$ C_(1/40) (v) ≥ (A+B)/6250, quad C_(1/36) (v) ≥ 661/225000 (A+B). $
Use the common threshold from Appendix B, then add the fee differences.

= G.1. The comparison to be proved
Use the notation of §13. In particular
$ Y=gamma K Z+b_0=u^3, quad integral ell chi u^5=0, quad gamma=100000/2484, $
$ V_0=integral chi u^5 Z, quad R_0=D+gamma J, quad k_0=311.01 gamma. $
We use fifteen sets of rational weights indexed as in G.2c. Within any one of them, suppress this index. Let a bar denote piecewise affine interpolation at the 561 knots of §17 in ordinary time $t$. Use the three lists $d_i,r_(1 i),r_(2 i)$ in the corresponding data file. Set
$ W=t^(3/4), quad L=chi overline(d)/p^3, quad h_j=chi p overline(r_j), $
$ L_0=integral ell L u^8, quad y_j=integral ell h_j eta(u), quad j=1,2. $
The weight $ell=1/W$ on $(0,1]$ is integrable. The remaining factors are bounded on each given input. Section G.2 proves
$ L_0-k_0 V_0 ≤ norm(y)^2. $
Suppose $R_0<0$. Define $E_T=T R_0-k_0 V_0+L_0$. Then
$ E_T≤E_1<norm(y)^2 quad "for every" T≥1. $
The fifteen versions of $y$ are exact linear images of the same point, with the first the identity. Sections G.3–G.8 prove that at least one of the fifteen bounds on $E_1$ must fail. This contradicts the assumption on $R_0$. Section 4 then gives the result.

= Choosing the weights
Increasing $d_i$ helped the pointwise comparisons but made a small number of directions of the quadratic form negative. Two outer products compensated for them. Spectral calculations and optimization on finite samples were used to select the data. The proof uses only their final rational values and is independent of the search.
#mapping[Impact.Rank.Global, Impact.Cone.Linear and Impact.Sheets.Result. Rank.safe carries out the contradiction. Sheets.tables and Sheets.upper give the discrete and continuous conclusions.]

#pagebreak()
#top[APPENDIX    /    THE UPPER BOUND][G.2a. A different estimate on each directed edge]
Recall $x=u/p$, $w=eta(x)$, $rho=ell chi p^5$ and the hats $lambda_i$ from §§15–17. The integrals of $rho_i=lambda_i rho$ against $1,w,w^2$ are $R_i,U_i,V_i$. Thus
$ L_0=sum_i d_i V_i, quad y_j = r_j^⊤ U. $
For example $rho w^2=ell chi u^8 /p^3$. This explains why $L$ and the two $h_j$ involve different powers of $p$.

= A scalar inequality with one free parameter
Let $D(x,y)=175/4 x^8+105/4 y^8-70x^5 y^3$ and $d=25.29565$ as in §15. For $a>0$ put
$ A(a)=(4375000-1845435/a^3)/2529565, quad B(a)=(2625000-95435a^5)/2529565. $
Apply the inequality of §15 to $x,a y$ and divide by $a^3$. Using $eta(a y)=a^4 eta(y)$ and bringing the two diagonal terms back to their original coefficients gives
$ D(x,y) ≥ d (A(a) eta(x)^2+B(a) eta(y)^2-2a eta(x) eta(y)). $
The right side can be negative. To use a kernel minorant we must first exploit the separate fact that $D(x,y)≥0$, which follows by taking $a=1$.

= Applying the estimate in the correct order
In the expression for $cal(E)_h$ from §15 replace $W_h (t-u)q(t)P(u)$ by $d^(-1)sum_(i,j) C_(i j) rho_i (t) rho_j (u)$ from §16. This retains a lower bound by nonnegativity of the unmodified $D$. Now apply the last inequality with its own $a_(i j)>0$ for each pair. Integration gives
$ L' = sum_(i,j) C_(i j) (A(a_(i j))V_i R_j+B(a_(i j))R_i V_j-2a_(i j)U_i U_j) ≤ cal(E)_h. $
Use §15 with $gamma Z$ and let $h$ decrease to zero. Thus
$ 70 cal(B) gamma V_0 ≥ sum_i H_i V_i+L'. $
The values of $a_(i j)$ and the three coefficient lists can vary between the fifteen comparisons. In all fifteen the underlying $C,H$, the centering constant and the nonlinear input $w$ are identical. Interchanging $i,j$ in just one of the diagonal weights would change this inequality.

#mapping[Impact.Cone.Scalar and Impact.Cone.Weights. In particular, Cone.tilted rescales the second argument of the defect. Cone.charges combines it with the directed kernel bound.]
#pagebreak()
#top[APPENDIX    /    THE UPPER BOUND][G.2b. The fifteen matrix tests]
Write $F_(i j)=a_(i j) C_(i j)$, $E=F+F^⊤$, and put
$ P_(i j)=C_(i j)A(a_(i j))+C_(j i)B(a_(j i)). $
For each comparison take $D'_i≥0$ such that
$ D'_i R_i ≤ H_i-d_i+sum_j P_(i j) R_j, $
$ op("diag")(D')-E+r_1 r_1^⊤+r_2 r_2^⊤ ≽0. $
Subtract $L_0$ from the last estimate in G.2a. The resulting right side is
$ sum_i (H_i-d_i+sum_j P_(i j) R_j) V_i-U^⊤ E U
 ≥ U^⊤ (op("diag")(D')-E) U ≥ -norm(y)^2. $
The first step uses $U_i^2≤R_i V_i$ and $D'_i≥0$. Thus
$ L_0-norm(y)^2≤70 cal(B) gamma V_0 ≤k_0 V_0. $
The last step requires $V_0≥0$, independently supplied by §16. Positive semidefiniteness of a modified matrix alone would not give this sign.

= Exact matrix arithmetic
The $d_i,r_(1 i),r_(2 i)$ are in units of $10^(-12)$ and $a_(i j)$ in units of $10^(-7)$. In each row comparison use the lower mass bound on positive terms. On the subtracted terms use the upper bound and round the subtrahend up. As in §18, scale the matrix by $10^24$ with a reserve of $561 dot 10^19$ on each diagonal. The largest residual among all fifteen Gram products is $6030828308117695941<10^19$.

For efficient exact dot products add $3 dot 10^18$ to each signed entry of a Gram row, obtaining nonnegative digits whose sum is at most $2^71$. Encode one row and the reverse of the other in base $2^144$. Every convolution coefficient is bounded by the product of the two row sums, strictly below the base. The middle digit of the product is the desired shifted dot product. Subtract the offset terms algebraically. The checks include both digit orders, lengths, sums and bounds.
#mapping[Impact.Rank.Matrix, Factor, Deficit, Project and Impact.Cone.Packed and Row. MatrixData.energy proves the inequality and MatrixData.fields identifies the moments.]

#pagebreak()
#top[APPENDIX    /    THE UPPER BOUND][G.2c. Keeping a common pair of coordinates]
Write $y$ for the projection in comparison 0. At every knot we verify that the projection pair in row $j$ equals $M_j$ times the original pair. The vector $U$ is common, hence $y^((j))=M_j y$.

The matrices have the form $M_j=10^(-6) mat(a,b;0,c)$. In G.3b each disk pair includes its reflection through zero. Leaves count the rectangles using these disks in the upper half of the plane.
#block(above:7pt,below:6pt)[
#set text(size:11.7pt)
#set par(leading:0pt,spacing:0pt)
#table(columns:(.8fr,1.4fr,1.45fr,1.4fr,1.3fr,1.25fr),fill:(x,y)=>if calc.even(y){wash},align:right,inset:(x:6pt,y:4.6pt),
  [Index],[$a$],[$b$],[$c$],[Pairs],[Leaves],
  [0],[1000000],[0],[1000000],[26],[438],
  [$a$],[960186],[$-104125$],[1004650],[23],[460],
  [$b$],[1065622],[21838],[1074043],[10],[209],
  [$c$],[976692],[$-78804$],[965281],[13],[236],
  [$d$],[1014462],[$-181566$],[976503],[6],[159],
  [$e$],[1045927],[$-292159$],[946468],[6],[161],
  [$f$],[1277923],[$-579058$],[912162],[5],[138],
  [$h$],[1566586],[$-800024$],[868559],[6],[182],
  [$i$],[1860306],[$-978458$],[845094],[3],[96],
  [$j$],[1826413],[$-935914$],[832176],[6],[195],
  [$k$],[1801957],[$-902778$],[822757],[6],[145],
  [$l$],[1756169],[$-856788$],[815484],[5],[202],
  [$m$],[1594575],[$-742754$],[801466],[3],[104],
  [$n$],[1256962],[$-493155$],[822581],[6],[148],
  [$o$],[1002220],[$-61504$],[923007],[9],[220])
]

= Quantifiers in the contradiction
A negative $R_0$ forces *all fifteen* strict inequalities
$ E_1^((j))=R_0-k_0 V_0+L_0^((j)) < norm(M_j y)^2. $
The left sides may be different. A pointwise test for a given disk uses both the matrix and the $L_0$ of its own comparison. The cover needs *one* violated strict inequality at every point. It never combines a bound for one left side with the norm of another projection.

The two exterior regions use comparison 0 alone. In the intervening region we apply the given map to each corner of a rectangle. No inverse is needed.
#mapping[Impact.Cone.Linear, Impact.Sheets.TilePlan and the fifteen Proof modules. Frame.agree checks all projected weights. Cone.joined_sum transports their sums. Sheets.impossible rules out a common exceptional point.]

#pagebreak()
#top[APPENDIX    /    THE UPPER BOUND][G.3a. Very small and very large radii]
In this section use comparison 0. Set $S_0=400000$, $zeta=S_0 y$ and $n=norm(y)^2$. For a row $(a,c) in ZZ^2 times NN$ write $P_a=(a dot y)/S_0$, $c_a=c/S_0^2$. Suppose $E_1<n$. For each of the eight rows below G.7 will give
$ 2m abs(P_a)≤ E_1+c_a m^2 quad (0≤m≤2/5 " or " m≥10^7). $
In particular $0≤E_1<n$. Consider
$ norm(zeta)^2≤11520000 quad "or" quad norm(zeta)^2≥101 dot 10^6 dot 10^14. $
Since $72 dot 10^6≤c≤101 dot 10^6$ and $11520000=(2/5)^2 dot 72 dot 10^6$, we may take $m=sqrt(n/c_a)$ in the inequality. Then $2m abs(P_a)≤E_1+n<2n$, so $abs(P_a)≤ c_a m$ and
$ P_a^2≤c_a m abs(P_a)≤c_a (E_1+n)/2. $

= Combining the projections
The two last columns give the initial vector $v$ of each sector. Use the next row for its other edge $v'$, ending at $(-10^6,0)$. They occur in angular order through the upper half-plane.
#set text(size:10.5pt)
#table(columns:(1fr,1fr,1.6fr,1.4fr,1.4fr),fill:(x,y)=>if calc.even(y){wash},align:right,inset:(x:5pt,y:2.5pt),
 [$a_1$],[$a_2$],[$c$],[$v_1$],[$v_2$],
 [9808],[1951],[96196864],[1000000],[0],
 [8315],[5556],[96201696],[923880],[382683],
 [5556],[8315],[96201696],[707107],[707107],
 [1951],[9808],[96196864],[382683],[923880],
 [$-1951$],[9808],[96196864],[0],[1000000],
 [$-5556$],[8315],[96201696],[$-382683$],[923880],
 [$-8315$],[5556],[96201696],[$-707107$],[707107],
 [$-9808$],[1951],[96196864],[$-923880$],[382683])
#set text(size:12.4pt)
For $v_i,v_j in {v,v'}$ check $(a dot v_i)(a dot v_j)≥ c (v_i dot v_j)$. Expand on nonnegative combinations to get $(a dot y)^2≥c n$ within this sector. Reflect through the origin for the lower half-plane. Thus in at least one sector $c_a n≤P_a^2$, forcing $n≤(E_1+n)/2<n$.
#mapping[Impact.Rank.Cone, Rays and Margin. Dir.exterior proves the midpoint bound. Fence.finish combines the sectors including their common edges.]

#pagebreak()
#top[APPENDIX    /    THE UPPER BOUND][G.3b. Intermediate radii by a disk cover]
The previous page leaves $11520000<norm(zeta)^2<101 dot 10^6 dot 10^14$. Change the sign of $zeta$ if necessary so that $zeta_2≥0$. For $H=101 dot 10^9$ this puts $zeta$ in the closed rectangle $[-H,H] times [0,H]$.

For each of 133 new rows with assigned matrix $M_j$, G.4–G.6 and G.8 prove
$ 2 abs(a dot M_j zeta)≤ S_0^2 E_1^((j))+c. $
If $M_j zeta$ belongs to a closed disk centered at $a$ or $-a$ of squared radius $norm(a)^2-c$, then
$ S_0^2 norm(M_j y)^2=norm(M_j zeta)^2 ≤ 2 abs(a dot M_j zeta)-c ≤ S_0^2 E_1^((j)), $
which is impossible. Thus it suffices to cover the required points by the inverse images of these disks.

= A check using integers only
The file #raw("scripts/rays") gives a binary tree of depth 55. Each split cuts a rectangle horizontally or vertically at an integer, including the cut in both children. Of its 3097 leaves, four have both absolute coordinates at most 2400, so $norm(zeta)^2≤11520000$. The other 3093 specify a row and a sign $sigma=±1$. Check at each corner $b$
$ 2 sigma a dot M_j b-c-norm(M_j b)^2 ≥0. $
Multiply by $10^12$ for an integer test. The expression is concave in $b$, and each point is a convex combination of the corners. Hence the entire rectangle lies in the required inverse image.

= Example from the certificate
Row 0 has $M_j=I$, $a=(5469,5469)$, $c=6731445$ and squared radius $53088477$. For $[1505,3010] times [0,3010]$ use $sigma=1$. The differences at the two left corners followed by the two right ones, bottom first on each side, are $7465220$, $31328500$, $17131835$ and $40995115$.
#import "cover.typ": disks
#disks()
#v(3pt)
#fine[Crop on $[-24080,24080] times [0,24080]$. The green and orange pieces use the same disk. The bottom left corner of the orange rectangle has the least slack among its four vertices.]
#mapping[Impact.Cone.Tiles, Impact.Sheets.TilePlan and Control. Cone.sound proves the cover rule by induction and Cone.complete combines the ranges.]

#pagebreak()
#top[APPENDIX    /    THE UPPER BOUND][G.4. Corrections with zero integral]
Fix a disk row $(a,c)$ from G.3b and use its own comparison throughout, suppressing $j$. Put $h=(a_1 h_1+a_2 h_2)/S_0$ and $P_a=(a dot y)/S_0$. For a signed root rate $z$ let $j(z)=z abs(z)$ and set
$ B_T=T W (z^4+z^2+u^3 j(z))-k_0 W chi u^5 z+L u^8. $
The dependence on $t,u,z$ is suppressed. Averaging in the table and integrating against $ell dif t$ gives $E_T$. Include idle mass at $z=0$, which preserves the last term.

= Test functions
Take real constants $lambda,mu$ and a polynomial $g$ in $1-t$ with $integral g=0$. Set
$ f(t) = K^∗ g(t) = integral_t^1 (s-t)^(-1/4) g(s) dif s. $
For a monomial $(1-t)^i$ the result is $b_i (1-t)^(i+3/4)$, where
$ b_0=4/3, quad b_i=4i/(4i+3) b_(i-1) quad (i≥1). $
Here $b_i$ denotes the beta integral with arguments $3/4$ and $i+1$. Substitution gives the formula. Fubini applies by boundedness of $g,Z$ and integrability of the kernel. Balance, centering and the definition of $Y$ give
$ integral (lambda X-f Z+g Y/gamma)+mu integral ell chi u^5=0. $
The constants $T≥1,lambda,mu$ and $g$ can vary across the comparisons. The supplied $g$ combines nineteen rational mean-zero polynomials, fourteen of degree 20 and five of degrees 1 through 5.

= A sufficient pointwise test
For $e$ affine in $W$ on each panel, we verify $integral ell e≤c_a$ and
$ B_T+ W (lambda j(z)-f z+g u^3/gamma)+mu chi u^5+e ≥ 2 h eta(u) $
for $t in (0,1]$ and *all* real $u,z$. Average and integrate against $ell dif t$. This gives $2 P_a≤E_T+c_a≤E_1+c_a$. Apply the same test to $(-u,-z)$ for the opposite sign. The main term is unchanged, the correction still integrates to zero and the right side changes sign.
#mapping[Impact.Rank.Beta, Adjoints, Day, Integrate and Ledger. The formal proof checks the adjoint identity on each arbitrary trading cell.]

#pagebreak()
#top[APPENDIX    /    THE UPPER BOUND][G.5. A quartic on a half-line]
Fix the signs of $u,z$. After interpolation, clearing denominators and rounding down as described in G.6, the pointwise tests have the form
$ D_0 v^4 + A v^2+B v+C≥0, quad v=abs(z)≥0, quad x=abs(u)≥0. $
Here $D_0≥0$. When $D_0=0$ simply check $A,B,C≥0$. For $D_0>0$ use the following test. The respective sets of possible monomial degrees in $x$ for $A,B,C$ are $ {0,3}, {0,5}, {0,3,4,5,8}. $
Define
$ S=A^2+12D_0 C, quad Q=27D_0 B^2+2A^3-72D_0 A C, quad Delta=4S^3-Q^2. $
The following sufficient test includes ties and vanishing coefficients. Require $C≥0$ and either of the two conditions
$ &(A≥0 or 4 D_0 C≥ A^2) and (B≥0 or Q≤0 or Delta≥0), \
  & B≥0 and Q≥0 and Delta≤0. $

= Proof
Let $d=sqrt(S)$ and $r=sqrt((d-A)/(6D_0))$, which exist since $d≥abs(A)$. Then $C=r^2 (A+3D_0 r^2)$ and $A+3D_0 r^2=(A+d)/2≥0$. With $L=2 r(A+2D_0 r^2)$ we have
$ Q-2d^3=27D_0 (B^2-L^2). $
Under the first condition $d+2A≥0$, so $L≥0$. Either $B≥0$ already, or $Q≤2d^3$ gives $abs(B)≤L$. Under the second condition $Q≥2d^3$ and $B≥0$, giving $B≥abs(L)$. Thus $B+L≥0$ in every case. The desired polynomial equals
$ (v-r)^2 (D_0 v^2+2D_0 r v+A+3D_0 r^2) +v(B+L), $
which is nonnegative.

= Complete coverage in the parameter
For an interval $[a/b,c/d]$ with $a d<b c$, substitute $x=(a W+c V)/(b W+d V)$ with $V,W≥0$. Take $c/d=1/0$ for the final interval. Every finite $x$ in the interval is represented by $V=b x-a$, $W=c-d x$, with positive denominator. Clear powers of the denominator to degrees $4,5,8$ for $A,B,C$ and $12,24$ for $Q,Delta$. In $Q$ this includes multiplying the square of the homogenized $B$ by $(b W+d V)^2$. Coefficient signs certify the required branch throughout the interval. The check starts at zero and ends at infinity for every family.
#mapping[Impact.Rank.Quartic, Radial and Charts. The pointwise branch can change between intervals. Every successful list of subdivisions covers its full domain.]

#pagebreak()
#top[APPENDIX    /    THE UPPER BOUND][G.6. A comparison for every time]
On a panel $t_i≤t≤t_(i+1)$ we use two types of linear interpolation. The matrix uses hats in $t$. The price comparisons use straight lines in $W=t^(3/4)$. These coordinates agree at the knots but have different interpolation weights between them.

= Enclosing the coefficients
Set $tau=t^(1/4)$, so $W=tau^3$ and $ell dif t=4 dif tau$. Supply lower and upper estimates at each knot whose $W$-interpolants enclose $chi,W chi,h_1,h_2$. Supply a lower estimate for $L$. After clearing powers of the positive polynomial $p$ and the two positive interpolation denominators, these nine comparisons are polynomial in $tau$. Verify them throughout the panel by the homogeneous test of G.5.

For each of the nineteen adjoint pairs first enclose $f,g$ by lines in $t$. Use $xi=(1-t)^(1/4)$ with endpoints enclosed outward at scale $10^10$. The lines extend as polynomials in $xi$ to these wider endpoints. Next enclose the products of the four lines with $W$ by lines in $W$, using polynomials in $tau$. Thus the auxiliary inputs contribute a further $8 dot 19$ tests per panel. This extra comparison permits a single pair of interpolation weights for all terms in G.4.

= Signed rounding
Fix signs of $u,z$. Write the difference of the sides in G.4, left minus right, as a polynomial in their absolute values. For each contribution choose its lower endpoint estimate, using the upper estimate on a function when its multiplier is negative. This includes the signs of the coefficients in the adjoint basis. All monomials in the two absolute values are nonnegative.

Multiply by $10^9$ and round each coefficient down at the two knots. Take $e_i$ in multiples of $10^(-9)$. The resulting endpoint polynomials have the form in G.5. The affine combination of the endpoint lower bounds remains a lower bound throughout the panel, since every coefficient estimate is affine in the same $W$. Hence verifying both endpoint polynomials proves the comparison at every intermediate time. Section G.8 verifies the integral of the allowance.
#mapping[Impact.Rank.TimePack, TimeCheck, Pane, Basis, BasisSound, Bridge, Rounded, Local and Book. Signed integer division by a positive denominator rounds toward minus infinity.]

#pagebreak()
#top[APPENDIX    /    THE UPPER BOUND][G.7. Both outer ranges of each direction]
For $0≤m≤2/5$ or $m≥10^7$ return to comparison 0. Fix $T_0=143957$. In this section the functions $g_0,G_0,e_0$ are nonnegative lists interpolated in $W$. First apply G.5–G.6 with zero direction, bias, adjoint coefficients and allowance to check
$ B_(T_0) ≥ g_0 u^8 quad "for all" u,z, $
$ B_(T_0) ≥ G_0 u^8 quad "if" abs(u)≤1/2 " or " abs(u)≥5. $
The checks simply subtract the appropriate price from the coefficient of $u^8$. In particular $0≤E_(T_0)≤E_1$, as needed when $m=0$.

= A second test with a change of scale
For this direction use a real constant $nu$ and an allowance $e_0$ with $integral ell e_0≤c_a$. Check
$ 2 h eta(x) ≤ q x^8+nu chi x^5+e_0 $
for every real $x$ with $q=G_0$, and for $abs(x)≤1/10$ or $abs(x)≥5/8$ with $q=g_0$. These are univariate comparisons using the same interpolation and homogeneous coefficient tests. They cover both signs of $x$.

For $m>0$ set $r=m^(1/4)$ and $x=u/r$. When $abs(u)≤1/2$ or $abs(u)≥5$ use $G_0$. Otherwise $1/2<abs(u)<5$. For $m≤2/5$ we have $r≤4/5$, so $abs(x)≥5/8$. For $m≥10^7$ we have $r≥50$, so $abs(x)≤1/10$. Thus $g_0$ suffices in both outer ranges. Multiply by $r^8=m^2$ to get
$ 2m h eta(u) ≤ B_(T_0)+nu r^3 chi u^5+m^2 e_0. $
Averaging and integrating against $ell dif t$ removes the middle term by centering. Replacing $u,z$ by $-u,-z$ gives the other sign. Consequently $2m abs(P_a)≤E_1+c_a m^2$, completing the coverage in G.3 once the remaining budgets have been verified.
#mapping[Impact.Rank.Guard, Ceiling and Tail, Impact.Sheets.C0.Bound. The proof separates m equal to zero before taking a quotient by its fourth root.]

#pagebreak()
#top[APPENDIX    /    THE UPPER BOUND][G.8. Allowances and arithmetic checks]
On a panel let $a<b$ be the values of $tau=t^(1/4)$ at the endpoints and $x,y$ the corresponding allowances. Since $W=tau^3$, the contribution to the budget is
$ 4 integral_a^b ((b^3-tau^3)x+(tau^3-a^3)y)/(b^3-a^3) dif tau $
$ = (b-a) ((3b^2+2a b+a^2)x+(b^2+2a b+3a^2)y)/(b^2+a b+a^2). $
In units of $10^(-28)$ we use the integer part plus one, including the case of an integral value. For every disk row and exterior row the sum is at most $c_a$. The largest fraction of any exterior budget used is less than $0.858$. For the closest disk comparison the exact ratio equals
$ 1 - 619912901332331 / 333250711116275035840296875000000000000. $
Rounding that ratio to ordinary floating-point precision would lose the strict slack. The non-strict bounds suffice. This completes G.3 and Theorem 14.

= Checking many coefficients
The 133 disk rows, 561 knots and four sign pairs give $298452$ quartic families. Their checks use $1079605$ subintervals. The two stages in G.7 use $10206$ and $68641$ more. For a homogeneous form with coefficients $a_0,…,a_d$ choose $k$ so a bound on the sum of absolute coefficients is less than $2^k$. Evaluate at $(2^(k+1),1)$ and add $2^k sum_(i=0)^d 2^((k+1)i)$. Each digit in base $2^(k+1)$ is now $a_i+2^k$, with a suitable ordering of the coefficients. Its leading bit is one exactly when $a_i≥0$. The bound is checked by adding or multiplying bounds through the expression. This accounts for negative coefficients as well.

= Independent arithmetic checks
The projection scripts regenerate 616 Lean modules. A separate checker uses ordinary coefficient lists, convolution and an expanded discriminant. It also checks all directions and cost allowances. Another verifier checks the fifteen sets of matrix entries and the time comparisons on every panel. The explicit polynomial checks number $560(15 dot (9+76)+76)=756560$, counting repeated checks for the shared data. They complement the kernel proof of the implications, domains and integrals.
#mapping[Impact.Rank.Trap, Slots and Packed, Impact.Sheets and checks/Negative.lean. Independent checks in checks/regenerate.py, checks/radial.py and checks/envelopes.py.]
