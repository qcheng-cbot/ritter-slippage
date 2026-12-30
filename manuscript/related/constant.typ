#import "layout-Two-Rates.typ": *
#import "figures.typ": curve,small
#let title = "The exact two-rate threshold for transient square-root impact"
#show: paper.with(title)
#set text(size:13.0pt)
#set par(leading:.76em,spacing:1.04em)
#block(above:0pt,below:12pt)[
  #set par(leading:5pt,justify:false)
  #text(size:21.4pt,fill:dark,weight:"bold")[The exact two-rate threshold for \ transient square-root impact]
  #v(7pt)
  #text(font:sans,weight:"bold",size:10.8pt)[Cheng Qian] #h(9pt)
  #fine[AI-generated research    /    Preprint]
]
#tag[Abstract][We optimize the two-block lower bound in Ritter (2026, §3.4) for the kernel $t^(-1/4)$. The answer is algebraic, with a unique time split and a unique nonzero volume magnitude at equality. The best common fee in this family is between $0.012663950663168953410$ and $0.012663950663168953411$. A continuous rate with only one change of direction already has negative cost at $0.01538$. Two more continuous examples reach $0.02112$ and $0.024$. The latter uses 132 pulses. The proofs include the literal triangular integral, all sign cases and exact integer comparisons in Lean 4.]

= 1. Model and scope

On the unit interval let the signed rate be $v$, with $integral_0^1 v = 0$. Set
$ Z(a)=op("sgn")(a) sqrt(abs(a)), quad G(h)=h^(-1/4) space (h>0), $
$ J(v)= integral_0^1 v(t) integral_0^t G(t-u) Z(v(u)) dif u dif t, $
$ D(v)=integral_0^1 (v^2+abs(v)), quad C_s (v)=J(v)+s D(v). $
We assign $G(0)=0$ under the integral. Both the impact amplitude and reference rate are one. Zero volume means the rate integrates to zero. The sign convention for buying is arbitrary since simultaneous reversal preserves $C_s$.

#band[#tag[Scope][We compute the exact fee for rates constant on each of two adjacent intervals. The unrestricted critical fee $s_∗$ in the companion paper is larger. Our examples with more intervals prove lower bounds for that problem independently of the companion's series, compactness argument or upper certificate.]]

Two consecutive constant rates are ordinary step functions. The constructions in Sections 5–7 give continuous rates, so no assumption about extending the admissible class is needed for their lower bounds.

#mapping[All theorem names below have prefix #raw("Impact.Blocks"). The definitions #raw("triangle") and #raw("expense") have prefix #raw("Impact"). The audit expands both functionals.]

#pagebreak()
#top[02     /     TWO RATES][The extremal schedule]
Write $t$ for the first duration, $b=1-t$, and $V$ for the signed first volume. A balanced two-rate path is
$ v_(t,V)(y)=cases(V/t & 0<y≤t, -V/b & t<y≤1), quad 0<t<1. $
For $x=(b/t)^(1/4)$ let $u=(1+x^4)^(1/4)$, $N=1+x^4+x^5+x^7$, and define
$ Q(x)=8/(21 sqrt(2)) dot (u^7-N)/(x^2 u^5), $
$ P_0 (x)=2+5x^4-3x^5-5x^7+3x^8+2x^9. $

#tag[Theorem 1][There is exactly one root $x_0$ of $P_0 (x)=2u^7$ in $[7/20,3/4]$. Set $t_0=1/(1+x_0^4)$ and $s_c=Q(x_0)$. Then]
$ (forall t in (0,1), forall V in RR, quad C_s (v_(t,V)) ≥ 0) quad arrow.l.r.double quad s≥s_c. $
At $s=s_c$ the nonzero equality cases are exactly
$ t=t_0, quad abs(V)=2t_0 (1-t_0). $
Thus the magnitudes of the two rates are $2(1-t_0)$ and $2t_0$. A time reversal would change the cost. Reversing both signs leaves it unchanged.

#curve()
#fine[Figure 1. The signed quotient as the fourth root of the duration ratio varies. This graph uses rounded data. The sign argument on page 4 covers every positive ratio.]

#band[The optimal split is extremely uneven. At equality the first side lasts about 97.27% of the session. Its absolute rate is about 0.05456. The other side has absolute rate about 1.94544.]

#mapping[#raw("two_constant_rates"), #raw("zero_cost"), #raw("normalize"), #raw("peak_unique"), #raw("all_pivots").]

#pagebreak()
#top[03     /     EXACT REDUCTION][Time and scale separate]
= 2. Cost of one split

Twice integrating the kernel gives $P(d)=16/21 max(d,0)^(7/4)$. For a later interval $(l,r]$ and an earlier one $(a,b]$, integration with the causal order imposed gives
$ W=P(r-a)-P(r-b)-P(l-a)+P(l-b). $
This includes an interval paired with itself, in which case $W=P(r-l)$. In general the identity follows by integrating the earlier variable first, using the primitive $4/3 max(d,0)^(3/4)$. The singularity is integrable even when the intervals touch or agree.

The diagonal contributions for the two rates give $16/21 abs(V)^(3/2)(t^(1/4)+b^(1/4))$. Only one cross term survives. Hence
$ J=16/21 abs(V)^(3/2) (t^(1/4)+b^(1/4)-(1-t^(7/4)-b^(7/4))/(b sqrt(t))), $
$ D=V^2/(t b)+2abs(V). $
Introduce $alpha=abs(V)/sqrt(t b)$ and $beta=sqrt(2abs(V))$. They are the square roots of the quadratic charge and the absolute volume. Substitution of $t=1/u^4$ and $b=x^4/u^4$ yields $J=-2Q(x) alpha beta$ and $D=alpha^2+beta^2$. Thus
#band[$ C_s=s(alpha-beta)^2+2(s-Q(x)) alpha beta. $]

For $V≠0$, both factors $alpha,beta$ are positive and $alpha=beta$ holds precisely at $abs(V)=2t b$. The scale can therefore be chosen to detect the strict inequality $s<Q(x)$ for any given $x$. If $Q$ has a unique positive maximum, substitution of that maximum for $s$ proves the theorem and both necessity and sufficiency of its equality conditions.

In Ritter's convention the scale-invariant ratio on this family is $2Q(x)$. We work with its half so all numbers can be compared directly with the common coefficient $s$.

The placement of the square root in the cross term matters. The signed square root belongs to the earlier rate. Interchanging $t$ and $b$ in that factor would identify the wrong time order.

#mapping[#raw("On.kernel"), #raw("On.bill"), #raw("pair_bill"), #raw("expense_id"), #raw("bill_id"), #raw("decomposition"), #raw("scale_iff").]

#pagebreak()
#top[04     /     GLOBAL MAXIMUM][One turn on the relevant interval]
= 3. A sign proof

Let $S=P_0-2u^7$ and $R=(u^7-N)/(x^2 u^5)$. As $u'=x^3/u^3$,
$ R'=S/(x^3 u^9), quad
 S'=x^3 (20-15x-35x^3+24x^4+18x^5-14u^3). $
For checking the bounds, $1≤u^3≤1+3x^4/4$. The second inequality follows from
$ 4+3x^4-4u^3=(u-1)^2(3u^2+2u+1)≥0. $

#tag[Left][For $0<x≤7/20$, the upper bound on $u^3$ gives]
$ S / x^4 ≥ 3/2-3x-5x^3+3/2 x^4+2x^5 > 0. $
Indeed $3/2-3(7/20)-5(7/20)^3>0$.

#tag[Middle][For $7/20≤x≤2/5$, $24x+18x^2≤13$. This gives]
$ S' / x^3 ≤6-15x-22x^3<0. $
For $2/5≤x≤3/4$ use $24x+18x^2<35$ and $6-15x≤0$. The sign of $S'$ is again negative. The endpoint comparisons on page 5 bracket one zero of $S$. Strict decrease proves uniqueness on this interval.

#tag[Right][For $3/4≤x≤1$, use]
$ u^7≤(1+3x^4/4)(1+x^4)≤1+x^4+x^5+x^7. $
The last comparison uses $3x^4/4≤x^5$ and $3x^8/4≤x^7$. For $x≥1$, $u≥x$, so
$ 1=u^4-x^4≥x(u^3-x^3)≥u^3-x^3. $
This gives $u^7≤(1+x^3)(1+x^4)≤N$.

Thus $Q$ rises and then falls up to $3/4$, and is nonpositive beyond it. Its value at the isolated zero is strictly positive. In particular, no claim about the number of stationary points further to the right is required.

#mapping[#raw("raw_d"), #raw("slope_d"), #raw("rise"), #raw("turn"), #raw("tail"), #raw("up_to"), #raw("down_to"), #raw("quote_strict").]
#pagebreak()
#top[05     /     RATIONAL ENDPOINTS][An algebraic answer with certified digits]
= 4. Isolation and evaluation

Let
$ L=0.409232134958274475124279, quad R_0=L+10^(-24). $
The signs $S(L)>0>S(R_0)$ can be checked entirely with rationals. For clarity, take
$ z_1=1.006939068256968984022823073, $
$ z_2=1.006939068256968984022823136. $
Direct integer multiplication after clearing denominators gives
$ z_1^4>1+L^4, quad P_0 (L)>2z_1^7, $
$ z_2^4<1+R_0^4, quad P_0 (R_0)<2z_2^7. $
These four comparisons together with strict decrease identify a unique root $x_0$ in the relevant interval. It is algebraic because it solves $P_0^4-16(1+x^4)^7=0$, a nonzero polynomial equation. The proof uses the unsquared sign comparisons to exclude extraneous solutions.

Let $l=1.0069390682569689840228230$ and $h=l+2 dot 10^(-25)$. The inequalities $l^4≤1+L^4$ and $h^4≥1+R_0^4$ imply $l≤u(x_0)≤h$. Enclose $sqrt(2)$ between $a=1.414213562373095048801688$ and $a+10^(-24)=b$. In the expression for $Q$, use
$ (8(l^7-N(R_0)))/(21 b R_0^2 h^5) ≤ Q(x_0) ≤ (8(h^7-N(L)))/(21 a L^2 l^5). $
The resulting bounds give
#band[$ 0.012663950663168953410 ≤ s_c ≤ 0.012663950663168953411, $
$ 0.972718631494786829217 ≤ t_0 ≤ 0.972718631494786829218. $]

In particular, $s_c$ lies strictly above zero. This completes the maximization argument. All decimals in these comparisons denote exact rationals.

#mapping[#raw("positive_left"), #raw("negative_right"), #raw("peak_range"), #raw("u_range"), #raw("cutoff_range"), #raw("pivot_range"). The algebraicity observation follows in the text from the certified equation.]

#pagebreak()
#top[06     /     A SEPARATION][One reversal allows more than two rates]
= 5. A three-piece control

Consider the signed rates $-49/100$, $-4/100$, $169/100$ for $1$, $30$, $1$ ticks respectively. Each tick takes $1/32$ of the horizon. Volume on either side is $169/3200$ and $D=32621/160000$. Section 7 certifies $J+0.015383D<0$.

#small()

#fine[Figure 2. The equal tick lengths show the actual time proportions. Multiplying all the areas by 1/32 gives volumes in unit time. The continuous version replaces both edges of each constant piece with a short taper.]

Let $r=10^(-9)$ and
$ g(z)=max(0,min(1,z/r,(1-z)/r)). $
The following rate is continuous on the entire real line,
$ v(y)=-49/100 g(32y)^2 - 4/100 g((32y-1)/30)^2 +169/100 g(32y-31)^2. $
Every term is supported on its respective interval. This fixes the order of signs. It also preserves balance since all volumes are multiplied by the same shape factor.

#band[#tag[Theorem 2][At $s=0.01538$ every balanced pair of consecutive constant rates has nonnegative cost, yet the continuous $v$ just displayed has $C_s (v)< -10^(-7)$. It is nonpositive up to $31/32$ and nonnegative thereafter.]]
The continuous rate has two selling pulses and one buying pulse. Its two selling pulses meet at zero. The only reversal is from selling to buying. This result supplies a lower bound for the family with one reversal. Its exact optimum is not used here.

#mapping[#raw("Three.explicit"), #raw("Three.sell_first"), #raw("Three.buy_last"), #raw("Three.separation"), #raw("Three.smooth_result").]

#pagebreak()
#top[07     /     CONTINUOUS RATES][An error bound independent of pulse count]
= 6. One taper on each piece

On any finite partition of the session, write $a_i$ for the rate on cell $i$, and suppose $abs(a_i)≤4$. Let $g_i$ be $g$ from page 6 rescaled to that cell. Put $w=sum_i a_i g_i^2$. Continuity follows from the zero values of $g$ at both ends. For $k=1,2$, each cell average of $g_i^k$ is the same number $integral_0^1 g(z)^k dif z ≥ 1-2r$ since the middle subinterval has that length. Hence $w$ is balanced whenever the original step rate $v$ is, and $D(w)≤D(v)$.

For $t$ in cell $i$ and $u$ in cell $j$, $Z(w(u))=g_j (u)Z(a_j)$. Since $0≤g_i,g_j≤1$, we have
$ abs(w(t)Z(w(u))-a_i Z(a_j)) ≤ 8 ((1-g_i (t)^2)+(1-g_j (u))). $
Integrate against the positive kernel over the ordered part of each rectangle. Each row and each column of the kernel has integral at most $4/3$. The weighted errors add to at most
$ abs(J(w)-J(v)) ≤ 8 dot 4/3 (2r+2r) = 128/3 r. $
There is no factor counting the cells, because the sum of all their lengths is one. This also explains why the narrow tapers can be justified without sampling their edges.

#tag[Theorem 3][For each row in the following table, the step rate has $C_q<0$. Its continuous version with $r=10^(-9)$ has $C_s< -10^(-7)$.]
#align(center,table(columns:(64pt,91pt,91pt,141pt),fill:(x,y)=>if y==0{wash},
 [*Pieces*],[*Step $q$*],[*Continuous $s$*],[*Volume per side*],
 [3],[0.015383],[0.01538],[$169/3200$],
 [12],[0.021122],[0.02112],[$6947/80000$],
 [132],[0.024003],[0.024],[$2038717/20000000$]))
Indeed each certificate ensures $D(v)≥1/10$, so $C_s (w)<128r/3-(q-s)/10$. Both the reserve and the zero volume are checked in Lean.

#mapping[#raw("loss_mass"), #raw("rect_loss"), #raw("bound"), #raw("Qualified.gentle_rate"), #raw("ordinary").]

#pagebreak()
#top[08     /     REPRODUCIBILITY][The integer data behind the examples]
= 7. Exact inputs and an independent check

For integers $y_i,h_i$ and a scale $R$, set $a_i=y_i abs(y_i)/R^2$, duration $h_i/T$, $T=sum_i h_i$. For the twelve-piece example use $T=200$ and $R=20$.
#align(center,table(columns:(41pt,auto,auto,auto,auto,auto,auto,auto,auto,auto,auto,auto,auto),inset:(x:5pt,y:7pt),fill:(x,y)=>if x==0{wash},
 [$y_i$],[-19],[-9],[-5],[30],[-6],[31],[-6],[28],[-5],[26],[-4],[19],
 [$h_i$],[4],[13],[139],[1],[12],[1],[8],[2],[7],[2],[5],[6]))
For 132 pieces the data are in #raw("checks/tapes/long.txt"), with $T=10000$, $R=100$. There is a single signed rate per cell. The search used floating point optimization. Only the final integers enter the proof.

For each nonnegative endpoint difference $d/T$ let $H=10^12$. The checker certifies a proposed integer $m$ by testing
$ (21m)^4 T^7 ≤ (16H)^4 d^7 ≤ (21(m+1))^4 T^7. $
Thus $m≤H P(d/T)≤m+1$. It clips negative differences to zero, forms signed upper bounds on every rectangle and verifies balance, the lower bound on $D$, the cap, and $C_q<0$. A separate program uses endpoint jumps of the zero-extended step rates. With endpoints $t_i$, its formula is
$ -J=sum_(i>j) Delta a_i Delta Z_j P(t_i-t_j). $
This follows by telescoping the four terms in $W$ and includes the two exterior jumps. The independent check also rejects all three step tests at $q+10^(-6)$.

The twelve-piece result exceeds the example in #ref("https://gordonritter.com/papers/ritter2026slippage.pdf#page=19")[Ritter (2026), §3.4], where $q_"num"/2<0.021006308$ on 128 equal cells. Our durations differ. No optimality or minimal cell count is asserted for these tables. #ref("https://arxiv.org/pdf/2609.02447#page=45")[Lee (2026), Theorem 9.7] studies the sign for two blocks without these fees.

#mapping[The Lean checker uses the project sources and the pinned mathlib version. OpenAI Codex derived the arguments and generated the examples, code, verification and text. The accompanying review gives the trust boundary. No independent human review or priority is claimed.]
