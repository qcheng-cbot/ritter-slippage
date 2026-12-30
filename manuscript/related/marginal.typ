#import "layout-Marginal-Gain.typ": *
#let title = "Two extra sign blocks and the critical fee under transient square-root impact"
#show: paper.with(title)
#set text(size:13.7pt)
#set par(leading:.90em,spacing:1.08em)
#block(above:0pt,below:14pt)[
  #set par(leading:4pt,justify:false)
  #text(size:22pt,weight:"bold",fill:dark)[Two extra sign blocks and the critical fee under transient square-root impact]
  #v(5pt)
  #text(font:sans,weight:"bold",size:10.7pt)[Cheng Qian] #h(10pt)
  #fine[AI-generated research    /    Preprint]
]
#tag[Abstract][A restriction on the number of times a trader can reverse direction changes the common fee that rules out negative-cost round trips. We prove that two extra one-sided blocks strictly raise this fee for every positive initial budget $M$. The increase has exact order $M^(-7/4)$. We also obtain a uniform law for all increments of two or more blocks. The proof combines compression on a short interval with variations that use at most two additional blocks. A compactness and rigidity argument deals with fixed finite budgets. The accompanying Lean project includes the proofs of all ingredients.]

= 1. The model and the question
Let a continuous signed trading rate $v$ satisfy $integral_0^1 v=0$. Write $r(x)=op("sgn")(x)sqrt(abs(x))$ and $(K f)(t)=integral_0^t (t-u)^(-1/4) f(u) dif u$. Define
$ cal(B)(f,g)=integral_0^1 f K g, quad I(v)=cal(B)(v,r compose v), $
$ A=integral v^2, quad B=integral abs(v), quad D=A+B, quad C_s=I+s D. $
All integrals are Lebesgue integrals. Values of the kernel on the diagonal have no effect. A common fee $s≥0$ is safe for a class if $C_s≥0$ throughout that class.

On a full-measure set in $(0,1]$, assign nondecreasing integer labels in $0,…,M-1$ to times. Rates at times with the same label must have nonnegative product. A rate that admits such a labeling has *at most $M$ blocks*. It can pause, change speed arbitrarily and leave labels unused. Let $s_M$ be the infimum of safe nonnegative fees under this restriction and $s_∗$ its unrestricted counterpart. We ask how much the fee changes when a trader can reverse direction more often.
#mapping[The original cost and sign constraint are expanded in #raw("checks/Audit.lean"). The new results are in #raw("Impact.lean"). Internal names below have prefix #raw("Impact.StepGain") unless indicated otherwise.]

#pagebreak()
#top[RESULTS    /    UNIFORM IN BOTH PARAMETERS][2. What changes with the number of blocks]
#tag[Theorem 1][There is an absolute $c>0$ such that for integers $M≥1$ and $N≥2$,]
#band[$ c min(M,N) ≤ M^(7/4)(s_(M+N)-s_M) ≤ 10^37 min(M,N). $]
This applies with the same fees to balanced square-integrable rates. The continuous definition uses all rates continuous on the closed day. In particular $s_(M+2)>s_M$ for every $M≥1$. At every $s in [s_M,s_(M+2))$ there exists a continuous negative-cost round trip with at most $M+2$ blocks, and every such trip requires more than $M$ blocks.

#tag[Known inputs from the companion proof][The safe fees form $[s_M,infinity)$, $s_1=0$, and $s_M$ increases weakly to $s_∗$. For a constant $c_0>0$,]
$ c_0 M^(-3/4) ≤ s_∗-s_M ≤ 11 M^(-3/4). $
See [1, Appendix H]. Equality of the two admissible-class fees uses sign-preserving smoothing followed by an exact balance correction. All of these inputs are included as proved lemmas in this archive.

= Why a separate argument is needed
A gap comparable to $M^(-3/4)$ can be constant over long ranges. For instance, round $M$ down to a power of two before evaluating the power. Differencing estimates for the total gap gives no positive lower bound for a specific increment. The new argument uses the safety of alternative trades at $s_(M+2)$ while keeping the reference trade within $M$ blocks.

We prove that $M^(7/4)(s_(M+2)-s_M)$ is bounded above in §5 and bounded away from zero for all sufficiently large $M$ in §10. Sections 11–12 establish strictness separately for every fixed budget. Section 13 then handles $N$. The upper constant was chosen for simplicity. We leave open both a leading asymptotic constant and the size or strict positivity of every single-block increment.
#mapping[Impact.Rate.Range.safe, Range.same, one, monotone, lower_bound, upper_bound. Theorem 1 is Impact.Ritter.marginal and marginal_finite. The path assertion is Impact.Ritter.budget_strict.]

#pagebreak()
#top[BOUNDED COMPARISONS    /    PREPARATION][3. A cap that works for all budgets]
#tag[Lemma 2][For each $M≥2$ there is a sequence $v_n$ with at most $M$ blocks, $abs(v_n)≤512$, $integral v_n=0$, $B(v_n)≥10^(-5)$, and $C_(s_M)(v_n)→0$.]

*Proof.* First $s_2>1/100$. Use rates $1/16,-9/4$ on intervals of lengths $p=36/37$ and $q=1/37$. They balance. Integration of $G(t)=t^(-1/4)$ twice gives the self-weights $P(p),P(q)$ and cross-weight $P(1)-P(p)-P(q)$, with $P(t)=16t^(7/4)/21$. The coefficients of both variable powers after expansion are positive. The upper bounds $p^(7/4)<95319/10^5$ and $q^(7/4)<181/10^5$ follow by fourth powers. They give $C_(1/100)≤-27411/41440000$. Equality of the class fees justifies this discontinuous test.

Take $1/100<t<s_M$ tending up to $s_M$. Scale a negative-cost trade at $t$ by $B/A$ to get $A=B≤1$. Indeed minimizing the ratio of positive charges to impact over scales gives this choice. The normalized cost remains negative, and $C_(s_M)≤2(s_M-t)$. The bound $norm(K r(v))_infinity^2≤2B$ gives $B>1/10^4$ since $-I>B/50$.

Reverse both signs if necessary so that clipping to $[-512,512]$ leaves nonnegative integral. Adjust the upper cap to $a in [B/4,512]$ to restore balance. To see existence, let $l(x)=(-512-x)_+$, so $512 integral l(v)≤A$. At $a=B/4$ the clipped integral is at most $a-B/2+integral l(v)<0$. Use continuity. Let $w$ be the clipped rate. Balance gives $integral abs(w-v)=2 integral l(v)$, so $B(w)≥B/2$.

The two terms in $I(w)-I(v)$ are bounded above by $2 integral abs(w-v)$ and $3 integral abs(w-v)$. Use $norm(K r(w))_infinity≤2$, $norm(K^∗ v)_infinity≤3 sqrt(B)/2$ and $sqrt(B) abs(r(w)-r(v))≤2abs(w-v)$ from the root identity. The charge drop is at least $1024 integral l(v)$ since $x^2-512^2≥1024(-512-x)$ below the lower cap. Hence $C_(s_M)$ cannot increase. Clipping retains the labels. $square$
#mapping[Witness, Truncate, Eligible, Sequence. See also Impact.FiniteRate.Scaled.balance and kept.]

#pagebreak()
#top[REMOVING TWO BLOCKS    /    LOCALIZATION][4. Compression on a short interval]
#tag[Lemma 3][Suppose $M≥4$ and $v$ is balanced, measurable, $abs(v)≤512$, with at most $M+2$ blocks. There exists a cell $J$ of length $ell≤10/M$ on which we may replace $v$ by at most two consecutive one-sided rates plus idle time, leaving at most $M$ blocks in the day. The replacement preserves the cell integrals of $v,r(v),abs(v)$ and cannot increase the cell integral of $v^2$.]

*Proof.* In the label description for $M+2$ use only times in $(0,1]$. Put $z_i$ equal to the supremum of the times labeled at most $i$, adjoining zero to the set first. Among the $floor(M/4)$ gaps $z_(4j+4)-z_(4j)$ one is at most $8/M$, since their sum is at most one. Write $k=4j$. Set
$ J=(max(0,z_k-1/M), min(1,z_(k+4)+1/M)] . $
The padding handles repeated boundaries and costs at most $2/M$. Every labeled time before the cell or at its left endpoint has label at most $k$ by monotonicity and the supremum property. Every labeled time after it has label at least $k+5$. Keep the former labels, give the cell labels $k+1,k+2$ and subtract two from the later labels. This works also if one side is absent.

For each sign separately write $z=sqrt(abs(v))$ on the times of that sign, $b=integral z^2$ and $q=integral z$ on that set. If $q=0$ omit that sign. Otherwise trade at absolute root speed $b/q$ for duration $q^2/b$. These durations fit by Cauchy–Schwarz, $b/q≤sqrt(512)$, and the root and volume moments agree. The new energy for that side is $b^3/q^2≤integral z^4$ by Hölder. Play the buy, then the sell, then zero.

This order need not resemble the old chronology on $J$. The estimate in §5 controls the cost of changing that chronology, including the interaction with all trades outside the cell. $square$
#mapping[Spacing, Cuts, Fit, Draw, Preserve and Compress. The formal moment proof uses the supporting inequalities in Impact.Relax.Hull. The two required signs can have different durations and speeds.]

#pagebreak()
#top[REMOVING TWO BLOCKS    /    COST][5. An upper bound for the increment]
Let $P=K r(v)$ and $Q=K^∗ v$, with $(K^∗ v)(t)=integral_t^1 (u-t)^(-1/4)v(u)dif u$. For a constant $L$ define the price of a trial rate $x$ by
$ H_t (x)= x(P(t)+L)+r(x)Q(t)+s(x^2+abs(x)). $
For balanced $v,w$ we have the exact identity
$ C_s (w)-C_s (v)=integral (H_t (w(t))-H_t (v(t)))dif t + cal(B)(w-v,r(w)-r(v)). $
It follows by expansion and the integral constraint. The prices use the original fields throughout the comparison.

If $abs(v)≤512$, then $abs(P)≤46$ and $abs(Q)≤1024$. The changes of these fields over distance $ell$ are bounded by $3 dot 23 ell^(3/4)$ and $3 dot 512 ell^(3/4)$, respectively. Integrate the difference of the two translated kernels on the common domain, where monotonicity fixes its sign. Add the integral over the new strip. The sum is at most $2 integral_0^ell G≤3 ell^(3/4)$ before multiplying by the input cap. Thus, uniformly for $abs(x)≤10^24$,
$ abs(H_t (x)-H_u (x))≤10^29 abs(t-u)^(3/4). $

Let $w$ be the compressed trade of Lemma 3. Freezing $t$ at the right endpoint on $J$ makes the integrated price increment nonpositive for $s≥0$. Unfreezing costs at most $2 dot 10^29 ell^(7/4)$. Each input difference in the bilinear remainder is bounded by $2048$ and vanishes off $J$. The remainder is bounded above by $8 dot 2048^2 ell^(7/4)$, using $integral_0^ell G≤2 ell^(3/4)$. Thus
$ C_s (w)≤C_s (v)+10^30 ell^(7/4). $

Apply Lemma 2 at $M+2$ and compress each trade. Use safety of the compressed trades at $s_M$ and $D≥10^(-5)$ for the originals. With $Delta_M=s_(M+2)-s_M$ this gives
$ 10^(-5) Delta_M ≤ C_(s_(M+2))(v_n)+10^32 M^(-7/4). $
Let $n→infinity$. For $1≤M<4$ use $s_(M+2)≤1$. In all cases $M^(7/4) Delta_M ≤10^37$.
#mapping[Action, Freeze, Replace, Sequence and Ceiling. The proof keeps a reserve in every numerical bound.]

#pagebreak()
#top[ADDING TWO BLOCKS    /    THE BUDGET CONSTRAINT][6. A local variation with exact balance]
Call $v$ eligible if it is measurable, balanced, $abs(v)≤512$ and $B≥10^(-5)$. Fix such a trade in $M$ blocks and a fee $0≤s≤1$ safe at $M+2$. Put $e=C_s (v)≥0$. Choose $L$ uniquely by
$ integral [abs(v) (P+L)+1/2 abs(r(v)) Q+s(2v abs(v)+v)]=0. $
Since the coefficient of $L$ is $B$ and the other terms are uniformly bounded, $abs(L)≤10^12$. Denote the displayed integrand with $v$ replaced by $x$ and the fields held fixed by $T_t (x)$.

On a cell $J$ with $ell≤10^(-40)$ replace $v$ by the constant $b$, $abs(b)≤10^24$, to form $u$. This uses at most two new labels. Inserting one new sign in an existing block can split the old label into two. More explicitly, let $j$ be the largest label to the left, with default zero. Label the cell $j+1$ and add two to every subsequent label.

To restore balance put
$ w=u+lambda abs(u), quad lambda=-(integral u)/(integral abs(u)). $
Here $abs(integral u)≤2 dot 10^24 ell$ and $integral abs(u)≥10^(-5)-512ell$, so $abs(lambda)≤10^31 ell≤1$. No sign changes. For $abs(lambda)≤1$ the signed-root expansion holds even at $x=0$,
$ abs(r(x+lambda abs(x))-r(x)-lambda abs(r(x))/2)≤lambda^2 abs(r(x)). $
Indeed, $sqrt(1+y)-1$ has magnitude at most $abs(y)$ and differs from $y/2$ by minus half its square for $abs(y)≤1$. Also $abs(x+lambda abs(x))=abs(x)+lambda x$.

Consequently $H_t (w)-H_t (u)$ is $lambda T_t (u)$ plus an error bounded by $10^52 lambda^2$. The integral of $T_t (v)$ vanishes, $T_t (u)=T_t (v)$ off $J$ and both are bounded by $10^52$. Therefore
$ abs(integral (H_t (w)-H_t (u)))≤10^116 ell^2 . $
#mapping[The theorem two_more is the relabeling argument in module Panel. The multiplier, neutralization, signed-root estimate and price comparison are in Linear, Adjustment, Needle and Offset.]

#pagebreak()
#top[ADDING TWO BLOCKS    /    TOTAL PRICE DEFICIT][7. From a cell to arbitrary trial rates]
Both $abs(w-v)$ and $abs(r(w)-r(v))$ are bounded by $10^35 (bold(1)_J+ell)$. This uses the expansion of §6 off the cell and the rate caps on the cell. The first bound has integral at most $2 dot 10^35 ell$. The potential of the second is bounded by $4 dot 10^35 ell^(3/4)$, since a cell of length $ell$ contributes at most $integral_0^ell G$ to any row. The remainder in §5 is therefore at most $8 dot 10^70 ell^(7/4)$.

Insert these estimates in the identity in §5. The corrected trade $w$ has nonnegative cost by the safety assumption. Since $ell^2≤ell^(7/4)$ we conclude
$ integral_J (H_t (v(t))-H_t (b))dif t≤e+10^119 ell^(7/4). $
The price here compares to a single action without moving the fields. For any bounded measurable trial $a$ with $abs(a)≤10^24$, fix $y in J$ and take $b=a(y)$. By the time modulus of §5 the average of $H_t (b)$ differs from $H_y (a(y))$ by at most $10^29 ell^(3/4)$. Integrate in $y$ to obtain the same cell inequality with $H_t (a(t))$ in place of $H_t (b)$ and $10^120$ in place of $10^119$.

#tag[Lemma 4][For every integer $n≥10^40$ and every such trial $a$,]
#band[$ integral (H_t (v(t))-H_t (a(t)))dif t≤R_n, quad
R_n=n e+10^120 n^(-3/4). $]
Indeed sum over the $n$ equal cells. The test can be confined to any measurable subset by using $v$ elsewhere. The trial need not be balanced or satisfy a label budget, since only the corrected single-cell replacements were submitted to the safety inequality.

The factor $n$ on $e$ is essential to the argument. Later we will take $n$ proportional to $M$, accounting for the extra inverse power of $M$ compared with the total gap.
#mapping[Strip, Action, Patch.offset, Level.pin, Level.cell, Level.day and Level.local_test. Here n is an auxiliary mesh size, independent of the increase N in the final theorem.]

#pagebreak()
#top[TRANSLATIONS    /    A CAUSAL QUADRATIC FORM][8. Short shifts inside a fixed cell]
Fix $J=(l,u]$, $0<h≤l$, $h<u-l$, and put $delta f(t)=f(t+h)-f(t)$ on zero extensions. For any real $d$ set $f=bold(1)_J v$, $g=bold(1)_J (r(v)-d)$. Then
#band[$ cal(B)(delta f,delta g)≤R_n+(10^7+3000abs(d)) h. $]
*Proof.* Use the trial $v(t+h)$ on $U=(l,u-h]$, and in a separate comparison use $v(t-h)$ on $U+h$. Leave the original rate elsewhere. Change variables in the second price comparison and add. Both the local charges and the multiplier terms cancel exactly. Lemma 4 gives
$ integral_U (delta v delta P + delta r(v) delta Q) ≤ 2 R_n . $

First put $d=0$. We replace the fields by $K g$ and $K^∗ f$ on $U$. For the past field, the difference comes only from inputs before $l$. For $t in U$ the two kernels there have a difference of fixed sign. Its integral against a bounded input of cap $D$ is thus bounded in magnitude by $D$ times the corresponding absolute difference of $K bold(1)_(J^c)$, with the indicator restricted to the day. The latter is monotone on $J$ and bounded by $2$. Its integrated absolute difference over $U$ is at most $4h$ by telescoping. The same proof works for the future field with inputs after $u$. Bounding both input caps by $512$ gives an additional cost of at most $4194304 h$.

Extend the integral of $delta f delta(K g)+delta g delta(K^∗ f)$ to the day. Only two edge strips, each of length $h$, are added. The absolute integrand there is at most $2 dot 1024 dot 2048$. Since the original and shifted inputs are supported on the day, translation of the convolution and adjointness identify this integral as $2cal(B)(delta f,delta g)$. Divide by two and round up. Finally $delta(d bold(1)_J)$ has absolute integral at most $2abs(d)h$. The kernel column bound $4/3$ and $abs(delta f)≤1024$ give the stated bound. $square$
#mapping[Slide, Outside, Causal, Overlap and Interior. The edge terms are integrated before they are bounded to keep order h.]

#pagebreak()
#top[ANALYTIC INPUTS    /    COMPANION LEMMAS][9. The obstruction at a turning point]
We state precisely two ingredients proved in [1, Appendices F and H] and in the archive. The first uses the weak limits of bounded rates, tracking the first, second and fourth powers of the positive and negative root parts. We use one fixed free ultrafilter on the positive integers, with “eventually” in the corresponding sense.

*Turning-point estimates.* Suppose balanced normalized rates $u_j$ have $A=B>1/2000$ and $C_(s_∗)(u_j)→0$. Clip as in §3, undoing sign reversal, to obtain $v_j$. There are $k,y>0$ and $d in RR$ with the following property. For each $epsilon>0$ we may choose a cell $J=(l,u]$, $l>0$, of length $ell>0$. For each fixed $0<b≤l$ with $2b≤ell$, eventually, with $f=bold(1)_J v_j$ and $g=bold(1)_J (r(v_j)-d)$,
$ integral_J abs(v_j)≥y ell, quad norm(g-k f)_2^2≤epsilon ell, $
$ W(h)≔norm(M_h f)_2^2≤Y/4 quad (b≤h≤2b), quad Y=y^2 ell/8, $
where $M_h$ denotes the forward average over length $h$ on the real line. The constants come from the two nonzero signed rates in an optimal mixture at a nonzero inventory extremum. The affine function $d+k x$ interpolates $r$ at these rates. The signed mean vanishes at the center, while the mean absolute rate stays positive.

*Band estimate.* If $0<a≤b$ and $W(h)≥Y$ on $[a,2a]$, and the upper bound on $[b,2b]$ holds, then under the estimate of §8 for $a<h≤b$,
$ (gamma k/2)^2 Y ≤ 13 [gamma^2 k (4R_n a^(-3/4) +4 C_d b^(1/4)) + 2 T norm(g-k f)_2^2], $
with $gamma=2(2^(1/4)-1)$, $C_d=10^7+3000abs(d)$ and a universal finite $T≥0$. The bound uses the drop in the squared moving averages integrated over $dif h/h$. The crucial feature is that the affine approximation error is paid once for the whole band. Only the input for the shifted interaction changes from [1].
#mapping[Impact.Bins.settle, Impact.Rate.supply, short_lower and probe. These lemmas are imported with proofs. No convergence of pointwise rates is assumed.]

#pagebreak()
#top[ASYMPTOTIC LOWER BOUND    /    ORDER OF CHOICES][10. A contradiction for a sequence of budgets]
Suppose $M^(7/4) Delta_M$ is not eventually bounded away from zero. Choose $M_j→infinity$ with this expression tending to zero. Write $M=M_j$ temporarily. Since $s_M→s_∗>0.024$, choose positive fees $t_j<s_M$ with $M^(7/4)(s_M-t_j)→0$. Normalize a negative-cost example at $t_j$ as in §3. The resulting $u_j$ has $C_(s_∗)(u_j)≤2(s_∗-t_j)→0$. Eventually $-I(u_j)>B(u_j)/25$, so $B(u_j)>1/2000$ by the same square estimate. Discard finitely many terms.

Clip to get $v_j$. These trades retain at most $M$ blocks. The new costs at $s=s_(M+2)$ satisfy
$ 0≤e_j=C_s (v_j)≤C_s (u_j)≤2(s-t_j), quad e_j M^(7/4)→0. $
Use §9. First choose $epsilon$ so that $26 T epsilon < (gamma k/2)^2 y^2/24$. Fix the resulting cell and choose $b$ sufficiently small that the term involving $b^(1/4)$ is less than one third of the left side of the band estimate. Now fix $0<r_0≤b$ with $2048r_0≤y ell$. Set $a=r_0/M$.

For $a≤h≤2a$ at most $M$ intervals of length $h$ contain all window origins at which opposite signs could cancel. Indeed any window seeing two different labels crosses a supremum boundary. Averaging $abs(f)$ preserves its integral, so
$ integral_RR abs(M_h f)≥y ell-512 M h≥y ell/2. $
Cauchy–Schwarz and a support of length at most $2ell$ give $W(h)≥Y$. Thus §9 implies that for some fixed $eta>0$, eventually $M^(3/4)R_n≥eta$ *simultaneously* for all $n≥10^40$.

Set $n=q M$ with $q≥10^40$ a fixed integer so large that $10^120 q^(-3/4)<eta/2$. Now $M^(3/4)R_n=q M^(7/4)e_j+10^120 q^(-3/4)<eta$ eventually, a contradiction.
#mapping[Band, Candidate, Vanishing and Asymptotic. The Lean diagonal argument chooses both small gaps below the same positive tolerance and does not need a separate divergent subsequence.]

#pagebreak()
#top[FIXED BUDGET    /    MOMENT LIMITS][11. What equality of two fees would imply]
Suppose $M≥2$ and $s_M=s_(M+2)=s$. Take $v_j$ from Lemma 2 at $M$. By the bounded moment compactness theorem of [1, §12], along the fixed ultrafilter there is a measurable schedule $m$. At time $t$ it allocates fractions of total duration at most one to one buy and one sale, each of absolute speed at most $512$. The remainder is idle. Write $X,Z,V,U$ for its pointwise averages of rate, signed root, absolute rate and squared rate. Against every measurable-set indicator we have
$ v_j→X, quad r(v_j)→Z, quad abs(v_j)→V, quad v_j^2→E≥U. $
The inequality is almost everywhere. It is the inequality of the compressed fourth moment, with no loss in the first or second signed or unsigned moments. The positive and negative volumes converge separately. Also $integral X=0$ and $integral V≥10^(-5)$. In both slots the bilinear form is jointly continuous under this bounded convergence against indicators. This follows by approximating the kernel in $L^1$ by rectangle sums. Thus
$ cal(B)(X,Z)=-s integral (E+V)<0. $

#tag[Lemma 5][The limit uses at most one strict sign at almost every time.]
*Proof.* Suppose instead that $f$ equal to the minimum of the pointwise buy and sell volume densities has positive integral. Partition by successive levels of its continuous nondecreasing primitive to get $M+1$ ordered, disjoint half-open intervals with positive $f$ integral in each. Both sign volumes of $v_j$ would eventually be positive in every one of these intervals.

After removal of any null set we can then select $M+1$ strictly ordered times with alternating strict signs. Each successive pair forces a strict increase of the label. This contradicts the label count. Thus $integral f=0$, which proves the assertion by nonnegativity. $square$

This step still permits idling. In particular, sign purity alone does not identify $X$ with the trading rate obtained from $Z$. The price condition in §12 will give that stronger conclusion where it is needed.
#mapping[Impact.Relax.cluster_fields, Trace.product, Split, pure_limit and negative. The minimum of the volume densities has a bounded measurable representative.]

#pagebreak()
#top[FIXED BUDGET    /    LOCAL OPTIMALITY][12. A pure stationary limit is impossible]
The multipliers $L_j$ in §6 converge along the ultrafilter to some $abs(L)≤10^12$. Put $Y=K Z+L$ and $Q=K^∗ X$. For each fixed $abs(b)≤10^24$ and measurable set $S$, use $b$ on $S$ and $v_j$ elsewhere in Lemma 4. First pass to the limit in $j$ for fixed $n$. In terms containing a field, absorb $bold(1)_S$ into the other argument of $cal(B)$. Then send $n→infinity$. We obtain
$ integral_S (X Y+Z Q+s(E+V))≤integral_S (b Y+r(b)Q+s(b^2+abs(b))). $
The right side's integrand for $abs(b)>10^24$ exceeds its value at zero by the quadratic term, since $abs(Y),abs(Q)≤10^13$ and $s≥1/100$. Use all measurable $S$, a countable dense set of actions and continuity in $b$. Replace $E$ by its lower bound $U$. The resulting pointwise inequality holds almost everywhere for every real $b$ simultaneously.

Multiply both sides by $rho=s_∗/s>0$. With $b=z abs(z)$ this is the minimum condition for the local polynomial
$ z abs(z) rho Y+z rho Q+s_∗ (z^4+z^2). $
The mixture attains its minimum. At a nonzero global extremum of the inventory $integral_0^t X$ inside the day, $Q$ is nonzero by the layer representation in [1, Appendix B.7]. Such an extremum exists since $cal(B)(X,Z)<0$. On a neighborhood the absolute value of $Q$ stays away from zero. Zero cannot minimize the polynomial there, by its derivative at zero. Lemma 5 therefore gives a single active action almost everywhere.

The local rigidity argument of [1, Appendix B] now applies. On a given sign the minimizing root levels satisfy the same square-root modulus with constant multiplied by $rho$. The two-point swap inequality is unchanged after division by $rho$. Section 12a details these hypotheses. Rigidity gives one strict sign bounded away from zero throughout a smaller interval up to null sets. This contradicts the extremum. Hence $Delta_M>0$. For $M=1$ use $s_1=0<s_2≤s_3$.
#mapping[Pairing, Profits, Variation, Limit, Stationary, Region, Rigidity, Turn and Positive. The necessity of the local minimum condition uses only the two additional blocks.]

#pagebreak()
#top[FIXED BUDGET    /    RIGIDITY CHECK][12a. Checking the scaled fields]
For clarity we spell out how the proof transfers to a different common fee. Use lowercase $z$ for the active signed root $Z(t)$, so $X(t)=z abs(z)$. Let $c$ be the inventory extremum from §12. Choose $R,d>0$ such that the interval of radius $2R$ around $c$ has distance at least $d$ from the boundary of the day and $abs(Q)≥abs(Q(c))/2$ there. Since $rho Q≠0$, all minimizers are nonzero. They satisfy
$ 2 abs(z) rho Y+rho Q+s_∗ (4 z^3+2 z)=0. $
If $D$ bounds both $abs(z)$ and $abs(rho Y)$, then
$ abs(z)≥rho abs(Q(c))/(2 (2D+s_∗ (4D^2+2)))=:m>0. $

Take $F>0$ bounding $abs(X)$ and $abs(Z)$. The two fields $rho Y$ and $rho Q$ have modulus at most $3rho F sqrt(abs(t-u))$ on the day by §5. For a pair of times of the same active sign, the comparison of the two cubic equations with the minimizing curvature bound in [1] gives
$ abs(Z(t)-Z(u)) ≤ (2F+1)3rho F/(6s_∗ m^2) sqrt(abs(t-u)). $
The corresponding bound for $X$ follows with a further factor $2F$. If the second time lies outside the larger interval and the first is in the interval of radius $R$, add $2F/sqrt(R)$ to either modulus constant.

At arbitrary active times, not necessarily of the same sign, test each minimum with the other's chosen action. Adding the inequalities cancels the local charges. Dividing by $rho$ leaves
$ (X(u)-X(t))((K Z)(u)-(K Z)(t))+(Z(u)-Z(t))(Q(u)-Q(t))≤0. $
These are the boundedness, separation, same-sign regularity and swap hypotheses of the local rigidity lemma. Its conclusion makes the indicator of $Z>0$ constant almost everywhere near $c$. The argument has used no prior claim of global optimality at $s_∗$ for this fixed-budget limit.
#mapping[Impact.Choice.Wins.away and Wins.same, Ready.swaps, Region.same, Region.law, Impact.Moving.Law.flat and Impact.Choice.Turn.critical.]

#pagebreak()
#top[COMPLETION    /    ALL INCREMENTS OF AT LEAST TWO][13. Summation and consequences]
The finitely many exceptional positive values of $M^(7/4) Delta_M$ left by §10 have a positive minimum, if there are any exceptions. Thus there is a single $a>0$ such that for every $M≥1$,
$ a≤M^(7/4) Delta_M≤10^37 . $
Write $k=min(M,floor(N/2))$. Then $3k≥min(M,N)$ for $N≥2$. For $0≤i<k$ we have $M+2i≤3M$, so $(M+2i)^(7/4)≤9 M^(7/4)$. Monotonicity and summation give
$ M^(7/4)(s_(M+N)-s_M)≥M^(7/4)sum_(i=0)^(k-1) Delta_(M+2i) ≥ a k /9. $
This proves the lower estimate with $c=a/27$. For the upper estimate, each single-block increment from an index $j≥M$ is bounded by $Delta_j≤10^37 M^(-7/4)$. Sum these $N$ inequalities. Independently, the total gap is at most $11 M^(-3/4)$, proving the minimum of the two bounds as claimed.

The additional assertion in Theorem 1 now follows from the two safety characterizations. If $s_M≤s<s_(M+2)$, the safety statement for $M+2$ fails and the one for $M$ holds. A negative-cost continuous trade furnished by the first failure cannot be described with $M$ labels. $square$

= Interpreting the exponent
If the number of extra blocks is fixed and at least two, the gain is of order $M^(-7/4)$. If the number added is proportional to the initial budget, the gain has the larger order $M^(-3/4)$, which is the same order as the entire remaining gap. The statement controls the change in a critical fee. It makes no claim that a trader's dollar profit has the same scaling.

There is no evaluation here of either the lower constant or the first few restricted cutoffs except for $s_1=0$. Universal bounds with large constants have limited use as numerical estimates.
#mapping[The uniform theorem in Positive, Multiple, Total and the public interface in #raw("Impact.lean"). In the theorem statements the index N always counts additional blocks.]

#pagebreak()
#top[VERIFICATION    /    RELATED WORK][14. Scope and reproducibility]
The model is the normalized transient example in Ritter [2]. Its continuous problem permits arbitrarily many reversals. The exact finite-budget sensitivity in Theorem 1 is a further question addressed in this supplement. Numerical buy and sell oscillations in nonlinear transient execution have been studied before [3]. Lee [4] gives rigidity results and switching constructions in related impact models. These comparisons matter for the interpretation of the sign restriction.

A search on 26 December 2026 covered these works, common slippage thresholds, switching rates, sign changes and round-trip cost bounds in power-law transient models. I did not locate a proof of the two-block estimate for this fee. This is a limited literature check. Neither the search nor formal verification establishes priority.

= Verification boundary
The project uses Lean 4.24.0 with a pinned Mathlib revision. The script #raw("verify.sh") rebuilds the proof, expands the cost and sign assumptions, audits specified theorem dependencies, replays project declarations in the Lean kernel and runs independent rational checks. The check of the seed trade is entirely within Lean. The imported 256-cell rational certificate supplies a lower bound for the unrestricted fee. The code, data and reproduction script for it are included.

Cheng Qian is the responsible submitter. OpenAI Codex developed the argument, wrote the Lean proofs and generated the text and tests. There is no claim of external review or live-market validation.

= References
#set text(size:11.5pt)
#set par(leading:.6em,spacing:.79em,justify:false)
[1] C. Qian. _A computable slippage threshold for transient square-root impact_. Companion chapter in this preprint. See §§10–12 and Appendices B, F and H. Proof dependencies are included in this project's source.

[2] G. Ritter. #ref("https://doi.org/10.3390/investment1010002")[Price manipulation theorems for nonlinear transient impact models]. _Investment_ *1* (2026), article 2, §3.4.

[3] G. Curato, J. Gatheral and F. Lillo. #ref("https://arxiv.org/abs/1412.4839")[Optimal execution with nonlinear transient market impact]. arXiv:1412.4839 (2014), Appendix A.1.

[4] M. Lee. #ref("https://arxiv.org/abs/2609.02447")[Price manipulation in nonlinear transient impact models] (subtitle omitted). arXiv:2609.02447 (2026), §9.

