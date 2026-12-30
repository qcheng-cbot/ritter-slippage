#import "layout.typ": *
#set par(justify:true,leading:0.63em)
#top[APPENDIX    /    ORDINARY TRADING][F. What almost optimal rates must do]

An ordinary rate can trade in only one direction at a time. An optimizer in the relaxation mixes two directions on an interval. We now show what survives in ordinary trading. Write $kappa=A/B$ for a nonzero rate, its speed magnitude averaged with weights proportional to volume.

#tag[Theorem 12][For every integer $N≥1$ and $epsilon>0$ there is $0<delta<1/20000$ with the following property. For every balanced $v in L^2$ satisfying]
$ -I>2(s_∗-delta)sqrt(A B), $
there are $N$ consecutive, equal, half-open intervals in $[0,1]$, each of length $h>delta$, with $N h<epsilon$. The same parameters $a,b,e,p$ work on every interval. Here $a,b$ denote positive *speed magnitudes* in units of $kappa$, with $a$ for buys and $b$ for sells. They satisfy
$ a,b>delta, quad U=a+b<8, quad (U-4 sqrt(a b)) U=2 sqrt(a b), $
$ p a=(1-p)b, quad p-e,1-p-e>delta, quad 0<e<min(1,epsilon p,epsilon(1-p),epsilon/2). $
In each interval the two rows below describe disjoint sets of times.

#table(columns:(.65fr,2.1fr,1.18fr),fill:(x,y)=>if calc.even(y){wash},
  [Side],[Speed test],[Fraction of time],
  [Buy],[$ v>0, quad abs(v-kappa a)<e kappa a $],[$ (p-e,p+e) $],
  [Sell],[$ v<0, quad abs(-v-kappa b)<e kappa b $],[$ (1-p-e,1-p+e) $])
Together the two sets take more than $1-epsilon$ of each interval. Either
$ p-e>16/17, quad 16(1+e)a<(1-e)b, $
or the interchanged assertion holds with $a,b$ swapped and $p$ replaced by $1-p$. Thus the faster band lies entirely above sixteen times the slower band. The direction of the faster band is the same on all $N$ intervals.

This applies to every negative-cost rate with common fee $s≥s_∗-delta$, and also with unequal positive fees satisfying $eta sigma≥(s_∗-delta)^2$. In the common case there are continuous examples at every fee in $[s_∗-delta,s_∗)$. The theorem does not give a numerical value for $delta$.
#mapping[Impact.Ritter.near_bins, critical_bins and Impact.Bins.Site, Shape, Together.bounds, duration, ratio. The parameter p is the nominal buying fraction b/(a+b). No regularity of the ordinary speed is assumed.]

#pagebreak()
#top[APPENDIX    /    ORDINARY TRADING][F.1. Preventing loss at large speeds]
First set $A=B$ by replacing $v$ with $v/kappa$. The ratio in the hypothesis is unchanged. Use a measurable representative. We will prove the assertion in this normalization and restore the original units at the end.

Suppose uniformity fails. For each $n≥1$ there is a normalized rate $u_n$ with the indicated strict quotient inequality for some $0<delta_n<min(1/20000,1/(n+1))$, violating the conclusion for $delta_n$. It also violates the interval and parameter conditions with every lower floor raised from $delta_n$ to $1/(n+1)$. Since $B≤1$,
$ 0 ≤ C_(s_∗)(u_n) < 2 delta_n B(u_n) ≤ 2/(n+1). $
Moreover $-I(u_n)>B(u_n)/25$. If $B≤1/2000$, Cauchy–Schwarz gives $abs(K(r compose u_n))^2≤2B≤1/1000$ everywhere, forcing $-I≤B/25$. Hence $B>1/2000$.

= A uniform clipping estimate
Apply balanced clipping from Appendix B at the fixed fee $1/50$. Write $x_n$ for the clipped rate with any sign reversal undone. Then $abs(x_n)≤512$, $B(x_n)≥1/4000$, and $x_n$ has the same weak sign as $u_n$ with smaller or equal absolute value. Let $L_n=abs(u_n)-abs(x_n)≥0$. Since the cost did not increase at the fixed fee and $s_∗-1/50>1/250$,
#band[$ 0≤C_(s_∗)(x_n)≤C_(s_∗)(u_n)-1/250 integral L_n . $]
In particular the discarded absolute volume tends to zero.

= Retaining all four first and second moments
The weak compactness argument of §§11–12 only needs measurability of the bounded inputs. Use a single free ultrafilter. The limiting schedule has $B≥1/4000$. Its cost at $s_∗$ is at most zero by lower semicontinuity of the energy and convergence of impact and volume. By relaxed safety it is an optimizer. The integrals on every fixed interval of the positive and negative root magnitudes and their squares converge along this filter to the four corresponding moments of that schedule.
#mapping[Impact.Bins.floor_vol, reduce, Pair.cost and settle. The proof uses Relax.cluster_fields and carries four separate weak limits. Convergence of the net speed alone would not suffice.]

#pagebreak()
#top[APPENDIX    /    ORDINARY TRADING][F.2. From moments to observed durations]
Choose a nonzero global inventory extremum $c$ of the limiting schedule, as supplied by Appendix B. On an open neighborhood of $c$, Appendices D–E supply continuous representatives $P,alpha,beta$ for the buying fraction and the two positive root levels, with no idling. At the center set
$ p=P(c), quad a=alpha(c)^2, quad b=beta(c)^2. $
Zero net speed there gives $p a=(1-p)b$. The tie relation gives the equation for $U$. We have $U<8$ and one speed exceeds sixteen times the other. The slower side therefore has fraction strictly over $16/17$. Choose $e>0$ so small that every required strict inequality apart from the floor holds. These choices are now fixed.

= Two tests with a clipping penalty
Put $tau=(e/4)^2$ and $Phi_a (y)=1-(1-sqrt(max(y,0)/a))^2$. Let $D_a$ indicate the positive speed band $abs(y-a)<e a$, $y>0$. Define
$ F(y)=Phi_a (y)+(1-tau)Phi_b (-y)-(1-tau), quad H=1/a+(1-tau)/b. $
For raw speed $u$ and its clipped value $x$,
#band[$ F(x)-H(abs(u)-abs(x)) ≤ tau D_a (u). $]
Indeed $F(u)≤0$ for $u≤0$. For positive $u$ we have $F(u)≤tau$, and $F(u)>0$ implies $abs(1-sqrt(u/a))<e/4$, giving $abs(u/a-1)<e$. Clipping can increase each $Phi$ only by the loss in its linear term, since its positive root term only decreases. This proves the display. Test the selling band by reversing both signs and swapping $a,b$.

= Why the center is decisive
$F$ is affine in the four retained moments. Its limiting local average $f$ is continuous near $c$, with $f(c)=tau p$ because $F(a)=tau$ and $F(-b)=0$. The reflected test has central value $tau(1-p)$. Shrink the window so the two limiting averages exceed $tau(p-e/2)$ and $tau(1-p-e/2)$ throughout, up to a null set.
#mapping[Impact.Bins.lower, detected_time, End.window and End.ready. In the Lean tests the parameters passed to phi are the positive square roots of the target speeds. The pointwise penalty is essential even though it vanishes after taking limits.]

#pagebreak()
#top[APPENDIX    /    ORDINARY TRADING][F.3. One set of parameters for every bin]
Choose $N$ consecutive bins in the window starting at $c$, with common length $h>0$ and $N h<epsilon$. On each bin integrate the first test, using the *whole-day* discarded volume to dominate the loss there. The integral of $F(x_n)$ converges along the filter to at least $h tau(p-e/2)$. The discarded volume tends to zero. Thus the buying band occupies more than $h(p-e)$ of the bin eventually. Likewise the selling band occupies more than $h(1-p-e)$.

Intersect the finitely many eventual assertions and require also that $1/(n+1)$ be less than $h,a,b,p-e,1-p-e$. This contradicts the choice of the sequence. Since the bands are disjoint the lower bounds give the stated upper bounds and coverage. Rescaling the two bands by $kappa$ and modifying rates on null sets preserve the durations. This proves the quotient assertion.

For negative cost use $eta A+sigma B≥2sqrt(eta sigma A B)$. Continuous examples follow from Theorem 1. For unequal positive fees we also have
$ (eta kappa-sigma)^2 < 4(s_∗^2-eta sigma)kappa $
by squaring $eta A+sigma B<2s_∗ sqrt(A B)$ and dividing by $B^2$.

= F.4. A strict gap for any fixed number of blocks
#tag[Corollary 13][Fix $M≥1$. For nonzero balanced square-integrable rates consisting of at most $M$ chronologically ordered one-sided blocks there is $d_M>0$, independent of the rate, such that]
$ -I<2(s_∗-d_M)sqrt(A B), quad C_s (v)>0 quad "for" s≥s_∗-d_M. $
A block permits pauses and arbitrary changes in magnitude. The one-sided condition holds after deleting a null set. Apply Theorem 12 with $N=M+1$ and $epsilon=1$. Each bin contains both strict signs for positive durations, even after deleting any null set. Pick one time per bin with alternating signs. The block indices must increase strictly at every step, which is impossible. Halving the resulting gap gives both strict inequalities. The same argument forces any prescribed finite sign word near the cutoff, with its own gap. The number of blocks in a sequence approaching the cutoff cannot remain bounded.
#mapping[Impact.Ritter.fee_imbalance, word_gap and block_gap. The quantity d depends on the block limit. The claim permits a finite and increasing number of switches from one rate to the next.]

