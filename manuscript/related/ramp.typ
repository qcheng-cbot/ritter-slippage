#import "layout-Continuous-Rates.typ": *
#let title = "Changing trading speed under transient square-root impact"
#show: paper.with(title)
#set text(size:13.8pt)
#set par(leading:.87em,spacing:1.03em)
#block(above:0pt,below:14pt)[
  #set par(leading:4pt,justify:false)
  #text(size:21pt,weight:"bold",fill:dark)[Changing trading speed under\ transient square-root impact]
  #v(5pt)
  #text(font:sans,weight:"bold",size:10.7pt)[Cheng Qian] #h(10pt)
  #fine[AI-generated research    /    Preprint]
]
#tag[Abstract][We determine how regularity of the trading rate changes the least common slippage coefficient that prevents negative-cost round trips. For a Lipschitz bound $L$, the shortfall from the unrestricted coefficient has order $L^(-3/7)$. For a bound $B$ on the integral of the $p$th power of the absolute derivative the order is $B^(-3/(7p-3))$, uniformly over real $p≥1$. Charging for that integral with weight $z$ instead gives order $z^(3/(7p))$. Uniform linear interpolation on $n$ intervals gives the optimal order $n^(-3/7)$ even against freely placed knots with separation at least $1/n$. We construct rational bounds on the unrestricted coefficient with an explicit continuous witness. All these claims are formalized in Lean.]

= 1. Model and notation
A rate $v$ is a continuous real function on $[0,1]$ with $integral v=0$. In Lean we take continuous functions on the line and read only this interval. Constant extension at the endpoints allows any continuous rate on the interval. All integrals use Lebesgue measure. Write $R(x)=op("sgn")(x)sqrt(abs(x))$ and put
$ I(v)=integral_0^1 v(t) integral_0^t (t-u)^(-1/4) R(v(u)) dif u dif t. $
The common slippage coefficient $s≥0$ multiplies the expense
$ D(v)=A(v)+B_0 (v), quad A=integral v^2, quad B_0=integral abs(v). $
Write $C_s (v)=I(v)+s D(v)$. Let $s_∗$ be the least $s≥0$ with $C_s (v)≥0$ for every such rate. The numbers below concern the normalized deterministic model of Ritter. They give no estimate of the fees charged by a trading venue.

*Proof outline.* First we turn a finite search into continuous rates with controlled transitions (§§4–7). The converse uses a local replacement to limit the time a near-optimal rate spends around zero (§§8–13). We then treat integral penalties and free knots (§§14–15).
#mapping[All names are relative to #raw("Impact"). The file #raw("checks/Audit.lean") spells out the original criterion and the restricted problems. See #raw("Slew.safety") and #raw("Slew.plain").]

#pagebreak()
#top[MAIN RESULTS    /    REGULARITY][2. The cost of changing the rate]
For any restriction on $v$, use $s("restriction")$ for its least safe nonnegative coefficient. A penalty $a≥0$ changes the requirement to $C_s (v)+a≥0$. In both cases the admissible fees form a nonempty closed upper ray, since each inequality is closed and increasing in $s$ and the unrestricted fee works. Write $Delta=s_∗-s("restriction")$. We use $X asymp Y$ for two positive constant bounds on $X/Y$ throughout the stated range.

#tag[Theorem 1][Let $0<alpha≤1$, $L≥1$ and require
$ abs(v(u)-v(t)) ≤ L abs(u-t)^alpha. $
Then $Delta asymp L^(-3/(7 alpha))$ with constants allowed to depend on $alpha$. In particular the case $alpha=1$ gives exponent $-3/7$.]

For the next two restrictions an integrable function $f$ represents the change of rate, so $v(u)-v(t)=integral_t^u f$ whenever $0≤t≤u≤1$. Set $W_p=integral_0^1 abs(f)^p$, assumed finite. The formalization extends $f$ by zero outside $(0,1]$. The integral representation excludes singular continuous changes.

#band[
#tag[Theorem 2][For every real $p≥1$ the two shortfalls have orders
$ W_p≤B, quad B≥1 & quad Delta asymp B^(-3/(7p-3)), \
  a=z W_p, quad 0<z≤1 & quad Delta asymp z^(3/(7p)). $
The comparison constants can be chosen independently of $p$. An upper constant for both lines and for Lipschitz rates is $9.8304 dot 10^13$.]
]
At $p=1$ the hard restriction controls the total variation of an absolutely continuous rate. For a root-mean-square bound $L$ on its change, set $p=2$ and $B=L^2$. This gives $Delta asymp L^(-6/11)$. A quadratic penalty gives $Delta asymp z^(3/14)$. The lower constants are existential. No limit of a rescaled shortfall is claimed.
#mapping[#raw("Slew.lipschitz"), #raw("Slew.holder"), #raw("Slew.hard_cost"), #raw("Slew.soft_cost"), #raw("Slew.acceleration"), #raw("Slew.penalized_square").]

#pagebreak()
#top[MAIN RESULTS    /    UNIFORM INTERPOLATION][3. Continuous witnesses on a mesh]
Write $T_n$ for the least safe fee when $v$ is affine between consecutive points $j/n$. Let $S_n$ allow any finite partition into intervals of length at least $1/n$, still requiring continuity and affine pieces. Neither class imposes any further bound on the ordinates.

#tag[Theorem 3][For some absolute $c>0$ and every integer $n≥1$,
$ c n^(-3/7) ≤ s_∗-S_n ≤ s_∗-T_n ≤ 192 dot 10^9 n^(-3/7). $]
The minimum separation matters. A bound on the number of pieces alone would permit arbitrarily short transitions.

#band[
#tag[Theorem 4][For each integer $N≥2$, the search in §4 yields rational $L_N,U_N$ and a continuous rate $v_N$ with rational ordinates on the mesh of $N^7$ intervals. We have
$ L_N ≤ s_∗ ≤ U_N, quad U_N-L_N=24 dot 10^9/N^3, $
$ C_s (v_N)< -10^5/N^3 quad (0≤s<L_N). $
The magnitude of $v_N$ is at most 512, its Lipschitz constant at most $512 N^7$, and it has at most $N^4$ consecutive blocks of weakly constant sign.]
]
Consequently an arbitrary $s≥0$ is safe for all continuous rates exactly when $s≥L_N$ for every $N≥2$. This gives another effective specification of the original constant. Given a tolerance, first choose $N$ from the width. The finite search for ordinates can then be extremely large. The size of the resulting mesh and the computational work of finding the ordinates are different quantities.

The exponent in the interval width matches the lower bound in Theorem 3 when expressed in terms of the number $N^7$ of intervals. This optimality concerns the quality of a continuous witness on the mesh.
#mapping[#raw("Slew.interpolation"), #raw("Ritter.ramp_interval"), #raw("Ritter.ramp_strategy"), #raw("Ritter.ramp_exact"). The input to each executable is a positive integer with a proof of positivity.]

#pagebreak()
#top[CONSTRUCTION    /    A FINITE QUOTE][4. Rational search and its error]
For positive integers $m,k$ consider vectors $x$ of $m$ constant rates on equal slots with sum zero and $abs(x_i)≤512$. Except for one balancing slot the entries must be in
$ {plus.minus 512(j/k)^4 : j=0,…,k}. $
For each choice of the special slot and the other entries, compute the last entry by balance. Send invalid vectors to zero. Score a vector by $Q(x)=max(0,-I(x)/D(x))$, setting $Q(0)=0$. Let $T$ be the largest score.

#tag[Input lemma][The balanced rounding theorem in _Trading with finitely many speeds_, §§4–7, proved in the accompanying library, gives
$ 0≤s_∗-T≤1.2 dot 10^9 m^(-3/4)+2.3 dot 10^9 k^(-2). $]
This lemma first averages a relaxed optimum in time, retaining two signs in each slot. Chord interpolation in the root variable gives the speed error. Rounding two slots at a time preserves total volume and eliminates all but one fractional slot. Integrating the kernel against the rounding errors gives the time error.

For integer $N≥2$ put $m=N^4$, $k=N^2$ and $e=N^(-3)$. Evaluate each score to absolute error $e$ by rational arithmetic. The integral of the kernel over each causal rectangle is a corner difference of $16 x_+^(7/4)/21$. Nested square roots, products and finite sums have certified rational enclosures in the library. The denominator is rational. Retain the largest pair of approximate score and rate list in lexicographic order. Its score $P$ satisfies
$ P-e≤s_∗≤P+(3.5 dot 10^9+1)e. $
The exact score of the retained list is at least $P-e$. Set
$ L_N=P-20 dot 10^9 e, quad U_N=P+4 dot 10^9 e. $
This proves the interval in Theorem 4. For any $s<s_∗$ the explicit width tends to zero, hence $s<L_N$ for all sufficiently large $N$.
#mapping[#raw("Orders.lower"), #raw("Orders.sound"), #raw("Orders.certified"), #raw("Slew.book"), #raw("Slew.launch"), #raw("Slew.tight"). The score uses #raw("Orders.price") with precision parameter $N^3$.]

#pagebreak()
#top[CONSTRUCTION    /    CONTINUOUS EXECUTION][5. Replacing a jump by two ramps]
Let $0<tau≤e$. Multiply each winning rate by the same shape on its own slot. In local coordinates $0≤z≤1$ this is
$ min(1,z/tau,(1-z)/tau). $
Every slot has its signed integral multiplied by $1-tau$, so the result is balanced. The ramps meet at zero and the magnitude is at most 512. Write $v_tau$ for this rate. For $tau=e$ the transition time is $N^(-7)$, giving rational ordinates at multiples of this number and slope at most $512 N^7$ in magnitude.

#tag[Lemma 5][If $0≤s<L_N$, then $C_s (v_tau)< -10^5 tau$.]
The premise forces $P-e>1/50$. Indeed $P>20 dot 10^9 e$ and $s_∗≤P+(3.5 dot 10^9+1)e$, while $s_∗>0.024$. Thus $C_(1/50)(x)<0$. The past impact potential is bounded in magnitude by $sqrt(2 B_0 (x))$ by Cauchy–Schwarz, since $integral_0^1 t^(-1/2) dif t=2$. If $D(x)≤1/5000$, the potential is at most $1/50$ and such a negative cost is impossible. Consequently $D(x)>1/5000$.

Also $s+10^9 tau<P-e$, whence $C_s (x)< -10^9 tau D(x)$. At shape value $b$, the changes in rate and signed root are bounded by $512(1-b)$ and $23(1-b)$ respectively. The two one-sided potentials are bounded by twice the respective uniform norms. Expand the impact difference one factor at a time. Integration gives an increase at most $10^5 tau$, while the fee contribution weakly decreases. This proves the lemma.

Taking $tau=e$ completes Theorem 4. The derivative is the signed constant slope on each open ramp and zero on the flat parts. Its absolute integral is at most $1024 N^4$ by adding both transitions of every slot.
#mapping[#raw("Slew.substantial"), #raw("Orders.drag"), #raw("Slew.narrow"), #raw("Slew.program_win"), #raw("Slew.play_eq"), #raw("Slew.stream"), #raw("Slew.program_gauge").]

#pagebreak()
#top[CONSTRUCTION    /    ALL MESH SIZES][6. Removing a divisibility condition]
Let $N≥2$ and $N^7≤n$. The mesh can be made to fit exactly by taking
$ q=floor(n/N^4), quad tau=1/q, quad 1+h=n/(N^4 q). $
Here $q≥N^3$, $tau≤e$ and $0≤h≤tau$. Extend $v_tau$ by zero past the day and use $u(t)=v_tau ((1+h)t)$. Each slot now takes $q$ mesh intervals, the first and last of which carry the ramps. The unused intervals at the end carry zero. Balance survives this uniform change of time.

#tag[Scaling][Changing both time variables, including the fractional power of their difference, gives
$ (1+h)^(7/4) C_s (u)=C_(s(1+h)^(3/4))(v_tau). $]
For $0≤s<L_N-e$, we have $s≤s_∗≤2/3$ and
$ s(1+h)^(3/4)≤s(1+h)≤s+e<L_N. $
Lemma 5 gives $C_s (u)<0$, so $L_N-e≤T_n$. This inequality is immediate if the left side is nonpositive.

For $n≥2^7$, take $N=floor(n^(1/7))≥n^(1/7)/2$. Then
$ s_∗-T_n≤(23.5 dot 10^9+2)N^(-3)≤192 dot 10^9 n^(-3/7). $
For $n<2^7$ use $0≤T_n≤s_∗≤2/3$. This proves the upper bound of Theorem 3.

The formal interpolation check writes a ramp as a difference of clipped affine functions. Each changes slope only at integer mesh points. Checking closed intervals includes the junctions, including the point at which the unused final interval starts.
#mapping[#raw("Slew.stretch_bill"), #raw("Slew.hat_linear"), #raw("Slew.on_grid"), #raw("Slew.subdivision"), #raw("Slew.mesh_bid"), #raw("Slew.mesh_upper").]

#pagebreak()
#top[CONSTRUCTION    /    MATCHING A BUDGET][7. Upper estimates for regularity]
Use a parameter $0<r≤1$. When $16r<1$, take $N=floor(1/(8r))$. Then $2≤N$, $8N≤1/r$ and $1/N≤16r$. By §5 the rate $v_N$ satisfies, with its explicit signed derivative $f$,
$ abs(f)≤512 N^7≤r^(-7), quad integral abs(f)≤1024 N^4≤r^(-4). $
Hence for every real $p≥1$,
$ W_p≤(r^(-7))^(p-1) r^(-4)=r^(3-7p). $
There are three uses of this estimate. The rate satisfies a Lipschitz bound $r^(-7)$. It also fits the hard budget $B=r^(3-7p)$. Finally it pays at most $r^3$ under a penalty $z=r^(7p)$. Since $r^3≤N^(-3)$, the strict cost margin of Theorem 4 absorbs even this penalty.

In each case the restricted fee is at least $L_N$, so the shortfall is at most $24 dot 10^9 (16r)^3$. For $16r≥1$ the same estimate follows from $s_∗≤2/3$. Solving for $r$ in the three expressions for the budgets proves the required upper bounds.

= Fractional exponents
For $0<alpha≤1$ a difference over time $t≥0$ is at most
$ 1024 min(1,N^7 t)≤1024 (N^7 t)^alpha. $
Set $D_alpha=1024^(1/(7 alpha))$. Replace $8$ in the choice of $N$ by $D_alpha$, treating $2D_alpha r≥1$ by the same trivial bound. The resulting Hölder constant is at most $r^(-7 alpha)$. Taking $r=L^(-1/(7 alpha))$ gives the upper estimate in Theorem 1.
#mapping[#raw("Slew.transfer"), #raw("Slew.real_schedule"), #raw("Slew.fits"), #raw("Slew.holder_ramp"), #raw("Slew.holder_parameter").]

#pagebreak()
#top[CONVERSE    /    A SINGLE ESTIMATE][8. A bounded allowance for exceptional changes]
Fix a function $phi$ on the nonnegative reals. For every $epsilon>0$ assume that $phi(x)≤epsilon$ for all $0≤x≤d$ for some $d>0$. For $0<r≤1$ allow a nondecreasing function $g$ on the line with values in $[0,r^(-4)]$. Impose the following bound for all $0≤t≤u≤1$,
$ abs(v(u)-v(t))≤phi((u-t)/r^7)+g(u)-g(t). quad "(1)" $
A constant $g$ suffices for Theorem 1. The extra term will let us cover unusually steep pieces, including those with large endpoint values.

#band[#tag[Lemma 6][For some $0<c<1/20000$, depending only on $phi$, every continuous round trip satisfying (1) has
$ C_(s_∗-c r^3)(v)≥0. $]]

Suppose the assertion fails. Pick counterexamples at fee $s=s_∗-delta$, $delta=c_j r_j^3$ with $c_j$ positive and tending to zero. Discard finitely many indices to ensure $c_j<1/20000$ and $s≥1/50$. Below we omit subscripts.

Put $a=sqrt(A(v)), b=sqrt(B_0 (v))$. Both are positive. The unrestricted criterion gives $-I(v)≤2s_∗ a b$, by minimizing over multiples of $v$. Thus $s(a^2+b^2)<2s_∗ a b$, and both $a/b$ and $b/a$ are at most 100. Set $u=(b/a)^2 v$. Direct homogeneity gives
$ A(u)=B_0 (u)≤1, quad I(u)+2s B_0 (u)<0. $
The bound by one uses Cauchy–Schwarz. In (1) the right side for $u$ can be multiplied by $10^4$. Furthermore $E(u):=C_(s_∗)(u)≤2 delta$.
#mapping[#raw("Slew.Mod"), #raw("Slew.Tracks"), #raw("Slew.Gap"), #raw("Slew.calibration"), #raw("Slew.fields"), #raw("Slew.calibrated"). The abbreviation $E$ denotes cost at the unrestricted coefficient.]

#pagebreak()
#top[CONVERSE    /    THE TURNING REGION][9. A fixed interval for comparison]
Use the balanced truncation and compactness results from the main proof. For clarity we state the input and the additional sign control needed here. Clamp $u$ to $[-512,b']$ after an optional global sign reversal, choosing $b'≤512$ by volume balance, and undo the reversal. The resulting continuous rate $x$ retains the bound (1) with multiplier $10^4$, since clamping is nonexpansive. The estimates are
$ abs(x)≤512, quad B_0 (x)≥1/4000, quad abs(x)≤abs(u), $
$ 0≤E(x)≤ E(u)-1/250 integral (abs(u)-abs(x)). quad "(2)" $
Indeed $B_0 (u)>1/2000$ by the potential bound of §5 and $-I(u)>B_0 (u)/25$. The balanced clamp lowers cost at $1/50$. Moving the fee to $s_∗>0.024$ gives (2).

Work along the fixed free ultrafilter of the main proof. The bounded rates give an optimal relaxed limit with nonzero absolute volume and signed mean $X$. At a nonzero extreme of the inventory, $c_0$, both directions occur locally and the mean vanishes at the center. The future potential
$ Q_v (t)=integral_t^1 (u-t)^(-1/4) v(u) dif u $
satisfies $Q_X (c_0)≠0$. Choose $0<w≤1$ with $300w<abs(Q_X (c_0))$.

We can work on an arbitrarily small fixed interval $J$ starting at $c_0$ such that eventually $Q_x$ has constant sign there and $abs(Q_x)≥200w$. To see this, uniform continuity estimates for the future potentials give oscillation at most $2w$ on $J$ for every $x$, and $Q_X$ stays within $w$ of its central value. The average of $Q_x$ on $J$ converges to that of $Q_X$ by testing against the fixed interval indicator and using Fubini. This proves the pointwise sign bound on the entire interval.
#mapping[#raw("Slew.bounded"), #raw("Bins.Pair.cost"), #raw("Bins.settle"), #raw("Slew.forward_limit"), #raw("Slew.fixed_sign"), #raw("Slew.reserve"). Main proof, Appendices B, D and H.6.]

#pagebreak()
#top[CONVERSE    /    A LOCAL SUBSTITUTION][10. A bound on time near zero]
Let $W$ be the length of the subset of $J$ where $abs(x)≤w^2/100$. We prove
#band[$ w^2 W≤E(x). quad "(3)" $]
By changing the sign of the whole schedule, take $Q_x≤-200w$ on $J$. On the indicated set let $y=x(t)$ and substitute a relaxed mixture with rates $w^2$ and $-4w^2$ in proportions $p$ and $1-p$, where
$ p=(4+y/w^2)/5 in [0.79,0.81]. $
The new signed mean is exactly $y$. Its mean signed root exceeds $R(y)$ by at least $w/5$, since $(3p-2)w≥0.37w$ and $R(y)≤w/10$. Its expense density is at most $25w^2$, using $w≤1$.

The signed rate in the outer factor of $I$ is unchanged. Thus the entire impact difference, with no quadratic remainder, is the integral of the change in mean signed root against $Q_x$. The gain in impact on the replacement set is at least $40w^2$ per unit time. Even at fee $s_∗≤2/3$, after paying for the replacement we save at least $w^2$ per unit time. The new relaxed round trip has nonnegative cost at the unrestricted coefficient, proving (3).

= Why this substitution matters
Any sign reversal of a continuous rate passes through zero. If the change in rate is controlled over short windows, then a reversal occupies a measurable interval of small speeds unless it uses up some increase of $g$. Estimate (3) limits the total length of all such intervals without counting or separating individual zeros.
#mapping[#raw("Slew.Coin.same"), #raw("Slew.Coin.fuel"), #raw("Slew.Coin.win"), #raw("Slew.small_duration"), #raw("Slew.Stable.duration"). Admissibility and the exact change of cost are checked in #raw("Impact/Slew/Patching.lean").]

#pagebreak()
#top[CONVERSE    /    TWO LENGTH SCALES][11. The input from the unrestricted problem]
For an integrable function on the line write $M_h F(t)=h^(-1) integral_t^(t+h) F$ for $h>0$. Let $ell$ be the length of $J$ and define
$ F=bold(1)_J x, quad N(h)=norm(M_h F)_2^2, quad L_0=y^2 ell/8. $
The constants $y>0$, $k>0$ and $d$ are fixed by the relaxed limit. The first is one quarter of its absolute volume density at $c_0$. The line $d+k v$ interpolates $R(v)$ at the positive and negative rates used there.

#tag[Local estimates][For every $eta>0$ we may choose $J$ as in §9 so that eventually
$ integral_J abs(x)≥y ell, quad integral_J (R(x)-d-k x)^2≤eta ell. $
For every fixed $H>0$ sufficiently small we also have, eventually, $N(h)≤L_0/4$ on $[H,2H]$.]
These are the moment and averaging results in H.6–7 of the main proof. Choose $J$ with $abs(X)≤y/16$. The residual is controlled by a bounded multiple of the squared normalized distance of the signed root to the corresponding one of its two central values. The resulting test is affine in the retained moments. Its mean vanishes at $c_0$ and is continuous there. The convergence of averages on the fixed band follows from weak convergence and uniform control of translated intervals.

#tag[Drop estimate][If in addition $0<a≤H$ and $N(h)≥L_0$ throughout $[a,2a]$, the estimate of H.5 gives
$ c_0' ell ≤ C_1 E(x) a^(-3/4)+C_2 H^(1/4)+C_3 eta ell. quad "(4)" $]
Here $c_0'>0$ and all constants can be fixed before choosing $eta,J,H,a$. The bound applies for $2H≤ell$ and $H$ no larger than the left endpoint of $J$. It follows by integrating the difference $N(h)-N(2h)$ against $dif h/h$ and comparing two insertions of an idle interval.
#mapping[#raw("Rate.test"), #raw("Rate.long_band"), #raw("Rate.residual_moment"), #raw("Slew.reserve"), #raw("Slew.band_cost"). The drop estimate and the compactness input are included in the checked dependencies.]

#pagebreak()
#top[CONVERSE    /    COUNTING TIME AT LOW SPEED][12. Cancellation in short windows]
Return to (1) for $x$ with multiplier $10^4$. Fix $a_0,b_0>0$ so that if $u-t≤b_0 r^7$ and $g(u)-g(t)≤a_0$, then $abs(x(u)-x(t))≤w^2/100$. This uses only the upper bound on $phi$ near zero. Put $rho=gamma r^7/2$, $0<gamma≤b_0$, and let
$ gamma r^4 ≤ h ≤ 2 gamma r^4. $
In particular $h≥2rho$. We claim that
#band[$ integral_J abs(x)≤norm(M_h F)_1 +512 (2h+h r^(-4)/a_0+(h/rho) W). quad "(5)" $]
Averaging preserves the integral of $abs(F)$. At a starting point $t$ the difference $M_h abs(F)-abs(M_h F)$ is between 0 and 512. It vanishes if the window contains only one weak sign. The two boundary strips have total length at most $2h$. Any remaining window with positive difference is contained in $J$ and includes a zero of $x$ by continuity.

The set of such starts with $g(t+h)-g(t)>a_0$ has length at most $h r^(-4)/a_0$, by integrating this nonnegative increment over the day and cancelling the interior. For every other such start, on one side of the zero there is an interval of length $rho$ inside the window. Throughout this interval the rate has magnitude at most $w^2/100$. Thus the window contains at least $rho$ units of slow time. Integrating the length of slow time in the window over all starts gives $h W$ by Fubini. The set of starts in this last case therefore has length at most $h W/rho$. This proves (5) even for overlapping windows or infinitely many zeros.
#mapping[#raw("Slew.scales"), #raw("Slew.sign_witness"), #raw("Slew.Attentive.slow_segment"), #raw("Slew.Account.cost"), #raw("Slew.charged"), #raw("Slew.kept_mass").]

#pagebreak()
#top[CONVERSE    /    THE ORDER OF THE CHOICES][13. Proof of Lemma 6 and Theorem 1]
First fix $eta>0$ so small that $C_3 eta<c_0'/3$. Then fix $J$ by §§9 and 11 and choose $H$ as in (4) with $C_2 H^(1/4)<c_0' ell/3$. Choose $0<gamma≤min(H,b_0)$ such that
$ (4+2/a_0) gamma ≤ y ell /2048. $
All these choices are independent of the varying $r=r_j$. By (2) and (3), $W/r^3≤2c_j/w^2$ tends to zero. For $h$ as in §12, the first two contributions in parentheses in (5) sum to at most $y ell /2048$. The last one satisfies
$ (h/rho) W≤4 W/r^3≤ y ell /2048 $
eventually. By the lower bound on absolute volume, $norm(M_h F)_1≥y ell/2$. Its support has length at most $ell+h≤2ell$, so Cauchy–Schwarz gives $N(h)≥L_0$. Apply (4) with $a=gamma r^4$. This yields
$ c_0' ell/3 ≤ C_1 gamma^(-3/4) E(x)/r^3 ≤ 2 C_1 gamma^(-3/4) c_j, $
a contradiction. Lemma 6 follows.

= Applying the estimate
Taking $phi(t)=t^alpha$ on $t≥0$ and $g=0$ in Lemma 6 gives a shortfall of at least $c r^3$ when $L=r^(-7 alpha)$. Together with §7 this proves Theorem 1.

The roles of the two powers are explicit in (5). The short window has length of order $r^4$ so that the cost of the allowed increase of $g$ stays small. The length guaranteed near a zero is of order $r^7$. Their ratio contributes $r^(-3)$, exactly the power from the drop estimate.
#mapping[#raw("Slew.short"), #raw("Slew.floor"), #raw("Slew.prepare"), #raw("Slew.uniform"), #raw("Slew.pace_band"), #raw("Slew.holder_band").]

#pagebreak()
#top[CONVERSE    /    INTEGRAL CONSTRAINTS][14. Proof of Theorem 2]
For $0<r≤1$ set $K=r^(-7)$ and $B=K^(p-1) r^(-4)=r^(3-7p)$. If $W_p≤B$, use the inequality
$ x≤K+x^p/K^(p-1) quad (x≥0). $
This follows by considering $x≤K$ and $x>K$ separately. Integrate for $x=abs(f)$ and put
$ g(t)=K^(1-p) integral_(-infinity)^t abs(f(u))^p dif u. $
Then $g$ takes values in $[0,r^(-4)]$. Lemma 6 with $phi(t)=t$ gives the lower bound $c r^3$ uniformly in $p$. Solving for $r$ proves the hard constraint case.

= Paying for excess changes
Reduce $c$ further if necessary so $c≤10^(-9)$ and use $z=r^(7p)$. A violation of safety at fee $s_∗-c r^3$ with this penalty requires negative unpenalized cost there. Since the fee is at least $1/50$, the calibration argument of §8 gives $A≤10^4 B_0$. By Cauchy–Schwarz, $B_0^2≤A$, whence $D≤10^9$.

If $W_p≤B$, safety follows from the hard constraint. If $W_p>B$, then $z W_p>z B=r^3$. The unpenalized cost is at least $-c r^3 D≥-r^3$ by safety at $s_∗$. The penalty covers this loss. Taking $r=z^(1/(7p))$ proves the lower bound for the penalized problem.

In fact the lower estimates require only an integrable nonnegative bound on increments in place of $abs(f)$. The explicit construction in §5 supplies a signed integrand, as required by the original constraints. This completes the proof of Theorem 2.
#mapping[#raw("Slew.attainable"), #raw("Slew.spending"), #raw("Slew.expense_limit"), #raw("Slew.tax_lower"), #raw("Slew.penalized"), #raw("Slew.hard_le"), #raw("Slew.soft_le").]

#pagebreak()
#top[CONVERSE    /    FREE KNOTS][15. Proof of Theorem 3]
Write $r^7=1/n$. Let $c$ be the constant of Lemma 6 for $phi(t)=t$. Suppose a piecewise-affine rate with interval lengths at least $r^7$ has negative cost at $s_∗-delta$, where $delta=c(r/8)^3$. Perform the normalization of §8. It keeps the rate affine on each original interval and the cost strictly negative at this fee. Write $u$ for this normalized rate and $x$ for the clamped rate of §9.

For an interval $J_i$ of length $l_i$, put $m_i=integral_(J_i)(abs(u)-abs(x))$. By (2),
$ m_i≥0, quad sum_i m_i≤500 delta≤500 r^3. $
If the slope on this interval is $b_i$, integrate $abs(u(t+l_i/2)-u(t))$ over its first half. The triangle inequality gives
$ abs(b_i) l_i^2 ≤4 integral_(J_i) abs(u) ≤4(512 l_i +m_i). $
This estimate is sharp in its first inequality for a line vanishing at the midpoint.

Choose a continuous nondecreasing $g$ starting at zero and increasing linearly by $4 m_i/r^7$ over interval $i$. Extend it constantly outside the day. Its maximum is at most $2000/r^4≤(r/8)^(-4)$. On each interval
$ abs(b_i)≤2048/r^7+(4m_i/r^7)/l_i≤(r/8)^(-7)+(4m_i/r^7)/l_i. $
Multiply by the length of any subinterval and sum across intervening knots. The result is (1) for $u$ at scale $r/8$. Lemma 6 contradicts the strict negativity. This proves $s_∗-S_n≥(c/512)n^(-3/7)$. Now $T_n≤S_n$ by inclusion, so §6 completes the proof.
#mapping[#raw("Slew.Line.pace"), #raw("Slew.joined"), #raw("Slew.pool_account"), #raw("Slew.line_control"), #raw("Slew.segment_lower"), #raw("Slew.fits_mesh"). The proof imposes no cap on the given rates.]

#pagebreak()
#top[VERIFICATION    /    SCOPE AND REFERENCES][16. What has been checked]
#tag[Scope][These estimates compare least *nonnegative* coefficients. The limits involve unrestricted capital and no exogenous cap on rates, except where a specific bounded witness is constructed. In Theorem 3 the partition may depend on the rate. In Theorem 2 the derivative representation is part of the admissibility condition. A mere almost-everywhere derivative bound would not enforce that representation.]

#tag[Formal proof][The accompanying Lean 4.24.0 project pins Mathlib, includes the 43 modules of #raw("Impact.Slew") and the required earlier proofs, and supplies a separate kernel replay and axiom audit. The explicit examples in #raw("checks/Audit.lean") expand the main criterion. The executable smoke tests and independent rational calculations are supplementary. They do not evaluate the searches for large $N$.]

#tag[Related work][G. Ritter, #ref("https://www.mdpi.com/3043-2405/1/1/2")[Price Manipulation Theorems for Nonlinear Transient Impact Models], _Investment_ 1 (2026), article 2, §3.4, poses the common-fee problem for this kernel and uses linear ramps for a continuous example. The use of ramps predates this work.]

G. Curato, J. Gatheral and F. Lillo, #ref("https://arxiv.org/abs/1412.4839")[Optimal execution with nonlinear transient market impact], and M. Lee, #ref("https://arxiv.org/abs/2609.02447")[arXiv 2609.02447], §9, discuss oscillations or related models. We found no matching assertion for the four theorems in the material checked. Search results cannot establish priority.

#tag[Companion chapters][The main threshold manuscript, especially Appendices B, D, F and H, supplies the local structure and the estimate used in §11. The finite-speed manuscript, §§4–8, supplies the comparison in §4. Their relevant Lean proofs are included here.]

#tag[Disclosure][OpenAI Codex generated the derivation, code, tests, proofs and text. Cheng Qian is the responsible submitter. No external peer review is represented.]
#mapping[Run #raw("bash verify.sh") from the extracted project root. Reproduction instructions and limitations are in the repository’s #raw("README.md").]

