#import "layout.typ": *
#set par(justify:true,leading:0.66em)
#top[APPENDIX    /    ATTAINMENT][B. Why arbitrary measurable switching falls short]
#tag[Theorem 5][The sharp value for ordinary rates in $L^2 (0,1)$ is the same as in Theorem 1. For every nonzero such round trip,]
$ -I(v) < 2 s_∗ sqrt(A(v) B(v)). $
In particular, at $s_∗$ only the zero class has zero cost. For positive unequal fees satisfying $eta sigma ≥ s_∗^2$, the cost of any nonzero class is strictly positive.

#tag[Theorem 6][Consider any bounded measurable schedule of §11 with $B>0$ and $I+s_∗ (A+B)=0$. Write $S(t)=integral_0^t X$. There is a strictly positive global maximum or strictly negative global minimum of $S$. At each point $c$ of either kind and for every $r>0$,]
$ abs({t in (0,1) : abs(t-c)<r, p_+(t)>0, p_-(t)>0})>0. $
Here the outer bars denote length. The conclusion concerns positive allocations in a relaxed schedule. Appendix D strengthens it to an open interval modulo a null set. The value of a measurable schedule at any one specified time is arbitrary.

= B.1. Feasible directions
Put $s=s_∗$. Use the larger set of bounded measurable triples $(X,Z,e)$ realizable by §11 data with actual fee density $a+b≤e$. Here we temporarily allow any net volume $V=integral X$. The set is convex. Indeed, mix the six moments pointwise with the prescribed weights, then use the reconstruction of §11 with $D=1$ and the larger speed cap. This retains $X,Z$ and cannot exceed the combined fee budget. Measurability follows from the explicit formulas with zero cases.

Every triple with $V=0$ has $integral X K Z + s integral e ≥0$. Fix an optimizer with actual expenses and set $Y_0=K Z$, $Q=K^∗ X$. For a competitor $U=(X',Z',e')$ write
$ D(U)=integral (Y_0 X' + Q Z' + s e'). $
For every balanced competitor, $D(U)≥D_0$, the value at the optimizer. This follows by taking the right derivative along a segment. The cost is a quadratic polynomial on that segment.
#mapping[Impact.Choice.Ledger, Blend and Variation. The derivative varies the moment triple. No derivative of the signed square root at zero is taken.]

#pagebreak()
#top[APPENDIX    /    ATTAINMENT][B.2. A scalar minimization at almost every time]
There is a real $L$ such that $D(U)+L V(U)≥D_0$ for every competitor. For $V>0$ this imposes a lower bound $(D_0-D)/V$ on $L$, and for $V<0$ it imposes an upper bound. Every lower bound is at most every upper bound by mixing the two competitors to volume zero. Both families are nonempty by constant rates of either sign. Take the supremum of the lower bounds.

Put $Y=Y_0+L$. A signed root level $z$ means a rate $j(z)=z abs(z)$. Its local price at time $t$ is
$ H_t (z)=Y(t)j(z)+Q(t)z+s(z^4+z^2). $
The schedule's local price is the weighted average of its two prices and the price zero of the idle fraction. Replace the schedule by any fixed rational level on an arbitrary measurable set. The multiplier inequality implies that almost everywhere its original local price is at most the price of that level. Intersect the full-measure sets and use continuity in $z$. Thus every level with positive allocation minimizes $H_t$ over all real $z$. This includes idle time when present.

= The same sign estimate
For any minimizer, stationarity gives
$ 2 abs(z) Y(t)+Q(t)+s(4z^3+2z)=0. $
In a region where $abs(Q)≥q_0>0$, the active level has magnitude bounded below by $m>0$ by the cubic and the bounds on $Y,z$. In particular no time is idle. If the schedule uses at most one sign there, then $Z=z$ and $X=j(z)$ almost everywhere.

For two positive minimizers $z≤w$ at times $t,u$ respectively, $H_t (z)≤0$ and stationarity imply $3s z^2+s+Y(t)≥0$. Subtract the stationarity equations. The coefficient of $w-z$ with the fields frozen at $t$ is
$ 4s(w^2+w z+z^2)+2(s+Y(t)) ≥ 6s m^2. $
The field differences are $O(sqrt(abs(u-t)))$ by the kernel translation bound in B.4. This bounds $abs(w-z)$ by the same order. For two negative levels reverse both fields and signs. On bounded levels $j$ is Lipschitz, so the estimate also applies to $X$.
#mapping[Impact.Choice.Price, Hamilton, Contact and Levels. The same full-measure set works for all comparisons of the local prices.]

#pagebreak()
#top[APPENDIX    /    ATTAINMENT][B.3. Comparing opposite signs]
Assume $0<c<1$, $Q(c)≠0$ and no mixing almost everywhere near $c$. By continuity of $Q$ take a neighborhood on which B.2 applies. On its full-measure good set the sign bit $b=bold(1)_{Z>0}$ determines the active direction. Extend $b$ by zero off the unit interval. Write $J_r=(c-r,c+r)$ and choose $R>0$ such that $J_(2R)$ is inside this neighborhood and away from the two endpoints.

For $0<r≤R$ choose a Lipschitz cutoff $0≤psi≤1$, equal to one in $J_(r/4)$ and zero outside $J_(r/2)$, with constant $4/r$. Put $g=psi b$. Define $delta_h f(t)=f(t+h)-f(t)$ and $T=K+K^∗$. We prove, for $0<h≤r/8$, almost everywhere with $psi(t)≠0$,
#band[$ delta_h b(t) delta_h (T g)(t) ≤ C_r h abs(delta_h b(t)). $]
For fixed $h$ both $t$ and $w=t+h$ are good almost everywhere on the indicated set. The inequality is immediate when the bit agrees. Otherwise write $delta=delta_h$ at $t$ and let
$ alpha=abs(X(w))+abs(X(t)), quad beta=abs(Z(w))+abs(Z(t)). $
Then $delta X=alpha delta b$, $delta Z=beta delta b$, with both coefficients bounded above and bounded away from zero. Comparing the two minimizers at the two prices in both orders gives
$ delta X delta Y + delta Z delta Q ≤ 0. $

= Removing the jump before estimating a potential
For $(v,H)=(X,alpha)$ or $(Z,beta)$ freeze the coefficients at this pair. Set
$ W(u)=psi(t) v(u)-H g(u), quad a=psi(t)(v(t)-H b(t)). $
We have $v(t)-H b(t)=v(w)-H b(w)$. Hence for either $e=t$ or $e=w$,
$ abs(W(u)-a) ≤ C_r (sqrt(abs(u-e))+sqrt(h)) $
almost everywhere. Inside $J_(2R)$ compare $v(u)$ to the level of the matching sign at $t$ or $w$ using B.2. The variation of $psi$ satisfies the same bound. Outside $J_(2R)$ boundedness and positive separation suffice.
#mapping[Impact.Moving.Freeze and Impact.Choice.Zone, Sides. Constants in this argument are uniform in the crossing pair and shift at each fixed radius.]

#pagebreak()
#top[APPENDIX    /    ATTAINMENT][B.4. A weighted estimate across a crossing]
For $0≤t≤w≤1$, $h=w-t$, split at $w$ and use the monotone decrease of $G$ on the positive half-line. Then
$ integral abs(G(u-t)-G(u-w)) dif u ≤ 2 F(h) ≤ 3 sqrt(h). $
Indeed the contribution on $(t,w]$ is $F(h)$ and the remaining mass is $F(1-w)-F(1-t)+F(h)≤F(h)$. Reflection $u mapsto 1-u$ gives the other direction. This proves the field regularity used above.

For $x>0$, monotonicity of $x G(x)$ implies
$ x(G(x)-G(x+h)) ≤ h G(x+h) ≤ h G(x). $
Write $D_h (x)=abs(G(x+h)-G(x))$ and $P(x)=x^(-3/4)$ for $x>0$, zero otherwise. For all real $x$ this gives
$ D_h (x)(sqrt(abs(x))+sqrt(h)) ≤ h P(x)+2 sqrt(h) D_h (x). $
For $x≤0$ the only nonzero case has $abs(x)≤h$. Substitute $x=u-w$ and integrate over $0≤u≤1$. The integral of $P$ is at most $4$, so the bound is $10h$. Applied to $W-a$ with $e=w$ in B.3 it proves an $O_r (h)$ bound on the change of the backward potential. The constant part contributes at most
$ abs(a) abs(F(1-w)-F(1-t)) ≤ abs(a) h G(d) $
if $w≤1-d$, $d>0$. Reflection gives the forward estimate with $e=t$ and $t≥d$.

= Recombining the directions
By linearity the two estimates say
$ abs(psi(t) delta Y - beta delta(K g)) ≤ C_r h, quad
  abs(psi(t) delta Q - alpha delta(K^∗ g)) ≤ C_r h. $
Multiply the swap inequality of B.3 by $psi(t)$. Substitution gives
$ alpha beta delta b delta(T g) ≤ (alpha+beta) C_r h abs(delta b). $
Divide by $alpha beta$ and use the two positive lower bounds. This proves the boxed inequality of B.3.
#mapping[Impact.Moving.Reflect, Weighted, Drift and Balance. The frozen field depends on the pair, but its coefficients are constant inside each integral.]


#pagebreak()
#top[APPENDIX    /    ATTAINMENT][B.5. Energy controls translations]
Extend functions by zero off the unit interval. Where needed $T$ acts on the line with kernel $abs(t-u)^(-1/4)$. For bounded measurable $f$ supported in $[0,1]$ write
$ E(f)=integral f T f, quad U_r f(x)=integral_x^(x+r) f(u) dif u, quad M_r f=U_r f/r. $
All norms in this section are on the line. The overlap of two windows produces a tent. For $a>0$,
$ integral_0^infinity (r-a)_+ r^(-9/4) dif r = 16/5 a^(-1/4), $
so by integration in the window origins, followed by lengths,
$ E(f) = 5/16 integral_0^infinity norm(U_r f)_2^2 r^(-9/4) dif r ≥ 0. $
Indeed for points $t,u$ the set of origins whose windows contain both has length $(r-abs(t-u))_+$. The diagonal is null. Using $abs(f)$ first gives a finite absolute majorant by the row bound on the unit square, justifying Fubini.

If $0<r<h$, splitting a window at length $r$ gives
$ norm(U_h f)_2^2 ≤ 2 norm(U_r f)_2^2 + 2 norm(U_(h-r) f)_2^2. $
Integrate in $r$ and bound $r^(9/4)$ by $h^(9/4)$. Since $64/5≤13$,
$ norm(M_h f)_2^2 ≤ 13 h^(-3/4) E(f). $

= Passing from averages back to the original functions
Suppose $E(delta_h g)≤C h^(1+lambda)$ for all sufficiently small positive $h$, $lambda≥0$, with $g$ supported strictly inside the interval. Set $p=(lambda+1/4)/2$. Then $norm(M_h delta_h g)_2≤sqrt(13C)h^p$. The identity
$ M_r g-M_(r/2) g = 1/2 M_(r/2) delta_(r/2) g $
implies $norm(M_r delta_h g-M_(r/2) delta_h g)_2 ≤ sqrt(13C) (r/2)^p$ by translation invariance. Sum over $r=h,h/2,…$. The norms of the averages converge to $norm(delta_h g)_2$ by centering the windows, Lebesgue differentiation and dominated convergence. Thus
$ norm(delta_h g)_2^2 ≤ 13 C h^(lambda+1/4) / (1-2^(-p))^2. $
#mapping[Impact.Moving.Weight, Tents, Energy, Split, Norm, Limit, Chain and Rate. The window argument does not require Fourier inversion.]

#pagebreak()
#top[APPENDIX    /    ATTAINMENT][B.6. The sign is locally constant almost everywhere]
Define the amount of switching at resolution $h$ by
$ N_r (h)=integral_(J_r) abs(delta_h b(t)) dif t. $
Suppose $N_r (h)≤A_0 h^lambda$ for small positive $h$, where $0≤lambda≤1$. This holds initially for $r=R$, $lambda=0$. Use the cutoff of B.3. For $h≤r/8$, both $g$ and its translate vanish outside $J_r$. We have
$ delta_h g(t)=psi(t) delta_h b(t)+b(t+h) delta_h psi(t), $
so $norm(delta_h g)_1 ≤ N_r (h)+(4/r)h$. On the unit interval,
$ integral abs(T delta_h g) ≤ 8/3 norm(delta_h g)_1 $
by the column masses, and $T delta_h g=delta_h (T g)$ by extending the input by zero. In the product with $T delta_h g$, the first term of the displayed difference is controlled by B.3. The second costs at most $(4/r)h$ times the last integral. Consequently
$ 0 ≤ E(delta_h g) ≤ C_r h N_r (h) + (4h)/r dot 8/3 (N_r (h)+4h/r) = O(h^(1+lambda)). $
For $t in J_(r/8)$ both cutoff values are one. Since $b$ is binary, $abs(delta_h b)=(delta_h b)^2$. Applying B.5 yields
#band[$ N_(r/8)(h) ≤ norm(delta_h g)_2^2 = O(h^(lambda+1/4)). $]
Five successive applications give some fixed $r>0$ with $N_r (h)=O(h^(5/4))$. The constants may increase at each of these finitely many steps.

= Why a superlinear power is decisive
Take Lebesgue points $x<y$ in $J_(r/2)$. The difference of the centered averages of $b$ over intervals of length $h$ about $y$ and $x$ equals
$ 1/h integral_(x-h/2)^(y-h/2) delta_h b(t) dif t. $
Its magnitude is at most $N_r (h)/h$, which tends to zero. Hence $b(y)=b(x)$ at every such pair. Almost everywhere on a neighborhood of $c$, either $X≥m^2$ or $X≤-m^2$, with one fixed choice of sign.
#mapping[Impact.Moving.Potential, Window, Step, Improve, Flat and Control. Impact.Choice.Turning gives the implication from local purity to a single direction.]

#pagebreak()
#top[APPENDIX    /    ATTAINMENT][B.7. Inventory forces the use of both signs]
Assume the hypotheses of Theorem 6. Then $I=-s(A+B)<0$. Balance gives $S(0)=S(1)=0$ and $S$ is continuous. At a global maximum $c$ we claim
$ Q(c)=integral G(u-c) X(u) dif u ≤ -S(c). $
The following argument also handles a measurable trading rate. For $y>0$, the part of the unit interval with $y≤G(u-c)$ is exactly $(c,e(y)]$, where
$ e(y)=min(1,c+y^(-4)). $
Integrate first in $y$ and then in $u$, or reverse the order. The absolute integral is finite since $X$ is bounded and $G$ is integrable. We obtain
$ Q(c)=integral_0^infinity [S(e(y))-S(c)] dif y. $
For $0<y≤1$ the integrand is $-S(c)$. For larger $y$ it is nonpositive. Reversing signs gives $Q(c)≥-S(c)$ at a global minimum.

If $S$ vanished identically the formula would imply $Q=0$ and $I=integral Z Q=0$. Hence there exists at least one nonzero extremum as stated. Each such point is interior and satisfies $Q(c)≠0$.

= Contradiction under local purity
If mixing had zero measure on some neighborhood of $c$, then B.2–B.6 would force a single sign and a strictly positive lower bound on $abs(X)$ almost everywhere on a smaller neighborhood. Integrating on the two sides of $c$ makes an extremum there impossible. This proves Theorem 6. $square$

An ordinary bounded measurable rate is represented at each time by one active signed root, at full weight. It has $B>0$ if nonzero as an almost-everywhere class. Theorem 6 rules out cost zero for such a rate. Section 11 already rules out negative cost. This proves strict positivity for bounded measurable ordinary rates.

Observed oscillations in numerical optimization [2, Appendix A.1] and switching constructions for related friction models [3, §9] motivate separating these notions of attainment. The claim here concerns the optimizing schedule at the sharp common fee.
#mapping[Impact.Choice.Layers, Peak, Mixing and Ordinary. Choice.necessary includes existence, the inventory turning point and the positive-measure conclusion.]

#pagebreak()
#top[APPENDIX    /    ATTAINMENT][B.8. Removing the speed bound]
For $v in L^2 (0,1)$, also $r(v) in L^2$, since $r(v)^2=abs(v)$ and the interval has length one. The kernel belongs to $L^2$ of the square. The product $v(t) r(v(u))$ is square integrable there as well. Thus the impact is absolutely integrable. Fubini, expansion of the impact difference and the Cauchy–Schwarz field bounds of §10 are valid. Values on a null set have no effect, so we can take a measurable representative.

= Balanced clipping
First take $A=B>0$, which implies $B≤1$. Orient the signs as in §10, reversing the whole rate if needed, and again take $w_r=max(-512,min(r,v))$. Its integral is continuous in $r$ on $[B/4,512]$ by dominated convergence. The tail estimates of §10 depend only on the two integrals and balance. They give $r$ in that interval with $integral w_r=0$ and $B(w_r)≥B/2$. The cost comparison can be applied at $s=s_∗>1/50$. In detail, with $w=w_r$ and $tau=integral (-512-v)_+$,
$ I(w)-I(v) ≤ 5 integral abs(w-v) = 10 tau, $
$ s (A(v)+B(v)-A(w)-B(w)) ≥ 512 s tau ≥ 10 tau. $
By B.7, $C_s (v)≥C_s (w)>0$. An arbitrarily large pointwise trading speed therefore cannot restore equality.

= General amplitudes
For a nonzero $v$ let $k=sqrt(B/A)>0$. The rate $k^2 v$ has equal quadratic and absolute fees before multiplying by the slippage coefficient. Its impact scales by $k^3$. Dividing strict positivity by $k^3$ gives
$ 0 < I(v)+2 s_∗ sqrt(A B) ≤ I(v)+eta A+sigma B $
whenever $eta,sigma>0$ and $eta sigma≥s_∗^2$. Conversely, if the product is smaller, continuous round trips already disprove safety. The continuous class also supplies negative cost for every common fee below the threshold. This proves Theorem 5. $square$

The proof distinguishes a value achieved in the time-sharing model from a supremum in the class of all ordinary finite-energy rates. It does not require a bound on the number of sign changes.
#mapping[Impact.Finite.Bilinear, Cost, Tail, Reduction, Model, Sharp and Results. Ritter.finite_exact, finite_zero, finite_unequal and finite_sup are the public interface.]

