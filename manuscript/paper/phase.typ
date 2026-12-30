#import "layout.typ": *
#set par(justify:true,leading:0.66em)
#top[APPENDIX    /    INTERIOR STRUCTURE][D. A whole interval of asymmetric time sharing]
Use the bounded measurable schedules of §11. Assume $B>0$ and $I+s(A+B)=0$, where $s=s_∗$. Write $S(t)=integral_0^t X$, $Y=K Z+L$, $Q=K^∗ X$ and $H_t (z)=Y(t) z abs(z)+Q(t)z+s(z^4+z^2)$, with $L$ as in B.2.

#tag[Theorem 8][The mean rate $X$ and the mean signed root $Z$ have continuous representatives throughout $(0,1)$. The primitives of both fields are continuously differentiable there. Wherever $Q≠0$ in this open interval, the buying time share has a locally Hölder continuous representative of exponent $1/16$.]

#tag[Theorem 9][Let $c$ be a strictly positive global maximum point of the inventory, meaning $S(c)>0$ and $S(t)≤S(c)$ for every $t in [0,1]$. Some open interval about $c$ has the following properties up to a null set. Both buy and sell shares exceed a fixed positive number, and they add to one. Write $p$ for the buying share and $v_+,v_-$ for the positive magnitudes of the two trading speeds. Then]
#band[$ p>1/2+sqrt(3)/4 > 0.933, quad v_- >(7+4sqrt(3))v_+>13.928 v_+ . $]

At a strictly negative global minimum the roles of buying and selling exchange. At least one of the two types of extremum exists by B.7. This strengthens the positive-measure assertion of Theorem 6. The length of the interval and the positive lower bound on the minority share may depend on the optimizer and the extremum.

The speed on a side describes trading during its allocated fraction of time. The majority of the time can go to the slower side even though at the extremum the two volume flows agree. No pointwise value of a measurable control can be recovered from the cost at a single prescribed time. The statements at the center below use continuous representatives.
#mapping[Impact.Phase.Results, Interior, Representative and Bias. Ritter.turning_profile states both orientations with the exact constants. Ritter.continuous_means identifies the two derivatives. The audit expands both extremum conditions.]

#pagebreak()
#top[APPENDIX    /    INTERIOR STRUCTURE][D.1. Keeping track of the active levels]
Fix $0<c<1$ with $Q(c)≠0$. Write $J_r=(c-r,c+r)$. Choose $R>0$ with $J_(2R)$ a positive distance from the endpoints and with $abs(Q)$ bounded away from zero there. Almost everywhere in this window, B.2 gives full allocation. Write $p(t)$ for the buying share, a measurable function in $[0,1]$. Use any measurable extension of $p$ to the line with the same range.

Put $omega(x)=abs(x)^(3/4)$. The sharper part of the kernel estimate in B.4 gives
$ abs(Y(t)-Y(u))+abs(Q(t)-Q(u))≤C omega(t-u). $
All constants in this appendix can depend on the optimizer and the fixed windows. Write the active positive root as $a$ and the active negative root as $-b$. On their respective active sets, both magnitudes lie between $ell>0$ and $M$, and the same-sign estimate of B.2 gives the modulus $C omega$. For either function $f$ on its own good active set $E$, extend by
$ tilde(f)(t)=sup ( {ell} union { f(u)-C omega(u-t) : u in E } ). $
Subadditivity of $omega$ gives the same modulus on the line. The extension agrees on $E$, stays in $[ell,M]$ and works also when $E$ is empty. Denote the extensions by $a,b$. Almost everywhere in $J_(2R)$ we have
$ X=p(a^2+b^2)-b^2, quad Z=p(a+b)-b. $

= Opposite active signs at two times
Write $delta f=f(t+h)-f(t)$, $w=t+h$ and $h>0$. If $delta p>0$, the sell level $-b(t)$ is active at $t$ and the buy level $a(w)$ at $w$. Compare these two levels at each of the two prices and add the inequalities. This gives
$ (a(w)^2+b(t)^2)delta Y + (a(w)+b(t))delta Q ≤ 0. $
For $delta p<0$ compare $a(t),-b(w)$ and reverse the inequality. Replacing $a(w)$ or $b(w)$ in the coefficients by its value at $t$ costs $O(omega(h)^2)$. With $alpha=a^2+b^2$, $beta=a+b$ this proves
$ delta p (delta Y/beta+delta Q/alpha) ≤ C h^(3/2) abs(delta p). $
The bound holds for almost every pair along each fixed shift. Inactive extensions have made no claim to minimize the price.
#mapping[Impact.Phase.Holder, Extension, Patch and Cross. The denominators are evaluated at the earlier time. Nonzero backward influence excludes the zero action.]

#pagebreak()
#top[APPENDIX    /    INTERIOR STRUCTURE][D.2. A second difference across the singularity]
Set $Delta_h^2 G(x)=G(x+h)-2G(x)+G(x-h)$ and $D_h (x)=abs(G(x+h)-G(x))+abs(G(x)-G(x-h))$. For every real $x$,
#band[$ abs(Delta_h^2 G(x)) omega(x) ≤ 2 omega(h) D_h (x). $]
For $x≤-h$ all kernel terms vanish. For $abs(x)≤h$ use the triangle inequality. For $x>h$ monotonicity gives $D_h (x)=G(x-h)-G(x+h)$. Both increments of $F$ over the two adjacent intervals lie between $h G(x+h)$ and $h G(x-h)$. Hence $abs(Delta_h^2 F(x))≤h D_h (x)$. Since $x G(x)=3 F(x)/4$,
$ x Delta_h^2 G(x) = 3/4 Delta_h^2 F(x)+h D_h (x). $
Multiply the resulting inequality by $x^(-1/4)≤h^(-1/4)$ to get the claim.

= The gain from subtracting a constant
Let $w-h,w+h$ be at least $d>0$ away from 0 and 1. For either $P=K$ or $P=K^∗$, take bounded measurable $W$ with
$ abs(A)≤C, quad abs(W(u)-A)≤C omega(u-w) quad "almost everywhere". $
We have $abs(Delta_h^2 (P W)(w)) ≤ C' h^(3/2)$ for $0<h≤1$. Indeed, integrate the boxed inequality with $x=u-w$ or $w-u$. By B.4, $integral D_h (x) dif u ≤ 6 omega(h)$, so the contribution of $W-A$ is at most $12 C h^(3/2)$. The constant contributes $A$ times the centered difference of $F(w)$ or $F(1-w)$. For $x-h≥d$,
$ G(x-h)-G(x+h) ≤ (2h G(d))/d, $
because $x G(x)$ increases on the positive ray. Thus this contribution is bounded by $2C h^2 G(d)/d$. This argument gives a bound uniform in $w$ on each fixed interior window.
#mapping[Impact.Phase.Kernel, Bend and Response. Values of G at the singular lag and at shifts of it are included explicitly. The primitive bound is applied only to the constant part.]

#pagebreak()
#top[APPENDIX    /    INTERIOR STRUCTURE][D.3. The error on doubling a step]
For $0<r≤R$, let $psi$ be the cutoff of B.3 and $g=psi p$. Use $T=K+K^∗$. Define
$ B_h (t)=psi(t) delta_h (T g)(t)-psi(t)^2 (delta_h Y(t)/beta(t)+delta_h Q(t)/alpha(t)). $
This function vanishes where $psi=0$ and is uniformly bounded for small $h$. For $0<h≤min(1,r/8)$ and $t in J_r$ we claim
#band[$ abs(B_(2h)(t)-2 B_h (t)) + abs(B_(2h)(t)-2 B_h (t+h)) ≤ C h^(3/2). $]
Treat the past and future terms separately. Each has the form
$ cal(J)_h (t)=psi(t)delta_h (P g)(t)-k(t)delta_h (P v)(t), $
where $(P,v,k)=(K,Z,psi^2/beta)$ or $(K^∗,X,psi^2/alpha)$. Both coefficients $psi,k$ have modulus $C omega$. Freeze them at $w=t+h$. The frozen field under $P$ is
$ W(u)=psi(w) g(u)-k(w)v(u). $
In the first case take $A=k(w)b(w)$. In the second use $A=k(w)b(w)^2$. To see D.2 applies, write $v=gamma p-j$ on the cutoff region, with $(gamma,j)=(beta,b)$ or $(alpha,b^2)$. Then
$ gamma(w)(W(u)-A) = psi(w) [ psi(u)(gamma(w) p(u)-v(u)-j(w))
  + (psi(u)-psi(w))(v(u)+j(w)) ]. $
The term with $psi(u)$ is controlled by differences of $gamma,j$ wherever the cutoff is nonzero. The other uses boundedness and the cutoff modulus. Division by $gamma(w)$ is harmless. Thus $abs(W(u)-A)≤C omega(u-w)$ almost everywhere, including outside the region of representation.

Freezing changes the differences in the boxed expression by $O(omega(h)^2)$, a product of an increment of a coefficient and an increment of a potential. With frozen coefficients the two expressions become $plus.minus Delta_h^2 (P W)(w)$. Apply D.2 and add the bounds.
#mapping[Impact.Phase.Coefficients, Local, Response, Remainder and Control. The coefficient multiplying each potential is frozen at the middle of the two steps.]

#pagebreak()
#top[APPENDIX    /    INTERIOR STRUCTURE][D.4. Cancellation under translation]
Use $N_r (h)=integral_(J_r) abs(delta_h p)$ and $L(h)=integral_RR delta_h p(t) B_h (t) dif t$. Suppose $N_r (h)≤A h^lambda$ for small $h$, with $0≤lambda<1/2$. Shifting the origin of one integral gives
$ L(2h)-4 L(h) = & integral_RR delta_h p(t) [B_(2h)(t)-2B_h (t)] dif t \
  &+ integral_RR delta_h p(t+h) [B_(2h)(t)-2B_h (t+h)] dif t. $
Whenever either bracket can be nonzero, both $t$ and $t+h$ are in $J_r$. Consequently the absolute difference is bounded by $2 C h^(3/2) N_r (h)$. Put $nu=3/2+lambda<2$. We obtain $L(h)≤C_1 h^nu$. In detail, take $d$ small enough for all bounds. On $d/2<h≤d$ a finite constant follows from boundedness. For $h≤d/2$ use $4 L(h)≤ L(2h)+2 C A h^nu$ and induct down over dyadic scales, with $C_1≥2 C A/(4-2^nu)$ also covering the initial band.

= Absorbing the cutoff error
For $f=delta_h g$, $b_0=psi delta_h p$ and $e=f-b_0$, the functions vanish off the unit interval. By B.5, $E(b_0)≥0$. Symmetry and expansion give
$ E(f)=2 integral b_0 T f + E(e)- E(b_0). $
Here $abs(e)≤4h/r$, so $E(e)≤8/3 (4h/r)^2$. Since $T f=delta_h (T g)$ on the line with zero-extended input, D.1 and the definition of $B_h$ give
$ integral b_0 T f ≤ C h^(3/2) N_r (h) + L(h). $
Together these show $E(delta_h g)=O(h^nu)$. Apply the estimate of B.5 with exponent $nu-1$ to conclude
#band[$ norm(delta_h g)_2^2 = O(h^(3/4+lambda)). $]
This reasoning allows fractional $p$. It also explains the need to handle $e$ through quadratic positivity, since the target exponent will be strictly greater than $7/4$.
#mapping[Impact.Phase.Doubling, Iterate, Quadratic and Power. The recurrence needs only an upper bound for the signed integral. All translations here act on the line.]

#pagebreak()
#top[APPENDIX    /    INTERIOR STRUCTURE][D.5. From translation bounds to continuity]
Begin on $J_R$ with $lambda=0$, which holds by boundedness of $p$. The two cutoff values are one for $t in J_(R/8)$ and $0<h≤R/8$. Cauchy–Schwarz and D.4 yield
$ N_(R/8)(h) ≤ norm(delta_h g)_2 = O(h^(3/8)). $
Repeat on that smaller window with $lambda=3/8$ and the corresponding new $g$. We now have
#band[$ norm(delta_h g)_2^2 ≤ C h^(9/8), quad 0<h≤d. $]
For $0<h≤r≤d$ the absolute value of the average of $delta_h g$ over any interval of length $r$ is at most $sqrt(C) h^(9/16)/sqrt(r)≤sqrt(C) r^(1/16)$. Denote the centered average of $g$ by $M_r (x)$. The difference between $M_r (x)$ and the average of its left half is half the average of $delta_(r/2) g$ on that half. Moving the left half by $r/4$ gives the central half. It follows that
$ abs(M_r (x)-M_(r/2)(x)) ≤ 2 sqrt(C) r^(1/16). $
At each Lebesgue point, dyadic summation bounds $abs(g(x)-M_r (x))$ by $2sqrt(C)r^(1/16)/(1-2^(-1/16))$. For two such points $x<y$ take $r=y-x≤d$. The difference between $M_r (x)$ and $M_r (y)$ obeys the same power bound by averaging $delta_r g$. This proves a Hölder estimate for $g$ on the set of Lebesgue points in a window of diameter at most $d$. Shrink inside the region where $psi=1$. The extension formula of D.1 with exponent $1/16$ and floor zero gives a continuous representative of $p$ there. We use $p$ for this representative when evaluating at a specified time.

It follows from the two formulas in D.1 that $X,Z$ also have continuous representatives near every interior point with $Q≠0$. We have proved no optimality of the exponent $1/16$.
#mapping[Impact.Phase.Modulus, Average, Representative and Zero. The first cutoff uses radius R and the second radius R/8. Only the second application needs a power of the squared translation norm above one.]

#pagebreak()
#top[APPENDIX    /    INTERIOR STRUCTURE][D.6. Zeros of the backward field]
At an interior time $c$ with $Q(c)=0$, the price $H_c$ has a unique global minimizer $z_0$. Indeed, in the variable $x=j(z)=z abs(z)$ the price is
$ Y(c)x + s(x^2+abs(x)). $
It is strictly convex in $x$, and $j$ is a bijection. A minimizer in the bounded range exists by the compact minimum argument of Appendix C. The formal proof also obtains uniqueness directly from the terminal price estimate and the minimum value identity.

Fix a tolerance. All possible active levels at nearby good times lie within this tolerance of $z_0$. To see this, take the closed interval containing both signed levels given by the speed cap. At each level $z$ in this compact interval, either the required closeness already holds strictly, or $H_c (z)>H_c (z_0)$. These open alternatives persist on a neighborhood in time and level. A finite subcover gives a common time window. An active idle level also minimizes the price and satisfies the same comparison.

= Patching the representatives
The mean fields $X,Z$ therefore have essential limits $j(z_0),z_0$ at such a point. Here an essential limit $a$ means that for every $epsilon>0$ the field lies within $epsilon$ of $a$ almost everywhere in some neighborhood. D.5 gives essential limits at all other interior points.

For either field $v$, the derivative of $integral_0^t v$ at each interior time equals this limit by averaging. These derivatives are continuous. Indeed, fix a tolerance at $t$, then choose $u$ inside its good neighborhood. The two neighborhoods intersect on an open set of positive length. Comparing at a point good for both bounds the difference between the two limits by twice the tolerance. At Lebesgue points each limit agrees with $v$ itself. This proves Theorem 8. $square$

The preceding argument concerns the mean fields at zeros of $Q$. The share is used only where the price excludes zero activity. An allocation at zero speed can have no effect on either mean field.
#mapping[Impact.Phase.Isolated, Essential and Interior. The derivative assertion uses the fundamental theorem of calculus with a limit almost everywhere at the point.]

#pagebreak()
#top[APPENDIX    /    INTERIOR STRUCTURE][D.7. The size of the imbalance]
At a positive global peak $c$, B.7 gives $Q(c)≤-S(c)<0$. Use D.1 and D.5 near $c$. The net rate at the center is zero by Theorem 8. Equivalently, a nonzero continuous value would force one strict direction nearby. Hence
$ p(c)a(c)^2=(1-p(c))b(c)^2, quad 0<p(c)<1. $
By continuity, both shares are bounded away from zero on a smaller open interval. There both $a,-b$ are active almost everywhere. By continuity of $H_t (a(t))$ and $H_t (-b(t))$, each is at most $H_t (z)$ for any fixed $z$ throughout that interval. Both levels are therefore minimizing at the center as well.

= Exact relations at any two-sided tie
Suppress the time argument. Stationarity gives
$ 4s a^3+2(s+Y)a+Q=0, quad 4s b^3+2(s-Y)b-Q=0. $
At any minimizing level $z$, the price is $z Q/2-s z^4$. Equate the two prices and divide by $a+b>0$. Multiply the two stationarity equations by $b,a$ respectively, add and substitute the first identity below. With $U=a^2+b^2$ the result is
#band[$ Q=2s(a-b)U, quad (U-4a b) U = 2a b. $]
In particular $U>4a b$. At the positive peak $Q<0$, so $a<b$ and $b/a>2+sqrt(3)$. The slower buy speed is $v_+=a^2$, the faster sell speed is $v_-=b^2$. The share at the center obeys
$ p(c) = b^2/(a^2+b^2) > (7+4sqrt(3))/(8+4sqrt(3)) = 1/2+sqrt(3)/4 . $
Both strict inequalities persist on an open interval by continuity. At a negative global trough, $Q(c)>0$, and reversing the signs gives precisely the opposite orientation. This proves Theorem 9. $square$

= A local example
Take $a^2=8/17$, $b=4a$, $Y/s=375/17$, $Q/(s a)=-48$. For $u≥0$ the gaps from $H_t (a)$, scaled by $17/(s a^2)$, factor as
$ 8 (u-1)^2 (u^2+2u+52) quad "at" a u, quad (u-4)^2 (8u^2+64u+26) quad "at" -a u. $
This tie gives a speed ratio of 16 and requires a share of $16/17$ for zero mean rate. The whole-day bound in Appendix E rules out this local tie on an optimizer.
#mapping[Impact.Phase.Arc, Tie, Bias and Results. The polynomial factorization checks in checks/phase.py concern the local price comparison only.]
