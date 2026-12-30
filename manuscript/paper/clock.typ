#import "layout.typ": *
#set par(justify:true,leading:0.66em)
#top[APPENDIX    /    TIME VARIATION][C. A conserved quantity and the terminal rate]
Take any bounded time-sharing optimizer with $B>0$ and $I+s(A+B)=0$, where $s=s_∗$. Theorem 3 guarantees its existence, and §12 gives $A=B$. Here $X$ is its signed rate, $Z$ the signed root averaged over time shares, and $a$ its local mean squared rate. Use $Y=K Z+L$, $Q=K^∗ X$, $j(z)=z abs(z)$ and $H_t$ as in B.2. Put
$ R(c) = integral_(0<u<c<t<1) X(t) Z(u) (t-u)^(-5/4) dif u dif t. $

#tag[Theorem 7][Every multiplier $L$ giving the support condition of B.2 satisfies the following identity at *every* $c in [0,1]$, including both endpoints.]
#band[$ 4 min_(z in RR) H_c (z) - R(c) = 3 I. $]
In particular $abs(Y(1))=s(1+sqrt(6 B))$. There are $r≠0$, $delta>0$ and a continuous $z$ on $[1-delta,1]$ such that $z(1)=r$, $2 r^4=3 B$ and $r z(t)>0$ there. Almost everywhere on this interval the schedule allocates the entire time to a single side, $Z=z$ and $X=j(z)$. As $t ↑ 1$,
$ j(z(t)) = j(r) - r/(3s) (1-t)^(3/4) + O(1-t), $
#band[$ lim_(t ↑ 1) (abs(r)-abs(z(t)))/(1-t)^(3/4) = 1/(6s). $]

The coefficient in the last limit is shared by all the optimizers and lies strictly between $6.7096$ and $6.7766$. The power $3/4$ leaves an unbounded difference quotient with respect to time. The statement refers to a continuous representative, since changing one isolated time cannot change a cost.

The coefficient provides a test of the terminal behavior of a proposed optimizer. Its appearance here does not give an independent numerical value for $s$ without identifying an optimizer. Neither the final direction nor the terminal speed is assumed in the proof.
#mapping[Impact.Clock.Results, Cusp and Impact.lean. Clock.conservation gives the identity with an attained minimum. Clock.terminal gives the expansion with an explicit linear error bound on a possibly short interval. Ritter.terminal_profile and Ritter.cusp_interval record existence and the coefficient bounds.]

#pagebreak()
#top[APPENDIX    /    TIME VARIATION][C.1. Changing the length of two trading periods]
Choose a cut $c in [0,1]$. Define $p(t)=bold(1)_(t≤c)-c$, and for $u<t$ put
$ q_c (t,u) = (min(t,c)-min(u,c))/(t-u). $
Thus $q_c-c$ is the average of $p$ between the two trades. For $abs(e)<1/2$, move time $t$ to
$ T(t) = t + e (min(t,c)-c t), quad d(t) = 1+e p(t). $
The function $T$ is increasing, fixes both endpoints, and has derivative $d$ away from $c$. At $T(t)$ keep the time fractions at $t$ and divide each root level by $sqrt(d(t))$. Each signed rate is divided by $d(t)$. Consequently both one-sided volumes are unchanged, so balance persists exactly. The perturbed schedule is measurable and bounded, with a possibly larger cap.

= Differentiating cost
Write $U(t,u)=X(t)Z(u)G(t-u)$. Change variables in the cost. The squared-rate fee uses $integral a(t)/d(t) dif t$, and the absolute-volume fee is unchanged. The impact becomes
$ integral_(u<t) U(t,u) sqrt(d(u)) (1+e(q_c (t,u)-c))^(-1/4) dif u dif t. $
Indeed the Jacobian at $t$ cancels the change of signed rate there, and that at $u$ leaves the square-root factor. The derivative in $e$ of the extra factor is uniformly bounded, as $abs(p),abs(q_c-c)≤1$ and all bases lie between $1/2$ and $2$. The original kernel is integrable. The derivative therefore passes under both integrals.

The cost has its minimum at zero by §11. Vanishing of its derivative gives
$ 4 integral p(t) h(t) dif t = integral_(u<t) (q_c (t,u)-c) U(t,u) dif u dif t, $
where $h=Z Q/2-s a$. Since $integral h=I/2-s A=I$, putting $J(c)=integral_(u<t) q_c U$ yields
#band[$ 4 integral_0^c h(t) dif t = J(c)+3c I. $]
This perturbation makes no differentiability assumption on the trading rates.
#mapping[Impact.Clock.Split, Change, Retiming, Factors, Transport, Stationary and Balance. The single join is removed from both domains before applying the change of variables. All estimates apply to arbitrary measurable allocations.]

#pagebreak()
#top[APPENDIX    /    TIME VARIATION][C.2. Differentiating the position of the cut]
For every winning root $z$, the cubic equation of B.2 gives
$ H_t (z) = z Q(t)/2 -s z^4. $
Weight this identity by the shares, including idle time if present. It gives $h(t)=min H_t$ almost everywhere. This minimum has a continuous representative. Indeed the two fields are continuous and the minimum restricted to the compact interval of allowed roots is continuous. By the support condition this restricted value is no larger than $H_t (z)$ almost everywhere for each fixed real $z$. Continuity extends the comparison to every time for that $z$. Thus the restricted minimum also equals the unrestricted one everywhere.

= A bound near the singular diagonal
We justify $J'(c)=R(c)$ even at $c=0$ and $1$. Use the same formula for $J$ for cuts just outside the interval. At $u<t$, away from the null lines $c=t,u$, the derivative of $q_c$ is $bold(1)_(u<c<t)/(t-u)$. For a nonzero increment $b$ let
$ x=t-u, quad y=abs(u-c), quad w=abs(q_(c+b)-q_c). $
We have $w≤1$ and $w x≤abs(b)$. A nonzero change requires $y≤x+abs(b)$ since the two intervals of variation have to overlap. Hence $w y≤2 abs(b)$. Multiplying the estimates and taking square roots gives
$ w/abs(b) G(x) ≤ 2 x^(-3/4) y^(-1/2). $
The right side is integrable. Integrating in $t$ first gives at most $8 abs(u-c)^(-1/2)$. The bounded rate factors cause no difficulty. This also proves absolute convergence of $R$ at every cut, not just at almost every cut.

Dominated convergence now gives the claimed derivative. Differentiate the boxed equality in C.1 using the continuous representative of $h$. At the endpoints use derivatives taken from inside the interval. This proves the identity in Theorem 7. In particular both endpoint minimum values are $3I/4$, strictly negative. The integral $R$ has an empty domain at either endpoint.
#mapping[Impact.Clock.Cuts, Envelope, Flux, Price and Law. The majorant controls the full moving difference quotient. A bound on the formal derivative at a single cut would not justify differentiating the integral.]

#pagebreak()
#top[APPENDIX    /    TIME VARIATION][C.3. Identifying the terminal side]
At $t=1$, $Q(1)=0$. Let $r$ minimize $H_1$. Its value is $-s r^4=3 I/4=-3s B/2$, so $2r^4=3 B>0$. The cubic yields
$ Y(1) = -op("sgn")(r) s(1+2r^2). $
For every $z$, direct expansion now gives
$ H_1 (z)-H_1 (r) ≥ s(j(z)-j(r))^2, quad
  abs(r) abs(z-r) ≤ 2 abs(j(z)-j(r)). $
In the first inequality the excess is zero on the same side and $2 s z^2$ on the opposite side. In particular the terminal minimizer is unique.

= Stability and selection
For any minimizer $z$ at time $t$, compare $H_t (z)$ with $H_t (r)$. By subtracting the two endpoint prices and applying the preceding inequalities we obtain
$ s abs(j(z)-j(r)) ≤ abs(Y(t)-Y(1)) + (2 abs(Q(t)))/abs(r). $
The case of zero difference is immediate. Both terms on the right are $O(sqrt(1-t))$ by the kernel estimates in B.4. Thus $abs(z-r)$ has the same bound. These estimates hold for *every* minimizing level, with the same constants. Averaging over the active choices gives, almost everywhere,
$ abs(X(t)-j(r)) + abs(Z(t)-r) ≤ C sqrt(1-t). $

Near $1$ all minimizing roots have the sign of $r$ and magnitude between $abs(r)/2$ and $2 abs(r)$. In this region the same-sign bound from B.2 gives uniqueness at each fixed time, and continuity as the time varies. Denote this unique branch by $z(t)$. By the pointwise support condition, idle time and the opposite side both have zero share almost everywhere there. Hence $Z(t)=z(t)$ and $X(t)=j(z(t))$ almost everywhere in a final interval of positive length.

This is consistent with Theorem 6. The one-sided final interval cannot contain a nonzero global inventory extremum in its interior. That theorem imposed mixing near those extrema only.
#mapping[Impact.Clock.Terminal, Near, Side and Branch. The compact interval in C.2 supplies a minimizer at every time. Uniqueness is proved only near the endpoint. The constants of the estimates need not be uniform over all optimizer caps.]

#pagebreak()
#top[APPENDIX    /    TIME VARIATION][C.4. The first nonconstant term]
Let $l=1-t$. For the backward field, the integration interval has length $l$, and C.3 gives
$ Q(t) = j(r) F(l) + O(sqrt(l) F(l)) = j(r) F(l) + O(l). $
The forward field satisfies the sharper estimate
$ Y(t)-Y(1)=O(l). $
To see this, subtract the constant input $r$ from $Z$. Its constant part contributes $r(F(t)-F(1))=O(l)$. For the remainder, use
$ abs(Z(u)-r) ≤ C sqrt(1-u) ≤ C(sqrt(abs(u-t))+sqrt(l)) $
almost everywhere. The weighted difference estimate of B.4, reflected in time, bounds the resulting integral by $10 C l$. In this application $t≥1/2$. Extending the input by $r$ outside the unit interval leaves the integral unchanged.

= Solving the cubic to first order
On the one-sided terminal interval, subtract the endpoint stationarity equation after dividing each equation by the magnitude of its own root. Equivalently,
$ 4s abs(z(t))(j(z(t))-j(r)) = -2 abs(z(t))(Y(t)-Y(1))-Q(t). $
Adding $r abs(z(t))F(l)$ to both sides leaves a right side of order $l$. Indeed the only additional error is bounded by
$ abs(r) abs(abs(z(t))-abs(r)) F(l) ≤ C' sqrt(l) F(l) = O(l). $
Division by the uniformly positive $4s abs(z(t))$ now yields the expansion because $F(l)=4l^(3/4)/3$. For the last limit in Theorem 7 use
$ abs(r)-abs(z(t)) = (j(r)-j(z(t))) r/(abs(r)(abs(r)+abs(z(t)))). $
Divide by $l^(3/4)$ and take the limit. The coefficient bounds follow from Theorem 1. $square$

The exponent has a direct interpretation. If the remaining time is divided by $16$, the leading term in the root-speed deficit is divided by $8$. The estimate contains an error term, so this ratio is an asymptotic prediction.
#mapping[Impact.Clock.Tail, Expansion and Cusp. The proof bounds each remainder before taking the limit. The independent script checks/clock.py exercises both the time perturbation and the scalar formulas. Its finite differences are diagnostic only.]
