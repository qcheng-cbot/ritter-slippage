#import "layout.typ": *
#set par(justify:true,leading:0.63em)
#top[APPENDIX    /    THE COST OF LIMITING SWITCHES][H. A sharp exponent for ordinary trading]

Fix an integer $M≥1$. On a full-measure subset of $(0,1)$, give each time a label from $1,…,M$, nondecreasing in time. Two rates with the same label must have nonnegative product. We say a rate has at most $M$ blocks if it admits such labels. This allows pauses, unused labels and arbitrary changes of magnitude. Write $s_M$ for the infimum of the *nonnegative* fees safe for all continuous round trips with this restriction. In particular $s_1=0$.

#tag[Theorem 15][The sequence $s_M$ is nondecreasing. The fee $s_M$ itself is safe, and every $0≤s<s_M$ gives a continuous negative-cost example with at most $M$ blocks. The restricted threshold is unchanged if all balanced $L^2$ rates are allowed. For positive unequal fees the restricted safety test is $eta sigma≥s_M^2$. There is a single $c>0$ such that for every $M≥1$,]
#band[$ c M^(-3/4) ≤ s_∗-s_M ≤ 11 M^(-3/4). $]

In fact one may choose $c$ such that, for *every* nonzero balanced $L^2$ rate with at most $M$ blocks,
$ -I/(2 sqrt(A B)) ≤ s_∗-c M^(-3/4). $
A rate strictly above this score must display any prescribed word of $M$ strict signs at increasing interior times, even after removing an arbitrary null set.

= What is sharp
The exponent describes the order of the gap. We do not evaluate $c$ or claim a limit for the gap times $M^(3/4)$. The duration and speed constraints of Theorem 12 are stronger local information. Its tolerance still has no numerical formula.

The upper bound follows by playing only one pulse pair per cell. The lower bound is more delicate. Near a turning point of an optimal inventory, the moving average of a good ordinary rate is small on a fixed range of scales. With only $M$ blocks its size is substantial on scales of order $1/M$. We bound the cost of that drop by inserting short pauses at two different times and integrating a comparison over all intervening scales.
#mapping[Impact.Ritter.block_fee_exact, finite_block_fee, block_profit, block_product, block_basic, block_mesh, block_rate and forced_words. All subsequent references in this appendix to Rate modules refer to Impact.Rate.]

#pagebreak()
#top[APPENDIX    /    THE COST OF LIMITING SWITCHES][H.1. Restricted fees and the easy direction]
For any of the classes under consideration, the safe nonnegative fees form a closed nonempty upper ray. Indeed each trip gives a closed linear inequality, and $s_∗$ works. Allowing more blocks preserves every old label assignment. The single-block balance constraint forces zero almost everywhere. The dilation in §2 preserves the labels and gives the product test once the two definitions agree.

= Approximating without adding a block
Use a measurable representative. For a bounded rate $v$, record the supremum $z_j$ of the times carrying label $j$ on the full-measure set, ignoring empty labels. Average the zero extension on centered windows of length $r>0$. Multiply the result by
$ product_j min(1,max(0,abs(t-z_j)/r-1)). $
This is continuous. At a time with positive multiplier the window misses the recorded boundaries. All its labeled points have the same label as the center when the center belongs to the set. Indeed two different labels would place the supremum of the earlier one between the two points. Thus the result retains one weak sign per label. It tends almost everywhere to $v$ by differentiation and is bounded by the old cap.

To balance any approximation $u$, replace it by
$ u-(integral u slash integral abs(u)) abs(u), $
using zero for the ratio when the denominator vanishes. The ratio lies in $[-1,1]$, so both continuity and the sign constraints survive. It tends to zero when approximating a nonzero balanced rate. First approximate an unbounded rate by truncations with this correction, then use the bounded construction. Costs converge at each step by domination. In the first step the corrected rates are bounded by $2abs(v)$ and the two-variable majorant is integrable by Appendix B. The zero case is immediate. This proves equality of the two cutoffs.

= One pair of pulses per cell
If $2n≤M$, on the uniform grid of $n≥1$ cells play the pulses of §4 without subdivision. Safety at $s_M$, then the projection bound and passage to zero taper, give $J+(s_M+F(2/n))D≥0$ for every balanced table. Compressing any continuous rate therefore gives
$ s_∗-s_M≤2 F(2/n). $
Take $n=floor(M/2)$ for $M≥2$. Then $M≤3n$ and $8/3 dot 6^(3/4)<11$. For $M=1$ use $s_∗≤2/3$.
#mapping[Rate.Restricted, Playback, Upper, Stable, Neutral, Gate, Direction, Truncate, Equivalent and Consequence.]

#pagebreak()
#top[APPENDIX    /    THE COST OF LIMITING SWITCHES][H.2. A one-sided form controlled by squares]
We retain the zero extensions and notation of B.5. Write
$ cal(B)(f,g)=integral f K g, quad E(f)=2cal(B)(f,f), quad
  gamma=2(2^(1/4)-1). $
Inputs here are bounded measurable functions supported on the unit interval. The next estimate retains the order of the two times. For $k>0$ and $w=g-k f$,
#band[$ (gamma k/2)^2 E(f) ≤ gamma^2 k cal(B)(f,g)+E(w). $]

*Proof.* In B.5 the windows used in the two factors were identical. Here place them next to each other, with $f$ on the right. For $d=t-u$ the length of the set of origins $x$ for which $t in (x+r,x+2r]$ and $u in (x,x+r]$ is
$ (r-abs(d-r))_+ . $
It vanishes for $d≤0$. For $d>0$ it is $2(r-d/2)_+-2(r-d)_+$. Consequently
$ integral_0^infinity r^(-9/4) (r-abs(d-r))_+ dif r
 = 16/5 gamma G(d). $
This follows from the single-tent integral of B.5 and $G(d/2)=2^(1/4)G(d)$. Using absolute inputs first gives an integrable majorant for the mixed term. Hence
$ integral_0^infinity r^(-9/4) integral_RR U_r f(x+r) U_r w(x) dif x dif r
  = 16/5 gamma cal(B)(f,w). $

Integrate the square of $a U_r f(x+r)+U_r w(x)$ against the same measure. B.5 treats both diagonal terms, with a translation in the first one. We obtain for each real $a$
$ 0≤a^2 E(f)+2a gamma cal(B)(f,w)+E(w). $
Set $a=gamma k/2$ and use $cal(B)(f,w)=cal(B)(f,g)-k E(f)/2$. Rearrangement proves the estimate. $square$

The significance of the sign in the estimate is that an *upper* bound on a possibly signed causal interaction will force a bound on the symmetric energy. The conversion costs the energy of the error in a linear approximation to $g$. We next make sure that this error need only be paid once across all scales.
#mapping[Rate.Corners, Ordered and Sector. The ordered overlap represents the causal kernel on the whole line, including its vanishing half-line.]

#pagebreak()
#top[APPENDIX    /    THE COST OF LIMITING SWITCHES][H.3. An estimate uniform in the band of scales]
Let $delta_h w(t)=w(t+h)-w(t)$ and $0<a≤b$. In applications the supports of $w$ and its differences for these shifts lie in the unit interval. For an absolute finite constant $cal(T)$,
#band[$ integral_a^b h^(-7/4) E(delta_h w) dif h ≤ 2 cal(T) norm(w)_2^2. $]

*Proof.* Put $S(x)=G(x)+G(-x)$ and $Q(x)=F(x)-F(-x)$. Thus $Q$ is an absolutely continuous primitive of $S$ on bounded intervals. For $y>0$ define
$ H(y)=(2 Q(y)-Q(y+1)-Q(y-1))/y, quad D_h (x)=1/h H(abs(x)/h). $
Values at zero may be set to zero. We have
$ abs(H(y)) ≤ 5y^(-1/4) quad (0<y≤1/2), quad
  abs(H(y)) ≤ 2 dot 2^(1/4)y^(-5/4) quad (y≥2). $
For the first bound use oddness and bound $Q(1+y)-Q(1-y)$ by $2y G(1/2)$. For the second bound use $G(y/2)$ on $[y-1,y+1]$. On the remaining compact interval use continuity. Thus $cal(T)=integral_RR abs(H(abs(x))) dif x<infinity$ and $norm(D_h)_1=cal(T)$.

Expanding the energy and translating the integration variables leaves the factor $w(t)w(u)$ multiplied, for $x=t-u$, by
$ 2 S(x)-S(x+h)-S(x-h). $
For $x>0$ substitute $z=x/h$. For $j in {-1,0,1}$ the integral of $h^(-7/4) S(x+j h)$ from $a$ to $b$ equals
$ (Q(x/a+j)-Q(x/b+j))/x . $
This remains valid across $h=x$ because the singularity is integrable. Hence the weighted integral of the displayed kernel is $D_a (x)-D_b (x)$ for $x≠0$, by evenness. Fubini is legitimate on the finite band. The weight is bounded there, each shifted singularity integrates in $h$ to a bounded difference of primitive values and the unshifted one is integrable on the square.

The diagonal is null. For each of the two remaining kernels use $2 abs(w(t) w(u)) ≤ w(t)^2+w(u)^2$ and integrate in the other variable. This gives the claim. $square$
#mapping[Rate.Inversion, Bump, Kernel, Slide, Form, Schur, Band and Square. Taking absolute values before integrating in h would lose the cancellation.]

#pagebreak()
#top[APPENDIX    /    THE COST OF LIMITING SWITCHES][H.4. Comparing two inserted pauses]
Take a balanced measurable $v$ with $abs(v)≤512$. Set $e=C_(s_∗)(v)≥0$. Fix a cell $J=(l,u]$ with $0<h≤l<u≤1$, and abbreviate
$ f=bold(1)_J v, quad g=bold(1)_J (r(v)-d), quad C_d=800000+3000 abs(d). $
We claim that, for every real $d$,
#band[$ cal(B)(delta_h f,delta_h g) ≤ 4 e+C_d h. $]

*Proof.* For $q=l$ or $u$, insert a gap of length $h$ just after $q$ and compress the extended day into one. With $z=(1+h)t$ this gives
$ v_q (t)=bold(1)_(z≤q) v(z)+bold(1)_(z-h>q) v(z-h). $
The two pieces never overlap. The same formula transforms the signed root, and each integrated local charge and the signed volume are divided by $1+h$. Both new rates are balanced.

Multiply the new cost by $(1+h)^(7/4)$. In the impact this removes the compression. Only pairs crossing the cut have changed lag. For $t>q$,
$ integral_0^q (G(t-y)-G(t-y+h)) dif y ≤ h G(t-q), $
as seen by canceling the two overlapping translates or by the primitive $F$. Integrating this nonnegative difference gives at most $4h/3$. The multiplier on slippage is now $(1+h)^(3/4)≤1+h$. Using $abs(r(v))≤23$, $A+B≤262656$ and $s_∗≤2/3$ gives
$ (1+h)^(7/4) C_(s_∗)(v_q) ≤ e+200000 h. $

Mix the two plans with equal time shares as in B.1. Its fourfold cost is twice the sum of their costs less $cal(B)(v_u-v_l,r(v_u)-r(v_l))$. The mixed cost is nonnegative by relaxed safety, including compression of coincident signs. The two differences are $delta_h f(z-h)$ and $delta_h (bold(1)_J r(v))(z-h)$. Both translated differences before compression are supported in $[0,1]$. Undoing the time change now gives the result at $d=0$.

The extra term involves $d delta_h bold(1)_J$, of absolute integral at most $2abs(d) h$. Use $abs(delta_h f)≤1024$ and the kernel column bound $4/3$. The charge is at most $3000 abs(d)h$, as claimed. $square$
#mapping[Rate.Stretch, Insert, Delay, Cross, Midpoint, TwoCuts, Ends and Offset. The new strategies need only be feasible for the unrestricted problem.]

#pagebreak()
#top[APPENDIX    /    THE COST OF LIMITING SWITCHES][H.5. The drop in the moving averages]
Continue with $v,f,g$ from H.4 and let $0<a≤b≤l$. Write
$ N(h)=norm(M_h f)_2^2. $
Suppose for some $L>0$ that $N≥L$ on $[a,2a]$ and $N≤L/4$ on $[b,2b]$. For any $k>0$ we will prove
#band[$ (gamma k/2)^2 L ≤ 13 ( gamma^2 k (16 e a^(-3/4) + 4 C_d b^(1/4))
+2cal(T) norm(g-k f)_2^2 ). $]

*Proof.* The average at length $2h$ is the mean of two adjacent averages at length $h$. The parallelogram identity, followed by B.5, gives
$ 4 (N(h)-N(2h)) &= norm(M_h delta_h f)_2^2 \
  &≤ 13 h^(-3/4) E(delta_h f) quad (a≤h≤b). $
Integrate with measure $dif h/h$. In the difference the interior lengths cancel exactly,
$ integral_a^b (N(h)-N(2h))/h dif h
 =integral_a^(2a) N(h)/h dif h - integral_b^(2b) N(h)/h dif h . $
The first term on the right is at least $L/2$ and the second at most $L/4$. It follows that
$ L ≤ 13 integral_a^b h^(-7/4) E(delta_h f) dif h. $

Multiply by $(gamma k/2)^2$ and use the estimate in H.2 on $delta_h f,delta_h g$. The energy term for $delta_h (g-k f)$ is controlled by H.3. For the other term insert H.4 and use
$ integral_a^b h^(-7/4) (4 e + C_d h) dif h
 ≤ 16 e a^(-3/4) + 4 C_d b^(1/4). $
All integrals used here are finite by H.3, B.5 and compactness of the band away from zero. This proves the estimate. $square$

Two aspects will matter. The factor on $e$ only involves the *small* length $a$. The other terms are small when $b$ is small and the signed root on the cell is approximated well by an affine function of the rate. We will fix both of these latter choices before letting the number of blocks vary.
#mapping[Rate.Haar, Cancel, Budget and Test. Direct bounds on the end bands avoid any need for precise logarithmic constants.]

#pagebreak()
#top[APPENDIX    /    THE COST OF LIMITING SWITCHES][H.6. A cell around the turning point]
Suppose the asserted quotient bound fails for every $c in (0,1/20000)$. Choose $c_n$ in this range tending to zero, violating rates and corresponding counts $M_n≥1$. As in F.1 normalize to $A=B$ and apply balanced clipping to obtain rates $v_n$ bounded by $512$ with at most $M_n$ blocks. Clipping retains the weak signs. We have
$ 0 ≤ e_n=C_(s_∗)(v_n) ≤ 2 c_n M_n^(-3/4). $
As in F.1 the absolute volume stays at least $1/4000$. The four moments have a common limit along a free ultrafilter, yielding a nonzero relaxed optimizer. Below, “eventually” is understood along that filter.

Choose an interior nonzero global inventory extremum $t_0$. As in F.2 the buying fraction $p$ and the two positive root levels have continuous versions near $t_0$ with no idling and with net rate $X(t_0)=0$. Denote the root levels at this point by $alpha,beta$. Set
$ k=(alpha+beta)/(alpha^2+beta^2), quad d=alpha-k alpha^2=-beta+k beta^2. $
The line $d+k x$ agrees with $r(x)$ at $alpha^2$ and $-beta^2$. Let $y>0$ be one quarter of the absolute volume density there.

#tag[Claim][For each $rho>0$ there is a fixed cell $J=(l,u]$ in this neighborhood, of length $ell>0$ and with $l>0$, such that $abs(X)≤y/16$ on the cell, and eventually]
$ integral_J abs(v_n)≥y ell, quad integral_J (r(v_n)-d-k v_n)^2 ≤ rho ell. $

*Proof.* For $x≥0$ put $R(x)=(1-sqrt(x)/alpha)^2$ and for $x<0$ put $R(x)=(1-sqrt(-x)/beta)^2$. This test is affine in the four retained moments. At $x≥0$ the squared error is
$ alpha^2 (1-k(sqrt(x)+alpha))^2 R(x), $
and at $x≤0$ use $beta$ and $-x$. Choose a common finite factor $W>0$ on $[-512,512]$. The limiting average of $W R$ is continuous locally and vanishes at $t_0$. Shrink the cell so this average is at most $rho/2$, the absolute volume density at least $2y$ and the signed rate at most $y/16$ in magnitude. Moment convergence gives both estimates. $square$
#mapping[Rate.Chord, Moments and Local. The summand at speed zero equals one in R. This is essential for detecting unnecessary idling.]

#pagebreak()
#top[APPENDIX    /    THE COST OF LIMITING SWITCHES][H.7. Two ranges of scales finish the proof]
Write $f_n=bold(1)_J v_n$, $N_n (h)=norm(M_h f_n)_2^2$ and $L=y^2 ell/8$. First take any fixed $0<b≤l$ with $2b≤ell$. Eventually
$ N_n (h)≤L/4 quad (b≤h≤2b). $
Indeed the primitives of $bold(1)_J (v_n-X)$ converge uniformly to zero. They converge pointwise by testing against interval indicators, are uniformly Lipschitz, and a finite net gives uniformity. Eventually their absolute values are at most $y b/32$. Thus the averages have magnitude at most $y/16+y/16=y/8$ and support of length at most $2ell$.

For the other range, averaging $abs(f_n)$ preserves its integral. Cancellation inside a window of length $h$ is possible only when it crosses a label boundary. As in H.1 the origins of such windows are covered by at most $M_n$ intervals of length $h$. Therefore
$ integral_RR abs(M_h f_n) ≥ y ell -512 M_n h . $
For any $0<r_0≤b$ with $2048r_0≤y ell$ take $a_n=r_0/M_n$. For $a_n≤h≤2a_n$ this gives at least $y ell/2$. Cauchy–Schwarz on a support of length at most $2ell$ gives $N_n (h)≥L$.

= The order of the choices
Set $P_0=(gamma k/2)^2 y^2/8>0$. Choose $rho$ so that $26 cal(T) rho<P_0/3$, then $J$ as in H.6. Choose $b$ so small that $52 gamma^2 k C_d b^(1/4)<P_0 ell/3$ and then fix $r_0$ as above. H.5 forces
$ 208 gamma^2 k r_0^(-3/4) e_n M_n^(3/4) ≥ P_0 ell/3 $
eventually. This contradicts H.6. The quotient bound follows by undoing the normalization. Since $c<s_∗$, the arithmetic–geometric mean inequality gives the lower bound on $s_∗-s_M$.

Finally, suppose a specified word of length $M$ cannot be read on a full-measure set. Label a time by the longest prefix readable strictly before it. These nondecreasing labels lie in $0,…,M-1$. Except possibly at the last point of each label, the next required sign cannot occur, since it would advance the label. Removing those finitely many points gives at most $M$ blocks. The quotient bound now proves the sign-word assertion and Theorem 15. $square$
#mapping[Rate.Mass, Cuts, Loss, Separation, Primitive, Long, Scaling, Floor, Uniform, Lower, Words and Alphabet. No bound on the growth or monotonicity of M is needed.]
