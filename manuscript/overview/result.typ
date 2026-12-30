#import "layout.typ": *
#let title = "The slippage threshold and round-trip costs under transient square-root impact"
#show: paper.with(title)
#set text(size:13.3pt)
#set par(leading:.71em,spacing:.88em)
#block(above:0pt,below:14pt)[
  #set par(leading:4.5pt,justify:false)
  #text(size:22pt,weight:"bold",fill:dark)[The slippage threshold and round-trip costs\ under transient square-root impact]
  #v(6pt)
  #text(font:sans,weight:"bold",size:10.7pt)[Cheng Qian] #h(10pt)
  #fine[AI-generated research    /    Preprint]
]
#tag[Abstract][We consider Ritter’s question about the sharp common fee for signed square-root impact with a causal kernel of order $-1/4$. We express the answer as a series of explicitly computable nonnegative rational terms with a uniform tail bound. Two separate certificates give]
#band[$ 0.02459461718255046 < s_∗ ≤ 0.02484. $]
The series gives an exact specification. The bounds give the numerical accuracy presently certified. We use the same constant to determine the entire range of average costs at every positive trading horizon. The infimum is never attained. A sharper result keeps the ratio of the mean squared rate to the mean absolute rate fixed.

= 1. The normalized question
Write $R(x)=op("sgn")(x)sqrt(abs(x))$, with $R(0)=0$. For a continuous rate $v$ on $[0,1]$ with $integral_0^1 v(t) dif t = 0$, set
$ A = integral_0^1 v^2, quad B = integral_0^1 abs(v), quad
 I = integral_0^1 v(t) integral_0^t (t-u)^(-1/4) R(v(u)) dif u dif t. $
The question concerns the least $s$ for which $C_s (v)=I+s(A+B)$ is nonnegative on every such profile. In #ref("https://www.mdpi.com/3043-2405/1/1/2")[Ritter §3.4], the constant in Definition 5 is $Xi_(1/2)=2s_∗$. The permanent kernel gives a different problem. The same section explicitly leaves the transient value open.

= What the value determines
For a nonzero trip the total absolute volume $B$ is positive. For $s>0$ we obtain the full set of possible average costs
$ { frac(C_s (v), B) } = (s-s_∗^2/s, infinity), $
where $v$ ranges over nonzero continuous round trips. In particular the lower endpoint is open even at $s=s_∗$. This distinction is important when evaluating near-optimal trading profiles.

Sections 2–4 summarize the effective determination and its separate numerical certificates. Sections 5–7 establish the range on arbitrary trading horizons, including the criterion for unequal charges.
#v(1fr)
#fine[OpenAI Codex generated the derivations, numerical searches, Lean proofs, checks and exposition. Cheng Qian is the responsible submitter. No independent human verification or peer review is claimed. #ref("https://github.com/qcheng-cbot/ritter-slippage/tree/v1.0.0")[Sources and tests on GitHub].]

#pagebreak()
#top[THE EXACT ANSWER][2. A finite rule for every term]
Take $k=0,1,…$, $n=16^k$, $M=16 n^7$, $p=6 dot 8^k$. Divide time into $n$ equal cells $(a_i,b_i]$. Use
$ P(t)=16/21 max(0,t)^(7/4), $
$ W_(i j)=P(b_i-a_j)-P(b_i-b_j)-P(a_i-a_j)+P(a_i-b_j). $
These are the integrals of the causal kernel on the cell rectangles. In particular they include the triangles in the diagonal cells.

Enumerate all arrays of integers $C_(i,±),D_(i,±)$ between 0 and $M$. Discard any array for which $D_(i,+)+D_(i,-)>M$ somewhere. Define separately for each sign
$ c_(i,±)= C_(i,±)/(M+2), quad d_(i,±)=(D_(i,±)+1)/(M+2), $
$ p_(i,±) = c_(i,±) sum_j c_(j,∓), quad q_(i,±)=sqrt(p_(i,±) d_(i,±)). $
The total masses of the two signs agree. Set $X_i=p_(i,+)-p_(i,-)$, $Z_i=q_(i,+)-q_(i,-)$ and
$ J=sum_(i,j) W_(i j) X_i Z_j, quad A'=1/n sum_(i,±) p_(i,±)^2/d_(i,±), quad B'=1/n sum_(i,±) p_(i,±). $
Each score is $max(0,-J/(2sqrt(A' B')))$, or zero if $A' B'=0$. Indeed rescaling rates by $r^2$, $r>0$, gives table cost divided by $r^2$ equal to $r J+s(r^2 A'+B')$. The least nonnegative $s$ that keeps this quadratic nonnegative for every positive $r$ is exactly the stated score. Approximate the largest score by a rational $E_k$ to absolute error at most $1/p$. The companion paper #emph[A computable slippage threshold], §6, specifies the rational arithmetic used in Lean. Nested integer square-root bounds suffice. Other deterministic evaluations with the same error give the same limiting constant.

#band[#tag[Theorem 1][Let $l_0=0$, $l_(k+1)=max(l_k,E_k-1/p)$ and $a_k=l_(k+1)-l_k$. Then
$ s_∗=sum_(k=0)^infinity a_k, quad 0≤s_∗-sum_(i=0)^k a_i≤4/8^k. $
Every continuous round trip has nonnegative cost exactly when $s≥s_∗$.]]
#mapping[Impact.Series.estimate, partialValue, term and exact_series. Impact.Horizon.answer expands the original integral and attaches both numerical bounds. Horizon.exact_series verifies the tail.]

#pagebreak()
#top[THE EXACT ANSWER][3. Why no continuous profile escapes the rule]
We give the reduction here. Full estimates, including rounding at a vanishing speed or time share, are in §§3–6 of the companion paper.

*Projection.* Replace the rate and its signed square root by their separate cell means $X,Z$. The impact changes by at most $4/3 (2/n)^(3/4)(A+B)$. For a proof, minorize the kernel by its value at the largest lag on each strictly ordered pair of cells and by zero elsewhere. Each lost row and column integral is at most $4/3 (2/n)^(3/4)$. Apply $2abs(x y)≤x^2+y^2$ before and after averaging. The minorant contributes equally in the two calculations, and averaging contracts the squared norms.

*Compression.* On each sign in a cell of length $h$, put $x=sqrt(max(0,±v))$, $V=integral x^2$, $Q=integral x$. If $V>0$, use absolute rate $(V/Q)^2$ for fraction $Q^2/(h V)$ of the cell. Use no time if $V=0$. Cauchy–Schwarz on each sign set shows that the fractions fit. This preserves the two means and $B$. It cannot raise $A$, by integrating $x (x-z)^2(x+2z)≥0$ with $z=V/Q$.

*Recovery.* Repeat the two fractions on successively finer subcells. Taper the square root of each rate linearly to zero at each slot endpoint with a common vanishing relative width. Both volumes acquire the same factor, so balance is exact. The projection estimate proves convergence to the table cost.

*Rounding.* After normalizing each sign’s sum of cell masses to one, round its masses and fractions down in units of $1/M$. Use the integers in §2. The cross multiplication restores balance. Write $A_0,B_0,J_0$ for the table before rounding. The estimates of the companion paper, §5, give $A'≤A_0$, $B'≤B_0$ and $J-J_0≤4/n^3$. Indeed each signed mean changes by at most $2/n^3$, both means have magnitude at most one and the weights sum to $16/21$. Since $B_0=2/n$ and $A_0≥B_0^2$, we have $r^2 A_0+B_0≥4r/n^2$ for every $r>0$. Increasing the maximum score by $1/n$ absorbs the error in $r J_0$. Thus $E_k-1/p≤s_∗$ and the gap is at most
$ 2/p + 1/n + 4/3 (2/n)^(3/4) ≤ 4/8^k. $
Telescoping proves the formula. A strict comparison with any rational eventually separates. Equality can remain undecided.
#mapping[Impact.Estimate, Compression, Realization, Round, Approximate, Compute and Series. The series and the sharper decimal certificates have independent proofs.]

#pagebreak()
#top[NUMERICAL INFORMATION][4. Two certificates and their limitations]
#tag[Theorem 2][With $L=0.02459461718255046$ and $U=0.02484$ one has]
$ L<s_∗≤U, quad 0.04918923436510092 < Xi_(1/2) ≤ 0.04968. $

*Lower bound.* The companion report #emph[A certified round trip] supplies an exactly balanced table on 131,072 cells and certifies $J+L(A'+B')<0$. Interval bounds use integer fourth roots and directed rounding. A digit of each of four integer products sums an entire causal convolution. The reserve permits the construction of a specified continuous profile whose cost is below $-1.6 dot 10^(-16)$ even at $s=0.02459461718255$. This last fee is slightly below $L$.

*Upper bound.* Sections 13–19 and Appendix G of #emph[A computable slippage threshold] prove $I+U(A+B)≥0$ universally. They invert the causal integral in a regularized form. The resulting positive remainder is bounded using hat functions and fifteen rational matrix certificates. Two moments of the transformed field locate a comparison on the plane. The price inequalities cover the full plane, including the center and the unbounded region. This step requires the full certificate. Testing many profiles would only give lower bounds.

#band[The certified interval has width $0.00024538281744954$. Its midpoint is $0.02471730859127523$, with absolute error at most $0.00012269140872477$. The simpler estimate $0.0247167$ has relative error below $0.4964%$. Neither estimate is asserted safe.]

The geometric series bound concerns the sum through a given index. The search in §2 has $(M+1)^(4n)$ arrays before filtering. The alternative in Appendix A of the companion paper improves its complexity but remains expensive. These proofs provide neither a short elementary expression nor an efficient high-precision evaluation. The status of $s=0.0248$ is not decided by these certificates.

= A numerical comparison
Ritter’s enclosure was $0.02100625 < s_∗ < 0.3567$. Comparing widths, the interval above is smaller by a factor exceeding 1,368. A requested absolute interval width $1/m$ with $1≤m≤4,075$ therefore needs no enumeration. For a larger positive integer $m$, the program intersects this interval with the one obtained from the second algorithm.
#mapping[Impact.Lag.Instance.checking_reserve, Ritter.lag_edge and Sheets.upper. Horizon.bounds, xi_enclosure, midpoint, relative, digits and no_search give the combined guarantees.]

#pagebreak()
#top[GENERAL HORIZON][5. Time change and admissible coordinates]
On $[0,T]$, $T>0$, denote the same three integrals by $A_T,B_T,I_T$ with the terminal time replaced by $T$. Put
$ C= kappa I_T + eta A_T + sigma B_T, quad H=kappa T^(3/4), quad D=H s_∗, $
where $kappa>0$. Under the square-root convention in Ritter, $kappa=lambda sqrt(v_∗)$. The kernel remains $t^(-1/4)$ in the given time units. We impose balance on $[0,T]$.

For the normalized profile $w(t)=v(T t)$ and its integrals $A,B,I$, substitution gives
$ A_T=T A, quad B_T=T B, quad I_T=T^(7/4) I. $
Indeed the inner integral contributes $T^(3/4)$ and the outer one another $T$. The transformation is bijective on the restrictions to the trading intervals.

Use only nonzero continuous round trips and define
$ r=sqrt(A_T/B_T), quad q= -I / (sqrt(A) sqrt(B)). $
Both $A$ and $B$ are strictly positive. Let $cal(Q)$ be the set of the resulting normalized quotients. Ritter's scaling argument and the strict nonattainment theorem of the companion paper give
$ sup cal(Q)=2s_∗, quad q<2s_∗ quad (q in cal(Q)). $
The strict part uses the descent argument in the companion paper. It does not follow from the series alone.

= The independent scale
Given any $q in cal(Q)$ and $r>0$, choose a unit profile with that quotient. Replace it by $k^2 w$, with $k=r sqrt(B)/sqrt(A)$, then stretch its time axis to $T$. The integrals $A,B,I$ change by factors $k^4,k^2,k^3$ before the time change. The quotient stays fixed, and the selected ratio becomes $r$. This realizes every pair in $(0,infinity) times cal(Q)$. Simple substitution now gives
$ C/B_T = eta r^2 - H q r + sigma. $
#mapping[Impact.Horizon.Scale and Coordinates. The change of variables is inside the nested integral. The strict inequality is Impact.Ritter.strict_quotient.]

#pagebreak()
#top[AVERAGE COST][6. A sharp inequality with the speed ratio fixed]
#tag[Theorem 3][Assume $eta>0$ and $sigma in RR$. At each prescribed $r>0$, the greatest lower bound of $C/B_T$ is]
$ f(r)=eta r^2-2D r+sigma. $
It is never attained. For every nonzero round trip in this class,
#band[$ C/B_T > sigma-D^2/eta + eta (r-D/eta)^2. $]

*Proof.* With $r$ fixed, the expression from §5 is strictly decreasing in $q$. The quotient can approach $2s_∗$ and can never equal it. The independent scale in §5 proves sharpness at every $r$. Completing the square proves the last formula. $square$

= A consequence for near-optimal profiles
Put $m=sigma-D^2/eta$. If $C/B_T≤m+epsilon$ then
$ abs(r-D/eta) < sqrt(epsilon/eta). $
Thus any sequence approaching the absolute infimum must have $A_T/B_T → (D/eta)^2$. In particular, a sequence approaching zero average cost at the normalized equal-fee threshold satisfies $A/B → 1$. The ratio condition alone does not force near optimality. The shape must also have a quotient near its supremum.

= Scope of the normalization
The denominator $B_T$ counts both sides of the round trip. Dividing by one-way volume doubles every cost quoted per unit. Prescribing $r$ leaves gross volume free. The result does not prescribe an optimal schedule at a fixed gross volume. It concerns modeled expected execution cost in the absence of additional inventory, speed, spread or risk constraints beyond the stated charges.
#mapping[Impact.Horizon.strict_curve, approach_curve, sharp, complete_square and stability. The displayed bound on the distance to the minimizing ratio is an elementary consequence.]

#pagebreak()
#top[AVERAGE COST][7. The entire range is an open half-line]
#tag[Theorem 4][For $T,kappa,eta>0$ and any real $sigma$, the set of achievable average costs over nonzero continuous round trips is exactly]
#band[$ (sigma-D^2/eta, infinity). $]
*Proof.* Theorem 3 proves containment. Take a target $x>sigma-D^2/eta$. Then $eta(sigma-x)<D^2$. Since $D>0$, choose $q in cal(Q)$ sufficiently close to $2s_∗$ that
$ d=H q/2>0, quad d^2 > eta(sigma-x). $
This choice also works for $x≥sigma$. Define
$ r=(d+sqrt(d^2-eta(sigma-x)))/eta. $
It is positive. The profile of §5 with coordinates $(r,q)$ has average cost $eta r^2-2d r+sigma=x$. $square$

= Safety and duration
Every continuous round trip has nonnegative cost precisely when
$ eta sigma ≥ kappa^2 T^(3/2) s_∗^2. $
The zero profile costs zero. At equality every nonzero trip has strictly positive cost, while some have average cost arbitrarily close to zero. For $eta,sigma>0$ the last safe horizon is
$ T_"max" = (eta sigma/(kappa s_∗)^2)^(2/3). $
Every longer horizon admits a negative-cost round trip. For an equal fee $s$ the condition is $s≥D$. If $s≤0$ were safe, raising the two charges to $1$ and $0$ respectively would preserve safety and contradict the product test.

= A normalized example
At $s=1/40$ the infimum of the average cost is $(s^2-s_∗^2)/s$. Using $s_∗≤0.02484$ proves $C/B>0.000318976$ on every nonzero trip. This improves what would follow by retaining only the volume term in the uniform bound $C≥(A+B)/6250$.
#mapping[Impact.Horizon.all_prices, test, strictly_safe, physical, horizon_test, last_exact, common, ray and reserve_per_volume. The physical formula is audited with the integral expanded.]

#pagebreak()
#top[VERIFICATION][8. What to check]
#tag[Original question][Gordon Ritter, #ref("https://doi.org/10.3390/investment1010002")[Price Manipulation Theorems for Nonlinear Transient Impact Models], #emph[Investment] 1 (2026), article 2. See Definition 5, Theorem 3, Figure 3 and §3.4. The accompanying #ref("https://gordonritter.com/papers/ritter2026slippage.pdf#page=19")[author manuscript] discusses the unresolved transient case.]

= Companion proofs in this collection
#emph[A computable slippage threshold for transient square-root impact] contains the full argument for the series, the strict endpoint and the universal upper certificate. Its numerical lower estimate uses 1,024 cells. The later report #emph[A certified round trip for transient square-root impact] strengthens the lower estimate. This note combines those exact Lean statements in a single project. The two interval endpoints on page 4 refer to these different certificates.

= Auditing the result
The combined Lean source is under #raw("Impact/Horizon"). Start with #raw("Answer.lean") to compare the quantifiers, signed square root, order of integration and balance condition with the model. The file #raw("checks/ScaleAudit.lean") expands both the general horizon criterion and the normalized full-range statement. #raw("checks/ScaleTest.lean") evaluates the fast bracket at the last covered denominator and checks the factor of eight when the horizon increases from one to sixteen.

All 1,114 project modules have been checked with Lean 4.24.0 and pinned mathlib. The second pass replays declarations in 336 batches using the same kernel. It skips no theorem. The audit names the axioms used by the main results. The computational searches proposed data. The theorems use exact arithmetic and analytic estimates. A human reader still needs to judge the match with the question, the meaning of an effective answer and the literature.

= Limitations
This is a mathematical model with an idealized ability to change trading rates. No market data are used. Neither a guarantee about real market profits nor a claim to historical priority follows from the formal checks.

