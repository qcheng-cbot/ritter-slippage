#import "layout.typ": *
#set par(justify:true,leading:0.66em)
#top[APPENDIX    /    WHOLE-DAY ESTIMATES][E. A restriction on fluctuations and mixing]
We use the future field $Q=K^∗ X$ in two ways. Balance allows a subtraction inside the kernel, giving a pointwise estimate. A quadratic inequality gives a second constraint after integration. They apply to single rates as well as to time shares.

#tag[Theorem 10][For a balanced $v in L^2$ with $C_s (v)<0$ and $s≥0.0245$, the standard deviation of the speed magnitude $abs(v)$ under uniform time exceeds its mean divided by $sqrt(3)$. Equivalently,]
#band[$ 4 (integral abs(v))^2 < 3 integral v^2 . $]
The same conclusion follows from $-I>0.049 sqrt(A B)$, so no choice of overall scale can evade it. For example, a schedule with constant speed magnitude, however often it changes sign, cannot have negative cost at any of these fees. The criterion is only necessary.

#tag[Theorem 11][At the cutoff every bounded, positive-volume relaxed schedule with zero cost satisfies $A=B<3/4$ and $Q(t)^2<0.613$ throughout $[0,1]$. At almost every time with two active nonzero speeds, their magnitudes sum to less than eight and the faster exceeds sixteen times the slower. In Theorem 9 strengthen the bounds at and near every positive global inventory peak to]
#band[$ p>16/17, quad v_- >16 v_+ . $]
The statement at the peak itself uses continuous representatives as in Appendix D. The orientations exchange at a negative global trough. In particular the local example at the end of D cannot occur on such an optimizer with both levels active on a set of positive measure.

= E.1. Removing the constant component
For $X in L^2$ with $integral X=0$, put $d=1-t$ and subtract the average $4d^(3/4)/3$ of $G(u-t)$ on $[0,1]$, where $G$ is the causal kernel. The integral against $X(u)$ is unchanged. Cauchy–Schwarz now gives
$ Q(t)^2 ≤ (2sqrt(d)-16/9 d^(3/2)) integral X^2 ≤ sqrt(2/3) integral X^2 . $
Indeed the cubic $2x-16x^3/9$ for $x=sqrt(d)$ reaches its maximum at $x=sqrt(3/8)$. In the time-sharing model $integral X^2 ≤ A$ by Jensen's inequality, including idle time with value zero.
#mapping[Impact.Whole.Adjoint and Volume. In the public interface Ritter.variation_required uses the literal standard deviation. Ritter.global_pair states the field bound on the integration domain (0,1\]. The underlying Whole.projected_l2 also includes zero.]

#pagebreak()
#top[APPENDIX    /    WHOLE-DAY ESTIMATES][E.2. A quadratic inequality for both directions]
We will prove $integral Q^2 ≤ 2 integral X Q$ for every $X in L^2$. No balance assumption is needed for this part. Begin with a step function $f$ and $Y=K f$. Use the regularizations of §14. In this section alone write
$ P(t)=1+5t(1-t), quad R(t)=t^(-3/4)(1+20t-32t^2) . $
The weak limits of $D_h P$ and $D_h^∗ P$ are $R(t)$ and $R(1-t)$ by §14 and symmetry. The following bound holds on the open interval, with $cal(B)=pi sqrt(2)$,
$ R(t)+R(1-t) ≥40/9 P(t) ≥ cal(B) P(t) . $

= Arithmetic for the weight
It suffices to show $R(t)≥20 P(t)/9-111(t-1/2)/4$. After multiplication by $72 x^3$ with $x=t^(1/4)$ this is $H(x)≥0$ for
$ H(x)=72-1159x^3+1440x^4+1198x^7-2304x^8+800x^11 . $
The coefficients of $H(5/6+x)$ are nonnegative. For the other side put $x+y=5/6$ with $x,y≥0$. The polynomial
$ (6(x+y))^11 H((5x)/(6(x+y)))-51980395680 x^7 y^2 (x-2y)^2 $
also has nonnegative coefficients after expansion. This proves the stated bound.

= Cancellation
The continuous function $a=Y^2/P$ satisfies
$ 2Y(t)Y(u) ≤ a(t) P(u)+P(t) a(u). $
Multiply by the nonnegative regularized kernel and integrate over $u<t$. Since $a P=Y^2$, including the identical diagonal terms gives
$ integral (D_h P+D_h^∗ P)a ≤ 2 integral Y D_h Y . $
Take the weak limits against $a,Y$. By §14, $D_h Y$ has weak limit $cal(B) f$. Hence $cal(B) integral Y^2 ≤ 2 cal(B) integral f Y$. After division and completion of the square, for every step function $g$,
$ 0 ≤ integral (g-f+K f)^2 ≤ integral (g-f)^2+2 integral g K f . $
#mapping[Impact.Whole.Weight, Energy and Grid. The weak differentiation is the same as in §14. This application needs only a quadratic polynomial weight and a two-variable square.]

#pagebreak()
#top[APPENDIX    /    WHOLE-DAY ESTIMATES][E.3. Passage to the limit and a scalar test]
For bounded measurable $g,f$, take cell averages on the same grid. The square integral of their difference can only decrease. The bilinear term converges by the kernel approximation of §4. This proves
$ 0≤integral (g-f)^2 + 2 integral g K f . $
For two $L^2$ functions use measurable representatives and first set *both* to zero off the common set $abs(g),abs(f)≤n$. The square integral of the difference can still only decrease. Absolute integrability from Appendix B gives dominated convergence of the bilinear term as $n$ tends to infinity.

For $X in L^2$, $Q=K^∗ X$ is measurable and square-integrable by Fubini and the uniform bound $Q^2≤2 integral X^2$ before centering. Test the preceding inequality with $g=X$ and $f=X-Q$. The result is
$ 0 ≤ integral Q^2 + 2 integral (X-Q) Q = 2 integral X Q - integral Q^2 . $

= A scalar test with two choices of constants
Let $z≥0$. Use $(r,m)=(0.85,0.91)$ or $(0.75,0.84)$. For all $q≤m$ we claim $T(r,z,q)≥0$, where
$ T(r,z,q) = r+1.05(z^4-z^2)-z^2 +6.35(0.049z^2+z q)
+6.5(q^2/2-z^2 q). $
The minimum over unrestricted $q$ is at $q_0=z^2-127 z/130$. For $z≤1.57$, bound below by $T(0.75,z,q_0)$. The quartic has nonnegative coefficients after substituting $z=(l x+h y)/(x+y)$ and multiplying by $(x+y)^4$ for each interval $[l,h]=[0,0.815],[0.815,1.57]$, where $x,y≥0$, $x+y>0$.

For $z=1.57+x$ with $x≥0$, we have $q_0≥0.91$, so use $T(r,z,m)$. From this polynomial subtract
$ (x-0.12)^2 (8.5+2.7x) quad "or" quad (x-0.06)^2 (8.6+2.3x) $
respectively. The coefficients in $x$ are nonnegative in each case. These are exact tests with rational coefficients.
#mapping[Impact.Whole.Passage, Dense and VolumeTest. The independent program checks/whole.py uses rational Sturm sequences for the sign tests and numerical matrix tests on nonuniform grids.]

#pagebreak()
#top[APPENDIX    /    WHOLE-DAY ESTIMATES][E.4. Two passes and the strict bounds]
Consider either a single rate or a time-sharing schedule with $A=B$ and $I+0.049 B<0$. In the former case $X=v$ and $Z=r(v)$ with the signed root of §1. If $abs(Q)≤m$, take $z$ to be the root magnitude on each side and $q=Q$ for buying, $q=-Q$ for selling. Sum $T(r,z,q)$ with the time fractions. For idle time use $z=0$. The constant $r$ here is the first member of the pair in E.3.

Integration, $integral Z Q=I$ and the quadratic estimate in E.3 give
#band[$ B ≤ r+1.05(A-B)+6.35(0.049 B+I)+6.5 integral (Q^2/2-X Q) < r . $]
Since $B^2≤A=B$, we have $B≤1$. By E.1, $Q^2≤0.817 B$. Thus $abs(Q)≤0.91$, giving $B<0.85$. This makes $abs(Q)≤0.84$, giving $B<0.75$ and $Q^2<0.613$.

= Single rates
For $C_s (v)<0$ with $s≥0.0245$, arithmetic–geometric mean implies $-I>0.049 sqrt(A B)$. This forces $A,B>0$. For any such strict quotient inequality replace the rate by $(B/A)v$. The new square integral and volume both equal $B^2/A$. The impact scales by $(B/A)^(3/2)$, so the preceding two passes apply. We get $4 B^2<3 A$. Subtract $3B^2$ and use $integral (abs(v)-B)^2=A-B^2$ to prove Theorem 10. $square$

= Two active levels
At the cutoff, optimal scale gives $A=B$ and $I=-2s_∗ B$ with $2s_∗>0.049$. At a tie use D's identities. Since $U>4a b$ we have $Q^2=4s_∗^2(a-b)^2 U^2>2s_∗^2 U^3$. This forces $U<8$. Now $(U-4a b)U=2a b$ gives $4U>17a b$. For $b>a$ this means $(4b-a)(b-4a)>0$, whence $b^2>16a^2$. Reverse the roles when $a>b$. At a positive peak, $Q<0$ gives $b>a$ and $p(c)=b^2/U>16/17$. Apply continuity as in D to finish Theorem 11. $square$
#mapping[Impact.Whole.Volume, Ordinary, Ties and Stronger. Ritter.concentration gives the inequality for the two moments, and Ritter.turning_stronger gives the neighborhood conclusion.]
