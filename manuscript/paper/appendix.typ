#import "layout.typ": *
#top[APPENDIX    /    DYNAMIC PROGRAMMING][A. Compressing the influence of past trades]

#tag[Theorem 4][There is a second rational sequence $L_k$ with $L_k≤s_∗≤L_k+4/8^k$. At index $k$ its search generates at most $2^(8192(k+1)^3)$ candidate extensions, summed over all stages and guesses, before deleting duplicates. Each extension appends one cell to a retained prefix. The bound counts extensions, leaving the cost of arithmetic and deduplication separate.]

The first algorithm in §6 examines $(M+1)^(4n)$ words for $n=16^k$, $M=16n^7$. Its logarithmic count grows as $Theta(k 16^k)$ for large $k$. We reduce this to a cubic upper bound in $k+1$ by controlling which information about past trades matters to all possible continuations. Even the new bound is far too large for routine numerical evaluation. For earlier matrix compression in Volterra integration, see #ref("https://arxiv.org/abs/2103.12834")[Dölz, Egger and Shashkov (2021)]. The new estimate here concerns the cost of replacing a trading history under every possible continuation.

= A.1. A polynomial estimate
Write $m=32(k+1)$ and $D_0=2^m=2^32 n^8$. Use
$ c_0=1, quad c_(b+1)=(b-7/4)/(b+1)c_b, quad S_m (u)=sum_(b=0)^m c_b u^b. $
Here $c_b$ is local to the appendix. The recurrence gives $abs(c_b)≤2$ and
$ (1-u) S'_m (u) + 7/4 S_m (u) = (7/4-m)c_m u^m. $
It follows for $0≤u≤1/2$ that
#band[$ abs((1-u)^(7/4)-S_m (u))≤8 u^(m+1)≤8/D_0. $]

Indeed for each $a in {-1,1}$, differentiate
$ (a S_m (u) +8 u^(m+1)) (1-u)^(-7/4). $
After factoring out $u^m (1-u)^(-11/4)$, the remaining factor is
$ a(7/4-m)c_m +8(m+1)(1-u)+14u ≥0. $
The first term is at least $-4(m+1)$, while the second is at least $4(m+1)$. The function therefore lies above its value $a$ at zero. The two signs give the claimed estimate.
#mapping[Impact.Fast.Taylor proves the two barrier inequalities and the approximation error by differentiation. Scales sets the dimensions and the precision.]

#pagebreak()
#top[APPENDIX    /    DYNAMIC PROGRAMMING][A.2. Separating a past and a future interval]
Number the cells from $0$ to $n-1$, with endpoints $i/n,(i+1)/n$. Place a cut at $p/n$. Consider a future endpoint $x$ grid units after the cut and a past endpoint $d$ units before it. Both distances are nonnegative integers. The corner in §3 is $P((x+d)/n)$.

For $d=0$ take anchor $a=0$ at level $0$. Otherwise take the smallest power of two $a≥d$, at level $1+log_2 a$. There are $4k+2$ levels. For the chosen anchor put $r=(a-d)/a$, with a zero quotient defined as zero throughout this construction. Then $0≤r≤1/2$, and
$ P((x+d)/n) = P((x+a)/n) (1-r a/(x+a))^(7/4). $
The formula also holds when both endpoints meet at the cut.

Use one coordinate $h=(ell,b)$ for every level $ell$ and $0≤b≤m$. For the anchor $a_ell$ at that level define
$ U_h (x)=P((x+a_ell)/n) c_b (a_ell/(x+a_ell))^b, $
$ V_h (d)=bold(1)_(ell = op("level")(d)) r^b. $
Zeroth powers are one. In $sum_h U_h (x) V_h (d)$ only the selected level contributes. Since $P((x+a)/n)≤9$, the error is at most $72/D_0$. Write the differences
$ u_h (i)=U_h (i+1-p)-U_h (i-p), $
$ v_h (j)=V_h (p-j)-V_h (p-j-1). $
For $j<p≤i$ the four primitive corners now yield
#band[$ abs(W_(i j)-sum_h u_h (i) v_h (j))≤288/D_0, quad abs(u_h)≤36, quad abs(v_h)≤2. $]
The number of coordinates is $R=(4k+2)(m+1)≤200n$. The past factors are rational. The program needs only these factors because the future coefficients serve solely to prove the error estimate.
#mapping[Impact.Fast.Scales, Corner and Weights. Band.approx checks a single primitive. Fast.matrix_approx applies it to all four corners, and matrix_zero proves the opposite direction contributes nothing.]

#pagebreak()
#top[APPENDIX    /    DYNAMIC PROGRAMMING][A.3. What the algorithm stores]
For a normalized table the integer sums $sum_i C_(i,±)$ after rounding are at most $M$ by §5. Run a separate search for every guess $g_+,g_- in {0,…,M}$ for the two sums. In that search replace $R_±$ in §5 by $tau g_±$. Each cell then has fixed $X,Z$ and energy, independent of later cells. We have $abs(X),abs(Z)≤1$, because each unsigned term lies in $[0,1]$. Each side's energy is at most $M+2$ by $d'≥tau$. These bounds apply even to codes with an excessive sum of durations.

Start from an empty prefix. At each step append every possible letter of four digits to every retained prefix. At cut $p$ retain the last prefix for each distinct key in the enumeration. A key consists of the two exact running sums of $C_(i,±)$, the bit indicating whether all durations so far are valid, and bins for the following quantities.
$ A_p=sum_(i<p) (e'_(i,+)+e'_(i,-))/n, quad
 J_p=sum_(i,j<p) W_(i j) X_i Z_j, $
$ T_h=sum_(j<p) v_h (j) Z_j, quad 1≤h≤R. $
The indices $h$ enumerate the coordinates in §A.2. The bins are recomputed from the retained word at each new cut.

= Integer bins
All quantities being binned have absolute value at most
$ H=2n(M+2)+n^2+2n. $
For $J_p$ use $0≤W_(i j)≤1$. For the last group use $abs(v_h)≤2$. For each value $x$ use §6 to get a rational $q$ with $abs(x-q)≤1/D_0$, and store the integer $floor((q+H+2) D_0)$. It lies in $[0,2(H+2)D_0]$. The clipping in the code has no effect. Matching bins imply $abs(x-x')≤3/D_0$, even when the approximations are on opposite sides of the true values.

If the remaining letters are the same, equal keys imply the same final counts and validity bit. In a search with the correct guess they therefore imply exactly the same $B=2 tau^2 g_+ g_-/n$.
#mapping[Impact.Fast.Bins, Summary, Alphabet, Fees and Match. The executable key uses natural counts, a Boolean and bounded integers. Exact counts preserve total volume when the guesses match.]

#pagebreak()
#top[APPENDIX    /    DYNAMIC PROGRAMMING][A.4. Replacing a prefix under any continuation]
Fix the guesses. The total impact is the sum of the prefix and suffix impacts and the cross term. There is no contribution from a future signed root to an earlier rate. By §A.2 the cross term differs from
$ sum_h T_h U'_h, quad U'_h = sum_(i≥p) u_h (i) X_i $
by at most $288n^2/D_0$. For a common suffix the $U'_h$ agree and have absolute value at most $36n$.

Consequently, two prefixes with equal keys can be exchanged at a cost of at most $3/D_0$ in $A$ and at most
#band[$ (3 + 576 n^2 +108 n R)/D_0 ≤ delta_0, quad delta_0=1/(4 n^4) $]
in $J$. Here the two approximations of the cross term each contribute $288 n^2/D_0$, and the change in each $T_h$ contributes at most $108 n/D_0$. The displayed bound uses $R≤200n$ and $D_0=2^32 n^8$.

= Following the rounded word
Take the word produced by §5 for any normalized table. Choose its correct pair of guesses. At the first step its first letter is considered. If deleted, substitute the retained letter with the same key and leave the rest of the original word unchanged. At the next step the replacement prefix extended by the next original letter is considered. Repeat this argument up to length $n$.

At every step the counts with the original continuation are preserved, so the guess stays correct. The final surviving word is valid. Relative to the original rounded word it has identical $B$, and both $A$ and $J$ have increased by at most
$ n delta_0 = 1/(4 n^3). $
This argument requires no continuity in a rule that selects representative prefixes. There is no requirement to recover the maximizing word itself.

Every survivor from every branch is finally evaluated using its *own actual* two counts and §6. Invalid words have score zero. Thus an incorrect guess can never manufacture an inadmissible positive price.
#mapping[Impact.Fast.Prune, History, Merge, Stability and Search. Fast.DP.cover proves the induction over prefixes. Fast.survives transfers the error to a valid table with the correct totals.]

#pagebreak()
#top[APPENDIX    /    DYNAMIC PROGRAMMING][A.5. Error and number of extensions]
For $k>0$, take $p_0=12 dot 8^k$ and let $V$ be the largest rational evaluation of all survivors, also allowing zero. Return $L_k=V-1/p_0$. Put $s=V+1/p_0$. Then $L_k≤s_∗$, every surviving price is at most $s$, and $0≤s≤2/3+2/p_0≤1$.

For a normalized table set $D_t=t^2 A+B$, $t≥0$. The table price inequality of §5 applied to the survivor just constructed gives
$ 0 ≤ t J+s D_t + (4t)/n^3 + (t+t^2)/(4n^3). $
Since $B=2/n$ and $A≥4/n^2$, we have $D_t≥4t/n^2$ and $D_t≥4t^2/n^2$. The two error terms together are at most $(1/n+1/(8n))D_t$. Therefore
$ s_∗ - L_k ≤ 2/p_0 + 1/n + 1/(8n) + F(2/n) ≤ 4/8^k $
by §6. At $k=0$ simply return zero. This proves convergence including a uniform error bound.

= Counting before deletion
Write $S=2(H+2)D_0+1$. The number of distinct keys is at most
$ C=2(n M+1)^2 S^(2+R). $
There are $(M+1)^2$ guesses and $(M+1)^4$ letters. Count every extension of every retained prefix, including those immediately discarded. At most $n(M+1)^6 C$ such extensions occur. Now $n,M+1,n M+1,2≤D_0$ and $S≤D_0^2$ by direct substitution. Since $14+2R≤256(k+1)^2$, we obtain
$ n(M+1)^6 C ≤ D_0^(14+2R) ≤ 2^(8192(k+1)^3). quad square $
Taking $k=ceil(log_8 (4/epsilon))$ for $0<epsilon≤1$ makes this a quasi-polynomial bound in $1/epsilon$. The proof bounds candidate generation. It gives no wall-clock guarantee and no claim that larger stages have been executed.
#mapping[Impact.Fast.Accuracy and Count. Ritter.bounded_search combines both statements. Ritter.safety_codes tests the full safe half-line. Ritter.bracket uses this algorithm when the stored enclosure does not suffice.]
