#import "layout.typ": *
#set par(justify:true,leading:0.63em)
#top[APPENDIX    /    A FINER CONSTRUCTION][I. Sharing a rounded primitive across cells]

#tag[Theorem 16][For the threshold and ordinary cost of §1,]
#band[$ s_∗ > 0.02459460426199, quad C_(0.02459460426)(v) < -6 dot 10^(-13) $]
where $v$ is the explicit continuous round trip below. The first assertion uses a balanced time-sharing table. The second specifies a finite playback at a slightly smaller fee.

= The calculation
Use 1,024 cells $[t_(i-1), t_i]$ and the rational table in #raw("Impact/Fine/Table.lean"). Write $X_i,Z_i$ for the mean speed and mean signed root speed in each cell. Put $P(x)=16/21 (max(x,0))^(7/4)$ and
$ L(t)=sum_j Z_j (P(t-t_(j-1))-P(t-t_j)). $
The four corners of a pair of rectangles give
$ J=sum_i X_i (L(t_i)-L(t_(i-1))). $
This identity includes a cell paired with itself and the entire causal diagonal triangle inside that cell. Terms starting at or after $t$ vanish in $L(t)$.

At a cut $t$ the integer $d=10^8(t-t_j)$ is nonnegative for each preceding boundary. With $H=10^18$, choose $m$ satisfying
$ (21m)^4 (10^8)^7 ≤ (16H)^4 d^7 ≤ (21(m+1))^4 (10^8)^7. $
Each primitive value lies in $[m/H,(m+1)/H]$. Adjacent cells can use the same $m$. In a difference of two values the error has absolute value at most $1/H$ because both rounding errors lie in $[0,1/H]$. At the cut itself one may use zero exactly.

Write $Z_j^+$ and $Z_j^-$ for the nonnegative contributions to $Z_j$ before subtraction. The resulting approximation to $L(t)$ has error at most
$ H^(-1) sum_(j:t_j≤t) (Z_j^+ + Z_j^-). $
Apply both endpoint allowances to each row, multiplying by the sum of the corresponding nonnegative contributions to $X_i$. The triangle inequality gives a rigorous upper bound for $J$, including all sign combinations.
#mapping[Fine.zeroField, telescoping, flow_valid, Node.valid, row_eq, charge_bound and valid. The code clears the common denominators before computing.]

#pagebreak()
#top[APPENDIX    /    A FINER CONSTRUCTION][I.1. From a table to an ordinary rate]
The finite checks establish exact balance, $D≥2/5$, a mesh of at most $h=63/10000$ and
$ J+q D<0, quad q=0.02459460426199. $
The strict bound on $s_∗$ follows from the same transfer as for the earlier table. This calculation uses the signed root speeds of the individual orders when forming $Z_i$. Taking the signed root of the average speed would change the model.

= Finite playback
As in the 256-cell construction, split each cell into $n=10^15$ equal subintervals. In each, devote the prescribed shares to buying and selling. Use the same tapered root-speed shape in every nonempty slot, with a ramp of relative length $r=10^(-12)$ at each end. Both common taper factors are at least $1-2r$. The resulting ordinary rate is continuous. Its integral is zero since the transformation multiplies each signed volume by the same factor.

Let $s=0.02459460426$, $b=31 dot 10^(-14)$ and $a=15 dot 10^(-13)$. Direct rational comparisons after raising nonnegative quantities to the fourth power yield
$ 4/3 (2h/n)^(3/4) ≤ b, quad b+s+a ≤ (1-2r)^2 q. $
The finite playback estimate yields $C_s (v)< -a D≤ -6 dot 10^(-13)$, as claimed. The large count is sufficient. No assertion of minimality or practical feasibility is intended.

= A second arithmetic check
Extend $X,Z$ by zero outside the trading interval. At each boundary let $Delta X_i$ and $Delta Z_i$ denote the jumps from left to right, including the initial and final boundaries. Collecting like terms twice in the expression for $J$ yields
$ -J=sum_(i>j) Delta X_i Delta Z_j P(t_i-t_j). $
The script #raw("checks/fine.py") reads the cell literals independently of the endpoint certificates. It verifies all 524,800 pairs using integer Newton iteration with an exact final fourth-power check. It encloses $-J/D$ in an interval narrower than $10^(-26)$ near $0.02459460426241006$. This precision applies only to this specified table.
#mapping[Fine.extended, sharp, expense_lower, mesh, path, continuous_witness and Ritter.refined_enclosure, refined_margin. The independent decimal check is outside Lean.]
