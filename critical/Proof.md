# Improved bounds for the nearest-neighbour cubic Ising critical point

Hanyong Wang · 13 December 2026 · Technical note

We work on the simple cubic lattice with each unoriented bond counted once, dimensionless coupling \(K=\beta J\), zero external field, and \(K_c=\inf\{K:m_+(K)>0\}\) in the plus state. The claim in this note, using the specified results and computational data of Zhongpu Qiu, is
\[
                 0.2164684404<K_c<0.2293900835 .
\]
The proof of the stronger ordered endpoint gives \(e^{2K_c}\le443/280\). Both decimal endpoints are rational bounds. No exact value or priority assertion is intended. The improvement is asymmetric. Most of the reduction in width comes from the lower endpoint.

## Dependencies and role of the computation

Use [Qiu, arXiv:2611.31872v1](https://arxiv.org/pdf/2611.31872v1), hereafter Q, and [the companion code](https://github.com/whyihaveyou/ising3d-critical-interval/tree/48988e69d5c3886df5563d9d11387dd3f0163446). In particular we take the 16-step shape transfer certificate Q 4.6(b) as input. We use Q's comparison of periodic and plus states, its infrared inequality, the validity of the 120 physical rows as functions of the coupling, and Q's rational enclosures for the spectral integrals. We use the physical row generator with its rounding bounds, at a different coupling. We do not assume either of Q's final endpoints to prove ours. These are research deductions accepting the cited inputs, without an independent audit of the external proofs or software.

The files named in this note are relative to its folder. The data and reproduction protocol are in README.md. The two calculations are independent. Neither uses a Monte Carlo estimate or a conjectured critical exponent.

## 1. Disordered endpoint

Write \(u=\tanh K\), \(r=e^{2K}\). In the high-temperature expansion on an even torus of side at least 12, choose a shortest path in each two-source configuration. Its vertex-induced bonds consist of the path and \(c(P)\) chords, all of which must be absent in the configuration except for the path bonds themselves. By Q Lemmas 3.2 and 3.3 the path contribution is bounded above by \(u^n e^{-I(P,u)}\) for a walk of length \(n\), where \(I\) is the logarithmic cost of deleting the induced bonds. Interpolating all induced bonds from zero to \(u\) in high-temperature weights, each bond contributes
\[
 \int_0^u \frac{G_e(s)}{1+sG_e(s)}\,ds.
\]
Here \(G_e\) is the correlation across the removed bond with every other induced bond at \(s\) and non-induced bonds at \(u\). By ferromagnetic monotonicity one can restrict the graph and decrease the other weights. Fix \(u_0=213145/10^6\) and work at \(u\ge u_0\), retaining only \(0\le s\le u_0\).

### A larger local graph without a larger occupation table

Use axial coordinate \(t\) with hubs at \(t=0,1\) and transverse coordinate \(z\in\mathbb Z^2\). Start with Q's 28-site prism minus the hub edge. At \(t=0,1\) keep \(\|z\|_\infty\le1\), and at \(t=-1,2\) keep \(\|z\|_1\le1\). Use all nearest-neighbour bonds there except the removed bond. Add the following paths, retaining only the stated new bonds.

* At each unit transverse site \(z\), connect \((0,z)\) and \((1,z)\) by the extra three-edge route through \((0,2z),(1,2z)\).
* At each corner \(z=(a,b)\), \(a,b=\pm1\), connect the two planes by two extra three-edge routes, respectively through transverse positions \((2a,b)\) and \((a,2b)\).

These twelve additional paths have disjoint interiors outside the old graph. They add 24 vertices and 36 bonds. Only ten occupations are needed, the four unit transverse neighbours and the opposite axial neighbour of each hub. Mark these by actual path occupancy and mark every other site by one. Assign weight \(s\) to marked-marked bonds and \(u_0\) to every other retained bond. These are lower bounds on the true interpolated weights because an unmarked site is known to be outside the path.

### Exact local integration

For integer grid weights \(s=i/D,\ u_0=U/D\), use factors \(D+k\sigma\sigma'\) for a bond of numerator \(k\). Summing a three-edge path over its interior spins produces \(4(D^3+k_1k_2k_3\sigma\sigma')\). The factor four is independent of \(i\). Thus each new route is absorbed into a two-spin weight. If the transverse spins are \(x,p\) and their respective bonds to the hubs have numerators \(l,r\), the new unit-site factor is \(D^3+lirxp\). For the corner spins \(c,d\) the new factor is \((D^3+i^3cd)^2\).

The implementation in verify_lower.py sums each end cross with the hub spin \(h\) held fixed. With transverse row \(z_j=\pm1\), transverse bond numerators \(k_j\) and opposite axial numerator \(v\), this gives, up to constant factors,
\[
 \prod_{j=0}^3(D+h z_j k_j)
 \sum_{t=\pm1}(D+htv)\prod_{j=0}^3(D^2+t z_j v k_j).
\]
The function ring sums a corner pair and includes the longitudinal bond of the first transverse spin pair in each cyclic sector. Taking the sum or difference of the two hub-conditioned rows at each end therefore gives respectively the even and two-source weights \(E,N\), with the same normalization independent of \(i\). Global sign reversal halves the enumeration. Dihedral symmetry and exchange of planes reduce 1,024 masks to 123 evaluations.

As polynomials in \(s\), both \(E,N\) have nonnegative coefficients by parity expansion. This holds before the finite evaluation even though the implementation uses differences of spin sums. On a panel \([a,b]\), convexity of \(N\) and monotonicity of the denominator give
\[
 \int_a^b\frac{N(s)}{E(s)+sN(s)}\,ds\ge
 \frac{(b-a)N((a+b)/2)}{E(b)+bN(b)}.
\]
Use 256 equal panels, rounding each contribution down in units \(10^{-12}\). This gives one cost per pattern.

### Discharging and the final strict comparison

Use Q's half-edge types. With a set of occupied directions \(S\) at a vertex, a direction \(d\in S\) has type \(|S|-1+4\mathbf1_{\{-d\in S\}}\). There are separate charges for path and chord half-edges, given in the verifier. For every choice of the two outer steps of a three-bond segment check that the middle bond cost covers its path charges and Q's Table 3 shape charge. For a chord with two interior endpoints check that the cost plus the chord price covers its two chord charges. For every choice of two path directions in \(S\) check the sum of all incident charges. All 1,024 patterns and 240 vertex cases are visited before merging repeated constraints. The minimum edge slack is \(1000\cdot10^{-12}\), and the vertex gain and price are
\[
 \gamma=8592279468\cdot10^{-12},\qquad
 \theta=1439240725\cdot10^{-12}.
\]
Discard the two endpoints and their lattice neighbours from the vertex sum. At least \((n-13)_+\) vertices remain and all their incident induced bonds have interior endpoints. Thus Q Proposition 3.13's counting argument gives
\( I+\theta c(P)\ge\gamma(n-13)_++\sum w_\tau \)
where the sum includes all middle bonds of triples.

With \(\Omega(P)\) the product of Q's rounded-up shape weights, Q 4.6(b) gives \(\sum_{|P|=n}\Omega(P)\le C A^n\), \(A=1182583/250000\). Q Lemma 4.2 gives \(\sum_{|P|=n}(5/4)^{c(P)}\le C'5^n\). Apply Hölder with fraction \(\theta/\log(5/4)\in(0,1)\), using \(\Omega\le1\) on the chord side. The exact comparison \((5/A)^{1000}<(5/4)^{249}\) bounds the resulting exponential rate by \(A\exp(249\theta/1000)\). Set
\[
 g=\gamma-249\theta/1000,\qquad
 u_*=(1+g+g^2/2+g^3/6)/A .
\]
Then \(u_*>u_0\) and \(u_*A e^{-g}<1\). The susceptibility has a uniform geometric majorant at \(u_*\), hence Q Proposition 2.3 gives \(K_c\ge\operatorname{arctanh}(u_*)\). Its first 18 positive series terms already exceed \(2164684404/10^{10}\). This proves the strict lower endpoint.

## 2. Ordered endpoint

Set \(r=443/280,\ s=r^{-1},\ v=s^3,\ F(x)=(s+x)/(1+sx)\). In this section \(s\) is fixed. In Q's notation, on the 18-site shell \(\|z\|_1=2\), let \(R\) denote the averaged residual (Q (7.2)) using the same translation, transported-reflection, deletion and spectral multipliers as Q, evaluated at the new \(r\). The coefficient \(Q_0\) of the zero mode is positive. Along a convergent subsequence of periodic observables, Q Proposition 7.4 gives
\[
 0\le\lim\mu_L(R)+Q_0 q,\qquad m_+^2\ge q ,
\]
where \(q\) is the limiting second moment of the spatially averaged magnetization. It suffices to prove a uniform negative upper bound for \(\mu_L(R)\) on large even tori.

Use the mixture from Q Lemma 7.7. A class label is a corner-source word \(c\) on \(\{\pm1\}^3\), modulo the signed permutations of the axes and simultaneous spin reversal. There are 14 classes. The 18 field signs are denoted by \(f\). Write \(p(c,f)\) for the normalized joint label weights and \(\nu_{c,f}\) for the conditional distribution of the shell spins \(b\). Then
\[
 \mu_L(R)=\sum_{c,f}p(c,f)\nu_{c,f}(R),\quad
 \nu_{c,f}(b)\propto
 Z_I(b)\xi^{d(b)}\prod_z(s^{k_z}+s^{6-k_z})
 \prod_i\rho_i^{\mathbf1_{\{b_i\ne f_i\}}}.
\]
Here \(I\) is the seven-site inner ball, \(d(b)\) counts disagreements on the 24 axial-face links, and \(k_z\) counts negative signs among three faces incident to corner \(z\) and three copies of \(c_z\). The factors of Q (7.3) are
\[
 \xi^2=\frac{(s+s^5)^2}{(1+s^6)(s^2+s^4)},\quad
 \eta=\frac{s^2+s^4}{1+s^6},\quad
 \rho_F=\eta,\quad \rho_A=\eta^2\varphi_3,\quad
 \varphi_0=s,\quad\varphi_{j+1}=F(s^4\varphi_j).
\]
The following two refinements strengthen constraints on the unknown label weights.

### 2.1 Summing out a shell spin in the bridge estimate

On an axial-face link \(ij\) with \(f_i\ne f_j\), use the decomposition of Q Lemma 7.8 according to the common link preference. On the event the preference disagrees with \(f_k\) for \(k=i\) or \(j\), the ratio of the new field coefficient to the old when flipping \(f_k\) is at least
\[
 b_k=\frac{\rho_k/\eta-\rho_k}{1-\rho_k^2/\eta}.
\]
This is the coefficient before inserting the two-entry column for \(b_k\)'s site. It follows by expanding the local vector in the columns \((1,\rho_k),(\rho_k,1)\), since the favourable odds are at least \(\rho_k/\eta\). The statement can be used by cross multiplication when a coefficient is zero.

Keep the inner and corner spins unsummed for the moment. With the field column removed, a single axial spin sees one inner neighbour and four \(\xi\)-links. A face spin sees two inner neighbours, two corners and two \(\xi\)-links. The ratio of the weight of the newly favoured spin to the old one is therefore at least
\(x_A=s\xi^4\) or \(x_F=s^4\xi^2\). The decomposition coefficients are independent of the shell spins. Summing this one spin before taking the ratio of the two columns yields the lower bound \((x_k+\rho_k)/(1+x_k\rho_k)\). Summing the remaining variables and the two preference events proves
\[
 p(c,f)\le\frac{p(c,f^{(i)})}{\omega_A}
              +\frac{p(c,f^{(j)})}{\omega_F},\qquad
 \omega_k=b_k\frac{x_k+\rho_k}{1+x_k\rho_k}.
\]
Here \(f^{(i)}\) flips one sign. The \(\xi\)-links remain present even when the link preference is fixed.

### 2.2 Improving the corner-source odds by finite energy

Sum over all field labels first. In the resulting measure for fixed sources every ordinary bond still has weight 1 or \(s\), except that the outward triples at the eight corners have been decomposed into a corner column and an exterior coefficient. That coefficient depends only on the three outward neighbours, of coordinate type \((2,1,1)\) up to signs and permutations. This description follows directly by summing back the field and link decompositions of Q Lemma 7.7.

Compare the weight of a word with one corner sign changed to the old weight. Call the new sign favourable. Use the 13-site star and its 21 terminal leaves from Q Lemma 7.9. They consist of the central corner, six first sites along the inward and outward coordinate directions, six second sites, and the ordinary remaining neighbours of the second sites. Condition on their exterior. In the six arms, each first site has four further exterior neighbours. Let \(k_j\) count the favourable spins in this group of four. The groups can overlap. Put
\[
 \ell=F(s^5),\quad A=F(\ell^5),\quad
 a=F(\ell^2/v),\quad b=F(\ell^2 v),\quad T_k(y)=F(s^{4-2k}y).
\]
An ordinary terminal leaf offers odds at least \(\ell\) after summation. Each outer second site has five such leaves, and each inner second site has two together with its fixed source column. Consequently the outer three branches supply a product \(O\) bounded below by \(\prod_{j\ {\rm out}}T_{k_j}(A)\). The inner three supply a product \(I'\) bounded below by \(\prod_{j\ {\rm in}}T_{k_j}(y_j)\) where \(y_j=a\) if that adjacent source agrees with the new sign and \(b\) otherwise. There are \(m\) agreements. Inverting the outer column decomposition and then summing the central spin gives the lower bound
\[
 P\left(\prod_{\rm out}T_{k_j}(A)\right)
 H\left(\prod_{\rm in}T_{k_j}(y_j)\right),
 \qquad P(x)=\frac{x-v}{1-vx},\qquad H(x)=\frac{x+v}{1+vx}.
\]
Indeed this is Q's odds calculation retaining the actual counts in place of six zeros. All products of three transferred finite positive odds lie strictly between \(v\) and \(1/v\). Both functions are increasing and positive on the relevant intervals.

Average this bound with respect to the exterior marginal with the old sources fixed. Under that marginal the favourable indicators of the distinct further neighbours jointly dominate independent Bernoulli variables of parameter
\[
 p_0=\frac{s^2\ell^4}{1+s^2\ell^4}.
\]
Here is the geometric detail. These further neighbours have absolute coordinate types \((2,2,1),(2,1,0),(1,0,0)\), all of odd parity. Each is an ordinary spin and at most two of its six neighbours have type \((2,1,1)\). Select four of its other neighbours. They are even, pairwise nonadjacent, outside the set of further neighbours and neither corners nor arguments of any source coefficient. Condition on every spin except the given spin and these four. Each selected spin has five remaining bonds, so tracing it contributes odds at least \(\ell\). The two untraced bonds contribute at least \(s^2\). The bound survives conditioning on any preceding subset of the odd sites by the tower property. Coupling successively to independent uniforms proves domination. This argument is in the full measure with fixed sources before taking its exterior marginal, so the selected four need not lie outside the star. No independence of the six count variables is assumed.

Evaluate the increasing lower bound under the independent comparison law. Increasing functions of the distinct Bernoulli variables are positively associated, even when the groups share sites. Thus the product of the expectations of the outer and inner factors bounds the expectation of their product from below. The same applies within each triple of arms. Write
\[
 M(y)=\sum_{k=0}^4{4\choose k}p_0^k(1-p_0)^{4-k}T_k(y),\quad
 I_j=T_j(a)^mT_j(b)^{3-m}\quad(j=0,4),\quad
 I_*=M(a)^mM(b)^{3-m}.
\]
By convexity of \(P\) and the chord lower bound for the concave function \(H\), a valid source odds constant is
\[
 \beta_m=P(M(A)^3)
 \left[ H(I_0)+(I_*-I_0)\frac{H(I_4)-H(I_0)}{I_4-I_0}\right].
\]
For a class \(C\) let \(n_C\) be its size and \(p_C\) its total probability. Symmetry implies
\(p_{C'}/n_{C'}\ge\beta_m p_C/n_C\)
for each directed one-flip comparison. At \(443/280\) the four \(\beta_m\) and the two \(\omega\)'s, rounded down in units \(10^{-12}\), have numerators
\[
81373673708,\ 83839310391,\ 86413054938,\ 89097274973,\
119812931730,\ 622561515202 .
\]

### 2.3 Directing the numerical errors

The script generate.py calls Q's physical generator at \(443/280\), including a fresh summation over the 128 inner spin words. Its output, physical.json with owners.bin, supplies positive base weights proportional to \(Z_I(b)\xi^{d(b)}\), corner traces and field ratios, the 3,236 orbit residuals as integers divided by a common scale, a common absolute error \(\varepsilon<5.43\cdot10^{-11}\), and \(Q_0\). We retain Q's integer multipliers and the same five Green integral enclosures. New upper endpoints require new physical weights and new field bounds. We never extrapolate the old final margin.

For each of 14 corner representatives form numerator and denominator vectors indexed by \(b\), using the signed rounded residual in the numerator. Apply to both vectors the product of the 18 two-by-two matrices with diagonal entries 1 and off-diagonal entries \(\rho_i\). This sums out exactly the column factors in the mixture. The resulting ratio for field \(f\) is its mean of the rounded residual.

In fields.py normalize the initial base and each corner factor by its maximum. All such factors and the absolute residual are at most one. Use downward rounding on the grid \(2^{-80}\mathbb Z\), including for negative numbers. Each of the eight multiplications of the base by a trace adds at most two units of error, one for the trace and one for the product. Including the base and multiplication by the residual gives initial error at most 19 units. For a row update after \(j\) coordinates, the exact entries have magnitude at most \(2^j\). Using the rounded ratio in \([0,1]\), the error satisfies \(e_{j+1}\le2e_j+2^j+1\), including the final floor. Thus \(E=32\cdot2^{18}\) units suffice. For computed integer numerator and denominator \(n,d\), with \(d>E\), the exact normalized ratio of the rounded-residual sums is at most \((n+2E)/d\) since its absolute value is at most one. We round upward in units of \(10^{-12}\), computing bounds \(u_f\) for \(14\cdot 2^{18}=3,670,016\) field expectations. The physical residual error is added only at the end.

### 2.4 Local budgets and a frozen class certificate

Use integer units \(10^{-12}\) in this paragraph. To prove a cap \(t_C\) for a class, visit every \(f\) with \(u_f>t_C\). Assign a disagreeing axial-face link. Charge each of the two targets \(g=f^{(k)}\) an amount \(\lceil(u_f-t_C)/\omega_k\rceil\). Require the total charges at each receiver to be at most \(t_C-u_g\). The bridge inequality then gives \(\sum_f p(c,f)(u_f-t_C)\le0\). We retain each sender's excess and each receiver's actual allowance separately. This avoids replacing them by common extrema. The choice of assignment is a search heuristic. The check is integer and rational throughout and never appeals to optimality or monotonicity of the heuristic.

The ordered classes and caps returned by verify_upper.py are

| Class | Cap | Class | Cap |
|---:|---:|---:|---:|
|0|20400296|1|−33610900|
|3|−7352263|6|−20996332|
|7|−1681257|15|−1976353|
|22|−9224672|23|−5033211|
|24|−6406717|25|−3313565|
|27|321169|30|−3215071|
|60|2474462|105|−23413969|

For each directed comparison \(C\to D\) use the nonnegative multiplier \(n_{CD}^*\) in the verifier. The added quantity
\[
 \sum_{C\to D}n_{CD}^*
   \left(\frac{p_D}{n_D}-\beta_{m(C,D)}\frac{p_C}{n_C}\right)
\]
is nonnegative. Taking the largest resulting coefficient bounds the average by
\[
 U=\varepsilon+10^{-12}\max_C
 \left(t_C+\frac{\sum_{D\to C}n_{DC}^*-\sum_{C\to D}\beta_{m(C,D)}n_{CD}^*}{n_C}\right)
 <-1.18\cdot10^{-7}.
\]
The multiplier list is frozen. Recomputing this comparison needs no linear program. In particular
\[
 m_+^2(\tfrac12\log(443/280))\ \ge\ -U/Q_0>1.18\cdot10^{-7}.
\]
Finally, with \(x=163/723\), the critical coupling is at most \(\operatorname{arctanh}x\). The first 18 terms plus \(x^{37}/(37(1-x^2))\) give a strict upper bound smaller than \(2293900835/10^{10}\).

## 3. Interpretation

These endpoint arguments concern positive-temperature lattice correlations and the spontaneous magnetization defined above. They use neither CFT input nor a conjectural correspondence between the lattice and a continuum model. They do not establish an exact critical point, a closed form for the free energy or uniqueness of a critical scaling limit. The principal external computational dependency on the lower side is Q 4.6(b). On the upper side it is the physical residual generator of Q, including its error analysis. The new calculations verify the extended graph costs, the pricing comparisons, the field sums, and the replacement bridge and source bounds as specified above.
