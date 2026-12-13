# Disordered endpoint with 94 sites and 156 bonds

Hanyong Wang · 13 December 2026 · Technical note

This replaces the lower endpoint in [the first proof](Proof.md) by \(K_c>0.2164875024\). It uses the same exact exterior comparisons and the same shape transfer result of [Qiu, Certificate 4.6(b)](https://arxiv.org/pdf/2611.31872v1). Set \(u_0=213166/10^6\). Tori may be restricted to even sides at least 12.

## Graph

Start with the 52-site graph of Section 1 in the first proof, with coordinate \(t\) along the deleted edge. The two transverse coordinates are signed unit lattice coordinates. For each unit or corner transverse position \((\pm1,b)\), \(b=-1,0,1\), the existing extra route goes through positions \((\pm2,b)\) at \(t=0,1\). Connect these latter two positions by a second route through \((\pm3,b)\) in the same planes. Include the transposed version for the other transverse axis. This adds twelve paths with 24 fresh internal sites and 36 bonds.

At each end cross, \(t=-1,2\), join cyclically adjacent arms through the intervening diagonal site, adding four length-two paths per cross. Beyond each end, at \(t=-2,3\), add a five-site cross of four bonds, and all five longitudinal bonds to the existing end cross. These end enhancements add 18 sites and 34 bonds in total. Other available lattice edges may be discarded. The site and bond lists are constructed directly in check_graph.py.

Use the same ten occupation bits and mark all other vertices occupied. At a grid point write \(i/D\) for the interpolating parameter and \(U/D\) for \(u_0\). Retain numerator \(i\) for a bond with both endpoints marked and \(U\) otherwise. For example, the longitudinal bond joining the two end-cross centers at one end has numerator \(U\) if the nearer center is unoccupied.

## Contraction

After summing the new outer two-spin detour the middle bond of each former bypass has constant and spin-product coefficients proportional to
\[
  d=D^4+i^4,\qquad n=D^3i+Di^3 .
\]
The full unit-site bypass becomes \(D^2d+lnr xp\) for endpoint spins \(x,p\) and incident numerators \(l,r\). Each corner bypass has \(l=r=i\). All suppressed factors are constant throughout the panel.

For an end cross let \(t'\) be its central spin, \(c_j\) its four arms, and \(v\) the numerator determined by occupation of its central site. Summing the four diagonal sites, and tracing the further cross with central spin \(s'\), gives a weight proportional to
\[
 \prod_j(D+vt'c_j)
 \prod_j(D^2+i^2c_jc_{j+1})
 \sum_{s'=\pm1}(D+vt's')\prod_j(D^2+i^2s'c_j).
\]
Include \(D+h t'v\) for the adjacent hub \(h\), sum over \(t'\) and apply the four two-by-two matrices with diagonal \(D+k_j\) and off-diagonal \(D-k_j\) to connect the arms to the transverse spins in the central plane. The hub-to-transverse bonds are then included as before. The global spin reversal relates the two hub rows. Taking sums and differences at the two hubs recovers the even and two-source weights.

As a check of the contraction, check_graph.py uses ordinary minimum-degree elimination on individual vertex factors. Over 123 orbit representatives at \(U=5,D=23,i=0,3,5\), the resulting two sums with one hub fixed are exactly \(2^{64}\) times the corresponding two values in the fast contraction, including the same factor for the denominator. These sample checks are supplementary. The algebraic reduction applies on every panel.

## Quadrature and charges

Put \(R=E+sN\) where \(N\) is the two-source numerator at weight \(s\) and \(E\) the even sum, in a common normalization. On \([a,b]\) let \(m=(a+b)/2\). Since the coefficients are nonnegative, both \(N\) and \(R\) are increasing and convex. Use
\[
 \frac{1}{R(s)}\ge \frac{1}{R(b)}
 +\frac{R(b)-R(s)}{R(b)^2}.
\]
Apply Jensen to \(N\) in the first term. Use \(N(s)\ge N(a)\) and bound \(R\) above by its secant line in the correction term. This gives the improved lower sum
\[
 (b-a)\left[\frac{N(m)}{R(b)}
  +\frac{N(a)(R(b)-R(a))}{2R(b)^2}\right].
\]
The script uses 112 equal panels, each rounded downward to a multiple of \(10^{-12}\), and stores \(D R\) in the second output of enriched(). The ten half-edge charges per bond type, the fixed shape charges, 1,024 mask comparisons and 240 vertex checks use exactly the conventions of the first proof. The resulting quantities are
\[
 \gamma=8674812960\cdot10^{-12},\qquad
 \theta=1427875103\cdot10^{-12},\qquad
 \text{minimum edge slack}=1000\cdot10^{-12}.
\]
With \(g=\gamma-249\theta/1000\) the rational number \(u_*=(1+g+g^2/2+g^3/6)/(1182583/250000)\) exceeds \(u_0\). The argument in Section 1 of the first proof gives \(K_c\ge\operatorname{arctanh}u_*\). The sum of the first eighteen Taylor terms exceeds \(2164875024/10^{10}\), which proves the result.
