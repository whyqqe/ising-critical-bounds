# The ordered endpoint from a joint three-site decomposition

Hanyong Wang · 13 December 2026 · Technical note

This addendum **replaces the upper endpoint** of [the first proof](../Proof.md) by
\[
                 K_c < 0.2293893141 .
\]
Use the same conventions and the same external inputs. At the new value \(r=2321/1467\) one obtains \(m_+^2(\frac12\log r)>1.78\cdot10^{-6}\). We retain the source-class inequality of Section 2.2 of the first proof. The bridge inequality of Section 2.1 and its two-receiver budget are no longer needed. The local calculation below keeps the joint law of three field labels around one face.

## 1. Fixed-source cones

Keep \(s=1/r,\ h=\eta,\ p=\varphi_3,\ \rho_A=ph^2,\ \rho_F=h\) as defined in the first proof. For a shell label \(f\), let \(D_f\) denote the normalization of its conditional field distribution with corner word \(c\) fixed. Use the same overall scale for all \(f\) at this \(c\), including the factor \(\xi^{d(b)}\). Then
\[
 Y_f=p_L(c,f)/D_f
\]
is proportional to the mixture coefficient *before* summing the shell spins. Here \(p_L\) denotes the joint probability of the auxiliary words and is unrelated to the abbreviation \(p=\varphi_3\).

Select a face \(j\) and its two adjacent axial shell sites \(i,k\). There are twelve such choices. In representative coordinates take
\[
 i=(2,0,0),\quad j=(1,1,0),\quad k=(0,2,0).
\]
The two link sites \(t_0=(2,1,0),q_0=(1,2,0)\) share an exterior neighbour \(g_0=(2,2,0)\). Use binary indices 0 and 1 for the two signs. The corresponding preferences on the links are denoted by \(t,q\) and the shared spin by \(g\). For each fixed assignment to the other 15 bits of \(f\), the eight entries of \(Y\) on \(i,j,k\) are a nonnegative combination of 32 explicit vectors. We give the derivation to account for correlations between hidden spins and preferences.

For \(n\ge1\) put
\[
 C_n(m,a)=\frac{s^{d(m,a)}-s^n s^{n-d(m,a)}}{1-s^{2n}},
 \qquad d(m,1)=n-m,\quad d(m,0)=m .
\]
These are the coefficients of the two columns \((1,s^n),(s^n,1)\) for a site with \(m\) of its \(n\) fixed neighbours equal to 1. They are nonnegative. A vector with positive entries whose ratio lies in \([s^n,s^{-n}]\) is in this same cone. This is Qiu's two-column decomposition applied to the local stars.

Condition on the exterior except \(g_0\), also retaining the other link preferences, the fixed corner sources and the unaffected field labels. The four remaining ordinary neighbours of \(g_0\) are of types \((3,2,0)\) and \((2,2,\pm1)\) up to permutations. None of its six incident edges other than the two displayed link edges belongs to the corner or axial decompositions. In particular no other mixture coefficient depends on \(g\). The two link sites each have three other exterior neighbours besides \(g_0\). By decomposing the vectors for these groups of three, and the group of four around \(g_0\), into extreme columns we can use signs \(u,v,w\) representing unanimous groups. Products of the nonnegative decomposition coefficients are legitimate after fixing the exterior, even if that exterior is correlated. The unnormalized factor for \(g,t,q\) is, up to a common constant,
\[
 s^{4\mathbf1_{w\ne g}} C_4(3u+g,t) C_4(3v+g,q).
\]
Indeed the \(C_4\) factors expand the two link spins' exterior vectors in the column basis corresponding to four equal neighbours. Summing each link spin with the two shell bonds then produces the common \(\xi\)-link and two \(h^{1/2}\) fields favouring its preference, by Qiu Lemma 7.7.

The other three incident link preferences and the traced axial segment at \(i\) give a vector with ratio in \([p h^{3/2},(p h^{3/2})^{-1}]\). Decompose it into these two extremes indexed by \(x\). Use a separate index \(y\) at \(k\). Site \(j\) has exactly the two links already selected. The independent choices of extremes describe a containing cone. They are not assumed to be equally likely or probabilistically independent.

At site \(i\) the spin \(b\) has column factor
\[
 Z(b;x,t)=p^{\mathbf1_{x\ne b}}h^{(3\mathbf1_{x\ne b}+\mathbf1_{t\ne b})/2}.
\]
Its coefficient for field sign \(a\), suppressing a common positive denominator \(1-\rho_A^2\), is \(Z(a;x,t)-\rho_A Z(1-a;x,t)\). The same formula applies at \(k\). Pull \(\sqrt h\) out of both terms if \(x\ne t\). Denote what remains by \(A(a;x,t)\). At the face the field coefficient is \(\mathbf1_{b=t}\) when \(t=q\), and \(\sqrt h/(1+h)\) for either assignment if \(t\ne q\). This last identity follows by expanding a constant vector in the columns \((1,h),(h,1)\).

Define \(J(b;t,t)=\mathbf1_{b=t}\) and \(J(b;t,q)=1/(1+h)\) for \(t\ne q\). With \(d=\mathbf1_{x\ne t}+\mathbf1_{y\ne q}+\mathbf1_{t\ne q}\), the matrix used in verify_cluster.py is
\[
 M_{(x,y,u,v,w),(a,b,e)}=
 \sum_{g,t,q}
 s^{4\mathbf1_{w\ne g}} C_4(3u+g,t) C_4(3v+g,q)
 A(a;x,t) A(e;y,q) J(b;t,q) h^{\lfloor d/2\rfloor}.
\]
The parity of \(d\) equals \(\mathbf1_{x\ne y}\) and is constant for an entire row. Thus the suppressed square root is common to that row and every matrix entry used is rational. This proves the claimed cone containment, by summing the conditional decompositions. Only the field coefficients are in this cone. It would be incorrect to apply it to the normalized masses \(p_L(c,f)\) without dividing by \(D_f\).

## 2. Directed updates

Use \(C=10^{12}\). For a proposed class cap \(t/C\), let \(u_f\) be the upper integer from fields in Section 2.3 of the first proof. We need to bound the sum against \(Y\) of \((u_f-t) D_f\). In cluster_fields.py normalize all the base and corner factors as in the first proof, and let \(d_f\) be the computed denominator in units \(2^{-80}\) shifted right by 42. The error before the shift is at most \(32\cdot2^{18}<2^{42}\). It follows that
\[
 d_f-1\le 2^{38}D_f\le d_f+2 .
\]
The upper integer coefficient vector \(z\) is \((u_f-t)(d_f+2)\) on positive entries and \((u_f-t)(d_f-1)\) otherwise. The proof needs only \(\sum_f Y_f z_f\le0\).

Take any eight-entry block defined above. Write its current entries as \(z=P-N\) with positive and negative parts. Let \(A_j\) be the dot product of \(P\) with row \(j\) of \(M\) rounded up entrywise in units \(C^{-1}\), and \(B_j\) the dot product of \(N\) with that row rounded down. If \(a/b=\max_j A_j/B_j\) is finite and positive, ignoring zero-zero rows, then:

* For \(a\le b\), the dot product of each row with \(P-(a/b)N\) is nonpositive. Replace the entries by \(-N+\lceil aN/b\rceil\).
* For \(a>b\), each row has nonpositive dot product with \((b/a)P-N\). Replace by \(P-\lfloor bP/a\rfloor\).

All floors and ceilings here act componentwise. Each update can only increase the weighted sum against the true fixed \(Y\). Infinite ratios are skipped. Blocks at one face partition the words, and subsequent faces can overlap with earlier ones because every step is an inequality against the same measure. If an upper vector has become nonpositive after finitely many steps, the proposed cap is proved. No convergence principle for the iteration is required.

The verifier uses four sweeps at most and checks the following caps. The integer multipliers on the 40 directed class comparisons appear in the script in the deterministic order of cube(). Every multiplication and comparison for accepting them is integral or rational.

| Class | Cap numerator | Class | Cap numerator |
|---:|---:|---:|---:|
|0|17739915|1|−35843144|
|3|−9099041|6|−20903339|
|7|−2451234|15|−4391626|
|22|−18124335|23|−16660671|
|24|−16950732|25|−2351914|
|27|−1180760|30|−17462366|
|60|−2581075|105|−34957706|

Use exactly the class summation in Section 2.4 of the first proof, now with the new coupling, the new odds, caps and multipliers. Adding the physical row error yields \(U<-1.78\cdot10^{-6}\), so \(m_+^2\ge -U/Q_0>1.78\cdot10^{-6}\). Evaluating the arctanh series with the same rational tail bound at \(x=(r-1)/(r+1)\) gives the claimed endpoint.

The script uses all 3,670,016 field expectations. The hashes of physical.json and owners.bin bind the inputs to this calculation. Instructions for regenerating them and the original 120 rows are in the parent README. The source odds proof uses the ordinary spins before link and axial decomposition. The three-site proof uses the partially decomposed measure, and only the resulting linear inequalities are combined.
