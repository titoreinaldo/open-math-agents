# Bounds for simultaneous facet slacks

Let $P$ be a three-dimensional polytope with uniform volume probability and centroid zero. Its supporting inequalities are $a_i\cdot x\leq 1$, with slacks $s_i=1-a_i\cdot x$. Put $H_j=|F_j|/(|P|\,|a_j|)$ for facet $F_j$. Write $E_j$ for uniform area average on that facet and $E$ for volume average. For a nonempty index set $I$, put $f_I=\min_{i\in I}s_i$, $B_j=H_j E_j f_I$, and $W=\sum_j B_j$.

## Mean of the minimum

For uniform probability on a convex polygon or a three-dimensional convex body, nonnegative piecewise affine concave functions with positive means satisfy
\[
E\min_i f_i \ \geq\ \left(\sum_i \frac{1}{Ef_i}\right)^{-1}.
\]

The minimum of two concave functions is concave, so induction reduces the claim to two functions $f,g$. Write $A=Ef$ and $B=Eg$. If the binary inequality failed, localization would give a segment with zero average of $f/A-g/B$ and positive average of $Bf/(A+B)-\min(f,g)$. These conditions violate the same inequality for the segment's own means. Its density is proportional to a nonnegative affine function to the power $d-1$. [Kannan, Lovász and Simonovits, Corollary 2.4](https://www.renyi.hu/~miki/KannanLovSimIso.pdf)

On the unit segment write $T_u(t)=\min(t/u,(1-t)/(1-u))$, with endpoints $T_0=1-t$ and $T_1=t$. A nonnegative concave polygonal function is a positive combination of these tents. Its endpoint values give the coefficients at 0 and 1. A downward slope jump $c$ at $u$ contributes $cu(1-u)T_u$. After mean normalization this is a convex combination of normalized tents. Concavity of the minimum reduces the problem to pairs of tents with given means.

For $u<v$, the ratio $T_u/T_v$ is nonincreasing. Multiplying both by the common density and normalizing shows their distribution functions satisfy $F_0\geq F_u\geq F_v\geq F_1$. Their one-crossing property gives their overlap at masses $A,B$ as the minimum over $c\in[0,1]$ of $A(1-F_u(c))+BF_v(c)$. It is bounded below by the overlap at the two opposite endpoint tents. Exchanging the functions handles the reversed ordering.

Orient the segment so its density is proportional to $(1+qt)^{d-1}$, $q\geq0$. The endpoint-vanishing cases follow by a limit. Let $N$ and $M$ be the unnormalized zeroth and first moments. If the opposite endpoint functions cross at $z$, normalize by their common height there. The inequality to verify is
\[
\left(\int_0^1 T_z(t)(1+qt)^{d-1}\,dt\right)
[M(1-z)+(N-M)z]\ \geq\ M(N-M).
\]
Use $\int_0^1t^hT_z(t)\,dt=(1+z+\cdots+z^h)/((h+1)(h+2))$. For both dimensions the difference vanishes at $z=0,1$. Dividing by $z(1-z)$ leaves a polynomial of degree at most one in $z$. Its values at both endpoints have nonnegative coefficients in $q$, as verified by the exact arithmetic in harmonic_slacks.py.

The same tent ordering gives $E(hf)\geq (2/3)(Eh)(Ef)$ for a nonnegative affine function $h$ and a nonnegative piecewise affine concave function $f$. Corollary 2.2 of the same localization paper reduces the product inequality to a segment. The mean of affine $h$ under a normalized tent is monotone in its peak, so the worst tent is at the endpoint opposite the maximum of $h$. Decomposing $h$ into its two affine endpoint generators reduces the calculation to $3N(M-M_2)\geq2M(N-M)$, where $M_2$ is the unnormalized second moment. Its polynomial coefficients are checked in the same file.

## Facet and volume consequences

Let $\alpha_i$ be the probability that $a_i\cdot x$ is the largest score in $I$. Ties on a central plane have volume zero. The divergence theorem for $f_I$ and $xf_I$ gives
\[
\sum_j B_j a_j=-\sum_{i\in I}\alpha_i a_i,\qquad
W=4Ef_I-1\geq 4/|I|-1.
\]
Every $B_j$ for $j\in I$ vanishes. For at least two competitors, $\alpha_i\leq37/64$ by Grünbaum's inequality applied to a competing pair. For two, both probabilities lie in $[27/64,37/64]$.

The four-dimensional body $0\leq t\leq f_I(x)$ has volume $|P|Ef_I$ and horizontal centroid $g=E(x f_I)/Ef_I$. The cone from its centroid over the vertical facet above $F_j$ occupies at most one fifth of its volume, by the centroid-to-facet pyramid bound. Thus $B_j(1-a_j\cdot g)\leq (4/5)Ef_I$. The product inequality gives $1-a_j\cdot g=E(s_j f_I)/Ef_I\geq2/3$, so
\[
B_j\leq \frac3{10}(W+1).
\]

For $P_t=\{x\in P:s_i(x)\geq t,\ i\in I\}$, the derivative of $|P_t|/|P|$ at zero is $-\sum_{i\in I}H_i$. Intersections of moving facets have codimension at least two. Concavity of $|P_t|^{1/3}$ and its tangent at zero give $Ef_I\leq3/(4\sum_{i\in I}H_i)$ by integration. The same calculation in the four-dimensional body $0\leq t\leq s_k(x)$ yields $(\sum_{i\in I}H_i E_i s_k)E(s_k f_I)\leq4/5$. Consequently
\[
\left(\sum_{i\in I}H_i\right)(W+1)\leq3,\qquad
\left(\sum_{i\in I}H_iE_i s_k\right)(W+1)\leq24/5.
\]

The angular application is in subset_caps.py. A separate exact rational replay is in audit_subsets.py.
