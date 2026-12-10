# A face bound under rotational symmetry

Suppose a nondegenerate, homogeneous monostable convex polyhedron is invariant under rotation of order \(k\ge3\) about a line. Its number of faces is at least \(1+5k\). In particular, threefold rotational symmetry requires at least 16 faces.

Translate the solid's volume centroid to zero and write its irredundant inequalities as \(a_i\cdot x\le1\). Scale so that the longest of the polar vectors has norm one. A longest vector \(a_0\) is stable, since \(a_j\cdot a_0<\|a_0\|^2\) for distinct polar vectors. It is consequently unique. The rotation fixes the centroid, the stable face and its vector, so its axis is the line through \(a_0\). Use \(a_0\) as the positive unit axial direction and write \(z=a_0\cdot x\). A second face perpendicular to this axis would also be stable. Indeed, averaging any relative-interior point of that face over its orbit gives a relative-interior point on the axis. The other face normals thus come in complete orbits of size \(k\).

Every nonstable face \(i\) has a blocker \(j\) with \(a_i\cdot a_j>\|a_i\|^2\), because the perpendicular foot misses the closed face. Norms increase strictly while following blockers up to the root. Reverse such a path so that it starts at \(a_0\). Distinct steps lie in distinct orbits. Let \(d=\max_i(-a_0\cdot a_i)\). The centroid implies \(d\ge1/3\). To see this, decompose the solid into tetrahedra with a common apex \(v\in P\) and triangular bases on its boundary. Their centroid identity shows that \(-v/3\) is a convex combination of those triangle centroids. Thus \(-P/3\subset P\), and polarity gives \(-P^\circ/3\subset P^\circ\).

Take a path ending at a vector attaining \(d\), with \(m\) nonroot vectors. Append the direction \(-a_0\). Its \(m+1\) successive angular gaps lie in \([0,\pi/2)\) and sum to at least \(\pi\). Multiplying the blocking inequalities bounds \(d\) above by the product of the cosines of those gaps. Concavity of \(\log\cos\) gives \(d\le\cos^{m+1}(\pi/(m+1))\). In particular \(m\ge4\), since for \(m\le3\) the upper bound is at most \(1/4\) (the single-step case already has no positive opposite projection). If the solid has at most four nonroot orbits, the path therefore uses exactly four, covering every nonroot face up to rotation.

For path position \(i=1,\ldots,4\), let \(r\) be the polar norm and \(\theta\) its angle to \(a_0\). Applying the cosine product separately before and after that position gives
\[
 r\le\cos^i(\theta/i),\qquad
 1/3\le d\le r\cos^{5-i}((\pi-\theta)/(5-i)).
\]
An average gap of at least \(\pi/2\) is infeasible. These inequalities enclose the pair of axial and transverse polar coordinates \((h,b)=(r\cos\theta,r\sin\theta)\). Also \(d\le\cos^5(\pi/5)<5/14\). Thus the whole interval \([-14/5,1]\) on the axis is in the solid.

At height \(z\) in that interval, the horizontal section contains the disk of radius \(\min_i(1-h_i z)/b_i\) about its axial point. The planes in each orbit cut out a circumscribed regular \(k\)-gon with this orbit's own inradius \((1-h_i z)/b_i\). Its area is \(k\tan(\pi/k)\) times the squared inradius, at most \(3\sqrt3\) times that squared inradius. This follows from monotonicity of \(\tan(t)/t\) for \(0<t<\pi/2\). These comparisons hold independently of the rotations between successive orbits.

The standalone checker [audit_cyclic.py](audit_cyclic.py) uses 45 closed angle intervals per orbit and 12 closed height intervals on each side of zero. It bounds positive axial first moment above using the circumscribed polygons and the negative magnitude below using the inscribed disks. All comparisons use rational arithmetic. The trigonometric enclosures use the alternating series for arctangent and cosine, and the checker uses \(3<\pi\) and \(3\sqrt3<21/4\) for areas. It obtains
\[
 \int_0^1 z A(z)\,dz<36/5,\qquad
 \int_{-14/5}^0 (-z)A(z)\,dz>17/2.
\]
There is no volume above \(z=1\), and any additional volume below \(-14/5\) decreases the first moment further. The moment is strictly negative. This contradicts zero volume centroid. Independent fixed-point bounds in [cyclic_depth.py](cyclic_depth.py) give the same contradiction.

The conclusion applies to solids possessing the stated rotation. The unrestricted minimum is a separate question.

