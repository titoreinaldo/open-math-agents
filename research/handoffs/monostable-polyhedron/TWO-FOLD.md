# Twofold-symmetric profile exclusions

Use Cartesian coordinates \((z,y,q)\). The root plane is \(z=1\). For each pair \(i\) of side faces, write their inequalities as
\[
 |y+v_iq|\le w_i(z),\qquad w_i(z)=(1-h_i z)/b_i,\qquad b_i>0 .
\]
This choice makes the rotation act as \((z,y,q)\mapsto(z,-y,-q)\). The fixed parameters below describe a family of projected polar normals. Each slope \(v_i\) is arbitrary. A common shift of the slopes is a shear, and a common nonzero scale rescales \(q\). These operations preserve the sign of the axial first moment. Thus the smallest and largest slopes may be set to 0 and 1. Reflection interchanges the two. If every slope is the same, the intersection is unbounded.

For \(q\ge0\), the fiber length in \(y\) is the positive part of
\[
 \min_{i,j}\{w_i(z)+w_j(z)-|v_i-v_j|q\}.
\]
The cross-sectional area is twice the integral of this length in \(q\). On a closed box in the remaining slopes, take the lower absolute differences for an upper bound on the positive axial moment and the upper differences for a lower bound on the negative magnitude. The bounds are monotone in each difference. The parameters \(h_i,b_i\) may vary independently as well. If the reference coefficients are \(h_i^*,b_i^*\), the verifier allows every \(h_i\ge h_i^*-\varepsilon\) and every \(b_i\) in \([b_i^*-\varepsilon,b_i^*+\varepsilon]\). Increasing an \(h_i\) shrinks the positive section and enlarges the negative section. Use only the negative heights down to \(1/\min_i(h_i^*-\varepsilon)\), which all admissible centered candidates must accommodate on the axis. Extra volume below that height can only lower the first moment.

The first line of each pair below lists \(10^6 h_i^*\), the second \(10^6 b_i^*\). These are exact integers. For the 11-face case \(\varepsilon=1/200\).

```text
636034 275160 -48062 -290654 -413136
481119 636984 611564 457386 269820
```

For the 13-face case \(\varepsilon=1/1000\).

```text
698296 391699 95402 -168369 -365817 -470757
458975 645109 686277 613917 455226 276580
```

The 11-face proof uses ten terminal boxes over all ten choices of extreme slopes. The 13-face proof uses 320 terminal boxes over all fifteen choices. In each terminal box the normalized axial first moment is strictly negative. The search checker integrates the active affine plane on each region of a planar lower envelope. A second checker clips the three-dimensional solid underneath that envelope and integrates by tetrahedra. The independent replayer checks that each split covers the full parent and both endpoints. Direct tetrahedral integration also agrees at sample 11-, 13- and 15-face profiles, including a positive control with the opposite moment sign.

The unrestricted 13-face problem and the case of arbitrary twofold-symmetric profiles remain open. [Checker and independent replay](global/strip_regions.py)

